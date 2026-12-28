import GaussianDifferenceCube
import Mathlib.MeasureTheory.Constructions.Pi

/-! # Fin-indexed independent difference cubes

The recursive product probability space in `GaussianDifferenceCube` is canonically
identified with the ordinary finite product law. The cube probability statements
below therefore concern actual independent `Fin n`-indexed coordinates.
-/

namespace ReflectedEntropy.GaussianDifferenceCubeFin
noncomputable section
open MeasureTheory GaussianDifferenceCube
open scoped BigOperators

/-- Split off the first coordinate successively. -/
def finEquiv {α : Type*} [MeasurableSpace α] :
    (n : ℕ) → (Fin n → α) ≃ᵐ ProductSpace α n
  | 0 => by
    change (Fin 0 → α) ≃ᵐ PUnit
    exact MeasurableEquiv.ofUniqueOfUnique _ _
  | n + 1 => (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => α) 0).trans
      ((MeasurableEquiv.refl α).prodCongr (finEquiv n))

theorem finEquiv_zero {α : Type*} [MeasurableSpace α] (x : Fin 0 → α) :
    finEquiv 0 x = PUnit.unit := rfl

theorem finEquiv_succ {α : Type*} [MeasurableSpace α] (n : ℕ) (x : Fin (n + 1) → α) :
    finEquiv (n + 1) x = (x 0, finEquiv n (fun i => x i.succ)) := by
  change (x 0, finEquiv n (fun i => x ((0 : Fin (n + 1)).succAbove i))) = _
  simp only [Fin.zero_succAbove]

/-- The canonical coordinate equivalence transports the actual finite product measure. -/
theorem finEquiv_measurePreserving {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (n : ℕ) :
    MeasurePreserving (finEquiv (α := α) n) (Measure.pi (fun _ : Fin n => μ))
      (productMeasure μ n) := by
  induction n with
  | zero =>
    refine ⟨(finEquiv 0).measurable, ?_⟩
    rw [Measure.pi_of_empty, Measure.map_dirac (finEquiv 0).measurable]
    rfl
  | succ n ih =>
    exact ((MeasurePreserving.id μ).prod ih).comp
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0)

/-- Choose a coordinate from each independent pair. -/
def finCorner {α : Type*} {n : ℕ} (z : Fin n → α × α) (b : Fin n → Bool) : Fin n → α :=
  fun i => if b i then (z i).1 else (z i).2

theorem measurable_finCorner {α : Type*} [MeasurableSpace α] {n : ℕ}
    (b : Fin n → Bool) : Measurable (fun z : Fin n → α × α => finCorner z b) := by
  apply measurable_pi_lambda
  intro i
  cases h : b i <;> simp only [finCorner, h, Bool.false_eq_true, ↓reduceIte] <;> fun_prop

theorem corner_finEquiv {α : Type*} [MeasurableSpace α] (n : ℕ)
    (z : Fin n → α × α) (b : Fin n → Bool) :
    corner n (finEquiv n z) (finEquiv n b) = finEquiv n (finCorner z b) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [finEquiv_succ, finEquiv_succ, corner, finEquiv_succ]
    congr 1
    exact ih _ _

/-- Recursive sums agree with the usual finite sum. -/
theorem productSum_finEquiv {α : Type*} [MeasurableSpace α] [AddCommMonoid α]
    (n : ℕ) (x : Fin n → α) : productSum n (finEquiv n x) = ∑ i, x i := by
  induction n with
  | zero => simp [productSum, finEquiv_zero]
  | succ n ih => rw [finEquiv_succ, productSum, ih, Fin.sum_univ_succ]

theorem cubeEvent_finEquiv {α : Type*} [MeasurableSpace α] (n : ℕ)
    (S : Set (Fin n → α)) (z : Fin n → α × α) :
    finEquiv n z ∈ cubeEvent n ((finEquiv n).symm ⁻¹' S) ↔
      ∀ b : Fin n → Bool, finCorner z b ∈ S := by
  constructor
  · intro h b
    have hb := h (finEquiv n b)
    simpa only [corner_finEquiv, Set.mem_preimage, MeasurableEquiv.symm_apply_apply] using hb
  · intro h b
    obtain ⟨c, rfl⟩ := (finEquiv n).surjective b
    simpa only [corner_finEquiv, Set.mem_preimage, MeasurableEquiv.symm_apply_apply] using h c

/-- Simultaneous-corner probability bound for ordinary finite independent product laws. -/
theorem probability_pow_le_cube_fin {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (n : ℕ)
    {S : Set (Fin n → α)} (hS : MeasurableSet S) :
    (Measure.pi (fun _ : Fin n => μ)).real S ^ (2 ^ n) ≤
      (Measure.pi (fun _ : Fin n => μ.prod μ)).real
        {z | ∀ b : Fin n → Bool, finCorner z b ∈ S} := by
  let T : Set (ProductSpace α n) := (finEquiv n).symm ⁻¹' S
  have hT : MeasurableSet T := hS.preimage (finEquiv n).symm.measurable
  have h := probability_pow_le_cube μ n hT
  have heq : (finEquiv n) ⁻¹' T = S := by
    ext x
    simp only [T, Set.mem_preimage, MeasurableEquiv.symm_apply_apply]
  have hcube : (finEquiv n) ⁻¹' cubeEvent n T =
      {z | ∀ b : Fin n → Bool, finCorner z b ∈ S} := by
    ext z
    exact cubeEvent_finEquiv n S z
  rw [← (finEquiv_measurePreserving μ n).measureReal_preimage hT.nullMeasurableSet, heq,
    ← (finEquiv_measurePreserving (μ.prod μ) n).measureReal_preimage
      (measurableSet_cubeEvent n hT).nullMeasurableSet, hcube] at h
  exact h

/-- Lovett's sum-input cube bound with explicit `Fin n` independent coordinates. -/
theorem probability_sum_pow_le_all_cube_sums_fin {α : Type*} [MeasurableSpace α]
    [AddCommMonoid α] [MeasurableAdd₂ α] (μ : Measure α) [IsProbabilityMeasure μ]
    (n : ℕ) {S : Set α} (hS : MeasurableSet S) :
    (Measure.pi (fun _ : Fin n => μ)).real {x | (∑ i, x i) ∈ S} ^ (2 ^ n) ≤
      (Measure.pi (fun _ : Fin n => μ.prod μ)).real
        {z | ∀ b : Fin n → Bool, (∑ i, if b i then (z i).1 else (z i).2) ∈ S} := by
  exact probability_pow_le_cube_fin μ n (hS.preimage (by fun_prop))


/-- Explicit alternating sign in ordinary finite coordinates. -/
def finCornerSign {n : ℕ} (b : Fin n → Bool) : ℝ :=
  ∏ i, if b i then 1 else -1

theorem cornerSign_finEquiv (n : ℕ) (b : Fin n → Bool) :
    cornerSign n (finEquiv n b) = finCornerSign b := by
  induction n with
  | zero => simp [cornerSign, finCornerSign]
  | succ n ih =>
    rw [finEquiv_succ, cornerSign, ih]
    exact (Fin.prod_univ_succ (fun i => if b i then (1 : ℝ) else -1)).symm

/-- The usual signed sum of the values at all `2^n` corners. -/
def finDifference {α : Type*} {n : ℕ} (f : (Fin n → α) → ℝ)
    (z : Fin n → α × α) : ℝ :=
  ∑ b : Fin n → Bool, finCornerSign b * f (finCorner z b)

theorem measurable_finDifference {α : Type*} [MeasurableSpace α] {n : ℕ}
    {f : (Fin n → α) → ℝ} (hf : Measurable f) : Measurable (finDifference f) := by
  exact Finset.measurable_sum _ (fun b _ => measurable_const.mul
    (hf.comp (measurable_finCorner b)))

theorem cubeDifference_finEquiv {α : Type*} [MeasurableSpace α] (n : ℕ)
    (f : (Fin n → α) → ℝ) (z : Fin n → α × α) :
    cubeDifference n (fun x => f ((finEquiv n).symm x)) (finEquiv n z) = finDifference f z := by
  unfold cubeDifference finDifference
  rw [← (finEquiv (α := Bool) n).toEquiv.sum_comp]
  apply Finset.sum_congr rfl
  intro b _
  change cornerSign n (finEquiv n b) * f ((finEquiv n).symm
    (corner n (finEquiv n z) (finEquiv n b))) = _
  rw [cornerSign_finEquiv, corner_finEquiv, MeasurableEquiv.symm_apply_apply]

/-- The checked cube reduction with ordinary finite product measures and finite sums. -/
theorem probability_sublevel_pow_le_difference_fin {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (n : ℕ)
    {f : (Fin n → α) → ℝ} (hf : Measurable f) (ε : ℝ) :
    (Measure.pi (fun _ : Fin n => μ)).real {x | |f x| ≤ ε} ^ (2 ^ n) ≤
      (Measure.pi (fun _ : Fin n => μ.prod μ)).real
        {z | |finDifference f z| ≤ (2 : ℝ) ^ n * ε} := by
  refine (probability_pow_le_cube_fin μ n
    (measurableSet_le (continuous_abs.measurable.comp hf) measurable_const)).trans ?_
  apply measureReal_mono _ (measure_ne_top _ _)
  intro z hz
  change |finDifference f z| ≤ (2 : ℝ) ^ n * ε
  rw [← cubeDifference_finEquiv]
  apply abs_cubeDifference_le
  intro b
  obtain ⟨c, rfl⟩ := (finEquiv n).surjective b
  simpa only [corner_finEquiv, MeasurableEquiv.symm_apply_apply] using hz c

/-- Finite-difference reduction of a measurable function evaluated on a block sum. -/
theorem probability_sum_sublevel_pow_le_difference_fin {α : Type*} [MeasurableSpace α]
    [AddCommMonoid α] [MeasurableAdd₂ α] (μ : Measure α) [IsProbabilityMeasure μ]
    (n : ℕ) {f : α → ℝ} (hf : Measurable f) (ε : ℝ) :
    (Measure.pi (fun _ : Fin n => μ)).real {x | |f (∑ i, x i)| ≤ ε} ^ (2 ^ n) ≤
      (Measure.pi (fun _ : Fin n => μ.prod μ)).real
        {z | |finDifference (fun x => f (∑ i, x i)) z| ≤ (2 : ℝ) ^ n * ε} :=
  probability_sublevel_pow_le_difference_fin μ n (hf.comp (by fun_prop)) ε

#print axioms cornerSign_finEquiv
#print axioms measurable_finDifference
#print axioms cubeDifference_finEquiv
#print axioms probability_sublevel_pow_le_difference_fin
#print axioms probability_sum_sublevel_pow_le_difference_fin

#print axioms finEquiv_zero
#print axioms finEquiv_succ
#print axioms finEquiv_measurePreserving
#print axioms measurable_finCorner
#print axioms corner_finEquiv
#print axioms productSum_finEquiv
#print axioms cubeEvent_finEquiv
#print axioms probability_pow_le_cube_fin
#print axioms probability_sum_pow_le_all_cube_sums_fin

end
end ReflectedEntropy.GaussianDifferenceCubeFin
