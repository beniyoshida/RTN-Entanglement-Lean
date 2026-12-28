import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Product-space cube Cauchy--Schwarz

A bounded nonnegative measurable function on an actual finite product probability
space has box integral at least its mean raised to the number of cube vertices.
Taking a measurable set indicator yields the simultaneous-corner probability
inequality used in the finite-difference reduction for Gaussian polynomials.
No anti-concentration hypothesis is used.
-/

namespace ReflectedEntropy.GaussianDifferenceCube
noncomputable section
open MeasureTheory
open scoped BigOperators

universe u

/-- A finite product, written recursively to expose the independent factors. -/
def ProductSpace (α : Type u) : ℕ → Type u
  | 0 => PUnit
  | n + 1 => α × ProductSpace α n

instance productSpaceMeasurable (α : Type*) [MeasurableSpace α] (n : ℕ) :
    MeasurableSpace (ProductSpace α n) := by
  induction n with
  | zero => exact inferInstanceAs (MeasurableSpace PUnit)
  | succ n ih => exact @Prod.instMeasurableSpace α (ProductSpace α n) _ ih

instance productSpaceFintype (α : Type*) [Fintype α] (n : ℕ) :
    Fintype (ProductSpace α n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype PUnit)
  | succ n ih =>
    letI := ih
    exact inferInstanceAs (Fintype (α × ProductSpace α n))

/-- The actual recursively iterated product measure. -/
def productMeasure {α : Type*} [MeasurableSpace α] (μ : Measure α) :
    (n : ℕ) → Measure (ProductSpace α n)
  | 0 => Measure.dirac PUnit.unit
  | n + 1 => μ.prod (productMeasure μ n)

instance productMeasure_probability {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (n : ℕ) :
    IsProbabilityMeasure (productMeasure μ n) := by
  induction n with
  | zero => exact inferInstanceAs (IsProbabilityMeasure (Measure.dirac PUnit.unit))
  | succ n ih =>
    letI := ih
    exact inferInstanceAs (IsProbabilityMeasure (μ.prod (productMeasure μ n)))

/-- Choose one member of each independent pair, according to a cube vertex. -/
def corner {α : Type*} : (n : ℕ) → ProductSpace (α × α) n →
    ProductSpace Bool n → ProductSpace α n
  | 0, _, _ => PUnit.unit
  | n + 1, z, b => (if b.1 then z.1.1 else z.1.2, corner n z.2 b.2)

/-- The product of the function values at all `2^n` corners. -/
def cubeProduct {α : Type*} (n : ℕ) (f : ProductSpace α n → ℝ)
    (z : ProductSpace (α × α) n) : ℝ :=
  ∏ b : ProductSpace Bool n, f (corner n z b)

theorem measurable_corner {α : Type*} [MeasurableSpace α] (n : ℕ)
    (b : ProductSpace Bool n) : Measurable (fun z => corner (α := α) n z b) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    change Measurable (fun z : (α × α) × ProductSpace (α × α) n =>
      (if b.1 then z.1.1 else z.1.2, corner n z.2 b.2))
    refine Measurable.prodMk ?_ ((ih b.2).comp measurable_snd)
    cases b.1 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop

theorem measurable_cubeProduct {α : Type*} [MeasurableSpace α] (n : ℕ)
    {f : ProductSpace α n → ℝ} (hf : Measurable f) : Measurable (cubeProduct n f) := by
  exact Finset.measurable_prod _ (fun b _ => hf.comp (measurable_corner n b))

theorem cubeProduct_bounds {α : Type*} (n : ℕ) {f : ProductSpace α n → ℝ}
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) (z : ProductSpace (α × α) n) :
    0 ≤ cubeProduct n f z ∧ cubeProduct n f z ≤ 1 := by
  constructor
  · exact Finset.prod_nonneg (fun b _ => hf0 _)
  · exact Finset.prod_le_one (fun b _ => hf0 _) (fun b _ => hf1 _)

theorem cubeProduct_succ {α : Type*} (n : ℕ) (f : ProductSpace α (n + 1) → ℝ)
    (z : ProductSpace (α × α) (n + 1)) :
    cubeProduct (n + 1) f z =
      cubeProduct n (fun x => f (z.1.1, x) * f (z.1.2, x)) z.2 := by
  change (∏ b : Bool × ProductSpace Bool n,
    f (if b.1 then z.1.1 else z.1.2, corner n z.2 b.2)) = _
  rw [Fintype.prod_prod_type, Fintype.prod_bool]
  simp only [Bool.false_eq_true, ↓reduceIte, cubeProduct, Finset.prod_mul_distrib]

/-- Bounded measurable real functions are integrable on a probability space. -/
theorem integrable_unitInterval {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) : Integrable f μ := by
  refine (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable ?_
  exact ae_of_all _ (fun x => by simpa only [Real.norm_eq_abs, abs_of_nonneg (hf0 x)] using hf1 x)

theorem integral_unitInterval {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) :
    0 ≤ (∫ x, f x ∂μ) ∧ (∫ x, f x ∂μ) ≤ 1 := by
  constructor
  · exact integral_nonneg hf0
  · calc
      (∫ x, f x ∂μ) ≤ ∫ _, (1 : ℝ) ∂μ :=
        integral_mono (integrable_unitInterval hf hf0 hf1) (integrable_const _) hf1
      _ = 1 := by simp

/-- Jensen's inequality specialized to natural powers on `[0,1]`. -/
theorem integral_pow_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) (k : ℕ) :
    (∫ x, f x ∂μ) ^ k ≤ ∫ x, f x ^ k ∂μ := by
  exact (convexOn_pow k).map_integral_le (by fun_prop) isClosed_Ici
    (ae_of_all _ hf0) (integrable_unitInterval hf hf0 hf1)
    (integrable_unitInterval (hf.pow_const k) (fun x => pow_nonneg (hf0 x) k)
      (fun x => pow_le_one₀ (hf0 x) (hf1 x)))

/-- Fubini turns the mean pair correlation into the second moment of a marginal mean. -/
theorem integral_pair_correlation {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : α × β → ℝ} (hf : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) :
    (∫ z : α × α, (∫ x : β, f (z.1, x) * f (z.2, x) ∂ν) ∂μ.prod μ) =
      ∫ x : β, (∫ a : α, f (a, x) ∂μ) ^ 2 ∂ν := by
  have hm : Measurable (fun z : (α × α) × β => f (z.1.1, z.2) * f (z.1.2, z.2)) := by
    fun_prop
  have h0 : ∀ z : (α × α) × β, 0 ≤ f (z.1.1, z.2) * f (z.1.2, z.2) :=
    fun z => mul_nonneg (hf0 _) (hf0 _)
  have h1 : ∀ z : (α × α) × β, f (z.1.1, z.2) * f (z.1.2, z.2) ≤ 1 :=
    fun z => mul_le_one₀ (hf1 _) (hf0 _) (hf1 _)
  rw [integral_integral_swap (integrable_unitInterval hm h0 h1)]
  congr 1
  funext x
  rw [integral_prod_mul (fun a => f (a, x)) (fun a => f (a, x))]
  ring

/-- The box Cauchy--Schwarz inequality on actual finite product probability spaces. -/
theorem mean_pow_le_cube_integral {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (n : ℕ)
    {f : ProductSpace α n → ℝ} (hf : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) :
    (∫ x, f x ∂productMeasure μ n) ^ (2 ^ n) ≤
      ∫ z, cubeProduct n f z ∂productMeasure (μ.prod μ) n := by
  induction n with
  | zero => simp [productMeasure, cubeProduct, ProductSpace, corner]
  | succ n ih =>
    let ν := productMeasure μ n
    let h : ProductSpace α n → ℝ := fun x => ∫ a : α, f (a, x) ∂μ
    let g : α × α → ℝ := fun z => ∫ x, f (z.1, x) * f (z.2, x) ∂ν
    have hh : Measurable h := hf.stronglyMeasurable.integral_prod_left'.measurable
    have hh01 : ∀ x, 0 ≤ h x ∧ h x ≤ 1 := fun x =>
      integral_unitInterval (hf.comp measurable_prodMk_right)
        (fun a => hf0 _) (fun a => hf1 _)
    have hfg : Measurable (fun z : (α × α) × ProductSpace α n =>
        f (z.1.1, z.2) * f (z.1.2, z.2)) := by fun_prop
    have hg : Measurable g := hfg.stronglyMeasurable.integral_prod_right'.measurable
    have hg01 : ∀ z, 0 ≤ g z ∧ g z ≤ 1 := fun z =>
      integral_unitInterval (by fun_prop) (fun x => mul_nonneg (hf0 _) (hf0 _))
        (fun x => mul_le_one₀ (hf1 _) (hf0 _) (hf1 _))
    have hi : (∫ x, f x ∂productMeasure μ (n + 1)) = ∫ x, h x ∂ν := by
      exact integral_prod_symm _ (integrable_unitInterval hf hf0 hf1)
    have hgi : (∫ z, g z ∂μ.prod μ) = ∫ x, h x ^ 2 ∂ν :=
      integral_pair_correlation μ ν hf hf0 hf1
    calc
      (∫ x, f x ∂productMeasure μ (n + 1)) ^ (2 ^ (n + 1)) =
          ((∫ x, h x ∂ν) ^ 2) ^ (2 ^ n) := by rw [hi, pow_succ, mul_comm (2 ^ n) 2, pow_mul]
      _ ≤ (∫ z, g z ∂μ.prod μ) ^ (2 ^ n) := by
        rw [hgi]
        exact pow_le_pow_left₀ (sq_nonneg _) (integral_pow_le hh
          (fun x => (hh01 x).1) (fun x => (hh01 x).2) 2) _
      _ ≤ ∫ z, g z ^ (2 ^ n) ∂μ.prod μ :=
        integral_pow_le hg (fun z => (hg01 z).1) (fun z => (hg01 z).2) _
      _ ≤ ∫ z : α × α, (∫ w, cubeProduct n
          (fun x => f (z.1, x) * f (z.2, x)) w ∂productMeasure (μ.prod μ) n) ∂μ.prod μ := by
        apply integral_mono
        · exact integrable_unitInterval (hg.pow_const _) (fun z => pow_nonneg (hg01 z).1 _)
            (fun z => pow_le_one₀ (hg01 z).1 (hg01 z).2)
        · apply integrable_unitInterval
          · have hm : Measurable (fun z : (α × α) × ProductSpace (α × α) n =>
                cubeProduct (n + 1) f z) := measurable_cubeProduct (n + 1) hf
            simpa only [cubeProduct_succ] using hm.stronglyMeasurable.integral_prod_right'.measurable
          · intro z
            exact integral_nonneg (fun w => (cubeProduct_bounds n
              (fun x => mul_nonneg (hf0 _) (hf0 _))
              (fun x => mul_le_one₀ (hf1 _) (hf0 _) (hf1 _)) w).1)
          · intro z
            exact (integral_unitInterval (measurable_cubeProduct n (by fun_prop))
              (fun w => (cubeProduct_bounds n
                (fun x => mul_nonneg (hf0 _) (hf0 _))
                (fun x => mul_le_one₀ (hf1 _) (hf0 _) (hf1 _)) w).1)
              (fun w => (cubeProduct_bounds n
                (fun x => mul_nonneg (hf0 _) (hf0 _))
                (fun x => mul_le_one₀ (hf1 _) (hf0 _) (hf1 _)) w).2)).2
        · intro z
          exact ih (by fun_prop) (fun x => mul_nonneg (hf0 _) (hf0 _))
            (fun x => mul_le_one₀ (hf1 _) (hf0 _) (hf1 _))
      _ = ∫ z, cubeProduct (n + 1) f z ∂productMeasure (μ.prod μ) (n + 1) := by
        symm
        change (∫ z : (α × α) × ProductSpace (α × α) n, cubeProduct (n + 1) f z
          ∂(μ.prod μ).prod (productMeasure (μ.prod μ) n)) = _
        rw [integral_prod _ (integrable_unitInterval
          (measurable_cubeProduct _ hf)
          (fun z => (cubeProduct_bounds _ hf0 hf1 z).1)
          (fun z => (cubeProduct_bounds _ hf0 hf1 z).2))]
        simp only [cubeProduct_succ]


/-- The event that every independent-choice corner belongs to a set. -/
def cubeEvent {α : Type*} (n : ℕ) (S : Set (ProductSpace α n)) :
    Set (ProductSpace (α × α) n) := {z | ∀ b, corner n z b ∈ S}

theorem measurableSet_cubeEvent {α : Type*} [MeasurableSpace α] (n : ℕ)
    {S : Set (ProductSpace α n)} (hS : MeasurableSet S) :
    MeasurableSet (cubeEvent n S) := by
  classical
  simpa only [cubeEvent, Set.setOf_forall] using
    MeasurableSet.iInter (fun b => hS.preimage (measurable_corner n b))

theorem cubeProduct_indicator {α : Type*} (n : ℕ) (S : Set (ProductSpace α n))
    (z : ProductSpace (α × α) n) :
    cubeProduct n (S.indicator (fun _ => (1 : ℝ))) z =
      (cubeEvent n S).indicator (fun _ => (1 : ℝ)) z := by
  classical
  by_cases h : z ∈ cubeEvent n S
  · simp only [Set.indicator_of_mem h, cubeProduct]
    apply Finset.prod_eq_one
    intro b _
    exact Set.indicator_of_mem (h b) _
  · simp only [Set.indicator_of_not_mem h, cubeProduct]
    have hn : ∃ b, corner n z b ∉ S := by
      simpa only [cubeEvent, Set.mem_setOf_eq, not_forall] using h
    obtain ⟨b, hb⟩ := hn
    exact Finset.prod_eq_zero (Finset.mem_univ b) (Set.indicator_of_not_mem hb _)

/-- The simultaneous-corner probability bound, for an arbitrary measurable set. -/
theorem probability_pow_le_cube {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (n : ℕ)
    {S : Set (ProductSpace α n)} (hS : MeasurableSet S) :
    (productMeasure μ n).real S ^ (2 ^ n) ≤
      (productMeasure (μ.prod μ) n).real (cubeEvent n S) := by
  classical
  have hi0 : ∀ x, 0 ≤ S.indicator (fun _ => (1 : ℝ)) x := by
    intro x
    by_cases hx : x ∈ S <;> simp [Set.indicator, hx]
  have hi1 : ∀ x, S.indicator (fun _ => (1 : ℝ)) x ≤ 1 := by
    intro x
    by_cases hx : x ∈ S <;> simp [Set.indicator, hx]
  have h := mean_pow_le_cube_integral μ n (measurable_const.indicator hS) hi0 hi1
  simpa only [cubeProduct_indicator, integral_indicator_const (1 : ℝ) hS,
    integral_indicator_const (1 : ℝ) (measurableSet_cubeEvent n hS), smul_eq_mul, mul_one] using h

/-- Sum of the independent factors. -/
def productSum {α : Type*} [AddMonoid α] : (n : ℕ) → ProductSpace α n → α
  | 0, _ => 0
  | n + 1, x => x.1 + productSum n x.2

theorem measurable_productSum {α : Type*} [MeasurableSpace α] [AddMonoid α]
    [MeasurableAdd₂ α] (n : ℕ) : Measurable (productSum (α := α) n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact measurable_fst.add (ih.comp measurable_snd)

/-- Lovett's finite-difference cube probability inequality on an actual product law.
The two entries in each of the `n` pairs, and all the pairs, are independent. -/
theorem probability_sum_pow_le_all_cube_sums {α : Type*} [MeasurableSpace α]
    [AddMonoid α] [MeasurableAdd₂ α] (μ : Measure α) [IsProbabilityMeasure μ]
    (n : ℕ) {S : Set α} (hS : MeasurableSet S) :
    (productMeasure μ n).real {x | productSum n x ∈ S} ^ (2 ^ n) ≤
      (productMeasure (μ.prod μ) n).real
        {z | ∀ b : ProductSpace Bool n, productSum n (corner n z b) ∈ S} := by
  exact probability_pow_le_cube μ n (hS.preimage (measurable_productSum n))


/-- The number of corners of a product cube is `2^n`. -/
theorem card_cubeVertices (n : ℕ) : Fintype.card (ProductSpace Bool n) = 2 ^ n := by
  induction n with
  | zero => simp [ProductSpace]
  | succ n ih =>
    change Fintype.card (Bool × ProductSpace Bool n) = 2 ^ (n + 1)
    rw [Fintype.card_prod, Fintype.card_bool, ih, pow_succ]
    omega

/-- Alternating signs for repeated finite differences (the true choice is positive). -/
def cornerSign : (n : ℕ) → ProductSpace Bool n → ℝ
  | 0, _ => 1
  | n + 1, b => (if b.1 then 1 else -1) * cornerSign n b.2

theorem abs_cornerSign (n : ℕ) (b : ProductSpace Bool n) : |cornerSign n b| = 1 := by
  induction n with
  | zero => simp [cornerSign]
  | succ n ih =>
    rw [cornerSign, abs_mul, ih b.2]
    cases b.1 <;> norm_num

/-- The actual alternating finite difference over all independent-choice corners. -/
def cubeDifference {α : Type*} (n : ℕ) (f : ProductSpace α n → ℝ)
    (z : ProductSpace (α × α) n) : ℝ :=
  ∑ b : ProductSpace Bool n, cornerSign n b * f (corner n z b)

theorem measurable_cubeDifference {α : Type*} [MeasurableSpace α] (n : ℕ)
    {f : ProductSpace α n → ℝ} (hf : Measurable f) : Measurable (cubeDifference n f) := by
  exact Finset.measurable_sum _ (fun b _ => measurable_const.mul
    (hf.comp (measurable_corner n b)))

/-- This is an iterated difference, not merely a bound on unspecified cube data. -/
theorem cubeDifference_succ {α : Type*} (n : ℕ) (f : ProductSpace α (n + 1) → ℝ)
    (z : ProductSpace (α × α) (n + 1)) :
    cubeDifference (n + 1) f z =
      cubeDifference n (fun x => f (z.1.1, x) - f (z.1.2, x)) z.2 := by
  change (∑ b : Bool × ProductSpace Bool n,
    ((if b.1 then 1 else -1) * cornerSign n b.2) *
      f (if b.1 then z.1.1 else z.1.2, corner n z.2 b.2)) = _
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul, neg_mul,
    cubeDifference, mul_sub, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  ring

/-- If every cube value is small, its repeated difference is at most `2^n` times as small. -/
theorem abs_cubeDifference_le {α : Type*} (n : ℕ) (f : ProductSpace α n → ℝ)
    (z : ProductSpace (α × α) n) (ε : ℝ)
    (h : ∀ b, |f (corner n z b)| ≤ ε) :
    |cubeDifference n f z| ≤ (2 : ℝ) ^ n * ε := by
  calc
    |cubeDifference n f z| ≤ ∑ b : ProductSpace Bool n,
        |cornerSign n b * f (corner n z b)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _b : ProductSpace Bool n, ε := by
      apply Finset.sum_le_sum
      intro b _
      simpa only [abs_mul, abs_cornerSign, one_mul] using h b
    _ = (2 : ℝ) ^ n * ε := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_cubeVertices,
        Nat.cast_pow, Nat.cast_ofNat]

/-- The finite-difference small-ball reduction, without an analytic small-ball assumption. -/
theorem probability_sublevel_pow_le_difference {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (n : ℕ)
    {f : ProductSpace α n → ℝ} (hf : Measurable f) (ε : ℝ) :
    (productMeasure μ n).real {x | |f x| ≤ ε} ^ (2 ^ n) ≤
      (productMeasure (μ.prod μ) n).real
        {z | |cubeDifference n f z| ≤ (2 : ℝ) ^ n * ε} := by
  refine (probability_pow_le_cube μ n (measurableSet_le (continuous_abs.measurable.comp hf) measurable_const)).trans ?_
  exact measureReal_mono (fun z hz => abs_cubeDifference_le n f z ε hz) (measure_ne_top _ _)

/-- The sum-input form used to reduce arbitrary polynomial sublevel events to differences. -/
theorem probability_sum_sublevel_pow_le_difference {α : Type*} [MeasurableSpace α]
    [AddMonoid α] [MeasurableAdd₂ α] (μ : Measure α) [IsProbabilityMeasure μ]
    (n : ℕ) {f : α → ℝ} (hf : Measurable f) (ε : ℝ) :
    (productMeasure μ n).real {x | |f (productSum n x)| ≤ ε} ^ (2 ^ n) ≤
      (productMeasure (μ.prod μ) n).real
        {z | |cubeDifference n (fun x => f (productSum n x)) z| ≤ (2 : ℝ) ^ n * ε} :=
  probability_sublevel_pow_le_difference μ n (hf.comp (measurable_productSum n)) ε

#print axioms productMeasure_probability
#print axioms card_cubeVertices
#print axioms abs_cornerSign
#print axioms measurable_cubeDifference
#print axioms cubeDifference_succ
#print axioms abs_cubeDifference_le
#print axioms probability_sublevel_pow_le_difference
#print axioms probability_sum_sublevel_pow_le_difference

#print axioms measurable_corner
#print axioms measurable_cubeProduct
#print axioms cubeProduct_bounds
#print axioms cubeProduct_succ
#print axioms integrable_unitInterval
#print axioms integral_unitInterval
#print axioms integral_pow_le
#print axioms integral_pair_correlation
#print axioms mean_pow_le_cube_integral
#print axioms measurableSet_cubeEvent
#print axioms cubeProduct_indicator
#print axioms probability_pow_le_cube
#print axioms measurable_productSum
#print axioms probability_sum_pow_le_all_cube_sums

end
end ReflectedEntropy.GaussianDifferenceCube
