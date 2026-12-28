import NetworkReplicaRawPolynomial
import CutGramExpansion

/-! # Genuine centered-comparison Frobenius decay

Finite centering expansion and the actual component second moments suffice.
Finite Cauchy--Schwarz incurs only a graph-dependent constant, so the
comparison decay does not require an unproved orthogonality identity.
-/
namespace ReflectedEntropy.CenteredNetworkComparison
noncomputable section
open MeasureTheory Equiv Matrix MvPolynomial GaussianStein GaussianMoments NetworkPolynomial NetworkPolynomialParts
  TensorContractions TensorNetworkWick NetworkReplicaGraph CutGramMatrix CutGramExpansion
  NetworkReplicaDualMatrix NetworkReplicaDualLimit NetworkReplicaDualEnsemble
  CenteredNetworkNormalization NetworkReplicaRawPolynomial ReflectedState
  NetworkPolynomialIntegrable NetworkComponentPolynomial
open scoped BigOperators
attribute [local instance] Classical.propDecidable Classical.decEq
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000
set_option synthInstance.maxSize 2048
set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [Fintype E]

abbrev Flags (boundary : V → Option Bool) := {v : V // bulk boundary v = true} → Bool

def componentRegion (boundary : V → Option Bool) (flags : Flags boundary) (v : V) : Bool :=
  if h : bulk boundary v = true then flags ⟨v, h⟩ else (boundary v).getD false

def baseFlags (boundary : V → Option Bool) (base : V → Bool) : Flags boundary := fun v => base v.val

theorem componentRegion_feasible (boundary : V → Option Bool) (flags : Flags boundary) :
    FiniteCutGap.BooleanBoundaryFeasible boundary (componentRegion boundary flags) := by
  intro v b hb
  simp [componentRegion, bulk, hb]

theorem componentRegion_base (boundary : V → Option Bool) (base : V → Bool)
    (hb : FiniteCutGap.BooleanBoundaryFeasible boundary base) :
    componentRegion boundary (baseFlags boundary base) = base := by
  funext v
  cases hv : boundary v with
  | none => simp [componentRegion, bulk, baseFlags, hv]
  | some b => simp [componentRegion, bulk, hv, hb v b hv]

theorem componentRegion_injective (boundary : V → Option Bool) : Function.Injective (componentRegion boundary) := by
  intro f g h
  funext v
  have H := congrFun h v.val
  simpa only [componentRegion, v.property, dite_true] using H

/-- Actual normalized raw reduced matrix on the retained boundary indices. -/
def normalizedRawDensity (ends : E → V × V) (d : E → ℕ)
    (boundary : V → Option Bool) (x : (v : V) → LocalIndex ends d v → Bool → ℝ) :=
  ((bondDimension d)⁻¹ : ℂ) • rawDensity ends d (bulk boundary) (retain boundary) x

theorem normalizedRawDensity_expansion (ends : E → V × V) (d : E → ℕ)
    (boundary : V → Option Bool) (x : (v : V) → LocalIndex ends d v → Bool → ℝ) :
    normalizedRawDensity ends d boundary x =
      ∑ flags : Flags boundary, normalizedDensity ends d boundary (componentRegion boundary flags) x := by
  have H := raw_cutMatrix_eq_sum_components ends d (bulk boundary) (retain boundary) x
  have H' : rawDensity ends d (bulk boundary) (retain boundary) x =
      ∑ flags : Flags boundary,
        componentDensity ends d (bulk boundary) (componentRegion boundary flags) (retain boundary) x := by
    refine H.trans ?_
    apply Finset.sum_congr (by ext; simp only [Finset.mem_univ])
    intro flags _
    unfold CutGramReplica.component componentDensity
    apply congrArg (cutMatrix ends d (bulk boundary) (retain boundary))
    funext v i j
    simp only [CutGramReplica.localComponent, selectedOf, v.property, dite_true,
      NetworkReplicaDualSewing.componentLocal, componentRegion]
  unfold normalizedRawDensity normalizedDensity
  rw [H', Finset.smul_sum]

/-- Actual subtraction of the distinguished centered component. -/
theorem comparison_expansion (ends : E → V × V) (d : E → ℕ)
    (boundary : V → Option Bool) (base : V → Bool)
    (hb : FiniteCutGap.BooleanBoundaryFeasible boundary base)
    (x : (v : V) → LocalIndex ends d v → Bool → ℝ) :
    normalizedRawDensity ends d boundary x - normalizedDensity ends d boundary base x =
      ∑ flags ∈ (Finset.univ : Finset (Flags boundary)).erase (baseFlags boundary base),
        normalizedDensity ends d boundary (componentRegion boundary flags) x := by
  rw [normalizedRawDensity_expansion]
  have H := Finset.sum_erase_add (Finset.univ : Finset (Flags boundary))
    (fun flags => normalizedDensity ends d boundary (componentRegion boundary flags) x)
    (Finset.mem_univ (baseFlags boundary base))
  dsimp only at H
  rw [componentRegion_base boundary base hb] at H
  exact sub_eq_iff_eq_add.mpr H.symm

/-- Finite Cauchy--Schwarz for actual complex entries. -/
theorem normSq_sum_le_card {K : Type*} (s : Finset K) (f : K → ℂ) :
    Complex.normSq (∑ k ∈ s, f k) ≤ (s.card : ℝ) * ∑ k ∈ s, Complex.normSq (f k) := by
  simp only [Complex.normSq_eq_norm_sq]
  have H₁ : ‖∑ k ∈ s, f k‖ ^ 2 ≤ (∑ k ∈ s, ‖f k‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s f) 2
  have H₂ := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun k => ‖f k‖)
  exact H₁.trans (by simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] using H₂)

theorem frobeniusSq_sum_le_card {A B K : Type*} [Fintype A] [Fintype B]
    (s : Finset K) (M : K → Matrix A B ℂ) :
    frobeniusSq (∑ k ∈ s, M k) ≤ (s.card : ℝ) * ∑ k ∈ s, frobeniusSq (M k) := by
  simp only [frobeniusSq, Matrix.sum_apply, Finset.mul_sum]
  calc
    _ ≤ ∑ a, ∑ b, (s.card : ℝ) * ∑ k ∈ s, Complex.normSq (M k a b) :=
      Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun b _ => normSq_sum_le_card s (fun k => M k a b)))
    _ = ∑ a, ∑ k ∈ s, ∑ b, (s.card : ℝ) * Complex.normSq (M k a b) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- Polynomial coordinates prove actual component Frobenius integrability. -/
theorem normalizedDensity_frobenius_integrable (ends : E → V × V) (d : E → ℕ)
    (boundary : V → Option Bool) (U : V → Bool) :
    Integrable (fun x => frobeniusSq (normalizedDensity ends d boundary U x))
      (tensorEnsemble (LocalIndex ends d)) := by
  let P := componentMatrixPolynomial ends d (bulk boundary) U (retain boundary)
  have H := frobeniusSq_rpow_integrable P 1 (by norm_num)
  simp only [Real.rpow_one] at H
  have H' := (flattenTensor_measurePreserving.integrable_comp H.aestronglyMeasurable).mpr H
  have HE : ∀ x, P.map (fun p => evalReal p (flattenTensor x)) =
      componentDensity ends d (bulk boundary) U (retain boundary) x := by
    intro x
    ext a b
    exact eval_componentMatrixPolynomial ends d (bulk boundary) U (retain boundary) x a b
  simp_rw [Function.comp_def, HE] at H'
  simp_rw [normalizedDensity, frobeniusSq_smul]
  exact H'.const_mul _

/-- Actual raw-minus-centered Frobenius square is integrable. -/
theorem comparison_frobenius_integrable (ends : E → V × V) (d : E → ℕ)
    (boundary : V → Option Bool) (base : V → Bool) :
    Integrable (fun x => frobeniusSq (normalizedRawDensity ends d boundary x -
      normalizedDensity ends d boundary base x)) (tensorEnsemble (LocalIndex ends d)) := by
  let P : Matrix (Input (retain boundary) (fun v => LocalIndex ends d v.val))
      (Input (retain boundary) (fun v => LocalIndex ends d v.val)) (Poly (LocalIndex ends d)) := fun a b => C ((bondDimension d)⁻¹ : ℂ) *
    (rawMatrixPolynomial ends d (bulk boundary) (retain boundary) a b -
      componentMatrixPolynomial ends d (bulk boundary) base (retain boundary) a b)
  have H := frobeniusSq_rpow_integrable P 1 (by norm_num)
  simp only [Real.rpow_one] at H
  have H' := (flattenTensor_measurePreserving.integrable_comp H.aestronglyMeasurable).mpr H
  have HE : ∀ x, P.map (fun p => evalReal p (flattenTensor x)) =
      normalizedRawDensity ends d boundary x - normalizedDensity ends d boundary base x := by
    intro x
    ext a b
    change evalReal (C _ * (_ - _)) (flattenTensor x) = _
    simp only [evalReal, map_mul, map_sub, eval_C]
    change _ * (evalReal _ (flattenTensor x) - evalReal _ (flattenTensor x)) = _
    rw [eval_rawMatrixPolynomial, eval_componentMatrixPolynomial]
    simp only [normalizedRawDensity, normalizedDensity, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, mul_sub]
  simpa only [Function.comp_def, HE] using H'

/-- A genuine graph cut gap gives the required raw-minus-centered mean
Frobenius decay. Its finite prefactor is independent of χ and the dimensions. -/
theorem comparison_mean_bound (ends : E → V × V) (d : E → ℕ)
    (boundary : V → Option Bool) (base : V → Bool)
    (hb : FiniteCutGap.BooleanBoundaryFeasible boundary base)
    (w : E → ℝ) (g χ : ℝ) (hχ : 1 ≤ χ) (hχpos : 0 < χ)
    (hd : ∀ e, (d e : ℝ) = χ ^ w e)
    (hgap : ∀ U, FiniteCutGap.BooleanBoundaryFeasible boundary U → U ≠ base →
      Triway.cutCost ends w base + g ≤ Triway.cutCost ends w U) :
    (∫ x, frobeniusSq (normalizedRawDensity ends d boundary x - normalizedDensity ends d boundary base x)
      ∂tensorEnsemble (LocalIndex ends d)) ≤
      (((Finset.univ : Finset (Flags boundary)).erase (baseFlags boundary base)).card : ℝ) ^ 2 *
        χ ^ (-(Triway.cutCost ends w base + g)) := by
  let S := (Finset.univ : Finset (Flags boundary)).erase (baseFlags boundary base)
  have Hright : Integrable (fun x => (S.card : ℝ) * ∑ flags ∈ S,
      frobeniusSq (normalizedDensity ends d boundary (componentRegion boundary flags) x))
        (tensorEnsemble (LocalIndex ends d)) :=
    (integrable_finset_sum S (fun flags _ => normalizedDensity_frobenius_integrable ends d boundary _)).const_mul _
  calc
    _ ≤ ∫ x, (S.card : ℝ) * ∑ flags ∈ S,
        frobeniusSq (normalizedDensity ends d boundary (componentRegion boundary flags) x)
          ∂tensorEnsemble (LocalIndex ends d) := by
      apply integral_mono (comparison_frobenius_integrable ends d boundary base) Hright
      intro x
      dsimp only
      rw [comparison_expansion ends d boundary base hb]
      exact frobeniusSq_sum_le_card S _
    _ = (S.card : ℝ) * ∑ flags ∈ S, χ ^ (-Triway.cutCost ends w (componentRegion boundary flags)) := by
      rw [integral_const_mul, integral_finset_sum S (fun flags _ => normalizedDensity_frobenius_integrable ends d boundary _)]
      apply congrArg ((S.card : ℝ) * ·)
      apply Finset.sum_congr rfl
      intro flags _
      exact expected_normalized_frobeniusSq ends d boundary _ (componentRegion_feasible boundary flags) w χ hχpos hd
    _ ≤ (S.card : ℝ) * ∑ _flags ∈ S, χ ^ (-(Triway.cutCost ends w base + g)) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply Finset.sum_le_sum
      intro flags hf
      apply Real.rpow_le_rpow_of_exponent_le hχ
      apply neg_le_neg
      apply hgap _ (componentRegion_feasible boundary flags)
      intro he
      have he' : componentRegion boundary flags = componentRegion boundary (baseFlags boundary base) :=
        he.trans (componentRegion_base boundary base hb).symm
      exact (Finset.ne_of_mem_erase hf) (componentRegion_injective boundary he')
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring

/-- The support-rank scaling gives decay χ^-g for the actual comparison
square, exactly the strength needed for every α<g/2 by Markov. -/
theorem scaled_comparison_mean_bound (ends : E → V × V) (d : E → ℕ)
    (boundary : V → Option Bool) (base : V → Bool)
    (hb : FiniteCutGap.BooleanBoundaryFeasible boundary base)
    (w : E → ℝ) (g χ : ℝ) (hχ : 1 ≤ χ) (hχpos : 0 < χ)
    (hd : ∀ e, (d e : ℝ) = χ ^ w e)
    (hgap : ∀ U, FiniteCutGap.BooleanBoundaryFeasible boundary U → U ≠ base →
      Triway.cutCost ends w base + g ≤ Triway.cutCost ends w U) :
    χ ^ Triway.cutCost ends w base *
      (∫ x, frobeniusSq (normalizedRawDensity ends d boundary x - normalizedDensity ends d boundary base x)
        ∂tensorEnsemble (LocalIndex ends d)) ≤
      (((Finset.univ : Finset (Flags boundary)).erase (baseFlags boundary base)).card : ℝ) ^ 2 * χ ^ (-g) := by
  have H := mul_le_mul_of_nonneg_left (comparison_mean_bound ends d boundary base hb w g χ hχ hχpos hd hgap)
    (Real.rpow_nonneg hχpos.le (Triway.cutCost ends w base))
  apply H.trans_eq
  rw [mul_left_comm, ← Real.rpow_add hχpos]
  congr 2
  ring

#print axioms componentRegion_feasible
#print axioms componentRegion_base
#print axioms componentRegion_injective
#print axioms normalizedRawDensity_expansion
#print axioms comparison_expansion
#print axioms normSq_sum_le_card
#print axioms frobeniusSq_sum_le_card
#print axioms normalizedDensity_frobenius_integrable
#print axioms comparison_frobenius_integrable
#print axioms comparison_mean_bound
#print axioms scaled_comparison_mean_bound
end
end ReflectedEntropy.CenteredNetworkComparison
