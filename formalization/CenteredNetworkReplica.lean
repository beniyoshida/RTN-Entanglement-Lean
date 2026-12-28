import CenteredNetworkWick

/-! # Actual centered graph replica integrals

At selected Gaussian vertices all local doubles are genuinely centered.
Integration derives the restriction to derangement Wick labels and the exact
edge loop powers. Terminal wiring remains the actual graph-index contraction.
-/

namespace ReflectedEntropy.CenteredNetworkReplica
noncomputable section
open MeasureTheory Equiv TensorNetworkWick TensorContractions CenteredNetworkWick
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false

variable {V E α : Type*} [Fintype V] [Fintype E] [Fintype α]

/-- The exact local allowed permutation condition. -/
def allowed (active center : V → Bool) (τ : V → Perm α) (v : V) (σ : Perm α) : Prop :=
  (active v = false → σ = τ v) ∧
    (active v = true → center v = true → ∀ r, σ r ≠ r)

/-- The actual one-vertex factor of a centered graph replica. -/
def vertexFactor (ends : E → V × V) (d : E → ℕ)
    (active center : V → Bool) (τ : V → Perm α)
    (i j : α → (e : E) → Fin (d e)) (v : V)
    (x : LocalIndex ends d v → Bool → ℝ) : ℂ :=
  match active v with
  | true => if center v = true then
      ∏ r, centeredDouble x (graphAssignment ends d v (i r)) (graphAssignment ends d v (j r))
    else (∏ r, ComplexGaussianWick.coordinate x (graphAssignment ends d v (i r))) *
      ∏ r, star (ComplexGaussianWick.coordinate x (graphAssignment ends d v (j r)))
  | false => ∏ r, if graphAssignment ends d v (j (τ v r)) =
      graphAssignment ends d v (i r) then 1 else 0

/-- Product of actual independent vertex factors. -/
def integrand (ends : E → V × V) (d : E → ℕ)
    (active center : V → Bool) (τ : V → Perm α)
    (i j : α → (e : E) → Fin (d e))
    (x : (v : V) → LocalIndex ends d v → Bool → ℝ) : ℂ :=
  ∏ v, vertexFactor ends d active center τ i j v (x v)

/-- The actual centered network replica observable. -/
def observable (ends : E → V × V) (d : E → ℕ)
    (active center : V → Bool) (τ : V → Perm α)
    (x : (v : V) → LocalIndex ends d v → Bool → ℝ) : ℂ :=
  ∑ i : α → (e : E) → Fin (d e), ∑ j : α → (e : E) → Fin (d e),
    integrand ends d active center τ i j x

theorem integrand_integrable (ends : E → V × V) (d : E → ℕ)
    (active center : V → Bool) (τ : V → Perm α)
    (i j : α → (e : E) → Fin (d e)) :
    Integrable (integrand ends d active center τ i j)
      (tensorEnsemble (LocalIndex ends d)) := by
  letI : ∀ v, MeasureSpace (LocalIndex ends d v → Bool → ℝ) :=
    fun v => ⟨ComplexGaussianWick.complexGaussianEnsemble (LocalIndex ends d v)⟩
  letI : ∀ v, IsProbabilityMeasure (volume : Measure (LocalIndex ends d v → Bool → ℝ)) :=
    fun v => inferInstanceAs (IsProbabilityMeasure
      (ComplexGaussianWick.complexGaussianEnsemble (LocalIndex ends d v)))
  change Integrable (fun x : (v : V) → LocalIndex ends d v → Bool → ℝ =>
    ∏ v, vertexFactor ends d active center τ i j v (x v)) volume
  apply Integrable.fintype_prod_dep
  intro v
  unfold vertexFactor
  cases hv : active v
  · exact integrable_const _
  · by_cases hc : center v = true
    · simp only [hc, if_pos]
      exact centered_integrable _ _
    · simp only [hc, if_false]
      exact ComplexGaussianWick.replica_mixed_integrable _ _

/-- Actual independent Gaussian integration produces exactly the local
centered or terminal-restricted Wick sum. -/
theorem integrand_wick (ends : E → V × V) (d : E → ℕ)
    (active center : V → Bool) (τ : V → Perm α)
    (i j : α → (e : E) → Fin (d e)) :
    (∫ x, integrand ends d active center τ i j x
      ∂tensorEnsemble (LocalIndex ends d)) =
      ∏ v, ∑ σ : Perm α, (if allowed active center τ v σ then (1 : ℂ) else 0) *
        ∏ r, if graphAssignment ends d v (j (σ r)) =
          graphAssignment ends d v (i r) then 1 else 0 := by
  letI : ∀ v, MeasureSpace (LocalIndex ends d v → Bool → ℝ) :=
    fun v => ⟨ComplexGaussianWick.complexGaussianEnsemble (LocalIndex ends d v)⟩
  letI : ∀ v, IsProbabilityMeasure (volume : Measure (LocalIndex ends d v → Bool → ℝ)) :=
    fun v => inferInstanceAs (IsProbabilityMeasure
      (ComplexGaussianWick.complexGaussianEnsemble (LocalIndex ends d v)))
  change (∫ x : (v : V) → LocalIndex ends d v → Bool → ℝ,
    ∏ v, vertexFactor ends d active center τ i j v (x v)) = _
  rw [integral_fintype_prod_eq_prod V (vertexFactor ends d active center τ i j)]
  apply Finset.prod_congr rfl
  intro v _
  unfold vertexFactor
  cases hv : active v
  · simp [allowed, hv]
  · by_cases hc : center v = true
    · simp only [hc, if_pos]
      change (∫ x, ∏ r, centeredDouble x (graphAssignment ends d v (i r))
        (graphAssignment ends d v (j r))
        ∂ComplexGaussianWick.complexGaussianEnsemble (LocalIndex ends d v)) = _
      rw [centered_wick]
      simp only [allowed, hv, hc, Bool.true_eq_false, false_implies, implies_true,
        and_self, true_and, true_implies, Finset.sum_filter, delta, ite_mul, one_mul, zero_mul]
    · simp only [hc, Bool.false_eq_true, if_false]
      change (∫ x, (∏ r, ComplexGaussianWick.coordinate x (graphAssignment ends d v (i r))) *
        ∏ r, star (ComplexGaussianWick.coordinate x (graphAssignment ends d v (j r)))
        ∂ComplexGaussianWick.complexGaussianEnsemble (LocalIndex ends d v)) = _
      rw [ComplexGaussianWick.complexGaussian_wick]
      simp only [allowed, hv, hc, Bool.true_eq_false, false_implies, implies_true,
        and_self, true_and, true_implies, Bool.false_eq_true, if_true, one_mul]
      apply Finset.sum_congr (by ext; simp)
      intro σ _
      apply Finset.prod_congr rfl
      intro r _
      split_ifs <;> rfl

/-- Exact Gaussian Wick integration of the actual centered graph observable,
with graph edge index counts derived rather than supplied. -/
theorem observable_wick (ends : E → V × V) (d : E → ℕ)
    (active center : V → Bool) (τ : V → Perm α) :
    (∫ x, observable ends d active center τ x
      ∂tensorEnsemble (LocalIndex ends d)) =
      ∑ label : V → Perm α, (∏ v, if allowed active center τ v (label v) then (1 : ℂ) else 0) *
        ∏ e, (d e : ℂ)^PermutationLength.fullCycleCount
          (label (ends e).2 * (label (ends e).1)⁻¹) := by
  unfold observable
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ =>
    integrand_integrable ends d active center τ i j))]
  simp_rw [integral_finset_sum _ (fun j _ => integrand_integrable ends d active center τ _ j)]
  simp_rw [integrand_wick]
  rw [wick_sum_reorder]
  apply Finset.sum_congr rfl
  intro label _
  simp_rw [Finset.prod_mul_distrib]
  simp_rw [← Finset.mul_sum]
  apply congrArg (fun z : ℂ => (∏ v, if allowed active center τ v (label v) then (1 : ℂ) else 0) * z)
  have H := graph_loop_sum ends d label
  refine Eq.trans ?_ H
  apply Finset.sum_congr (by ext; simp)
  intro i _
  apply Finset.sum_congr (by ext; simp)
  intro j _
  apply Finset.prod_congr rfl
  intro v _
  apply Finset.prod_congr rfl
  intro r _
  split_ifs <;> rfl

#print axioms integrand_integrable
#print axioms integrand_wick
#print axioms observable_wick

end
end ReflectedEntropy.CenteredNetworkReplica
