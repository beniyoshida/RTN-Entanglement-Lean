import CenteredNetworkBlocks

/-! # Actual graph Wick moments with whole-block conditional means

The observable is a concrete finite bond-index contraction. At bulk vertices
it centers/averages each whole replica block or leaves the raw Gaussian word.
Integration derives the exact block-preserving / block-surviving label set.
-/
namespace ReflectedEntropy.CenteredNetworkBlockReplica
noncomputable section
open MeasureTheory Equiv TensorNetworkWick TensorContractions CenteredNetworkWick CenteredNetworkBlocks
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1400000
set_option linter.unusedSectionVars false
variable {V E α β : Type*} [Fintype V] [Fintype E] [Fintype α] [Fintype β]

/-- Actual allowed Wick labels, including the terminal twists. -/
def allowed (active center average : V → Bool) (tag : α → β)
    (τ : V → Perm α) (v : V) (σ : Perm α) : Prop :=
  match active v with
  | false => σ = τ v
  | true => modeAllowed (center v) (average v) tag σ

/-- Actual one-vertex whole-block Gaussian contraction or terminal sewing. -/
def vertexFactor (ends : E → V × V) (d : E → ℕ)
    (active center average : V → Bool) (tag : α → β) (τ : V → Perm α)
    (i j : α → (e : E) → Fin (d e)) (v : V)
    (x : LocalIndex ends d v → Bool → ℝ) : ℂ :=
  match active v with
  | true => modeWord (center v) (average v) tag
      (fun r => graphAssignment ends d v (i r))
      (fun r => graphAssignment ends d v (j r)) x
  | false => ∏ r, if graphAssignment ends d v (j (τ v r)) =
      graphAssignment ends d v (i r) then 1 else 0

def integrand (ends : E → V × V) (d : E → ℕ)
    (active center average : V → Bool) (tag : α → β) (τ : V → Perm α)
    (i j : α → (e : E) → Fin (d e))
    (x : (v : V) → LocalIndex ends d v → Bool → ℝ) : ℂ :=
  ∏ v, vertexFactor ends d active center average tag τ i j v (x v)

def observable (ends : E → V × V) (d : E → ℕ)
    (active center average : V → Bool) (tag : α → β) (τ : V → Perm α)
    (x : (v : V) → LocalIndex ends d v → Bool → ℝ) : ℂ :=
  ∑ i : α → (e : E) → Fin (d e), ∑ j : α → (e : E) → Fin (d e),
    integrand ends d active center average tag τ i j x

theorem integrand_integrable (ends : E → V × V) (d : E → ℕ)
    (active center average : V → Bool) (tag : α → β) (τ : V → Perm α)
    (i j : α → (e : E) → Fin (d e)) :
    Integrable (integrand ends d active center average tag τ i j)
      (tensorEnsemble (LocalIndex ends d)) := by
  letI : ∀ v, MeasureSpace (LocalIndex ends d v → Bool → ℝ) :=
    fun v => ⟨ComplexGaussianWick.complexGaussianEnsemble (LocalIndex ends d v)⟩
  letI : ∀ v, IsProbabilityMeasure (volume : Measure (LocalIndex ends d v → Bool → ℝ)) :=
    fun v => inferInstanceAs (IsProbabilityMeasure
      (ComplexGaussianWick.complexGaussianEnsemble (LocalIndex ends d v)))
  change Integrable (fun x : (v : V) → LocalIndex ends d v → Bool → ℝ =>
    ∏ v, vertexFactor ends d active center average tag τ i j v (x v)) volume
  apply Integrable.fintype_prod_dep
  intro v
  unfold vertexFactor
  cases hv : active v
  · exact integrable_const _
  · exact modeWord_integrable _ _ _ _ _

theorem integrand_wick (ends : E → V × V) (d : E → ℕ)
    (active center average : V → Bool) (tag : α → β) (τ : V → Perm α)
    (i j : α → (e : E) → Fin (d e)) :
    (∫ x, integrand ends d active center average tag τ i j x
      ∂tensorEnsemble (LocalIndex ends d)) =
      ∏ v, ∑ σ : Perm α, (if allowed active center average tag τ v σ then (1 : ℂ) else 0) *
        ∏ r, if graphAssignment ends d v (j (σ r)) =
          graphAssignment ends d v (i r) then 1 else 0 := by
  letI : ∀ v, MeasureSpace (LocalIndex ends d v → Bool → ℝ) :=
    fun v => ⟨ComplexGaussianWick.complexGaussianEnsemble (LocalIndex ends d v)⟩
  letI : ∀ v, IsProbabilityMeasure (volume : Measure (LocalIndex ends d v → Bool → ℝ)) :=
    fun v => inferInstanceAs (IsProbabilityMeasure
      (ComplexGaussianWick.complexGaussianEnsemble (LocalIndex ends d v)))
  change (∫ x : (v : V) → LocalIndex ends d v → Bool → ℝ,
    ∏ v, vertexFactor ends d active center average tag τ i j v (x v)) = _
  rw [integral_fintype_prod_eq_prod V (vertexFactor ends d active center average tag τ i j)]
  apply Finset.prod_congr rfl
  intro v _
  unfold vertexFactor
  cases hv : active v
  · simp [allowed, hv]
  · change (∫ x, modeWord (center v) (average v) tag
      (fun r => graphAssignment ends d v (i r)) (fun r => graphAssignment ends d v (j r)) x
      ∂ComplexGaussianWick.complexGaussianEnsemble (LocalIndex ends d v)) = _
    rw [modeWord_wick]
    apply Finset.sum_congr (by ext; simp)
    intro σ _
    unfold allowed
    rw [hv]
    apply congrArg (fun z : ℂ => (if modeAllowed (center v) (average v) tag σ then 1 else 0) * z)
    apply Finset.prod_congr rfl
    intro r _
    unfold delta
    split_ifs <;> rfl

/-- Actual whole-block averaged/centered graph integration, with exact edge
loop powers and only genuinely surviving permutations. -/
theorem observable_wick (ends : E → V × V) (d : E → ℕ)
    (active center average : V → Bool) (tag : α → β) (τ : V → Perm α) :
    (∫ x, observable ends d active center average tag τ x
      ∂tensorEnsemble (LocalIndex ends d)) =
      ∑ label : V → Perm α,
        (∏ v, if allowed active center average tag τ v (label v) then (1 : ℂ) else 0) *
        ∏ e, (d e : ℂ)^PermutationLength.fullCycleCount
          (label (ends e).2 * (label (ends e).1)⁻¹) := by
  unfold observable
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ =>
    integrand_integrable ends d active center average tag τ i j))]
  simp_rw [integral_finset_sum _ (fun j _ =>
    integrand_integrable ends d active center average tag τ _ j)]
  simp_rw [integrand_wick]
  rw [wick_sum_reorder]
  apply Finset.sum_congr rfl
  intro label _
  simp_rw [Finset.prod_mul_distrib]
  simp_rw [← Finset.mul_sum]
  apply congrArg (fun z : ℂ =>
    (∏ v, if allowed active center average tag τ v (label v) then (1 : ℂ) else 0) * z)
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


/-- The actual whole-block graph observable is integrable. -/
theorem observable_integrable (ends : E → V × V) (d : E → ℕ)
    (active center average : V → Bool) (tag : α → β) (τ : V → Perm α) :
    Integrable (observable ends d active center average tag τ)
      (tensorEnsemble (LocalIndex ends d)) := by
  apply integrable_finset_sum
  intro i _
  apply integrable_finset_sum
  intro j _
  exact integrand_integrable ends d active center average tag τ i j

/-- The genuine survivor configurations satisfy every local and terminal rule. -/
abbrev Survivor (active center average : V → Bool) (tag : α → β) (τ : V → Perm α) :=
  {label : V → Perm α // ∀ v, allowed active center average tag τ v (label v)}

/-- The actual whole-block graph moment is a sum over exactly its survivors,
with no extra Wick coefficients or assumed survival hypothesis. -/
theorem observable_surviving_wick (ends : E → V × V) (d : E → ℕ)
    (active center average : V → Bool) (tag : α → β) (τ : V → Perm α) :
    (∫ x, observable ends d active center average tag τ x
      ∂tensorEnsemble (LocalIndex ends d)) =
      ∑ label : Survivor active center average tag τ,
        ∏ e, (d e : ℂ)^PermutationLength.fullCycleCount
          (label.val (ends e).2 * (label.val (ends e).1)⁻¹) := by
  classical
  rw [observable_wick]
  have hw (label : V → Perm α) :
      (∏ v, if allowed active center average tag τ v (label v) then (1 : ℂ) else 0) =
      if ∀ v, allowed active center average tag τ v (label v) then 1 else 0 := by
    simp only [Fintype.prod_ite_zero, Finset.prod_const_one]
  simp_rw [hw, ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (fun label => by simp) _

/-- Normalized actual whole-block graph moments have exactly the normalized
edge diagram weights. -/
theorem observable_normalized_wick (ends : E → V × V) (d : E → ℕ)
    (active center average : V → Bool) (tag : α → β) (τ : V → Perm α) :
    (∫ x, observable ends d active center average tag τ x
      ∂tensorEnsemble (LocalIndex ends d)) / (∏ e, (d e : ℂ)^Fintype.card α) =
      ∑ label : Survivor active center average tag τ,
        (normalizedEdgeDiagram ends (fun e => (d e : ℝ)) label.val : ℂ) := by
  rw [observable_surviving_wick, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro label _
  rw [← Finset.prod_div_distrib]
  simp only [normalizedEdgeDiagram, Complex.ofReal_prod, Complex.ofReal_div,
    Complex.ofReal_pow, Complex.ofReal_natCast]

/-- Actual normalized whole-block graph moments equal the survivor sum of
chi to minus the genuine weighted Cayley graph energy. -/
theorem observable_flat_wick (ends : E → V × V) (d : E → ℕ)
    (active center average : V → Bool) (tag : α → β) (τ : V → Perm α)
    (w : E → ℝ) (χ : ℝ) (hχ : 0 < χ) (hd : ∀ e, (d e : ℝ) = χ^w e) :
    (∫ x, observable ends d active center average tag τ x
      ∂tensorEnsemble (LocalIndex ends d)) / (∏ e, (d e : ℂ)^Fintype.card α) =
      ∑ label : Survivor active center average tag τ,
        (χ^(-graphEnergy ends w label.val) : ℝ) := by
  rw [observable_normalized_wick, Complex.ofReal_sum]
  exact Finset.sum_congr rfl (fun label _ => congrArg Complex.ofReal
    (normalizedEdgeDiagram_eq_energy (α := α) ends w _ χ hχ hd label.val))

#print axioms integrand_integrable
#print axioms integrand_wick
#print axioms observable_wick
#print axioms observable_integrable
#print axioms observable_surviving_wick
#print axioms observable_normalized_wick
#print axioms observable_flat_wick
end
end ReflectedEntropy.CenteredNetworkBlockReplica
