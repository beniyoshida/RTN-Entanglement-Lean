import CutGramGap
import Mathlib.Data.Fintype.Perm

/-! # Gaussian trace moment bound for actual centered cut Gram matrices -/
namespace ReflectedEntropy.CutGramMoment
noncomputable section
open MeasureTheory Equiv TensorContractions TensorNetworkWick NetworkReplicaGraph
  CutGramMatrix CutGramReplica CutGramGap PermutationLength PermutationCoarea FiniteCutGap
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedSectionVars false
variable {V E α : Type*} [Fintype V] [Fintype E] [Fintype α]

/-- Actual total bond dimension, including cut input bonds. -/
def totalDimension (d : E → ℕ) : ℝ := ∏ e, (d e : ℝ)

/-- The real part of the actual trace integral is the finite real Wick sum. -/
theorem component_trace_integral_re (n : ℕ) (ends : E → V × V) (d : E → ℕ)
    (bulk selected : V → Bool) (hsub : ∀ v, selected v = true → bulk v = true)
    (cut : Terminal bulk → Bool) :
    (∫ x, Matrix.trace (component ends d bulk selected cut x ^ (n + 1))
      ∂tensorEnsemble (LocalIndex ends d)).re =
      ∑ label : V → Perm (Fin (n + 1)),
        (∏ v, if CenteredNetworkReplica.allowed selected (fun _ => true)
          (cutPins (n + 1) bulk cut) v (label v) then (1 : ℝ) else 0) *
        ∏ e, (d e : ℝ)^fullCycleCount (label (ends e).2 * (label (ends e).1)⁻¹) := by
  have H := component_trace_wick n ends d bulk selected hsub cut
  change (∫ x, Matrix.trace (component ends d bulk selected cut x ^ (n + 1))
      ∂tensorEnsemble (LocalIndex ends d)) =
      ∑ label : V → Perm (Fin (n + 1)),
        (∏ v, if CenteredNetworkReplica.allowed selected (fun _ => true)
          (cutPins (n + 1) bulk cut) v (label v) then (1 : ℂ) else 0) *
        ∏ e, (d e : ℂ)^fullCycleCount (label (ends e).2 * (label (ends e).1)⁻¹) at H
  have HR := congrArg Complex.re H
  refine Eq.trans HR ?_
  have HC : (∑ label : V → Perm (Fin (n + 1)),
        (∏ v, if CenteredNetworkReplica.allowed selected (fun _ => true)
          (cutPins (n + 1) bulk cut) v (label v) then (1 : ℂ) else 0) *
        ∏ e, (d e : ℂ)^fullCycleCount (label (ends e).2 * (label (ends e).1)⁻¹)) =
      ((∑ label : V → Perm (Fin (n + 1)),
        (∏ v, if CenteredNetworkReplica.allowed selected (fun _ => true)
          (cutPins (n + 1) bulk cut) v (label v) then (1 : ℝ) else 0) *
        ∏ e, (d e : ℝ)^fullCycleCount (label (ends e).2 * (label (ends e).1)⁻¹) : ℝ) : ℂ) := by
    push_cast
    simp only [apply_ite, Complex.ofReal_one, Complex.ofReal_zero]
  simpa only [Complex.ofReal_re] using congrArg Complex.re HC

/-- Normalizing by all edge dimensions converts the genuine trace moment
into the permutation graph energy sum. -/
theorem component_normalized_integral (n : ℕ) (ends : E → V × V) (d : E → ℕ)
    (bulk selected : V → Bool) (hsub : ∀ v, selected v = true → bulk v = true)
    (cut : Terminal bulk → Bool) :
    (∫ x, Matrix.trace (component ends d bulk selected cut x ^ (n + 1))
      ∂tensorEnsemble (LocalIndex ends d)).re / totalDimension d ^ (n + 1) =
      ∑ label : V → Perm (Fin (n + 1)),
        (∏ v, if CenteredNetworkReplica.allowed selected (fun _ => true)
          (cutPins (n + 1) bulk cut) v (label v) then (1 : ℝ) else 0) *
        normalizedEdgeDiagram ends (fun e => (d e : ℝ)) label := by
  have H := component_trace_integral_re n ends d bulk selected hsub cut
  refine Eq.trans (congrArg (fun z : ℝ => z / totalDimension d ^ (n + 1)) H) ?_
  dsimp only
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro label _
  rw [mul_div_assoc]
  apply congrArg (fun z : ℝ => (∏ v, if CenteredNetworkReplica.allowed selected
    (fun _ => true) (cutPins (n + 1) bulk cut) v (label v) then (1 : ℝ) else 0) * z)
  unfold totalDimension normalizedEdgeDiagram
  rw [← Finset.prod_pow, ← Finset.prod_div_distrib]
  simp only [Fintype.card_fin]
  apply Finset.prod_congr rfl
  intro e _
  apply congrArg (fun k : ℕ => (d e : ℝ) ^ k / (d e : ℝ) ^ (n + 1))
  exact congrArg (fun dec : DecidableEq (Fin (n + 1)) =>
    @fullCycleCount (Fin (n + 1)) inferInstance dec
      (label (ends e).2 * (label (ends e).1)⁻¹)) (Subsingleton.elim _ _)

/-- A genuine graph energy lower bound bounds the actual normalized moment.
The number of labels is computed as `(p!)^|V|`. -/
theorem component_integral_le_of_energy (n : ℕ) (ends : E → V × V)
    (d : E → ℕ) (w : E → ℝ) (χ : ℝ) (hχ : 1 ≤ χ)
    (hd : ∀ e, (d e : ℝ) = χ ^ w e)
    (bulk selected : V → Bool) (hsub : ∀ v, selected v = true → bulk v = true)
    (cut : Terminal bulk → Bool) (L : ℝ)
    (henergy : ∀ label : V → Perm (Fin (n + 1)),
      (∀ v, CenteredNetworkReplica.allowed selected (fun _ => true)
        (cutPins (n + 1) bulk cut) v (label v)) → L ≤ graphEnergy ends w label) :
    (∫ x, Matrix.trace (component ends d bulk selected cut x ^ (n + 1))
      ∂tensorEnsemble (LocalIndex ends d)).re / totalDimension d ^ (n + 1) ≤
      ((n + 1).factorial : ℝ) ^ Fintype.card V * χ ^ (-L) := by
  rw [component_normalized_integral n ends d bulk selected hsub cut]
  have hχ0 : 0 < χ := lt_of_lt_of_le zero_lt_one hχ
  calc
    _ ≤ ∑ _label : V → Perm (Fin (n + 1)), χ ^ (-L) := by
      apply Finset.sum_le_sum
      intro label _
      by_cases ha : ∀ v, CenteredNetworkReplica.allowed selected (fun _ => true)
          (cutPins (n + 1) bulk cut) v (label v)
      · have hp : (∏ v, if CenteredNetworkReplica.allowed selected (fun _ => true)
            (cutPins (n + 1) bulk cut) v (label v) then (1 : ℝ) else 0) = 1 := by
          simp [ha]
        rw [hp, one_mul, normalizedEdgeDiagram_eq_energy ends w (fun e => (d e : ℝ)) χ hχ0 hd]
        exact Real.rpow_le_rpow_of_exponent_le hχ (neg_le_neg (henergy label ha))
      · have hp : (∏ v, if CenteredNetworkReplica.allowed selected (fun _ => true)
            (cutPins (n + 1) bulk cut) v (label v) then (1 : ℝ) else 0) = 0 := by
          obtain ⟨v, hv⟩ := not_forall.mp ha
          exact Finset.prod_eq_zero (Finset.mem_univ v) (if_neg hv)
        rw [hp, zero_mul]
        exact (Real.rpow_pos_of_pos hχ0 _).le
    _ = _ := by simp [Fintype.card_pi, Fintype.card_perm]

/-- Dimension of the actual input cut bonds, computed from graph endpoints. -/
def cutDimension (ends : E → V × V) (d : E → ℕ) (c : V → Bool) : ℝ :=
  ∏ e, if c (ends e).1 = c (ends e).2 then 1 else (d e : ℝ)

/-- Flat dimensions identify the cut bond dimension with the cut energy. -/
theorem cutDimension_eq_rpow (ends : E → V × V) (d : E → ℕ) (w : E → ℝ)
    (χ : ℝ) (hχ : 0 < χ) (hd : ∀ e, (d e : ℝ) = χ ^ w e) (c : V → Bool) :
    cutDimension ends d c = χ ^ Triway.cutCost ends w c := by
  unfold cutDimension Triway.cutCost
  rw [Real.rpow_sum_of_pos hχ]
  apply Finset.prod_congr rfl
  intro e _
  unfold Triway.edgeCutCost
  split_ifs <;> simp [hd]

/-- The actual deterministically normalized matrix component. The ratio
of cut to total bond dimensions is the reciprocal product of uncut bonds. -/
def normalizedComponent (ends : E → V × V) (d : E → ℕ) (bulk selected : V → Bool)
    (cut : Terminal bulk → Bool) (x : (v : V) → LocalIndex ends d v → Bool → ℝ) :
    Matrix (Input cut (fun v => LocalIndex ends d v.val))
      (Input cut (fun v => LocalIndex ends d v.val)) ℂ :=
  ((cutDimension ends d (baseCut bulk cut) / totalDimension d : ℝ) : ℂ) •
    component ends d bulk selected cut x

/-- Exact moment scaling of the actual normalized component. -/
theorem normalizedComponent_integral_re (n : ℕ) (ends : E → V × V) (d : E → ℕ)
    (bulk selected : V → Bool) (cut : Terminal bulk → Bool) :
    (∫ x, Matrix.trace (normalizedComponent ends d bulk selected cut x ^ (n + 1))
      ∂tensorEnsemble (LocalIndex ends d)).re =
      cutDimension ends d (baseCut bulk cut) ^ (n + 1) *
        ((∫ x, Matrix.trace (component ends d bulk selected cut x ^ (n + 1))
          ∂tensorEnsemble (LocalIndex ends d)).re / totalDimension d ^ (n + 1)) := by
  unfold normalizedComponent
  simp_rw [smul_pow, Matrix.trace_smul]
  simp only [smul_eq_mul]
  rw [integral_const_mul]
  change (((cutDimension ends d (baseCut bulk cut) / totalDimension d : ℝ) : ℂ) ^ (n + 1) *
    (∫ x, Matrix.trace (component ends d bulk selected cut x ^ (n + 1))
      ∂tensorEnsemble (LocalIndex ends d))).re = _
  rw [← Complex.ofReal_pow]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [div_pow]
  ring

/-- Actual normalized component trace moments under a genuine graph energy
bound, including the cut-dimension prefactor. -/
theorem normalizedComponent_integral_le_of_energy (n : ℕ) (ends : E → V × V)
    (d : E → ℕ) (w : E → ℝ) (χ : ℝ) (hχ : 1 ≤ χ)
    (hd : ∀ e, (d e : ℝ) = χ ^ w e)
    (bulk selected : V → Bool) (hsub : ∀ v, selected v = true → bulk v = true)
    (cut : Terminal bulk → Bool) (L : ℝ)
    (henergy : ∀ label : V → Perm (Fin (n + 1)),
      (∀ v, CenteredNetworkReplica.allowed selected (fun _ => true)
        (cutPins (n + 1) bulk cut) v (label v)) → L ≤ graphEnergy ends w label) :
    (∫ x, Matrix.trace (normalizedComponent ends d bulk selected cut x ^ (n + 1))
      ∂tensorEnsemble (LocalIndex ends d)).re ≤
      cutDimension ends d (baseCut bulk cut) ^ (n + 1) *
        (((n + 1).factorial : ℝ) ^ Fintype.card V * χ ^ (-L)) := by
  rw [normalizedComponent_integral_re]
  apply mul_le_mul_of_nonneg_left
    (component_integral_le_of_energy n ends d w χ hχ hd bulk selected hsub cut L henergy)
  apply pow_nonneg
  unfold cutDimension
  apply Finset.prod_nonneg
  intro e _
  split_ifs <;> positivity

/-- The actual normalized even trace moment of every nonempty local
centered component has the strong `ell * gap` decay. The gap is a genuine
half-network graph cut gap, not an assumed random-matrix estimate. -/
theorem normalizedComponent_even_moment_le (ℓ : ℕ) (hℓ : 0 < ℓ)
    (ends : E → V × V) (d : E → ℕ) (w : E → ℝ) (χ : ℝ) (hχ : 1 ≤ χ)
    (hd : ∀ e, (d e : ℝ) = χ ^ w e) (hw : ∀ e, 0 ≤ w e)
    (bulk selected : V → Bool) (hsub : ∀ v, selected v = true → bulk v = true)
    (cut : Terminal bulk → Bool) (marked : V) (hmarked : selected marked = true)
    (gap : ℝ)
    (hmin : ∀ c, BooleanBoundaryFeasible (cutBoundary bulk cut) c →
      Triway.cutCost ends w (baseCut bulk cut) ≤ Triway.cutCost ends w c)
    (hgap : ∀ c, BooleanBoundaryFeasible (cutBoundary bulk cut) c → c ≠ baseCut bulk cut →
      Triway.cutCost ends w (baseCut bulk cut) + gap ≤ Triway.cutCost ends w c) :
    (∫ x, Matrix.trace (normalizedComponent ends d bulk selected cut x ^ (2 * ℓ))
      ∂tensorEnsemble (LocalIndex ends d)).re ≤
      ((2 * ℓ).factorial : ℝ) ^ Fintype.card V *
        cutDimension ends d (baseCut bulk cut) * χ ^ (-(ℓ : ℝ) * gap) := by
  let C₀ := Triway.cutCost ends w (baseCut bulk cut)
  let L : ℝ := ((2 * ℓ - 1 : ℕ) : ℝ) * C₀ + (ℓ : ℝ) * gap
  have hn : 2 * ℓ - 1 + 1 = 2 * ℓ := by omega
  have HE : ∀ label : V → Perm (Fin (2 * ℓ - 1 + 1)),
      (∀ v, CenteredNetworkReplica.allowed selected (fun _ => true)
        (cutPins (2 * ℓ - 1 + 1) bulk cut) v (label v)) → L ≤ graphEnergy ends w label := by
    rw [hn]
    intro label hl
    exact component_energy_gap ℓ hℓ ends w bulk selected hsub cut marked hmarked label hl
      gap hw hmin hgap
  have HM := normalizedComponent_integral_le_of_energy (2 * ℓ - 1) ends d w χ hχ hd
    bulk selected hsub cut L HE
  rw [hn] at HM
  have hχ0 : 0 < χ := lt_of_lt_of_le zero_lt_one hχ
  have HC : cutDimension ends d (baseCut bulk cut) = χ ^ C₀ :=
    cutDimension_eq_rpow ends d w χ hχ0 hd (baseCut bulk cut)
  have hcast : ((2 * ℓ - 1 : ℕ) : ℝ) = (2 * ℓ : ℕ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have Hexp : C₀ * ((2 * ℓ : ℕ) : ℝ) + -L = C₀ + (-(ℓ : ℝ) * gap) := by
    dsimp [L]
    rw [hcast]
    ring
  refine HM.trans_eq ?_
  rw [HC, ← Real.rpow_mul_natCast hχ0.le]
  calc
    χ ^ (C₀ * ((2 * ℓ : ℕ) : ℝ)) *
        (((2 * ℓ).factorial : ℝ) ^ Fintype.card V * χ ^ (-L)) =
      ((2 * ℓ).factorial : ℝ) ^ Fintype.card V *
        χ ^ (C₀ * ((2 * ℓ : ℕ) : ℝ) + -L) := by
      rw [Real.rpow_add hχ0]
      ring
    _ = _ := by rw [Hexp, Real.rpow_add hχ0]; ring

/-- Strict uniqueness of the actual half-network graph cut gives one
positive gap working for every actual centered component and replica order. -/
theorem exists_uniform_normalized_even_moment_bound
    (ends : E → V × V) (w : E → ℝ) (bulk : V → Bool) (cut : Terminal bulk → Bool)
    (hw : ∀ e, 0 ≤ w e)
    (hmin : ∀ c, BooleanBoundaryFeasible (cutBoundary bulk cut) c →
      Triway.cutCost ends w (baseCut bulk cut) ≤ Triway.cutCost ends w c)
    (hunique : ∀ c, BooleanBoundaryFeasible (cutBoundary bulk cut) c →
      Triway.cutCost ends w c = Triway.cutCost ends w (baseCut bulk cut) → c = baseCut bulk cut) :
    ∃ gap : ℝ, 0 < gap ∧ ∀ (ℓ : ℕ), 0 < ℓ → ∀ (d : E → ℕ) (χ : ℝ), 1 ≤ χ →
      (∀ e, (d e : ℝ) = χ ^ w e) → ∀ selected : V → Bool,
      (∀ v, selected v = true → bulk v = true) → ∀ marked : V, selected marked = true →
      (∫ x, Matrix.trace (normalizedComponent ends d bulk selected cut x ^ (2 * ℓ))
        ∂tensorEnsemble (LocalIndex ends d)).re ≤
        ((2 * ℓ).factorial : ℝ) ^ Fintype.card V *
          cutDimension ends d (baseCut bulk cut) * χ ^ (-(ℓ : ℝ) * gap) := by
  obtain ⟨gap, hg, hgap⟩ := exists_boolean_boundary_positive_gap
    (cutBoundary bulk cut) (fun c => Triway.cutCost ends w c) (baseCut bulk cut) hmin hunique
  refine ⟨gap, hg, ?_⟩
  intro ℓ hℓ d χ hχ hd selected hsub marked hm
  exact normalizedComponent_even_moment_le ℓ hℓ ends d w χ hχ hd hw bulk selected
    hsub cut marked hm gap hmin hgap

#print axioms component_trace_integral_re
#print axioms component_normalized_integral
#print axioms component_integral_le_of_energy
#print axioms cutDimension_eq_rpow
#print axioms normalizedComponent_integral_re
#print axioms normalizedComponent_integral_le_of_energy
#print axioms normalizedComponent_even_moment_le
#print axioms exists_uniform_normalized_even_moment_bound
end
end ReflectedEntropy.CutGramMoment
