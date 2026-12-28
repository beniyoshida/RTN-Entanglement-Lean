import CenteredNetworkComparison
import NetworkReplicaPhysicalCorrelation

/-! # Actual one- and two-copy Gaussian normalization

The mean trace is exactly one.  The purity is the finite Boolean-cut sum,
obtained from the genuine one- and two-copy Gaussian Wick identities.
No spectral flatness, high Gram moments, polynomial tail or small-ball
estimate is used in these proofs.
-/
namespace ReflectedEntropy.CanonicalTwoCopy
noncomputable section
open MeasureTheory Equiv Matrix TensorContractions TensorNetworkWick NetworkReplicaGraph
  NetworkReplicaSewing NetworkReplicaDualSewing NetworkReplicaDualMatrix
  NetworkReplicaDualEnsemble NetworkReplicaDualLimit CenteredNetworkTwoReplica
  CenteredNetworkNormalization CenteredNetworkComparison CenteredNetworkWick
  NetworkReplicaPhysicalCorrelation ReflectedState PermutationLength
open scoped BigOperators
attribute [local instance] Classical.propDecidable
local instance (priority := 3000) finOneDecidableEq : DecidableEq (Fin 1) := Classical.decEq _
local instance (priority := 3000) finTwoDecidableEq : DecidableEq (Fin 2) := Classical.decEq _
set_option maxHeartbeats 150000
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [Fintype E]

/-- Sewing the actual raw matrix trace gives the raw graph Wick observable. -/
theorem raw_trace_power_observable (k : ℕ) (ends : E → V × V) (d : E → ℕ)
    (boundary : V → Option Bool)
    (x : (v : V) → LocalIndex ends d v → Bool → ℝ) :
    Matrix.trace (rawDensity ends d (bulk boundary) (retain boundary) x ^ (k + 1)) =
      boundaryReplicaObservable ends d (bulk boundary)
        (twist boundary ((finRotate (k + 1))⁻¹)) x := by
  unfold rawDensity
  rw [CutGramMatrix.trace_cutMatrix_power, partialTrace_twist]
  exact raw_matrixReplica_eq_boundaryObservable ends d (bulk boundary) _ x

/-- Raw trace powers of every positive integer order are genuinely integrable. -/
theorem raw_trace_power_integrable (k : ℕ) (ends : E → V × V) (d : E → ℕ)
    (boundary : V → Option Bool) :
    Integrable (fun x => Matrix.trace
      (rawDensity ends d (bulk boundary) (retain boundary) x ^ (k + 1)))
      (tensorEnsemble (LocalIndex ends d)) := by
  simp_rw [raw_trace_power_observable]
  convert boundaryReplicaObservable_integrable (α := Fin (k + 1)) ends d
    (bulk boundary) (twist boundary ((finRotate (k + 1))⁻¹)) using 1
  congr 1
  exact Subsingleton.elim _ _

/-- The actual unnormalized first Gaussian moment is the product of bond dimensions. -/
theorem expected_raw_trace (ends : E → V × V) (d : E → ℕ)
    (boundary : V → Option Bool) :
    (∫ x, Matrix.trace (rawDensity ends d (bulk boundary) (retain boundary) x)
      ∂tensorEnsemble (LocalIndex ends d)) = (bondDimension d : ℂ) := by
  have H := boundaryReplicaObservable_wick ends d (bulk boundary)
    (twist boundary ((finRotate 1)⁻¹))
  have HE : ∀ x, Matrix.trace (rawDensity ends d (bulk boundary) (retain boundary) x) =
      boundaryReplicaObservable ends d (bulk boundary)
        (twist boundary ((finRotate 1)⁻¹)) x := by
    intro x
    simpa only [zero_add, pow_one] using raw_trace_power_observable 0 ends d boundary x
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall HE)) ?_
  have H' : (∫ x, boundaryReplicaObservable ends d (bulk boundary)
      (twist boundary ((finRotate 1)⁻¹)) x ∂tensorEnsemble (LocalIndex ends d)) =
      ∑ label : V → Perm (Fin 1), boundaryWeight (bulk boundary)
        (twist boundary ((finRotate 1)⁻¹)) label * ∏ e, (d e : ℂ) ^
        fullCycleCount (label (ends e).2 * (label (ends e).1)⁻¹) := by
    refine Eq.trans ?_ H
    apply congrArg (fun μ : Measure ((v : V) → LocalIndex ends d v → Bool → ℝ) =>
      ∫ x, boundaryReplicaObservable ends d (bulk boundary)
        (twist boundary ((finRotate 1)⁻¹)) x ∂μ)
    exact congrArg (@tensorEnsemble V _ (LocalIndex ends d)) (Subsingleton.elim _ _)
  refine H'.trans ?_
  have hp : ∀ σ : Perm (Fin 1), σ = 1 := fun _ => Subsingleton.elim _ _
  have hc : fullCycleCount (1 : Perm (Fin 1)) = 1 := by
    have HH := cayleyLength_add_fullCycleCount (1 : Perm (Fin 1))
    simpa only [cayleyLength_one, zero_add, Fintype.card_fin] using HH
  rw [Finset.sum_eq_single (fun _ => (1 : Perm (Fin 1)))]
  · have Hbw : boundaryWeight (bulk boundary) (twist boundary ((finRotate 1)⁻¹))
        (fun _ => (1 : Perm (Fin 1))) = 1 := by
      rw [boundaryWeight_eq_indicator, if_pos]
      intro v _
      exact (hp _).symm
    rw [Hbw, one_mul]
    simp only [inv_one, mul_one, hc, pow_one, bondDimension, Complex.ofReal_prod,
      Complex.ofReal_natCast]
  · intro label _ hne
    exact False.elim (hne (Subsingleton.elim _ _))
  · intro hn
    exact False.elim (hn (Finset.mem_univ _))

/-- Deterministic normalized-bond scalar has nonzero denominator for positive dimensions. -/
theorem bondDimension_pos (d : E → ℕ) (hd : ∀ e, 0 < d e) :
    0 < bondDimension d := by
  apply Finset.prod_pos
  intro e _
  exact_mod_cast hd e

/-- The mean trace of the actual normalized raw reduced matrix is exactly one. -/
theorem expected_normalizedRaw_trace (ends : E → V × V) (d : E → ℕ)
    (hd : ∀ e, 0 < d e) (boundary : V → Option Bool) :
    (∫ x, Matrix.trace (normalizedRawDensity ends d boundary x)
      ∂tensorEnsemble (LocalIndex ends d)) = 1 := by
  simp only [normalizedRawDensity, Matrix.trace_smul, smul_eq_mul]
  rw [integral_const_mul, expected_raw_trace]
  exact inv_mul_cancel₀ (by exact_mod_cast ne_of_gt (bondDimension_pos d hd))

/-- The actual first normalized trace is integrable. -/
theorem normalizedRaw_trace_integrable (ends : E → V × V) (d : E → ℕ)
    (boundary : V → Option Bool) :
    Integrable (fun x => Matrix.trace (normalizedRawDensity ends d boundary x))
      (tensorEnsemble (LocalIndex ends d)) := by
  have H := (raw_trace_power_integrable 0 ends d boundary).const_mul
    ((bondDimension d)⁻¹ : ℂ)
  simpa only [zero_add, pow_one, normalizedRawDensity, Matrix.trace_smul, smul_eq_mul] using H

/-- On two letters, moving one letter forces the full swap. -/
theorem moves_last_iff (σ : Perm (Fin 2)) : σ (Fin.last 1) ≠ Fin.last 1 ↔ σ = full := by
  constructor
  · intro h
    apply (derangement_iff σ).mp
    intro r hr
    by_cases he : r = Fin.last 1
    · exact h (he ▸ hr)
    have hh : σ (Fin.last 1) ≠ σ r := fun ht => he (σ.injective ht).symm
    have hs := (σ (Fin.last 1)).isLt
    have hl := (Fin.last 1).isLt
    have hrr := r.isLt
    have hv : (σ (Fin.last 1) : ℕ) ≠ (Fin.last 1 : Fin 2) := fun ht => h (Fin.ext ht)
    have hv' : (σ (Fin.last 1) : ℕ) ≠ (r : ℕ) := fun ht => hh (by simpa [hr] using Fin.ext ht)
    omega
  · rintro rfl
    exact full_moves _

/-- If a permutation of two letters fixes the last letter, it is identity. -/
theorem fixes_last_iff (σ : Perm (Fin 2)) : σ (Fin.last 1) = Fin.last 1 ↔ σ = 1 := by
  constructor
  · intro h
    ext r
    by_cases he : r = Fin.last 1
    · have hv := congrArg Fin.val h
      simpa [he] using hv
    have hh : σ r ≠ Fin.last 1 := fun ht => he (σ.injective (ht.trans h.symm))
    have hs := (σ r).isLt
    have hr := r.isLt
    have hv : (σ r : ℕ) ≠ (Fin.last 1 : Fin 2) := fun ht => hh (Fin.ext ht)
    have hv' : (r : ℕ) ≠ (Fin.last 1 : Fin 2) := fun ht => he (Fin.ext ht)
    change (σ r : ℕ) = (r : ℕ)
    omega
  · rintro rfl
    rfl

/-- Each raw/component two-copy Gaussian correlation has one genuine diagram. -/
theorem dual_allowed_iff_canonical (boundary : V → Option Bool) (U : V → Bool)
    (hU : FiniteCutGap.BooleanBoundaryFeasible boundary U) (v : V) (σ : Perm (Fin 2)) :
    CenteredNetworkDualReplica.allowed (bulk boundary) U (singletonTag 1) true
      (twist boundary full) v σ ↔ σ = canonical U v := by
  cases hb : boundary v with
  | none =>
    have HP := CenteredNetworkSingleBlock.preserves_singleton_iff
      (singletonTag 1) true (Fin.last 1) (singletonTag_fiber 1) σ
    cases hu : U v <;>
      simp [CenteredNetworkDualReplica.allowed, bulk, hb,
        CenteredNetworkSingleBlock.dualAllowed, hu, HP, canonical,
        fixes_last_iff, moves_last_iff] <;>
      first | exact fixes_last_iff σ | exact moves_last_iff σ
  | some b =>
    have hu := hU v b hb
    cases b <;> simp [CenteredNetworkDualReplica.allowed, bulk, twist, canonical, hb, hu]

/-- Exact genuine raw/component correlation equals the component's second moment. -/
theorem expected_raw_component_trace (ends : E → V × V) (d : E → ℕ)
    (boundary : V → Option Bool) (U : V → Bool)
    (hU : FiniteCutGap.BooleanBoundaryFeasible boundary U) :
    (∫ x, Matrix.trace (rawDensity ends d (bulk boundary) (retain boundary) x *
      componentDensity ends d (bulk boundary) U (retain boundary) x)
        ∂tensorEnsemble (LocalIndex ends d)) =
      ∏ e, (d e : ℂ) ^ (if U (ends e).1 = U (ends e).2 then 2 else 1) := by
  have HE : ∀ x, Matrix.trace (rawDensity ends d (bulk boundary) (retain boundary) x *
      componentDensity ends d (bulk boundary) U (retain boundary) x) =
      CenteredNetworkDualReplica.observable ends d (bulk boundary) U (singletonTag 1) true
        (twist boundary full) x := by
    intro x
    simpa only [pow_one, partialTrace_twist, full] using
      trace_power_component 1 ends d (bulk boundary) U (retain boundary) x
  simp_rw [HE]
  rw [CenteredNetworkDualReplica.observable_wick]
  rw [Finset.sum_eq_single (canonical U)]
  · have HP : (∏ v, if CenteredNetworkDualReplica.allowed (bulk boundary) U
        (singletonTag 1) true (twist boundary full) v (canonical U v) then (1 : ℂ) else 0) = 1 := by
      apply Finset.prod_eq_one
      intro v _
      exact if_pos ((dual_allowed_iff_canonical boundary U hU v _).mpr rfl)
    rw [HP, one_mul]
    exact Finset.prod_congr rfl (fun e _ => by rw [canonical_edge_count])
  · intro label _ hne
    obtain ⟨v, hv⟩ := Function.ne_iff.mp hne
    have hn : ¬ CenteredNetworkDualReplica.allowed (bulk boundary) U
        (singletonTag 1) true (twist boundary full) v (label v) :=
      fun h => hv ((dual_allowed_iff_canonical boundary U hU v _).mp h)
    have HP : (∏ v, if CenteredNetworkDualReplica.allowed (bulk boundary) U
        (singletonTag 1) true (twist boundary full) v (label v) then (1 : ℂ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ v) (if_neg hn)
    rw [HP, zero_mul]
  · intro hn
    exact False.elim (hn (Finset.mem_univ _))


/-- Actual raw reduced matrices are Hermitian. -/
theorem normalizedRaw_isHermitian (ends : E → V × V) (d : E → ℕ)
    (boundary : V → Option Bool)
    (x : (v : V) → LocalIndex ends d v → Bool → ℝ) :
    (normalizedRawDensity ends d boundary x).IsHermitian := by
  have H : (rawDensity ends d (bulk boundary) (retain boundary) x).IsHermitian :=
    CutGramMatrix.partialTrace_isHermitian _ _
      (NetworkReplicaHermitian.raw_openDouble_isHermitian ends d (bulk boundary) x)
  unfold normalizedRawDensity
  change (_ • rawDensity ends d (bulk boundary) (retain boundary) x)ᴴ = _
  rw [Matrix.conjTranspose_smul, H]
  simp

/-- Trace-square is the true Frobenius square, without a spectral hypothesis. -/
theorem normalizedRaw_trace_square (ends : E → V × V) (d : E → ℕ)
    (boundary : V → Option Bool)
    (x : (v : V) → LocalIndex ends d v → Bool → ℝ) :
    Matrix.trace (normalizedRawDensity ends d boundary x ^ 2) =
      (frobeniusSq (normalizedRawDensity ends d boundary x) : ℂ) := by
  have H := normalizedRaw_isHermitian ends d boundary x
  have HE : normalizedRawDensity ends d boundary x ^ 2 =
      normalizedRawDensity ends d boundary x * (normalizedRawDensity ends d boundary x)ᴴ := by
    rw [H, pow_two]
  exact (congrArg Matrix.trace HE).trans (trace_gram _)

/-- The normalized raw/component correlation equals the exact cut power. -/
theorem expected_normalized_correlation (ends : E → V × V) (d : E → ℕ)
    (boundary : V → Option Bool) (U : V → Bool)
    (hU : FiniteCutGap.BooleanBoundaryFeasible boundary U)
    (w : E → ℝ) (χ : ℝ) (hχ : 0 < χ) (hd : ∀ e, (d e : ℝ) = χ ^ w e) :
    (∫ x, Matrix.trace (normalizedRawDensity ends d boundary x *
      normalizedDensity ends d boundary U x)
        ∂tensorEnsemble (LocalIndex ends d)) = (χ ^ (-Triway.cutCost ends w U) : ℝ) := by
  rw [← expected_normalized_frobeniusSq ends d boundary U hU w χ hχ hd]
  simp only [normalizedRawDensity, normalizedDensity, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul, frobeniusSq_smul]
  rw [integral_const_mul, integral_const_mul, expected_raw_component_trace ends d boundary U hU,
    integral_const_mul, CenteredNetworkFrobenius.expected_frobeniusSq ends d boundary U hU]
  simp only [Complex.normSq_inv, Complex.normSq_ofReal, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_prod,
    Complex.ofReal_pow, Complex.ofReal_natCast]
  ring

/-- Correlations used in the finite purity expansion are genuinely integrable. -/
theorem normalized_correlation_integrable (ends : E → V × V) (d : E → ℕ)
    (boundary : V → Option Bool) (U : V → Bool) :
    Integrable (fun x => Matrix.trace (normalizedRawDensity ends d boundary x *
      normalizedDensity ends d boundary U x)) (tensorEnsemble (LocalIndex ends d)) := by
  have H := (trace_power_component_integrable 1 ends d (bulk boundary) U (retain boundary)).const_mul
    ((bondDimension d)⁻¹ : ℂ)
  have H' := H.const_mul ((bondDimension d)⁻¹ : ℂ)
  simpa only [pow_one, normalizedRawDensity, normalizedDensity, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] using H'

/-- The true raw purity is a finite sum of its raw/component correlations. -/
theorem normalizedRaw_purity_expansion (ends : E → V × V) (d : E → ℕ)
    (boundary : V → Option Bool)
    (x : (v : V) → LocalIndex ends d v → Bool → ℝ) :
    Matrix.trace (normalizedRawDensity ends d boundary x ^ 2) =
      ∑ flags : Flags boundary, Matrix.trace (normalizedRawDensity ends d boundary x *
        normalizedDensity ends d boundary (componentRegion boundary flags) x) := by
  calc
    _ = Matrix.trace (normalizedRawDensity ends d boundary x *
        ∑ flags : Flags boundary, normalizedDensity ends d boundary (componentRegion boundary flags) x) := by
      rw [← normalizedRawDensity_expansion, pow_two]
    _ = _ := by rw [Matrix.mul_sum, Matrix.trace_sum]

/-- Actual raw purity is integrable by the finite Gaussian correlation expansion. -/
theorem normalizedRaw_frobenius_integrable (ends : E → V × V) (d : E → ℕ)
    (boundary : V → Option Bool) :
    Integrable (fun x => frobeniusSq (normalizedRawDensity ends d boundary x))
      (tensorEnsemble (LocalIndex ends d)) := by
  have H := integrable_finset_sum Finset.univ (fun flags _ =>
    normalized_correlation_integrable ends d boundary (componentRegion boundary flags))
  have H' : Integrable (fun x => (frobeniusSq (normalizedRawDensity ends d boundary x) : ℂ))
      (tensorEnsemble (LocalIndex ends d)) := by
    apply H.congr
    filter_upwards [] with x
    exact (normalizedRaw_purity_expansion ends d boundary x).symm.trans
      (normalizedRaw_trace_square ends d boundary x)
  simpa only [Complex.ofReal_re] using H'.re

/-- Exact two-copy raw purity: every Boolean bulk flag contributes one cut diagram. -/
theorem expected_normalizedRaw_frobeniusSq (ends : E → V × V) (d : E → ℕ)
    (boundary : V → Option Bool) (w : E → ℝ) (χ : ℝ) (hχ : 0 < χ)
    (hd : ∀ e, (d e : ℝ) = χ ^ w e) :
    (∫ x, frobeniusSq (normalizedRawDensity ends d boundary x)
      ∂tensorEnsemble (LocalIndex ends d)) =
        ∑ flags : Flags boundary, χ ^ (-Triway.cutCost ends w (componentRegion boundary flags)) := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [← normalizedRaw_trace_square, normalizedRaw_purity_expansion]
  rw [integral_finset_sum Finset.univ (fun flags _ =>
    normalized_correlation_integrable ends d boundary (componentRegion boundary flags))]
  simp_rw [expected_normalized_correlation ends d boundary _
    (componentRegion_feasible boundary _) w χ hχ hd]
  simp only [Complex.ofReal_sum]

/-- The exact leading purity constant is one; every other cut is suppressed by the graph gap. -/
theorem scaled_normalizedRaw_purity_bound (ends : E → V × V) (d : E → ℕ)
    (boundary : V → Option Bool) (base : V → Bool)
    (hb : FiniteCutGap.BooleanBoundaryFeasible boundary base)
    (w : E → ℝ) (g χ : ℝ) (hχ : 1 ≤ χ) (hχpos : 0 < χ)
    (hd : ∀ e, (d e : ℝ) = χ ^ w e)
    (hgap : ∀ U, FiniteCutGap.BooleanBoundaryFeasible boundary U → U ≠ base →
      Triway.cutCost ends w base + g ≤ Triway.cutCost ends w U) :
    χ ^ Triway.cutCost ends w base *
      (∫ x, frobeniusSq (normalizedRawDensity ends d boundary x)
        ∂tensorEnsemble (LocalIndex ends d)) ≤
      1 + (((Finset.univ : Finset (Flags boundary)).erase (baseFlags boundary base)).card : ℝ) *
        χ ^ (-g) := by
  rw [expected_normalizedRaw_frobeniusSq ends d boundary w χ hχpos hd, Finset.mul_sum]
  let S := (Finset.univ : Finset (Flags boundary)).erase (baseFlags boundary base)
  have Hbase : χ ^ Triway.cutCost ends w base *
      χ ^ (-Triway.cutCost ends w (componentRegion boundary (baseFlags boundary base))) = 1 := by
    rw [componentRegion_base boundary base hb, ← Real.rpow_add hχpos]
    simp
  have Hsum := Finset.sum_erase_add (Finset.univ : Finset (Flags boundary))
    (fun flags => χ ^ Triway.cutCost ends w base *
      χ ^ (-Triway.cutCost ends w (componentRegion boundary flags)))
    (Finset.mem_univ (baseFlags boundary base))
  rw [← Hsum]
  dsimp only at *
  rw [Hbase]
  have HS : (∑ flags ∈ S, χ ^ Triway.cutCost ends w base *
      χ ^ (-Triway.cutCost ends w (componentRegion boundary flags))) ≤
        (S.card : ℝ) * χ ^ (-g) := by
    calc
      _ ≤ ∑ _flags ∈ S, χ ^ (-g) := by
        apply Finset.sum_le_sum
        intro flags hf
        rw [← Real.rpow_add hχpos]
        apply Real.rpow_le_rpow_of_exponent_le hχ
        have HG := hgap _ (componentRegion_feasible boundary flags) (by
          intro he
          have he' : componentRegion boundary flags =
              componentRegion boundary (baseFlags boundary base) :=
            he.trans (componentRegion_base boundary base hb).symm
          exact (Finset.ne_of_mem_erase hf) (componentRegion_injective boundary he'))
        linarith
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]
  dsimp only [S] at HS
  linarith

#print axioms normalizedRaw_frobenius_integrable
#print axioms expected_normalizedRaw_frobeniusSq
#print axioms scaled_normalizedRaw_purity_bound

#print axioms expected_raw_trace
#print axioms expected_normalizedRaw_trace
#print axioms normalizedRaw_trace_integrable
#print axioms expected_raw_component_trace
end
end ReflectedEntropy.CanonicalTwoCopy
