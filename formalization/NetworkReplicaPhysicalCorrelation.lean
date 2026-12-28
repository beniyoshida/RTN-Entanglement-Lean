import CenteredNetworkDualMoment
import NetworkReplicaPairing
import PurificationTaylor

/-! # Actual normalized physical dual correlation

Boundary regrouping, realignment and scalar bond normalization identify the
physical pairing with the genuine graph Wick correlation. The leading
coefficient is therefore one under the proved cut geometry.
-/
namespace ReflectedEntropy.NetworkReplicaPhysicalCorrelation
noncomputable section
open MeasureTheory Equiv Matrix Filter TensorContractions TensorNetworkWick NetworkReplicaGraph
  ThreeBoundarySewing GraphBoundarySewing CenteredNetworkPhysicalRank NetworkBoundaryReindex
  NetworkReplicaDualMatrix NetworkReplicaDualLimit NetworkReplicaDualEnsemble
  CenteredNetworkNormalization CenteredNetworkDualMoment NetworkReplicaPairing
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable Classical.decEq
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000
set_option synthInstance.maxSize 1024
set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [Fintype E]

/-- Actual raw physical A/B reduced matrix before bond normalization. -/
def rawPhysical (ends : E → V × V) (d : E → ℕ) (bulk : V → Bool)
    (region : Terminal bulk → Triway.Region)
    (x : (v : V) → LocalIndex ends d v → Bool → ℝ) :=
  ReflectedState.partialTraceRight (groupedDouble ends d bulk region (NetworkReplicaDualSewing.rawLocal ends d bulk x))

def normalizedRaw (ends : E → V × V) (d : E → ℕ) (bulk : V → Bool)
    (region : Terminal bulk → Triway.Region)
    (x : (v : V) → LocalIndex ends d v → Bool → ℝ) :=
  ((bondDimension d)⁻¹ : ℂ) • rawPhysical ends d bulk region x

theorem rawPhysical_eq_submatrix (ends : E → V × V) (d : E → ℕ) (bulk : V → Bool)
    (region : Terminal bulk → Triway.Region)
    (x : (v : V) → LocalIndex ends d v → Bool → ℝ) :
    rawPhysical ends d bulk region x =
      (rawDensity ends d bulk (retainRegion region) x).submatrix
        (retainedEquiv region (fun t => LocalIndex ends d t.val))
        (retainedEquiv region (fun t => LocalIndex ends d t.val)) :=
  partialTrace_grouped region (openDouble ends d bulk (NetworkReplicaDualSewing.rawLocal ends d bulk x))

theorem submatrix_pow_equiv {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (M : Matrix A A ℂ) (e : B ≃ A) (k : ℕ) :
    M.submatrix e e ^ k = (M ^ k).submatrix e e := by
  induction k with
  | zero => simp only [pow_zero, Matrix.submatrix_one_equiv]
  | succ k ih => rw [pow_succ, ih, Matrix.submatrix_mul_equiv, ← pow_succ]

theorem trace_submatrix_equiv {A B : Type*} [Fintype A] [Fintype B]
    (M : Matrix A A ℂ) (e : B ≃ A) : Matrix.trace (M.submatrix e e) = Matrix.trace M :=
  Equiv.sum_comp e (fun a => M a a)

theorem pairing_smul {A B : Type*} [Fintype A] [Fintype B]
    (a b : ℂ) (C D : Matrix A B ℂ) :
    pairing (a • C) (b • D) = a * star b * pairing C D := by
  simp only [pairing, Matrix.smul_apply, smul_eq_mul, StarMul.star_mul,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem rawPhysical_pairing (k : ℕ) (ends : E → V × V) (d : E → ℕ)
    (bulk U : V → Bool) (region : Terminal bulk → Triway.Region)
    (x : (v : V) → LocalIndex ends d v → Bool → ℝ) :
    pairing (Realignment.realign (rawPhysical ends d bulk region x ^ k))
      (Realignment.realign (physicalComponent ends d bulk U region x)) =
      Matrix.trace (rawDensity ends d bulk (retainRegion region) x ^ k *
        componentDensity ends d bulk U (retainRegion region) x) := by
  rw [rawPhysical_eq_submatrix, physicalComponent_eq_submatrix, submatrix_pow_equiv]
  have hH : (componentDensity ends d bulk U (retainRegion region) x).IsHermitian :=
    CutGramHermitian.component_isHermitian ends d bulk U (retainRegion region) x
  rw [pairing_realign_eq_trace _ _ (hH.submatrix _), Matrix.submatrix_mul_equiv]
  exact trace_submatrix_equiv _ _

/-- Exact physical pairing with every genuine raw replica power. -/
theorem normalizedRaw_pairing (k : ℕ) (ends : E → V × V) (d : E → ℕ)
    (bulk U : V → Bool) (region : Terminal bulk → Triway.Region)
    (x : (v : V) → LocalIndex ends d v → Bool → ℝ) :
    pairing (Realignment.realign (normalizedRaw ends d bulk region x ^ k))
      (normalizedCoefficient ends d bulk U region x) =
      (((bondDimension d)⁻¹ : ℂ) ^ (k + 1)) *
        Matrix.trace (rawDensity ends d bulk (retainRegion region) x ^ k *
          componentDensity ends d bulk U (retainRegion region) x) := by
  unfold normalizedRaw normalizedCoefficient
  rw [smul_pow]
  have hr : Realignment.realign (((bondDimension d)⁻¹ : ℂ) ^ k • rawPhysical ends d bulk region x ^ k) =
      (((bondDimension d)⁻¹ : ℂ) ^ k) • Realignment.realign (rawPhysical ends d bulk region x ^ k) := rfl
  have hs : star (((bondDimension d)⁻¹ : ℂ)) = ((bondDimension d)⁻¹ : ℂ) := by simp
  rw [hr, pairing_smul, hs, rawPhysical_pairing, pow_succ]

/-- The original product of bond powers is exactly the physical scalar
normalization, without an unproved asymptotic normalization factor. -/
theorem bond_scalar_division (d : E → ℕ) (k : ℕ) (z : ℂ) :
    (((bondDimension d)⁻¹ : ℂ) ^ k) * z = z / (∏ e, (d e : ℂ) ^ k) := by
  simp only [bondDimension, Complex.ofReal_prod, Complex.ofReal_natCast,
    ← Finset.prod_pow, inv_pow, div_eq_mul_inv]
  ring

theorem normalizedRaw_pairing_integrable (k : ℕ) (ends : E → V × V) (d : E → ℕ)
    (bulk U : V → Bool) (region : Terminal bulk → Triway.Region) :
    Integrable (fun x => pairing (Realignment.realign (normalizedRaw ends d bulk region x ^ k))
      (normalizedCoefficient ends d bulk U region x)) (tensorEnsemble (LocalIndex ends d)) := by
  have H := (trace_power_component_integrable k ends d bulk U (retainRegion region)).const_mul
    (((bondDimension d)⁻¹ : ℂ) ^ (k + 1))
  exact H.congr (Filter.Eventually.of_forall (fun x => (normalizedRaw_pairing k ends d bulk U region x).symm))

/-- Leading coefficient one for the actual normalized physical raw-power
correlation, with no assumed expectation bound. -/
theorem normalizedRaw_pairing_tendsto_one (k : ℕ)
    (ends : E → V × V) (w : E → ℝ)
    (boundary internalBoundary : V → Option Bool) (U base : V → Bool)
    (a : (V → Bool) → ℝ) (n : ℝ)
    (hgeo : DualDiagramAsymptotics.Geometry ends w boundary internalBoundary U base a n)
    (region : Terminal (bulk boundary) → Triway.Region)
    (hretain : retainRegion region = retain boundary)
    {I : Type*} (l : Filter I) (χ : I → ℝ) (hχ : Tendsto χ l atTop)
    (d : I → E → ℕ) (hd : ∀ i e, (d i e : ℝ) = χ i ^ w e)
    (hχpos : ∀ i, 0 < χ i) :
    Tendsto (fun i => (χ i ^ ((k : ℝ) * Triway.cutCost ends w base + Triway.cutCost ends w U) : ℝ) *
      (∫ x, pairing (Realignment.realign (normalizedRaw ends (d i) (bulk boundary) region x ^ (k + 1)))
        (normalizedCoefficient ends (d i) (bulk boundary) U region x)
          ∂tensorEnsemble (LocalIndex ends (d i)))) l (𝓝 (1 : ℂ)) := by
  have H := normalized_trace_tendsto_one (k + 1) (by omega) ends w boundary internalBoundary U base a n hgeo
    l χ hχ d hd hχpos
  apply H.congr'
  filter_upwards [] with i
  simp only [Fintype.card_fin, Nat.add_sub_cancel] at *
  congr 1
  have HI : (∫ x, pairing (Realignment.realign (normalizedRaw ends (d i) (bulk boundary) region x ^ (k + 1)))
      (normalizedCoefficient ends (d i) (bulk boundary) U region x)
        ∂tensorEnsemble (LocalIndex ends (d i))) =
      (((bondDimension (d i))⁻¹ : ℂ) ^ ((k + 1) + 1)) *
        (∫ x, Matrix.trace (rawDensity ends (d i) (bulk boundary) (retain boundary) x ^ (k + 1) *
          componentDensity ends (d i) (bulk boundary) U (retain boundary) x)
            ∂tensorEnsemble (LocalIndex ends (d i))) := by
    simp_rw [normalizedRaw_pairing]
    rw [hretain]
    exact integral_const_mul _ _
  rw [HI, bond_scalar_division]

#print axioms rawPhysical_eq_submatrix
#print axioms submatrix_pow_equiv
#print axioms trace_submatrix_equiv
#print axioms pairing_smul
#print axioms rawPhysical_pairing
#print axioms normalizedRaw_pairing
#print axioms bond_scalar_division
#print axioms normalizedRaw_pairing_integrable
#print axioms normalizedRaw_pairing_tendsto_one
end
end ReflectedEntropy.NetworkReplicaPhysicalCorrelation
