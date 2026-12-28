import NetworkReplicaPhysicalCorrelation

/-! # Actual purification-polynomial dual correlation

Every positive raw replica contributes the same leading power. Exact
vanishing at zero and value one at one turn their finite coefficient sum
into leading coefficient one, including the actual Taylor polynomial.
-/
namespace ReflectedEntropy.NetworkReplicaTaylorCorrelation
noncomputable section
open MeasureTheory Equiv Matrix Filter Polynomial TensorContractions TensorNetworkWick NetworkReplicaGraph
  ThreeBoundarySewing CenteredNetworkPhysicalRank NetworkBoundaryReindex
  NetworkReplicaDualMatrix NetworkReplicaDualLimit NetworkReplicaDualEnsemble
  CenteredNetworkNormalization CenteredNetworkDualMoment NetworkReplicaPairing NetworkReplicaPhysicalCorrelation
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable Classical.decEq
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000
set_option synthInstance.maxSize 2048
set_option linter.unusedSectionVars false

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

theorem pairing_sum_left {K : Type*} (s : Finset K) (M : K → Matrix A B ℂ) (N : Matrix A B ℂ) :
    pairing (∑ k ∈ s, M k) N = ∑ k ∈ s, pairing (M k) N := by
  simp only [pairing, Matrix.sum_apply, Finset.sum_mul]
  calc
    _ = ∑ i, ∑ k ∈ s, ∑ j, M k i j * star (N i j) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = _ := Finset.sum_comm

theorem pairing_smul_left (s : ℂ) (M N : Matrix A B ℂ) :
    pairing (s • M) N = s * pairing M N := by
  simpa only [one_smul, star_one, mul_one] using pairing_smul s 1 M N

theorem realign_sum {K : Type*} (s : Finset K) (M : K → Matrix (A × B) (A × B) ℂ) :
    Realignment.realign (∑ k ∈ s, M k) = ∑ k ∈ s, Realignment.realign (M k) := by
  ext a b
  simp only [Realignment.realign, Matrix.sum_apply]

theorem realign_smul (s : ℂ) (M : Matrix (A × B) (A × B) ℂ) :
    Realignment.realign (s • M) = s • Realignment.realign M := rfl

/-- Exact positive-power expansion; the zero replica is removed because
it has exactly zero polynomial coefficient. -/
theorem aeval_positive_sum (p : Polynomial ℝ) (hp₀ : p.eval 0 = 0)
    (M : Matrix (A × B) (A × B) ℂ) :
    Polynomial.aeval M p = ∑ k ∈ Finset.range p.natDegree, p.coeff (k + 1) • M ^ (k + 1) := by
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ']
  simp only [Polynomial.coeff_zero_eq_eval_zero, hp₀, zero_smul, add_zero]

theorem positive_coeff_sum (p : Polynomial ℝ) (hp₀ : p.eval 0 = 0) (hp₁ : p.eval 1 = 1) :
    ∑ k ∈ Finset.range p.natDegree, (p.coeff (k + 1) : ℂ) = 1 := by
  have H : ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k = 1 := by
    simpa only [Polynomial.eval_eq_sum_range, one_pow, mul_one] using hp₁
  rw [Finset.sum_range_succ'] at H
  simp only [Polynomial.coeff_zero_eq_eval_zero, hp₀, add_zero] at H
  exact_mod_cast H

theorem pairing_scaled_aeval (p : Polynomial ℝ) (hp₀ : p.eval 0 = 0)
    (r s : ℂ) (M : Matrix (A × B) (A × B) ℂ) (N : Matrix (A × A) (B × B) ℂ) :
    pairing (Realignment.realign (s • Polynomial.aeval (r • M) p)) N =
      ∑ k ∈ Finset.range p.natDegree,
        ((p.coeff (k + 1) : ℂ) * s * r ^ (k + 1)) *
          pairing (Realignment.realign (M ^ (k + 1))) N := by
  rw [aeval_positive_sum p hp₀, Finset.smul_sum, realign_sum, pairing_sum_left]
  apply Finset.sum_congr rfl
  intro k _
  rw [smul_pow]
  have HS : s • (p.coeff (k + 1) • (r ^ (k + 1) • M ^ (k + 1))) =
      ((p.coeff (k + 1) : ℂ) * s * r ^ (k + 1)) • M ^ (k + 1) := by
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
    ring
  rw [HS, realign_smul, pairing_smul_left]

/-- Exact cancellation of the common support-rank power. -/
theorem support_scalar_cancellation (χ C₀ b : ℝ) (hχ : 0 < χ) (k : ℕ) :
    χ ^ (b - C₀ / 2) * (χ ^ (-C₀ / 2) * (χ ^ C₀) ^ (k + 1)) =
      χ ^ ((k : ℝ) * C₀ + b) := by
  rw [← Real.rpow_mul_natCast hχ.le, ← Real.rpow_add hχ, ← Real.rpow_add hχ]
  congr 1
  push_cast
  ring

variable {V E : Type*} [Fintype V] [Fintype E]

/-- The actual physical purification-polynomial coefficient matrix. -/
def physicalPolynomial (p : Polynomial ℝ) (χ C₀ : ℝ)
    (ends : E → V × V) (d : E → ℕ) (bulk : V → Bool)
    (region : Terminal bulk → Triway.Region)
    (x : (v : V) → LocalIndex ends d v → Bool → ℝ) :=
  Realignment.realign (((χ ^ (-C₀ / 2) : ℝ) : ℂ) •
    Polynomial.aeval (((χ ^ C₀ : ℝ) : ℂ) • normalizedRaw ends d bulk region x) p)

/-- Exact normalized scalar witness as the finite positive-replica sum. -/
theorem scaled_physicalPolynomial_pairing (p : Polynomial ℝ) (hp₀ : p.eval 0 = 0)
    (χ C₀ b : ℝ) (hχ : 0 < χ) (ends : E → V × V) (d : E → ℕ)
    (bulk U : V → Bool) (region : Terminal bulk → Triway.Region)
    (x : (v : V) → LocalIndex ends d v → Bool → ℝ) :
    ((χ ^ (b - C₀ / 2) : ℝ) : ℂ) *
      pairing (physicalPolynomial p χ C₀ ends d bulk region x)
        (normalizedCoefficient ends d bulk U region x) =
      ∑ k ∈ Finset.range p.natDegree, (p.coeff (k + 1) : ℂ) *
        (((χ ^ ((k : ℝ) * C₀ + b) : ℝ) : ℂ) *
          pairing (Realignment.realign (normalizedRaw ends d bulk region x ^ (k + 1)))
            (normalizedCoefficient ends d bulk U region x)) := by
  rw [physicalPolynomial, pairing_scaled_aeval p hp₀, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  have H := congrArg (fun y : ℝ => (y : ℂ)) (support_scalar_cancellation χ C₀ b hχ k)
  simp only [Complex.ofReal_mul, Complex.ofReal_pow] at H
  calc
    _ = (p.coeff (k + 1) : ℂ) *
        ((((χ ^ (b - C₀ / 2) : ℝ) : ℂ) * (((χ ^ (-C₀ / 2) : ℝ) : ℂ) * ((χ ^ C₀ : ℝ) : ℂ) ^ (k + 1))) *
          pairing (Realignment.realign (normalizedRaw ends d bulk region x ^ (k + 1)))
            (normalizedCoefficient ends d bulk U region x)) := by ring
    _ = _ := by rw [H]

/-- The actual polynomial pairing is genuinely Gaussian-integrable. -/
theorem physicalPolynomial_pairing_integrable (p : Polynomial ℝ) (hp₀ : p.eval 0 = 0)
    (χ C₀ : ℝ) (ends : E → V × V) (d : E → ℕ)
    (bulk U : V → Bool) (region : Terminal bulk → Triway.Region) :
    Integrable (fun x => pairing (physicalPolynomial p χ C₀ ends d bulk region x)
      (normalizedCoefficient ends d bulk U region x)) (tensorEnsemble (LocalIndex ends d)) := by
  have H := integrable_finset_sum (Finset.range p.natDegree) (fun k _ =>
    (normalizedRaw_pairing_integrable (k + 1) ends d bulk U region).const_mul
      ((p.coeff (k + 1) : ℂ) * ((χ ^ (-C₀ / 2) : ℝ) : ℂ) * ((χ ^ C₀ : ℝ) : ℂ) ^ (k + 1)))
  exact H.congr (Filter.Eventually.of_forall (fun x =>
    (pairing_scaled_aeval p hp₀ ((χ ^ C₀ : ℝ) : ℂ) ((χ ^ (-C₀ / 2) : ℝ) : ℂ)
      (normalizedRaw ends d bulk region x) (normalizedCoefficient ends d bulk U region x)).symm))

/-- Actual Taylor/polynomial correlation has leading coefficient one under
cut geometry; no scalar mean lower bound is assumed. -/
theorem physicalPolynomial_pairing_tendsto_one (p : Polynomial ℝ)
    (hp₀ : p.eval 0 = 0) (hp₁ : p.eval 1 = 1)
    (ends : E → V × V) (w : E → ℝ)
    (boundary internalBoundary : V → Option Bool) (U base : V → Bool)
    (a : (V → Bool) → ℝ) (n : ℝ)
    (hgeo : DualDiagramAsymptotics.Geometry ends w boundary internalBoundary U base a n)
    (region : Terminal (bulk boundary) → Triway.Region)
    (hretain : retainRegion region = retain boundary)
    {I : Type*} (l : Filter I) (χ : I → ℝ) (hχ : Tendsto χ l atTop)
    (d : I → E → ℕ) (hd : ∀ i e, (d i e : ℝ) = χ i ^ w e)
    (hχpos : ∀ i, 0 < χ i) :
    Tendsto (fun i => ((χ i ^ (Triway.cutCost ends w U - Triway.cutCost ends w base / 2) : ℝ) : ℂ) *
      (∫ x, pairing (physicalPolynomial p (χ i) (Triway.cutCost ends w base) ends (d i) (bulk boundary) region x)
        (normalizedCoefficient ends (d i) (bulk boundary) U region x)
          ∂tensorEnsemble (LocalIndex ends (d i)))) l (𝓝 (1 : ℂ)) := by
  have Hterm : ∀ k ∈ Finset.range p.natDegree,
      Tendsto (fun i => (p.coeff (k + 1) : ℂ) *
        (((χ i ^ ((k : ℝ) * Triway.cutCost ends w base + Triway.cutCost ends w U) : ℝ) : ℂ) *
          (∫ x, pairing (Realignment.realign (normalizedRaw ends (d i) (bulk boundary) region x ^ (k + 1)))
            (normalizedCoefficient ends (d i) (bulk boundary) U region x)
              ∂tensorEnsemble (LocalIndex ends (d i))))) l (𝓝 (p.coeff (k + 1) : ℂ)) := by
    intro k _
    simpa only [mul_one] using (normalizedRaw_pairing_tendsto_one k ends w boundary internalBoundary U base a n hgeo
      region hretain l χ hχ d hd hχpos).const_mul (p.coeff (k + 1) : ℂ)
  have H := tendsto_finset_sum (Finset.range p.natDegree) Hterm
  rw [positive_coeff_sum p hp₀ hp₁] at H
  apply H.congr'
  filter_upwards [] with i
  symm
  rw [← integral_const_mul]
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall (fun x =>
    scaled_physicalPolynomial_pairing p hp₀ (χ i) (Triway.cutCost ends w base)
      (Triway.cutCost ends w U) (hχpos i) ends (d i) (bulk boundary) U region x))) ?_
  rw [integral_finset_sum]
  · apply Finset.sum_congr rfl
    intro k _
    rw [integral_const_mul, integral_const_mul]
  · intro k _
    exact ((normalizedRaw_pairing_integrable (k + 1) ends (d i) (bulk boundary) U region).const_mul
      ((χ i ^ ((k : ℝ) * Triway.cutCost ends w base + Triway.cutCost ends w U) : ℝ) : ℂ)).const_mul
        (p.coeff (k + 1) : ℂ)

/-- In particular the constructed arbitrary-order purification Taylor
polynomial satisfies the actual network correlation theorem. -/
theorem taylor_pairing_tendsto_one (a₀ : ℝ) (J : ℕ)
    (ends : E → V × V) (w : E → ℝ)
    (boundary internalBoundary : V → Option Bool) (U base : V → Bool)
    (a : (V → Bool) → ℝ) (n : ℝ)
    (hgeo : DualDiagramAsymptotics.Geometry ends w boundary internalBoundary U base a n)
    (region : Terminal (bulk boundary) → Triway.Region)
    (hretain : retainRegion region = retain boundary)
    {I : Type*} (l : Filter I) (χ : I → ℝ) (hχ : Tendsto χ l atTop)
    (d : I → E → ℕ) (hd : ∀ i e, (d i e : ℝ) = χ i ^ w e)
    (hχpos : ∀ i, 0 < χ i) :
    Tendsto (fun i => ((χ i ^ (Triway.cutCost ends w U - Triway.cutCost ends w base / 2) : ℝ) : ℂ) *
      (∫ x, pairing (physicalPolynomial (PurificationTaylor.scalarPolynomial a₀ J) (χ i)
          (Triway.cutCost ends w base) ends (d i) (bulk boundary) region x)
        (normalizedCoefficient ends (d i) (bulk boundary) U region x)
          ∂tensorEnsemble (LocalIndex ends (d i)))) l (𝓝 (1 : ℂ)) :=
  physicalPolynomial_pairing_tendsto_one _ (PurificationTaylor.scalarPolynomial_zero a₀ J)
    (PurificationTaylor.scalarPolynomial_one a₀ J) ends w boundary internalBoundary U base a n hgeo
    region hretain l χ hχ d hd hχpos

/-- Real scalar mean-relative correlation for the exact physical witness. -/
theorem physicalPolynomial_real_pairing_tendsto_one (p : Polynomial ℝ)
    (hp₀ : p.eval 0 = 0) (hp₁ : p.eval 1 = 1)
    (ends : E → V × V) (w : E → ℝ)
    (boundary internalBoundary : V → Option Bool) (U base : V → Bool)
    (a : (V → Bool) → ℝ) (n : ℝ)
    (hgeo : DualDiagramAsymptotics.Geometry ends w boundary internalBoundary U base a n)
    (region : Terminal (bulk boundary) → Triway.Region)
    (hretain : retainRegion region = retain boundary)
    {I : Type*} (l : Filter I) (χ : I → ℝ) (hχ : Tendsto χ l atTop)
    (d : I → E → ℕ) (hd : ∀ i e, (d i e : ℝ) = χ i ^ w e)
    (hχpos : ∀ i, 0 < χ i) :
    Tendsto (fun i => χ i ^ (Triway.cutCost ends w U - Triway.cutCost ends w base / 2) *
      (∫ x, (pairing (physicalPolynomial p (χ i) (Triway.cutCost ends w base) ends (d i) (bulk boundary) region x)
        (normalizedCoefficient ends (d i) (bulk boundary) U region x)).re
          ∂tensorEnsemble (LocalIndex ends (d i)))) l (𝓝 (1 : ℝ)) := by
  have H := Complex.continuous_re.tendsto 1 |>.comp
    (physicalPolynomial_pairing_tendsto_one p hp₀ hp₁ ends w boundary internalBoundary U base a n hgeo
      region hretain l χ hχ d hd hχpos)
  apply H.congr'
  filter_upwards [] with i
  simp only [Function.comp_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  have HI := integral_re (physicalPolynomial_pairing_integrable p hp₀ (χ i) (Triway.cutCost ends w base)
    ends (d i) (bulk boundary) U region)
  have HI' : (∫ x, (pairing (physicalPolynomial p (χ i) (Triway.cutCost ends w base) ends (d i) (bulk boundary) region x)
      (normalizedCoefficient ends (d i) (bulk boundary) U region x)).re
        ∂tensorEnsemble (LocalIndex ends (d i))) =
      (∫ x, pairing (physicalPolynomial p (χ i) (Triway.cutCost ends w base) ends (d i) (bulk boundary) region x)
        (normalizedCoefficient ends (d i) (bulk boundary) U region x)
          ∂tensorEnsemble (LocalIndex ends (d i))).re := by
    simpa only [RCLike.re_eq_complex_re] using HI
  exact congrArg (fun z => χ i ^ (Triway.cutCost ends w U - Triway.cutCost ends w base / 2) * z) HI'.symm

/-- The required eventual scalar mean lower bound follows from the actual
leading correlation; its positive constant is explicitly one half. -/
theorem physicalPolynomial_pairing_mean_lower (p : Polynomial ℝ)
    (hp₀ : p.eval 0 = 0) (hp₁ : p.eval 1 = 1)
    (ends : E → V × V) (w : E → ℝ)
    (boundary internalBoundary : V → Option Bool) (U base : V → Bool)
    (a : (V → Bool) → ℝ) (n : ℝ)
    (hgeo : DualDiagramAsymptotics.Geometry ends w boundary internalBoundary U base a n)
    (region : Terminal (bulk boundary) → Triway.Region)
    (hretain : retainRegion region = retain boundary)
    {I : Type*} (l : Filter I) (χ : I → ℝ) (hχ : Tendsto χ l atTop)
    (d : I → E → ℕ) (hd : ∀ i e, (d i e : ℝ) = χ i ^ w e)
    (hχpos : ∀ i, 0 < χ i) :
    ∀ᶠ i in l, (1 / 2 : ℝ) * χ i ^ (-(Triway.cutCost ends w U - Triway.cutCost ends w base / 2)) ≤
      |∫ x, (pairing (physicalPolynomial p (χ i) (Triway.cutCost ends w base) ends (d i) (bulk boundary) region x)
        (normalizedCoefficient ends (d i) (bulk boundary) U region x)).re
          ∂tensorEnsemble (LocalIndex ends (d i))| := by
  have H := physicalPolynomial_real_pairing_tendsto_one p hp₀ hp₁ ends w boundary internalBoundary U base a n hgeo
    region hretain l χ hχ d hd hχpos
  have He := H.eventually (eventually_gt_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  filter_upwards [He] with i hi
  have hp : 0 < χ i ^ (Triway.cutCost ends w U - Triway.cutCost ends w base / 2) :=
    Real.rpow_pos_of_pos (hχpos i) _
  have Hlower : (1 / 2 : ℝ) * χ i ^ (-(Triway.cutCost ends w U - Triway.cutCost ends w base / 2)) ≤
      (∫ x, (pairing (physicalPolynomial p (χ i) (Triway.cutCost ends w base) ends (d i) (bulk boundary) region x)
        (normalizedCoefficient ends (d i) (bulk boundary) U region x)).re
          ∂tensorEnsemble (LocalIndex ends (d i))) := by
    rw [Real.rpow_neg (hχpos i).le]
    apply (mul_le_mul_left hp).mp
    calc
      _ = (1 / 2 : ℝ) := by rw [mul_left_comm, mul_inv_cancel₀ hp.ne', mul_one]
      _ ≤ _ := hi.le
  exact Hlower.trans (le_abs_self _)

#print axioms pairing_sum_left
#print axioms pairing_smul_left
#print axioms realign_sum
#print axioms realign_smul
#print axioms aeval_positive_sum
#print axioms positive_coeff_sum
#print axioms pairing_scaled_aeval
#print axioms support_scalar_cancellation
#print axioms scaled_physicalPolynomial_pairing
#print axioms physicalPolynomial_pairing_integrable
#print axioms physicalPolynomial_pairing_tendsto_one
#print axioms taylor_pairing_tendsto_one
#print axioms physicalPolynomial_real_pairing_tendsto_one
#print axioms physicalPolynomial_pairing_mean_lower
end
end ReflectedEntropy.NetworkReplicaTaylorCorrelation
