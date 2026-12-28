import CandidateMixtureBound
import CanonicalNetworkVonNeumann

/-! # Positive-mixture approximation for the actual Gaussian network

All moment and normalization estimates are derived from the graph and its
outer-cut gap. The final finite bound implies the claimed chi^(-gap/2) rate.
-/
namespace ReflectedEntropy.CandidateNetworkMixture
noncomputable section
open Matrix MeasureTheory ReflectedState SchattenInequalities CandidateEffectiveDescription
  CandidateMixtureBound CanonicalSqrtComparison CanonicalNetworkVonNeumann
  TensorContractions TensorNetworkWick NetworkReplicaGraph ThreeBoundarySewing
  NetworkReplicaDualEnsemble NetworkBoundaryReindex CenteredNetworkNormalization
  CenteredNetworkComparison CenteredNetworkComparisonNormalization
  CenteredNetworkPhysicalComparison CenteredNetworkDualMoment NetworkPolynomial
  GaussianMoments NetworkReplicaDimensions SingularValueMoments OrdinaryNetworkVonNeumann
  NetworkReplicaPhysicalCorrelation NetworkReplicaDualLimit CutGramGroupedEffective
open scoped BigOperators ComplexOrder
attribute [local instance] Classical.propDecidable Classical.decEq
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 100000
set_option linter.unusedSectionVars false

variable {A B : Type*} [Fintype A] [Fintype B]

theorem measurable_matrix_sub {Ω : Type*} [MeasurableSpace Ω]
    (F G : Ω → Matrix A B ℂ) (hF : Measurable F) (hG : Measurable G) :
    Measurable (fun x => F x-G x) := by
  apply measurable_pi_lambda
  intro a
  apply measurable_pi_lambda
  intro b
  exact ((measurable_pi_apply b).comp ((measurable_pi_apply a).comp hF)).sub
    ((measurable_pi_apply b).comp ((measurable_pi_apply a).comp hG))

theorem frobeniusSq_add_two (X Y : Matrix A B ℂ) :
    frobeniusSq (X+Y)≤2*frobeniusSq X+2*frobeniusSq Y := by
  have H := frobeniusNorm_add_le X Y
  have hx := Real.sq_sqrt (frobeniusSq_nonneg X)
  have hy := Real.sq_sqrt (frobeniusSq_nonneg Y)
  have hxy := Real.sq_sqrt (frobeniusSq_nonneg (X+Y))
  change (frobeniusNorm X)^2=_ at hx
  change (frobeniusNorm Y)^2=_ at hy
  change (frobeniusNorm (X+Y))^2=_ at hxy
  nlinarith [frobeniusNorm_nonneg (X+Y), frobeniusNorm_nonneg X,
    frobeniusNorm_nonneg Y, sq_nonneg (frobeniusNorm X-frobeniusNorm Y)]

theorem frobeniusSq_sub_comm (X Y : Matrix A B ℂ) :
    frobeniusSq (X-Y)=frobeniusSq (Y-X) := by
  rw [show X-Y=-(Y-X) by abel]
  simp only [frobeniusSq, Matrix.neg_apply, Complex.normSq_neg]

variable {V E : Type*} [Fintype V] [Fintype E]

def channels (ends : E → V × V) (dim : E → ℕ) (boundary : V → Option Bool)
    (region : Terminal (bulk boundary) → Triway.Region) (χ c : ℝ)
    (u : Flags boundary) (y : ScalarIndex (LocalIndex ends dim) → ℝ) :=
  scaledCoefficient χ c ends dim (bulk boundary) (componentRegion boundary u) region (unflattenTensor y)

/-- Explicit finite mean trace-distance bound for actual Gaussian channels.
The gap is a geometric cut gap, not an assumed analytic estimate. -/
theorem candidate_network_mixture_bound (ends : E → V × V) (dim : E → ℕ)
    (boundary : V → Option Bool) (base : V → Bool)
    (hb : FiniteCutGap.BooleanBoundaryFeasible boundary base)
    (region : Terminal (bulk boundary) → Triway.Region)
    (hretain : retainRegion region=retain boundary)
    (w : E → ℝ) (g χ : ℝ) (hχ : 1≤χ) (hχpos : 0<χ)
    (hd : ∀ e, (dim e : ℝ)=χ^w e)
    (hgap : ∀ U, FiniteCutGap.BooleanBoundaryFeasible boundary U → U≠base →
      Triway.cutCost ends w base+g≤Triway.cutCost ends w U) :
    let N : ℝ := ((Finset.univ : Finset (Flags boundary)).erase (baseFlags boundary base)).card
    (∫ y, EntropyContinuity.hermitianTraceNorm
      (marginal (blocks (fun u => channels ends dim boundary region χ (Triway.cutCost ends w base) u y))-
        marginal (CanonicalPhysicalObservable.directSqrt ends dim (bulk boundary) region y))
      ∂productGaussian (ScalarIndex (LocalIndex ends dim)))≤
        8*Real.sqrt ((3*N+2*N^2)*χ^(-g))+16*N*χ^(-g) := by
  let μ := productGaussian (ScalarIndex (LocalIndex ends dim))
  let c := Triway.cutCost ends w base
  let r := χ^c
  let S := (Finset.univ : Finset (Flags boundary)).erase (baseFlags boundary base)
  let N : ℝ := S.card
  let R := fun y : ScalarIndex (LocalIndex ends dim) → ℝ =>
    normalizedRaw ends dim (bulk boundary) region (unflattenTensor y)
  let F := CanonicalPhysicalObservable.directSqrt ends dim (bulk boundary) region
  let L := fun y => scaledRaw χ c ends dim (bulk boundary) region (unflattenTensor y)
  let D := channels ends dim boundary region χ c
  let u0 := baseFlags boundary base
  have hr : 0<r := Real.rpow_pos_of_pos hχpos _
  have hRm : Measurable R := CanonicalPhysicalObservable.normalizedRaw_flat_measurable ends dim _ region
  have hRp : ∀ y, (R y).PosSemidef := fun y => CanonicalPhysicalObservable.normalizedRaw_posSemidef ends dim _ region _
  have hRrank : ∀ y, ((R y).rank : ℝ)≤r := fun y => normalizedRaw_rank_flat ends dim _ base region
    (retained_terminal_match boundary base hb region hretain) w χ hχpos hd y
  have hRi := physical_frobenius_integrable ends dim boundary region hretain
  have hTi := physical_trace_integrable ends dim boundary region hretain
  have hTmean := expected_physical_trace ends dim boundary region hretain (bond_pos_of_flat dim w χ hχpos hd)
  have hpurity := scaled_physical_purity_bound ends dim boundary base hb region hretain w g χ hχ hχpos hd hgap
  have hFmeas : Measurable F := CanonicalPhysicalObservable.directSqrt_measurable ends dim _ region
  have hLmeas : Measurable L := by
    apply measurable_pi_lambda
    intro a
    apply measurable_pi_lambda
    intro b
    exact measurable_const.mul ((measurable_pi_apply (a.2,b.2)).comp
      ((measurable_pi_apply (a.1,b.1)).comp hRm))
  have hDm (u) : Measurable (D u) := scaledCoefficient_flat_measurable χ c ends dim _ _ region
  have hDi (u) : Integrable (fun y => frobeniusSq (D u y)) μ := by
    simpa only [singularMoment_two] using scaledCoefficient_flat_singularMoment_integrable
      ends dim (bulk boundary) (componentRegion boundary u) region χ c 2 (by norm_num)
  have hDmean (u) : (∫ y, frobeniusSq (D u y) ∂μ)=χ^(c-Triway.cutCost ends w (componentRegion boundary u)) := by
    change (∫ y, frobeniusSq (scaledCoefficient χ c ends dim (bulk boundary)
      (componentRegion boundary u) region (unflattenTensor y)) ∂μ)=_
    simp_rw [scaledCoefficient, frobeniusSq_smul, Complex.normSq_ofReal]
    have he : χ^(c/2)*χ^(c/2)=χ^c := by rw [← Real.rpow_add hχpos]; congr 1; ring
    simp_rw [he]
    dsimp only [μ]
    rw [integral_const_mul]
    have Hcoord := scalar_integral_eq_tensor ends dim (fun x => frobeniusSq
      (normalizedCoefficient ends dim (bulk boundary) (componentRegion boundary u) region x))
    rw [Hcoord, expected_normalizedCoefficient_frobeniusSq ends dim boundary _ (componentRegion_feasible boundary u)
        region hretain w χ hχpos hd, ← Real.rpow_add hχpos]
    congr 1
  have hweight : (∑ u ∈ S, ∫ y, frobeniusSq (D u y) ∂μ)≤N*χ^(-g) := by
    simp_rw [hDmean]
    calc
      _ ≤ ∑ _u ∈ S, χ^(-g) := by
        apply Finset.sum_le_sum
        intro u hu
        apply Real.rpow_le_rpow_of_exponent_le hχ
        have H := hgap (componentRegion boundary u) (componentRegion_feasible boundary u) (by
          intro he
          apply (Finset.mem_erase.mp hu).1
          exact componentRegion_injective boundary (he.trans (componentRegion_base boundary base hb).symm))
        dsimp only [c]
        linarith
      _ = _ := by simp [N]
  have hlinear (y) : Realignment.realign (((Real.sqrt r : ℝ) : ℂ) • R y)=L y := by
    have he : Real.sqrt r=χ^(c/2) := by
      change Real.sqrt (χ^c)=χ^(c/2)
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hχpos.le]
      congr 1
      ring
    rw [he]
    rfl
  have hFLid (y) : frobeniusSq (F y-L y)=sqrtError (R y) r := by
    rw [← hlinear]
    exact directSqrt_linear_difference (R y) r
  have hFLi : Integrable (fun y => frobeniusSq (F y-L y)) μ := by
    simp_rw [hFLid]
    exact sqrt_error_integrable μ R hRm hRp r hr hRrank hRi hTi
  have hFLb : (∫ y, frobeniusSq (F y-L y) ∂μ)≤N*χ^(-g) := by
    simp_rw [hFLid]
    exact sqrt_error_expected_le μ R hRm hRp r (N*χ^(-g)) hr hRrank hRi hTi hTmean hpurity
  have hLDid (y) : L y-D u0 y=scaledDifference χ c ends dim boundary base region (unflattenTensor y) := by
    simp only [D, channels, u0, componentRegion_base boundary base hb]
    exact scaledRaw_sub_eq_scaledDifference χ c ends dim boundary base region _
  have hLDi : Integrable (fun y => frobeniusSq (L y-D u0 y)) μ := by
    simp_rw [hLDid]
    exact scalar_integrable_of_tensor ends dim _
      (scaledDifference_frobenius_integrable χ c hχpos ends dim boundary base region hretain)
  have hLDb : (∫ y, frobeniusSq (L y-D u0 y) ∂μ)≤N^2*χ^(-g) := by
    simp_rw [hLDid]
    dsimp only [μ]
    rw [scalar_integral_eq_tensor ends dim (fun x =>
      frobeniusSq (scaledDifference χ c ends dim boundary base region x))]
    exact scaledDifference_mean_bound ends dim boundary base hb region hretain w g χ hχ hχpos hd hgap
  have hFD (y) : frobeniusSq (D u0 y-F y)≤
      2*frobeniusSq (F y-L y)+2*frobeniusSq (L y-D u0 y) := by
    rw [frobeniusSq_sub_comm]
    have he : F y-D u0 y=(F y-L y)+(L y-D u0 y) := by abel
    rw [he]
    exact frobeniusSq_add_two _ _
  have hFDi : Integrable (fun y => frobeniusSq (D u0 y-F y)) μ := by
    apply ((hFLi.const_mul 2).add (hLDi.const_mul 2)).mono'
      (PhysicalMatrixEntropy.measurable_frobeniusSq.comp
        (measurable_matrix_sub _ _ (hDm u0) hFmeas)).aestronglyMeasurable
    apply ae_of_all
    intro y
    change ‖frobeniusSq (D u0 y-F y)‖≤_
    rw [Real.norm_eq_abs, abs_of_nonneg (frobeniusSq_nonneg _)]
    exact hFD y
  have hFDb : (∫ y, frobeniusSq (D u0 y-F y) ∂μ)≤(2*N+2*N^2)*χ^(-g) := by
    have H := integral_mono hFDi ((hFLi.const_mul 2).add (hLDi.const_mul 2)) hFD
    have he := integral_add (f:=fun y => 2*frobeniusSq (F y-L y))
      (g:=fun y => 2*frobeniusSq (L y-D u0 y)) (hFLi.const_mul 2) (hLDi.const_mul 2)
    simp only [Pi.add_apply] at H
    rw [he, integral_const_mul, integral_const_mul] at H
    nlinarith
  have hS : S=@Finset.erase (Flags boundary) (Classical.decEq _) Finset.univ u0 := by
    exact congrArg (fun dec : DecidableEq (Flags boundary) =>
      @Finset.erase (Flags boundary) dec Finset.univ u0) (Subsingleton.elim _ _)
  have hblocks (y) : frobeniusSq (blocks (fun u => D u y)-embed u0 (F y))=
      frobeniusSq (D u0 y-F y)+∑ u ∈ S, frobeniusSq (D u y) := by
    rw [hS]
    exact blocks_error (fun u => D u y) u0 (F y)
  have hQi : Integrable (fun y => frobeniusSq (blocks (fun u => D u y)-embed u0 (F y))) μ := by
    simp_rw [hblocks]
    exact hFDi.add (integrable_finset_sum _ (fun u _ => hDi u))
  have hQb : (∫ y, frobeniusSq (blocks (fun u => D u y)-embed u0 (F y)) ∂μ)≤(3*N+2*N^2)*χ^(-g) := by
    simp_rw [hblocks]
    rw [integral_add hFDi (integrable_finset_sum _ (fun u _ => hDi u)),
      integral_finset_sum _ (fun u _ => hDi u)]
    nlinarith
  have hFtrace (y) : frobeniusSq (embed u0 (F y))=(Matrix.trace (R y)).re := by
    rw [embed_frobeniusSq]
    exact directSqrt_frobeniusSq (R y) (hRp y)
  have hVi : Integrable (fun y => (frobeniusSq (embed u0 (F y))-1)^2) μ := by
    simp_rw [hFtrace]
    exact trace_variance_integrable μ R (fun y => (hRp y).isHermitian) r hRrank hRi hTi
  have hVb : (∫ y, (frobeniusSq (embed u0 (F y))-1)^2 ∂μ)≤N*χ^(-g) := by
    simp_rw [hFtrace]
    exact trace_variance_expected_le μ R (fun y => (hRp y).isHermitian) r (N*χ^(-g)) hRrank hRi hTi hTmean hpurity
  have hbmeas : Measurable (fun y => blocks (fun u => D u y)) := by
    apply measurable_pi_lambda
    intro a
    apply measurable_pi_lambda
    intro ub
    exact (measurable_pi_apply ub.2).comp ((measurable_pi_apply a).comp (hDm ub.1))
  have hemeas : Measurable (fun y => embed u0 (F y)) := by
    apply measurable_pi_lambda
    intro a
    apply measurable_pi_lambda
    intro ub
    by_cases h : ub.1=u0
    · simpa only [embed, if_pos h] using (measurable_pi_apply ub.2).comp ((measurable_pi_apply a).comp hFmeas)
    · simpa only [embed, if_neg h] using (measurable_const : Measurable (fun _ : ScalarIndex (LocalIndex ends dim) → ℝ => (0 : ℂ)))
  have H := mean_trace_distance μ (fun y => blocks (fun u => D u y)) (fun y => embed u0 (F y)) hbmeas hemeas hQi hVi
  simp only [embed_marginal] at H
  have Hfinal := H.trans (by
    have hs := Real.sqrt_le_sqrt hQb
    change _≤8*Real.sqrt ((3*N+2*N^2)*χ^(-g))+16*N*χ^(-g)
    nlinarith)
  convert Hfinal using 1
  dsimp only [μ, D, F, c, channels]
  congr! 30

/-- The finite bound has precisely the claimed half-gap exponent. -/
theorem finite_bound_le_rate (N g χ : ℝ) (hN : 0≤N) (hg : 0≤g) (hχ : 1≤χ) :
    8*Real.sqrt ((3*N+2*N^2)*χ^(-g))+16*N*χ^(-g)≤
      (8*Real.sqrt (3*N+2*N^2)+16*N)*χ^(-g/2) := by
  have hχpos : 0<χ := zero_lt_one.trans_le hχ
  have hC : 0≤3*N+2*N^2 := by positivity
  have hs : Real.sqrt (χ^(-g))=χ^(-g/2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hχpos.le]
    congr 1
    ring
  rw [Real.sqrt_mul hC, hs]
  have H := Real.rpow_le_rpow_of_exponent_le hχ (show -g≤-g/2 by linarith)
  calc
    _ ≤ 8*(Real.sqrt (3*N+2*N^2)*χ^(-g/2))+16*N*χ^(-g/2) :=
      add_le_add_left (mul_le_mul_of_nonneg_left H (by positivity)) _
    _ = _ := by ring

/-- End-to-end graph estimate with a constant independent of bond dimensions. -/
theorem candidate_network_mixture_rate (ends : E → V × V) (dim : E → ℕ)
    (boundary : V → Option Bool) (base : V → Bool)
    (hb : FiniteCutGap.BooleanBoundaryFeasible boundary base)
    (region : Terminal (bulk boundary) → Triway.Region)
    (hretain : retainRegion region=retain boundary)
    (w : E → ℝ) (g χ : ℝ) (hg : 0≤g) (hχ : 1≤χ) (hχpos : 0<χ)
    (hd : ∀ e, (dim e : ℝ)=χ^w e)
    (hgap : ∀ U, FiniteCutGap.BooleanBoundaryFeasible boundary U → U≠base →
      Triway.cutCost ends w base+g≤Triway.cutCost ends w U) :
    let N : ℝ := ((Finset.univ : Finset (Flags boundary)).erase (baseFlags boundary base)).card
    (∫ y, EntropyContinuity.hermitianTraceNorm
      (marginal (blocks (fun u => channels ends dim boundary region χ (Triway.cutCost ends w base) u y))-
        marginal (CanonicalPhysicalObservable.directSqrt ends dim (bulk boundary) region y))
      ∂productGaussian (ScalarIndex (LocalIndex ends dim)))≤
        (8*Real.sqrt (3*N+2*N^2)+16*N)*χ^(-g/2) := by
  exact (candidate_network_mixture_bound ends dim boundary base hb region hretain w g χ hχ hχpos hd hgap).trans
    (finite_bound_le_rate _ g χ (Nat.cast_nonneg _) hg hχ)

#print axioms measurable_matrix_sub
#print axioms frobeniusSq_add_two
#print axioms frobeniusSq_sub_comm
#print axioms candidate_network_mixture_bound
#print axioms finite_bound_le_rate
#print axioms candidate_network_mixture_rate
end
end ReflectedEntropy.CandidateNetworkMixture
