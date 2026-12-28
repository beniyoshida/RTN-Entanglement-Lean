import CandidateNetworkMoment
import CandidateEntropyProbability
import OrdinaryNetworkVonNeumann

/-! # All fixed positive Renyi entropies of an actual candidate-wedge vector

The final interface contains graph data only. The candidate is arbitrary:
there is no globally minimizing wedge, unique-cut, supplied moment, supplied
anti-concentration, or entropy-limit hypothesis. The observable is the actual
bond-normalized, realigned centered Gaussian contraction.
-/
namespace ReflectedEntropy.CandidateNetworkEntropy
noncomputable section
open Matrix MeasureTheory Filter TensorContractions TensorNetworkWick
  NetworkReplicaGraph ThreeBoundarySewing GraphBoundarySewing
  NetworkReplicaDualEnsemble NetworkBoundaryReindex CenteredNetworkPhysicalRank
  CenteredNetworkDualMoment CenteredNetworkNormalization NetworkComponentGeometry
  NetworkFiniteOptimization NetworkTerminalGeometry NetworkReplicaDimensions
  NetworkPolynomial NetworkPolynomialParts NetworkPolynomialRectangular
  NetworkPolynomialIntegrable SchattenEnsembleInterpolation
  GaussianStein GaussianMoments GaussianPolynomialSmallBall GaussianPolynomialMeanSmallBall
  CandidateNetworkMoment CandidateEntropyProbability CandidateRenyiBounds
  UnequalReplicaEnsemble
  NetworkEntropyLimit ReflectedState SingularValueMoments FlowExistence QuotientCut
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable Classical.decEq
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 20000
set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [Fintype E]

/-- Coefficient matrix of the actual vectorized candidate `R_U`. -/
def coefficient (ends : E → V × V) (dim : E → ℕ) (A B C U : Finset V)
    (y : ScalarIndex (LocalIndex ends dim) → ℝ) :=
  normalizedCoefficient ends dim (bulk (outerBoundary A B C)) (setRegion U)
    (terminalRegion (bulk (outerBoundary A B C)) A B) (unflattenTensor y)

theorem centerMask_eq_setRegion (U : Finset V) : centerMask U=setRegion U := by
  funext v
  by_cases hv : v∈U <;> simp [centerMask, setRegion, hv]

/-- Internal optimality is attained by the actual finite cut problem. -/
theorem exists_candidate_geometry (ends : E → V × V) (w : E → ℝ)
    (A B C U : Finset V) (hw : ∀ e, 0≤w e)
    (hAB : Disjoint A B) (hABC : Disjoint (A∪B) C)
    (hA : A.Nonempty) (hB : B.Nonempty) (hAU : A⊆U) (hBU : B⊆U) (hCU : Disjoint C U) :
    ∃ D : Finset V, CandidateGeometry ends w A B C U D ∧
      cutCapacity ends (internalCapacity ends w U) D=internalMinimum ends w A B (setRegion U) := by
  obtain ⟨side, hs, hc⟩ := (internalMinimum_spec ends w A B (setRegion U)).1
  have hs' : FiniteCutGap.BooleanBoundaryFeasible (internalBoundary A B)
      (setRegion (regionSet side)) := by simpa only [setRegion_regionSet] using hs
  obtain ⟨hAD,hBD⟩ := (internal_feasible_iff A B _ hAB).mp hs'
  have he : cutCapacity ends (internalCapacity ends w U) (regionSet side)=
      internalMinimum ends w A B (setRegion U) := by
    rw [internalCapacity_eq_internalCutCost, setRegion_regionSet, hc]
  refine ⟨regionSet side, ⟨hw,hAB,hABC,hA,hB,hAU,hBU,hCU,hAD,hBD,?_⟩,he⟩
  intro Z hAZ hBZ
  rw [he, internalCapacity_eq_internalCutCost]
  exact (internalMinimum_spec ends w A B (setRegion U)).2 _
    ((internal_feasible_iff A B Z hAB).mpr ⟨hAZ,hBZ⟩)

theorem coefficient_mean (ends : E → V × V) (dim : E → ℕ) (w : E → ℝ)
    (A B C U : Finset V) (hABC : Disjoint (A∪B) C)
    (hAU : A⊆U) (hBU : B⊆U) (hCU : Disjoint C U)
    (χ : ℝ) (hχ : 0<χ) (hd : ∀ e, (dim e : ℝ)=χ^w e) :
    (∫ y, frobeniusSq (coefficient ends dim A B C U y)
      ∂productGaussian (ScalarIndex (LocalIndex ends dim)))=χ^(-cutCapacity ends w U) := by
  have hU := (outer_feasible_iff A B C U hABC).mpr ⟨Finset.union_subset hAU hBU,hCU⟩
  have HE := (show MeasurePreserving (tensorCoordinates (J:=LocalIndex ends dim)).symm _ _ from
    unflattenTensor_measurePreserving).integral_comp'
      (fun x => frobeniusSq (normalizedCoefficient ends dim (bulk (outerBoundary A B C))
        (setRegion U) (terminalRegion (bulk (outerBoundary A B C)) A B) x))
  change (∫ y, frobeniusSq (coefficient ends dim A B C U y)
    ∂productGaussian (ScalarIndex (LocalIndex ends dim)))=_ at HE
  rw [HE, expected_normalizedCoefficient_frobeniusSq ends dim (outerBoundary A B C)
    (setRegion U) hU _ (retain_terminalRegion A B C) w χ hχ hd, cutCapacity_eq_cutCost]

theorem candidate_network_entropy_limit {I : Type*}
    (ends : E → V × V) (w : E → ℝ) (A B C U : Finset V)
    (hw : ∀ e, 0≤w e) (hAB : Disjoint A B) (hABC : Disjoint (A∪B) C)
    (hA : A.Nonempty) (hB : B.Nonempty) (hAU : A⊆U) (hBU : B⊆U) (hCU : Disjoint C U)
    (l : Filter I) (χ : I → ℝ) (hχone : ∀ i, 1<χ i) (hχ : Tendsto χ l atTop)
    (dim : I → E → ℕ) (hdim : ∀ i e, (dim i e : ℝ)=χ i^w e)
    (n : ℝ) (hn : 0<n) :
    ProbabilityAndMeanLimit (fun i => productGaussian (ScalarIndex (LocalIndex ends (dim i)))) l χ
      (fun i y => entropy (coefficient ends (dim i) A B C U y) n)
      (2*internalMinimum ends w A B (setRegion U)) := by
  let active := bulk (outerBoundary A B C)
  let region := terminalRegion active A B
  let F := fun i => coefficient ends (dim i) A B C U
  let P := fun i => coefficientPolynomial ends (dim i) active (setRegion U) region
  let Q := fun i => rectangularWitness (P i) (P i)
  let a := internalMinimum ends w A B (setRegion U)
  let c := cutCapacity ends w U
  have hχpos : ∀ i, 0<χ i := fun i => zero_lt_one.trans (hχone i)
  have heval (i : I) (y : ScalarIndex (LocalIndex ends (dim i)) → ℝ) :
      (P i).map (fun p => evalReal p y)=F i y := by
    exact eval_coefficientPolynomial ends (dim i) active (setRegion U) region (unflattenTensor y)
  have hmean : ∀ i, (∫ y, frobeniusSq (F i y)
      ∂productGaussian (ScalarIndex (LocalIndex ends (dim i))))=χ i^(-c) :=
    fun i => coefficient_mean ends (dim i) w A B C U hABC hAU hBU hCU (χ i) (hχpos i) (hdim i)
  have hpmean : ∀ i, polynomialMean (Q i)=χ i^(-c) := by
    intro i
    change (∫ y, MvPolynomial.eval y (Q i) ∂productGaussian (ScalarIndex (LocalIndex ends (dim i))))=_
    simp_rw [Q, eval_frobeniusSq_polynomial, heval]
    exact hmean i
  have hsmall : ∀ δ : ℝ, 0<δ → Tendsto (fun i =>
      (productGaussian (ScalarIndex (LocalIndex ends (dim i)))).real
        {y | frobeniusSq (F i y)≤χ i^(-c-δ)}) l (𝓝 0) := by
    intro δ hδ
    have H := gaussian_varying_dimension_mean_sublevel_tendsto_zero (4*Fintype.card V) l
      (fun i => ScalarIndex (LocalIndex ends (dim i))) Q
      (fun i => (rectangularWitness_totalDegree (P i) (P i)
        (2*Fintype.card V) (2*Fintype.card V)
        (coefficientPolynomial_totalDegree ends (dim i) active (setRegion U) region)
        (coefficientPolynomial_totalDegree ends (dim i) active (setRegion U) region)).trans
          (by omega))
      (fun i => by rw [hpmean]; exact (Real.rpow_pos_of_pos (hχpos i) _).ne')
      (fun i => χ i^(-δ)) ((tendsto_rpow_neg_atTop hδ).comp hχ)
    convert H using 1
    funext i
    congr 1
    ext y
    change frobeniusSq (F i y)≤χ i^(-c-δ) ↔
      |MvPolynomial.eval y (Q i)|≤χ i^(-δ)*|polynomialMean (Q i)|
    have hQ : MvPolynomial.eval y (Q i)=frobeniusSq (F i y) := by
      simpa only [Q, heval] using eval_frobeniusSq_polynomial (P i) y
    rw [hQ, abs_of_nonneg (frobeniusSq_nonneg _), hpmean,
      abs_of_pos (Real.rpow_pos_of_pos (hχpos i) _), ← Real.rpow_add (hχpos i)]
    ring_nf
  obtain ⟨D,hgeo,hD⟩ := exists_candidate_geometry ends w A B C U hw hAB hABC hA hB hAU hBU hCU
  have hU := (outer_feasible_iff A B C U hABC).mpr ⟨Finset.union_subset hAU hBU,hCU⟩
  obtain ⟨side,hcompat,hseam⟩ := exists_attained_compatible_seam ends w A B C hAB hABC
    (setRegion U) hU a (internalMinimum_spec ends w A B (setRegion U))
  have ha : 0≤a := by rw [← hseam]; exact Finset.sum_nonneg (fun e _ => hw e)
  have hrank : ∀ i y, ((F i y).rank : ℝ)≤χ i^(2*a) := by
    intro i y
    have H := normalizedCoefficient_rank_flat ends (dim i)
      (bond_pos_of_flat (dim i) w (χ i) (hχpos i) (hdim i)) active (setRegion U) side region
      hcompat (unflattenTensor y) w (χ i) (hχpos i) (hdim i)
    simpa only [hseam] using H
  have hmoments : ∀ k : ℕ, 2≤k → ∃ K : ℝ,
      (∀ i, Integrable (fun y => singularMoment (F i y) (2*(k : ℝ)))
        (productGaussian (ScalarIndex (LocalIndex ends (dim i))))) ∧
      ∀ i, (∫ y, singularMoment (F i y) (2*(k : ℝ))
        ∂productGaussian (ScalarIndex (LocalIndex ends (dim i)))) ≤
        K*χ i^(-(k : ℝ)*c-((k : ℝ)-1)*(2*a)) := by
    intro k hk
    refine ⟨(((2*k).factorial : ℕ) : ℝ)^Fintype.card V,?_,?_⟩
    · intro i
      have H := polynomial_singularMoment_integrable (P i) (2*(k : ℝ))
        (by
          have hk' : (2 : ℝ)≤(k : ℝ) := by exact_mod_cast hk
          linarith)
      simpa only [heval] using H
    · intro i
      have H := candidate_integer_moment_upper (by omega : 0<k) ends (dim i) w A B C U D
        hgeo (χ i) (hχone i).le (hdim i)
      have HE := (show MeasurePreserving (tensorCoordinates (J:=LocalIndex ends (dim i))).symm _ _ from
        unflattenTensor_measurePreserving).integral_comp'
        (fun x => singularMoment (normalizedCoefficient ends (dim i) active (setRegion U) region x)
          (2*(k : ℝ)))
      change (∫ y, singularMoment (F i y) (2*(k : ℝ))
        ∂productGaussian (ScalarIndex (LocalIndex ends (dim i))))=_ at HE
      rw [HE]
      have hexp : -((k : ℝ)*cutCapacity ends w U+
          2*((k : ℝ)-1)*cutCapacity ends (internalCapacity ends w U) D) =
          -(k : ℝ)*c-((k : ℝ)-1)*(2*a) := by rw [hD]; dsimp [a,c]; ring
      dsimp only [active, region]
      rw [bulk_outerBoundary A B C]
      simpa only [centerMask_eq_setRegion, hexp] using H
  have hp := all_positive_entropy_probability
    (fun i => productGaussian (ScalarIndex (LocalIndex ends (dim i)))) l χ hχone hχ F c (2*a)
    (by positivity) hrank hmoments hsmall n hn
  refine ⟨hp, ?_⟩
  apply all_positive_entropy_mean
    (fun i => productGaussian (ScalarIndex (LocalIndex ends (dim i)))) l χ hχone F
    (fun i => ?_) (2*a) (by positivity) hrank n hn hp
  have H := (evaluatedMatrix_continuous (P i)).measurable
  simpa only [heval] using H

#print axioms centerMask_eq_setRegion
#print axioms exists_candidate_geometry
#print axioms coefficient_mean
#print axioms candidate_network_entropy_limit
end
end ReflectedEntropy.CandidateNetworkEntropy
