import CenteredNetworkSingletonAlgebra
import PhysicalTaylorMoment
import CenteredNetworkComparisonNormalization
import NetworkReplicaHermitian

/-! # Genuine fully averaged centered-component replica moments -/
namespace ReflectedEntropy.CenteredNetworkSingletonMoment
noncomputable section
open Matrix Equiv MeasureTheory TensorContractions TensorNetworkWick NetworkReplicaGraph
  NetworkReplicaSewing NetworkReplicaDualSewing CenteredNetworkWick CenteredNetworkBlocks
  CenteredNetworkSingleton CutGramMatrix ThreeBoundarySewing GraphBoundarySewing
  CenteredNetworkPhysicalRank UnequalBoundary BoundaryPermutations UnequalMatrixSewing
  MatrixTwistConjugation NetworkReplicaHermitian NetworkBoundaryReindex
  UnequalReplicaEnsemble UnequalReplicaMoment PhysicalTaylorMoment
  PhysicalCenteredMomentScaling CenteredNetworkNormalization SingularValueMoments
  CenteredNetworkComparisonNormalization CenteredNetworkDualMoment
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 250000
set_option maxRecDepth 12000
set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [Fintype E]

set_option maxHeartbeats 50000 in
theorem component_matrixReplica_eq_observable (ell : ℕ)
    (ends : E → V × V) (d : E → ℕ) (bulk selected : V → Bool)
    (τ : V → Perm (Label (fun _ : Replica ell => 0)))
    (x : (v : V) → LocalIndex ends d v → Bool → ℝ) :
    matrixReplica ends d bulk (fun _ : Label (fun _ : Replica ell => 0) => componentLocal ends d bulk selected x) τ =
      CenteredNetworkBlockReplica.observable ends d bulk selected (fun _ => true) Sigma.fst τ x := by
  rw [matrixReplica_eq_graphReplica]
  unfold graphReplica CenteredNetworkBlockReplica.observable
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  let A : V → ℂ := fun v => ∏ r : Label (fun _ : Replica ell => 0),
    if selected v = true then centeredDouble (x v)
      (graphAssignment ends d v (i r)) (graphAssignment ends d v (j r))
    else delta (graphAssignment ends d v (i r)) (graphAssignment ends d v (j r))
  let B : V → ℂ := fun v => ∏ r : Label (fun _ : Replica ell => 0),
    if graphAssignment ends d v (j (τ v r)) = graphAssignment ends d v (i r) then (1 : ℂ) else 0
  have HS := vertex_split bulk A B
  calc
    _ = (∏ v : {v : V // bulk v = true}, A v.val) * ∏ v : Terminal bulk, B v.val := by
      rw [mul_comm]
      rfl
    _ = ∏ v, if bulk v = true then A v else B v := HS.symm
    _ = _ := by
      unfold CenteredNetworkBlockReplica.integrand
      apply Finset.prod_congr rfl
      intro v _
      unfold CenteredNetworkBlockReplica.vertexFactor
      cases hb : bulk v
      · simp only [if_neg Bool.false_ne_true]
        rfl
      · simp only [if_true]
        dsimp only [A]
        rw [singleton_modeWord (ι := LocalIndex ends d v) ell (selected v)
          (fun r => graphAssignment ends d v (i r))
          (fun r => graphAssignment ends d v (j r)) (x v)]
        apply Finset.prod_congr rfl
        intro r _
        split_ifs
        · exact congrArg (fun dec : DecidableEq (LocalIndex ends d v) =>
            @centeredDouble (LocalIndex ends d v) dec (x v)
              (graphAssignment ends d v (i r)) (graphAssignment ends d v (j r)))
            (Subsingleton.elim _ _)
        · exact congrArg (fun dec : DecidableEq (LocalIndex ends d v) =>
            @delta (LocalIndex ends d v) dec
              (graphAssignment ends d v (i r)) (graphAssignment ends d v (j r)))
            (Subsingleton.elim _ _)

theorem component_alternatingTrace_eq_observable (ell : ℕ) (hell : 0 < ell)
    (ends : E → V × V) (d : E → ℕ) (bulk : V → Bool) (A B U : Finset V)
    (x : (v : V) → LocalIndex ends d v → Bool → ℝ) :
    alternatingTrace ell (fun _ => physicalComponent ends d bulk (centerMask U) (terminalRegion bulk A B) x) =
      CenteredNetworkBlockReplica.observable ends d bulk (centerMask U) (fun _ => true) Sigma.fst
        (sewnTwist (fun _ : Replica ell => 0) A B) x := by
  let F := componentLocal ends d bulk (centerMask U) x
  let R := groupedDouble ends d bulk (terminalRegion bulk A B) F
  have hR : Matrix.IsHermitian R := (component_openDouble_isHermitian ends d bulk (centerMask U) x).submatrix _
  have H := alternatingTrace_eq_inverse_boundaryWord ell hell (fun _ : Replica ell => 0) R hR
  have HH : alternatingTrace ell (fun _ => physicalComponent ends d bulk (centerMask U) (terminalRegion bulk A B) x) =
      threeWord (fun _ : Label (fun _ : Replica ell => 0) => R)
        (sewn (fun _ : Replica ell => 0) (gA ell))⁻¹
        (sewn (fun _ : Replica ell => 0) (gB ell))⁻¹ 1 := by
    simpa only [Nat.zero_add, pow_one] using H
  have HM := grouped_threeWord_eq_matrixReplica ends d bulk A B
    (fun _ : Label (fun _ : Replica ell => 0) => F)
    (sewn (fun _ : Replica ell => 0) (gA ell)) (sewn (fun _ : Replica ell => 0) (gB ell)) 1
  have HM' : threeWord (fun _ : Label (fun _ : Replica ell => 0) => R)
        (sewn (fun _ : Replica ell => 0) (gA ell))⁻¹
        (sewn (fun _ : Replica ell => 0) (gB ell))⁻¹ 1 =
      matrixReplica ends d bulk (fun _ : Label (fun _ : Replica ell => 0) => F)
        (sewnTwist (fun _ : Replica ell => 0) A B) := by
    have HT : vertexTwist A B (sewn (fun _ : Replica ell => 0) (gA ell))
        (sewn (fun _ : Replica ell => 0) (gB ell)) 1 = sewnTwist (fun _ : Replica ell => 0) A B := rfl
    simp only [inv_one] at HM
    refine Eq.trans ?_ (HM.trans (congrArg (matrixReplica ends d bulk
      (fun _ : Label (fun _ : Replica ell => 0) => F)) HT))
    exact threeWord_congr_fintype _ _ _ _ _ _ _ _ _ _ _ _ _ rfl
  exact HH.trans (HM'.trans (component_matrixReplica_eq_observable ell ends d bulk (centerMask U) _ x))

theorem allowed_extra_average {α β : Type*} [Fintype α] [Fintype β]
    (bulk center average : V → Bool) (tag : α → β) (τ : V → Perm α)
    (v : V) (σ : Perm α)
    (h : CenteredNetworkBlockReplica.allowed bulk center (fun _ => true) tag τ v σ) :
    CenteredNetworkBlockReplica.allowed bulk center average tag τ v σ := by
  cases hb : bulk v <;> cases hc : center v <;> cases ha : average v <;>
    simp only [CenteredNetworkBlockReplica.allowed, modeAllowed, hb, hc, ha,
      Bool.false_eq_true, if_false, if_true] at h ⊢ <;> exact h

theorem averaged_component_ensemble_upper {ell : ℕ} (hell : 0 < ell)
    (ends : E → V × V) (dim : E → ℕ) (weight : E → ℝ)
    (A B C W U D : Finset V) (hgeo : CutGeometry ends weight A B C W U D)
    (χ : ℝ) (hχ : 1 ≤ χ) (hdim : ∀ e, (dim e : ℝ) = χ ^ weight e) :
    boundaryNormalization χ (FlowExistence.cutCapacity ends weight W)
        (totalLabels (fun _ : Replica ell => 0)) ell *
      ((∫ x, CenteredNetworkBlockReplica.observable ends dim (bulkMask A B C) (centerMask U)
        (fun _ => true) Sigma.fst (sewnTwist (fun _ : Replica ell => 0) A B) x
        ∂tensorEnsemble (LocalIndex ends dim)) /
          (∏ e, (dim e : ℂ) ^ Fintype.card (Label (fun _ : Replica ell => 0)))).re ≤
      ((totalLabels (fun _ : Replica ell => 0)).factorial : ℝ) ^ Fintype.card V *
        χ ^ (-replicaCost ell (FlowExistence.cutCapacity ends weight U - FlowExistence.cutCapacity ends weight W)
          (FlowExistence.cutCapacity ends (QuotientCut.internalCapacity ends weight U) D)) := by
  have H := normalized_wick_count_bound ends dim (bulkMask A B C) (centerMask U)
    (fun _ => true) Sigma.fst (sewnTwist (fun _ : Replica ell => 0) A B)
    (boundaryNormalization χ (FlowExistence.cutCapacity ends weight W)
      (totalLabels (fun _ : Replica ell => 0)) ell)
    (χ ^ (-replicaCost ell (FlowExistence.cutCapacity ends weight U - FlowExistence.cutCapacity ends weight W)
      (FlowExistence.cutCapacity ends (QuotientCut.internalCapacity ends weight U) D)))
    (Real.rpow_nonneg (by linarith : 0 ≤ χ) _)
    (fun label hl => normalized_term_le hell (fun _ : Replica ell => 0) ends weight
      (fun e => (dim e : ℝ)) A B C W U D hgeo χ hχ hdim label
        (allowed_implies_survives _ ends weight A B C W U D hgeo label
          (fun v => allowed_extra_average (bulkMask A B C) (centerMask U) (averageMask W U)
            Sigma.fst _ v (label v) (hl v))))
  simpa only [UnequalNetworkEnergy.replica_label_card, totalLabels] using H

theorem physicalComponent_isHermitian (ends : E → V × V) (dim : E → ℕ)
    (bulk U : V → Bool) (region : Terminal bulk → Triway.Region)
    (x : (v : V) → LocalIndex ends dim v → Bool → ℝ) :
    (physicalComponent ends dim bulk U region x).IsHermitian :=
  partialTraceRight_isHermitian _ ((component_openDouble_isHermitian ends dim bulk U x).submatrix _)

theorem component_trace_integrable (ell : ℕ) (hell : 0 < ell)
    (ends : E → V × V) (dim : E → ℕ) (bulk : V → Bool) (A B U : Finset V) :
    Integrable (fun x => alternatingTrace ell (fun _ =>
      physicalComponent ends dim bulk (centerMask U) (terminalRegion bulk A B) x))
      (tensorEnsemble (LocalIndex ends dim)) := by
  have HE := funext (component_alternatingTrace_eq_observable ell hell ends dim bulk A B U)
  rw [HE]
  exact CenteredNetworkBlockReplica.observable_integrable _ _ _ _ _ _ _

theorem scaled_component_moment_eq (ell : ℕ) (hell : 0 < ell)
    (ends : E → V × V) (dim : E → ℕ) (bulk : V → Bool) (A B U : Finset V)
    (χ C0 : ℝ) (hχ : 0 < χ) :
    (∫ x, singularMoment (Realignment.realign
      (powerScale χ C0 (bondDimension dim) 0 •
        physicalComponent ends dim bulk (centerMask U) (terminalRegion bulk A B) x))
          (2 * (ell : ℝ)) ∂tensorEnsemble (LocalIndex ends dim)) =
    boundaryNormalization χ C0 (totalLabels (fun _ : Replica ell => 0)) ell *
      ((∫ x, CenteredNetworkBlockReplica.observable ends dim bulk (centerMask U) (fun _ => true)
        Sigma.fst (sewnTwist (fun _ : Replica ell => 0) A B) x
        ∂tensorEnsemble (LocalIndex ends dim)) /
          (∏ e, (dim e : ℂ) ^ Fintype.card (Label (fun _ : Replica ell => 0)))).re := by
  simp_rw [singularMoment_realign_eq_alternatingTrace ell hell]
  simp_rw [alternatingTrace_real_smul ell hell
    (fun _ => powerScale χ C0 (bondDimension dim) 0)
    (fun _ => physicalComponent ends dim bulk (centerMask U) (terminalRegion bulk A B) _)
    (fun _ => physicalComponent_isHermitian ends dim bulk (centerMask U) (terminalRegion bulk A B) _)]
  have HI := component_trace_integrable ell hell ends dim bulk A B U
  rw [show (fun x => ((∏ d : Replica ell, (powerScale χ C0 (bondDimension dim) 0 : ℂ)) *
    alternatingTrace ell (fun _ => physicalComponent ends dim bulk (centerMask U) (terminalRegion bulk A B) x)).re) =
    (fun x => (∏ d : Replica ell, powerScale χ C0 (bondDimension dim) 0) *
      (alternatingTrace ell (fun _ => physicalComponent ends dim bulk (centerMask U) (terminalRegion bulk A B) x)).re) by
      funext x; simp only [← Complex.ofReal_prod, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]]
  have HIR := integral_re HI
  simp only [RCLike.re_eq_complex_re] at HIR
  rw [integral_const_mul, HIR, product_powerScale (fun _ : Replica ell => 0) χ C0 _ hχ]
  have HE := funext (component_alternatingTrace_eq_observable ell hell ends dim bulk A B U)
  rw [HE, replica_denominator_eq]
  rw [← Complex.ofReal_pow, Complex.div_ofReal_re]
  ring

theorem scaled_component_integer_moment_upper {ell : ℕ} (hell : 0 < ell)
    (ends : E → V × V) (dim : E → ℕ) (weight : E → ℝ)
    (A B C W U D : Finset V) (hgeo : CutGeometry ends weight A B C W U D)
    (χ : ℝ) (hχ : 1 ≤ χ) (hdim : ∀ e, (dim e : ℝ) = χ ^ weight e) :
    (∫ x, singularMoment (Realignment.realign
      (powerScale χ (FlowExistence.cutCapacity ends weight W) (bondDimension dim) 0 •
        physicalComponent ends dim (bulkMask A B C) (centerMask U)
          (terminalRegion (bulkMask A B C) A B) x)) (2 * (ell : ℝ))
        ∂tensorEnsemble (LocalIndex ends dim)) ≤
      ((totalLabels (fun _ : Replica ell => 0)).factorial : ℝ) ^ Fintype.card V *
        χ ^ (-replicaCost ell (FlowExistence.cutCapacity ends weight U - FlowExistence.cutCapacity ends weight W)
          (FlowExistence.cutCapacity ends (QuotientCut.internalCapacity ends weight U) D)) := by
  rw [scaled_component_moment_eq ell hell ends dim _ A B U χ _ (zero_lt_one.trans_le hχ)]
  exact averaged_component_ensemble_upper hell ends dim weight A B C W U D hgeo χ hχ hdim

#print axioms allowed_extra_average
#print axioms averaged_component_ensemble_upper
#print axioms physicalComponent_isHermitian
#print axioms component_trace_integrable
#print axioms scaled_component_moment_eq
#print axioms scaled_component_integer_moment_upper
#print axioms component_matrixReplica_eq_observable
#print axioms component_alternatingTrace_eq_observable
end
end ReflectedEntropy.CenteredNetworkSingletonMoment
