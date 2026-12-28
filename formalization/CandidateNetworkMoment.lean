import CenteredNetworkPurity

/-! # Fixed-candidate moments without outer-cut optimality

The outside of the candidate is actually averaged, rather than left random.
Consequently its perimeter and internal flow can be charged directly; no
global minimum outer region, uniqueness, or desired moment is a hypothesis.
-/
namespace ReflectedEntropy.CandidateNetworkMoment
noncomputable section
open Equiv Matrix MeasureTheory TensorContractions TensorNetworkWick
  NetworkReplicaGraph CenteredNetworkBlocks CenteredNetworkPhysicalRank
  CenteredNetworkDualMoment CenteredNetworkNormalization
  CenteredNetworkComparisonNormalization CenteredNetworkSingletonMoment
  UnequalBoundary BoundaryPermutations UnequalReplicaMoment UnequalReplicaEnsemble
  UnequalNetworkEnergy BlockSurvival BlockQuotient QuotientCut
  PermutationPartition PartitionContraction FlowExistence SingularValueMoments
  GraphBoundarySewing
open scoped BigOperators
attribute [local instance] Classical.propDecidable Classical.decEq
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [Fintype E]

structure CandidateGeometry (ends : E → V × V) (weight : E → ℝ)
    (A B C U D : Finset V) : Prop where
  weight_nonneg : ∀ e, 0 ≤ weight e
  AB_disjoint : Disjoint A B
  ABC_disjoint : Disjoint (A ∪ B) C
  A_nonempty : A.Nonempty
  B_nonempty : B.Nonempty
  A_subset_U : A ⊆ U
  B_subset_U : B ⊆ U
  C_disjoint_U : Disjoint C U
  A_subset_D : A ⊆ D
  B_disjoint_D : Disjoint B D
  minimum_D : ∀ Z : Finset V, A ⊆ Z → Disjoint B Z →
    cutCapacity ends (internalCapacity ends weight U) D ≤
      cutCapacity ends (internalCapacity ends weight U) Z

theorem averaged_survives {ell : ℕ}
    (ends : E → V × V) (weight : E → ℝ) (A B C U D : Finset V)
    (hg : CandidateGeometry ends weight A B C U D)
    (label : V → Perm (Label (fun _ : Replica ell => 0)))
    (hl : ∀ v, CenteredNetworkBlockReplica.allowed (bulkMask A B C) (centerMask U)
      (fun _ => true) Sigma.fst (sewnTwist (fun _ : Replica ell => 0) A B) v (label v)) :
    Survives (fun _ : Replica ell => 0) A B C Finset.univ U label := by
  constructor
  · intro v hv
    have ht : v ∈ (A ∪ B) ∪ C := Finset.mem_union_left _ (Finset.mem_union_left _ hv)
    simpa only [CenteredNetworkBlockReplica.allowed, bulkMask, if_pos ht,
      sewnTwist, if_pos hv] using hl v
  · intro v hv
    have hn : v ∉ A := fun ha => Finset.disjoint_left.mp hg.AB_disjoint ha hv
    have ht : v ∈ (A ∪ B) ∪ C := Finset.mem_union_left _ (Finset.mem_union_right _ hv)
    simpa only [CenteredNetworkBlockReplica.allowed, bulkMask, if_pos ht,
      sewnTwist, if_neg hn, if_pos hv] using hl v
  · intro v hv
    have hnAB : v ∉ A ∪ B := fun hab => Finset.disjoint_left.mp hg.ABC_disjoint hab hv
    have hnA : v ∉ A := fun ha => hnAB (Finset.mem_union_left _ ha)
    have hnB : v ∉ B := fun hb => hnAB (Finset.mem_union_right _ hb)
    have ht : v ∈ (A ∪ B) ∪ C := Finset.mem_union_right _ hv
    simpa only [CenteredNetworkBlockReplica.allowed, bulkMask, if_pos ht,
      sewnTwist, if_neg hnA, if_neg hnB] using hl v
  · intro v hv hvA hvB d hd
    have hvC : v ∉ C := fun hc => Finset.disjoint_left.mp hg.C_disjoint_U hc hv
    have ht : v ∉ (A ∪ B) ∪ C := by simp [hvA, hvB, hvC]
    have h := hl v
    simp only [CenteredNetworkBlockReplica.allowed, bulkMask, if_neg ht,
      centerMask, if_pos hv, modeAllowed, if_pos rfl] at h
    apply h d
    rw [preservesBlock_iff]
    intro r hr
    rcases r with ⟨e, j⟩
    change e = d at hr
    subst e
    exact hd j
  · intro v _ hu
    have hvA : v ∉ A := fun ha => hu (hg.A_subset_U ha)
    have hvB : v ∉ B := fun hb => hu (hg.B_subset_U hb)
    by_cases hvC : v ∈ C
    · have ht : v ∈ (A ∪ B) ∪ C := Finset.mem_union_right _ hvC
      have h : label v = 1 := by
        simpa only [CenteredNetworkBlockReplica.allowed, bulkMask, if_pos ht,
          sewnTwist, if_neg hvA, if_neg hvB] using hl v
      simp [h]
    · have ht : v ∉ (A ∪ B) ∪ C := by simp [hvA, hvB, hvC]
      simpa only [CenteredNetworkBlockReplica.allowed, bulkMask, if_neg ht,
        centerMask, if_neg hu, modeAllowed, Bool.false_eq_true, if_false,
        if_pos rfl] using hl v

theorem candidate_energy {ell : ℕ} (hell : 0 < ell)
    (ends : E → V × V) (weight : E → ℝ) (A B C U D : Finset V)
    (hg : CandidateGeometry ends weight A B C U D)
    (label : V → Perm (Label (fun _ : Replica ell => 0)))
    (hs : Survives (fun _ : Replica ell => 0) A B C Finset.univ U label) :
    (ell : ℝ) * cutCapacity ends weight U +
      2 * ((ell : ℝ) - 1) * cutCapacity ends (internalCapacity ends weight U) D ≤
      graphEnergy ends weight label := by
  let k : Replica ell → ℕ := fun _ => 0
  let q := fun v => cyclePartition (label v) ⊔ blocks k
  have ha : ∀ v ∈ U, (ell : ℝ) ≤ partitionDistance (q v) (blocks k) := by
    intro v hv
    apply active_join_distance_ge_ell (blocks k) (label v) ell (replica_blocks_card k)
    by_cases hvA : v ∈ A
    · rw [hs.boundary_A v hvA]
      exact sewn_gA_no_singleton k
    · by_cases hvB : v ∈ B
      · rw [hs.boundary_B v hvB]
        exact sewn_gB_no_singleton k
      · exact no_singleton_of_each_block_not_preserved k (label v) (hs.active v hv hvA hvB)
  have hi : ∀ v, v ∉ U → q v = blocks k := by
    intro v hv
    apply inactive_join_eq_blocks
    intro x
    exact (hs.inactive v (Finset.mem_univ _) hv x).symm
  obtain ⟨a, hA⟩ := hg.A_nonempty
  obtain ⟨b, hB⟩ := hg.B_nonempty
  have H := quotient_energy_ge_perimeter_cut ends weight hg.weight_nonneg U (blocks k) q
    ell ha hi (cyclePartition (sewn k (gA ell))) (cyclePartition (sewn k (gB ell)))
    A B D hg.AB_disjoint hA hB hg.A_subset_D hg.B_disjoint_D hg.minimum_D
    (fun v hv => by dsimp [q]; rw [hs.boundary_A v hv, sewn_join_blocks])
    (fun v hv => by dsimp [q]; rw [hs.boundary_B v hv, sewn_join_blocks])
  rw [sewn_boundary_distance hell k] at H
  apply H.trans
  unfold graphEnergy
  apply Finset.sum_le_sum
  intro e _
  apply mul_le_mul_of_nonneg_left _ (hg.weight_nonneg e)
  have HD := cayley_distance_ge_partition_contraction
    (label (ends e).2) (label (ends e).1) (blocks k)
  have HS := partitionDistance_symm (q (ends e).1) (q (ends e).2)
  change partitionDistance (q (ends e).2) (q (ends e).1) + _ ≤ _ at HD
  rw [HS]
  have HB := (le_add_of_nonneg_right (abs_nonneg
    (partitionDefect (blocks k) (cyclePartition (label (ends e).2)) -
      partitionDefect (blocks k) (cyclePartition (label (ends e).1))))).trans HD
  apply HB.trans_eq
  unfold PermutationLength.cayleyDistance
  apply congrArg (fun n : ℕ => (n : ℝ))
  exact congrArg (fun dec : DecidableEq (Label (fun _ : Replica ell => 0)) =>
    @PermutationLength.cayleyLength _ _ dec
      (label (ends e).2 * (label (ends e).1)⁻¹)) (Subsingleton.elim _ _)

theorem candidate_integer_moment_upper {ell : ℕ} (hell : 0 < ell)
    (ends : E → V × V) (dim : E → ℕ) (weight : E → ℝ)
    (A B C U D : Finset V) (hg : CandidateGeometry ends weight A B C U D)
    (χ : ℝ) (hχ : 1 ≤ χ) (hdim : ∀ e, (dim e : ℝ) = χ ^ weight e) :
    (∫ x, singularMoment
      (normalizedCoefficient ends dim (bulkMask A B C) (centerMask U)
        (terminalRegion (bulkMask A B C) A B) x) (2 * (ell : ℝ))
      ∂tensorEnsemble (LocalIndex ends dim)) ≤
      (((2 * ell).factorial : ℕ) : ℝ) ^ Fintype.card V *
        χ ^ (-(ell * cutCapacity ends weight U +
          2 * ((ell : ℝ) - 1) * cutCapacity ends (internalCapacity ends weight U) D)) := by
  have hχpos : 0 < χ := zero_lt_one.trans_le hχ
  have HE (x : (v : V) → LocalIndex ends dim v → Bool → ℝ) :=
    scaledCoefficient_eq_singleton χ 0 hχpos ends dim
      (bulkMask A B C) (centerMask U) (terminalRegion (bulkMask A B C) A B) x
  simp only [scaledCoefficient, zero_div, Real.rpow_zero, Complex.ofReal_one, one_smul] at HE
  simp_rw [HE]
  rw [scaled_component_moment_eq ell hell ends dim _ A B U χ 0 hχpos]
  have H := normalized_wick_count_bound ends dim (bulkMask A B C) (centerMask U)
    (fun _ => true) Sigma.fst (sewnTwist (fun _ : Replica ell => 0) A B)
    (boundaryNormalization χ 0 (totalLabels (fun _ : Replica ell => 0)) ell)
    (χ ^ (-(ell * cutCapacity ends weight U +
      2 * ((ell : ℝ) - 1) * cutCapacity ends (internalCapacity ends weight U) D)))
    (Real.rpow_nonneg hχpos.le _) ?_
  · simpa only [replica_label_card, totalLabels, Nat.zero_add, Finset.sum_const,
      Finset.card_univ, Replica, Fintype.card_sum, Fintype.card_fin, smul_eq_mul,
      mul_one, two_mul] using H
  · intro label hl
    rw [normalizedEdgeDiagram_eq_energy ends weight _ χ hχpos hdim,
      boundaryNormalization, mul_zero, Real.rpow_zero, one_mul]
    exact Real.rpow_le_rpow_of_exponent_le hχ
      (neg_le_neg (candidate_energy hell ends weight A B C U D hg label
        (averaged_survives ends weight A B C U D hg label hl)))

#print axioms averaged_survives
#print axioms candidate_energy
#print axioms candidate_integer_moment_upper
end
end ReflectedEntropy.CandidateNetworkMoment
