import EPWedgeAverage

/-! Ordinary replicas of a physical density after conditional Gaussian averaging.
Use the half graph and its boundary for the wedge specialization. -/
namespace EntanglementOfPurification.Lemma4
noncomputable section
open MeasureTheory Matrix Equiv ReflectedEntropy
open TensorContractions TensorNetworkWick NetworkReplicaGraph CutGramMatrix
  NetworkReplicaDualEnsemble NetworkReplicaDualLimit NetworkReplicaSewing
  CenteredNetworkWick CenteredNetworkNormalization CutGramGap PermutationLength
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 100000
set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [Fintype E]
variable (a : E → V × V) (d : E → ℕ) (b : V → Option Bool) (J : Finset V) (n : ℕ)

def activeJ (v : V) : Bool := decide (v ∈ J)
def noCenter (_ : V) : Bool := false
abbrev pins := cutPins n (bulk b) (retain b)

def Allowed (σ : V → Perm (Fin n)) : Prop :=
  ∀ v, CenteredNetworkReplica.allowed (activeJ J) noCenter (pins b n) v (σ v)

theorem allowed_vertex (v : V) (π : Perm (Fin n)) :
    CenteredNetworkReplica.allowed (activeJ J) noCenter (pins b n) v π ↔
      (v ∉ J → π = pins b n v) := by
  simp [CenteredNetworkReplica.allowed, activeJ, noCenter]

theorem pins_bulk (v : V) (hv : v ∈ S b) : pins b n v = 1 := by
  simp [pins, cutPins, (mem_S b v).mp hv]

theorem pins_terminal (t : Terminal (bulk b)) :
    pins b n t.val = if retain b t then (finRotate n)⁻¹ else 1 := by
  rw [pins, cutPins, dif_pos t.property]

/-- No restrictions at the retained random vertices. Every other site is pinned. -/
theorem allowed_iff (hJ : J ⊆ S b) (σ : V → Perm (Fin n)) :
    Allowed b J n σ ↔
      (∀ v ∈ S b \ J, σ v = 1) ∧
      (∀ t : Terminal (bulk b), σ t.val = if retain b t then (finRotate n)⁻¹ else 1) := by
  simp only [Allowed, allowed_vertex]
  constructor
  · intro h
    constructor
    · intro v hv
      obtain ⟨hs, hj⟩ := Finset.mem_sdiff.mp hv
      exact (h v hj).trans (pins_bulk b n v hs)
    · intro t
      exact (h t.val (fun hj => t.property ((mem_S b _).mp (hJ hj)))).trans (pins_terminal b n t)
  · rintro ⟨h₁,h₂⟩ v hj
    by_cases hs : v ∈ S b
    · exact (h₁ v (Finset.mem_sdiff.mpr ⟨hs,hj⟩)).trans (pins_bulk b n v hs).symm
    · let t : Terminal (bulk b) := ⟨v, fun hv => hs ((mem_S b v).mpr hv)⟩
      exact (h₂ t).trans (pins_terminal b n t).symm

/-- Sew the physical matrix with its original terminal set. An averaged bulk
site contributes a product of identity deltas across the replicas. -/
theorem partial_matrixReplica (hJ : J ⊆ S b) (x : Sample a d) :
    matrixReplica a d (bulk b) (fun _ => localJ a d b J x) (pins b n) =
      CenteredNetworkReplica.observable a d (activeJ J) noCenter (pins b n) x := by
  rw [matrixReplica_eq_graphReplica]
  unfold graphReplica CenteredNetworkReplica.observable
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  unfold CenteredNetworkReplica.integrand
  let A : V → ℂ := fun v => ∏ r : Fin n,
    if v ∈ J then gaussianDouble (x v)
      (graphAssignment a d v (i r)) (graphAssignment a d v (j r))
    else delta (graphAssignment a d v (i r)) (graphAssignment a d v (j r))
  let B : V → ℂ := fun v => ∏ r : Fin n,
    if graphAssignment a d v (j (pins b n v r)) = graphAssignment a d v (i r) then 1 else 0
  calc
    _ = (∏ v : {v // bulk b v = true}, A v.val) *
        ∏ v : Terminal (bulk b), B v.val := mul_comm _ _
    _ = ∏ v, if bulk b v = true then A v else B v := (vertex_split _ A B).symm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro v _
      by_cases hj : v ∈ J
      · have hb := (mem_S b v).mp (hJ hj)
        simp [A, hb, hj, CenteredNetworkReplica.vertexFactor, activeJ, noCenter,
          gaussianDouble, Finset.prod_mul_distrib]
      · by_cases hb : bulk b v = true
        · have hp := pins_bulk b n v ((mem_S b v).mpr hb)
          simp [A, hb, hj, CenteredNetworkReplica.vertexFactor, activeJ, hp, delta]
        · simp [B, hb, hj, CenteredNetworkReplica.vertexFactor, activeJ]

theorem partial_trace_power_observable (hJ : J ⊆ S b) (hn : 0 < n) (x : Sample a d) :
    trace (QJ a d b J x ^ n) = ((bondDimension d)⁻¹ : ℂ)^n *
      CenteredNetworkReplica.observable a d (activeJ J) noCenter (pins b n) x := by
  cases n with
  | zero => omega
  | succ k =>
    rw [partial_average_eq_cutMatrix, smul_pow, trace_smul, smul_eq_mul,
      trace_cutMatrix_power]
    exact congrArg (fun z => ((bondDimension d)⁻¹ : ℂ)^(k+1) * z)
      (partial_matrixReplica a d b J (k+1) hJ x)

theorem partial_trace_integrable (hJ : J ⊆ S b) (hn : 0 < n) :
    Integrable (fun x => trace (QJ a d b J x ^ n)) (tensorEnsemble (LocalIndex a d)) := by
  simp_rw [partial_trace_power_observable a d b J n hJ hn]
  apply Integrable.const_mul
  unfold CenteredNetworkReplica.observable
  exact integrable_finset_sum _ fun _ _ => integrable_finset_sum _ fun _ _ =>
    CenteredNetworkReplica.integrand_integrable _ _ _ _ _ _ _

theorem partial_trace_re_integrable (hJ : J ⊆ S b) (hn : 0 < n) :
    Integrable (fun x => (trace (QJ a d b J x ^ n)).re) (tensorEnsemble (LocalIndex a d)) :=
  (partial_trace_integrable a d b J n hJ hn).re

/-- The bond scalar supplies one denominator per edge per replica.
Keep the replica type generic here so cycle counting uses the same
decidable equality as the Wick and normalized diagram definitions. -/
private theorem normalized_wick {α : Type*} [Fintype α] (τ : V → Perm α) :
    ((bondDimension d)⁻¹ : ℂ) ^ Fintype.card α *
      (∫ x, CenteredNetworkReplica.observable a d (activeJ J) noCenter τ x
        ∂tensorEnsemble (LocalIndex a d)) =
      ((∑ σ : V → Perm α, if ∀ v, CenteredNetworkReplica.allowed (activeJ J)
        noCenter τ v (σ v) then normalizedEdgeDiagram a (fun e => (d e : ℝ)) σ
        else 0 : ℝ) : ℂ) := by
  rw [CenteredNetworkReplica.observable_wick, Finset.mul_sum, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro σ _
  by_cases h : ∀ v, CenteredNetworkReplica.allowed (activeJ J) noCenter τ v (σ v)
  · rw [if_pos h]
    have hi : (∏ v, if CenteredNetworkReplica.allowed (activeJ J) noCenter τ v (σ v)
        then (1 : ℂ) else 0) = 1 := by simp [h]
    rw [hi, one_mul, inv_pow, inv_mul_eq_div]
    unfold normalizedEdgeDiagram bondDimension
    rw [Finset.prod_div_distrib, Finset.prod_pow]
    push_cast
    rfl
  · rw [if_neg h]
    obtain ⟨v,hv⟩ := not_forall.mp h
    rw [Finset.prod_eq_zero (Finset.mem_univ v) (if_neg hv)]
    simp

/-- Complex moment of the actual conditional average. The right side is real. -/
theorem partial_trace_wick (hJ : J ⊆ S b) (hn : 0 < n) :
    (∫ x, trace (QJ a d b J x ^ n) ∂tensorEnsemble (LocalIndex a d)) =
      ((∑ σ : V → Perm (Fin n), if Allowed b J n σ then
        normalizedEdgeDiagram a (fun e => (d e : ℝ)) σ else 0 : ℝ) : ℂ) := by
  simp_rw [partial_trace_power_observable a d b J n hJ hn]
  rw [integral_const_mul]
  have h := normalized_wick a d J (pins b n)
  rw [Fintype.card_fin] at h
  refine h.trans ?_
  apply congrArg Complex.ofReal
  apply Finset.sum_congr (by ext; simp only [Finset.mem_univ])
  intro σ _
  unfold Allowed
  split_ifs <;> rfl

/-- Exact ordinary moment, with no cut or large-dimension assumptions. -/
theorem partial_replica (hJ : J ⊆ S b) (hn : 0 < n) :
    (∫ x, (trace (QJ a d b J x ^ n)).re ∂tensorEnsemble (LocalIndex a d)) =
      ∑ σ : V → Perm (Fin n), if Allowed b J n σ then
        normalizedEdgeDiagram a (fun e => (d e : ℝ)) σ else 0 := by
  have h := integral_re (partial_trace_integrable a d b J n hJ hn)
  simp only [RCLike.re_eq_complex_re] at h
  rw [h, partial_trace_wick a d b J n hJ hn, Complex.ofReal_re]

private theorem diagram_distance {α : Type*} [Fintype α] (hd : ∀ e, 0 < d e)
    (σ : V → Perm α) :
    normalizedEdgeDiagram a (fun e => (d e : ℝ)) σ =
      ∏ e, (d e : ℝ) ^ (-(cayleyDistance (σ (a e).2) (σ (a e).1) : ℝ)) := by
  apply Finset.prod_congr rfl
  intro e _
  exact normalized_loop_factor _ (Nat.cast_pos.mpr (hd e))

theorem partial_replica_distance (hJ : J ⊆ S b) (hn : 0 < n) (hd : ∀ e, 0 < d e) :
    (∫ x, (trace (QJ a d b J x ^ n)).re ∂tensorEnsemble (LocalIndex a d)) =
      ∑ σ : V → Perm (Fin n), if Allowed b J n σ then
        ∏ e, (d e : ℝ) ^ (-(cayleyDistance (σ (a e).2) (σ (a e).1) : ℝ)) else 0 := by
  rw [partial_replica a d b J n hJ hn]
  apply Finset.sum_congr rfl
  intro σ _
  rw [diagram_distance a d hd]
  split_ifs
  · apply Finset.prod_congr rfl
    intro e _
    exact congrArg (fun dec : DecidableEq (Fin n) =>
      (d e : ℝ) ^ (-(@cayleyDistance (Fin n) inferInstance dec (σ (a e).2) (σ (a e).1) : ℝ)))
      (Subsingleton.elim _ _)
  · rfl

theorem partial_replica_energy (hJ : J ⊆ S b) (hn : 0 < n)
    (w : E → ℝ) (D : ℝ) (hD : 0 < D) (hd : ∀ e, (d e : ℝ) = D ^ w e) :
    (∫ x, (trace (QJ a d b J x ^ n)).re ∂tensorEnsemble (LocalIndex a d)) =
      ∑ σ : V → Perm (Fin n), if Allowed b J n σ then D ^ (-graphEnergy a w σ) else 0 := by
  rw [partial_replica a d b J n hJ hn]
  simp_rw [normalizedEdgeDiagram_eq_energy a w (fun e => (d e : ℝ)) D hD hd]

/-! Boundary checks. -/

theorem allowed_empty_iff (σ : V → Perm (Fin n)) :
    Allowed b ∅ n σ ↔ σ = pins b n := by
  simp [Allowed, allowed_vertex, funext_iff]

theorem empty_replica (hn : 0 < n) :
    (∫ x, (trace (QJ a d b ∅ x ^ n)).re ∂tensorEnsemble (LocalIndex a d)) =
      normalizedEdgeDiagram a (fun e => (d e : ℝ)) (pins b n) := by
  rw [partial_replica a d b ∅ n (Finset.empty_subset _) hn]
  simp [allowed_empty_iff]

theorem empty_bulk_replica (hs : S b = ∅) (hn : 0 < n) :
    (∫ x, (trace (QJ a d b J x ^ n)).re ∂tensorEnsemble (LocalIndex a d)) =
      normalizedEdgeDiagram a (fun e => (d e : ℝ)) (pins b n) := by
  have he : QJ a d b J = QJ a d b ∅ := funext fun x =>
    (empty_bulk a d b hs J x).1.trans (empty_bulk a d b hs ∅ x).1.symm
  rw [he, empty_replica a d b n hn]

theorem full_replica (hn : 0 < n) :
    (∫ x, (trace (Q a d b x ^ n)).re ∂tensorEnsemble (LocalIndex a d)) =
      ∑ σ : V → Perm (Fin n), if ∀ t : Terminal (bulk b),
        σ t.val = (if retain b t then (finRotate n)⁻¹ else 1) then
          normalizedEdgeDiagram a (fun e => (d e : ℝ)) σ else 0 := by
  rw [← funext (partial_full a d b), partial_replica a d b (S b) n (Finset.Subset.refl _) hn]
  simp [allowed_iff b (S b) n (Finset.Subset.refl _)]

/-- The only one-replica labeling has unit weight, for every partial average. -/
theorem expected_trace_QJ (hJ : J ⊆ S b) (hd : ∀ e, 0 < d e) :
    (∫ x, trace (QJ a d b J x) ∂tensorEnsemble (LocalIndex a d)) = 1 := by
  have hw := partial_trace_wick a d b J 1 hJ (by decide)
  simp only [pow_one] at hw
  rw [hw, Finset.sum_eq_single (pins b 1)]
  · have ha : Allowed b J 1 (pins b 1) := by simp [Allowed, allowed_vertex]
    rw [if_pos ha, diagram_distance a d hd]
    have hp : ∀ v, pins b 1 v = 1 := fun _ => Subsingleton.elim _ _
    simp [hp, cayleyDistance_self]
  · intro σ _ hne
    exact False.elim (hne (Subsingleton.elim _ _))
  · exact fun h => False.elim (h (Finset.mem_univ _))

theorem partial_replica_one (hJ : J ⊆ S b) (hd : ∀ e, 0 < d e) :
    (∫ x, (trace (QJ a d b J x ^ 1)).re ∂tensorEnsemble (LocalIndex a d)) = 1 := by
  have h := integral_re (partial_trace_integrable a d b J 1 hJ (by decide))
  simp only [RCLike.re_eq_complex_re] at h
  rw [h]
  simp only [pow_one, expected_trace_QJ a d b J hJ hd, Complex.one_re]

end
end EntanglementOfPurification.Lemma4

