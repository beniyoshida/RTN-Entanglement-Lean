import CutGramBond
import CutGramReplica

/-! # The actual deterministic empty cut-Gram component -/
namespace ReflectedEntropy.CutGramIdentity
noncomputable section
open Equiv TensorContractions TensorNetworkWick NetworkReplicaGraph CutGramMatrix
  CutGramCutGraph CutGramCardinality CutGramBond CutGramReplica CenteredNetworkWick
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [Fintype E]

theorem indicator_irrel (p : Prop) (a b : Decidable p) :
    @ite ℂ p a 1 0 = @ite ℂ p b 1 0 :=
  congrArg (fun c : Decidable p => @ite ℂ p c 1 0) (Subsingleton.elim a b)

theorem cutMatrix_congr_fintype (ends : E → V × V) (d : E → ℕ) (bulk : V → Bool)
    (cut : Terminal bulk → Bool)
    (Fo₁ Fo₂ : Fintype (Output cut (fun v => LocalIndex ends d v.val)))
    (F G : (v : {v // bulk v = true}) → LocalIndex ends d v.val → LocalIndex ends d v.val → ℂ)
    (H : ∀ v i j, F v i j = G v i j) :
    @cutMatrix V E inferInstance inferInstance ends d bulk cut Fo₁ F =
      @cutMatrix V E inferInstance inferInstance ends d bulk cut Fo₂ G := by
  cases Subsingleton.elim Fo₁ Fo₂
  exact congrArg (@cutMatrix V E inferInstance inferInstance ends d bulk cut Fo₁)
    (funext fun v => funext fun i => funext fun j => H v i j)

theorem component_empty_eq_delta (ends : E → V × V) (d : E → ℕ) (bulk : V → Bool)
    (cut : Terminal bulk → Bool) (x : (v : V) → LocalIndex ends d v → Bool → ℝ) :
    component ends d bulk (fun _ => false) cut x =
      cutMatrix ends d bulk cut (fun _ i j => delta i j) := by
  unfold component
  apply cutMatrix_congr_fintype
  intro v i j
  simp only [localComponent, Bool.false_eq_true, if_false]

theorem sum_pair_indicators {I R : Type*} [Fintype I] [Fintype R] (k l : I) :
    (∑ p : I × R, (if k = p.1 then (1 : ℂ) else 0) *
      (if l = p.1 then (1 : ℂ) else 0)) =
      (Fintype.card R : ℂ) * (if k = l then 1 else 0) := by
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Finset.sum_eq_single k]
  · by_cases h : k = l <;> simp [h, eq_comm]
  · intro p _ hp
    simp [Ne.symm hp]
  · simp


def outputAssignment (ends : E → V × V) (d : E → ℕ) (bulk : V → Bool)
    (cut : Terminal bulk → Bool) (i : (e : E) → Fin (d e)) :
    Output cut (fun v => LocalIndex ends d v.val) :=
  fun t => graphAssignment ends d t.val.val i

theorem assemble_assignment_iff (ends : E → V × V) (d : E → ℕ) (bulk : V → Bool)
    (cut : Terminal bulk → Bool)
    (k : Input cut (fun v => LocalIndex ends d v.val))
    (o : Output cut (fun v => LocalIndex ends d v.val)) (i : (e : E) → Fin (d e)) :
    (∀ t : Terminal bulk, assemble cut k o t = graphAssignment ends d t.val i) ↔
      k = inputAssignment ends d bulk cut i ∧ o = outputAssignment ends d bulk cut i := by
  constructor
  · intro H
    constructor
    · funext t
      simpa only [assemble, t.property, dite_true] using H t.val
    · funext t
      simpa only [assemble, dif_neg t.property] using H t.val
  · rintro ⟨rfl, rfl⟩ t
    unfold assemble inputAssignment outputAssignment
    split_ifs <;> rfl

theorem boundaryKernel_assemble (ends : E → V × V) (d : E → ℕ) (bulk : V → Bool)
    (cut : Terminal bulk → Bool)
    (k : Input cut (fun v => LocalIndex ends d v.val))
    (o : Output cut (fun v => LocalIndex ends d v.val)) (i : (e : E) → Fin (d e)) :
    boundaryKernel ends d bulk (assemble cut k o) i =
      (if k = inputAssignment ends d bulk cut i then (1 : ℂ) else 0) *
      (if o = outputAssignment ends d bulk cut i then (1 : ℂ) else 0) := by
  unfold boundaryKernel
  simp only [Fintype.prod_ite_zero, Finset.prod_const_one, assemble_assignment_iff]
  by_cases hk : k = inputAssignment ends d bulk cut i <;>
    by_cases ho : o = outputAssignment ends d bulk cut i <;> simp [hk, ho]

/-- Summing the actual output indices sews precisely their local identity,
while retaining the two input boundary constraints. -/
theorem output_sewing (ends : E → V × V) (d : E → ℕ) (bulk : V → Bool)
    (cut : Terminal bulk → Bool)
    (k l : Input cut (fun v => LocalIndex ends d v.val))
    (i j : (e : E) → Fin (d e)) :
    (∑ o : Output cut (fun v => LocalIndex ends d v.val),
      boundaryKernel ends d bulk (assemble cut k o) i *
        boundaryKernel ends d bulk (assemble cut l o) j) =
      (if k = inputAssignment ends d bulk cut i then (1 : ℂ) else 0) *
      (if l = inputAssignment ends d bulk cut j then (1 : ℂ) else 0) *
      delta (outputAssignment ends d bulk cut i) (outputAssignment ends d bulk cut j) := by
  simp_rw [boundaryKernel_assemble]
  by_cases hk : k = inputAssignment ends d bulk cut i <;>
    by_cases hl : l = inputAssignment ends d bulk cut j <;>
    simp only [hk, hl, if_true, if_false, one_mul, zero_mul, mul_zero, Finset.sum_const_zero]
  rw [Finset.sum_eq_single (outputAssignment ends d bulk cut i)]
  · simp [delta, eq_comm]
  · intro o _ ho
    simp only [ho, if_false, zero_mul]
  · simp

/-- In a half graph, the actual local indices at its original side vertices
jointly determine every half-edge bond index. -/
theorem side_assignment_injective (ends : E → V × V) (d : E → ℕ) (side : V → Bool)
    (i j : (e : HalfEdge ends side) → Fin (d e.val))
    (H : ∀ v : SideVertex side,
      graphAssignment (halfEnds ends side) (fun e => d e.val) (Sum.inl v) i =
      graphAssignment (halfEnds ends side) (fun e => d e.val) (Sum.inl v) j) : i = j := by
  funext e
  rcases e.property with ht | hh
  · let v : SideVertex side := ⟨(ends e.val).1, ht⟩
    let h : EndpointLeg (halfEnds ends side) (Sum.inl v) := ⟨(e, false), by
      simp [EndpointLeg, halfEnds, halfTail, ht, v]⟩
    exact congrFun (H v) h
  · let v : SideVertex side := ⟨(ends e.val).2, hh⟩
    let h : EndpointLeg (halfEnds ends side) (Sum.inl v) := ⟨(e, true), by
      simp [EndpointLeg, halfEnds, halfHead, hh, v]⟩
    exact congrFun (H v) h

/-- Bulk local identity constraints and sewn physical outputs jointly force
the two complete half-bond assignments to agree. -/
theorem noninput_assignment_iff (ends : E → V × V) (d : E → ℕ) (bulk side : V → Bool)
    (i j : (e : HalfEdge ends side) → Fin (d e.val)) :
    ((∀ v : {v // halfBulk ends bulk side v = true},
      graphAssignment (halfEnds ends side) (fun e => d e.val) v.val j =
        graphAssignment (halfEnds ends side) (fun e => d e.val) v.val i) ∧
      outputAssignment (halfEnds ends side) (fun e => d e.val) (halfBulk ends bulk side)
          (halfCut ends bulk side) j =
        outputAssignment (halfEnds ends side) (fun e => d e.val) (halfBulk ends bulk side)
          (halfCut ends bulk side) i) ↔ j = i := by
  constructor
  · rintro ⟨HB, HO⟩
    apply side_assignment_injective
    intro v
    by_cases hb : bulk v.val = true
    · exact HB ⟨Sum.inl v, hb⟩
    · let t : Terminal (halfBulk ends bulk side) := ⟨Sum.inl v, hb⟩
      let o : {t : Terminal (halfBulk ends bulk side) // halfCut ends bulk side t ≠ true} :=
        ⟨t, by simp [halfCut, t]⟩
      exact congrFun HO o
  · rintro rfl
    exact ⟨fun _ => rfl, rfl⟩

theorem bulk_output_delta (ends : E → V × V) (d : E → ℕ) (bulk side : V → Bool)
    (i j : (e : HalfEdge ends side) → Fin (d e.val)) :
    (∏ v : {v // halfBulk ends bulk side v = true},
      delta (graphAssignment (halfEnds ends side) (fun e => d e.val) v.val i)
        (graphAssignment (halfEnds ends side) (fun e => d e.val) v.val j)) *
      delta
        (outputAssignment (halfEnds ends side) (fun e => d e.val) (halfBulk ends bulk side)
          (halfCut ends bulk side) i)
        (outputAssignment (halfEnds ends side) (fun e => d e.val) (halfBulk ends bulk side)
          (halfCut ends bulk side) j) = delta i j := by
  unfold delta
  simp only [Fintype.prod_ite_zero, Finset.prod_const_one]
  have H := noninput_assignment_iff ends d bulk side i j
  by_cases hb : ∀ v : {v // halfBulk ends bulk side v = true},
      graphAssignment (halfEnds ends side) (fun e => d e.val) v.val j =
        graphAssignment (halfEnds ends side) (fun e => d e.val) v.val i
  · by_cases ho : outputAssignment (halfEnds ends side) (fun e => d e.val)
        (halfBulk ends bulk side) (halfCut ends bulk side) j =
      outputAssignment (halfEnds ends side) (fun e => d e.val)
        (halfBulk ends bulk side) (halfCut ends bulk side) i
    · simp [hb, ho, H.mp ⟨hb, ho⟩]
    · have hj : j ≠ i := by intro he; subst j; exact ho rfl
      simp only [hb, ho, hj, if_true, if_false, mul_zero]
  · have hj : j ≠ i := by intro he; subst j; exact hb (fun _ => rfl)
    simp only [hb, hj, if_false, zero_mul]

/-- Contracting deterministic local identities and tracing actual outputs
leaves the finite fiber-counting kernel of the cut input assignment. -/
theorem cutMatrix_delta_eq_input_sum_generic (ends : E → V × V) (d : E → ℕ)
    (bulk : V → Bool) (cut : Terminal bulk → Bool)
    (HD : ∀ i j : (e : E) → Fin (d e),
      (∏ v : {v // bulk v = true}, delta (graphAssignment ends d v.val i)
        (graphAssignment ends d v.val j)) *
        delta (outputAssignment ends d bulk cut i) (outputAssignment ends d bulk cut j) = delta i j)
    (k l : Input cut
      (fun v => LocalIndex ends d v.val)) :
    cutMatrix ends d bulk
      cut (fun _ i j => delta i j) k l =
      ∑ i : (e : E) → Fin (d e),
        (if k = inputAssignment ends d
          bulk cut i then (1 : ℂ) else 0) *
        (if l = inputAssignment ends d
          bulk cut i then (1 : ℂ) else 0) := by
  unfold cutMatrix partialTrace openDouble
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2
    ext i
    rw [Finset.sum_comm]
  apply Finset.sum_congr (by apply Finset.ext; intro a; simp only [Finset.mem_univ])
  intro i _
  have HT : ∀ j : (e : E) → Fin (d e),
      ((if k = inputAssignment ends d
          bulk cut i then (1 : ℂ) else 0) *
        (if l = inputAssignment ends d
          bulk cut j then (1 : ℂ) else 0) *
        delta (outputAssignment ends d
          bulk cut i)
          (outputAssignment ends d
          bulk cut j)) *
        (∏ v : {v // bulk v = true},
          delta (graphAssignment ends d v.val i)
            (graphAssignment ends d v.val j)) =
      (if k = inputAssignment ends d
          bulk cut i then (1 : ℂ) else 0) *
        (if l = inputAssignment ends d
          bulk cut j then (1 : ℂ) else 0) * delta i j := by
    intro j
    let a : ℂ := if k = inputAssignment ends d
      bulk cut i then 1 else 0
    let b : ℂ := if l = inputAssignment ends d
      bulk cut j then 1 else 0
    let c := delta (outputAssignment ends d
      bulk cut i)
      (outputAssignment ends d
      bulk cut j)
    let P := ∏ v : {v // bulk v = true},
      delta (graphAssignment ends d v.val i)
        (graphAssignment ends d v.val j)
    change (a * b * c) * P = (a * b) * delta i j
    have HB : P * c = delta i j := HD i j
    exact (mul_assoc (a * b) c P).trans
      ((congrArg (fun z => (a * b) * z) (mul_comm c P)).trans
        (congrArg (fun z => (a * b) * z) HB))
  have HS : (∑ j : (e : E) → Fin (d e),
      ∑ o : Output cut
        (fun v => LocalIndex ends d v.val),
        (boundaryKernel ends d bulk
          (assemble cut k o) i *
        boundaryKernel ends d bulk
          (assemble cut l o) j) *
        ∏ v : {v // bulk v = true},
          delta (graphAssignment ends d v.val i)
            (graphAssignment ends d v.val j)) =
      ∑ j : (e : E) → Fin (d e),
        (if k = inputAssignment ends d
          bulk cut i then (1 : ℂ) else 0) *
        (if l = inputAssignment ends d
          bulk cut j then (1 : ℂ) else 0) * delta i j := by
    apply Finset.sum_congr (by apply Finset.ext; intro a; simp only [Finset.mem_univ])
    intro j _
    rw [← Finset.sum_mul]
    have HO := congrArg (fun z => z * ∏ v : {v // bulk v = true},
      delta (graphAssignment ends d v.val i)
        (graphAssignment ends d v.val j))
      (output_sewing ends d bulk
        cut k l i j)
    exact HO.trans (HT j)
  refine HS.trans ?_
  simp [delta]



theorem cutMatrix_delta_eq_input_sum (ends : E → V × V) (d : E → ℕ) (bulk side : V → Bool)
    (k l : Input (halfCut ends bulk side)
      (fun v => LocalIndex (halfEnds ends side) (fun e => d e.val) v.val)) :
    cutMatrix (halfEnds ends side) (fun e => d e.val) (halfBulk ends bulk side)
      (halfCut ends bulk side) (fun _ i j => delta i j) k l =
      ∑ i : (e : HalfEdge ends side) → Fin (d e.val),
        (if k = inputAssignment (halfEnds ends side) (fun e => d e.val)
          (halfBulk ends bulk side) (halfCut ends bulk side) i then (1 : ℂ) else 0) *
        (if l = inputAssignment (halfEnds ends side) (fun e => d e.val)
          (halfBulk ends bulk side) (halfCut ends bulk side) i then (1 : ℂ) else 0) := by
  have HG := cutMatrix_delta_eq_input_sum_generic (halfEnds ends side) (fun e => d e.val)
    (halfBulk ends bulk side) (halfCut ends bulk side) (by
      intro i j
      have HB := bulk_output_delta ends d bulk side i j
      refine Eq.trans ?_ (HB.trans ?_)
      · apply congrArg₂ (· * ·)
        · apply Finset.prod_congr (by apply Finset.ext; intro v; simp only [Finset.mem_univ])
          intro v _
          exact congrArg (fun dec : DecidableEq
              (LocalIndex (halfEnds ends side) (fun e => d e.val) v.val) =>
            @delta _ dec
              (graphAssignment (halfEnds ends side) (fun e => d e.val) v.val i)
              (graphAssignment (halfEnds ends side) (fun e => d e.val) v.val j))
            (Subsingleton.elim _ _)
        · exact congrArg (fun dec : DecidableEq
              (Output (halfCut ends bulk side)
                (fun v => LocalIndex (halfEnds ends side) (fun e => d e.val) v.val)) =>
            @delta _ dec
              (outputAssignment (halfEnds ends side) (fun e => d e.val) (halfBulk ends bulk side)
                (halfCut ends bulk side) i)
              (outputAssignment (halfEnds ends side) (fun e => d e.val) (halfBulk ends bulk side)
                (halfCut ends bulk side) j)) (Subsingleton.elim _ _)
      · exact congrArg (fun dec : DecidableEq ((e : HalfEdge ends side) → Fin (d e.val)) =>
          @delta _ dec i j) (Subsingleton.elim _ _)
    ) k l
  refine Eq.trans ?_ (HG.trans ?_)
  · apply congrArg₂
      (fun (Fo : Fintype (Output (halfCut ends bulk side)
          (fun v => LocalIndex (halfEnds ends side) (fun e => d e.val) v.val)))
        (F : (v : {v // halfBulk ends bulk side v = true}) →
          LocalIndex (halfEnds ends side) (fun e => d e.val) v.val →
          LocalIndex (halfEnds ends side) (fun e => d e.val) v.val → ℂ) =>
        @cutMatrix (HalfVertex ends side) (HalfEdge ends side) inferInstance inferInstance
          (halfEnds ends side) (fun e => d e.val) (halfBulk ends bulk side)
          (halfCut ends bulk side) Fo F k l)
    · exact Subsingleton.elim _ _
    · funext v i j
      exact congrArg (fun dec : DecidableEq
          (LocalIndex (halfEnds ends side) (fun e => d e.val) v.val) =>
        @delta _ dec i j) (Subsingleton.elim _ _)
  · apply Finset.sum_congr (by apply Finset.ext; intro i; simp only [Finset.mem_univ])
    intro i _
    apply congrArg₂ (· * ·)
    · exact indicator_irrel _ _ _
    · exact indicator_irrel _ _ _

theorem cutMatrix_delta_eq_card_smul_one (ends : E → V × V) (d : E → ℕ)
    (bulk side : V → Bool) :
    cutMatrix (halfEnds ends side) (fun e => d e.val) (halfBulk ends bulk side)
      (halfCut ends bulk side) (fun _ i j => delta i j) =
      (Fintype.card ((e : InternalHalfEdge ends side) → Fin (d e.val.val)) : ℂ) • 1 := by
  ext k l
  have HC := cutMatrix_delta_eq_input_sum ends d bulk side k l
  have HE := Fintype.sum_equiv (halfBondEquiv ends d bulk side).symm
    (fun p => (if k = p.1 then (1 : ℂ) else 0) * (if l = p.1 then (1 : ℂ) else 0))
    (fun i =>
      (if k = inputAssignment (halfEnds ends side) (fun e => d e.val)
          (halfBulk ends bulk side) (halfCut ends bulk side) i then (1 : ℂ) else 0) *
        (if l = inputAssignment (halfEnds ends side) (fun e => d e.val)
          (halfBulk ends bulk side) (halfCut ends bulk side) i then (1 : ℂ) else 0))
    (by
      intro p
      exact (congrArg (fun a => (if k = a then (1 : ℂ) else 0) *
          (if l = a then (1 : ℂ) else 0))
        (halfBondEquiv_symm_input ends d bulk side p)).symm)
  refine HC.trans (HE.symm.trans ?_)
  have HG := sum_pair_indicators
    (R := ((e : InternalHalfEdge ends side) → Fin (d e.val.val))) k l
  refine Eq.trans ?_ (HG.trans ?_)
  · apply Finset.sum_congr (by apply Finset.ext; intro p; simp only [Finset.mem_univ])
    intro p _
    apply congrArg₂ (· * ·)
    · exact indicator_irrel _ _ _
    · exact indicator_irrel _ _ _
  · simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]

theorem half_totalDimension_eq_card_product (ends : E → V × V) (d : E → ℕ)
    (bulk side : V → Bool) :
    CutGramMoment.totalDimension (fun e : HalfEdge ends side => d e.val) =
      (Fintype.card (Input (halfCut ends bulk side)
        (fun v => LocalIndex (halfEnds ends side) (fun e => d e.val) v.val)) : ℝ) *
      Fintype.card ((e : InternalHalfEdge ends side) → Fin (d e.val.val)) := by
  have H := Fintype.card_congr (halfBondEquiv ends d bulk side)
  rw [Fintype.card_pi, Fintype.card_prod] at H
  simp only [Fintype.card_fin] at H
  unfold CutGramMoment.totalDimension
  exact_mod_cast H

/-- The deterministic empty component of an actual half graph is exactly the
identity after the normalization used in the graph moment theorem. -/
theorem normalizedComponent_empty_eq_one (ends : E → V × V) (d : E → ℕ)
    (hd : ∀ e, 0 < d e) (bulk side : V → Bool)
    (x : (v : HalfVertex ends side) →
      LocalIndex (halfEnds ends side) (fun e => d e.val) v → Bool → ℝ) :
    CutGramMoment.normalizedComponent (halfEnds ends side) (fun e => d e.val)
      (halfBulk ends bulk side) (fun _ => false) (halfCut ends bulk side) x = 1 := by
  have HC₀ := component_empty_eq_delta (halfEnds ends side) (fun e => d e.val)
    (halfBulk ends bulk side) (halfCut ends bulk side) x
  have HC : component (halfEnds ends side) (fun e => d e.val) (halfBulk ends bulk side)
      (fun _ => false) (halfCut ends bulk side) x =
      cutMatrix (halfEnds ends side) (fun e => d e.val) (halfBulk ends bulk side)
        (halfCut ends bulk side) (fun _ i j => delta i j) := by
    refine HC₀.trans ?_
    apply cutMatrix_congr_fintype
    intro v i j
    exact congrArg (fun dec : DecidableEq
        (LocalIndex (halfEnds ends side) (fun e => d e.val) v.val) =>
      @delta _ dec i j) (Subsingleton.elim _ _)
  have HT : 0 < CutGramMoment.totalDimension (fun e : HalfEdge ends side => d e.val) := by
    exact Finset.prod_pos (fun e _ => by exact_mod_cast hd e.val)
  have HM := half_totalDimension_eq_card_product ends d bulk side
  have HK := input_card_eq_cutDimension ends d bulk side
  have HS :
      (CutGramMoment.cutDimension (halfEnds ends side) (fun e => d e.val)
        (CutGramGap.baseCut (halfBulk ends bulk side) (halfCut ends bulk side)) /
          CutGramMoment.totalDimension (fun e : HalfEdge ends side => d e.val)) *
        Fintype.card ((e : InternalHalfEdge ends side) → Fin (d e.val.val)) = 1 := by
    rw [← HK, div_mul_eq_mul_div, ← HM, div_self HT.ne']
  unfold CutGramMoment.normalizedComponent
  rw [HC, cutMatrix_delta_eq_card_smul_one, smul_smul]
  have HS' :
      ((CutGramMoment.cutDimension (halfEnds ends side) (fun e => d e.val)
        (CutGramGap.baseCut (halfBulk ends bulk side) (halfCut ends bulk side)) /
          CutGramMoment.totalDimension (fun e : HalfEdge ends side => d e.val) : ℝ) : ℂ) *
        (Fintype.card ((e : InternalHalfEdge ends side) → Fin (d e.val.val)) : ℂ) = 1 := by
    exact_mod_cast HS
  rw [HS', one_smul]

#print axioms assemble_assignment_iff
#print axioms indicator_irrel
#print axioms cutMatrix_congr_fintype
#print axioms component_empty_eq_delta
#print axioms sum_pair_indicators
#print axioms boundaryKernel_assemble
#print axioms output_sewing
#print axioms side_assignment_injective
#print axioms noninput_assignment_iff
#print axioms bulk_output_delta
#print axioms cutMatrix_delta_eq_input_sum_generic
#print axioms cutMatrix_delta_eq_input_sum
#print axioms cutMatrix_delta_eq_card_smul_one
#print axioms half_totalDimension_eq_card_product
#print axioms normalizedComponent_empty_eq_one
end
end ReflectedEntropy.CutGramIdentity
