import EPExactPurification
import EPLowerBound

/-! A measurable high-probability event with an exact finite purification
attaining the geometric entropy upper bound up to a vanishing relative error. -/
namespace EntanglementOfPurification.Upper
noncomputable section
open MeasureTheory Filter Matrix ReflectedEntropy Lemma4 Schmidt Geometric
open TensorContractions TensorNetworkWick CutGramCutGraph CutGramComplement CutGramEffectiveNetwork
  CutGramNormInstances CutGramBoundaryCoordinates CutGramReindex NetworkComponentGeometry
  NetworkTerminalGeometry GraphBoundarySewing UnequalReplicaEnsemble FiniteCutGap
  NetworkReplicaDimensions NetworkFiniteOptimization NetworkReplicaDualEnsemble
  ReflectedState ThreeBoundarySewing GramTraceDistance SchattenInequalities EntropyContinuity
open scoped Matrix.L2OpNorm ComplexOrder Topology
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
set_option synthInstance.maxSize 100000
set_option linter.unusedSectionVars false

open Lower

/-- Dimension-independent witnesses are not needed. The ancillary types
are finite and may depend on the graph and dimension. -/
def attainable.{z} {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X]
    (ρ : Matrix (X × Y) (X × Y) ℂ) (b : ℝ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1 ∧
  ∃ (I J : Type z) (_ : Fintype I) (_ : Fintype J) (_ : DecidableEq I)
      (M : Matrix (X × Y) (I × J) ℂ),
    frobeniusSq M = 1 ∧ M * Mᴴ = ρ ∧ vonNeumannEntropy (aaMarginal M) ≤ b

universe v
section State
variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X]
  {ρ : Matrix (X × Y) (X × Y) ℂ} {b b' : ℝ}

theorem attainable_mono (h : attainable.{v} ρ b) (hb : b ≤ b') : attainable.{v} ρ b' := by
  obtain ⟨hp,ht,I,J,fI,fJ,dI,M,hn,he,hs⟩ := h
  exact ⟨hp,ht,I,J,fI,fJ,dI,M,hn,he,hs.trans hb⟩

private theorem witness {I J : Type v} [Fintype I] [Fintype J] [DecidableEq I]
    {M : Matrix (X × Y) (I × J) ℂ} (hn : frobeniusSq M = 1) (he : M * Mᴴ = ρ)
    (hs : vonNeumannEntropy (aaMarginal M) ≤ b) : attainable.{v} ρ b := by
  subst ρ
  exact ⟨posSemidef_self_mul_conjTranspose M, by rw [trace_gram, hn, Complex.ofReal_one],
    I,J,inferInstance,inferInstance,inferInstance,M,hn,rfl,hs⟩
end State

/-- The deterministic error after using the physical and cut cardinalities. -/
def overhead (p D t : ℝ) := 3 * Real.sqrt (4*t) * (4+p*Real.log D)

theorem overhead_limit (p α : ℝ) (hα : 0 < α) :
    Tendsto (fun D : ℝ => overhead p D (D ^ (-α)) / Real.log D) atTop (𝓝 0) := by
  have hs : Tendsto (fun D : ℝ => 3 * Real.sqrt (4 * D ^ (-α))) atTop (𝓝 0) := by
    simpa using (((tendsto_rpow_neg_atTop hα).const_mul 4).sqrt.const_mul 3)
  have hl : Tendsto (fun D : ℝ => 4 / Real.log D + p) atTop (𝓝 p) := by
    simpa using ((tendsto_const_nhds (x := (4 : ℝ))).div_atTop Real.tendsto_log_atTop).add_const p
  have h := hs.mul hl
  rw [zero_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ)] with D hd
  rw [overhead, mul_div_assoc, add_div, mul_div_cancel_right₀ _ (Real.log_pos hd).ne']

theorem continuity_le {n : ℕ} (hn : 0 < n) {p D t : ℝ} (hD : 0 < D)
    (hb : (n : ℝ) ≤ D ^ p) : continuityError t n ≤ overhead p D t := by
  have h := Real.log_le_log (by exact_mod_cast hn) hb
  rw [Real.log_rpow hD] at h
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl h) (by positivity)

attribute [local instance] Classical.propDecidable Classical.decEq
variable {V : Type*} {E : Type v} [Fintype V] [Fintype E]
variable (a : E → V × V) (d : E → ℕ) (w : E → ℝ) (Z : V → Bool) (A B C U : Finset V)
local notation "W₀" => centerMask U
local notation "b₀" => outerBoundary A B C
local notation "u₀" => bulkMask A B C
local notation "r₀" => terminalRegion (bulkMask A B C) A B
local notation "γ₀" => Triway.cutCost a w (centerMask U)
local notation "Γ₀" => internalMinimum a w A B (centerMask U)
variable (hu : BooleanBoundaryFeasible (outerBoundary A B C) (centerMask U)) (x : Sample a d)
local notation "M₀" => wedgeState a d Z A B C U hu x
local notation "G₀" => density a d u₀ W₀ x
local notation "e₀" => ancillaryEquiv a d u₀ W₀ Z
local notation "ρ₀" => fullAB a d A B C x

local notation "A₀" => AIndex r₀ (fun t => LocalIndex a d (Subtype.val t))
local notation "p₀" => (legs a w A B C Triway.Region.A + γ₀)
local notation "Ψ₀" => psi a d Z A B C U hu x
local notation "J₀" => Anc a d W₀ Z true

section Deterministic
variable (D : ℝ) (hD : 0 < D) (hd : ∀ e, (d e : ℝ) = D ^ w e)
include hD hd

theorem ancillary_bound :
    (Fintype.card J₀ : ℝ) ≤ D ^ γ₀ := by
  have h := anc_exact a d W₀ Z w D hD hd
  have hp : 0 < Fintype.card J₀ * Fintype.card (Anc a d W₀ Z false) := by
    have hs := h.symm.trans_gt (Real.rpow_pos_of_pos hD _)
    exact_mod_cast hs
  have hb := (Nat.pos_of_mul_pos_left hp)
  rw [← h]
  exact_mod_cast Nat.le_mul_of_pos_right _ hb

theorem aa_dimension :
    0 < Fintype.card (A₀ × J₀) ∧ (Fintype.card (A₀ × J₀) : ℝ) ≤ D ^ p₀ := by
  have h := (physical_dimensions a d w A B C D hD hd).1
  have hn := anc_exact a d W₀ Z w D hD hd
  have ha : 0 < Fintype.card A₀ := by exact_mod_cast h.symm.trans_gt (Real.rpow_pos_of_pos hD _)
  have hj : 0 < Fintype.card J₀ * Fintype.card (Anc a d W₀ Z false) := by
    exact_mod_cast hn.symm.trans_gt (Real.rpow_pos_of_pos hD _)
  rw [Fintype.card_prod, Nat.cast_mul, Real.rpow_add hD, h]
  exact ⟨mul_pos ha (Nat.pos_of_mul_pos_right hj),
    mul_le_mul_of_nonneg_left (ancillary_bound a d w Z U D hD hd) (by positivity)⟩

variable (hab : Disjoint A B) (habc : Disjoint (A ∪ B) C)
    (t : ℝ) (ht : 0 ≤ t) (hlt : t < 1)
    (hi : gramError (halfMap a d (bulkMask A B C) (centerMask U) x) ≤ t)
    (ho : gramError (halfMap a d (bulkMask A B C) (complement (centerMask U)) x) ≤ t)
include hab habc hi ho ht hlt hu

theorem fixed_upper (hp : BooleanBoundaryFeasible (internalBoundary A B) Z)
    (hz : RegionRestriction.internalCutCost a w W₀ Z = Γ₀) :
    frobeniusSq Ψ₀ = 1 ∧ Ψ₀ * (Ψ₀)ᴴ = ρ₀ ∧
    hermitianTraceNorm (aaMarginal Ψ₀ - aaMarginal (normalizedCoefficient M₀)) ≤ 4*t ∧
    vonNeumannEntropy (aaMarginal Ψ₀) ≤ Γ₀ * Real.log D + overhead p₀ D t := by
  have hm := reference_ne a d w Z A B C U hu x D hD hd t hlt hi ho
  have h := exact_purification a d w Z A B C U hu x D hD hd t ht hlt hi ho
  have hr := geometric_entropy a d Z w A B C U hu x hab habc hp D hD hd hz hm
  have hs := aa_continuity h.1 hr.1 h.2.2
  have hn := aa_dimension a d w Z A B C U D hD hd
  exact ⟨h.1,h.2.1,hs.1,hs.2.trans (add_le_add hr.2 (continuity_le hn.1 hD hn.2))⟩

theorem deterministic_upper :
    attainable.{v} ρ₀ (Γ₀ * Real.log D + overhead p₀ D t) := by
  obtain ⟨Z,hp,hz⟩ := minimum_attained a w A B U
  have h := fixed_upper a d w Z A B C U hu x D hD hd hab habc t ht hlt hi ho hp hz
  exact witness h.1 h.2.1 h.2.2.2
end Deterministic


/-- The event only tests the two original cut maps. -/
def failures (t : ℝ) := flatBad a d u₀ W₀ t ∪ flatBad a d u₀ (complement W₀) t

theorem failures_measurable (t : ℝ) : MeasurableSet (failures a d A B C U t) :=
  (flat_measurable a d u₀ W₀ t).union (flat_measurable a d u₀ (complement W₀) t)

variable (g : ℝ) (hw : ∀ e, 0 < w e) (hg : 0 < g)
    (gap : ∀ T, BooleanBoundaryFeasible (outerBoundary A B C) T → T ≠ centerMask U → Triway.cutCost a w (centerMask U) + g ≤ Triway.cutCost a w T)
    {I : Type*} (l : Filter I) (dim : I → E → ℕ) (D : I → ℝ)
    (hD : ∀ i, 1 < D i) (ht : Tendsto D l atTop) (hd : ∀ i e, (dim i e : ℝ) = D i ^ w e)
    (hab : Disjoint A B) (habc : Disjoint (A ∪ B) C)
include hu hw hg gap hD ht hd

theorem flat_events :
    ∃ α : ℝ, 0 < α ∧ Tendsto (fun i => (tensorEnsemble (LocalIndex a (dim i))).real
      (failures a (dim i) A B C U (D i ^ (-α)))ᶜ) l (𝓝 1) := by
  obtain ⟨α,hα,hi,ho⟩ := polynomial_flat a w A B C U hu g hw hg gap l dim D hD ht hd
  refine ⟨α,hα,?_⟩
  have h : Tendsto (fun i => (tensorEnsemble (LocalIndex a (dim i))).real
      (failures a (dim i) A B C U (D i ^ (-α)))) l (𝓝 0) := by
    refine squeeze_zero (fun _ => measureReal_nonneg)
      (fun i => measureReal_union_le (μ := tensorEnsemble (LocalIndex a (dim i)))
        (flatBad a (dim i) u₀ W₀ (D i ^ (-α)))
        (flatBad a (dim i) u₀ (complement W₀) (D i ^ (-α)))) ?_
    simpa only [zero_add] using hi.add ho
  simp_rw [fun i => measureReal_compl (μ := tensorEnsemble (LocalIndex a (dim i)))
    (failures_measurable a (dim i) A B C U (D i ^ (-α))), measureReal_univ_eq_one]
  simpa using h.const_sub 1

include hab habc
/-- A finite witness on one measurable full-network event, with no
measurability requirement on the choice of purifying spaces. -/
theorem uniform_upper (η : ℝ) (hη : 0 < η) :
    ∃ G : ∀ i, Set (Sample a (dim i)),
      (∀ i, MeasurableSet (G i)) ∧
      Tendsto (fun i => (tensorEnsemble (LocalIndex a (dim i))).real (G i)) l (𝓝 1) ∧
      ∀ i, ∀ x ∈ G i, attainable.{v} (fullAB a (dim i) A B C x) ((Γ₀+η)*Real.log (D i)) := by
  obtain ⟨α,hα,hp⟩ := flat_events a w A B C U hu g hw hg gap l dim D hD ht hd
  let ready (i : I) := overhead p₀ (D i) (D i ^ (-α)) ≤ η * Real.log (D i)
  have hr : ∀ᶠ i in l, ready i := by
    filter_upwards [((overhead_limit p₀ α hα).comp ht).eventually (ge_mem_nhds hη)] with i hi
    exact (div_le_iff₀ (Real.log_pos (hD i))).mp hi
  let G (i : I) := if ready i then
    (failures a (dim i) A B C U (D i ^ (-α)))ᶜ else ∅
  refine ⟨G, ?_, hp.congr' ?_, ?_⟩
  · intro i
    unfold G
    split
    · exact (failures_measurable a (dim i) A B C U _).compl
    · exact MeasurableSet.empty
  · filter_upwards [hr] with i hi
    simp only [G, if_pos hi]
  · intro i y hy
    by_cases hi : ready i
    · simp only [G, if_pos hi, failures, flatBad, Set.mem_compl_iff, Set.mem_union,
        Set.mem_setOf_eq, not_or, not_lt] at hy
      have hpos := zero_lt_one.trans (hD i)
      have hlt := Real.rpow_lt_one_of_one_lt_of_neg (hD i) (neg_neg_of_pos hα)
      have h := deterministic_upper a (dim i) w A B C U hu y (D i) hpos (hd i) hab habc
        (D i ^ (-α)) (by positivity) hlt hy.1 hy.2
      apply attainable_mono h
      rw [add_mul]
      exact add_le_add le_rfl hi
    · simp [G, hi] at hy

end
end EntanglementOfPurification.Upper
