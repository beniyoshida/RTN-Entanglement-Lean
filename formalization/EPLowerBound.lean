import EPLowerEvents
import EPLowerRates

/-! Uniform entropy on a single network event. The auxiliary dimensions
and the purification are quantified only after choosing the event. -/
namespace EntanglementOfPurification.Lower
noncomputable section
open MeasureTheory Filter Matrix ReflectedEntropy AncillarySupport Lemma4 Schmidt Overlap
open TensorContractions TensorNetworkWick CutGramCutGraph CutGramComplement CutGramGroupedEffective
  CutGramEffectiveNetwork CutGramNormInstances CutGramFlatnessLimit CutGramBoundaryCoordinates
  NetworkComponentGeometry NetworkTerminalGeometry GraphBoundarySewing UnequalReplicaEnsemble
  FiniteCutGap NetworkReplicaDimensions NetworkFiniteOptimization NetworkReplicaDualEnsemble
  ReflectedState ThreeBoundarySewing
open ReflectedEntropy.EntropyContinuity
open scoped Matrix.L2OpNorm ComplexOrder Topology
attribute [local instance] Classical.propDecidable Classical.decEq
set_option maxHeartbeats 450000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 100000
set_option linter.unusedSectionVars false

section State
variable {X Y : Type*} [Fintype X] [Fintype Y]
/-- A trace-one state, an explicit existence assertion on copies of X,Y,
and a lower bound for arbitrary finite ancillary spaces. -/
def certifies (ρ : Matrix (X × Y) (X × Y) ℂ) (b : ℝ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1 ∧
  (∃ T : Matrix (X × Y) (X × Y) ℂ, frobeniusSq T = 1 ∧ T * Tᴴ = ρ) ∧
  ∀ (X' Y' : Type*) [Fintype X'] [Fintype Y'] (M : Matrix (X × Y) (X' × Y') ℂ),
    frobeniusSq M = 1 → M * Mᴴ = ρ → b ≤ vonNeumannEntropy (aaMarginal M)

theorem purification_exists {ρ : Matrix (X × Y) (X × Y) ℂ}
    (hp : ρ.PosSemidef) (ht : ρ.trace = 1) :
    ∃ T : Matrix (X × Y) (X × Y) ℂ, frobeniusSq T = 1 ∧ T * Tᴴ = ρ := by
  have he : hp.sqrt * hp.sqrtᴴ = ρ := by
    rw [hp.posSemidef_sqrt.isHermitian.eq, hp.sqrt_mul_self]
  refine ⟨hp.sqrt, ?_, he⟩
  have h := trace_gram hp.sqrt
  rw [he, ht] at h
  exact_mod_cast h.symm

private theorem certify_bound [de : DecidableEq (X × Y)] {ρ P H R : Matrix (X × Y) (X × Y) ℂ}
    {μ b : ℝ} (hp : ρ.PosSemidef) (ht : ρ.trace = 1)
    (hP : OrthProj P) (hs : P * ρ * P = ρ) (hm : 0 ≤ μ)
    (hb : (μ • 1 - ρ).PosSemidef) (he : P = H + R) (k : ℕ)
    (hlo : b ≤ 0 ∨ b ≤
      (1 - (L (Fintype.card X * k) : ℝ) * L (Fintype.card Y * k) *
        (‖R‖ + 9 * (k : ℝ) * ‖ReflectedEntropy.Realignment.realign H‖ * Real.sqrt μ)) *
        Real.log ((k : ℝ) + 1)) :
    certifies ρ b := by
  refine ⟨hp,ht,purification_exists hp ht,?_⟩
  intro A' B' fA fB M hn hM
  rcases hlo with h | h
  · have h0 := entropy_tail hn 0
    rw [Nat.cast_zero, zero_add, Real.log_one, mul_zero] at h0
    exact h.trans h0
  rw [← hM] at hs hb
  let dx : DecidableEq X := inferInstance
  let dy : DecidableEq Y := inferInstance
  have hde : de = @instDecidableEqProd X Y dx dy := Subsingleton.elim _ _
  rw [hde] at hb
  exact h.trans (purification_entropy hn hP hs hm hb he le_rfl le_rfl k)

end State

variable {V E : Type*} [Fintype V] [Fintype E]
variable (a : E → V × V) (d : E → ℕ) (w : E → ℝ) (A B C U : Finset V)
local notation "W₀" => centerMask U
local notation "b₀" => outerBoundary A B C
local notation "u₀" => bulkMask A B C
local notation "r₀" => terminalRegion (bulkMask A B C) A B
local notation "γ₀" => Triway.cutCost a w (centerMask U)
local notation "Γ₀" => internalMinimum a w A B (centerMask U)
local notation "n₀" => (N (halfBoundary a W₀ b₀) : ℝ)
local notation "μ₀" => tensorEnsemble (LocalIndex a d)
variable (hu : BooleanBoundaryFeasible (outerBoundary A B C) (centerMask U))

def legs (j : Triway.Region) :=
  ∑ t : {t : NetworkReplicaGraph.Terminal u₀ // r₀ t = j},
    ∑ h : EndpointLeg a t.val.val, w h.val.1

local notation "A₀" => AIndex r₀ (fun t => LocalIndex a d (Subtype.val t))
local notation "B₀" => BIndex r₀ (fun t => LocalIndex a d (Subtype.val t))
theorem physical_dimensions (D : ℝ) (hp : 0 < D) (hd : ∀ e, (d e : ℝ) = D ^ w e) :
    (Fintype.card A₀ : ℝ) = D ^ legs a w A B C Triway.Region.A ∧
    (Fintype.card B₀ : ℝ) = D ^ legs a w A B C Triway.Region.B := by
  constructor <;> simp only [AIndex, BIndex, LocalIndex, Fintype.card_pi, Fintype.card_fin] <;>
    push_cast <;> simp_rw [hd, ← Real.rpow_sum_of_pos hp] <;> rfl

section SampleBounds
variable (x : Sample a d) (D α δ ε : ℝ)
local notation "P₀" => SupportProjector.imageProj (insideMap a d A B C U hu x)
local notation "H₀" => dominantH a d A B C U hu (D ^ γ₀) x
local notation "ρ₀" => fullAB a d A B C x
local notation "t₀" => D ^ (-α)
local notation "c₀" => D ^ γ₀
local notation "m₀" => (1+t₀)^2 / (c₀*(1-t₀)^2)
local notation "k₀" => trunc D (Γ₀-ε)

theorem good_decomposition (hD : 1 < D) (hd : ∀ e, (d e : ℝ) = D ^ w e)
    (hα : 0 < α) (hx : x ∈ (bad a d w A B C U hu D α δ (ε/2))ᶜ) :
    (ρ₀).PosSemidef ∧ (ρ₀).trace = 1 ∧ OrthProj P₀ ∧ P₀ * ρ₀ * P₀ = ρ₀ ∧
    0 ≤ m₀ ∧ (m₀ • 1 - ρ₀).PosSemidef ∧ P₀ = H₀ + (P₀ - H₀) ∧
    ‖P₀ - H₀‖ ≤ t₀ + n₀ * D ^ (-δ) ∧
    ‖ReflectedEntropy.Realignment.realign H₀‖ ≤ Real.sqrt c₀ * D ^ (-Γ₀ + ε/2) := by
  simp only [bad, flatBad, Set.mem_compl_iff, Set.mem_union, Set.mem_setOf_eq,
    not_or, not_lt] at hx
  have hp := zero_lt_one.trans hD
  obtain ⟨hP,_,hρ,ht,_,hs,he,hr,hm,hb,_⟩ :=
    support_decomposition a d w A B C U hu x D hp hd t₀ (by positivity)
      (Real.rpow_lt_one_of_one_lt_of_neg hD (neg_neg_of_pos hα)) hx.1.1 hx.1.2
  rw [grouped_error a d A B C U hu x c₀] at hr
  exact ⟨hρ,ht,hP,hs,hm,hb,he,hr.trans (add_le_add le_rfl hx.2.1),hx.2.2⟩

local notation "p₀" => legs a w A B C Triway.Region.A
local notation "r₁" => legs a w A B C Triway.Region.B

def loss :=
  (L (Fintype.card A₀ * k₀) : ℝ) * L (Fintype.card B₀ * k₀) *
    (‖P₀ - H₀‖ + 9 * (k₀ : ℝ) * ‖ReflectedEntropy.Realignment.realign H₀‖ * Real.sqrt m₀)

theorem good_loss (hD : 1 < D) (hd : ∀ e, (d e : ℝ) = D ^ w e)
    (hα : 0 < α) (hx : x ∈ (bad a d w A B C U hu D α δ (ε/2))ᶜ)
    (hl : 1 ≤ Real.log D) (ht : t₀ ≤ 1/2) (hq : ε ≤ Γ₀) :
    loss a d w A B C U hu x D α ε ≤ envelope p₀ r₁ (Γ₀-ε) α δ (ε/2) n₀ D := by
  obtain ⟨_,_,_,_,_,_,_,hr,hh⟩ := good_decomposition a d w A B C U hu x D α δ ε hD hd hα hx
  have hp := zero_lt_one.trans hD
  obtain ⟨ha,hb⟩ := physical_dimensions a d w A B C D hp hd
  unfold loss
  exact (mul_le_mul_of_nonneg_left (add_le_add hr le_rfl) (by positivity)).trans
    (loss_le D p₀ r₁ Γ₀ ε α δ n₀ c₀ _ _ _ hD hl hq ha hb (by positivity)
      (Real.rpow_pos_of_pos hp _) ht hh)

theorem good_entropy (η : ℝ) (hD : 1 < D) (hd : ∀ e, (d e : ℝ) = D ^ w e)
    (hα : 0 < α) (hx : x ∈ (bad a d w A B C U hu D α δ (ε/2))ᶜ)
    (ready : Γ₀ ≤ η ∨ (1 ≤ Real.log D ∧ t₀ ≤ 1/2 ∧ ε ≤ Γ₀ ∧
      (Γ₀-η)*Real.log D ≤ (1-envelope p₀ r₁ (Γ₀-ε) α δ (ε/2) n₀ D) *
        Real.log ((k₀ : ℝ)+1))) :
    certifies ρ₀ ((Γ₀-η)*Real.log D) := by
  have hdec := good_decomposition a d w A B C U hu x D α δ ε hD hd hα hx
  have hgoal : (Γ₀-η)*Real.log D ≤ 0 ∨ (Γ₀-η)*Real.log D ≤
      (1-loss a d w A B C U hu x D α ε) * Real.log ((k₀ : ℝ) + 1) := by
    rcases ready with h | ⟨hl,ht',hq,hlo⟩
    · exact Or.inl (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (Real.log_pos hD).le)
    have hloss := good_loss a d w A B C U hu x D α δ ε hD hd hα hx hl ht' hq
    exact Or.inr (hlo.trans (mul_le_mul_of_nonneg_right (sub_le_sub_left hloss 1)
      (Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _)))))
  exact certify_bound (X := A₀) (Y := B₀) (P := P₀) (H := H₀) (R := P₀-H₀)
    (ρ := ρ₀) (μ := m₀) hdec.1 hdec.2.1 hdec.2.2.1 hdec.2.2.2.1
    hdec.2.2.2.2.1 hdec.2.2.2.2.2.1 hdec.2.2.2.2.2.2.1 k₀ hgoal


end SampleBounds


local notation "p₀" => legs a w A B C Triway.Region.A
local notation "r₁" => legs a w A B C Triway.Region.B

section Limits
variable {I : Type*} (l : Filter I) (dim : I → E → ℕ) (D : I → ℝ)
    (hD : ∀ i, 1 < D i) (ht : Tendsto D l atTop) (hd : ∀ i e, (dim i e : ℝ) = D i ^ w e)
include hD ht hd
/-- Uniform convergence of the actual overlap loss on the common event. -/
theorem uniform_loss (α δ ε : ℝ) (hα : 0 < α) (hδ : 0 < δ) (he : 0 < ε) (hq : ε ≤ Γ₀)
    (τ : ℝ) (hτ : 0 < τ) :
    ∀ᶠ i in l, ∀ x ∈ (bad a (dim i) w A B C U hu (D i) α δ (ε/2))ᶜ,
      |loss a (dim i) w A B C U hu x (D i) α ε| < τ := by
  have hl := (Real.tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop 1)
  have hs := ((tendsto_rpow_neg_atTop hα).comp ht).eventually
    (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2))
  have hb := ((envelope_limit p₀ r₁ (Γ₀-ε) α δ (ε/2) n₀ hα hδ (half_pos he)).comp ht).eventually
    (Iio_mem_nhds hτ)
  filter_upwards [hl, hs, hb] with i h1 h2 h3
  intro x hx
  rw [abs_of_nonneg (by unfold loss; positivity)]
  exact (good_loss a (dim i) w A B C U hu x (D i) α δ ε (hD i) (hd i) hα hx h1 h2 hq).trans_lt h3
end Limits

variable (g : ℝ) (hw : ∀ e, 0 < w e) (hg : 0 < g)
    (gap : ∀ T, BooleanBoundaryFeasible (outerBoundary A B C) T → T ≠ centerMask U → Triway.cutCost a w (centerMask U) + g ≤ Triway.cutCost a w T)
    {I : Type*} (l : Filter I) (dim : I → E → ℕ) (D : I → ℝ)
    (hD : ∀ i, 1 < D i) (ht : Tendsto D l atTop) (hd : ∀ i e, (dim i e : ℝ) = D i ^ w e)
    (hab : Disjoint A B) (habc : Disjoint (A ∪ B) C) (ha : A.Nonempty) (hb : B.Nonempty)
include hu hw hg gap hD ht hd

include hab habc ha hb

/-- All ancillary spaces and all purifications share one measurable event.
At scales before the deterministic rate inequality applies we use the empty set. -/
theorem uniform_lower (η : ℝ) (hη : 0 < η) :
    ∃ G : ∀ i, Set (Sample a (dim i)),
      (∀ i, MeasurableSet (G i)) ∧
      Tendsto (fun i => (tensorEnsemble (LocalIndex a (dim i))).real (G i)) l (𝓝 1) ∧
      ∀ i, ∀ x ∈ G i, certifies (fullAB a (dim i) A B C x) ((Γ₀-η)*Real.log (D i)) := by
  let ε := η/2
  have he := half_pos hη
  obtain ⟨α,hα,hm,hp⟩ := common_good a w A B C U hu g hw hg gap l dim D hD ht hd
    hab habc ha hb (ε/2) (half_pos he)
  let ready (i : I) := Γ₀ ≤ η ∨ (1 ≤ Real.log (D i) ∧ D i ^ (-α) ≤ 1/2 ∧ ε ≤ Γ₀ ∧
      (Γ₀-η)*Real.log (D i) ≤ (1-envelope p₀ r₁ (Γ₀-ε) α (g/2) (ε/2) n₀ (D i)) *
        Real.log ((trunc (D i) (Γ₀-ε) : ℝ)+1))
  have hr : ∀ᶠ i in l, ready i := by
    by_cases h : Γ₀ ≤ η
    · exact Eventually.of_forall fun _ => Or.inl h
    have hq : ε ≤ Γ₀ := by unfold ε; linarith
    have hlim := eventual_lower p₀ r₁ Γ₀ ε α (g/2) n₀ η hα (half_pos hg) he hq
      (half_lt_self hη)
    filter_upwards [ht.eventually hlim] with i hi
    exact Or.inr ⟨hi.1,hi.2.1,hq,hi.2.2⟩
  let G (i : I) := if ready i then (bad a (dim i) w A B C U hu (D i) α (g/2) (ε/2))ᶜ else ∅
  refine ⟨G, ?_, hp.congr' ?_, ?_⟩
  · intro i
    unfold G
    split
    · exact hm i
    · exact MeasurableSet.empty
  · filter_upwards [hr] with i hi
    simp only [G, if_pos hi]
  · intro i x hx
    by_cases hi : ready i
    · simp only [G, if_pos hi] at hx
      exact good_entropy a (dim i) w A B C U hu x (D i) α (g/2) ε η (hD i) (hd i) hα hx hi
    · simp [G, hi] at hx

end
end EntanglementOfPurification.Lower




