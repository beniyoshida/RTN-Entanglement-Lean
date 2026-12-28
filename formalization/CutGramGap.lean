import CutGramReplica
import PermutationCoarea
import Mathlib.GroupTheory.Perm.Fin

/-! # Unique-cut gap for genuine centered cut Gram diagrams

The boundary and the base cut below are determined by the actual cut input
and physical output terminals. A strict unique minimum among graph cuts
supplies the positive gap; the local derangement restriction is derived by
Gaussian integration in `CutGramReplica`.
-/
namespace ReflectedEntropy.CutGramGap
noncomputable section
open MeasureTheory Equiv TensorContractions TensorNetworkWick NetworkReplicaGraph
  CutGramMatrix CutGramReplica PermutationLength PermutationCoarea FiniteCutGap
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [Fintype E]

/-- Half-network terminals: cut inputs lie outside the base cut and
physical outputs inside it. Bulk vertices are free in competing cuts. -/
def cutBoundary (bulk : V → Bool) (cut : Terminal bulk → Bool) : V → Option Bool :=
  fun v => if h : bulk v ≠ true then some (!(cut ⟨v, h⟩)) else none

/-- The genuine half-network cut whose boundary consists of the input bonds. -/
def baseCut (bulk : V → Bool) (cut : Terminal bulk → Bool) : V → Bool :=
  fun v => if h : bulk v ≠ true then !(cut ⟨v, h⟩) else true

/-- Boundary pinning of the genuine cyclic cut Gram trace. -/
def cutPins (p : ℕ) (bulk : V → Bool) (cut : Terminal bulk → Bool) : V → Perm (Fin p) :=
  fun v => if h : bulk v ≠ true then
    if cut ⟨v, h⟩ = true then (finRotate p)⁻¹ else 1 else 1

theorem baseCut_feasible (bulk : V → Bool) (cut : Terminal bulk → Bool) :
    BooleanBoundaryFeasible (cutBoundary bulk cut) (baseCut bulk cut) := by
  intro v b hb
  by_cases h : bulk v ≠ true
  · have hb' : some (!(cut ⟨v, h⟩)) = some b := by
      simpa only [cutBoundary, h, dite_true] using hb
    simpa only [baseCut, h, dite_true] using Option.some.inj hb'
  · have hb' : (none : Option Bool) = some b := by
      simpa only [cutBoundary, h, dite_false] using hb
    cases hb'

/-- The inverse full replica cycle has maximal Cayley length. -/
theorem cut_cycle_distance (ℓ : ℕ) (hℓ : 0 < ℓ) :
    cayleyDistance ((finRotate (2 * ℓ))⁻¹) 1 = 2 * ℓ - 1 := by
  simp only [cayleyDistance, inv_one, mul_one, cayleyLength_inv]
  have HC := cayleyLength_full_cycle (finRotate (2 * ℓ))
    (isCycle_finRotate_of_le (by omega : 2 ≤ 2 * ℓ)) (fun r => by
      have H := support_finRotate_of_le (n := 2 * ℓ) (by omega)
      have hr : r ∈ (finRotate (2 * ℓ)).support := by rw [H]; exact Finset.mem_univ _
      exact Perm.mem_support.mp hr)
  simpa only [Fintype.card_fin] using HC

/-- Every actual allowed centered Wick label obeys the coarea cut-gap
bound. The minimum and gap concern genuine finite graph cut costs. -/
theorem component_energy_gap (ℓ : ℕ) (hℓ : 0 < ℓ) (ends : E → V × V) (w : E → ℝ)
    (bulk selected : V → Bool) (hsub : ∀ v, selected v = true → bulk v = true)
    (cut : Terminal bulk → Bool) (marked : V) (hmarked : selected marked = true)
    (label : V → Perm (Fin (2 * ℓ)))
    (hallowed : ∀ v, CenteredNetworkReplica.allowed selected (fun _ => true)
      (cutPins (2 * ℓ) bulk cut) v (label v))
    (gap : ℝ) (hw : ∀ e, 0 ≤ w e)
    (hmin : ∀ c, BooleanBoundaryFeasible (cutBoundary bulk cut) c →
      Triway.cutCost ends w (baseCut bulk cut) ≤ Triway.cutCost ends w c)
    (hgap : ∀ c, BooleanBoundaryFeasible (cutBoundary bulk cut) c → c ≠ baseCut bulk cut →
      Triway.cutCost ends w (baseCut bulk cut) + gap ≤ Triway.cutCost ends w c) :
    ((2 * ℓ - 1 : ℕ) : ℝ) * Triway.cutCost ends w (baseCut bulk cut) + (ℓ : ℝ) * gap ≤
      graphEnergy ends w label := by
  have hpins : ∀ v b, cutBoundary bulk cut v = some b →
      label v = if b then (1 : Perm (Fin (2 * ℓ))) else (finRotate (2 * ℓ))⁻¹ := by
    intro v b hb
    unfold cutBoundary at hb
    by_cases hv : bulk v ≠ true
    · have hs : selected v = false := by
        cases h : selected v
        · rfl
        · exact False.elim (hv (hsub v h))
      have HL := (hallowed v).1 hs
      unfold cutPins at HL
      simp only [hv, dite_true] at HL
      cases hc : cut ⟨v, hv⟩ <;> simp_all
    · simp only [hv, dite_false] at hb
      cases hb
  have HH := low_boundary_pins_of_labels (cutBoundary bulk cut) label 1
    ((finRotate (2 * ℓ))⁻¹) (2 * ℓ - 1) (cut_cycle_distance ℓ hℓ) hpins
  have HB : baseCut bulk cut marked = true := by
    simp [baseCut, hsub marked hmarked]
  have HA : ∀ r, (label marked * (1 : Perm (Fin (2 * ℓ)))⁻¹) r ≠ r := by
    simpa using (hallowed marked).2 hmarked rfl
  have HG := active_derangement_low_cut_energy_gap ℓ ends w label 1
    (cutBoundary bulk cut) (baseCut bulk cut) gap marked hw HH HB HA hmin hgap
  refine HG.trans_eq ?_
  unfold graphEnergy permutationEnergy
  apply Finset.sum_congr rfl
  intro e _
  apply congrArg (fun k : ℕ => w e * (k : ℝ))
  refine (cayleyDistance_symm (label (ends e).1) (label (ends e).2)).trans ?_
  exact congrArg (fun dec : DecidableEq (Fin (2 * ℓ)) =>
    @cayleyDistance (Fin (2 * ℓ)) inferInstance dec
      (label (ends e).2) (label (ends e).1)) (Subsingleton.elim _ _)

/-- Strict uniqueness of the genuine half-network graph cut supplies one
gap uniform over all nonempty centered subsets and all replica orders. -/
theorem exists_component_energy_gap (ends : E → V × V) (w : E → ℝ)
    (bulk : V → Bool) (cut : Terminal bulk → Bool) (hw : ∀ e, 0 ≤ w e)
    (hmin : ∀ c, BooleanBoundaryFeasible (cutBoundary bulk cut) c →
      Triway.cutCost ends w (baseCut bulk cut) ≤ Triway.cutCost ends w c)
    (hunique : ∀ c, BooleanBoundaryFeasible (cutBoundary bulk cut) c →
      Triway.cutCost ends w c = Triway.cutCost ends w (baseCut bulk cut) → c = baseCut bulk cut) :
    ∃ gap : ℝ, 0 < gap ∧ ∀ (ℓ : ℕ), 0 < ℓ → ∀ selected : V → Bool,
      (∀ v, selected v = true → bulk v = true) → ∀ marked : V, selected marked = true →
      ∀ label : V → Perm (Fin (2 * ℓ)),
      (∀ v, CenteredNetworkReplica.allowed selected (fun _ => true)
        (cutPins (2 * ℓ) bulk cut) v (label v)) →
      ((2 * ℓ - 1 : ℕ) : ℝ) * Triway.cutCost ends w (baseCut bulk cut) + (ℓ : ℝ) * gap ≤
        graphEnergy ends w label := by
  obtain ⟨gap, hg, hgap⟩ := exists_boolean_boundary_positive_gap
    (cutBoundary bulk cut) (fun c => Triway.cutCost ends w c) (baseCut bulk cut) hmin hunique
  refine ⟨gap, hg, ?_⟩
  intro ℓ hℓ selected hsub marked hm label hl
  exact component_energy_gap ℓ hℓ ends w bulk selected hsub cut marked hm label hl
    gap hw hmin hgap

#print axioms baseCut_feasible
#print axioms cut_cycle_distance
#print axioms component_energy_gap
#print axioms exists_component_energy_gap
end
end ReflectedEntropy.CutGramGap
