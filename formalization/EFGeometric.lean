import EFNormalization
import EFLowerBound

/-! Geometric lower bound for the entanglement of formation, in nats.
The events use only the two cut maps and the raw swap operator. -/
namespace EntanglementOfFormation
noncomputable section
open Filter MeasureTheory Matrix ReflectedEntropy ReflectedState
  TensorContractions TensorNetworkWick NetworkComponentGeometry UnequalReplicaEnsemble
  FiniteCutGap GraphBoundarySewing CutGramPhysicalEffective CutGramComplement
  CutGramEffectiveNetwork CutGramNormInstances CutGramGroupedEffective
  EntanglementOfPurification.Lemma4 EntanglementOfPurification.SupportProjector
open scoped Matrix.L2OpNorm ComplexOrder Topology
attribute [local instance] Classical.propDecidable Classical.decEq
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option synthInstance.maxSize 100000

open EntanglementOfPurification.Lower

private theorem union_limit {I : Type*} {l : Filter I} {Ω : I → Type*}
    [∀ i, MeasurableSpace (Ω i)] (μ : ∀ i, Measure (Ω i)) (s t : ∀ i, Set (Ω i))
    (hs : Tendsto (fun i => (μ i).real (s i)) l (𝓝 0))
    (ht : Tendsto (fun i => (μ i).real (t i)) l (𝓝 0)) :
    Tendsto (fun i => (μ i).real (s i ∪ t i)) l (𝓝 0) := by
  apply squeeze_zero (fun _ => measureReal_nonneg) (fun i => measureReal_union_le (s i) (t i))
  simpa using hs.add ht

private theorem order_choice (γ η : ℝ) (hη : 0 < η) :
    ∃ ℓ : ℕ, 0 < ℓ ∧ 2 * γ / ((2 * ℓ : ℕ) : ℝ) ≤ η / 3 := by
  obtain ⟨ℓ,hℓ⟩ := exists_nat_gt (max 0 (γ / (η/3)))
  have hp : 0 < (ℓ : ℝ) := (le_max_left _ _).trans_lt hℓ
  have h := (div_lt_iff₀ (by positivity : 0 < η/3)).mp ((le_max_right _ _).trans_lt hℓ)
  refine ⟨ℓ, by exact_mod_cast hp, ?_⟩
  push_cast
  apply (div_le_iff₀ (by positivity)).mpr
  linarith

variable {V E : Type*} [Fintype V] [Fintype E]
variable (a : E → V × V) (d : E → ℕ) (w : E → ℝ) (A B C U : Finset V)
local notation "W₀" => centerMask U
local notation "u₀" => bulkMask A B C
local notation "r₀" => terminalRegion (bulkMask A B C) A B
local notation "γ₀" => abCutMinimum a w A B C
local notation "T₀" => equalMinimum a w A B C
variable (hu : BooleanBoundaryFeasible (outerBoundary A B C) (centerMask U))

def K_threshold (D ξ : ℝ) (ℓ : ℕ) :=
  Q d ^ 2 * D ^ (-(T₀ + γ₀) + 2 * γ₀ / ((2 * ℓ : ℕ) : ℝ) + ξ)

variable (g : ℝ) (hw : ∀ e, 0 < w e) (hg : 0 < g)
    (gap : ∀ T, BooleanBoundaryFeasible (outerBoundary A B C) T → T ≠ centerMask U →
      Triway.cutCost a w (centerMask U) + g ≤ Triway.cutCost a w T)
    {I : Type*} (l : Filter I) (dim : I → E → ℕ) (D : I → ℝ)
    (hD : ∀ i, 1 < D i) (ht : Tendsto D l atTop) (hd : ∀ i e, (dim i e : ℝ) = D i ^ w e)
    (hab : Disjoint A B) (habc : Disjoint (A ∪ B) C)
include hu hw hg gap hD ht hd hab habc

/-- Simultaneous raw estimates, with the even moment fixed before scaling. -/
theorem geometric_good (ℓ : ℕ) (hℓ : 0 < ℓ) (ξ : ℝ) (hξ : 0 < ξ) :
    ∃ G : ∀ i, Set (Sample a (dim i)),
      (∀ i, MeasurableSet (G i)) ∧
      Tendsto (fun i => (tensorEnsemble (LocalIndex a (dim i))).real (G i)) l (𝓝 1) ∧
      ∀ i, ∀ x ∈ G i,
        let X := boundaryMatrix a (dim i) u₀ r₀ x
        Q (dim i) / 4 ≤ frobeniusSq X ∧ (X.rank : ℝ) ≤ D i ^ γ₀ ∧
        ‖rawK a (dim i) A B C x‖ ≤ K_threshold a (dim i) w A B C (D i) ξ ℓ := by
  obtain ⟨α,hα,hi,ho⟩ := polynomial_flat a w A B C U hu g hw hg gap l dim D hD ht hd
  let μ := fun i => tensorEnsemble (LocalIndex a (dim i))
  let F := fun i => flatBad a (dim i) u₀ W₀ (D i ^ (-α)) ∪
    flatBad a (dim i) u₀ (complement W₀) (D i ^ (-α))
  let H := fun i => {x | K_threshold a (dim i) w A B C (D i) ξ ℓ < ‖rawK a (dim i) A B C x‖}
  have hk : Tendsto (fun i => (μ i).real (H i)) l (𝓝 0) := by
    apply squeeze_zero (fun _ => measureReal_nonneg) (fun i =>
      gaussian_K_tail a (dim i) A B C w hℓ hab habc (fun e => (hw e).le) (D i) (hD i) (hd i) ξ)
    simp only [neg_mul]
    simpa only [Function.comp_def, mul_zero] using
      (((tendsto_rpow_neg_atTop (by positivity : 0 < ((2 * ℓ : ℕ) : ℝ) * ξ)).comp ht).const_mul
        (((2 * (2 * ℓ)).factorial : ℝ) ^ Fintype.card V))
  have hb := union_limit μ F H (union_limit μ _ _ hi ho) hk
  have hm (i : I) : MeasurableSet (F i ∪ H i) :=
    ((flat_measurable _ _ _ _ _).union (flat_measurable _ _ _ _ _)).union
      (measurable_K_event _ _ _ _ _ _)
  let G := fun i => if D i ^ (-α) ≤ (1:ℝ)/2 then (F i ∪ H i)ᶜ else ∅
  refine ⟨G, ?_, ?_, ?_⟩
  · intro i
    unfold G
    split
    · exact (hm i).compl
    · exact MeasurableSet.empty
  · have hc : Tendsto (fun i => 1 - (μ i).real (F i ∪ H i)) l (𝓝 1) := by
      simpa using hb.const_sub 1
    apply hc.congr'
    filter_upwards [((tendsto_rpow_neg_atTop hα).comp ht).eventually
      (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with i hi'
    change D i ^ (-α) ≤ 1/2 at hi'
    change 1 - (μ i).real (F i ∪ H i) = (μ i).real (G i)
    rw [show G i = (F i ∪ H i)ᶜ from if_pos hi', measureReal_compl (hm i),
      measureReal_univ_eq_one]
  · intro i x hx
    by_cases ht' : D i ^ (-α) ≤ 1/2
    · simp only [G, if_pos ht', Set.mem_compl_iff, Set.mem_union, F, H, flatBad,
        Set.mem_setOf_eq, not_or, not_lt] at hx
      have hp := zero_lt_one.trans (hD i)
      refine ⟨flat_normalization a (dim i) w A B C U hu x (D i) hp (hd i)
        (hx.1.1.trans ht') (hx.1.2.trans ht'), ?_, hx.2⟩
      rw [outer_cost a w A B C U hu g hg gap]
      exact boundary_rank a (dim i) w A B C U hu x (D i) hp (hd i)
    · rw [show G i = ∅ from if_neg ht'] at hx
      exact False.elim hx

/-- Leading geometric lower bound and its normalized form on the same
measurable events. No measurability of the convex roof is needed. -/
theorem EF_geometric (η : ℝ) (hη : 0 < η) :
    ∃ G : ∀ i, Set (Sample a (dim i)),
      (∀ i, MeasurableSet (G i)) ∧
      Tendsto (fun i => (tensorEnsemble (LocalIndex a (dim i))).real (G i)) l (𝓝 1) ∧
      ∀ i, ∀ x ∈ G i,
        let ρ := fullAB a (dim i) A B C x
        ρ.PosSemidef ∧ ρ.trace = 1 ∧
        (T₀ - γ₀ - η) * Real.log (D i) ≤ EF ρ ∧
        T₀ - γ₀ - η ≤ EF ρ / Real.log (D i) := by
  obtain ⟨ℓ,hℓ,hr⟩ := order_choice γ₀ η hη
  have hξ : 0 < η / 3 := by positivity
  obtain ⟨S,hm,hp,hs⟩ := geometric_good a w A B C U hu g hw hg gap l dim D hD ht hd
    hab habc ℓ hℓ (η/3) hξ
  let ready := fun i => 2 * Real.log 4 / (η/3) ≤ Real.log (D i)
  let G := fun i => if ready i then S i else ∅
  refine ⟨G, ?_, hp.congr' ?_, ?_⟩
  · intro i
    unfold G
    split
    · exact hm i
    · exact MeasurableSet.empty
  · filter_upwards [(Real.tendsto_log_atTop.comp ht).eventually
      (eventually_ge_atTop (2 * Real.log 4 / (η/3)))] with i hi
    rw [show G i = S i from if_pos hi]
  intro i x hx
  by_cases hi : ready i
  · rw [show G i = S i from if_pos hi] at hx
    obtain ⟨hz,hR,hK⟩ := hs i x hx
    let X := boundaryMatrix a (dim i) u₀ r₀ x
    have hq := Q_pos (dim i) w (D i) (zero_lt_one.trans (hD i)) (hd i)
    have hn : X ≠ 0 := (frobeniusSq_pos_iff X).mp
      ((by positivity : 0 < Q (dim i) / 4).trans_le hz)
    obtain ⟨_,hρ,htr⟩ := gram_state hn
    have hlow := EF_raw_lower X (D i) (Q (dim i)) T₀ γ₀ (η/3) (2 * ℓ) (hD i) hq hz hR hK
    have hl := Real.log_pos (hD i)
    have he : (T₀ - γ₀ - η) * Real.log (D i) ≤ EF (marginal X) := by
      refine le_trans ?_ hlow
      linarith only [mul_le_mul_of_nonneg_right hr hl.le, (div_le_iff₀ hξ).mp hi]
    simp only [fullAB_marginal]
    exact ⟨hρ,htr,he,(le_div_iff₀ hl).mpr he⟩
  · rw [show G i = ∅ from if_neg hi] at hx
    exact False.elim hx

end
end EntanglementOfFormation
