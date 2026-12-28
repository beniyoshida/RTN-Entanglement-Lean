import EPEntanglementOfPurification

/-!
# Entanglement of purification equals the internal wedge cut at leading order

For a fixed finite graph with positive weights, the AB outer wedge is feasible
and has a positive gap to every distinct feasible cut. Internal minimizers need
not be unique. The original Gaussian tensor ensemble is used at each scale,
with integer dimensions satisfying the exact law d_e = D ^ w_e.

Entropy is in nats. The conclusion is certified on measurable events whose
probabilities tend to one. It does not use measurability of EP.
-/
namespace EntanglementOfPurification
noncomputable section
open Filter MeasureTheory ReflectedEntropy Lemma4
open TensorContractions TensorNetworkWick NetworkComponentGeometry NetworkFiniteOptimization
  UnequalReplicaEnsemble FiniteCutGap
open scoped Topology ComplexOrder
attribute [local instance] Classical.propDecidable Classical.decEq
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option synthInstance.maxSize 100000

/-- The two formulations are equivalent even when the internal minimum is zero. -/
theorem normalized_iff (s Γ η D : ℝ) (hD : 1 < D) :
    |s / Real.log D - Γ| ≤ η ↔
      (Γ-η)*Real.log D ≤ s ∧ s ≤ (Γ+η)*Real.log D := by
  rw [abs_le, ← le_div_iff₀ (Real.log_pos hD), ← div_le_iff₀ (Real.log_pos hD)]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

private theorem inter_limit {I : Type*} {l : Filter I} {Ω : I → Type*}
    [∀ i, MeasurableSpace (Ω i)] (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
    (s t : ∀ i, Set (Ω i)) (ht : ∀ i, MeasurableSet (t i))
    (hs1 : Tendsto (fun i => (μ i).real (s i)) l (𝓝 1))
    (ht1 : Tendsto (fun i => (μ i).real (t i)) l (𝓝 1)) :
    Tendsto (fun i => (μ i).real (s i ∩ t i)) l (𝓝 1) := by
  have h : Tendsto (fun i => (μ i).real (s i) + (μ i).real (t i) - 1) l (𝓝 1) := by
    simpa using (hs1.add ht1).sub_const 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h hs1 ?_ ?_
  · intro i
    have hu : (μ i).real (s i ∪ t i) ≤ 1 := by
      simpa only [measureReal_univ_eq_one] using
        (measureReal_mono (μ := μ i) (Set.subset_univ (s i ∪ t i)))
    have he := measureReal_union_add_inter (μ := μ i) (s := s i) (ht i)
    dsimp only
    linarith only [hu, he]
  · intro i
    exact measureReal_mono Set.inter_subset_left

variable {V E : Type*} [Fintype V] [Fintype E]
variable (a : E → V × V) (w : E → ℝ) (A B C U : Finset V)
    (hu : BooleanBoundaryFeasible (outerBoundary A B C) (centerMask U))
local notation "Γ₀" => internalMinimum a w A B (centerMask U)
variable (g : ℝ) (hw : ∀ e, 0 < w e) (hg : 0 < g)
    (gap : ∀ T, BooleanBoundaryFeasible (outerBoundary A B C) T → T ≠ centerMask U → Triway.cutCost a w (centerMask U) + g ≤ Triway.cutCost a w T)
    {I : Type*} (l : Filter I) (dim : I → E → ℕ) (D : I → ℝ)
    (hD : ∀ i, 1 < D i) (ht : Tendsto D l atTop) (hd : ∀ i e, (dim i e : ℝ) = D i ^ w e)
    (hab : Disjoint A B) (habc : Disjoint (A ∪ B) C) (ha : A.Nonempty) (hb : B.Nonempty)
include hu hw hg gap hD ht hd

include hab habc ha hb

/-- On the same event the actual full-network state is a density matrix,
and both unnormalized bounds and the normalized error estimate hold. -/
theorem EP_two_sided (η : ℝ) (hη : 0 < η) :
    ∃ G : ∀ i, Set (Sample a (dim i)),
      (∀ i, MeasurableSet (G i)) ∧
      Tendsto (fun i => (tensorEnsemble (LocalIndex a (dim i))).real (G i)) l (𝓝 1) ∧
      ∀ i, ∀ x ∈ G i,
        let ρ := fullAB a (dim i) A B C x
        ρ.PosSemidef ∧ ρ.trace = 1 ∧
        (Γ₀-η)*Real.log (D i) ≤ EP ρ ∧ EP ρ ≤ (Γ₀+η)*Real.log (D i) ∧
        |EP ρ / Real.log (D i) - Γ₀| ≤ η := by
  obtain ⟨S,hS,ps,lo⟩ := Lower.uniform_lower.{_,_,_,0,0} a w A B C U hu g hw hg gap
    l dim D hD ht hd hab habc ha hb η hη
  obtain ⟨T,hT,pt,up⟩ := Upper.uniform_upper a w A B C U hu g hw hg gap
    l dim D hD ht hd hab habc η hη
  refine ⟨fun i => S i ∩ T i, fun i => (hS i).inter (hT i),
    inter_limit (fun i => tensorEnsemble (LocalIndex a (dim i))) S T hT ps pt, ?_⟩
  intro i x hx
  have hl := lo i x hx.1
  have hbnd := certifies_le_EP hl
  have hub := attainable_EP_le (up i x hx.2)
  exact ⟨hl.1, hl.2.1, hbnd, hub, (normalized_iff _ _ _ _ (hD i)).mpr ⟨hbnd,hub⟩⟩

/-- EP = EW at leading order, on measurable events of probability tending
to one. EW in units of log D is the attained internal A:B minimum. -/
theorem EP_eq_EW (η : ℝ) (hη : 0 < η) :
    ∃ G : ∀ i, Set (Sample a (dim i)),
      (∀ i, MeasurableSet (G i)) ∧
      Tendsto (fun i => (tensorEnsemble (LocalIndex a (dim i))).real (G i)) l (𝓝 1) ∧
      ∀ i, ∀ x ∈ G i,
        let ρ := fullAB a (dim i) A B C x
        ρ.PosSemidef ∧ ρ.trace = 1 ∧
        |EP ρ / Real.log (D i) - internalMinimum a w A B (centerMask U)| ≤ η := by
  obtain ⟨G,hm,hp,hs⟩ := EP_two_sided a w A B C U hu g hw hg gap
    l dim D hD ht hd hab habc ha hb η hη
  refine ⟨G,hm,hp,?_⟩
  intro i x hx
  have h := hs i x hx
  exact ⟨h.1,h.2.1,h.2.2.2.2⟩

end
end EntanglementOfPurification

