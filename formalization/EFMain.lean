import EFGeometric
import WedgeRenyi

/-! The second Rényi reflected entropy and EF of the same Gaussian network state. -/
namespace EntanglementOfFormation
noncomputable section
open Filter MeasureTheory Matrix ReflectedEntropy NetworkComponentGeometry
  TensorContractions TensorNetworkWick GraphBoundarySewing NetworkReplicaDualEnsemble
  NetworkHaarEntropy NetworkPolynomial GaussianMoments WedgeTight
  UnequalReplicaEnsemble FiniteCutGap NetworkTriwayEnvelope
  EntanglementOfPurification.Lemma4
open scoped Matrix.L2OpNorm ComplexOrder Topology
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option synthInstance.maxSize 100000

/-- Canonical purification power 1/2, followed by Rényi order two. -/
def SR2 {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (ρ : Matrix (A × B) (A × B) ℂ) : ℝ :=
  DensityEntropy.renyi
    (Realignment.realign (cfc (fun x : ℝ => x ^ ((1 : ℝ) / 2)) ρ)) 2

/-- Remove a measurable hull of the scalar-coordinate bad set from a
tensor event. Only the event, not the observable, needs measurability. -/
private theorem restrict_good {I : Type*} {Ω Y : I → Type*}
    [∀ i, MeasurableSpace (Ω i)] [∀ i, MeasurableSpace (Y i)]
    (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
    (ν : ∀ i, Measure (Y i)) [∀ i, IsProbabilityMeasure (ν i)]
    (p : ∀ i, Ω i → Y i) (hp : ∀ i, MeasurePreserving (p i) (μ i) (ν i))
    {l : Filter I} {D : I → ℝ} (ht : Tendsto D l atTop)
    {f : ∀ i, Y i → ℝ} {L : ℝ} (hf : BoundedError ν l D f L)
    (S : ∀ i, Set (Ω i)) (hm : ∀ i, MeasurableSet (S i))
    (hs : Tendsto (fun i => (μ i).real (S i)) l (𝓝 1))
    (η : ℝ) (hη : 0 < η) :
    ∃ G : ∀ i, Set (Ω i), (∀ i, MeasurableSet (G i)) ∧
      Tendsto (fun i => (μ i).real (G i)) l (𝓝 1) ∧
      ∀ i, ∀ x ∈ G i, x ∈ S i ∧ f i (p i x) ≤ (L + η) * Real.log (D i) := by
  let B := fun i => {y | (L + η) * Real.log (D i) < f i y}
  have hb : Tendsto (fun i => (ν i).real (B i)) l (𝓝 0) := by
    refine tendsto_order.mpr ⟨fun b h => Eventually.of_forall
      (fun _ => h.trans_le measureReal_nonneg), ?_⟩
    intro ε he
    obtain ⟨M,_,hM⟩ := hf (ε/2) (half_pos he)
    filter_upwards [hM, (Real.tendsto_log_atTop.comp ht).eventually
      (eventually_ge_atTop (M / η))] with i hi hi'
    refine lt_of_le_of_lt (measureReal_mono ?_) (hi.trans_lt (half_lt_self he))
    intro y hy
    change (L + η) * Real.log (D i) < f i y at hy
    refine lt_of_lt_of_le ?_ (le_abs_self (f i y - L * Real.log (D i)))
    have hlog : M ≤ Real.log (D i) * η := (div_le_iff₀ hη).mp hi'
    linarith
  let H := fun i => p i ⁻¹' toMeasurable (ν i) (B i)
  have mh (i : I) : MeasurableSet (H i) :=
    (hp i).measurable (measurableSet_toMeasurable _ _)
  have ph : Tendsto (fun i => (μ i).real (H i)) l (𝓝 0) := by
    apply hb.congr
    intro i
    unfold H
    rw [(hp i).measureReal_preimage (measurableSet_toMeasurable _ _).nullMeasurableSet,
      measureReal_def, measureReal_def, measure_toMeasurable]
  refine ⟨fun i => S i ∩ (H i)ᶜ, fun i => (hm i).inter (mh i).compl, ?_, ?_⟩
  · have hsub : Tendsto (fun i => (μ i).real (S i) - (μ i).real (H i)) l (𝓝 1) := by
      simpa using hs.sub ph
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hsub hs ?_
      (fun i => measureReal_mono Set.inter_subset_left)
    intro i
    have hu : S i ⊆ (S i ∩ (H i)ᶜ) ∪ H i := by
      intro x hx
      by_cases h : x ∈ H i
      · exact Or.inr h
      exact Or.inl ⟨hx,h⟩
    exact sub_le_iff_le_add.mpr ((measureReal_mono hu).trans (measureReal_union_le _ _))
  · intro i x hx
    exact ⟨hx.1, le_of_not_gt (fun h => hx.2 (subset_toMeasurable (ν i) (B i) h))⟩

variable {V E : Type*} [Fintype V] [Fintype E]
variable (a : E → V × V) (d : E → ℕ) (w : E → ℝ) (A B C U : Finset V)
local notation "u₀" => bulk (outerBoundary A B C)
local notation "γ₀" => abCutMinimum a w A B C
local notation "T₀" => equalMinimum a w A B C

theorem SR2_fullAB (x : Sample a d) :
    SR2 (fullAB a d A B C x) =
      gaussianEntropy a d u₀ (terminalRegion u₀ A B) 1 2 (flattenTensor x) := by
  rw [bulk_outerBoundary]
  rfl

variable (hu : BooleanBoundaryFeasible (outerBoundary A B C) (centerMask U))
    (g : ℝ) (hw : ∀ e, 0 < w e) (hg : 0 < g)
    (gap : ∀ T, BooleanBoundaryFeasible (outerBoundary A B C) T → T ≠ centerMask U →
      Triway.cutCost a w (centerMask U) + g ≤ Triway.cutCost a w T)
    {I : Type*} (l : Filter I) (dim : I → E → ℕ) (D : I → ℝ)
    (hD : ∀ i, 1 < D i) (ht : Tendsto D l atTop) (hd : ∀ i e, (dim i e : ℝ) = D i ^ w e)
    (hab : Disjoint A B) (habc : Disjoint (A ∪ B) C)
    (ha : A.Nonempty) (hb : B.Nonempty) (hc : C.Nonempty)
include hu hw hg gap hD ht hd hab habc ha hb hc

theorem SR2_bounded_error :
    BoundedError (fun i => productGaussian (ScalarIndex (LocalIndex a (dim i)))) l D
      (fun i => gaussianEntropy a (dim i) u₀ (terminalRegion u₀ A B) 1 2)
      (2 * (T₀ - γ₀)) := by
  have h := (network_tight_triway a w A B C hab habc ha hb hc (centerMask U) 1 2
    (by norm_num) (by norm_num) hw hu (by
      intro T hT
      by_cases he : T = centerMask U
      · rw [he]
      exact (le_add_of_nonneg_right hg.le).trans (gap T hT he)) (by
      intro T hT he
      by_contra hn
      linarith [gap T hT hn]) l D hD ht dim hd).1
  rw [triway_two, ← outer_cost a w A B C U hu g hg gap] at h
  convert h using 1
  ring

/-- The canonical second Rényi comparison on a common Gaussian sample. -/
theorem EF_ge_half_SR2 (η : ℝ) (hη : 0 < η) :
    ∃ G : ∀ i, Set (Sample a (dim i)),
      (∀ i, MeasurableSet (G i)) ∧
      Tendsto (fun i => (tensorEnsemble (LocalIndex a (dim i))).real (G i)) l (𝓝 1) ∧
      ∀ i, ∀ x ∈ G i,
        let ρ := fullAB a (dim i) A B C x
        ρ.PosSemidef ∧ ρ.trace = 1 ∧
        SR2 ρ / 2 - η * Real.log (D i) ≤ EF ρ ∧
        SR2 ρ / 2 / Real.log (D i) - η ≤ EF ρ / Real.log (D i) := by
  obtain ⟨S,hm,hs,he⟩ := EF_geometric a w A B C U hu g hw hg gap l dim D hD ht hd
    hab habc (η/2) (half_pos hη)
  have hr := SR2_bounded_error a w A B C U hu g hw hg gap l dim D hD ht hd hab habc ha hb hc
  obtain ⟨G,mg,pg,hg'⟩ := restrict_good
    (fun i => tensorEnsemble (LocalIndex a (dim i)))
    (fun i => productGaussian (ScalarIndex (LocalIndex a (dim i))))
    (fun _ => flattenTensor) (fun _ => flattenTensor_measurePreserving) ht hr S hm hs η hη
  refine ⟨G,mg,pg,?_⟩
  intro i x hx
  obtain ⟨hx',hupp⟩ := hg' i x hx
  obtain ⟨hpos,htr,hlo,_⟩ := he i x hx'
  rw [← SR2_fullAB] at hupp
  have h : SR2 (fullAB a (dim i) A B C x) / 2 - η * Real.log (D i) ≤
      EF (fullAB a (dim i) A B C x) := by
    linarith only [hupp,hlo]
  refine ⟨hpos,htr,h,?_⟩
  have hl := Real.log_pos (hD i)
  rw [le_div_iff₀ hl, sub_mul, div_mul_cancel₀ _ hl.ne']
  exact h

end
end EntanglementOfFormation
