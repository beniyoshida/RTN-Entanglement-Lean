import EPWedgeState

namespace EntanglementOfPurification.Lower
noncomputable section
open MeasureTheory Filter Matrix ReflectedEntropy AncillarySupport Lemma4
open TensorContractions TensorNetworkWick CutGramCutGraph CutGramComplement CutGramGroupedEffective
  CutGramEffectiveNetwork CutGramNormInstances CutGramFlatnessLimit CutGramBoundaryCoordinates
  NetworkComponentGeometry NetworkTerminalGeometry GraphBoundarySewing UnequalReplicaEnsemble
  FiniteCutGap NetworkReplicaDimensions NetworkFiniteOptimization NetworkReplicaDualEnsemble
  ReflectedState ThreeBoundarySewing
open scoped Matrix.L2OpNorm ComplexOrder Topology
attribute [local instance] Classical.propDecidable Classical.decEq
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 100000
set_option linter.unusedSectionVars false

private theorem union_zero {I : Type*} {l : Filter I} {Ω : I → Type*}
    [∀ i, MeasurableSpace (Ω i)] (μ : ∀ i, Measure (Ω i)) (s t : ∀ i, Set (Ω i))
    (ha : Tendsto (fun i => (μ i).real (s i)) l (𝓝 0))
    (hb : Tendsto (fun i => (μ i).real (t i)) l (𝓝 0)) :
    Tendsto (fun i => (μ i).real (s i ∪ t i)) l (𝓝 0) := by
  apply squeeze_zero (fun _ => measureReal_nonneg) (fun i => measureReal_union_le (s i) (t i))
  simpa using ha.add hb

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

def flatBad (u W : V → Bool) (t : ℝ) :=
  {x | t < gramError (halfMap a d u W x)}

theorem flat_measurable (u W : V → Bool) (t : ℝ) :
    MeasurableSet (flatBad a d u W t) :=
  measurableSet_lt measurable_const (gramError_continuous.comp (halfMap_continuous a d u W)).measurable

theorem flat_in (u W : V → Bool) (t : ℝ) :
    (μ₀).real (flatBad a d u W t) = originalHalfErrorProbability a d u W t := by
  unfold flatBad originalHalfErrorProbability
  simp_rw [halfMap_errorNorm]
  rfl

theorem flat_out (t : ℝ) :
    (μ₀).real (flatBad a d u₀ (complement W₀) t) =
      originalHalfRawErrorProbability a d u₀ (complement W₀) t := by
  have h (x : Sample a d) := (outside_error a d A B C U x).symm.trans
    (density_errorNorm a d u₀ W₀ x)
  unfold flatBad originalHalfRawErrorProbability
  simp_rw [h]
  rfl

def bad (D α δ ζ : ℝ) :=
  (flatBad a d u₀ W₀ (D ^ (-α)) ∪ flatBad a d u₀ (complement W₀) (D ^ (-α))) ∪
  ({x | n₀ * D ^ (-δ) < errorSize (halfEnds a W₀) (wedgeDim a d W₀) (halfBoundary a W₀ b₀)
    (D ^ γ₀) (halfTensors a d W₀ x)} ∪
   {x | Real.sqrt (D ^ γ₀) * D ^ (-Γ₀ + ζ) <
      ‖Realignment.realign (dominantH a d A B C U hu (D ^ γ₀) x)‖})

theorem bad_measurable (D α δ ζ : ℝ) (hD : 0 < D) (hd : ∀ e, (d e : ℝ) = D ^ w e) :
    MeasurableSet (bad a d w A B C U hu D α δ ζ) :=
  ((flat_measurable a d u₀ W₀ _).union (flat_measurable a d u₀ (complement W₀) _)).union
    ((error_transfer a d b₀ W₀ _ _).1.union
      (measurable_dominantH_event a d A B C U hu (bond_pos_of_flat d w D hD hd) _
        (Real.rpow_pos_of_pos hD _) _))

variable (g : ℝ) (hw : ∀ e, 0 < w e) (hg : 0 < g)
    (gap : ∀ T, BooleanBoundaryFeasible (outerBoundary A B C) T → T ≠ centerMask U → Triway.cutCost a w (centerMask U) + g ≤ Triway.cutCost a w T)
    {I : Type*} (l : Filter I) (dim : I → E → ℕ) (D : I → ℝ)
    (hD : ∀ i, 1 < D i) (ht : Tendsto D l atTop) (hd : ∀ i e, (dim i e : ℝ) = D i ^ w e)
    (hab : Disjoint A B) (habc : Disjoint (A ∪ B) C) (ha : A.Nonempty) (hb : B.Nonempty)
include hu hw hg gap hD ht hd

theorem polynomial_flat :
    ∃ α : ℝ, 0 < α ∧
      Tendsto (fun i => (tensorEnsemble (LocalIndex a (dim i))).real
        (flatBad a (dim i) u₀ W₀ (D i ^ (-α)))) l (𝓝 0) ∧
      Tendsto (fun i => (tensorEnsemble (LocalIndex a (dim i))).real
        (flatBad a (dim i) u₀ (complement W₀) (D i ^ (-α)))) l (𝓝 0) := by
  have he : physicalBoundary u₀ W₀ = b₀ := by
    rw [← bulk_outerBoundary A B C]
    exact physicalBoundary_bulk_eq _ _ hu
  obtain ⟨α,hα,hi,ho⟩ := exists_two_half_error_tails l a w u₀ W₀ (fun e => (hw e).le)
    dim D hD ht hd (by
      intro T hT
      rw [he] at hT
      by_cases h : T = W₀
      · rw [h]
      · exact (le_add_of_nonneg_right hg.le).trans (gap T hT h)) (by
      intro T hT h
      rw [he] at hT
      by_contra hne
      linarith [gap T hT hne])
  refine ⟨2*α, by positivity, ?_, ?_⟩
  · simp_rw [flat_in]
    exact hi
  · simp_rw [flat_out a _ A B C U]
    exact ho

include hab habc ha hb
theorem common_good (ζ : ℝ) (hz : 0 < ζ) :
    ∃ α : ℝ, 0 < α ∧
      (∀ i, MeasurableSet (bad a (dim i) w A B C U hu (D i) α (g/2) ζ)ᶜ) ∧
      Tendsto (fun i => (tensorEnsemble (LocalIndex a (dim i))).real
        (bad a (dim i) w A B C U hu (D i) α (g/2) ζ)ᶜ) l (𝓝 1) := by
  obtain ⟨α,hα,hi,ho⟩ := polynomial_flat a w A B C U hu g hw hg gap l dim D hD ht hd
  have hm (i : I) := bad_measurable a (dim i) w A B C U hu (D i) α (g/2) ζ
    (zero_lt_one.trans (hD i)) (hd i)
  refine ⟨α,hα,fun i => (hm i).compl,?_⟩
  have hs := original_wedge_suppression a b₀ W₀ w g hw hu hg gap l dim D hD ht hd (g/2) (by linarith)
  unfold originalErrorProb at hs
  have hr := dominantH_suppression a w A B C U hu (fun e => (hw e).le) hab habc ha hb
    l dim D hD ht hd ζ hz
  have hupp : Tendsto (fun i => (tensorEnsemble (LocalIndex a (dim i))).real
      (bad a (dim i) w A B C U hu (D i) α (g/2) ζ)) l (𝓝 0) := by
    unfold bad
    apply union_zero (fun i => tensorEnsemble (LocalIndex a (dim i)))
    · exact union_zero _ _ _ hi ho
    · exact union_zero _ _ _ hs hr
  simp_rw [fun i => measureReal_compl (μ := tensorEnsemble (LocalIndex a (dim i))) (hm i),
    measureReal_univ_eq_one]
  simpa using hupp.const_sub 1

end
end EntanglementOfPurification.Lower
