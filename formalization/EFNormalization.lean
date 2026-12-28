import EPLowerEvents
import EFOperatorTail

/-! The raw AB:C matrix and the two flat cut maps. -/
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

private theorem rank_factor {I J L : Type*} [Fintype I] [Fintype J] [Fintype L]
    [DecidableEq I] (X : Matrix I J ℂ) (N : Matrix I L ℂ) (G : Matrix L L ℂ)
    (s : ℝ) (hs : 0 < s) (h : weighted N G = s • (X * Xᴴ)) :
    X.rank ≤ Fintype.card L := by
  have he : X * Xᴴ = (s⁻¹ • (1 : Matrix I I ℂ)) * weighted N G := by
    rw [h, Matrix.smul_mul, one_mul, inv_smul_smul₀ hs.ne']
  rw [← rank_self_mul_conjTranspose, he]
  exact (rank_mul_le_right _ _).trans ((rank_mul_le_left (N * G) Nᴴ).trans
    (rank_le_card_width _))

variable {V E : Type*} [Fintype V] [Fintype E]
variable (a : E → V × V) (d : E → ℕ) (w : E → ℝ) (A B C U : Finset V)
local notation "W₀" => centerMask U
local notation "u₀" => bulkMask A B C
local notation "r₀" => terminalRegion (bulkMask A B C) A B
local notation "γ₀" => abCutMinimum a w A B C
local notation "T₀" => equalMinimum a w A B C
variable (hu : BooleanBoundaryFeasible (outerBoundary A B C) (centerMask U))

theorem Q_eq_bondDimension : Q d = CenteredNetworkNormalization.bondDimension d := rfl

theorem Q_pos (D : ℝ) (hp : 0 < D) (hd : ∀ e, (d e : ℝ) = D ^ w e) :
    0 < Q d := Finset.prod_pos fun e _ => by rw [hd]; exact Real.rpow_pos_of_pos hp _

theorem fullAB_marginal (x : Sample a d) :
    fullAB a d A B C x = marginal (boundaryMatrix a d u₀ r₀ x) :=
  (marginal_eq_partialTrace _).symm

include hu
theorem outer_cost (g : ℝ) (hg : 0 < g)
    (gap : ∀ T, BooleanBoundaryFeasible (outerBoundary A B C) T → T ≠ W₀ →
      Triway.cutCost a w W₀ + g ≤ Triway.cutCost a w T) :
    γ₀ = Triway.cutCost a w W₀ := by
  obtain ⟨⟨T,hT,he⟩,hm⟩ := abCutMinimum_spec a w A B C
  refine le_antisymm (hm ⟨_,hu,rfl⟩) ?_
  rw [← he]
  by_cases h : T = W₀
  · rw [h]
  exact (le_add_of_nonneg_right hg.le).trans (gap T hT h)

variable (x : Sample a d) (D : ℝ) (hp : 0 < D) (hd : ∀ e, (d e : ℝ) = D ^ w e)
include hp hd

theorem boundary_rank :
    ((boundaryMatrix a d u₀ r₀ x).rank : ℝ) ≤ D ^ Triway.cutCost a w W₀ := by
  have hq := Q_pos d w D hp hd
  rw [Q_eq_bondDimension] at hq
  have h := rank_factor _ _ _ _ (by positivity)
    (full_weighted a d w A B C U hu x D hp hd)
  exact (Nat.cast_le.mpr h).trans_eq (cut_size a d w A B C U D hp hd).1

theorem flat_normalization
    (hi : gramError (halfMap a d u₀ W₀ x) ≤ 1/2)
    (ho : gramError (halfMap a d u₀ (complement W₀) x) ≤ 1/2) :
    Q d / 4 ≤ frobeniusSq (boundaryMatrix a d u₀ r₀ x) := by
  have hn : ‖(insideMap a d A B C U hu x)ᴴ * insideMap a d A B C U hu x - 1‖ ≤ 1/2 :=
    (inside_error a d A B C U hu x).le.trans hi
  have hg := (outside_error a d A B C U x).le.trans ho
  have h := weighted_lower (by norm_num : (1:ℝ)/2 < 1) hn
    (density_posSemidef a d u₀ W₀ x) hg
  rw [(cut_size a d w A B C U D hp hd).1, full_weighted a d w A B C U hu x D hp hd,
    trace_smul, trace_gram, Complex.smul_re, Complex.ofReal_re, smul_eq_mul,
    ← Q_eq_bondDimension, div_mul_eq_mul_div] at h
  have hq := Q_pos d w D hp hd
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hp (Triway.cutCost a w W₀))
  linarith only [(le_div_iff₀ hq).mp h]

end
end EntanglementOfFormation
