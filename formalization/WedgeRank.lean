import OrdinaryNetworkVonNeumann
import WedgeRankSum
/-! # Rank of the realigned positive open-network Gram matrix -/
namespace ReflectedEntropy.WedgeRank
noncomputable section
open Equiv Matrix TensorContractions TensorNetworkWick NetworkReplicaGraph CutGramMatrix
  CutGramCutGraph CutGramComplement CutGramBoundaryCoordinates CutGramFlatness
  CutGramHermitian CutGramEffectiveNetwork CutGramPhysicalEffective CutGramAmplitudeCoordinates
  CutGramGroupedEffective CutGramFactorization NetworkBoundaryReindex ThreeBoundarySewing
  GraphBoundarySewing NetworkReplicaPhysicalCorrelation CenteredNetworkPhysicalRank
  CenteredNetworkGraphRank CenteredNetworkWick NetworkPolynomial WedgeFlatness
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000
set_option maxRecDepth 14000
set_option synthInstance.maxSize 100000
set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [Fintype E]

variable (ends : E → V × V) (d : E → ℕ) (bulk U side : V → Bool)
    (region : Terminal bulk → Triway.Region)
local notation "rE" => CutGramFactorization.edgeRegion ends U
local notation "J" => fun e => Fin (d e)
local notation "T" => fun t => LocalIndex ends d (Subtype.val t)

variable (hs : ∀ t, U t.val = retainRegion region t)
    (y : ScalarIndex (LocalIndex ends d) → ℝ)

theorem entry (a : AIndex region T) (b : BIndex region T) (c : CIndex region T)
    (k : HalfInput ends d bulk U) :
    groupedMap ends d bulk U region hs y (a,b) k =
    (halfScalar ends d bulk U : ℂ) * leftAmplitude ends d bulk U (unflattenTensor y)
      (assembleABC region ((a,b),c)) (cutIndexEquiv ends d bulk U k) := by
  unfold groupedMap
  rw [Matrix.submatrix_apply, grouped_output_restriction ends d bulk U region hs (a,b) c,
    ← half_cutMap_eq_leftAmplitude]
  rfl

def single (x : (v : V) → LocalIndex ends d v → Bool → ℝ)
    (p p' : Boundary ends d bulk)
    (v : V) (q : (h : EndpointLeg ends v) → EdgePair d h.val.1) : ℂ :=
  vertexFactor ends d bulk x p v (fun h => (q h).1) *
    star (vertexFactor ends d bulk x p' v (fun h => (q h).2))

def L (x : (v : V) → LocalIndex ends d v → Bool → ℝ)
    (b : BIndex region T) (c : CIndex region T) (v : V) (a : ARow ends d bulk region) :=
  single ends d bulk x (assembleABC region ((a.1,b),c)) (assembleABC region ((a.2,b),c)) v

def R (x : (v : V) → LocalIndex ends d v → Bool → ℝ)
    (a : AIndex region T) (c : CIndex region T) (v : V) (b : BCol ends d bulk region) :=
  single ends d bulk x (assembleABC region ((a,b.1),c)) (assembleABC region ((a,b.2),c)) v

theorem single_eq (x : (v : V) → LocalIndex ends d v → Bool → ℝ)
    (hc : TerminalCompatibility bulk U side region)
    (a₀ : AIndex region T) (b₀ : BIndex region T) (c : CIndex region T)
    (a : ARow ends d bulk region) (b : BCol ends d bulk region)
    (v : {v : V // U v = true}) (q : (h : EndpointLeg ends v.val) → EdgePair d h.val.1) :
    (if side v.val = true then L ends d bulk region x b₀ c v.val a q else 1) *
    (if side v.val = true then 1 else R ends d bulk region x a₀ c v.val b q) =
    single ends d bulk x (assembleABC region ((a.1,b.1),c)) (assembleABC region ((a.2,b.2),c))
      v.val q := by
  by_cases hv : bulk v.val = true
  · unfold L R single
    split_ifs <;> simp [vertexFactor,hv]
  let t : Terminal bulk := ⟨v.val,hv⟩
  have hh : region t ≠ .C := by
    intro h
    exact Bool.false_ne_true ((hc.inactiveC t h).symm.trans v.property)
  have he (aa : AIndex region T) (bb : BIndex region T) :
      assembleABC region ((aa,bb),c) t =
        if side v.val = true then assembleABC region ((aa,b₀),c) t
        else assembleABC region ((a₀,bb),c) t := by
    unfold assembleABC
    split <;> rename_i h
    · rw [if_pos (hc.leftA t h)]
    · rw [if_neg (show side v.val ≠ true from Bool.not_eq_true _ |>.mpr (hc.rightB t h))]
    · exact (hh h).elim
  have h1 := he a.1 b.1
  have h2 := he a.2 b.2
  unfold L R single
  simp only [vertexFactor,dif_neg hv]
  cases hv' : side v.val <;> simp only [hv', if_true, Bool.false_eq_true,if_false] at h1 h2 ⊢ <;>
    simp only [t] at h1 h2 <;> rw [h1,h2] <;> simp

theorem gram_rank (hd : ∀ e, 0 < d e) (hc : TerminalCompatibility bulk U side region)
    (w : E → ℝ) (χ : ℝ) (hχ : 0 < χ) (hflat : ∀ e, (d e : ℝ) = χ ^ w e)
    [Fintype (HalfInput ends d bulk U)] :
    let M := groupedMap ends d bulk U region hs y
    ((Realignment.realign (M * Mᴴ)).rank : ℝ) ≤
      χ ^ (2 * ∑ e ∈ seam ends U side, w e) := by
  let x := unflattenTensor y
  let a₀ : AIndex region T := fun _ h => ⟨0,hd _⟩
  let b₀ : BIndex region T := fun _ h => ⟨0,hd _⟩
  let c : CIndex region T := fun _ h => ⟨0,hd _⟩
  let L' := L ends d bulk region x b₀ c
  let R' := R ends d bulk region x a₀ c
  let z := (halfScalar ends d bulk U : ℂ)
  let e := (Fintype.card (BIndex rE J) : ℂ)
  have he : e ≠ 0 := by
    letI : Nonempty (BIndex rE J) := ⟨fun i => ⟨0,hd _⟩⟩
    dsimp [e]
    exact_mod_cast (Fintype.card_pos (α := BIndex rE J)).ne'
  let M := groupedMap ends d bulk U region hs y
  have eq : Realignment.realign (M * Mᴴ) =
      (z * star z / e) • amputatedMatrix ends d U side L' R' := by
    funext a b
    let p := assembleABC region ((a.1,b.1),c)
    let p' := assembleABC region ((a.2,b.2),c)
    have H : amputatedMatrix ends d U side L' R' a b =
        e * ∑ i, leftAmplitude ends d bulk U x p i * star (leftAmplitude ends d bulk U x p' i) := by
      refine Eq.trans ?_ (contract_pair ends d bulk U x p p')
      apply Finset.sum_congr rfl
      intro q _
      congr 1
      unfold leftProduct rightProduct localAmplitude
      rw [← Finset.prod_mul_distrib, star_prod, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl (fun v _ =>
        single_eq ends d bulk U side region x hc a₀ b₀ c a b v (pairedLocal ends d v.val q))
    rw [Matrix.smul_apply, smul_eq_mul, H, ← mul_assoc,div_mul_cancel₀ _ he,Finset.mul_sum]
    unfold Realignment.realign
    rw [Matrix.mul_apply]
    apply Fintype.sum_equiv (cutIndexEquiv ends d bulk U)
    intro k
    simp only [Matrix.conjTranspose_apply, M,entry ends d bulk U region hs y _ _ c,StarMul.star_mul]
    dsimp only [z,x,p,p']
    ring
  change ((Realignment.realign (M * Mᴴ)).rank : ℝ) ≤ _
  rw [eq]
  exact le_trans (Nat.cast_le.mpr (OrdinaryNetworkVonNeumann.rank_smul_le _ _))
    (amputatedMatrix_rank_flat ends d hd U side L' R' w χ hχ hflat)

#print axioms entry
#print axioms single_eq
#print axioms gram_rank
end
end ReflectedEntropy.WedgeRank
