import ThreeBoundarySewing
import NetworkReplicaSewing

/-! # Physical three-region matrix words equal actual graph replicas

Boundary indices are grouped by restriction to the A, B, C terminal regions.
For the genuine open graph amplitude, the alternating realignment trace of
arbitrary positive powers equals the graph replica contraction with the exact
unequal sewn A/B twists and identity C twist.
-/

namespace ReflectedEntropy.GraphBoundarySewing
noncomputable section
open Equiv Matrix ThreeBoundarySewing MatrixTwistConjugation UnequalMatrixSewing
open NetworkReplicaGraph NetworkReplicaSewing TensorContractions TensorNetworkWick
open UnequalBoundary BoundaryPermutations ReflectedState
open scoped BigOperators
attribute [local instance] Classical.propDecidable
local instance (priority := 3000) prodDecidableEq (X Y : Type*) : DecidableEq (X × Y) := Classical.decEq _
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
set_option linter.unusedSectionVars false

variable {V E I : Type*} [Fintype V] [Fintype E] [Fintype I]

/-- Actual terminal classification, with A taking precedence in overlapping
sets. Disjointness is imposed by the geometric moment theorem. -/
def terminalRegion (active : V → Bool) (A B : Finset V) : Terminal active → Triway.Region :=
  fun v => if v.val ∈ A then Triway.Region.A else if v.val ∈ B then Triway.Region.B else Triway.Region.C

def vertexTwist (A B : Finset V) (σ τ ρ : Perm I) (v : V) : Perm I :=
  if v ∈ A then σ else if v ∈ B then τ else ρ

def groupedDouble (ends : E → V × V) (dim : E → ℕ) (active : V → Bool)
    (region : Terminal active → Triway.Region)
    (F : (v : {v : V // active v = true}) → LocalIndex ends dim v.val →
      LocalIndex ends dim v.val → ℂ) :=
  fun p q : (AIndex region (fun v => LocalIndex ends dim v.val) ×
      BIndex region (fun v => LocalIndex ends dim v.val)) ×
      CIndex region (fun v => LocalIndex ends dim v.val) =>
    openDouble ends dim active F (assembleABC region p) (assembleABC region q)

def groupedAmplitude (ends : E → V × V) (dim : E → ℕ) (active : V → Bool)
    (region : Terminal active → Triway.Region)
    (x : (v : V) → LocalIndex ends dim v → Bool → ℝ) :=
  fun p : (AIndex region (fun v => LocalIndex ends dim v.val) ×
      BIndex region (fun v => LocalIndex ends dim v.val)) ×
      CIndex region (fun v => LocalIndex ends dim v.val) =>
    openAmplitude ends dim active x (assembleABC region p)

theorem regionPerm_terminalRegion (active : V → Bool) (A B : Finset V)
    (σ τ ρ : Perm I) (v : Terminal active) :
    regionPerm σ τ ρ (terminalRegion active A B v) = vertexTwist A B σ τ ρ v.val := by
  unfold terminalRegion vertexTwist
  split_ifs <;> rfl

/-- Restriction and assembly identify the actual grouped matrix word with the
original dependent-terminal replica contraction. -/
theorem grouped_threeWord_eq_matrixReplica (ends : E → V × V) (dim : E → ℕ)
    (active : V → Bool) (A B : Finset V)
    (F : I → (v : {v : V // active v = true}) → LocalIndex ends dim v.val →
      LocalIndex ends dim v.val → ℂ) (σ τ ρ : Perm I) :
    threeWord (fun r => groupedDouble ends dim active (terminalRegion active A B) (F r))
      σ⁻¹ τ⁻¹ ρ⁻¹ = matrixReplica ends dim active F (vertexTwist A B σ τ ρ) := by
  classical
  let e := Equiv.piCongrRight (fun _ : I =>
    boundaryEquiv (terminalRegion active A B) (fun v => LocalIndex ends dim v.val))
  unfold groupedDouble threeWord matrixReplica
  refine Finset.sum_bij (fun z _ => e z) (by intros; simp only [Finset.mem_univ]) ?_ ?_ ?_
  · intro a _ b _ h
    exact e.injective h
  · intro b _
    refine ⟨e.symm b, ?_, e.apply_symm_apply b⟩
    simp only [Finset.mem_univ]
  intro z _
  apply Finset.prod_congr rfl
  intro r _
  change openDouble ends dim active (F r) (assembleABC _ (z r)) (assembleABC _ _) =
    openDouble ends dim active (F r) (assembleABC _ (z r)) _
  apply congrArg (openDouble ends dim active (F r) (assembleABC _ (z r)))
  rw [assembleABC_twist]
  funext v
  congr 2
  have hp := regionPerm_terminalRegion active A B σ τ ρ v
  cases h : terminalRegion active A B v <;>
    simpa only [h, regionPerm] using congrArg (fun p : Perm I => p⁻¹ r) hp

/-- The grouped raw boundary matrix is the actual pure-state outer product. -/
theorem groupedDouble_raw (ends : E → V × V) (dim : E → ℕ) (active : V → Bool)
    (region : Terminal active → Triway.Region)
    (x : (v : V) → LocalIndex ends dim v → Bool → ℝ) :
    groupedDouble ends dim active region
      (fun v i j => tensorEntry x v.val i * star (tensorEntry x v.val j)) =
      Realignment.outer (groupedAmplitude ends dim active region x) := by
  funext p q
  exact openDouble_raw ends dim active x _ _

/-- Exact physical realignment/power trace to genuine graph replica identity.
The exponent in each block is `k d + 1`, so arbitrary unequal positive block
lengths are covered. -/
theorem alternatingTrace_eq_matrixReplica (ell : ℕ) (hell : 0 < ell)
    (k : Replica ell → ℕ) (ends : E → V × V) (dim : E → ℕ)
    (active : V → Bool) (A B : Finset V)
    (x : (v : V) → LocalIndex ends dim v → Bool → ℝ) :
    alternatingTrace ell (fun d =>
      (partialTraceRight (Realignment.outer
        (groupedAmplitude ends dim active (terminalRegion active A B) x))) ^ (k d + 1)) =
      matrixReplica ends dim active
        (fun (_ : Label k) v i j => tensorEntry x v.val i * star (tensorEntry x v.val j))
        (vertexTwist A B (sewn k (gA ell)) (sewn k (gB ell)) 1) := by
  rw [alternatingTrace_rawDensity ell hell k]
  rw [← groupedDouble_raw]
  convert grouped_threeWord_eq_matrixReplica ends dim active A B
    (fun (_ : Label k) v i j => tensorEntry x v.val i * star (tensorEntry x v.val j))
    (sewn k (gA ell)) (sewn k (gB ell)) 1 using 1

/-- The actual physical trace therefore equals the explicit graph boundary
observable used by the Wick expansion. -/
theorem alternatingTrace_eq_boundaryObservable (ell : ℕ) (hell : 0 < ell)
    (k : Replica ell → ℕ) (ends : E → V × V) (dim : E → ℕ)
    (active : V → Bool) (A B : Finset V)
    (x : (v : V) → LocalIndex ends dim v → Bool → ℝ) :
    alternatingTrace ell (fun d =>
      (partialTraceRight (Realignment.outer
        (groupedAmplitude ends dim active (terminalRegion active A B) x))) ^ (k d + 1)) =
      boundaryReplicaObservable ends dim active
        (vertexTwist A B (sewn k (gA ell)) (sewn k (gB ell)) 1) x := by
  rw [alternatingTrace_eq_matrixReplica ell hell k ends dim active A B x,
    raw_matrixReplica_eq_boundaryObservable]

#print axioms regionPerm_terminalRegion
#print axioms grouped_threeWord_eq_matrixReplica
#print axioms groupedDouble_raw
#print axioms alternatingTrace_eq_matrixReplica
#print axioms alternatingTrace_eq_boundaryObservable

end
end ReflectedEntropy.GraphBoundarySewing
