import CutGramReplica

/-! # Hermiticity and physical right Gram orientation of actual cut matrices -/
namespace ReflectedEntropy.CutGramHermitian
noncomputable section
open Equiv TensorContractions TensorNetworkWick NetworkReplicaGraph CutGramMatrix CutGramReplica
  CenteredNetworkWick
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [Fintype E]

/-- Local Hermitian doubles contract to an actual Hermitian boundary matrix. -/
theorem openDouble_isHermitian (ends : E → V × V) (d : E → ℕ) (bulk : V → Bool)
    (F : (v : {v : V // bulk v = true}) → LocalIndex ends d v.val → LocalIndex ends d v.val → ℂ)
    (hF : ∀ v i j, star (F v j i) = F v i j) :
    (openDouble ends d bulk F).IsHermitian := by
  ext b c
  change star (∑ i, ∑ j, (boundaryKernel ends d bulk c i * boundaryKernel ends d bulk b j) *
    ∏ v, F v (graphAssignment ends d v.val i) (graphAssignment ends d v.val j)) = _
  rw [star_sum]
  simp_rw [star_sum, star_mul, star_prod, star_boundaryKernel]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp_rw [hF]
  exact mul_comm _ _

/-- Each genuinely centered local component remains Hermitian. -/
theorem localComponent_star (ends : E → V × V) (d : E → ℕ) (bulk selected : V → Bool)
    (x : (v : V) → LocalIndex ends d v → Bool → ℝ)
    (v : {v : V // bulk v = true}) (i j : LocalIndex ends d v.val) :
    star (localComponent ends d bulk selected x v j i) = localComponent ends d bulk selected x v i j := by
  unfold localComponent centeredDouble gaussianDouble delta
  by_cases hij : i = j
  · subst j
    split_ifs <;> simp [star_sub, star_mul, mul_comm]
  · have hji : j ≠ i := Ne.symm hij
    split_ifs <;> simp_all [star_sub, star_mul, mul_comm]

/-- The true cut Gram component is Hermitian, so its even trace moments
are the positive spectral moments used by the operator tail argument. -/
theorem component_isHermitian (ends : E → V × V) (d : E → ℕ) (bulk selected : V → Bool)
    (cut : Terminal bulk → Bool) (x : (v : V) → LocalIndex ends d v → Bool → ℝ) :
    (component ends d bulk selected cut x).IsHermitian := by
  unfold component cutMatrix
  apply partialTrace_isHermitian
  apply openDouble_isHermitian
  exact localComponent_star ends d bulk selected x

/-- The actual output-by-input half-network amplitude matrix. -/
def cutMap (ends : E → V × V) (d : E → ℕ) (bulk : V → Bool) (cut : Terminal bulk → Bool)
    (x : (v : V) → LocalIndex ends d v → Bool → ℝ) :
    Matrix (Output cut (fun v => LocalIndex ends d v.val))
      (Input cut (fun v => LocalIndex ends d v.val)) ℂ :=
  fun o i => openAmplitude ends d bulk x (assemble cut i o)

/-- The retained cut boundary matrix is exactly the transpose of the
physical half-network right Gram, accounting for the ket/bra convention. -/
theorem raw_cutMatrix_transpose_eq_rightGram (ends : E → V × V) (d : E → ℕ)
    (bulk : V → Bool) (cut : Terminal bulk → Bool)
    (x : (v : V) → LocalIndex ends d v → Bool → ℝ) :
    Matrix.transpose (cutMatrix ends d bulk cut
      (fun v i j => tensorEntry x v.val i * star (tensorEntry x v.val j))) =
      Matrix.conjTranspose (cutMap ends d bulk cut x) * cutMap ends d bulk cut x := by
  ext i j
  change (∑ o, openDouble ends d bulk
    (fun v i j => tensorEntry x v.val i * star (tensorEntry x v.val j))
      (assemble cut j o) (assemble cut i o)) =
    ∑ o, star (cutMap ends d bulk cut x o i) * cutMap ends d bulk cut x o j
  apply Finset.sum_congr rfl
  intro o _
  rw [openDouble_raw]
  exact mul_comm _ _

#print axioms openDouble_isHermitian
#print axioms localComponent_star
#print axioms component_isHermitian
#print axioms raw_cutMatrix_transpose_eq_rightGram
end
end ReflectedEntropy.CutGramHermitian
