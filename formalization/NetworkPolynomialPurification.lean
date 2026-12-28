import NetworkPolynomialWitness
import MatrixPurificationApprox
import NetworkPolynomialNonzero

/-! # Arbitrary purification-polynomial matrix witnesses

No special binomial formula is assumed: every real coefficient polynomial
has a concrete real Gaussian coordinate polynomial for its network pairing.
-/

namespace ReflectedEntropy.NetworkPolynomialPurification
noncomputable section
open MeasureTheory MvPolynomial GaussianStein GaussianHermiteTensor
open NetworkPolynomialParts NetworkPolynomial NetworkPolynomialWitness NetworkReplicaMatrix NetworkPolynomialNonzero
open scoped BigOperators Matrix.L2OpNorm
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000

variable {V : Type*} [Fintype V] {J : V → Type*} [∀ v, Fintype (J v)]
variable {B : Type*} [Fintype B] [DecidableEq B]
local instance : CStarAlgebra (Matrix B B ℂ) := {}

/-- Entrywise finite coefficient formula, using genuine matrix powers. -/
def applyPolynomial (a : Polynomial ℝ) (M : Matrix B B (Poly J)) : Matrix B B (Poly J) :=
  fun i j => ∑ k ∈ Finset.range (a.natDegree+1), C (a.coeff k : ℂ) * (M^k) i j

theorem eval_applyPolynomial (a : Polynomial ℝ) (M : Matrix B B (Poly J))
    (x : ScalarIndex J → ℝ) :
    (applyPolynomial a M).map (fun p => evalReal p x) =
      Polynomial.aeval (M.map (fun p => evalReal p x)) a := by
  rw [Polynomial.aeval_eq_sum_range]
  ext i j
  unfold applyPolynomial
  simp only [Matrix.map_apply, evalReal, map_sum, map_mul, eval_C,
    Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul]
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  exact congrArg (fun Q : Matrix B B ℂ => Q i j) (eval_matrix_power M x k)

theorem applyPolynomial_totalDegree (a : Polynomial ℝ) (M : Matrix B B (Poly J)) (d : ℕ)
    (hM : ∀ i j, (M i j).totalDegree ≤ d) (i j : B) :
    (applyPolynomial a M i j).totalDegree ≤ a.natDegree*d := by
  apply totalDegree_finsetSum_le
  intro k hk
  apply (totalDegree_mul _ _).trans
  simp only [totalDegree_C, zero_add]
  exact (matrix_power_totalDegree M d hM k i j).trans
    (Nat.mul_le_mul_right d (by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hk))

/-- Actual scalar witness pairing a polynomial purification with another Gram replica power. -/
def purificationWitness {I C : Type*} [Fintype I] [Fintype C]
    (a : Polynomial ℝ) (K L : B × C → I → ℂ)
    (localAssignment : (v : V) → I → J v) (m : ℕ) : MvPolynomial (ScalarIndex J) ℝ :=
  realTracePairing (applyPolynomial a (gramPolynomial K localAssignment))
    (gramPolynomial L localAssignment ^ m)

theorem eval_purificationWitness {I C : Type*} [Fintype I] [Fintype C]
    (a : Polynomial ℝ) (K L : B × C → I → ℂ)
    (localAssignment : (v : V) → I → J v) (m : ℕ)
    (x : (v : V) → J v → Bool → ℝ) :
    MvPolynomial.eval (flattenTensor x) (purificationWitness a K L localAssignment m) =
      (Matrix.trace (Polynomial.aeval (networkGramMatrix K localAssignment x) a *
        (networkGramMatrix L localAssignment x ^ m).conjTranspose)).re := by
  rw [purificationWitness, eval_realTracePairing, eval_applyPolynomial, eval_matrix_power]
  have hK : (gramPolynomial K localAssignment).map (fun p => evalReal p (flattenTensor x)) =
      networkGramMatrix K localAssignment x := by
    ext b b'
    exact eval_gramPolynomial K localAssignment x b b'
  have hL : (gramPolynomial L localAssignment).map (fun p => evalReal p (flattenTensor x)) =
      networkGramMatrix L localAssignment x := by
    ext b b'
    exact eval_gramPolynomial L localAssignment x b b'
  rw [hK, hL]

theorem purificationWitness_totalDegree {I C : Type*} [Fintype I] [Fintype C]
    (a : Polynomial ℝ) (K L : B × C → I → ℂ)
    (localAssignment : (v : V) → I → J v) (m : ℕ) :
    (purificationWitness a K L localAssignment m).totalDegree ≤
      2*(a.natDegree+m)*Fintype.card V := by
  apply (realTracePairing_totalDegree _ _ (a.natDegree*(2*Fintype.card V)) (m*(2*Fintype.card V))
    (applyPolynomial_totalDegree a _ _ (gramPolynomial_totalDegree K localAssignment))
    (fun i j => matrix_power_totalDegree _ _ (gramPolynomial_totalDegree L localAssignment) m i j)).trans
  exact le_of_eq (by ring)

/-- On an actual Hermitian network Gram matrix this is exactly the continuous
functional calculus polynomial used by the purification approximation. -/
theorem eval_purificationWitness_cfc {I C : Type*} [Fintype I] [Fintype C]
    (a : Polynomial ℝ) (K L : B × C → I → ℂ)
    (localAssignment : (v : V) → I → J v) (m : ℕ)
    (x : (v : V) → J v → Bool → ℝ) :
    MvPolynomial.eval (flattenTensor x) (purificationWitness a K L localAssignment m) =
      (Matrix.trace (cfc a.eval (networkGramMatrix K localAssignment x) *
        (networkGramMatrix L localAssignment x ^ m).conjTranspose)).re := by
  have H : cfc a.eval (networkGramMatrix K localAssignment x) =
      Polynomial.aeval (networkGramMatrix K localAssignment x) a :=
    cfc_polynomial a _ (networkGramMatrix_isHermitian K localAssignment x).isSelfAdjoint
  rw [eval_purificationWitness, H]

#print axioms eval_applyPolynomial
#print axioms applyPolynomial_totalDegree
#print axioms eval_purificationWitness
#print axioms purificationWitness_totalDegree
#print axioms eval_purificationWitness_cfc

end
end ReflectedEntropy.NetworkPolynomialPurification
