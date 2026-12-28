import NetworkPolynomial
import GaussianHermiteTensor

/-! # Matrix replica powers and the actual real scalar witness polynomial -/

namespace ReflectedEntropy.NetworkPolynomialWitness
noncomputable section
open MeasureTheory MvPolynomial GaussianStein GaussianMoments GaussianHermiteTensor
open NetworkPolynomialParts NetworkPolynomial NetworkReplicaMatrix TensorNetworkWick
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000

variable {V : Type*} [Fintype V] {J : V → Type*} [∀ v, Fintype (J v)]
variable {B : Type*} [Fintype B] [DecidableEq B]

/-- Actual matrix multiplication adds the polynomial entry degree bounds. -/
theorem matrix_mul_totalDegree (M N : Matrix B B (Poly J)) (d e : ℕ)
    (hM : ∀ i j, (M i j).totalDegree ≤ d) (hN : ∀ i j, (N i j).totalDegree ≤ e)
    (i j : B) : ((M*N) i j).totalDegree ≤ d+e := by
  rw [Matrix.mul_apply]
  apply totalDegree_finsetSum_le
  intro k _
  exact (totalDegree_mul _ _).trans (Nat.add_le_add (hM i k) (hN k j))

/-- Replica powers are genuine matrix powers, with degree linear in replica number. -/
theorem matrix_power_totalDegree (M : Matrix B B (Poly J)) (d : ℕ)
    (hM : ∀ i j, (M i j).totalDegree ≤ d) (n : ℕ) (i j : B) :
    ((M^n) i j).totalDegree ≤ n*d := by
  induction n generalizing i j with
  | zero => simp only [pow_zero, Matrix.one_apply]; split_ifs <;> simp
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact matrix_mul_totalDegree (M^n) M (n*d) d ih hM i j

/-- Evaluation is a homomorphism of the matrix algebras, including ordinary powers. -/
theorem eval_matrix_power (M : Matrix B B (Poly J)) (x : ScalarIndex J → ℝ) (n : ℕ) :
    (M^n).map (fun p => evalReal p x) = (M.map (fun p => evalReal p x))^n := by
  exact (MvPolynomial.eval (fun q => (x q : ℂ))).mapMatrix.map_pow M n

theorem eval_matrix_mul (M N : Matrix B B (Poly J)) (x : ScalarIndex J → ℝ) :
    (M*N).map (fun p => evalReal p x) =
      (M.map (fun p => evalReal p x))*(N.map (fun p => evalReal p x)) := by
  exact (MvPolynomial.eval (fun q => (x q : ℂ))).mapMatrix.map_mul M N

/-- Coefficient conjugation, rather than conjugating the real input variables. -/
def adjointPolynomial (M : Matrix B B (Poly J)) : Matrix B B (Poly J) :=
  fun i j => conjugate (M j i)

theorem eval_adjointPolynomial (M : Matrix B B (Poly J)) (x : ScalarIndex J → ℝ) :
    (adjointPolynomial M).map (fun p => evalReal p x) =
      (M.map (fun p => evalReal p x)).conjTranspose := by
  ext i j
  exact eval_conjugate (M j i) x

/-- The real matrix trace pairing is an explicit real polynomial. -/
def realTracePairing (M N : Matrix B B (Poly J)) : MvPolynomial (ScalarIndex J) ℝ :=
  realPart (Matrix.trace (M * adjointPolynomial N))

theorem eval_realTracePairing (M N : Matrix B B (Poly J)) (x : ScalarIndex J → ℝ) :
    MvPolynomial.eval x (realTracePairing M N) =
      (Matrix.trace (M.map (fun p => evalReal p x) *
        (N.map (fun p => evalReal p x)).conjTranspose)).re := by
  rw [realTracePairing, eval_realPart]
  have H : evalReal (Matrix.trace (M * adjointPolynomial N)) x =
      Matrix.trace ((M * adjointPolynomial N).map (fun p => evalReal p x)) := by
    unfold evalReal Matrix.trace Matrix.diag
    simp only [map_sum, Matrix.map_apply]
  rw [H, eval_matrix_mul, eval_adjointPolynomial]

theorem realTracePairing_totalDegree (M N : Matrix B B (Poly J)) (d e : ℕ)
    (hM : ∀ i j, (M i j).totalDegree ≤ d) (hN : ∀ i j, (N i j).totalDegree ≤ e) :
    (realTracePairing M N).totalDegree ≤ d+e := by
  apply (realPart_totalDegree_le _).trans
  unfold Matrix.trace Matrix.diag
  apply totalDegree_finsetSum_le
  intro i _
  exact matrix_mul_totalDegree M (adjointPolynomial N) d e hM
    (fun i j => (conjugate_totalDegree_le (N j i)).trans (hN j i)) i i

/-- Concrete scalar witness from two actual Gaussian network Gram replica powers. -/
def networkWitness {I C : Type*} [Fintype I] [Fintype C]
    (K L : B × C → I → ℂ) (localAssignment : (v : V) → I → J v) (n m : ℕ) :
    MvPolynomial (ScalarIndex J) ℝ :=
  realTracePairing (gramPolynomial K localAssignment ^ n) (gramPolynomial L localAssignment ^ m)

theorem eval_networkWitness {I C : Type*} [Fintype I] [Fintype C]
    (K L : B × C → I → ℂ) (localAssignment : (v : V) → I → J v) (n m : ℕ)
    (x : (v : V) → J v → Bool → ℝ) :
    MvPolynomial.eval (flattenTensor x) (networkWitness K L localAssignment n m) =
      (Matrix.trace (networkGramMatrix K localAssignment x ^ n *
        (networkGramMatrix L localAssignment x ^ m).conjTranspose)).re := by
  rw [networkWitness, eval_realTracePairing, eval_matrix_power, eval_matrix_power]
  have hK : (gramPolynomial K localAssignment).map (fun p => evalReal p (flattenTensor x)) =
      networkGramMatrix K localAssignment x := by
    ext b b'
    exact eval_gramPolynomial K localAssignment x b b'
  have hL : (gramPolynomial L localAssignment).map (fun p => evalReal p (flattenTensor x)) =
      networkGramMatrix L localAssignment x := by
    ext b b'
    exact eval_gramPolynomial L localAssignment x b b'
  rw [hK, hL]

/-- The Gaussian coordinate count can vary arbitrarily: the witness degree
is bounded solely by its replica count and the number of graph vertices. -/
theorem networkWitness_totalDegree {I C : Type*} [Fintype I] [Fintype C]
    (K L : B × C → I → ℂ) (localAssignment : (v : V) → I → J v) (n m : ℕ) :
    (networkWitness K L localAssignment n m).totalDegree ≤ 2*(n+m)*Fintype.card V := by
  apply (realTracePairing_totalDegree _ _ (n*(2*Fintype.card V)) (m*(2*Fintype.card V))
    (fun i j => matrix_power_totalDegree _ _ (gramPolynomial_totalDegree K localAssignment) n i j)
    (fun i j => matrix_power_totalDegree _ _ (gramPolynomial_totalDegree L localAssignment) m i j)).trans
  exact le_of_eq (by ring)

/-- Genuine Gaussian integrability of every natural power of the actual scalar witness. -/
theorem networkWitness_integrable_pow {I C : Type*} [Fintype I] [Fintype C]
    (K L : B × C → I → ℂ) (localAssignment : (v : V) → I → J v) (n m k : ℕ) :
    Integrable (fun x => (Matrix.trace (networkGramMatrix K localAssignment x ^ n *
      (networkGramMatrix L localAssignment x ^ m).conjTranspose)).re ^ k) (tensorEnsemble J) := by
  have hp := mvPolynomial_integrable (networkWitness K L localAssignment n m ^ k)
  have H := (flattenTensor_measurePreserving.integrable_comp hp.aestronglyMeasurable).mpr hp
  convert H using 1
  funext x
  simp only [Function.comp_def, map_pow, eval_networkWitness]

#print axioms matrix_mul_totalDegree
#print axioms matrix_power_totalDegree
#print axioms eval_matrix_power
#print axioms eval_matrix_mul
#print axioms eval_adjointPolynomial
#print axioms eval_realTracePairing
#print axioms realTracePairing_totalDegree
#print axioms eval_networkWitness
#print axioms networkWitness_totalDegree
#print axioms networkWitness_integrable_pow

end
end ReflectedEntropy.NetworkPolynomialWitness
