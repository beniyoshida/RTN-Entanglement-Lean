import NetworkPolynomialPurification
import SchattenHolder
import Realignment

/-! # Actual rectangular polynomial witness and Schatten Hölder

Realignment is an explicit reindexing of a polynomial matrix. Pairing any
rectangular polynomial matrices constructs the real Gaussian witness and
discharges the actual Schatten Hölder inequality.
-/

namespace ReflectedEntropy.NetworkPolynomialRectangular
noncomputable section
open MeasureTheory MvPolynomial GaussianStein GaussianMoments
open NetworkPolynomialParts NetworkPolynomial NetworkPolynomialPurification
open SchattenInequalities SchattenHolder
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000

variable {V : Type*} [Fintype V] {J : V → Type*} [∀ v, Fintype (J v)]
variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

def rectangularWitness (M N : Matrix A B (Poly J)) : MvPolynomial (ScalarIndex J) ℝ :=
  realPart (∑ i, ∑ j, M i j * conjugate (N i j))

theorem eval_rectangularWitness (M N : Matrix A B (Poly J)) (x : ScalarIndex J → ℝ) :
    MvPolynomial.eval x (rectangularWitness M N) =
      (Matrix.trace ((M.map (fun p => evalReal p x)) *
        (N.map (fun p => evalReal p x)).conjTranspose)).re := by
  rw [rectangularWitness, eval_realPart]
  unfold evalReal Matrix.trace Matrix.diag
  simp only [map_sum, map_mul, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  exact eval_conjugate (N i j) x

theorem rectangularWitness_totalDegree (M N : Matrix A B (Poly J)) (d e : ℕ)
    (hM : ∀ i j, (M i j).totalDegree ≤ d) (hN : ∀ i j, (N i j).totalDegree ≤ e) :
    (rectangularWitness M N).totalDegree ≤ d+e := by
  apply (realPart_totalDegree_le _).trans
  apply totalDegree_finsetSum_le
  intro i _
  apply totalDegree_finsetSum_le
  intro j _
  exact (totalDegree_mul _ _).trans
    (Nat.add_le_add (hM i j) ((conjugate_totalDegree_le _).trans (hN i j)))

/-- Genuine matrix Hölder directly supplies the scalar-witness inequality. -/
theorem rectangularWitness_holder (M N : Matrix A B (Poly J)) (x : ScalarIndex J → ℝ)
    (p q : ℝ) (hpq : p.HolderConjugate q) :
    |MvPolynomial.eval x (rectangularWitness M N)| ≤
      schatten (M.map (fun r => evalReal r x)) p * schatten (N.map (fun r => evalReal r x)) q := by
  rw [eval_rectangularWitness]
  exact (Complex.abs_re_le_norm _).trans (trace_pairing_le_schatten _ _ p q hpq)

/-- Realignment of polynomial entries uses the same actual boundary indices. -/
def realignPolynomial (M : Matrix (A × B) (A × B) (Poly J)) :
    Matrix (A × A) (B × B) (Poly J) :=
  fun a b => M (a.1,b.1) (a.2,b.2)

theorem eval_realignPolynomial (M : Matrix (A × B) (A × B) (Poly J)) (x : ScalarIndex J → ℝ) :
    (realignPolynomial M).map (fun p => evalReal p x) =
      Realignment.realign (M.map (fun p => evalReal p x)) := rfl

theorem realignPolynomial_totalDegree (M : Matrix (A × B) (A × B) (Poly J)) (d : ℕ)
    (hM : ∀ i j, (M i j).totalDegree ≤ d) (a : A × A) (b : B × B) :
    (realignPolynomial M a b).totalDegree ≤ d := hM _ _

/-- The actual realigned purification pairing with any polynomial dual matrix. -/
def realignedPurificationWitness {I C : Type*} [Fintype I] [Fintype C]
    (a : Polynomial ℝ) (K : (A × B) × C → I → ℂ)
    (localAssignment : (v : V) → I → J v) (N : Matrix (A × A) (B × B) (Poly J)) :
    MvPolynomial (ScalarIndex J) ℝ :=
  rectangularWitness (realignPolynomial (applyPolynomial a (gramPolynomial K localAssignment))) N

theorem eval_realignedPurificationWitness {I C : Type*} [Fintype I] [Fintype C]
    (a : Polynomial ℝ) (K : (A × B) × C → I → ℂ)
    (localAssignment : (v : V) → I → J v) (N : Matrix (A × A) (B × B) (Poly J))
    (x : (v : V) → J v → Bool → ℝ) :
    MvPolynomial.eval (flattenTensor x) (realignedPurificationWitness a K localAssignment N) =
      (Matrix.trace (Realignment.realign (Polynomial.aeval
        (NetworkReplicaMatrix.networkGramMatrix K localAssignment x) a) *
          (N.map (fun p => evalReal p (flattenTensor x))).conjTranspose)).re := by
  rw [realignedPurificationWitness, eval_rectangularWitness, eval_realignPolynomial,
    eval_applyPolynomial]
  have H : (gramPolynomial K localAssignment).map (fun p => evalReal p (flattenTensor x)) =
      NetworkReplicaMatrix.networkGramMatrix K localAssignment x := by
    ext b b'
    exact eval_gramPolynomial K localAssignment x b b'
  rw [H]

theorem realignedPurificationWitness_totalDegree {I C : Type*} [Fintype I] [Fintype C]
    (a : Polynomial ℝ) (K : (A × B) × C → I → ℂ)
    (localAssignment : (v : V) → I → J v) (N : Matrix (A × A) (B × B) (Poly J))
    (e : ℕ) (hN : ∀ i j, (N i j).totalDegree ≤ e) :
    (realignedPurificationWitness a K localAssignment N).totalDegree ≤
      a.natDegree*(2*Fintype.card V)+e := by
  apply rectangularWitness_totalDegree _ _ _ e _ hN
  intro i j
  exact applyPolynomial_totalDegree a _ _ (gramPolynomial_totalDegree K localAssignment) _ _

#print axioms eval_rectangularWitness
#print axioms rectangularWitness_totalDegree
#print axioms rectangularWitness_holder
#print axioms eval_realignPolynomial
#print axioms realignPolynomial_totalDegree
#print axioms eval_realignedPurificationWitness
#print axioms realignedPurificationWitness_totalDegree

end
end ReflectedEntropy.NetworkPolynomialRectangular
