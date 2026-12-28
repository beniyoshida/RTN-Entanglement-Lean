import NetworkPolynomialRectangular
import NetworkPolynomialIntegrable
import PurificationFamilyApprox

/-! # Concrete polynomials for purification of a polynomial cut matrix -/
namespace ReflectedEntropy.PolynomialCutPurification
noncomputable section
open Matrix MvPolynomial GaussianStein NetworkPolynomialParts NetworkPolynomial NetworkPolynomialWitness
open NetworkPolynomialPurification NetworkPolynomialRectangular
open PurificationFamilyApprox
open scoped BigOperators Matrix.L2OpNorm ComplexOrder

variable {V : Type*} [Fintype V] {J : V → Type*} [∀ v, Fintype (J v)]
    {A K : Type*} [Fintype A] [Fintype K] [DecidableEq A]

def gram (T : Matrix A K (Poly J)) : Matrix A A (Poly J) :=
  fun r s => ∑ k, T r k * conjugate (T s k)

omit [Fintype A] [DecidableEq A] in
theorem eval_gram (T : Matrix A K (Poly J)) (x : ScalarIndex J → ℝ) :
    (gram T).map (fun p => evalReal p x) =
      (T.map (fun p => evalReal p x)) * (T.map (fun p => evalReal p x))ᴴ := by
  ext r s
  simp only [gram, Matrix.map_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    evalReal, map_sum, map_mul]
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  exact eval_conjugate (T s k) x

omit [Fintype A] [DecidableEq A] in
theorem gram_totalDegree (T : Matrix A K (Poly J)) (d : ℕ)
    (hT : ∀ r k, (T r k).totalDegree ≤ d) (r s : A) :
    (gram T r s).totalDegree ≤ 2 * d := by
  apply totalDegree_finsetSum_le
  intro k _
  apply (totalDegree_mul _ _).trans
  have h := Nat.add_le_add (hT r k) ((conjugate_totalDegree_le _).trans (hT s k))
  simpa only [two_mul] using h

variable {P Q : Type*} [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q]

def approximation (a : ℝ) (D : ℕ) (T : Matrix (P × Q) K (Poly J)) :
    Matrix (P × P) (Q × Q) (Poly J) :=
  fun r s => C (((Real.sqrt (Fintype.card K))⁻¹ : ℂ)) *
    realignPolynomial (applyPolynomial (PurificationTaylor.scalarPolynomial a D) (gram T)) r s

theorem eval_approximation (a : ℝ) (D : ℕ) (T : Matrix (P × Q) K (Poly J))
    (x : ScalarIndex J → ℝ) :
    (approximation a D T).map (fun p => evalReal p x) =
      realignedPolynomial (I := Unit) (P := fun _ => P) (Q := fun _ => Q) (K := fun _ => K)
        a D () (T.map (fun p => evalReal p x)) := by
  have hpoly := eval_applyPolynomial (PurificationTaylor.scalarPolynomial a D) (gram T) x
  rw [eval_gram] at hpoly
  have hcfc := cfc_polynomial (PurificationTaylor.scalarPolynomial a D)
    ((T.map (fun p => evalReal p x)) * (T.map (fun p => evalReal p x))ᴴ)
    (Matrix.posSemidef_self_mul_conjTranspose (T.map (fun p => evalReal p x))).isHermitian
  rw [← hcfc] at hpoly
  ext r s
  simp only [approximation, Matrix.map_apply, evalReal, map_mul, eval_C,
    realignedPolynomial, Realignment.realign, Matrix.smul_apply, smul_eq_mul]
  exact congrArg (fun z : ℂ => (((Real.sqrt (Fintype.card K))⁻¹ : ℂ)) * z)
    (congrArg (fun M : Matrix (P × Q) (P × Q) ℂ => M (r.1, s.1) (r.2, s.2)) hpoly)

theorem approximation_totalDegree (a : ℝ) (D : ℕ) (T : Matrix (P × Q) K (Poly J))
    (d : ℕ) (hT : ∀ r k, (T r k).totalDegree ≤ d) (r : P × P) (s : Q × Q) :
    (approximation a D T r s).totalDegree ≤ (D + 1) * (2 * d) := by
  unfold approximation
  apply (totalDegree_mul _ _).trans
  simp only [totalDegree_C, zero_add]
  apply (applyPolynomial_totalDegree _ _ _ (gram_totalDegree T d hT) _ _).trans
  exact Nat.mul_le_mul_right _ (PurificationTaylor.scalarPolynomial_degree a D)

#print axioms eval_gram
#print axioms gram_totalDegree
#print axioms eval_approximation
#print axioms approximation_totalDegree
end
end ReflectedEntropy.PolynomialCutPurification
