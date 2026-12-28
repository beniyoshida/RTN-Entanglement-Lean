import PolynomialCutPurification

/-! # Taylor polynomials of an actual effective Gram matrix

The Gram matrix is polynomial even when a chosen rectangular square-root
factor is only measurable. These identities identify their actual Taylor
approximation without treating that factor as a polynomial.
-/
namespace ReflectedEntropy.PolynomialGramPurification
noncomputable section
open Matrix MvPolynomial GaussianStein NetworkPolynomialParts NetworkPolynomial NetworkPolynomialWitness
open NetworkPolynomialPurification NetworkPolynomialRectangular
open PurificationFamilyApprox
open scoped BigOperators Matrix.L2OpNorm ComplexOrder

variable {V : Type*} [Fintype V] {J : V → Type*} [∀ v, Fintype (J v)]
    {A K : Type*} [Fintype A] [Fintype K] [DecidableEq A]

variable {P Q : Type*} [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q]

def approximation (a : ℝ) (D : ℕ) (R : Matrix (P × Q) (P × Q) (Poly J)) :
    Matrix (P × P) (Q × Q) (Poly J) :=
  fun r s => C (((Real.sqrt (Fintype.card K))⁻¹ : ℂ)) *
    realignPolynomial (applyPolynomial (PurificationTaylor.scalarPolynomial a D) R) r s

theorem eval_approximation (a : ℝ) (D : ℕ)
    (R : Matrix (P × Q) (P × Q) (Poly J))
    (T : Matrix (P × Q) K ℂ) (x : ScalarIndex J → ℝ)
    (hR : R.map (fun p => evalReal p x) = T * Tᴴ) :
    (approximation (K := K) a D R).map (fun p => evalReal p x) =
      realignedPolynomial (I := Unit) (P := fun _ => P) (Q := fun _ => Q) (K := fun _ => K)
        a D () T := by
  have hpoly := eval_applyPolynomial (PurificationTaylor.scalarPolynomial a D) R x
  rw [hR] at hpoly
  have hcfc := cfc_polynomial (PurificationTaylor.scalarPolynomial a D) (T * Tᴴ)
    (Matrix.posSemidef_self_mul_conjTranspose T).isHermitian
  rw [← hcfc] at hpoly
  ext r s
  simp only [approximation, Matrix.map_apply, evalReal, map_mul, eval_C,
    realignedPolynomial, Realignment.realign, Matrix.smul_apply, smul_eq_mul]
  exact congrArg (fun z : ℂ => (((Real.sqrt (Fintype.card K))⁻¹ : ℂ)) * z)
    (congrArg (fun M : Matrix (P × Q) (P × Q) ℂ => M (r.1, s.1) (r.2, s.2)) hpoly)

theorem approximation_totalDegree (a : ℝ) (D : ℕ) (R : Matrix (P × Q) (P × Q) (Poly J))
    (d : ℕ) (hR : ∀ r s, (R r s).totalDegree ≤ d) (r : P × P) (s : Q × Q) :
    (approximation (K := K) a D R r s).totalDegree ≤ (D + 1) * d := by
  unfold approximation
  apply (totalDegree_mul _ _).trans
  simp only [totalDegree_C, zero_add]
  apply (applyPolynomial_totalDegree _ _ _ hR _ _).trans
  exact Nat.mul_le_mul_right _ (PurificationTaylor.scalarPolynomial_degree a D)

#print axioms eval_approximation
#print axioms approximation_totalDegree
end
end ReflectedEntropy.PolynomialGramPurification
