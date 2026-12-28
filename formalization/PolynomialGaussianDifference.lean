import PolynomialDifference
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic.Ring

/-!
# Actual mixed cubes of finite coordinate polynomials

The cube is evaluated on an arbitrary basepoint plus the selected direction
vectors. Monomials of lower total degree are annihilated, with the degree
bound obtained from the actual polynomial support.
-/

namespace ReflectedEntropy.PolynomialGaussianDifference

open MvPolynomial
open PolynomialDifference
open scoped BigOperators

noncomputable section

variable {ι D R : Type*} [Fintype ι] [Fintype D]
    [DecidableEq ι] [DecidableEq D] [CommRing R]

def cube (p : MvPolynomial ι R) (x : ι → R) (y : D → ι → R) : R :=
  ∑ T ∈ (Finset.univ : Finset D).powerset,
    (-1 : R) ^ T.card * MvPolynomial.eval (fun i => x i + ∑ j ∈ Finset.univ \ T, y j i) p

omit [Fintype ι] [DecidableEq ι] in
theorem cube_add (p q : MvPolynomial ι R) (x : ι → R) (y : D → ι → R) :
    cube (p + q) x y = cube p x y + cube q x y := by
  simp only [cube, map_add, mul_add, Finset.sum_add_distrib]

omit [Fintype ι] [DecidableEq ι] in
theorem cube_sum {K : Type*} (S : Finset K) (p : K → MvPolynomial ι R)
    (x : ι → R) (y : D → ι → R) :
    cube (∑ k ∈ S, p k) x y = ∑ k ∈ S, cube (p k) x y := by
  classical
  simp only [cube, map_sum, Finset.mul_sum]
  exact Finset.sum_comm

omit [DecidableEq ι] in
theorem cube_monomial (d : ι →₀ ℕ) (c : R) (x : ι → R) (y : D → ι → R) :
    cube (MvPolynomial.monomial d c) x y = c *
      ∑ T ∈ (Finset.univ : Finset D).powerset,
        (-1 : R) ^ T.card *
          ∏ k : (i : ι) × Fin (d i),
            (x k.1 + ∑ j ∈ Finset.univ \ T, y j k.1) := by
  simp only [cube, MvPolynomial.eval_monomial, Finsupp.prod_pow,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro T _
  rw [Fintype.prod_sigma]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

theorem cube_monomial_eq_zero_of_degree_lt (d : ι →₀ ℕ) (c : R)
    (x : ι → R) (y : D → ι → R) (hd : (∑ i, d i) < Fintype.card D) :
    cube (MvPolynomial.monomial d c) x y = 0 := by
  rw [cube_monomial]
  have hcard : Fintype.card ((i : ι) × Fin (d i)) < Fintype.card D := by
    simpa only [Fintype.card_sigma, Fintype.card_fin] using hd
  rw [alternating_cube_product_eq_zero_of_card_lt
    (fun k : (i : ι) × Fin (d i) => x k.1)
    (fun k j => y j k.1) hcard, mul_zero]

/-- Mixed differences annihilate every actual polynomial whose total
degree is smaller than the number of directions. -/
theorem cube_eq_zero_of_totalDegree_lt (p : MvPolynomial ι R)
    (x : ι → R) (y : D → ι → R) (hp : p.totalDegree < Fintype.card D) :
    cube p x y = 0 := by
  conv_lhs => rw [p.as_sum]
  rw [cube_sum]
  apply Finset.sum_eq_zero
  intro d hd
  apply cube_monomial_eq_zero_of_degree_lt
  have h := MvPolynomial.le_totalDegree hd
  rw [Finsupp.sum_fintype] at h
  · exact h.trans_lt hp
  · intro i
    rfl

theorem cube_monomial_eq_equiv_sum (d : ι →₀ ℕ) (c : R)
    (x : ι → R) (y : D → ι → R) (hd : (∑ i, d i) = Fintype.card D) :
    cube (MvPolynomial.monomial d c) x y =
      c * ∑ e : ((i : ι) × Fin (d i)) ≃ D, ∏ k, y (e k) k.1 := by
  rw [cube_monomial]
  have hcard : Fintype.card ((i : ι) × Fin (d i)) = Fintype.card D := by
    simpa only [Fintype.card_sigma, Fintype.card_fin] using hd
  rw [alternating_cube_product_eq_equiv_sum
    (fun k : (i : ι) × Fin (d i) => x k.1) (fun k j => y j k.1) hcard]

/-- Only the actual top-degree monomials survive. Their remaining cube
values are explicitly linear in each independent direction block. -/
theorem cube_eq_top_equiv_sum (p : MvPolynomial ι R)
    (x : ι → R) (y : D → ι → R) (hp : p.totalDegree ≤ Fintype.card D) :
    cube p x y =
      ∑ d ∈ p.support.filter (fun d => (∑ i, d i) = Fintype.card D),
        p.coeff d * ∑ e : ((i : ι) × Fin (d i)) ≃ D, ∏ k, y (e k) k.1 := by
  conv_lhs => rw [p.as_sum]
  rw [cube_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d hd
  have hdegree : (∑ i, d i) ≤ Fintype.card D := by
    have h := MvPolynomial.le_totalDegree hd
    rw [Finsupp.sum_fintype] at h
    · exact h.trans hp
    · intro i
      rfl
  by_cases htop : (∑ i, d i) = Fintype.card D
  · rw [if_pos htop, cube_monomial_eq_equiv_sum d _ x y htop]
  · rw [if_neg htop, cube_monomial_eq_zero_of_degree_lt d _ x y
      (lt_of_le_of_ne hdegree htop)]

theorem cube_independent_basepoint (p : MvPolynomial ι R)
    (x x' : ι → R) (y : D → ι → R) (hp : p.totalDegree ≤ Fintype.card D) :
    cube p x y = cube p x' y := by
  rw [cube_eq_top_equiv_sum p x y hp, cube_eq_top_equiv_sum p x' y hp]

def multilinearCoefficient (p : MvPolynomial ι R) (w : D → ι) : R :=
  ∑ d ∈ p.support.filter (fun d => (∑ i, d i) = Fintype.card D), p.coeff d *
    ∑ e : ((i : ι) × Fin (d i)) ≃ D, if (fun j => (e.symm j).1) = w then 1 else 0

/-- An explicit coefficient representation in the independent direction
blocks, derived from actual polynomial evaluation and degree. -/
theorem cube_eq_multilinear (p : MvPolynomial ι R)
    (x : ι → R) (y : D → ι → R) (hp : p.totalDegree ≤ Fintype.card D) :
    cube p x y = ∑ w : D → ι, multilinearCoefficient p w * ∏ j, y j (w j) := by
  rw [cube_eq_top_equiv_sum p x y hp]
  simp only [multilinearCoefficient, Finset.sum_mul, Finset.mul_sum,
    ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  have heprod : (∏ k, y (e k) k.1) = ∏ j, y j (e.symm j).1 := by
    exact (Fintype.prod_equiv e (fun k => y (e k) k.1)
      (fun j => y j (e.symm j).1) (fun k => by simp))
  rw [heprod]
  simp only [mul_ite, mul_one, mul_zero]
  simp

#print axioms cube_add
#print axioms cube_sum
#print axioms cube_monomial
#print axioms cube_monomial_eq_zero_of_degree_lt
#print axioms cube_eq_zero_of_totalDegree_lt
#print axioms cube_monomial_eq_equiv_sum
#print axioms cube_eq_top_equiv_sum
#print axioms cube_independent_basepoint
#print axioms cube_eq_multilinear

end
end ReflectedEntropy.PolynomialGaussianDifference
