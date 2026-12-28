import GaussianPolynomialConditional
import MatrixBlockConditional

/-! # Actual Gaussian conditional averages as bounded-degree polynomials -/
namespace ReflectedEntropy.GaussianConditionalPolynomial
noncomputable section
open Matrix MeasureTheory MvPolynomial GaussianStein NetworkPolynomial
  GaussianBlockConditional GaussianPolynomialConditional MatrixBlockConditional
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
set_option linter.unusedSectionVars false
variable {V A B : Type*} [Fintype V] {ι : V → Type*} [∀ v, Fintype (ι v)]

def outsidePolynomial (S : Finset V) (d : ScalarIndex ι →₀ ℕ) : Poly ι :=
  ∏ q : ScalarIndex ι, if q.1 ∈ S then 1 else X q ^ d q

def averagedMonomial (S : Finset V) (d : ScalarIndex ι →₀ ℕ) : ℂ :=
  ∫ y, evalReal (monomial d (1 : ℂ))
    (flattenTensor (merge S (fun _ _ _ => 1) y))
      ∂TensorNetworkWick.tensorEnsemble (fun v : {v : V // v ∈ S} => ι v.val)

def conditionalPolynomial (S : Finset V) (p : Poly ι) : Poly ι :=
  ∑ d ∈ p.support, C (p.coeff d * averagedMonomial S d) * outsidePolynomial S d

theorem outsidePolynomial_totalDegree (S : Finset V) (d : ScalarIndex ι →₀ ℕ) :
    (outsidePolynomial S d).totalDegree ≤ d.sum (fun _ n => n) := by
  unfold outsidePolynomial
  apply (totalDegree_finset_prod _ _).trans
  calc
    _ ≤ ∑ q : ScalarIndex ι, d q := by
      apply Finset.sum_le_sum
      intro q _
      split_ifs
      · simp
      · simpa only [totalDegree_X, mul_one] using totalDegree_pow (X q : Poly ι) (d q)
    _ = _ := by rw [Finsupp.sum_fintype]; intro q; rfl

theorem monomial_merge_split (S : Finset V) (d : ScalarIndex ι →₀ ℕ) (c : ℂ)
    (x : TensorSample ι) (y : (v : {v : V // v ∈ S}) → ι v.val → Bool → ℝ) :
    evalReal (monomial d c) (flattenTensor (merge S x y)) =
      (c * evalReal (outsidePolynomial S d) (flattenTensor x)) *
        evalReal (monomial d (1 : ℂ)) (flattenTensor (merge S (fun _ _ _ => 1) y)) := by
  have ho : evalReal (outsidePolynomial S d) (flattenTensor x) =
      ∏ q : ScalarIndex ι, if q.1 ∈ S then 1 else (flattenTensor x q : ℂ)^d q := by
    unfold outsidePolynomial evalReal
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro q _
    split_ifs <;> simp
  rw [ho, evalReal_monomial, evalReal_monomial, one_mul, mul_assoc,
    ← Finset.prod_mul_distrib]
  apply congrArg (c * ·)
  apply Finset.prod_congr rfl
  intro q _
  by_cases hq : q.1 ∈ S <;> simp [flattenTensor, merge, hq]

theorem conditionalAverage_monomial (S : Finset V) (d : ScalarIndex ι →₀ ℕ)
    (c : ℂ) (x : TensorSample ι) :
    conditionalAverage S (fun y => evalReal (monomial d c) (flattenTensor y)) x =
      (c * averagedMonomial S d) * evalReal (outsidePolynomial S d) (flattenTensor x) := by
  unfold conditionalAverage
  have he := funext (monomial_merge_split S d c x)
  rw [he]
  rw [integral_const_mul]
  change (c * _) * averagedMonomial S d = _
  ring

theorem eval_conditionalPolynomial (S : Finset V) (p : Poly ι) (x : TensorSample ι) :
    evalReal (conditionalPolynomial S p) (flattenTensor x) =
      conditionalAverage S (fun y => evalReal p (flattenTensor y)) x := by
  have he (z : TensorSample ι) : evalReal p (flattenTensor z) =
      ∑ d ∈ p.support, evalReal (monomial d (p.coeff d)) (flattenTensor z) := by
    conv_lhs => rw [p.as_sum]
    simp only [evalReal, map_sum]
  have hi : conditionalAverage S (fun y => evalReal p (flattenTensor y)) x =
      ∑ d ∈ p.support, conditionalAverage S
        (fun y => evalReal (monomial d (p.coeff d)) (flattenTensor y)) x := by
    unfold conditionalAverage
    rw [funext (fun y => he (merge S x y)),
      integral_finset_sum _ (fun d _ => polynomial_merge_integrable S x (monomial d (p.coeff d)))]
  rw [hi]
  unfold conditionalPolynomial
  simp only [evalReal, map_sum, map_mul, eval_C]
  apply Finset.sum_congr rfl
  intro d _
  exact (conditionalAverage_monomial S d (p.coeff d) x).symm

theorem conditionalPolynomial_totalDegree (S : Finset V) (p : Poly ι) :
    (conditionalPolynomial S p).totalDegree ≤ p.totalDegree := by
  apply totalDegree_finsetSum_le
  intro d hd
  apply (totalDegree_mul _ _).trans
  simp only [totalDegree_C, zero_add]
  exact (outsidePolynomial_totalDegree S d).trans (le_totalDegree hd)

def centeredPolynomial (W U : Finset V) (p : Poly ι) : Poly ι :=
  ∑ S ∈ U.powerset, C ((-1 : ℂ)^S.card) * conditionalPolynomial ((W \ U) ∪ S) p

theorem eval_centeredPolynomial (W U : Finset V) (p : Poly ι) (x : TensorSample ι) :
    evalReal (centeredPolynomial W U p) (flattenTensor x) =
      centeredAverage W U (fun y => evalReal p (flattenTensor y)) x := by
  unfold centeredPolynomial centeredAverage
  simp only [evalReal, map_sum, map_mul, eval_C]
  apply Finset.sum_congr rfl
  intro S _
  exact congrArg (_ * ·) (eval_conditionalPolynomial _ p x)

theorem centeredPolynomial_totalDegree (W U : Finset V) (p : Poly ι) :
    (centeredPolynomial W U p).totalDegree ≤ p.totalDegree := by
  apply totalDegree_finsetSum_le
  intro S _
  apply (totalDegree_mul _ _).trans
  simp only [totalDegree_C, zero_add]
  exact conditionalPolynomial_totalDegree _ p

def centeredMatrixPolynomial (W U : Finset V) (M : Matrix A B (Poly ι)) :
    Matrix A B (Poly ι) := fun a b => centeredPolynomial W U (M a b)

theorem eval_centeredMatrixPolynomial (W U : Finset V) (M : Matrix A B (Poly ι))
    (x : TensorSample ι) :
    (centeredMatrixPolynomial W U M).map (fun p => evalReal p (flattenTensor x)) =
      centeredMatrix W U (fun y => M.map (fun p => evalReal p (flattenTensor y))) x := by
  ext a b
  exact eval_centeredPolynomial W U (M a b) x

theorem centeredMatrixPolynomial_totalDegree (W U : Finset V) (M : Matrix A B (Poly ι))
    (a : A) (b : B) :
    (centeredMatrixPolynomial W U M a b).totalDegree ≤ (M a b).totalDegree :=
  centeredPolynomial_totalDegree W U (M a b)

#print axioms outsidePolynomial_totalDegree
#print axioms monomial_merge_split
#print axioms conditionalAverage_monomial
#print axioms eval_conditionalPolynomial
#print axioms conditionalPolynomial_totalDegree
#print axioms eval_centeredPolynomial
#print axioms centeredPolynomial_totalDegree
#print axioms eval_centeredMatrixPolynomial
#print axioms centeredMatrixPolynomial_totalDegree
end
end ReflectedEntropy.GaussianConditionalPolynomial
