import SchattenEnsembleInterpolation
import MatrixEntropyAssembly

/-! # Finite component sums of actual Gaussian polynomial matrices -/
namespace ReflectedEntropy.SchattenFiniteSum
noncomputable section
open Matrix MeasureTheory MvPolynomial SchattenInequalities SchattenTriangle SingularValueMoments
open GaussianStein GaussianMoments NetworkPolynomial NetworkPolynomialParts
open SchattenEnsembleInterpolation
open scoped BigOperators
variable {A B H : Type*} [Fintype A] [Fintype B] [DecidableEq A]

theorem schatten_sum_le (s : Finset H) (M : H → Matrix A B ℂ) (p : ℝ) (hp : 1 < p) :
    schatten (∑ h ∈ s, M h) p ≤ ∑ h ∈ s, schatten (M h) p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, MatrixEntropyAssembly.schatten_zero p (by linarith), le_refl]
  | @insert h s hh ih =>
    rw [Finset.sum_insert hh, Finset.sum_insert hh]
    exact (schatten_add_le _ _ p hp).trans (add_le_add_left ih _)

theorem singularMoment_sum_le (s : Finset H) (M : H → Matrix A B ℂ) (p : ℝ) (hp : 1 < p) :
    singularMoment (∑ h ∈ s, M h) p ≤
      (s.card : ℝ) ^ (p - 1) * ∑ h ∈ s, singularMoment (M h) p := by
  rw [← schatten_pow _ p (by linarith)]
  calc
    _ ≤ (∑ h ∈ s, schatten (M h) p) ^ p :=
      Real.rpow_le_rpow (schatten_nonneg _ _) (schatten_sum_le s M p hp) (by linarith)
    _ ≤ (s.card : ℝ) ^ (p - 1) * ∑ h ∈ s, (schatten (M h) p) ^ p :=
      Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (s := s)
        (f := fun h => schatten (M h) p) hp.le
        (fun h _ => schatten_nonneg (M h) p)
    _ = _ := by simp only [schatten_pow _ p (by linarith : 0 < p)]

variable {V : Type*} [Fintype V] {J : V → Type*} [∀ v, Fintype (J v)]

 theorem polynomial_sum_integral_le (s : Finset H) (M : H → Matrix A B (Poly J))
    (p : ℝ) (hp : 1 < p) :
    (∫ x : ScalarIndex J → ℝ,
      singularMoment ((∑ h ∈ s, M h).map (fun r => evalReal r x)) p
        ∂productGaussian (ScalarIndex J)) ≤
      (s.card : ℝ) ^ (p - 1) * ∑ h ∈ s,
        (∫ x : ScalarIndex J → ℝ,
          singularMoment ((M h).map (fun r => evalReal r x)) p
            ∂productGaussian (ScalarIndex J)) := by
  have heval (x : ScalarIndex J → ℝ) :
      (∑ h ∈ s, M h).map (fun r => evalReal r x) =
        ∑ h ∈ s, (M h).map (fun r => evalReal r x) := by
    ext r t
    simp only [Matrix.map_apply, Matrix.sum_apply, evalReal, map_sum]
  calc
    _ ≤ ∫ x : ScalarIndex J → ℝ,
        (s.card : ℝ) ^ (p - 1) * ∑ h ∈ s,
          singularMoment ((M h).map (fun r => evalReal r x)) p
            ∂productGaussian (ScalarIndex J) := by
      apply integral_mono (polynomial_singularMoment_integrable _ p hp)
        ((integrable_finset_sum s (fun h _ => polynomial_singularMoment_integrable (M h) p hp)).const_mul _)
      intro x
      dsimp only
      rw [heval]
      exact singularMoment_sum_le s _ p hp
    _ = _ := by
      rw [integral_const_mul, integral_finset_sum s
        (fun h _ => polynomial_singularMoment_integrable (M h) p hp)]

 theorem polynomial_sum_power_bound (s : Finset H) (M : H → Matrix A B (Poly J))
    (p χ F : ℝ) (hp : 1 < p) (hχ : 1 ≤ χ) (K exponent : H → ℝ)
    (hK : ∀ h ∈ s, 0 ≤ K h) (hF : ∀ h ∈ s, F ≤ exponent h)
    (hbound : ∀ h ∈ s,
      (∫ x : ScalarIndex J → ℝ, singularMoment ((M h).map (fun r => evalReal r x)) p
        ∂productGaussian (ScalarIndex J)) ≤ K h * χ ^ (-exponent h)) :
    (∫ x : ScalarIndex J → ℝ,
      singularMoment ((∑ h ∈ s, M h).map (fun r => evalReal r x)) p
        ∂productGaussian (ScalarIndex J)) ≤
      ((s.card : ℝ) ^ (p - 1) * ∑ h ∈ s, K h) * χ ^ (-F) := by
  calc
    _ ≤ (s.card : ℝ) ^ (p - 1) * ∑ h ∈ s,
        (∫ x : ScalarIndex J → ℝ,
          singularMoment ((M h).map (fun r => evalReal r x)) p
            ∂productGaussian (ScalarIndex J)) := polynomial_sum_integral_le s M p hp
    _ ≤ (s.card : ℝ) ^ (p - 1) * ∑ h ∈ s, K h * χ ^ (-F) := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      apply Finset.sum_le_sum
      intro h hh
      exact (hbound h hh).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hχ (neg_le_neg (hF h hh)))
          (hK h hh))
    _ = _ := by rw [← Finset.sum_mul, mul_assoc]

#print axioms schatten_sum_le
#print axioms singularMoment_sum_le
#print axioms polynomial_sum_integral_le
#print axioms polynomial_sum_power_bound
end
end ReflectedEntropy.SchattenFiniteSum
