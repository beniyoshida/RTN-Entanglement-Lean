import GaussianPSD
import GaussianDifferenceCube

/-!
# Genuine Gaussian anti-concentration for set-multilinear polynomials

Coefficients describe arbitrary finite tensors, with one independent Gaussian
coordinate block per tensor factor. The degree induction contracts the first
block and uses the proved rectangular Gaussian norm bound for its coefficient
norm. Constants and exponents depend on degree alone.
-/

namespace ReflectedEntropy.GaussianMultilinearSmallBall
noncomputable section
open MeasureTheory ProbabilityTheory GaussianMoments GaussianAffineSmallBall GaussianPSD
open GaussianDifferenceCube
open scoped BigOperators
set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def monomial : (d : ℕ) → ProductSpace ι d → ProductSpace (ι → ℝ) d → ℝ
  | 0, _, _ => 1
  | d + 1, I, x => x.1 I.1 * monomial d I.2 x.2

def tensorEval (d : ℕ) (c : ProductSpace ι d → ℝ)
    (x : ProductSpace (ι → ℝ) d) : ℝ := ∑ I, c I * monomial d I x

def coefficientSq (d : ℕ) (c : ProductSpace ι d → ℝ) : ℝ := ∑ I, c I ^ 2

def contract (d : ℕ) (c : ProductSpace ι (d + 1) → ℝ) (z : ι → ℝ)
    (I : ProductSpace ι d) : ℝ := ∑ i, c (i, I) * z i

def coefficientMatrix (d : ℕ) (c : ProductSpace ι (d + 1) → ℝ) :
    Matrix (ProductSpace ι d) ι ℝ := fun I i => c (i, I)

theorem monomial_measurable (d : ℕ) (I : ProductSpace ι d) :
    Measurable (monomial d I) := by
  induction d with
  | zero => exact measurable_const
  | succ d ih =>
    exact ((measurable_pi_apply I.1).comp measurable_fst).mul
      ((ih I.2).comp measurable_snd)

theorem tensorEval_measurable (d : ℕ) (c : ProductSpace ι d → ℝ) :
    Measurable (tensorEval d c) :=
  Finset.measurable_sum _ (fun I _ => measurable_const.mul (monomial_measurable d I))

theorem coefficientSq_nonneg (d : ℕ) (c : ProductSpace ι d → ℝ) :
    0 ≤ coefficientSq d c := Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem tensorEval_contract (d : ℕ) (c : ProductSpace ι (d + 1) → ℝ)
    (z : ι → ℝ) (x : ProductSpace (ι → ℝ) d) :
    tensorEval (d + 1) c (z, x) = tensorEval d (contract d c z) x := by
  unfold tensorEval contract
  change (∑ I : ι × ProductSpace ι d, c I * (z I.1 * monomial d I.2 x)) = _
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp_rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro I _
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem contractSq_eq_matrixImageSq (d : ℕ) (c : ProductSpace ι (d + 1) → ℝ)
    (z : ι → ℝ) :
    coefficientSq d (contract d c z) = matrixImageSq (coefficientMatrix d c) z := rfl

theorem coefficientMatrix_frobeniusSq (d : ℕ) (c : ProductSpace ι (d + 1) → ℝ) :
    frobeniusSq (coefficientMatrix d c) = coefficientSq (d + 1) c := by
  unfold frobeniusSq coefficientMatrix coefficientSq
  change (∑ I, ∑ i, c (i, I) ^ 2) = ∑ I : ι × ProductSpace ι d, c I ^ 2
  rw [Fintype.sum_prod_type, Finset.sum_comm]

/-- The actual lower tail of the random coefficient norm used in the degree
induction. Its mean is the full tensor coefficient norm. -/
theorem contractSq_smallBall (d : ℕ) (c : ProductSpace ι (d + 1) → ℝ)
    (hc : 0 < coefficientSq (d + 1) c) (ε : ℝ) (hε : 0 < ε) :
    (productGaussian ι).real {z | coefficientSq d (contract d c z) ≤
      ε * coefficientSq (d + 1) c} ≤ Real.exp 1 * Real.sqrt ε := by
  simp_rw [contractSq_eq_matrixImageSq, ← coefficientMatrix_frobeniusSq]
  exact gaussian_matrix_image_smallBall _ (by rwa [coefficientMatrix_frobeniusSq]) ε hε

def bound : ℕ → ℝ → ℝ
  | 0, ε => affineSmallBallConstant * ε
  | d + 1, ε => bound d (Real.sqrt ε) + Real.exp 1 * Real.sqrt ε

theorem bound_nonneg (d : ℕ) {ε : ℝ} (hε : 0 ≤ ε) : 0 ≤ bound d ε := by
  induction d generalizing ε with
  | zero =>
    exact mul_nonneg (le_trans (by norm_num) affineSmallBallConstant_ge_four) hε
  | succ d ih => exact add_nonneg (ih (Real.sqrt_nonneg _)) (by positivity)

theorem bound_mono (d : ℕ) : MonotoneOn (bound d) (Set.Ici 0) := by
  induction d with
  | zero =>
    intro x hx y hy hxy
    exact mul_le_mul_of_nonneg_left hxy
      (le_trans (by norm_num) affineSmallBallConstant_ge_four)
  | succ d ih =>
    intro x hx y hy hxy
    exact add_le_add (ih (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hxy))
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hxy) (Real.exp_pos _).le)

/-- Bounded conditional probabilities can be split into a good uniform bound
and the actual probability of an exceptional first coordinate. -/
theorem product_probability_split {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {S : Set (α × β)} (hS : MeasurableSet S) {B : Set α} (hB : MeasurableSet B)
    (K : ℝ) (hK : 0 ≤ K)
    (hgood : ∀ z ∉ B, ν.real {x | (z, x) ∈ S} ≤ K) :
    (μ.prod ν).real S ≤ K + μ.real B := by
  have hi : Integrable (S.indicator (fun _ => (1 : ℝ))) (μ.prod ν) :=
    (integrable_const _).indicator hS
  have hinner (z : α) : (∫ x, S.indicator (fun _ => (1 : ℝ)) (z, x) ∂ν) =
      ν.real {x | (z, x) ∈ S} := by
    change (∫ x, ({x | (z, x) ∈ S}).indicator (fun _ => (1 : ℝ)) x ∂ν) = _
    have hs : MeasurableSet {x | (z, x) ∈ S} :=
      hS.preimage (measurable_const.prodMk measurable_id)
    simpa only [smul_eq_mul, mul_one] using integral_indicator_const (μ := ν) (1 : ℝ) hs
  calc
    _ = ∫ z, ν.real {x | (z, x) ∈ S} ∂μ := by
      have hout : (∫ w, S.indicator (fun _ => (1 : ℝ)) w ∂μ.prod ν) = (μ.prod ν).real S := by
        simpa only [smul_eq_mul, mul_one] using integral_indicator_const (μ := μ.prod ν) (1 : ℝ) hS
      rw [← hout, integral_prod _ hi]
      simp only [hinner]
    _ ≤ ∫ z, (K + B.indicator (fun _ => (1 : ℝ)) z) ∂μ := by
      apply integral_mono
      · simpa only [hinner] using hi.integral_prod_left
      · exact (integrable_const _).add ((integrable_const _).indicator hB)
      · intro z
        dsimp only
        by_cases hz : z ∈ B
        · rw [Set.indicator_of_mem hz]
          exact (measureReal_le_one (μ := ν)).trans (by linarith)
        · rw [Set.indicator_of_not_mem hz, add_zero]
          exact hgood z hz
    _ = _ := by
      rw [integral_add (integrable_const _) ((integrable_const _).indicator hB),
        integral_indicator_const (1 : ℝ) hB]
      simp

theorem tensorEval_one (c : ProductSpace ι 1 → ℝ) (z : ι → ℝ) (u : PUnit) :
    tensorEval 1 c (z, u) = linearForm (fun i => c (i, PUnit.unit)) z := by
  simp [tensorEval, ProductSpace, monomial, Fintype.sum_prod_type, linearForm]

theorem coefficientSq_one (c : ProductSpace ι 1 → ℝ) :
    coefficientSq 1 c = (coefficientVariance (fun i => c (i, PUnit.unit)) : ℝ) := by
  simp [coefficientSq, ProductSpace, Fintype.sum_prod_type, coefficientVariance]

/-- The starting case has any number of independent Gaussian coordinates and
an arbitrary interval center. -/
theorem tensorEval_one_smallBall (c : ProductSpace ι 1 → ℝ)
    (hc : 0 < coefficientSq 1 c) (t ε : ℝ) (hε : 0 < ε) :
    (productMeasure (productGaussian ι) 1).real
      {x | |tensorEval 1 c x - t| ≤ ε * Real.sqrt (coefficientSq 1 c)} ≤ bound 0 ε := by
  let a : ι → ℝ := fun i => c (i, PUnit.unit)
  have hvar : coefficientSq 1 c = (coefficientVariance a : ℝ) := coefficientSq_one c
  have hset : {x : ProductSpace (ι → ℝ) 1 |
      |tensorEval 1 c x - t| ≤ ε * Real.sqrt (coefficientSq 1 c)} =
      {z | |linearForm a z - t| ≤ ε * Real.sqrt (coefficientSq 1 c)} ×ˢ Set.univ := by
    ext x
    change (ι → ℝ) × PUnit at x
    rcases x with ⟨z, u⟩
    simp only [Set.mem_setOf_eq, Set.mem_prod, Set.mem_univ, and_true]
    rw [tensorEval_one]
    change (_ ↔ _ ∧ True)
    simp [a]
  rw [hset, productMeasure, measureReal_prod_prod]
  simp only [measureReal_univ_eq_one, mul_one, bound]
  have H := affineForm_L2_smallBall a (-t) ε
    (by rw [← hvar]; nlinarith [sq_nonneg t]) hε
  rw [affineForm_secondMoment] at H
  apply le_trans (measureReal_mono (μ := productGaussian ι) (s₁ :=
    {z | |linearForm a z - t| ≤ ε * Real.sqrt (coefficientSq 1 c)}) (s₂ :=
    {z | |linearForm a z + -t| ≤ ε * Real.sqrt ((coefficientVariance a : ℝ) + (-t)^2)}) ?_) H
  intro z hz
  change |linearForm a z - t| ≤ _ at hz
  change |linearForm a z + -t| ≤ _
  rw [← sub_eq_add_neg]
  exact hz.trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (by rw [hvar]; nlinarith [sq_nonneg t])) hε.le)

/-- Genuine dimension-free set-multilinear Gaussian anti-concentration of
every positive degree. The coefficient tensor and the interval center are
arbitrary; the recursively explicit bound depends only on degree and radius. -/
theorem tensorEval_smallBall (d : ℕ) (c : ProductSpace ι (d + 1) → ℝ)
    (hc : 0 < coefficientSq (d + 1) c) (t ε : ℝ) (hε : 0 < ε) :
    (productMeasure (productGaussian ι) (d + 1)).real
      {x | |tensorEval (d + 1) c x - t| ≤ ε * Real.sqrt (coefficientSq (d + 1) c)} ≤
        bound d ε := by
  induction d generalizing t ε with
  | zero => exact tensorEval_one_smallBall c hc t ε hε
  | succ d ih =>
    let T := coefficientSq (d + 2) c
    let B : Set (ι → ℝ) := {z | coefficientSq (d + 1) (contract (d + 1) c z) ≤ ε * T}
    have hB : MeasurableSet B := by
      apply measurableSet_le
      · unfold coefficientSq contract
        fun_prop
      · fun_prop
    have hS : MeasurableSet {x : ProductSpace (ι → ℝ) (d + 2) |
        |tensorEval (d + 2) c x - t| ≤ ε * Real.sqrt T} := by
      exact measurableSet_le ((tensorEval_measurable _ c).sub measurable_const).abs measurable_const
    have Hsplit := product_probability_split (productGaussian ι)
      (productMeasure (productGaussian ι) (d + 1)) hS hB
      (bound d (Real.sqrt ε)) (bound_nonneg _ (Real.sqrt_nonneg _)) ?_
    · have Hbad := contractSq_smallBall (d + 1) c hc ε hε
      exact Hsplit.trans (add_le_add_left Hbad _)
    · intro z hz
      let Tz := coefficientSq (d + 1) (contract (d + 1) c z)
      have hlarge : ε * T < Tz := lt_of_not_ge hz
      have hT : 0 < T := hc
      have hTz : 0 < Tz := (mul_pos hε hT).trans hlarge
      have hroot : 0 < Real.sqrt Tz := Real.sqrt_pos.2 hTz
      let r := ε * Real.sqrt T / Real.sqrt Tz
      have hr : 0 < r := div_pos (mul_pos hε (Real.sqrt_pos.2 hT)) hroot
      have hrle : r ≤ Real.sqrt ε := by
        apply (div_le_iff₀ hroot).2
        have hsq : (ε * Real.sqrt T) ^ 2 ≤ (Real.sqrt ε * Real.sqrt Tz) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hT.le, Real.sq_sqrt hε.le, Real.sq_sqrt hTz.le]
          nlinarith [mul_le_mul_of_nonneg_left hlarge.le hε.le]
        exact (sq_le_sq₀ (by positivity) (by positivity)).1 hsq
      have H := ih (contract (d + 1) c z) hTz t r hr
      have heq : r * Real.sqrt Tz = ε * Real.sqrt T := by
        dsimp [r]
        exact div_mul_cancel₀ _ hroot.ne'
      have heq' : r * Real.sqrt (coefficientSq (d + 1) (contract (d + 1) c z)) =
          ε * Real.sqrt T := heq
      rw [heq'] at H
      change (productMeasure (productGaussian ι) (d + 1)).real
        {x | |tensorEval (d + 2) c (z, x) - t| ≤ ε * Real.sqrt T} ≤ _
      simp_rw [tensorEval_contract (d + 1) c z]
      exact H.trans (bound_mono d hr.le (Real.sqrt_nonneg _) hrle)

def iteratedRoot : ℕ → ℝ → ℝ
  | 0, ε => ε
  | d + 1, ε => iteratedRoot d (Real.sqrt ε)

def degreeConstant (d : ℕ) : ℝ := affineSmallBallConstant + d * Real.exp 1

theorem iteratedRoot_nonneg (d : ℕ) {ε : ℝ} (hε : 0 ≤ ε) : 0 ≤ iteratedRoot d ε := by
  induction d generalizing ε with
  | zero => exact hε
  | succ d ih => exact ih (Real.sqrt_nonneg _)

theorem iteratedRoot_le_one (d : ℕ) {ε : ℝ} (hε : ε ≤ 1) : iteratedRoot d ε ≤ 1 := by
  induction d generalizing ε with
  | zero => exact hε
  | succ d ih => exact ih (by simpa using Real.sqrt_le_sqrt hε)

theorem le_iteratedRoot (d : ℕ) {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ε ≤ iteratedRoot d ε := by
  induction d generalizing ε with
  | zero => rfl
  | succ d ih =>
    have hs : ε ≤ Real.sqrt ε := Real.le_sqrt_of_sq_le (by nlinarith)
    exact hs.trans (ih (Real.sqrt_nonneg _) (by simpa using Real.sqrt_le_sqrt hε1))

theorem bound_le_iteratedRoot (d : ℕ) {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1) :
    bound d ε ≤ degreeConstant d * iteratedRoot d ε := by
  induction d generalizing ε with
  | zero => simp only [bound, degreeConstant, Nat.cast_zero, zero_mul, add_zero, iteratedRoot]; rfl
  | succ d ih =>
    have hs1 : Real.sqrt ε ≤ 1 := by simpa using Real.sqrt_le_sqrt hε1
    have H := ih (Real.sqrt_nonneg ε) hs1
    have He := mul_le_mul_of_nonneg_left (le_iteratedRoot d (Real.sqrt_nonneg ε) hs1)
      (Real.exp_pos 1).le
    calc
      bound (d + 1) ε = bound d (Real.sqrt ε) + Real.exp 1 * Real.sqrt ε := rfl
      _ ≤ degreeConstant d * iteratedRoot d (Real.sqrt ε) +
          Real.exp 1 * iteratedRoot d (Real.sqrt ε) := add_le_add H He
      _ = degreeConstant (d + 1) * iteratedRoot (d + 1) ε := by
        simp only [degreeConstant, iteratedRoot, Nat.cast_add, Nat.cast_one]
        ring

theorem iteratedRoot_eq_rpow (d : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    iteratedRoot d ε = ε ^ (((2 : ℝ) ^ d)⁻¹) := by
  induction d generalizing ε with
  | zero => simp [iteratedRoot]
  | succ d ih =>
    rw [iteratedRoot, ih (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
      ← Real.rpow_mul hε]
    congr 1
    simp [pow_succ, mul_inv_rev]

/-- An explicit positive power bound depending only on degree, for every
positive radius and every finite tensor coefficient array. -/
theorem tensorEval_power_smallBall (d : ℕ) (c : ProductSpace ι (d + 1) → ℝ)
    (hc : 0 < coefficientSq (d + 1) c) (t ε : ℝ) (hε : 0 < ε) :
    (productMeasure (productGaussian ι) (d + 1)).real
      {x | |tensorEval (d + 1) c x - t| ≤ ε * Real.sqrt (coefficientSq (d + 1) c)} ≤
        degreeConstant d * ε ^ (((2 : ℝ) ^ d)⁻¹) := by
  by_cases hε1 : ε ≤ 1
  · rw [← iteratedRoot_eq_rpow d hε.le]
    exact (tensorEval_smallBall d c hc t ε hε).trans (bound_le_iteratedRoot d hε.le hε1)
  · have hε1' : 1 ≤ ε := (lt_of_not_ge hε1).le
    have hpow : 1 ≤ ε ^ (((2 : ℝ) ^ d)⁻¹) :=
      Real.one_le_rpow hε1' (by positivity)
    have hC : 1 ≤ degreeConstant d := by
      unfold degreeConstant
      have H := affineSmallBallConstant_ge_four
      have H' : 0 ≤ (d : ℝ) * Real.exp 1 := by positivity
      linarith
    exact measureReal_le_one.trans (by
      nlinarith [mul_nonneg (sub_nonneg.mpr hC) (sub_nonneg.mpr hpow)])

#print axioms monomial_measurable
#print axioms tensorEval_measurable
#print axioms coefficientSq_nonneg
#print axioms tensorEval_contract
#print axioms contractSq_eq_matrixImageSq
#print axioms coefficientMatrix_frobeniusSq
#print axioms contractSq_smallBall
#print axioms bound_nonneg
#print axioms bound_mono
#print axioms product_probability_split
#print axioms tensorEval_one
#print axioms coefficientSq_one
#print axioms tensorEval_one_smallBall
#print axioms tensorEval_smallBall
#print axioms iteratedRoot_nonneg
#print axioms iteratedRoot_le_one
#print axioms le_iteratedRoot
#print axioms bound_le_iteratedRoot
#print axioms iteratedRoot_eq_rpow
#print axioms tensorEval_power_smallBall

end
end ReflectedEntropy.GaussianMultilinearSmallBall
