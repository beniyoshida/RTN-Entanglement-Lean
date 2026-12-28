import EPWedgeCandidate
import EPWedgeSuppression
import CandidateNetworkEntropy

/-! High singular moments and the operator norm of the dominant realignment.
The sample is always drawn from the original full graph. -/
namespace EntanglementOfPurification.Lemma4
noncomputable section
open MeasureTheory Matrix Filter ReflectedEntropy
open TensorContractions TensorNetworkWick CutGramBoundaryCoordinates FiniteCutGap
  CandidateNetworkMoment CandidateNetworkEntropy NetworkComponentGeometry
  NetworkFiniteOptimization UnequalReplicaEnsemble GraphBoundarySewing
  CenteredNetworkDualMoment SingularValueMoments NetworkPolynomial
  NetworkPolynomialIntegrable SchattenEnsembleInterpolation NetworkReplicaDimensions
  FlowExistence QuotientCut
open scoped BigOperators Matrix.L2OpNorm Topology ComplexOrder
attribute [local instance] Classical.propDecidable Classical.decEq
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 100000
set_option linter.unusedSectionVars false

section Rectangular
variable {P R : Type*} [Fintype P] [Fintype R] [DecidableEq P] [DecidableEq R]

theorem norm_pow_le_singularMoment (X : Matrix P R ℂ) (ell : ℕ) (he : 0 < ell) :
    ‖X‖ ^ (2 * ell) ≤ singularMoment X (2 * (ell : ℝ)) := by
  have hg := Matrix.l2_opNorm_conjTranspose_mul_self Xᴴ
  rw [conjTranspose_conjTranspose, Matrix.l2_opNorm_conjTranspose] at hg
  rw [singularMoment_nat_eq_trace_pow X ell he, pow_mul, sq, ← hg]
  exact psd_norm_power_le_trace (posSemidef_self_mul_conjTranspose X) ell he

theorem sqrt_smul_moment (X : Matrix P R ℂ) (c : ℝ) (hc : 0 ≤ c)
    (ell : ℕ) (he : 0 < ell) :
    singularMoment (Real.sqrt c • X) (2 * (ell : ℝ)) =
      c ^ ell * singularMoment X (2 * (ell : ℝ)) := by
  rw [singularMoment_nat_eq_trace_pow _ ell he, singularMoment_nat_eq_trace_pow X ell he,
    conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Real.mul_self_sqrt hc, smul_pow, trace_smul, RCLike.real_smul_eq_coe_mul]
  change (((c ^ ell : ℝ) : ℂ) * ((X * Xᴴ) ^ ell).trace).re = _
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

theorem realign_real_smul (X : Matrix (P × R) (P × R) ℂ) (s : ℝ) :
    Realignment.realign (s • X) = s • Realignment.realign X := rfl
end Rectangular

variable {V E : Type*} [Fintype V] [Fintype E]
variable (a : E → V × V) (d : E → ℕ) (w : E → ℝ) (A B C U : Finset V)
local notation "W₀" => centerMask U
local notation "b₀" => outerBoundary A B C
local notation "u₀" => bulkMask A B C
local notation "r₀" => terminalRegion (bulkMask A B C) A B
local notation "γ₀" => Triway.cutCost a w (centerMask U)
local notation "Γ₀" => internalMinimum a w A B (centerMask U)

theorem outer_capacity : cutCapacity a w U = γ₀ := by
  rw [centerMask_eq_setRegion, cutCapacity_eq_cutCost]

/-- The candidate can use any attained internal minimum. Outer feasibility
suffices, so the same statement applies at the minimizing wedge. -/
theorem dominant_geometry (hw : ∀ e, 0 ≤ w e)
    (hab : Disjoint A B) (habc : Disjoint (A ∪ B) C) (ha : A.Nonempty) (hb : B.Nonempty)
    (hu : BooleanBoundaryFeasible b₀ W₀) :
    ∃ Z : Finset V, CandidateGeometry a w A B C U Z ∧
      cutCapacity a (internalCapacity a w U) Z = Γ₀ := by
  rw [centerMask_eq_setRegion] at hu ⊢
  obtain ⟨hs, hc⟩ := (outer_feasible_iff A B C U habc).mp hu
  exact exists_candidate_geometry a w A B C U hw hab habc ha hb
    (Finset.subset_union_left.trans hs) (Finset.subset_union_right.trans hs) hc

/-- The row and column transports both use A first, then B. -/
def groupedCentered (hu : BooleanBoundaryFeasible b₀ W₀) (x : Sample a d) :=
  let e := candidateRows a d A B C U hu
  (wedgeQcen a d b₀ W₀ (halfTensors a d W₀ x)).submatrix e e

def dominantRealign (hu : BooleanBoundaryFeasible b₀ W₀) (c : ℝ) (x : Sample a d) :=
  Realignment.realign (Real.sqrt c • groupedCentered a d A B C U hu x)

def dominantH (hu : BooleanBoundaryFeasible b₀ W₀) (c : ℝ) (x : Sample a d) :=
  c • groupedCentered a d A B C U hu x

variable (hu : BooleanBoundaryFeasible (outerBoundary A B C) (centerMask U))

theorem dominant_eq_scaled (hd : ∀ e, 0 < d e) (c : ℝ) (x : Sample a d) :
    dominantRealign a d A B C U hu c x =
      Real.sqrt c • normalizedCoefficient a d u₀ W₀ r₀ x := by
  rw [dominantRealign, realign_real_smul]
  exact congrArg (fun X => Real.sqrt c • X) (wedge_candidate a d A B C U hu hd x)

/-- Pull polynomial integrability back along the Gaussian coordinate equivalence. -/
theorem dominant_integrable (hd : ∀ e, 0 < d e) (c : ℝ) (hc : 0 ≤ c)
    (ell : ℕ) (he : 0 < ell) :
    Integrable (fun x => singularMoment (dominantRealign a d A B C U hu c x) (2 * (ell : ℝ)))
      (tensorEnsemble (LocalIndex a d)) := by
  have hp : 1 < 2 * (ell : ℝ) := by exact_mod_cast (show 1 < 2 * ell by omega)
  have h := polynomial_singularMoment_integrable (coefficientPolynomial a d u₀ W₀ r₀) _ hp
  have hi := (flattenTensor_measurePreserving.integrable_comp h.aestronglyMeasurable).mpr h
  simp_rw [Function.comp_def, eval_coefficientPolynomial] at hi
  simp_rw [dominant_eq_scaled a d A B C U hu hd, sqrt_smul_moment _ c hc ell he]
  exact hi.const_mul _

theorem measurable_dominant (hd : ∀ e, 0 < d e) (c : ℝ) :
    Measurable (dominantRealign a d A B C U hu c) := by
  have h := (evaluatedMatrix_continuous (coefficientPolynomial a d u₀ W₀ r₀)).measurable.comp
    flattenTensor_measurable
  simp_rw [Function.comp_def, eval_coefficientPolynomial] at h
  rw [funext (dominant_eq_scaled a d A B C U hu hd c)]
  exact measurable_const.smul h

theorem measurable_dominant_moment (hd : ∀ e, 0 < d e) (c : ℝ)
    (ell : ℕ) (he : 0 < ell) :
    Measurable (fun x => singularMoment (dominantRealign a d A B C U hu c x) (2 * (ell : ℝ))) := by
  have hp : 1 < 2 * (ell : ℝ) := by exact_mod_cast (show 1 < 2 * ell by omega)
  exact (SchattenMeasurable.measurable_singularMoment _ hp).comp
    (measurable_dominant a d A B C U hu hd c)

theorem measurable_dominant_event (hd : ∀ e, 0 < d e) (c t : ℝ) :
    MeasurableSet {x | t < ‖dominantRealign a d A B C U hu c x‖} :=
  measurableSet_lt measurable_const (measurable_dominant a d A B C U hu hd c).norm

theorem dominant_norm_integrable (hd : ∀ e, 0 < d e) (c : ℝ) (hc : 0 ≤ c)
    (ell : ℕ) (he : 0 < ell) :
    Integrable (fun x => ‖dominantRealign a d A B C U hu c x‖ ^ (2 * ell))
      (tensorEnsemble (LocalIndex a d)) := by
  apply (dominant_integrable a d A B C U hu hd c hc ell he).mono'
    (((measurable_dominant a d A B C U hu hd c).norm.pow_const _).aestronglyMeasurable)
  exact ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
    exact norm_pow_le_singularMoment _ ell he

/-- Multiplication by c^ell cancels the entire outer perimeter term. -/
theorem cancel_outer_power (D γ Γ K : ℝ) (hD : 0 < D) (ell : ℕ) :
    (D ^ γ)^ell * (K * D ^ (-((ell : ℝ) * γ + 2 * ((ell : ℝ) - 1) * Γ))) =
      K * D ^ (-2 * ((ell : ℝ) - 1) * Γ) := by
  rw [mul_left_comm, ← Real.rpow_mul_natCast hD.le, ← Real.rpow_add hD]
  congr 2
  ring

private theorem markov_power (D Γ ζ K : ℝ) (hD : 0 < D) (ell : ℕ) :
    K * D ^ (-2 * ((ell : ℝ) - 1) * Γ) / (D ^ (-Γ + ζ)) ^ (2 * ell) =
      K * D ^ (2 * Γ - 2 * (ell : ℝ) * ζ) := by
  rw [mul_div_assoc, ← Real.rpow_mul_natCast hD.le, ← Real.rpow_sub hD]
  congr 2
  push_cast
  ring

/-- Same event for the matrix used in the deterministic comparison. -/
theorem dominantH_event (c : ℝ) (hc : 0 < c) (t : ℝ) :
    {x | Real.sqrt c * t < ‖Realignment.realign (dominantH a d A B C U hu c x)‖} =
      {x | t < ‖dominantRealign a d A B C U hu c x‖} := by
  ext x
  have hs : Realignment.realign (dominantH a d A B C U hu c x) =
      Real.sqrt c • dominantRealign a d A B C U hu c x := by
    rw [dominantH, dominantRealign, realign_real_smul, realign_real_smul,
      smul_smul, Real.mul_self_sqrt hc.le]
  simp only [Set.mem_setOf_eq, hs, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg c), mul_lt_mul_left (Real.sqrt_pos.mpr hc)]

theorem measurable_dominantH_event (hd : ∀ e, 0 < d e) (c : ℝ) (hc : 0 < c) (t : ℝ) :
    MeasurableSet {x | Real.sqrt c * t < ‖Realignment.realign (dominantH a d A B C U hu c x)‖} := by
  rw [dominantH_event a d A B C U hu c hc t]
  exact measurable_dominant_event a d A B C U hu hd c t

theorem dominant_fixed_order (Γ ζ : ℝ) (hζ : 0 < ζ) :
    ∃ ell : ℕ, 0 < ell ∧ 2 * Γ - 2 * (ell : ℝ) * ζ ≤ -1 := by
  obtain ⟨ell, he, h⟩ := MomentTail.exists_fixed_moment_order (2*Γ) (2*ζ) 0 1 (by linarith)
  refine ⟨ell, he, ?_⟩
  rw [show 2 * (ell : ℝ) * ζ = (ell : ℝ) * (2 * ζ - 2 * 0) by ring]
  exact h

section Estimates
variable (hw : ∀ e, 0 ≤ w e) (hab : Disjoint A B) (habc : Disjoint (A ∪ B) C)
    (ha : A.Nonempty) (hb : B.Nonempty)
include hw hab habc ha hb

theorem dominant_moment_le (D : ℝ) (hD : 1 < D) (hd : ∀ e, (d e : ℝ) = D ^ w e)
    (ell : ℕ) (he : 0 < ell) :
    (∫ x, singularMoment (dominantRealign a d A B C U hu (D ^ γ₀) x) (2 * (ell : ℝ))
      ∂tensorEnsemble (LocalIndex a d)) ≤
      ((2 * ell).factorial : ℝ)^Fintype.card V * D ^ (-2 * ((ell : ℝ) - 1) * Γ₀) := by
  have hp := zero_lt_one.trans hD
  have hdim := bond_pos_of_flat d w D hp hd
  have hc := Real.rpow_nonneg hp.le γ₀
  obtain ⟨Z,hg,hZ⟩ := dominant_geometry a w A B C U hw hab habc ha hb hu
  have hm := candidate_integer_moment_upper he a d w A B C U Z hg D hD.le hd
  rw [outer_capacity a w U, hZ] at hm
  simp_rw [dominant_eq_scaled a d A B C U hu hdim, sqrt_smul_moment _ _ hc ell he]
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left hm (pow_nonneg hc ell)).trans_eq
    (cancel_outer_power D γ₀ Γ₀ _ hp ell)

theorem dominant_tail_le (D : ℝ) (hD : 1 < D) (hd : ∀ e, (d e : ℝ) = D ^ w e)
    (ζ : ℝ) (ell : ℕ) (he : 0 < ell) :
    (tensorEnsemble (LocalIndex a d)).real
      {x | D ^ (-Γ₀ + ζ) < ‖dominantRealign a d A B C U hu (D ^ γ₀) x‖} ≤
      ((2 * ell).factorial : ℝ)^Fintype.card V * D ^ (2 * Γ₀ - 2 * (ell : ℝ) * ζ) := by
  have hp := zero_lt_one.trans hD
  have hdim := bond_pos_of_flat d w D hp hd
  have hc := Real.rpow_nonneg hp.le γ₀
  have hi := dominant_norm_integrable a d A B C U hu hdim _ hc ell he
  have hj := dominant_integrable a d A B C U hu hdim _ hc ell he
  have hm := dominant_moment_le a d w A B C U hu hw hab habc ha hb D hD hd ell he
  have hle := integral_mono hi hj (fun x => norm_pow_le_singularMoment _ ell he)
  exact (MomentTail.measure_gt_le_bound_div _ _ _ _ _ (fun _ => norm_nonneg _)
    hi (Real.rpow_pos_of_pos hp (-Γ₀ + ζ)) (hle.trans hm)).trans_eq
    (markov_power D Γ₀ ζ _ hp ell)

variable {I : Type*} (l : Filter I) (dim : I → E → ℕ) (D : I → ℝ)
    (hD : ∀ i, 1 < D i) (ht : Tendsto D l atTop) (hd : ∀ i e, (dim i e : ℝ) = D i ^ w e)
include hD ht hd

theorem dominant_suppression (ζ : ℝ) (hζ : 0 < ζ) :
    Tendsto (fun i => (tensorEnsemble (LocalIndex a (dim i))).real
      {x | D i ^ (-Γ₀ + ζ) < ‖dominantRealign a (dim i) A B C U hu (D i ^ γ₀) x‖})
      l (𝓝 0) := by
  obtain ⟨ell, he, hexp⟩ := dominant_fixed_order Γ₀ ζ hζ
  let K := ((2 * ell).factorial : ℝ)^Fintype.card V
  have hk : 0 ≤ K := by unfold K; positivity
  have hupp (i : I) : (tensorEnsemble (LocalIndex a (dim i))).real
      {x | D i ^ (-Γ₀ + ζ) < ‖dominantRealign a (dim i) A B C U hu (D i ^ γ₀) x‖} ≤
      K * D i ^ (-(1 : ℝ)) :=
    (dominant_tail_le a (dim i) w A B C U hu hw hab habc ha hb (D i) (hD i) (hd i) ζ ell he).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (hD i).le hexp) hk)
  apply squeeze_zero (fun _ => measureReal_nonneg) hupp
  have h : Tendsto (fun i => K * D i ^ (-(1 : ℝ))) l (𝓝 (K * 0)) :=
    tendsto_const_nhds.mul ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1)).comp ht)
  simpa only [mul_zero] using h

theorem dominantH_suppression (ζ : ℝ) (hζ : 0 < ζ) :
    Tendsto (fun i => (tensorEnsemble (LocalIndex a (dim i))).real
      {x | Real.sqrt (D i ^ γ₀) * D i ^ (-Γ₀ + ζ) <
        ‖Realignment.realign (dominantH a (dim i) A B C U hu (D i ^ γ₀) x)‖}) l (𝓝 0) := by
  simp_rw [fun i => dominantH_event a (dim i) A B C U hu (D i ^ γ₀)
    (Real.rpow_pos_of_pos (zero_lt_one.trans (hD i)) _) (D i ^ (-Γ₀ + ζ))]
  exact dominant_suppression a w A B C U hu hw hab habc ha hb l dim D hD ht hd ζ hζ

end Estimates
end
end EntanglementOfPurification.Lemma4
