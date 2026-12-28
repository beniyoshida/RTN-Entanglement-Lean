import EPWedgeEnergy

/-! Lemma 4. Suppression of the difference between a wedge density and
its fully centered term. All matrix norms here use the Euclidean operator norm. -/
namespace EntanglementOfPurification.Lemma4
noncomputable section
open MeasureTheory Matrix Equiv Filter ReflectedEntropy
open TensorContractions TensorNetworkWick CutGramCutGraph FiniteCutGap
  GaussianBlockConditional NetworkReplicaDualEnsemble
open scoped BigOperators Matrix.L2OpNorm Topology ComplexOrder
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 100000
set_option linter.unusedSectionVars false

/-- A PSD trace power controls the largest eigenvalue, also for odd n. -/
theorem psd_norm_power_le_trace {A : Type*} [Fintype A] [DecidableEq A]
    {X : Matrix A A ℂ} (h : X.PosSemidef) (n : ℕ) (hn : 0 < n) :
    ‖X‖ ^ n ≤ (trace (X ^ n)).re := by
  cases isEmpty_or_nonempty A with
  | inl he =>
    have hz : X = 0 := by ext i; exact isEmptyElim i
    simp [hz, zero_pow hn.ne']
  | inr he =>
    let f := h.isHermitian.eigenvalues
    obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
    have hb : ‖X‖ ≤ f i := CutGramOperatorTail.norm_le_of_eigenvalues_le h.1 _ (fun j => by
      rw [abs_of_nonneg (h.eigenvalues_nonneg j)]
      exact hmax j (Finset.mem_univ _))
    rw [ReflectedState.trace_pow_eq_sum_eigenvalues h.1, Complex.ofReal_re]
    exact (pow_le_pow_left₀ (norm_nonneg X) hb n).trans
      (Finset.single_le_sum (f := fun j => f j ^ n)
        (fun j _ => pow_nonneg (h.eigenvalues_nonneg j) n) hi)

variable {V E : Type*} [Fintype V] [Fintype E]
variable (a : E → V × V) (d : E → ℕ) (b : V → Option Bool) (J : Finset V)

/-- Keep the finite sums and matrix instances at the original graph type
when specializing to a half graph with dependent terminal indices. -/
def partialMoment (n : ℕ) :=
  ∫ x, (trace (QJ a d b J x ^ n)).re ∂tensorEnsemble (LocalIndex a d)

def partialSize (c : ℝ) (x : Sample a d) := ‖c • QJ a d b J x‖
def errorSize (c : ℝ) (x : Sample a d) := ‖c • (Q a d b x - Qcen a d b x)‖

def partialProb (c t : ℝ) :=
  (tensorEnsemble (LocalIndex a d)).real {x | t < partialSize a d b J c x}
def errorProb (c t : ℝ) :=
  (tensorEnsemble (LocalIndex a d)).real {x | t < errorSize a d b c x}

theorem continuous_partialSize (c : ℝ) : Continuous (partialSize a d b J c) :=
  (continuous_const.smul (continuous_QJ a d b J)).norm

theorem continuous_errorSize (c : ℝ) : Continuous (errorSize a d b c) :=
  (continuous_const.smul ((continuous_Q a d b).sub (continuous_Qcen a d b))).norm

theorem measurable_partial_event (c t : ℝ) : MeasurableSet {x | t < partialSize a d b J c x} :=
  measurableSet_lt measurable_const (continuous_partialSize a d b J c).measurable

theorem measurable_error_event (c t : ℝ) : MeasurableSet {x | t < errorSize a d b c x} :=
  measurableSet_lt measurable_const (continuous_errorSize a d b c).measurable

theorem QJ_norm_power_le_trace (x : Sample a d) (n : ℕ) (hn : 0 < n) :
    ‖QJ a d b J x‖ ^ n ≤ (trace (QJ a d b J x ^ n)).re :=
  psd_norm_power_le_trace (QJ_posSemidef a d b J x) n hn

/-- Apply Markov to the integrable trace, with threshold (t/c)^n. -/
theorem partial_markov (hJ : J ⊆ S b) (n : ℕ) (hn : 0 < n) (c t : ℝ)
    (hc : 0 < c) (ht : 0 < t) :
    partialProb a d b J c t ≤ partialMoment a d b J n / (t / c)^n := by
  let Y := fun x => (trace (QJ a d b J x ^ n)).re
  have hY : ∀ x, 0 ≤ Y x := fun x => (pow_nonneg (norm_nonneg _) n).trans
    (QJ_norm_power_le_trace a d b J x n hn)
  have hs : {x | t < partialSize a d b J c x} ⊆ {x | (t / c)^n < Y x} := by
    intro x hx
    change t < ‖c • QJ a d b J x‖ at hx
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, mul_comm] at hx
    exact lt_of_lt_of_le (pow_lt_pow_left₀ ((div_lt_iff₀ hc).mpr hx)
      (div_pos ht hc).le hn.ne') (QJ_norm_power_le_trace a d b J x n hn)
  have hi : Integrable (fun x => Y x ^ 1) (tensorEnsemble (LocalIndex a d)) := by
    simp only [Y, pow_one]
    exact partial_trace_re_integrable a d b J n hJ hn
  have hm := MomentTail.measure_gt_le_moment_div _ Y 1 ((t / c)^n) hY hi
    (pow_pos (div_pos ht hc) n)
  simp only [pow_one] at hm
  exact (measureReal_mono hs).trans hm

/-- Nonempty sets of sites to integrate out. -/
def omissions := (S b).powerset.erase ∅
def N : ℕ := 2 ^ (S b).card - 1

theorem omissions_card : (omissions b).card = N b := by
  rw [omissions, Finset.card_erase_of_mem (by simp), Finset.card_powerset, N]

theorem complement_proper {U : Finset V} (hu : U ∈ omissions b) : S b \ U ⊂ S b := by
  obtain ⟨hne, hsub⟩ := Finset.mem_erase.mp hu
  exact Finset.sdiff_ssubset (Finset.mem_powerset.mp hsub) (Finset.nonempty_iff_ne_empty.mpr hne)

/-- Expand the actual coordinate-centered matrix, cancelling the empty term. -/
theorem uncentered_difference (x : Sample a d) :
    Q a d b x - Qcen a d b x =
      ∑ U ∈ omissions b, (-1 : ℂ)^(U.card+1) • QJ a d b (S b \ U) x := by
  ext i j
  simp only [sub_apply, Qcen, MatrixBlockConditional.centeredMatrix, centeredAverage,
    Finset.sdiff_self, Finset.empty_union, Matrix.sum_apply, smul_apply, smul_eq_mul]
  rw [← Finset.add_sum_erase _ _ (show ∅ ∈ (S b).powerset by simp)]
  simp only [Finset.card_empty, pow_zero, one_mul, GaussianHoeffding.conditionalAverage_empty,
    sub_add_cancel_left, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro U hU
  have hsub := Finset.mem_powerset.mp (Finset.mem_erase.mp hU).2
  simp [QJ, Finset.sdiff_sdiff_eq_self hsub, pow_succ]

theorem error_union_bound (c t B : ℝ)
    (hB : ∀ J ⊂ S b, partialProb a d b J c t ≤ B) :
    errorProb a d b c ((N b : ℝ) * t) ≤ (N b : ℝ) * B := by
  let F := fun U => {x | t < partialSize a d b (S b \ U) c x}
  have hs : {x | (N b : ℝ) * t < errorSize a d b c x} ⊆ ⋃ U ∈ omissions b, F U := by
    intro x hx
    by_contra h
    change (N b : ℝ) * t < errorSize a d b c x at hx
    apply (not_le_of_gt hx)
    unfold errorSize
    rw [uncentered_difference, Finset.smul_sum]
    refine (norm_sum_le _ _).trans ?_
    rw [← omissions_card, ← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro U hu
    rw [smul_comm c, norm_smul]
    simp only [norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact le_of_not_gt fun ht => h (Set.mem_iUnion₂.mpr ⟨U,hu,ht⟩)
  refine (measureReal_mono hs).trans ((measureReal_biUnion_finset_le _ F).trans ?_)
  have h := Finset.sum_le_sum (s := omissions b) (fun U hu => hB _ (complement_proper b hu))
  simpa only [Finset.sum_const, omissions_card, nsmul_eq_mul] using h

theorem empty_error (hs : S b = ∅) (c t : ℝ) :
    errorProb a d b c ((N b : ℝ) * t) = 0 := by
  have he : Qcen a d b = Q a d b := funext fun x => (empty_bulk a d b hs ∅ x).2
  have hz : N b = 0 := by simp [N, hs]
  have hz' : ∀ x, errorSize a d b c x = 0 := by
    intro x
    rw [errorSize, he, sub_self, smul_zero, norm_zero]
  simp only [errorProb, hz, Nat.cast_zero, zero_mul, hz', lt_self_iff_false,
    Set.setOf_false, measureReal_empty]

/-- Count all label maps. Forbidden terms vanish and each allowed term
is bounded using monotonicity of the real power in its exponent. -/
private theorem count_labels (n : ℕ) (hn : 0 < n) (hJ : J ⊆ S b)
    (w : E → ℝ) (D : ℝ) (hD : 1 < D) (hd : ∀ e, (d e : ℝ) = D ^ w e)
    (L : ℝ) (hL : ∀ σ, Allowed b J n σ → L ≤ graphEnergy a w σ) :
    partialMoment a d b J n ≤ (n.factorial : ℝ)^Fintype.card V * D ^ (-L) := by
  unfold partialMoment
  have hpos := zero_lt_one.trans hD
  rw [partial_replica_energy a d b J n hJ hn w D hpos hd]
  calc
    _ ≤ ∑ _σ : V → Perm (Fin n), D ^ (-L) := by
      apply Finset.sum_le_sum
      intro σ _
      split_ifs with h
      · exact Real.rpow_le_rpow_of_exponent_le hD.le (neg_le_neg (hL σ h))
      · exact (Real.rpow_pos_of_pos hpos _).le
    _ = _ := by simp [Fintype.card_pi, Fintype.card_perm]

private theorem tail_power (n : ℕ) (hn : 0 < n) (D γ g δ K : ℝ) (hD : 0 < D) :
    K * D ^ (-(((n - 1 : ℕ) : ℝ) * (γ + g))) / (D ^ (-δ) / D ^ γ)^n =
      K * D ^ (γ + g - (n : ℝ) * (g - δ)) := by
  rw [mul_div_assoc, ← Real.rpow_sub hD, ← Real.rpow_mul_natCast hD.le,
    ← Real.rpow_sub hD, Nat.cast_sub hn, Nat.cast_one]
  congr 2
  ring

/-- Choose once, independently of the bond dimensions and of J. -/
theorem fixed_order (γ g δ : ℝ) (hδ : δ < g) :
    ∃ n : ℕ, 0 < n ∧ γ + g - (n : ℝ) * (g - δ) ≤ -1 := by
  obtain ⟨n, hn, h⟩ := MomentTail.exists_fixed_moment_order (γ+g) g (δ/2) 1 (by linarith)
  rw [show 2 * (δ/2) = δ by ring] at h
  exact ⟨n, hn, h⟩

private theorem fixed_tail_limit {I : Type*} (l : Filter I) (D X : I → ℝ)
    (hD : ∀ i, 1 < D i) (ht : Tendsto D l atTop) (hx : ∀ i, 0 ≤ X i)
    (γ g δ : ℝ) (hδ : δ < g) (K : ℕ → ℝ) (hk : ∀ n, 0 ≤ K n)
    (hb : ∀ n : ℕ, 0 < n → ∀ i, X i ≤ K n * D i ^ (γ + g - (n : ℝ) * (g - δ))) :
    Tendsto X l (𝓝 0) := by
  obtain ⟨n, hn, he⟩ := fixed_order γ g δ hδ
  have hu (i : I) : X i ≤ K n * D i ^ (-(1 : ℝ)) :=
    (hb n hn i).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (hD i).le he) (hk n))
  apply squeeze_zero hx hu
  have h : Tendsto (fun i => K n * D i ^ (-(1 : ℝ))) l (𝓝 (K n * 0)) :=
    tendsto_const_nhds.mul ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1)).comp ht)
  simpa only [mul_zero] using h

section Wedge
variable (w : E → ℝ) (W : V → Bool) (g : ℝ)
    (hw : ∀ e, 0 < w e) (hW : BooleanBoundaryFeasible b W) (hg : 0 < g)
    (hgap : ∀ T, BooleanBoundaryFeasible b T → T ≠ W →
      Triway.cutCost a w W + g ≤ Triway.cutCost a w T)
include hw hW hg hgap

local notation "A" => halfEnds a W
local notation "B" => halfBoundary a W b
local notation "γ" => Triway.cutCost a w W
local notation "m" => Fintype.card (HalfVertex a W)

theorem partial_moment_le (D : ℝ) (hD : 1 < D) (hd : ∀ e, (d e : ℝ) = D ^ w e)
    (n : ℕ) (hn : 0 < n) {R : Finset (HalfVertex a W)} (hr : R ⊂ S B) :
    partialMoment A (wedgeDim a d W) B R n ≤
      (n.factorial : ℝ)^m * D ^ (-(((n-1 : ℕ) : ℝ) * (γ + g))) := by
  exact count_labels A (wedgeDim a d W) B R n hn hr.1 (fun e => w e.val) D hD
    (fun e => hd e.val) _ (fun _ hσ => partial_energy a w b W hw hW g hg hgap hn hr hσ)

theorem partial_tail_le (D : ℝ) (hD : 1 < D) (hd : ∀ e, (d e : ℝ) = D ^ w e)
    (δ : ℝ) (n : ℕ) (hn : 0 < n) {R : Finset (HalfVertex a W)} (hr : R ⊂ S B) :
    partialProb A (wedgeDim a d W) B R (D ^ γ) (D ^ (-δ)) ≤
      (n.factorial : ℝ)^m * D ^ (γ + g - (n : ℝ) * (g - δ)) := by
  have hp := zero_lt_one.trans hD
  refine (partial_markov A (wedgeDim a d W) B R hr.1 n hn _ _
    (Real.rpow_pos_of_pos hp _) (Real.rpow_pos_of_pos hp _)).trans ?_
  refine (div_le_div_of_nonneg_right (partial_moment_le a d b w W g hw hW hg hgap D hD hd n hn hr)
    (pow_nonneg (div_pos (Real.rpow_pos_of_pos hp _) (Real.rpow_pos_of_pos hp _)).le n)).trans_eq ?_
  exact tail_power n hn D γ g δ _ hp

theorem wedge_tail_le (D : ℝ) (hD : 1 < D) (hd : ∀ e, (d e : ℝ) = D ^ w e)
    (δ : ℝ) (n : ℕ) (hn : 0 < n) :
    errorProb A (wedgeDim a d W) B (D ^ γ) ((N B : ℝ) * D ^ (-δ)) ≤
      (N B : ℝ) * (n.factorial : ℝ)^m * D ^ (γ + g - (n : ℝ) * (g - δ)) := by
  rw [mul_assoc]
  exact error_union_bound A (wedgeDim a d W) B _ _ _
    (fun _ hr => partial_tail_le a d b w W g hw hW hg hgap D hD hd δ n hn hr)

variable {I : Type*} (l : Filter I) (dim : I → E → ℕ) (D : I → ℝ)
  (hD : ∀ i, 1 < D i) (ht : Tendsto D l atTop)
  (hd : ∀ i e, (dim i e : ℝ) = D i ^ w e)
include hD ht hd

theorem partial_suppression (δ : ℝ) (hδ : δ < g)
    {R : Finset (HalfVertex a W)} (hr : R ⊂ S B) :
    Tendsto (fun i => partialProb A (wedgeDim a (dim i) W) B R (D i ^ γ) (D i ^ (-δ)))
      l (𝓝 0) := by
  apply fixed_tail_limit l D _ hD ht (fun _ => measureReal_nonneg) γ g δ hδ
    (fun n => (n.factorial : ℝ)^m) (fun _ => by positivity)
  intro n hn i
  exact partial_tail_le a (dim i) b w W g hw hW hg hgap (D i) (hD i) (hd i) δ n hn hr

/-- Lemma 4 for an independent sample of the half graph. -/
theorem wedge_suppression (δ : ℝ) (hδ : δ < g) :
    Tendsto (fun i => errorProb A (wedgeDim a (dim i) W) B (D i ^ γ)
      ((N B : ℝ) * D i ^ (-δ))) l (𝓝 0) := by
  apply fixed_tail_limit l D _ hD ht (fun _ => measureReal_nonneg) γ g δ hδ
    (fun n => (N B : ℝ) * (n.factorial : ℝ)^m) (fun _ => by positivity)
  intro n hn i
  exact wedge_tail_le a (dim i) b w W g hw hW hg hgap (D i) (hD i) (hd i) δ n hn
end Wedge

/-! Transport to the original vertex product. -/
open CutGramLaw CutGramGaussianCoordinates CutGramBoundaryCoordinates
  CutGramFlatness GaussianHaarTensor

theorem QJ_congr_bulk (x y : Sample a d) (h : ∀ v, bulk b v = true → x v = y v) :
    QJ a d b J x = QJ a d b J y := by
  have H : localJ a d b J x = localJ a d b J y := by
    funext v i j
    rw [localJ, localJ, h v.val v.property]
  rw [partial_average_eq_cutMatrix, partial_average_eq_cutMatrix, H]

theorem errorSize_congr_bulk (c : ℝ) (x y : Sample a d)
    (h : ∀ v, bulk b v = true → x v = y v) :
    errorSize a d b c x = errorSize a d b c y := by
  have he : Q a d b x - Qcen a d b x = Q a d b y - Qcen a d b y := by
    rw [uncentered_difference, uncentered_difference]
    exact Finset.sum_congr rfl fun U _ => by rw [QJ_congr_bulk a d b _ x y h]
  rw [errorSize, errorSize, he]

section Transfer
variable (W : V → Bool)
local notation "A" => halfEnds a W
local notation "B" => halfBoundary a W b
local notation "L" => wedgeDim a d W

/-- Compare both preimages of the same event in side coordinates. The
artificial terminal samples are discarded before applying the two laws. -/
private theorem side_tail (F : Sample A L → ℝ) (hc : Continuous F)
    (he : ∀ x y, (∀ v : SideVertex W, x (Sum.inl v) = y (Sum.inl v)) → F x = F y)
    (t : ℝ) :
    MeasurableSet {x | t < F (halfTensors a d W x)} ∧
    (tensorEnsemble (LocalIndex a d)).real {x | t < F (halfTensors a d W x)} =
      (graphEnsemble A L).real {x | t < F x} := by
  let G := fun y => F (fillHalf a d W y)
  have hcG : Continuous G := hc.comp (fillHalf_continuous a d W)
  have hs : MeasurableSet {y | t < G y} := measurableSet_lt measurable_const hcG.measurable
  have hl := side_measurePreserving a d W
  have hr := half_side_measurePreserving a d W
  refine ⟨hs.preimage hl.measurable, ?_⟩
  have hf : (fun x => G (fun v => x (Sum.inl v))) = F := by
    funext x
    exact he _ _ (fun _ => rfl)
  have hm : tensorGaussian (LocalIndex A L) = graphEnsemble A L := by
    unfold graphEnsemble
    exact tensorLaw_fintype_irrel _ _ _
  have hμ := congrArg (fun μ => μ.real ((fun x v => x (Sum.inl v)) ⁻¹' {y | t < G y})) hm
  have hF := congrArg (fun f => (graphEnsemble A L).real {x | t < f x}) hf
  exact (hl.measureReal_preimage hs.nullMeasurableSet).trans
    ((hr.measureReal_preimage hs.nullMeasurableSet).symm.trans (hμ.trans hF))

private theorem agree_bulk (x y : Sample A L)
    (h : ∀ v : SideVertex W, x (Sum.inl v) = y (Sum.inl v)) :
    ∀ v, bulk B v = true → x v = y v := by
  intro v hv
  cases v with
  | inl v => exact h v
  | inr e => exact (exposed_not_mem a b W e ((mem_S B _).mpr hv)).elim

theorem partial_transfer (R : Finset (HalfVertex a W)) (c t : ℝ) :
    MeasurableSet {x | t < partialSize A L B R c (halfTensors a d W x)} ∧
    (tensorEnsemble (LocalIndex a d)).real
      {x | t < partialSize A L B R c (halfTensors a d W x)} = partialProb A L B R c t := by
  apply side_tail a d W _ (continuous_partialSize A L B R c) _ t
  intro x y h
  unfold partialSize
  rw [QJ_congr_bulk A L B R x y (agree_bulk a d b W x y h)]

def originalErrorProb (c t : ℝ) :=
  (tensorEnsemble (LocalIndex a d)).real {x | t < errorSize A L B c (halfTensors a d W x)}

theorem error_transfer (c t : ℝ) :
    MeasurableSet {x | t < errorSize A L B c (halfTensors a d W x)} ∧
    originalErrorProb a d b W c t = errorProb A L B c t := by
  exact side_tail a d W _ (continuous_errorSize A L B c)
    (fun x y h => errorSize_congr_bulk A L B c x y (agree_bulk a d b W x y h)) t

variable (w : E → ℝ) (g : ℝ)
    (hw : ∀ e, 0 < w e) (hW : BooleanBoundaryFeasible b W) (hg : 0 < g)
    (hgap : ∀ T, BooleanBoundaryFeasible b T → T ≠ W →
      Triway.cutCost a w W + g ≤ Triway.cutCost a w T)
include hw hW hg hgap
local notation "γ" => Triway.cutCost a w W

theorem original_wedge_tail_le (D : ℝ) (hD : 1 < D) (hd : ∀ e, (d e : ℝ) = D ^ w e)
    (δ : ℝ) (n : ℕ) (hn : 0 < n) :
    originalErrorProb a d b W (D ^ γ) ((N B : ℝ) * D ^ (-δ)) ≤
      (N B : ℝ) * (n.factorial : ℝ)^Fintype.card (HalfVertex a W) *
        D ^ (γ + g - (n : ℝ) * (g - δ)) := by
  rw [(error_transfer a d b W _ _).2]
  exact wedge_tail_le a d b w W g hw hW hg hgap D hD hd δ n hn

/-- Lemma 4 on the original graph's Gaussian product space. -/
theorem original_wedge_suppression {I : Type*} (l : Filter I)
    (dim : I → E → ℕ) (D : I → ℝ) (hD : ∀ i, 1 < D i) (ht : Tendsto D l atTop)
    (hd : ∀ i e, (dim i e : ℝ) = D i ^ w e) (δ : ℝ) (hδ : δ < g) :
    Tendsto (fun i => originalErrorProb a (dim i) b W (D i ^ γ)
      ((N B : ℝ) * D i ^ (-δ))) l (𝓝 0) := by
  simp_rw [fun i => (error_transfer a (dim i) b W (D i ^ γ) ((N B : ℝ) * D i ^ (-δ))).2]
  exact wedge_suppression a b w W g hw hW hg hgap l dim D hD ht hd δ hδ
end Transfer

end
end EntanglementOfPurification.Lemma4
