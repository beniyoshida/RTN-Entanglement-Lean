import WedgeRenyi
import OrdinaryNetworkVonNeumann

/-! # An additive entropy bound from polynomially accurate comparison -/
namespace ReflectedEntropy.WedgeTight
noncomputable section
open MeasureTheory Filter Matrix ReflectedState SchattenInequalities GramTraceDistance
  EntropyContinuity VonNeumannEntropyAssembly
open scoped Topology
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
variable {I : Type*} {Ω : I → Type*} [∀ i, MeasurableSpace (Ω i)]
    {μ : (i : I) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    {l : Filter I} {χ : I → ℝ}

theorem bounded_continuity {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [Nonempty A]
    (F D : Matrix A B ℂ) (χ t c : ℝ) (ht : 0 < t) (hc : 0 ≤ c) (hχ : 1 < χ)
    (hsmall : 16 * χ ^ (-(2*t)) ≤ 1)
    (hf : F ≠ 0) (hd : D ≠ 0)
    (hn : |frobeniusSq D - 1| ≤ 1/2)
    (herr : frobeniusNorm (F - D) ≤ 2*χ^(-(2*t)))
    (hdim : (Fintype.card A : ℝ) ≤ χ ^ c) :
    |DensityEntropy.vonNeumann F - DensityEntropy.vonNeumann D| ≤ 12*(4+c/t) := by
  have hx := zero_lt_one.trans hχ
  have hx' := Real.rpow_pos_of_pos hx (-(2*t))
  have hn' : 1/2 ≤ frobeniusNorm D := by
    apply Real.le_sqrt_of_sq_le
    linarith [(abs_le.mp hn).1]
  have hd' := marginal_traceNorm_sub_le_relative F D hf hd
  have htr : hermitianTraceNorm (marginal F - marginal D) ≤ 16 * χ ^ (-(2*t)) := by
    apply le_trans hd'
    apply (div_le_iff₀ (show 0 < frobeniusNorm D by linarith)).mpr
    nlinarith [mul_le_mul_of_nonneg_right hn' hx'.le]
  have h := entropy_continuity_marginal F D hf hd (htr.trans hsmall)
  have hsize : (1 : ℝ) ≤ Fintype.card A := by exact_mod_cast Fintype.card_pos (α := A)
  have hlog := Real.log_le_log (zero_lt_one.trans_le hsize) hdim
  rw [Real.log_rpow hx] at hlog
  have hlog' := Real.log_le_rpow_div hx.le ht
  have hroot : Real.sqrt (hermitianTraceNorm (marginal F - marginal D)) ≤ 4 * χ ^ (-t) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, htr.trans ?_⟩
    rw [mul_pow,← Real.rpow_mul_natCast hx.le,show -t * ((2 : ℕ) : ℝ) = -(2*t) by push_cast;ring]
    norm_num
  apply h.trans
  calc
    _ ≤ 3*(4*χ^(-t))*(4+c*(χ^t/t)) := by
        apply mul_le_mul (by linarith) (by linarith [mul_le_mul_of_nonneg_left hlog' hc])
          (by linarith [Real.log_nonneg hsize]) (by positivity)
    _ ≤ 12*(4+c/t) := by
        have hc' := Real.one_le_rpow hχ.le ht.le
        rw [Real.rpow_neg hx.le]
        have hp := Real.rpow_pos_of_pos hx t
        field_simp
        rw [div_le_div_iff₀ (by positivity) ht]
        nlinarith [mul_le_mul_of_nonneg_left hc' (sq_nonneg t)]

theorem bounded_squeeze {X Y : ∀ i, Ω i → ℝ} {L : ℝ}
    (hX : BoundedError μ l χ X L) (hord : ∀ᶠ i in l, ∀ x, X i x ≤ Y i x)
    (hY : ∃ C : ℝ, 0 < C ∧ Tendsto (fun i => (μ i).real
      {x | C < Y i x - L * Real.log (χ i)}) l (𝓝 0)) :
    BoundedError μ l χ Y L := by
  intro ε hε
  obtain ⟨a,ha,hA⟩ := hX _ (half_pos hε)
  obtain ⟨b,hb,hB⟩ := hY
  refine ⟨a+b, by positivity, ?_⟩
  filter_upwards [hA,hB.eventually_lt_const (half_pos hε),hord] with i hi gi hord'
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans
    ((add_le_add hi gi.le).trans (le_of_eq (add_halves ε))))
  intro x hx
  simp only [Set.mem_union, Set.mem_setOf_eq] at hx ⊢
  by_contra! bad
  exact (not_lt_of_ge (abs_le.mpr (show -(a+b) ≤ Y i x-L * Real.log (χ i) ∧
    Y i x-L * Real.log (χ i) ≤ a+b from
    ⟨by linarith [(abs_le.mp bad.1).1,hord' x], by linarith [bad.2]⟩))) hx

theorem upper_of_comparison {M N : I → Type*} [∀ i, Fintype (M i)] [∀ i, Fintype (N i)]
    [∀ i, DecidableEq (M i)] [∀ i, Nonempty (M i)]
    (C D R : ∀ i, Ω i → Matrix (M i) (N i) ℂ)
    (c d u v : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d) (hu : 0 < u) (hv : 0 < v)
    (hχone : ∀ i, 1 < χ i) (hχ : Tendsto χ l atTop)
    (hrank : ∀ i x, ((D i x).rank : ℝ) ≤ χ i ^ d)
    (hnorm : ∀ δ : ℝ, 0 < δ → Tendsto (fun i => (μ i).real {x |
      δ < |frobeniusSq (D i x) - 1|}) l (𝓝 0))
    (hC : ∀ i, ∀ᵐ x ∂μ i, C i x ≠ 0) (hD : ∀ i, ∀ᵐ x ∂μ i, D i x ≠ 0)
    (hdim : ∀ i, (Fintype.card (M i) : ℝ) ≤ χ i ^ c)
    (hCR : Tendsto (fun i => (μ i).real {x | χ i ^ (-u) < frobeniusNorm (C i x - R i x)}) l (𝓝 0))
    (hRD : Tendsto (fun i => (μ i).real {x | χ i ^ (-v) < frobeniusNorm (R i x - D i x)}) l (𝓝 0)) :
    ∃ K : ℝ, 0 < K ∧ Tendsto (fun i => (μ i).real
      {x | K < DensityEntropy.vonNeumann (C i x) - d * Real.log (χ i)}) l (𝓝 0) := by
  let t := min u v / 2
  have ht : 0 < t := half_pos (lt_min hu hv)
  have hsmall : ∀ᶠ i in l, 16 * χ i ^ (-(2*t)) ≤ 1 := by
    have H := ((tendsto_rpow_neg_atTop (by positivity : 0 < 2*t)).comp hχ).eventually_lt_const
      (by norm_num : (0:ℝ) < 1/16)
    filter_upwards [H] with i hi
    simp only [Function.comp_apply] at hi
    linarith
  refine ⟨12*(4+c/t), by positivity,?_⟩
  have H := ((hCR.add hRD).add (hnorm (1/2) (by norm_num)))
  simp only [zero_add] at H
  apply squeeze_zero' (Eventually.of_forall (fun _ => measureReal_nonneg)) _ H
  filter_upwards [hsmall] with i hi
  refine le_trans ?_ ((measureReal_union_le _ _).trans
    (add_le_add (measureReal_union_le _ _) le_rfl))
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [hC i, hD i] with x hx hy
  intro hx'
  change 12*(4+c/t) < DensityEntropy.vonNeumann (C i x) - d * Real.log (χ i) at hx'
  change (χ i ^ (-u) < frobeniusNorm (C i x-R i x) ∨
    χ i ^ (-v) < frobeniusNorm (R i x-D i x)) ∨ 1/2 < |frobeniusSq (D i x)-1|
  by_contra! bad
  have herr : frobeniusNorm (C i x - D i x) ≤ 2 * χ i ^ (-(2*t)) := by
    have HH := frobeniusNorm_add_le (C i x - R i x) (R i x - D i x)
    rw [show C i x - R i x + (R i x - D i x) = C i x - D i x by abel] at HH
    rw [two_mul]
    apply HH.trans
    exact add_le_add
      (bad.1.1.trans (Real.rpow_le_rpow_of_exponent_le (hχone i).le
        (by dsimp [t];linarith [min_le_left u v])))
      (bad.1.2.trans (Real.rpow_le_rpow_of_exponent_le (hχone i).le
        (by dsimp [t];linarith [min_le_right u v])))
  have hc' := bounded_continuity _ _ _ t c ht hc (hχone i) hi hx hy bad.2 herr (hdim i)
  have hr := (div_le_iff₀ (Real.log_pos (hχone i))).mp
    (vonNeumann_coefficient_le_of_rank _ _ d (hχone i) hd (hrank i x))
  linarith [(abs_le.mp hc').2]

#print axioms bounded_continuity
#print axioms bounded_squeeze
#print axioms upper_of_comparison
end
end ReflectedEntropy.WedgeTight
