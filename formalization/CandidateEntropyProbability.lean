import CandidateRenyiBounds

/-! # The moment/rank/small-ball sandwich with a random component norm

Unlike the canonical comparison, a general candidate norm need not tend to
its mean. A lower bound on its logarithmic scale is exactly what is needed.
-/
namespace ReflectedEntropy.CandidateEntropyProbability
noncomputable section
open Matrix MeasureTheory Filter ReflectedState DensityEntropy SingularValueMoments
  CandidateRenyiBounds
open scoped Topology
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]

theorem renyi_lower_of_moment (C : Matrix A B ℂ) (χ c d k ε : ℝ)
    (hχ : 1<χ) (hk : 1<k)
    (hN : χ^(-c-(k-1)*ε/(2*k)) ≤ frobeniusSq C)
    (hM : singularMoment C (2*k) ≤ χ^(-k*c-(k-1)*d+(k-1)*ε/2)) :
    d-ε ≤ DensityEntropy.renyi C k/Real.log χ := by
  have hχpos : 0<χ := zero_lt_one.trans hχ
  have hNpos : 0<frobeniusSq C := (Real.rpow_pos_of_pos hχpos _).trans_le hN
  have hC : C≠0 := (frobeniusSq_pos_iff C).mp hNpos
  have hMpos := MatrixEntropyAssembly.singularMoment_pos_of_ne_zero C (2*k) hC
  have hpow : χ^((-c-(k-1)*ε/(2*k))*k) ≤ frobeniusSq C^k := by
    rw [Real.rpow_mul hχpos.le]
    exact Real.rpow_le_rpow (Real.rpow_nonneg hχpos.le _) hN (by linarith)
  have HR : singularMoment C (2*k)/frobeniusSq C^k ≤ χ^(-(k-1)*(d-ε)) := by
    calc
      _ ≤ singularMoment C (2*k)/χ^((-c-(k-1)*ε/(2*k))*k) :=
        div_le_div_of_nonneg_left hMpos.le (Real.rpow_pos_of_pos hχpos _) hpow
      _ ≤ χ^(-k*c-(k-1)*d+(k-1)*ε/2)/χ^((-c-(k-1)*ε/(2*k))*k) :=
        div_le_div_of_nonneg_right hM (Real.rpow_nonneg hχpos.le _)
      _ = _ := by
        rw [← Real.rpow_sub hχpos]
        congr 1
        field_simp [(by linarith : k≠0)]
        ring
  have HL := Real.log_le_log (div_pos hMpos (Real.rpow_pos_of_pos hNpos _)) HR
  rw [Real.log_rpow hχpos] at HL
  have HE : DensityEntropy.renyi C k =
      -Real.log (singularMoment C (2*k)/frobeniusSq C^k)/(k-1) := by
    rw [DensityEntropy.renyi, renyiEntropy_eq_matrix_trace C k (by linarith),
      PhysicalMatrixEntropy.marginal_moment_eq_normalized_singularMoment C k (by linarith)]
    rw [show 1-k=-(k-1) by ring, div_neg]
    ring
  rw [HE]
  apply (le_div_iff₀ (Real.log_pos hχ)).mpr
  apply (le_div_iff₀ (sub_pos.mpr hk)).mpr
  nlinarith

variable {I : Type*} {Ω M N : I → Type*} [∀ i, MeasurableSpace (Ω i)]
  [∀ i, Fintype (M i)] [∀ i, Fintype (N i)] [∀ i, DecidableEq (M i)]

theorem integer_entropy_probability
    (μ : (i : I) → Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
    (l : Filter I) (χ : I → ℝ) (hχone : ∀ i, 1<χ i) (hχ : Tendsto χ l atTop)
    (C : (i : I) → Ω i → Matrix (M i) (N i) ℂ)
    (c d k K : ℝ) (hd : 0≤d) (hk : 1<k)
    (hrank : ∀ i x, ((C i x).rank : ℝ) ≤ χ i^d)
    (hint : ∀ i, Integrable (fun x => singularMoment (C i x) (2*k)) (μ i))
    (hmoment : ∀ i, (∫ x, singularMoment (C i x) (2*k) ∂μ i) ≤
      K*χ i^(-k*c-(k-1)*d))
    (hsmall : ∀ δ : ℝ, 0<δ → Tendsto (fun i => (μ i).real
      {x | frobeniusSq (C i x) ≤ χ i^(-c-δ)}) l (𝓝 0)) :
    ∀ ε : ℝ, 0<ε → Tendsto (fun i => (μ i).real {x |
      ε< |DensityEntropy.renyi (C i x) k/Real.log (χ i)-d|}) l (𝓝 0) := by
  intro ε hε
  have hδ : 0<(k-1)*ε/(2*k) := div_pos
    (mul_pos (sub_pos.mpr hk) hε) (by linarith)
  have hη : 0<(k-1)*ε/2 := div_pos (mul_pos (sub_pos.mpr hk) hε) (by norm_num)
  have htail (i : I) :
      (μ i).real {x | χ i^(-k*c-(k-1)*d+(k-1)*ε/2)<singularMoment (C i x) (2*k)} ≤
        K*χ i^(-((k-1)*ε/2)) := by
    have H := MomentTail.measure_gt_le_bound_div (μ i)
      (fun x => singularMoment (C i x) (2*k)) 1
      (χ i^(-k*c-(k-1)*d+(k-1)*ε/2)) (K*χ i^(-k*c-(k-1)*d))
      (fun x => singularMoment_nonneg _ _) (by simpa only [pow_one] using hint i)
      (Real.rpow_pos_of_pos (zero_lt_one.trans (hχone i)) _)
      (by simpa only [pow_one] using hmoment i)
    rw [pow_one] at H
    rw [mul_div_assoc K (χ i^(-k*c-(k-1)*d))
      (χ i^(-k*c-(k-1)*d+(k-1)*ε/2)),
      ← Real.rpow_sub (zero_lt_one.trans (hχone i))] at H
    have he : (-k*c-(k-1)*d)-(-k*c-(k-1)*d+(k-1)*ε/2) = -((k-1)*ε/2) := by ring
    simpa only [he] using H
  have HB (i : I) : (μ i).real {x |
      ε< |DensityEntropy.renyi (C i x) k/Real.log (χ i)-d|} ≤
      (μ i).real {x | frobeniusSq (C i x)≤χ i^(-c-(k-1)*ε/(2*k))} +
        K*χ i^(-((k-1)*ε/2)) := by
    have hset : {x | ε< |DensityEntropy.renyi (C i x) k/Real.log (χ i)-d|} ⊆
        {x | frobeniusSq (C i x)≤χ i^(-c-(k-1)*ε/(2*k))} ∪
        {x | χ i^(-k*c-(k-1)*d+(k-1)*ε/2)<singularMoment (C i x) (2*k)} := by
      intro x hx
      by_cases hNb : frobeniusSq (C i x)≤χ i^(-c-(k-1)*ε/(2*k))
      · exact Or.inl hNb
      by_cases hMb : χ i^(-k*c-(k-1)*d+(k-1)*ε/2)<singularMoment (C i x) (2*k)
      · exact Or.inr hMb
      have hN := (lt_of_not_ge hNb).le
      have hM := le_of_not_gt hMb
      have hlo := renyi_lower_of_moment (C i x) (χ i) c d k ε (hχone i) hk hN hM
      have hhi := (entropy_coefficient_bounds (C i x) k (χ i) d (by linarith)
        (hχone i) hd (hrank i x)).2
      simp only [entropy, if_neg (ne_of_gt hk)] at hhi
      change ε< |DensityEntropy.renyi (C i x) k/Real.log (χ i)-d| at hx
      rw [abs_of_nonpos (sub_nonpos.mpr hhi)] at hx
      exact False.elim (by linarith)
    exact (measureReal_mono hset (measure_ne_top _ _)).trans
      ((measureReal_union_le _ _).trans (add_le_add_left (htail i) _))
  have ht : Tendsto (fun i => K*χ i^(-((k-1)*ε/2))) l (𝓝 0) := by
    simpa only [mul_zero] using (((tendsto_rpow_neg_atTop hη).comp hχ).const_mul K)
  exact squeeze_zero (fun _ => measureReal_nonneg) HB
    (by simpa only [add_zero] using (hsmall _ hδ).add ht)

theorem all_positive_entropy_probability
    (μ : (i : I) → Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
    (l : Filter I) (χ : I → ℝ) (hχone : ∀ i, 1<χ i) (hχ : Tendsto χ l atTop)
    (C : (i : I) → Ω i → Matrix (M i) (N i) ℂ) (c d : ℝ) (hd : 0≤d)
    (hrank : ∀ i x, ((C i x).rank : ℝ)≤χ i^d)
    (hmoments : ∀ k : ℕ, 2≤k → ∃ K : ℝ,
      (∀ i, Integrable (fun x => singularMoment (C i x) (2*(k : ℝ))) (μ i)) ∧
      ∀ i, (∫ x, singularMoment (C i x) (2*(k : ℝ)) ∂μ i) ≤
        K*χ i^(-(k : ℝ)*c-((k : ℝ)-1)*d))
    (hsmall : ∀ δ : ℝ, 0<δ → Tendsto (fun i => (μ i).real
      {x | frobeniusSq (C i x)≤χ i^(-c-δ)}) l (𝓝 0)) (n : ℝ) (hn : 0<n) :
    ∀ ε : ℝ, 0<ε → Tendsto (fun i => (μ i).real {x |
      ε< |entropy (C i x) n/Real.log (χ i)-d|}) l (𝓝 0) := by
  obtain ⟨k, hk⟩ := exists_nat_ge (max 2 n)
  have hk2 : 2≤k := by exact_mod_cast (le_max_left 2 n).trans hk
  have hk2' : (2 : ℝ)≤(k : ℝ) := by exact_mod_cast hk2
  have hnk : n≤(k : ℝ) := (le_max_right 2 n).trans hk
  obtain ⟨K, hint, hmoment⟩ := hmoments k hk2
  have H := integer_entropy_probability μ l χ hχone hχ C c d k K hd (by linarith)
    hrank hint hmoment hsmall
  intro ε hε
  apply squeeze_zero (fun _ => measureReal_nonneg) _ (H ε hε)
  intro i
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro x hx
  have hlo := div_le_div_of_nonneg_right (integer_entropy_lower (C i x) n k hn hk2' hnk)
    (Real.log_pos (hχone i)).le
  have hhi := (entropy_coefficient_bounds (C i x) n (χ i) d hn (hχone i) hd (hrank i x)).2
  have hkhi := hlo.trans hhi
  change ε< |entropy (C i x) n/Real.log (χ i)-d| at hx
  change ε< |DensityEntropy.renyi (C i x) k/Real.log (χ i)-d|
  rw [abs_of_nonpos (sub_nonpos.mpr hhi)] at hx
  rw [abs_of_nonpos (sub_nonpos.mpr hkhi)]
  linarith

theorem all_positive_entropy_mean
    (μ : (i : I) → Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
    (l : Filter I) (χ : I → ℝ) (hχone : ∀ i, 1<χ i)
    (C : (i : I) → Ω i → Matrix (M i) (N i) ℂ) (hC : ∀ i, Measurable (C i))
    (d : ℝ) (hd : 0≤d) (hrank : ∀ i x, ((C i x).rank : ℝ)≤χ i^d)
    (n : ℝ) (hn : 0<n)
    (hp : ∀ ε : ℝ, 0<ε → Tendsto (fun i => (μ i).real {x |
      ε< |entropy (C i x) n/Real.log (χ i)-d|}) l (𝓝 0)) :
    Tendsto (fun i => ∫ x, |entropy (C i x) n/Real.log (χ i)-d| ∂μ i) l (𝓝 0) := by
  apply PhysicalNormalization.bounded_probability_limit_tendsto_mean_absolute_error
    μ l (fun i x => entropy (C i x) n/Real.log (χ i)) d d
  · intro i
    exact ((measurable_entropy n hn).comp (hC i)).div_const _
  · intro i x
    have H := entropy_coefficient_bounds (C i x) n (χ i) d hn (hχone i) hd (hrank i x)
    simpa only [abs_of_nonneg H.1] using H.2
  · exact hp

#print axioms renyi_lower_of_moment
#print axioms integer_entropy_probability
#print axioms all_positive_entropy_probability
#print axioms all_positive_entropy_mean
end
end ReflectedEntropy.CandidateEntropyProbability
