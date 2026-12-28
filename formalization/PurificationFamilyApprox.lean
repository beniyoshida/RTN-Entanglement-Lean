import GramSupportFlatness
import RandomApproximation

/-! # Dimension-uniform purification approximation on actual cut matrices -/

namespace ReflectedEntropy.PurificationFamilyApprox
noncomputable section
open Matrix MeasureTheory Filter ReflectedState SchattenInequalities
open scoped Topology Matrix.L2OpNorm ComplexOrder

variable {I : Type*} {A B : I → Type*}
    [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    [∀ i, DecidableEq (A i)] [∀ i, DecidableEq (B i)] [∀ i, Nonempty (B i)]

def normalizedError (a : ℝ) (J : ℕ) (i : I) (T : Matrix (A i) (B i) ℂ) : ℝ :=
  frobeniusNorm (((Real.sqrt (Fintype.card (B i)))⁻¹ : ℂ) •
    (cfc (fun x : ℝ => x ^ a) (T * Tᴴ) -
      cfc (PurificationTaylor.scalarPolynomial a J).eval (T * Tᴴ)))

/-- The constant and radius precede both the family index and matrix size. -/
theorem normalized_error_uniform (a : ℝ) (ha : 0 < a) (J : ℕ) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ δ < 1 ∧
      ∀ (i : I) (T : Matrix (A i) (B i) ℂ) (t : ℝ),
        0 ≤ t → t < δ → ‖Tᴴ * T - 1‖ ≤ t →
          normalizedError a J i T ≤ C * t ^ (J + 1) := by
  obtain ⟨C, δ, hC, hδ, hδhalf, H⟩ := PurificationTaylor.scalarPolynomial_error_bound a J
  refine ⟨C, δ, hC, hδ, hδhalf.trans_lt (by norm_num), ?_⟩
  intro i T t ht htδ hT
  have hflat : ‖Tᴴ * T - 1‖ < 1 := hT.trans_lt (htδ.trans (hδhalf.trans_lt (by norm_num)))
  have hrank := GramSupportFlatness.rank_left_gram_of_flat T hflat
  have hs : 0 < Real.sqrt (Fintype.card (B i)) :=
    Real.sqrt_pos.mpr (by exact_mod_cast Fintype.card_pos (α := B i))
  have he := MatrixPurificationApprox.purification_polynomial_error_of_scalar_bound
    a ha J C δ hC.le H (T * Tᴴ) (Matrix.posSemidef_self_mul_conjTranspose T).isHermitian
    t ht htδ (fun j hj => (GramSupportFlatness.nonzero_left_gram_eigenvalue_flat T j hj).trans hT)
  rw [hrank] at he
  dsimp only [normalizedError]
  rw [frobeniusNorm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
  calc
    _ ≤ (Real.sqrt (Fintype.card (B i)))⁻¹ *
        (Real.sqrt (Fintype.card (B i)) * (C * t ^ (J + 1))) :=
      mul_le_mul_of_nonneg_left he (inv_nonneg.mpr hs.le)
    _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]

variable {Ω : I → Type*} [∀ i, MeasurableSpace (Ω i)]

/-- A decaying operator-flat threshold gives an arbitrarily high polynomial
approximation rate by increasing the actual Taylor polynomial degree. -/
theorem normalized_error_power_tight
    (ν : (i : I) → Measure (Ω i)) [∀ i, IsProbabilityMeasure (ν i)]
    (l : Filter I) (χ : I → ℝ) (T : (i : I) → Ω i → Matrix (A i) (B i) ℂ)
    (a : ℝ) (ha : 0 < a) (J : ℕ) (α : ℝ) (hα : 0 < α)
    (hχ : Tendsto χ l atTop) (hχpos : ∀ i, 0 < χ i)
    (hflat : Tendsto (fun i => (ν i).real {ω |
      χ i ^ (-α) < ‖(T i ω)ᴴ * T i ω - 1‖}) l (𝓝 0)) :
    RandomApproximation.PowerTight ν l χ (fun i ω => normalizedError a J i (T i ω))
      (α * (J + 1)) := by
  obtain ⟨C, δ, hC, hδ, _hδone, H⟩ := normalized_error_uniform (A := A) (B := B) a ha J
  intro ε hε
  refine ⟨C, hC, ?_⟩
  have hsmall : ∀ᶠ i in l, χ i ^ (-α) < δ :=
    ((tendsto_rpow_neg_atTop hα).comp hχ).eventually (eventually_lt_nhds hδ)
  have hprob : ∀ᶠ i in l,
      (ν i).real {ω | χ i ^ (-α) < ‖(T i ω)ᴴ * T i ω - 1‖} ≤ ε :=
    (hflat.eventually (eventually_lt_nhds hε)).mono (fun _ h => h.le)
  filter_upwards [hsmall, hprob] with i hi hprob
  apply (measureReal_mono (show {ω | C * χ i ^ (-(α * (J + 1))) <
      normalizedError a J i (T i ω)} ⊆
      {ω | χ i ^ (-α) < ‖(T i ω)ᴴ * T i ω - 1‖} from ?_)).trans hprob
  intro ω hω
  by_contra hn
  have he := H i (T i ω) (χ i ^ (-α)) (Real.rpow_nonneg (hχpos i).le _) hi (le_of_not_gt hn)
  have hp : (χ i ^ (-α)) ^ (J + 1) = χ i ^ (-(α * (J + 1))) := by
    rw [← Real.rpow_mul_natCast (hχpos i).le]
    congr 1
    push_cast
    ring
  rw [hp] at he
  exact (not_lt_of_ge he) hω

/-- Dimension-uniform normalization uses full rank only on the flat event. -/
theorem normalization_uniform (a : ℝ) (ha : 0 < a) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ (i : I) (T : Matrix (A i) (B i) ℂ),
      ‖Tᴴ * T - 1‖ ≤ δ →
      |frobeniusSq (cfc (fun x : ℝ => x ^ a) (T * Tᴴ)) / Fintype.card (B i) - 1| ≤ ε := by
  have hc : ContinuousAt (fun x : ℝ => (x ^ a) ^ 2) 1 :=
    ((Real.continuous_rpow_const ha.le).pow 2).continuousAt
  obtain ⟨r, hr, H⟩ := Metric.continuousAt_iff.mp hc ε hε
  let δ : ℝ := min (r / 2) (1 / 2)
  have hδ : 0 < δ := lt_min (half_pos hr) (by norm_num)
  have hδone : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  refine ⟨δ, hδ, hδone, ?_⟩
  intro i T hT
  have hrank := GramSupportFlatness.rank_left_gram_of_flat T (hT.trans_lt hδone)
  have hpos : 0 < (T * Tᴴ).rank := by rw [hrank]; exact Fintype.card_pos
  have he := MatrixPurificationApprox.support_average_square_error
    (Matrix.posSemidef_self_mul_conjTranspose T).isHermitian (fun x : ℝ => x ^ a)
    (Real.zero_rpow ha.ne') hpos ε (by
      intro j hj
      have hx : dist ((Matrix.posSemidef_self_mul_conjTranspose T).isHermitian.eigenvalues j) 1 < r := by
        rw [Real.dist_eq]
        exact ((GramSupportFlatness.nonzero_left_gram_eigenvalue_flat T j hj).trans hT).trans_lt
          ((min_le_left _ _).trans_lt (by linarith))
      simpa only [Real.dist_eq, Real.one_rpow, one_pow] using (H hx).le)
  simpa only [hrank] using he

theorem normalization_tendsto_probability
    (ν : (i : I) → Measure (Ω i)) [∀ i, IsProbabilityMeasure (ν i)]
    (l : Filter I) (T : (i : I) → Ω i → Matrix (A i) (B i) ℂ)
    (a : ℝ) (ha : 0 < a)
    (hflat : ∀ δ : ℝ, 0 < δ → Tendsto (fun i => (ν i).real
      {ω | δ < ‖(T i ω)ᴴ * T i ω - 1‖}) l (𝓝 0)) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun i => (ν i).real {ω |
      ε < |frobeniusSq (cfc (fun x : ℝ => x ^ a) (T i ω * (T i ω)ᴴ)) /
        Fintype.card (B i) - 1|}) l (𝓝 0) := by
  obtain ⟨δ, hδ, _hδone, H⟩ := normalization_uniform (A := A) (B := B) a ha ε hε
  apply squeeze_zero (fun _ => measureReal_nonneg) (fun i => ?_) (hflat δ hδ)
  apply measureReal_mono ?_ (measure_ne_top _ _)
  intro ω hω
  by_contra hn
  exact (not_lt_of_ge (H i (T i ω) (le_of_not_gt hn))) hω

section Realigned
variable {P Q K : I → Type*}
    [∀ i, Fintype (P i)] [∀ i, Fintype (Q i)] [∀ i, Fintype (K i)]
    [∀ i, DecidableEq (P i)] [∀ i, DecidableEq (Q i)] [∀ i, DecidableEq (K i)]
    [∀ i, Nonempty (K i)]

def realignedPower (a : ℝ) (i : I) (T : Matrix (P i × Q i) (K i) ℂ) :
    Matrix (P i × P i) (Q i × Q i) ℂ :=
  Realignment.realign (((Real.sqrt (Fintype.card (K i)))⁻¹ : ℂ) •
    cfc (fun x : ℝ => x ^ a) (T * Tᴴ))

def realignedPolynomial (a : ℝ) (J : ℕ) (i : I) (T : Matrix (P i × Q i) (K i) ℂ) :
    Matrix (P i × P i) (Q i × Q i) ℂ :=
  Realignment.realign (((Real.sqrt (Fintype.card (K i)))⁻¹ : ℂ) •
    cfc (PurificationTaylor.scalarPolynomial a J).eval (T * Tᴴ))

omit [∀ i, DecidableEq (K i)] [∀ i, Nonempty (K i)] in
theorem realigned_schatten_error_le (a : ℝ) (J : ℕ) (i : I)
    (T : Matrix (P i × Q i) (K i) ℂ) (p : ℝ) (hp : 2 ≤ p) :
    |schatten (realignedPower a i T) p - schatten (realignedPolynomial a J i T) p| ≤
      normalizedError (A := fun i => P i × Q i) (B := K) a J i T := by
  apply (SchattenTriangle.abs_schatten_sub_le_frobenius _ _ p hp).trans_eq
  have he : realignedPower a i T - realignedPolynomial a J i T =
      Realignment.realign (((Real.sqrt (Fintype.card (K i)))⁻¹ : ℂ) •
        (cfc (fun x : ℝ => x ^ a) (T * Tᴴ) -
          cfc (PurificationTaylor.scalarPolynomial a J).eval (T * Tᴴ))) := by
    ext r c
    simp only [realignedPower, realignedPolynomial, Realignment.realign,
      Matrix.sub_apply, Matrix.smul_apply, smul_sub]
  rw [he, frobeniusNorm, frobeniusSq_realign]
  rfl

theorem realigned_schatten_error_power_tight
    (ν : (i : I) → Measure (Ω i)) [∀ i, IsProbabilityMeasure (ν i)]
    (l : Filter I) (χ : I → ℝ) (T : (i : I) → Ω i → Matrix (P i × Q i) (K i) ℂ)
    (a : ℝ) (ha : 0 < a) (J : ℕ) (α : ℝ) (hα : 0 < α)
    (hχ : Tendsto χ l atTop) (hχpos : ∀ i, 0 < χ i)
    (hflat : Tendsto (fun i => (ν i).real {ω |
      χ i ^ (-α) < ‖(T i ω)ᴴ * T i ω - 1‖}) l (𝓝 0))
    (p : ℝ) (hp : 2 ≤ p) :
    RandomApproximation.PowerTight ν l χ (fun i ω =>
      |schatten (realignedPower a i (T i ω)) p -
        schatten (realignedPolynomial a J i (T i ω)) p|) (α * (J + 1)) := by
  have H := normalized_error_power_tight (A := fun i => P i × Q i) (B := K)
    ν l χ T a ha J α hα hχ hχpos hflat
  intro ε hε
  obtain ⟨C, hC, HC⟩ := H ε hε
  refine ⟨C, hC, HC.mono ?_⟩
  intro i hi
  apply le_trans (measureReal_mono ?_) hi
  intro ω hω
  exact hω.trans_le (realigned_schatten_error_le a J i (T i ω) p hp)

end Realigned

#print axioms normalized_error_uniform
#print axioms normalized_error_power_tight
#print axioms normalization_uniform
#print axioms normalization_tendsto_probability
#print axioms realigned_schatten_error_le
#print axioms realigned_schatten_error_power_tight

end
end ReflectedEntropy.PurificationFamilyApprox
