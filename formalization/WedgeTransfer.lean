import WedgeTight

/-! # Passing fixed-confidence bounds through the Taylor approximation and normalization -/
namespace ReflectedEntropy.WedgeTight
noncomputable section
open MeasureTheory Filter Matrix ReflectedState SchattenInequalities
open scoped Topology
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
variable {I : Type*} {Ω : I → Type*} [∀ i, MeasurableSpace (Ω i)]
    {μ : (i : I) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    {l : Filter I} {χ : I → ℝ}

open RandomApproximation

theorem transfer_upper {X Y : ∀ i, Ω i → ℝ} {s β : ℝ}
    (hχone : ∀ i, 1 < χ i) (hβ : s < β)
    (hX : PowerTight μ l χ X s)
    (herr : PowerTight μ l χ (fun i x => |Y i x-X i x|) β) :
    PowerTight μ l χ Y s := by
  intro ε hε
  obtain ⟨b,hb,H⟩ := hX _ (half_pos hε)
  obtain ⟨C,hC,G⟩ := herr _ (half_pos hε)
  refine ⟨b+C,by positivity,?_⟩
  filter_upwards [H,G] with i hi gi
  have ht := Real.rpow_le_rpow_of_exponent_le (hχone i).le (neg_le_neg hβ.le)
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans
    ((add_le_add hi gi).trans (le_of_eq (add_halves ε))))
  intro x hx
  simp only [Set.mem_union,Set.mem_setOf_eq] at hx ⊢
  by_contra! bad
  linarith [(abs_le.mp bad.2).2, mul_le_mul_of_nonneg_left ht hC.le]

theorem renyi_lower {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    (Z : Matrix A B ℂ) (n s χ b : ℝ) (hn : 1 < n) (hc : 1 < χ)
    (hb : 0 < b) (h2 : schatten Z (2*n) ≤ b*χ^(-s))
    (h3 : |frobeniusSq Z - 1| ≤ 1/2) :
    2*n*s/(n-1) * Real.log χ - (2*n/(n-1) * |Real.log b| + n/(n-1)) ≤
      DensityEntropy.renyi Z n := by
  have hχ := zero_lt_one.trans hc
  have hz := (frobeniusSq_pos_iff Z).mp (by linarith [(abs_le.mp h3).1])
  have hu := Real.log_le_log (MatrixEntropyAssembly.schatten_pos_of_ne_zero Z (2*n) hz) h2
  rw [Real.log_mul hb.ne' (Real.rpow_pos_of_pos hχ _).ne',Real.log_rpow hχ] at hu
  have hnorm := PhysicalNormalization.abs_log_le_one_of_near_one _ h3
  have he : DensityEntropy.renyi Z n - 2*n*s/(n-1) * Real.log χ =
      2*n/(n-1) * (-(Real.log (schatten Z (2*n)) + s*Real.log χ)) +
      n/(n-1)*Real.log (frobeniusSq Z) := by
    have hh := MatrixEntropyAssembly.renyi_eq_log_schatten_add_correction Z n χ hn hc
    rw [(div_eq_iff (Real.log_pos hc).ne').mp hh]
    field_simp [(Real.log_pos hc).ne', (sub_pos.mpr hn).ne']
    ring
  have hn' : 0 < n := by linarith
  have hn1 := sub_pos.mpr hn
  have h1 := mul_le_mul_of_nonneg_left (hu.trans
    (show Real.log b + -s * Real.log χ ≤ |Real.log b| + -s * Real.log χ
      from add_le_add (le_abs_self _) le_rfl)) (by positivity : 0 ≤ 2*n/(n-1))
  have h2' := mul_le_mul_of_nonneg_left (abs_le.mp hnorm).1 (by positivity : 0 ≤ n/(n-1))
  linarith

theorem transfer_entropy {A B : I → Type*} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    [∀ i, DecidableEq (A i)] (Z : ∀ i, Ω i → Matrix (A i) (B i) ℂ)
    (n s : ℝ) (hn : 1 < n) (hc : ∀ i, 1 < χ i)
    (hX : PowerTight μ l χ (fun i x => schatten (Z i x) (2*n)) s)
    (hT : Tendsto (fun i => (μ i).real {x | 1/2 < |frobeniusSq (Z i x)-1|}) l (𝓝 0)) :
    LowerBound μ l χ (fun i x => DensityEntropy.renyi (Z i x) n) (2*n*s/(n-1)) := by
  intro ε hε
  obtain ⟨b,hb,H⟩ := hX _ (half_pos hε)
  have hn' : 0 < n := by linarith
  have hn1 := sub_pos.mpr hn
  refine ⟨2*n/(n-1)*|Real.log b| + n/(n-1),by positivity,?_⟩
  filter_upwards [H,hT.eventually_lt_const (half_pos hε)] with i hi gi
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans
    ((add_le_add hi gi.le).trans (le_of_eq (add_halves ε))))
  intro x hx
  simp only [Set.mem_union, Set.mem_setOf_eq] at hx ⊢
  by_contra! bad
  exact (not_lt_of_ge (renyi_lower _ n s _ b hn (hc i) hb bad.1 bad.2)) hx

#print axioms transfer_upper
#print axioms renyi_lower
#print axioms transfer_entropy
end
end ReflectedEntropy.WedgeTight
