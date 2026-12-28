import WedgeHolder
import PurificationFamilyApprox

/-! # Dimension-independent relative overlap with the cut state -/
namespace ReflectedEntropy.WedgeOverlap
noncomputable section
open Matrix ReflectedState PurificationFamilyApprox
open scoped BigOperators Matrix.L2OpNorm ComplexOrder Topology
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false

theorem scalar_weight (ε : ℝ) (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ ∀ r s x y z u : ℝ, 0 < r → 0 < s →
    |x/r-1| ≤ t → |y/r-1| ≤ t → |z/s-1| ≤ t → |u-x| ≤ t*x →
    0 < y ∧ 0 < z ∧ |u^2/(y*z)/(r/s)-1| ≤ ε := by
  have hc : ContinuousAt (fun p : ℝ × ℝ × ℝ => p.1^2/(p.2.1*p.2.2)) (1,1,1) := by
    fun_prop (disch := norm_num)
  obtain ⟨δ,hδ,H⟩ := Metric.continuousAt_iff.mp hc ε hε
  let t := min (δ/4) (1/4)
  have ht : 0 < t := lt_min (by linarith) (by norm_num)
  have ht' : t ≤ 1/4 := min_le_right _ _
  have htδ : 3*t < δ := by linarith [show t ≤ δ/4 from min_le_left _ _]
  refine ⟨t,ht,?_⟩
  intro r s x y z u hr hs hx hy hz hu
  have h' (a b : ℝ) (hb : 0 < b) (h : |a/b-1| ≤ t) : 0 < a ∧ a < 2*b := by
    obtain ⟨hl,hr'⟩ := abs_le.mp h
    exact ⟨(div_pos_iff_of_pos_right hb).mp (by linarith),
      (div_lt_iff₀ hb).mp (by linarith)⟩
  have hy' := (h' _ _ hr hy).1
  have hz' := (h' _ _ hs hz).1
  have hx' := (h' _ _ hr hx).2
  have hu' : |u/r-1| < δ := by
    have ht'' : |u/r-x/r| ≤ 2*t := by
      rw [← sub_div,abs_div,abs_of_pos hr,div_le_iff₀ hr]
      nlinarith
    exact (abs_sub_le (u/r) (x/r) 1).trans_lt (by linarith)
  have hh : dist (u/r,y/r,z/s) (1,1,1) < δ := by
    simp only [Prod.dist_eq,Real.dist_eq,max_lt_iff]
    exact ⟨hu',by linarith,by linarith⟩
  have h := H hh
  simp only [Real.dist_eq,one_pow,mul_one,div_one] at h
  have eq : u^2/(y*z)/(r/s) = (u/r)^2/(y/r*(z/s)) := by field_simp; ring
  exact ⟨hy',hz',by rw [eq];exact h.le⟩

variable {I : Type*} {A K L : I → Type*}
    [∀ i, Fintype (A i)] [∀ i, Fintype (K i)] [∀ i, Fintype (L i)]
    [∀ i, DecidableEq (A i)] [∀ i, DecidableEq (K i)] [∀ i, DecidableEq (L i)]
    [∀ i, Nonempty (K i)] [∀ i, Nonempty (L i)]

theorem uniform_weight (a : ℝ) (ha : 0 < a) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (i : I) (T : Matrix (A i) (K i) ℂ) (M : Matrix (A i) (L i) ℂ),
      ‖Tᴴ*T-1‖ ≤ δ → ‖Mᴴ*M-1‖ ≤ δ → Supported (T*Tᴴ) (M*Mᴴ) →
      let X := cfc (fun x : ℝ => x ^ a) (T*Tᴴ)
      0 < frobeniusSq X ∧ 0 < frobeniusSq (M*Mᴴ) ∧
      |weight X (M*Mᴴ) / ((Fintype.card (K i) : ℝ) / Fintype.card (L i)) - 1| ≤ ε := by
  obtain ⟨t,ht,H⟩ := scalar_weight ε hε
  obtain ⟨r,hr,_,hr'⟩ := normalization_uniform (A := A) (B := K) (a/2) (by positivity) t ht
  obtain ⟨s,hs,_,hs'⟩ := normalization_uniform (A := A) (B := K) a ha t ht
  obtain ⟨u,hu,_,hu'⟩ := normalization_uniform (A := A) (B := L) 1 (by norm_num) t ht
  refine ⟨min (min r s) (min u t),by positivity,?_⟩
  intro i T M hf hg hb
  obtain ⟨⟨hf₁,hf₂⟩,_⟩ := le_min_iff.mp hf |>.imp_left le_min_iff.mp
  obtain ⟨_,⟨hg₁,hg₂⟩⟩ := le_min_iff.mp hg |>.imp_right le_min_iff.mp
  have hh := hu' i M hg₁
  rw [show (fun x : ℝ => x ^ (1:ℝ)) = id by ext; simp,
    show cfc (id : ℝ → ℝ) (M*Mᴴ) = M*Mᴴ from cfc_id ℝ (M*Mᴴ) (posSemidef_self_mul_conjTranspose M).isHermitian] at hh
  have ht' := trace_on_range (posSemidef_self_mul_conjTranspose T) M hb a ha
  dsimp only at ht' ⊢
  unfold weight
  apply H _ _ (trace (cfc (fun x : ℝ => x^a) (T*Tᴴ))).re _ _ _ (by positivity) (by positivity)
    (by rw [trace_power];exact hr' i T hf₁) (hs' i T hf₂) hh
  apply ht'.trans
  apply mul_le_mul_of_nonneg_right hg₂
  rw [trace_power]
  exact frobeniusSq_nonneg _

#print axioms uniform_weight
end
end ReflectedEntropy.WedgeOverlap
