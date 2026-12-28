import CandidateNetworkEntropy
import GramTraceDistance

/-! # Finite effective descriptions: normalization and positive mixtures

A block-column purification gives the positive channel mixture without
identifying the physical channels with orthogonal marginal supports.
The auxiliary exactly-flat sectors are also defined as an explicit finite
probability spectrum; their identities are elementary finite sums.
-/
namespace ReflectedEntropy.CandidateEffectiveDescription
noncomputable section
open Matrix MeasureTheory ReflectedState CandidateRenyiBounds SchattenInequalities
open scoped BigOperators
attribute [local instance] Classical.propDecidable Classical.decEq
set_option maxHeartbeats 800000
set_option maxRecDepth 12000
set_option linter.unusedSectionVars false
variable {A B K : Type*} [Fintype A] [Fintype B] [Fintype K]

theorem entropy_smul (C : Matrix A B ℂ) (z : ℂ) (hz : z≠0) (n : ℝ) (hn : 0<n) :
    entropy (z • C) n=entropy C n := by
  unfold entropy
  split_ifs
  · exact VonNeumannNormalization.vonNeumann_smul z hz C
  · exact ReflectedEntropyNormalization.renyi_smul z hz C n hn

/-- Keep the candidate label in an auxiliary purification register. -/
def blocks (D : K → Matrix A B ℂ) : Matrix A (K×B) ℂ := fun a ub => D ub.1 a ub.2

def embed (w : K) (F : Matrix A B ℂ) : Matrix A (K×B) ℂ :=
  fun a ub => if ub.1=w then F a ub.2 else 0

theorem blocks_gram (D : K → Matrix A B ℂ) :
    blocks D * (blocks D)ᴴ=∑ u, D u*(D u)ᴴ := by
  ext a c
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, blocks,
    Fintype.sum_prod_type, Matrix.sum_apply]

theorem blocks_frobeniusSq (D : K → Matrix A B ℂ) :
    frobeniusSq (blocks D)=∑ u, frobeniusSq (D u) := by
  unfold frobeniusSq blocks
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_comm]

theorem embed_gram (w : K) (F : Matrix A B ℂ) :
    embed w F * (embed w F)ᴴ=F*Fᴴ := by
  ext a c
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, embed, Fintype.sum_prod_type]

theorem embed_frobeniusSq (w : K) (F : Matrix A B ℂ) :
    frobeniusSq (embed w F)=frobeniusSq F := by
  simp [frobeniusSq, embed, Fintype.sum_prod_type, apply_ite]

theorem embed_marginal (w : K) (F : Matrix A B ℂ) :
    marginal (embed w F)=marginal F := by
  rw [marginal, embed_gram, embed_frobeniusSq, marginal]

/-- An exact identity, without independence or orthogonality hypotheses. -/
theorem blocks_error (D : K → Matrix A B ℂ) (w : K) (F : Matrix A B ℂ) :
    frobeniusSq (blocks D-embed w F)=
      frobeniusSq (D w-F)+∑ u ∈ Finset.univ.erase w, frobeniusSq (D u) := by
  have he : blocks D-embed w F=blocks (fun u => if u=w then D u-F else D u) := by
    ext a ub
    by_cases h : ub.1=w <;> simp [blocks, embed, h]
  rw [he, blocks_frobeniusSq, ← Finset.sum_erase_add _ _ (Finset.mem_univ w)]
  simp only [if_pos rfl]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro u hu
  rw [if_neg (Finset.mem_erase.mp hu).1]

/-- The normalized Gram of the block purification is exactly the positive
mixture, including its common zero-denominator convention. -/
theorem blocks_marginal (D : K → Matrix A B ℂ) :
    marginal (blocks D)=((∑ u, frobeniusSq (D u))⁻¹ : ℝ) •
      (∑ u, D u*(D u)ᴴ) := by
  rw [marginal, blocks_gram, blocks_frobeniusSq]

/-- Combining the canonical comparison and the total competitor weight is
sufficient; no estimate on individual cross terms is required. -/
theorem mean_blocks_error {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (D : K → Ω → Matrix A B ℂ) (w : K) (F : Ω → Matrix A B ℂ)
    (hD : ∀ u, Integrable (fun x => frobeniusSq (D u x)) μ)
    (hF : Integrable (fun x => frobeniusSq (D w x-F x)) μ)
    (δ : ℝ) (hcomp : (∫ x, frobeniusSq (D w x-F x) ∂μ)≤4*δ)
    (hweight : (∑ u ∈ Finset.univ.erase w, ∫ x, frobeniusSq (D u x) ∂μ)≤δ) :
    (∫ x, frobeniusSq (blocks (fun u => D u x)-embed w (F x)) ∂μ)≤5*δ := by
  simp_rw [blocks_error]
  rw [integral_add hF (integrable_finset_sum _ (fun u _ => hD u)),
    integral_finset_sum _ (fun u _ => hD u)]
  linarith

/-- Pointwise normalized trace-distance estimate for the positive mixture. -/
theorem mixture_trace_distance (D : K → Matrix A B ℂ) (w : K) (F : Matrix A B ℂ)
    (hD : blocks D≠0) (hF : F≠0) :
    EntropyContinuity.hermitianTraceNorm (marginal (blocks D)-marginal F)≤
      4*Real.sqrt (frobeniusSq (D w-F)+∑ u ∈ Finset.univ.erase w, frobeniusSq (D u)) /
        frobeniusNorm F := by
  have he : embed w F≠0 := by
    intro hz
    apply hF
    ext a b
    have H := congrFun (congrFun hz a) (w,b)
    simpa [embed] using H
  have H := GramTraceDistance.marginal_traceNorm_sub_le_relative (blocks D) (embed w F) hD he
  simpa only [embed_marginal, frobeniusNorm, blocks_error, embed_frobeniusSq] using H

section FlatSectors
variable (d : K → ℕ) (p : K → ℝ)

def sectorSpectrum (q : Sigma (fun u => Fin (d u))) : ℝ := p q.1/(d q.1 : ℝ)

theorem sectorSpectrum_nonneg (hp : ∀ u, 0≤p u) (q) : 0≤sectorSpectrum d p q :=
  div_nonneg (hp _) (Nat.cast_nonneg _)

theorem sectorSpectrum_sum (hd : ∀ u, 0<d u) (hp : ∑ u, p u=1) :
    (∑ q, sectorSpectrum d p q)=1 := by
  rw [Fintype.sum_sigma]
  simp only [sectorSpectrum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  convert hp using 1
  apply Finset.sum_congr rfl
  intro u _
  have h : (d u : ℝ)≠0 := Nat.cast_ne_zero.mpr (hd u).ne'
  field_simp

theorem sectorSpectrum_moment (hd : ∀ u, 0<d u) (hp : ∀ u, 0≤p u) (n : ℝ) :
    (∑ q, (sectorSpectrum d p q)^n)=∑ u, (p u)^n*(d u : ℝ)^(1-n) := by
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro u _
  have h : (0 : ℝ)<d u := Nat.cast_pos.mpr (hd u)
  simp only [sectorSpectrum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Real.div_rpow (hp u) h.le, Real.rpow_sub h, Real.rpow_one]
  ring

theorem sectorSpectrum_entropy (hd : ∀ u, 0<d u) (hp : ∀ u, 0<p u) :
    (∑ q, -(sectorSpectrum d p q)*Real.log (sectorSpectrum d p q))=
      (∑ u, -(p u)*Real.log (p u))+∑ u, p u*Real.log (d u : ℝ) := by
  rw [← Finset.sum_add_distrib, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro u _
  have h : (0 : ℝ)<d u := Nat.cast_pos.mpr (hd u)
  simp only [sectorSpectrum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Real.log_div (hp u).ne' h.ne']
  field_simp
  ring
/-- Substitution of the geometric weights gives the replica envelope exactly. -/
theorem geometric_sector_moment (gap a : K → ℝ) (χ Z n : ℝ)
    (hχ : 0<χ) (hZ : 0<Z) (hd : ∀ u, (d u : ℝ)=χ^(2*a u))
    (hdpos : ∀ u, 0<d u) :
    (∑ q, (sectorSpectrum d (fun u => χ^(-gap u)/Z) q)^n)=
      (∑ u, χ^(-ReflectedEntropy.replicaCost n (gap u) (a u)))/Z^n := by
  rw [sectorSpectrum_moment d _ hdpos
    (fun u => (div_pos (Real.rpow_pos_of_pos hχ _) hZ).le)]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro u _
  rw [Real.div_rpow (Real.rpow_nonneg hχ.le _) hZ.le, hd,
    ← Real.rpow_mul hχ.le, ← Real.rpow_mul hχ.le]
  rw [div_mul_eq_mul_div, ← Real.rpow_add hχ]
  congr 2
  unfold ReflectedEntropy.replicaCost
  ring

end FlatSectors

#print axioms entropy_smul
#print axioms blocks_gram
#print axioms blocks_frobeniusSq
#print axioms embed_gram
#print axioms embed_frobeniusSq
#print axioms embed_marginal
#print axioms blocks_error
#print axioms blocks_marginal
#print axioms mean_blocks_error
#print axioms mixture_trace_distance
#print axioms sectorSpectrum_nonneg
#print axioms sectorSpectrum_sum
#print axioms sectorSpectrum_moment
#print axioms sectorSpectrum_entropy
#print axioms geometric_sector_moment
end
end ReflectedEntropy.CandidateEffectiveDescription
