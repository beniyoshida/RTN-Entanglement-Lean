import EFGraphReplica

/-! Gaussian moments of the raw two-copy swap contraction. -/
namespace EntanglementOfFormation
noncomputable section
open Equiv Matrix MeasureTheory ReflectedEntropy TensorContractions TensorNetworkWick
  GraphBoundarySewing CutGramPhysicalEffective UnequalReplicaEnsemble
  PermutationLength PermutationCoarea
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 400000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 100000

variable {V E : Type*} [Fintype E] (ends : E → V × V) (d : E → ℕ)
  (A B C : Finset V) (w : E → ℝ) {r : ℕ}

def Q : ℝ := ∏ e, (d e : ℝ)

theorem slot_card (r : ℕ) : Fintype.card (Slot r) = 2 * r := by
  simp [Slot, Nat.mul_comm]

theorem wick_denominator (r : ℕ) :
    (∏ e, (d e : ℂ) ^ Fintype.card (Slot r)) = ((Q d ^ (2 * r) : ℝ) : ℂ) := by
  simp only [slot_card, ← Finset.prod_pow, Q, Complex.ofReal_pow,
    Complex.ofReal_prod, Complex.ofReal_natCast]

theorem graphEnergy_eq_permutationEnergy {I : Type*} [Fintype I] [de : DecidableEq I] (σ : V → Perm I) :
    graphEnergy ends w σ = permutationEnergy ends w σ := by
  have hd : de = (fun a b : I => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  subst de
  unfold graphEnergy permutationEnergy
  apply Finset.sum_congr rfl
  intro e _
  rw [cayleyDistance_symm]

abbrev Pinned (r : ℕ) := {σ : V → Perm (Slot r) //
  ∀ v, bulkMask A B C v = false → σ v = vertexTwist A B (swapPairs r) 1 (advance r) v}

variable [Fintype V]

/-- No rescaling of the boundary amplitude. -/
def rawK (x : (v : V) → LocalIndex ends d v → Bool → ℝ) :=
  K (boundaryMatrix ends d (bulkMask A B C) (terminalRegion (bulkMask A B C) A B) x)

-- TensorContractions gives classical decidability higher priority.
section
attribute [local instance 2000] Classical.propDecidable
private def wickIndices (v : V) : Fintype (LocalIndex ends d v) := inferInstance
end

private theorem ensemble_eq :
    tensorEnsemble (LocalIndex ends d) =
      @tensorEnsemble V _ (LocalIndex ends d) (wickIndices ends d) := by
  exact congrArg (@tensorEnsemble V _ (LocalIndex ends d)) (Subsingleton.elim _ _)

theorem trace_K_integrable (hr : 0 < r) :
    Integrable (fun x => trace (rawK ends d A B C x ^ r))
      (tensorEnsemble (LocalIndex ends d)) := by
  simp_rw [rawK, trace_K_boundaryObservable hr]
  rw [ensemble_eq]
  exact boundaryReplicaObservable_integrable _ _ _ _

theorem trace_K_re_integrable (hr : 0 < r) :
    Integrable (fun x => (trace (rawK ends d A B C x ^ r)).re)
      (tensorEnsemble (LocalIndex ends d)) :=
  (trace_K_integrable ends d A B C hr).re

theorem gaussian_wick (hr : 0 < r) (χ : ℝ) (hχ : 0 < χ)
    (hd : ∀ e, (d e : ℝ) = χ ^ w e) :
    (∫ x, (trace (rawK ends d A B C x ^ r)).re ∂tensorEnsemble (LocalIndex ends d)) /
      Q d ^ (2 * r) =
      ∑ σ : Pinned A B C r, χ ^ (-graphEnergy ends w σ.val) := by
  have h := boundaryReplicaObservable_flat_wick ends d (bulkMask A B C)
    (vertexTwist A B (swapPairs r) 1 (advance r)) w χ hχ hd
  rw [wick_denominator] at h
  have hi := integral_re (trace_K_integrable ends d A B C hr)
  simp only [RCLike.re_eq_complex_re] at hi
  rw [hi, ← Complex.div_ofReal_re]
  simp_rw [rawK, trace_K_boundaryObservable hr]
  rewrite [ensemble_eq, h, Complex.ofReal_re]
  apply Finset.sum_congr (by ext; simp only [Finset.mem_univ])
  intro σ _
  rfl

theorem pinned_count (r : ℕ) :
    Fintype.card (Pinned A B C r) ≤ (2 * r).factorial ^ Fintype.card V := by
  unfold Pinned
  apply (Fintype.card_subtype_le _).trans
  simp only [Fintype.card_fun, Fintype.card_perm, slot_card, le_refl]

theorem gaussian_moment_upper (hr : 2 ≤ r) (hab : Disjoint A B)
    (habc : Disjoint (A ∪ B) C) (hw : ∀ e, 0 ≤ w e)
    (χ : ℝ) (hχ : 1 < χ) (hd : ∀ e, (d e : ℝ) = χ ^ w e) :
    (∫ x, (trace (rawK ends d A B C x ^ r)).re ∂tensorEnsemble (LocalIndex ends d)) /
      Q d ^ (2 * r) ≤
      ((2 * r).factorial : ℝ) ^ Fintype.card V *
        χ ^ (-(r : ℝ) * equalMinimum ends w A B C -
          ((r : ℝ) - 2) * abCutMinimum ends w A B C) := by
  have hpos : 0 < χ := zero_lt_one.trans hχ
  rw [gaussian_wick ends d A B C w (by omega : 0 < r) χ hpos hd]
  refine (Finset.sum_le_card_nsmul _ _ (χ ^ (-(r : ℝ) * equalMinimum ends w A B C -
    ((r : ℝ) - 2) * abCutMinimum ends w A B C)) ?_).trans ?_
  · intro σ _
    apply Real.rpow_le_rpow_of_exponent_le hχ.le
    rw [graphEnergy_eq_permutationEnergy]
    have he := equal_triway_energy ends w hr hw (wick_pins hab habc σ.val σ.property)
    rw [neg_mul, sub_eq_add_neg, ← neg_add]
    exact neg_le_neg he
  · rw [nsmul_eq_mul, Finset.card_univ]
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hpos.le _)
    exact_mod_cast pinned_count A B C r

end
end EntanglementOfFormation
