import EFSwap
import EFTriwayEnergy
import MatrixTwistConjugation

/-! The two-copy partial swap as a three-boundary word. The trace advances
the column pair, while the first two amplitudes of each K entry are starred. -/
namespace EntanglementOfFormation
noncomputable section
open Equiv Matrix ReflectedEntropy NetworkReplicaMatrix MatrixTwistConjugation
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000

variable {A B C : Type*} {r : ℕ}

/-- Flatten the amplitude with the physical pair preceding the C index. -/
def amplitudeVector (X : Matrix (A × B) C ℂ) : (A × B) × C → ℂ :=
  fun t => X t.1 t.2

/-- Place the cyclic C indices and the two physical pairs on the same slots. -/
private def slotEquiv :
    ((Fin r → C × C) × (Fin r → (A × B) × (A × B))) ≃
      (Slot r → (A × B) × C) where
  toFun p i := if i.2 = 0 then ((p.2 i.1).1, (p.1 i.1).1)
               else ((p.2 i.1).2, (p.1 i.1).2)
  invFun z := (fun j => ((z (j,0)).2, (z (j,1)).2),
               fun j => ((z (j,0)).1, (z (j,1)).1))
  left_inv p := by
    apply Prod.ext <;> funext j <;> simp
  right_inv z := by
    funext ⟨j,k⟩
    fin_cases k <;> simp

variable (X : Matrix (A × B) C ℂ)

private def entryTerm (i j : C × C) (u : (A × B) × (A × B)) : ℂ :=
  star (X u.1 i.1 * X u.2 i.2) *
    (X (u.2.1, u.1.2) j.1 * X (u.1.1, u.2.2) j.2)

variable [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

private theorem entry_sum (i j : C × C) :
    K X i j = ∑ u, entryTerm X i j u := by
  rw [K_entry]
  simp only [Fintype.sum_prod_type, entryTerm]

variable [Fintype C] [DecidableEq C]

private theorem power_word {D : Type*} [Fintype D] [d : DecidableEq D]
    (M : Matrix D D ℂ) (n : ℕ) :
    trace (M ^ (n+1)) = ∑ c : Fin (n+1) → D,
      ∏ j, M (c j) (c (finRotate (n+1) j)) := by
  have hd : d = (fun x y : D => Classical.propDecidable (x=y)) := Subsingleton.elim _ _
  subst d
  classical
  simpa only [List.ofFn_const, List.prod_replicate] using trace_matrix_word n (fun _ => M)

private theorem cyclic_trace (hr : 0 < r) :
    trace (K X ^ r) = ∑ c : Fin r → C × C,
      ∏ j, K X (c j) (c (finRotate r j)) := by
  cases r with
  | zero => omega
  | succ n =>
    exact power_word (K X) n

/-- The conjugated factor in K uses the current column pair. Its partner
uses the next pair and exchanges only the two A coordinates. -/
theorem trace_K_star_threeWord (hr : 0 < r) :
    trace (K X ^ r) = star (threeWord
      (fun _ : Slot r => Realignment.outer (amplitudeVector X))
      (swapPairs r) 1 (advance r)) := by
  rw [cyclic_trace X hr]
  simp_rw [entry_sum, Fintype.prod_sum]
  rw [← Fintype.sum_prod_type', threeWord, star_sum]
  refine Finset.sum_bij (fun p _ => slotEquiv p) (by intros; simp only [Finset.mem_univ]) ?_ ?_ ?_
  · exact fun _ _ _ _ h => slotEquiv.injective h
  · intro z _
    exact ⟨slotEquiv.symm z, Finset.mem_univ _, slotEquiv.apply_symm_apply z⟩
  rintro ⟨c,u⟩ _
  rw [star_prod, Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro j _
  rw [Fin.prod_univ_two]
  simp only [entryTerm, slotEquiv, Equiv.coe_fn_mk, Realignment.outer, amplitudeVector,
    swapPairs, advance, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply, Perm.one_apply,
    swap_apply_left, swap_apply_right, if_true, one_ne_zero, if_false,
    StarMul.star_mul, star_star]
  ring

/-- Inverse arguments for the project's inverse-bra sewing convention. -/
theorem trace_K_threeWord (hr : 0 < r) :
    trace (K X ^ r) = threeWord
      (fun _ : Slot r => Realignment.outer (amplitudeVector X))
      (swapPairs r)⁻¹ 1 (advance r)⁻¹ := by
  rw [trace_K_star_threeWord X hr, star_threeWord _ (fun _ => outer_isHermitian _),
    inv_one]

end
end EntanglementOfFormation

#print axioms EntanglementOfFormation.trace_K_star_threeWord
#print axioms EntanglementOfFormation.trace_K_threeWord
