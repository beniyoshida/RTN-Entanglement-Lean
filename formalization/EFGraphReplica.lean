import EFReplicaIdentity
import CutGramPhysicalEffective
import UnequalReplicaEnsemble

/-! Raw graph sewing for the two-copy partial swap. -/
namespace EntanglementOfFormation
noncomputable section
open Equiv Matrix ReflectedEntropy TensorContractions TensorNetworkWick
  NetworkReplicaGraph NetworkReplicaSewing GraphBoundarySewing
  CutGramPhysicalEffective UnequalReplicaEnsemble
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 100000

variable {V E : Type*} [Fintype V] [Fintype E] {r : ℕ}

/-- The existing boundary matrix is the raw grouped amplitude, curried. -/
theorem amplitudeVector_boundaryMatrix (ends : E → V × V) (d : E → ℕ)
    (active : V → Bool) (A B : Finset V)
    (x : (v : V) → LocalIndex ends d v → Bool → ℝ) :
    amplitudeVector (boundaryMatrix ends d active (terminalRegion active A B) x) =
      groupedAmplitude ends d active (terminalRegion active A B) x := rfl

-- The sewing module uses classical equality on endpoint pairs. Changing
-- the resulting finite enumerations does not affect the word.
private theorem word_instances {I U W Z : Type*} [Fintype I]
    {a a' : Fintype U} {b b' : Fintype W} {c c' : Fintype Z}
    (F : I → Matrix ((U × W) × Z) ((U × W) × Z) ℂ) (σ τ ρ : Perm I) :
    @MatrixTwistConjugation.threeWord I U W Z _ a b c F σ τ ρ =
    @MatrixTwistConjugation.threeWord I U W Z _ a' b' c' F σ τ ρ := by
  rw [Subsingleton.elim a a', Subsingleton.elim b b', Subsingleton.elim c c']

/-- Pointwise sewing, with no sample or bond normalization. -/
theorem trace_K_boundaryObservable (hr : 0 < r) (ends : E → V × V) (d : E → ℕ)
    (active : V → Bool) (A B : Finset V)
    (x : (v : V) → LocalIndex ends d v → Bool → ℝ) :
    trace (K (boundaryMatrix ends d active (terminalRegion active A B) x) ^ r) =
      boundaryReplicaObservable ends d active
        (vertexTwist A B (swapPairs r) 1 (advance r)) x := by
  rw [trace_K_threeWord _ hr, amplitudeVector_boundaryMatrix,
    ← raw_matrixReplica_eq_boundaryObservable, ← groupedDouble_raw]
  rewrite [← grouped_threeWord_eq_matrixReplica, inv_one]
  refine word_instances _ _ _ _

omit [Fintype V] in
/-- The terminal constraint of the Wick sum implies the three energy pins. -/
theorem wick_pins {A B C : Finset V} (hab : Disjoint A B) (habc : Disjoint (A ∪ B) C)
    (label : V → Perm (Slot r))
    (hl : ∀ v, bulkMask A B C v = false →
      label v = vertexTwist A B (swapPairs r) 1 (advance r) v) :
    Pins A B C label := by
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    rw [hl v (by simp [bulkMask, hv])]
    simp [vertexTwist, hv]
  · intro v hv
    have ha : v ∉ A := fun h => Finset.disjoint_left.mp hab h hv
    rw [hl v (by simp [bulkMask, hv])]
    simp [vertexTwist, ha, hv]
  · intro v hv
    have hn : v ∉ A ∪ B := fun h => Finset.disjoint_left.mp habc h hv
    have ha : v ∉ A := fun h => hn (Finset.mem_union_left _ h)
    have hb : v ∉ B := fun h => hn (Finset.mem_union_right _ h)
    rw [hl v (by simp [bulkMask, hv])]
    simp [vertexTwist, ha, hb]

theorem boundaryWeight_pins {A B C : Finset V} (hab : Disjoint A B) (habc : Disjoint (A ∪ B) C)
    (label : V → Perm (Slot r))
    (hw : boundaryWeight (bulkMask A B C)
      (vertexTwist A B (swapPairs r) 1 (advance r)) label ≠ 0) :
    Pins A B C label := by
  apply wick_pins hab habc label
  rw [boundaryWeight_eq_indicator] at hw
  exact of_not_not (fun hn => hw (if_neg hn))

end
end EntanglementOfFormation

#print axioms EntanglementOfFormation.amplitudeVector_boundaryMatrix
#print axioms EntanglementOfFormation.trace_K_boundaryObservable
#print axioms EntanglementOfFormation.wick_pins
#print axioms EntanglementOfFormation.boundaryWeight_pins
