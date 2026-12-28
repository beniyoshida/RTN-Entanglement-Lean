import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.Linarith

/-!
# Deterministic continuous mapping for the repaired replica comparison

For any filter on an index type, scalar relative-flatness bounds squeeze
the reflected moment ratio to one. Its logarithm, and hence the entropy
difference at a fixed integer `n ≥ 2`, tend to zero.

All bounds and limits are hypotheses about real-valued functions.
This file does not prove concentration or convergence in probability,
nor identify its functions with tensor-network observables.
-/

namespace ReflectedEntropy.ReplicaLimit

open Filter Topology

/-- The exact scalar bounds furnished by the positive spectral comparison,
including the admissible flatness range. The negative powers are integer powers. -/
def ReplicaRatioBounds (n : ℕ) (δ ratio : ℝ) : Prop :=
  0 ≤ δ ∧ δ < 1 ∧
    (1 + δ) ^ (-(n : ℤ)) ≤ ratio ∧
    ratio ≤ (1 - δ) ^ (-(n : ℤ)) * (1 + δ ^ 2) ^ n

variable {I : Type*} {l : Filter I} {δ ratio : I → ℝ}

/-- The lower endpoint in the deterministic relative comparison tends to one. -/
theorem lower_endpoint_tendsto (n : ℕ)
    (hδ : Tendsto δ l (𝓝 0)) :
    Tendsto (fun k => (1 + δ k) ^ (-(n : ℤ))) l (𝓝 1) := by
  have hbase : Tendsto (fun k => 1 + δ k) l (𝓝 (1 : ℝ)) := by
    simpa using tendsto_const_nhds.add hδ
  simpa using hbase.zpow₀ (-(n : ℤ)) (Or.inl one_ne_zero)

/-- The upper endpoint in the deterministic relative comparison tends to one. -/
theorem upper_endpoint_tendsto (n : ℕ)
    (hδ : Tendsto δ l (𝓝 0)) :
    Tendsto (fun k => (1 - δ k) ^ (-(n : ℤ)) * (1 + δ k ^ 2) ^ n)
      l (𝓝 1) := by
  have hbase : Tendsto (fun k => 1 - δ k) l (𝓝 (1 : ℝ)) := by
    simpa using tendsto_const_nhds.sub hδ
  have hleft : Tendsto (fun k => (1 - δ k) ^ (-(n : ℤ))) l (𝓝 (1 : ℝ)) := by
    simpa using hbase.zpow₀ (-(n : ℤ)) (Or.inl one_ne_zero)
  have hcorrection : Tendsto (fun k => 1 + δ k ^ 2) l (𝓝 (1 : ℝ)) := by
    simpa using tendsto_const_nhds.add (hδ.pow 2)
  simpa using hleft.mul (hcorrection.pow n)

/-- The lower spectral bound makes the actual ratio eventually strictly positive. -/
theorem ratio_eventually_pos (n : ℕ)
    (hBounds : ∀ᶠ k in l, ReplicaRatioBounds n (δ k) (ratio k)) :
    ∀ᶠ k in l, 0 < ratio k := by
  filter_upwards [hBounds] with k hk
  have hbase : 0 < 1 + δ k := by linarith [hk.1]
  exact lt_of_lt_of_le (zpow_pos hbase (-(n : ℤ))) hk.2.2.1

/-- If flatness tends to zero and the exact relative bounds hold eventually,
the moment ratio tends to one. -/
theorem ratio_tendsto_one (n : ℕ)
    (hδ : Tendsto δ l (𝓝 0))
    (hBounds : ∀ᶠ k in l, ReplicaRatioBounds n (δ k) (ratio k)) :
    Tendsto ratio l (𝓝 1) := by
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (lower_endpoint_tendsto n hδ) (upper_endpoint_tendsto n hδ)
    (hBounds.mono fun _ hk => hk.2.2.1)
    (hBounds.mono fun _ hk => hk.2.2.2)

/-- Continuous mapping at the nonzero limit gives a vanishing logarithm. -/
theorem log_ratio_tendsto_zero (n : ℕ)
    (hδ : Tendsto δ l (𝓝 0))
    (hBounds : ∀ᶠ k in l, ReplicaRatioBounds n (δ k) (ratio k)) :
    Tendsto (fun k => Real.log (ratio k)) l (𝓝 0) := by
  simpa using (ratio_tendsto_one n hδ hBounds).log one_ne_zero

/-- The entropy denominator is strictly positive for the replica range `n ≥ 2`. -/
theorem entropy_denominator_pos (n : ℕ) (hn : 2 ≤ n) :
    0 < (n : ℝ) - 1 := by
  have hcast : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith

/-- The deterministic entropy correction tends to zero, at fixed `n ≥ 2`. -/
theorem entropy_correction_tendsto_zero (n : ℕ) (hn : 2 ≤ n)
    (hδ : Tendsto δ l (𝓝 0))
    (hBounds : ∀ᶠ k in l, ReplicaRatioBounds n (δ k) (ratio k)) :
    Tendsto (fun k => -Real.log (ratio k) / ((n : ℝ) - 1)) l (𝓝 0) := by
  have hlog := (log_ratio_tendsto_zero n hδ hBounds).neg
  simpa using hlog.div tendsto_const_nhds (ne_of_gt (entropy_denominator_pos n hn))

/-- An exact eventual identification transfers the scalar correction to
an entropy difference. No probabilistic statement is hidden in this interface. -/
theorem entropy_difference_tendsto_zero
    (n : ℕ) (hn : 2 ≤ n) (s₁ s₂ : I → ℝ)
    (hδ : Tendsto δ l (𝓝 0))
    (hBounds : ∀ᶠ k in l, ReplicaRatioBounds n (δ k) (ratio k))
    (hIdentity : ∀ᶠ k in l,
      s₁ k - s₂ k = -Real.log (ratio k) / ((n : ℝ) - 1)) :
    Tendsto (fun k => s₁ k - s₂ k) l (𝓝 0) := by
  exact (tendsto_congr' hIdentity).mpr
    (entropy_correction_tendsto_zero n hn hδ hBounds)

/-- Multiplying by a ratio tending to one transfers a known normalized
moment limit. The exact observable relation is an eventual hypothesis. -/
theorem scaled_moment_tendsto_one
    (n : ℕ) (scaled₁ scaled₂ : I → ℝ)
    (hδ : Tendsto δ l (𝓝 0))
    (hBounds : ∀ᶠ k in l, ReplicaRatioBounds n (δ k) (ratio k))
    (h₂ : Tendsto scaled₂ l (𝓝 1))
    (hIdentity : ∀ᶠ k in l, scaled₁ k = ratio k * scaled₂ k) :
    Tendsto scaled₁ l (𝓝 1) := by
  have hproduct : Tendsto (fun k => ratio k * scaled₂ k) l (𝓝 1) := by
    simpa using (ratio_tendsto_one n hδ hBounds).mul h₂
  exact (tendsto_congr' hIdentity).mpr hproduct

end ReflectedEntropy.ReplicaLimit

#print axioms ReflectedEntropy.ReplicaLimit.lower_endpoint_tendsto
#print axioms ReflectedEntropy.ReplicaLimit.upper_endpoint_tendsto
#print axioms ReflectedEntropy.ReplicaLimit.ratio_eventually_pos
#print axioms ReflectedEntropy.ReplicaLimit.ratio_tendsto_one
#print axioms ReflectedEntropy.ReplicaLimit.log_ratio_tendsto_zero
#print axioms ReflectedEntropy.ReplicaLimit.entropy_denominator_pos
#print axioms ReflectedEntropy.ReplicaLimit.entropy_correction_tendsto_zero
#print axioms ReflectedEntropy.ReplicaLimit.entropy_difference_tendsto_zero
#print axioms ReflectedEntropy.ReplicaLimit.scaled_moment_tendsto_one
