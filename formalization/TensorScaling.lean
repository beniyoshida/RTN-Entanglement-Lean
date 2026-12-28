import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Complex.Norm
import Mathlib.Tactic.Ring

/-!
# Finite tensor contractions and radial invariance

The contraction index `I` enumerates internal bond assignments. The dependent
local index `J v` records all legs incident to vertex v. `localAssignment`
selects the vertex tensor entry for each internal assignment, and `K` supplies
the deterministic bond coefficients and boundary Kronecker constraints.
Thus cycles, parallel bonds, and arbitrary local tensor dimensions are allowed.

These are exact algebraic identities for the actual contraction amplitudes.
No Gaussian distribution, Haar distribution, or replica identity is assumed.
-/

namespace ReflectedEntropy.TensorScaling

open scoped BigOperators

section Contraction

variable {V I B : Type*} [Fintype V] [Fintype I]
variable {J : V → Type*}

/-- Boundary amplitude obtained by explicitly summing internal assignments. -/
def contractionAmplitude (K : B → I → ℂ)
    (localAssignment : (v : V) → I → J v) (T : (v : V) → J v → ℂ) (b : B) : ℂ :=
  ∑ i, K b i * ∏ v, T v (localAssignment v i)

/-- Rescaling each tensor multiplies the whole boundary vector by the product
of the vertex scalars. The deterministic bond normalization is arbitrary. -/
theorem contractionAmplitude_scaling (K : B → I → ℂ)
    (localAssignment : (v : V) → I → J v) (T : (v : V) → J v → ℂ)
    (c : V → ℂ) (b : B) :
    contractionAmplitude K localAssignment (fun v j => c v * T v j) b =
      (∏ v, c v) * contractionAmplitude K localAssignment T b := by
  simp only [contractionAmplitude, Finset.prod_mul_distrib]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem contractionAmplitude_scaling_function (K : B → I → ℂ)
    (localAssignment : (v : V) → I → J v) (T : (v : V) → J v → ℂ)
    (c : V → ℂ) :
    contractionAmplitude K localAssignment (fun v j => c v * T v j) =
      fun b => (∏ v, c v) * contractionAmplitude K localAssignment T b := by
  funext b
  exact contractionAmplitude_scaling K localAssignment T c b

end Contraction

section Density

variable {B : Type*} [Fintype B]

/-- Squared norm of the unnormalized boundary state. -/
def boundaryNormSq (amp : B → ℂ) : ℝ := ∑ b, Complex.normSq (amp b)

theorem boundaryNormSq_nonneg (amp : B → ℂ) : 0 ≤ boundaryNormSq amp := by
  exact Finset.sum_nonneg (fun b _ => Complex.normSq_nonneg (amp b))

theorem boundaryNormSq_scaling (amp : B → ℂ) (c : ℂ) :
    boundaryNormSq (fun b => c * amp b) = Complex.normSq c * boundaryNormSq amp := by
  simp only [boundaryNormSq, Complex.normSq_mul, Finset.mul_sum]

/-- The normalized rank-one density matrix; as usual Lean's total division
assigns the zero matrix when the boundary state vanishes. -/
noncomputable def normalizedBoundaryDensity (amp : B → ℂ) (b d : B) : ℂ :=
  amp b * star (amp d) / (boundaryNormSq amp : ℂ)

/-- Exact invariance of the normalized density matrix under any common
nonzero complex scalar. No nonvanishing assumption on the raw state is needed
for this algebraic identity. -/
theorem normalizedBoundaryDensity_scaling (amp : B → ℂ) (c : ℂ) (hc : c ≠ 0) :
    normalizedBoundaryDensity (fun b => c * amp b) = normalizedBoundaryDensity amp := by
  funext b d
  have hcNorm : (Complex.normSq c : ℂ) ≠ 0 := by
    exact_mod_cast (Complex.normSq_pos.mpr hc).ne'
  have hnum : (c * amp b) * star (c * amp d) =
      (Complex.normSq c : ℂ) * (amp b * star (amp d)) := by
    rw [StarMul.star_mul]
    have H : c * star c = (Complex.normSq c : ℂ) := Complex.mul_conj c
    calc
      _ = (c * star c) * (amp b * star (amp d)) := by ring
      _ = _ := by rw [H]
  simp only [normalizedBoundaryDensity, boundaryNormSq_scaling, Complex.ofReal_mul]
  rw [hnum]
  exact mul_div_mul_left _ _ hcNorm

/-- A nonzero boundary norm gives trace one. -/
theorem normalizedBoundaryDensity_trace (amp : B → ℂ) (hamp : boundaryNormSq amp ≠ 0) :
    (∑ b, normalizedBoundaryDensity amp b b) = 1 := by
  have hnorm : (boundaryNormSq amp : ℂ) ≠ 0 := by exact_mod_cast hamp
  simp only [normalizedBoundaryDensity, div_eq_mul_inv, ← Finset.sum_mul]
  have H : (∑ b, amp b * star (amp b)) = (boundaryNormSq amp : ℂ) := by
    simp only [boundaryNormSq, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro b _
    exact Complex.mul_conj (amp b)
  rw [H, mul_inv_cancel₀ hnorm]

end Density

/-- Independent nonzero rescalings at every tensor leave the normalized
boundary density of the explicitly contracted network unchanged. This is the
radial-cancellation step used when replacing Haar tensors by Gaussians. -/
theorem contracted_density_radial_invariance
    {V I B : Type*} [Fintype V] [Fintype I] [Fintype B] {J : V → Type*}
    (K : B → I → ℂ) (localAssignment : (v : V) → I → J v)
    (T : (v : V) → J v → ℂ) (c : V → ℂ) (hc : ∀ v, c v ≠ 0) :
    normalizedBoundaryDensity (contractionAmplitude K localAssignment (fun v j => c v * T v j)) =
      normalizedBoundaryDensity (contractionAmplitude K localAssignment T) := by
  rw [contractionAmplitude_scaling_function]
  apply normalizedBoundaryDensity_scaling
  exact Finset.prod_ne_zero_iff.mpr (fun v _ => hc v)

end ReflectedEntropy.TensorScaling

#print axioms ReflectedEntropy.TensorScaling.contractionAmplitude_scaling
#print axioms ReflectedEntropy.TensorScaling.contractionAmplitude_scaling_function
#print axioms ReflectedEntropy.TensorScaling.boundaryNormSq_nonneg
#print axioms ReflectedEntropy.TensorScaling.boundaryNormSq_scaling
#print axioms ReflectedEntropy.TensorScaling.normalizedBoundaryDensity_scaling
#print axioms ReflectedEntropy.TensorScaling.normalizedBoundaryDensity_trace
#print axioms ReflectedEntropy.TensorScaling.contracted_density_radial_invariance
