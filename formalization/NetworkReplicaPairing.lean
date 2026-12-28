import Realignment
import Mathlib.LinearAlgebra.Matrix.Hermitian

/-! # Actual Frobenius pairings and realignment in the dual correlation -/
namespace ReflectedEntropy.NetworkReplicaPairing
noncomputable section
open Matrix
open scoped BigOperators
variable {A B I J : Type*} [Fintype A] [Fintype B] [Fintype I] [Fintype J]

/-- The actual coefficient Hilbert--Schmidt pairing, linear in its first argument. -/
def pairing (C D : Matrix I J ℂ) : ℂ := ∑ i, ∑ j, C i j * star (D i j)

/-- The coefficient pairing is the genuine matrix trace pairing. -/
theorem pairing_eq_trace (C D : Matrix I J ℂ) :
    pairing C D = Matrix.trace (C * Dᴴ) := rfl

/-- Actual realignment preserves the full complex coefficient pairing. -/
theorem pairing_realign (C D : Matrix (A × B) (A × B) ℂ) :
    pairing (Realignment.realign C) (Realignment.realign D) = pairing C D := by
  simp only [pairing, Realignment.realign, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]

/-- For a Hermitian component, the actual realigned dual pairing is the
ordinary matrix product trace used by the Gaussian graph correlation. -/
theorem pairing_realign_eq_trace (C D : Matrix (A × B) (A × B) ℂ)
    (hD : D.IsHermitian) :
    pairing (Realignment.realign C) (Realignment.realign D) = Matrix.trace (C * D) := by
  rw [pairing_realign, pairing_eq_trace, hD.eq]

#print axioms pairing_eq_trace
#print axioms pairing_realign
#print axioms pairing_realign_eq_trace
end
end ReflectedEntropy.NetworkReplicaPairing
