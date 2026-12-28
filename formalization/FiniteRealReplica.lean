import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Ring

/-!
# Exact finite-spectrum continuation in the reflected replica index

For the positive eigenvalues of any fixed finite reflected density matrix,
the replica sum is an entire function of complex n. Its real restriction is
the actual power sum. The finite-dimensional Renyi entropy tends to the
von Neumann spectral entropy at n=1.

There is no large-bond-dimension limit in this module. In particular the
endpoint theorem does not exchange that limit with a derivative at one.
The spectrum is explicit input; identification with an RTN marginal is
a separate matrix/probability obligation.
-/

namespace ReflectedEntropy.FiniteRealReplica

open Filter Topology

noncomputable def complexMoment {I : Type*} (s : Finset I) (eig : I → ℝ)
    (z : ℂ) : ℂ :=
  ∑ i ∈ s, Complex.exp (z * (Real.log (eig i) : ℂ))

noncomputable def realMoment {I : Type*} (s : Finset I) (eig : I → ℝ)
    (n : ℝ) : ℝ :=
  ∑ i ∈ s, Real.exp (n * Real.log (eig i))

noncomputable def renyiEntropy {I : Type*} (s : Finset I) (eig : I → ℝ)
    (n : ℝ) : ℝ := Real.log (realMoment s eig n) / (1 - n)

noncomputable def spectralEntropy {I : Type*} (s : Finset I) (eig : I → ℝ) : ℝ :=
  - ∑ i ∈ s, eig i * Real.log (eig i)

theorem complexMoment_hasDerivAt {I : Type*} (s : Finset I) (eig : I → ℝ) (z : ℂ) :
    HasDerivAt (complexMoment s eig)
      (∑ i ∈ s, Complex.exp (z * (Real.log (eig i) : ℂ)) * (Real.log (eig i) : ℂ)) z := by
  apply HasDerivAt.sum
  intro i _
  simpa only [id_eq, one_mul] using ((hasDerivAt_id z).mul_const
    (Real.log (eig i) : ℂ)).cexp

/-- Exact finite replica analyticity holds for every complex n. -/
theorem complexMoment_entire {I : Type*} (s : Finset I) (eig : I → ℝ) :
    Differentiable ℂ (complexMoment s eig) :=
  fun z => (complexMoment_hasDerivAt s eig z).differentiableAt

theorem complexMoment_ofReal {I : Type*} (s : Finset I) (eig : I → ℝ) (n : ℝ) :
    complexMoment s eig (n : ℂ) = (realMoment s eig n : ℂ) := by
  simp only [complexMoment, realMoment, Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.ofReal_exp]

/-- On positive eigenvalues the analytic restriction is the actual real power. -/
theorem realMoment_eq_power_sum {I : Type*} (s : Finset I) (eig : I → ℝ) (n : ℝ)
    (heig : ∀ i ∈ s, 0 < eig i) :
    realMoment s eig n = ∑ i ∈ s, eig i ^ n := by
  unfold realMoment
  apply Finset.sum_congr rfl
  intro i hi
  rw [Real.rpow_def_of_pos (heig i hi), mul_comm]

theorem realMoment_pos {I : Type*} (s : Finset I) (eig : I → ℝ) (n : ℝ)
    (hs : s.Nonempty) : 0 < realMoment s eig n := by
  exact Finset.sum_pos (fun i _ => Real.exp_pos _) hs

theorem realMoment_hasDerivAt {I : Type*} (s : Finset I) (eig : I → ℝ) (n : ℝ) :
    HasDerivAt (realMoment s eig)
      (∑ i ∈ s, Real.exp (n * Real.log (eig i)) * Real.log (eig i)) n := by
  apply HasDerivAt.sum
  intro i _
  simpa only [id_eq, one_mul] using ((hasDerivAt_id n).mul_const
    (Real.log (eig i))).exp

theorem realMoment_one {I : Type*} (s : Finset I) (eig : I → ℝ)
    (heig : ∀ i ∈ s, 0 < eig i) :
    realMoment s eig 1 = ∑ i ∈ s, eig i := by
  rw [realMoment_eq_power_sum s eig 1 heig]
  simp only [Real.rpow_one]

theorem realMoment_hasDerivAt_one {I : Type*} (s : Finset I) (eig : I → ℝ)
    (heig : ∀ i ∈ s, 0 < eig i) :
    HasDerivAt (realMoment s eig) (∑ i ∈ s, eig i * Real.log (eig i)) 1 := by
  have h := realMoment_hasDerivAt s eig 1
  have heq : (∑ i ∈ s, Real.exp (1 * Real.log (eig i)) * Real.log (eig i)) =
      ∑ i ∈ s, eig i * Real.log (eig i) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [one_mul, Real.exp_log (heig i hi)]
  rwa [heq] at h

/-- The logarithm has its expected derivative for a normalized finite spectrum. -/
theorem logMoment_hasDerivAt_one {I : Type*} (s : Finset I) (eig : I → ℝ)
    (heig : ∀ i ∈ s, 0 < eig i) (hnorm : ∑ i ∈ s, eig i = 1) :
    HasDerivAt (fun n => Real.log (realMoment s eig n))
      (∑ i ∈ s, eig i * Real.log (eig i)) 1 := by
  have h1 : realMoment s eig 1 = 1 := by rw [realMoment_one s eig heig, hnorm]
  simpa only [h1, div_one] using
    (realMoment_hasDerivAt_one s eig heig).log (by rw [h1]; exact one_ne_zero)

/-- The exact finite-dimensional endpoint. The parameter t is n−1;
the punctured limit is two-sided and the spectrum is held fixed. -/
theorem renyi_tendsto_spectralEntropy {I : Type*} (s : Finset I) (eig : I → ℝ)
    (heig : ∀ i ∈ s, 0 < eig i) (hnorm : ∑ i ∈ s, eig i = 1) :
    Tendsto (fun t : ℝ => renyiEntropy s eig (1 + t)) (𝓝[≠] 0)
      (𝓝 (spectralEntropy s eig)) := by
  have h1 : realMoment s eig 1 = 1 := by rw [realMoment_one s eig heig, hnorm]
  have h := (logMoment_hasDerivAt_one s eig heig hnorm).tendsto_slope_zero.neg
  convert h using 1
  · funext t
    simp only [renyiEntropy, h1, Real.log_one, sub_zero, smul_eq_mul]
    have hd : 1 - (1 + t) = -t := by ring
    rw [hd]
    ring

end ReflectedEntropy.FiniteRealReplica

#print axioms ReflectedEntropy.FiniteRealReplica.complexMoment_hasDerivAt
#print axioms ReflectedEntropy.FiniteRealReplica.complexMoment_entire
#print axioms ReflectedEntropy.FiniteRealReplica.complexMoment_ofReal
#print axioms ReflectedEntropy.FiniteRealReplica.realMoment_eq_power_sum
#print axioms ReflectedEntropy.FiniteRealReplica.realMoment_pos
#print axioms ReflectedEntropy.FiniteRealReplica.realMoment_hasDerivAt
#print axioms ReflectedEntropy.FiniteRealReplica.realMoment_one
#print axioms ReflectedEntropy.FiniteRealReplica.realMoment_hasDerivAt_one
#print axioms ReflectedEntropy.FiniteRealReplica.logMoment_hasDerivAt_one
#print axioms ReflectedEntropy.FiniteRealReplica.renyi_tendsto_spectralEntropy
