import FiniteRealReplica
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# The local logarithm branch of the exact replica continuation

For a nonempty positive finite spectrum, the entire replica sum is positive
on the real axis. Its inverse image of the complex slit plane is therefore an
open neighborhood of every real index. The principal logarithm supplies a
genuine holomorphic logarithm there. This concerns the exact finite spectrum;
it does not assert analyticity of the limiting minimum of affine exponents.
-/

namespace ReflectedEntropy.FiniteRealReplica

noncomputable def complexLogMoment {I : Type*} (s : Finset I) (eig : I → ℝ)
    (z : ℂ) : ℂ := Complex.log (complexMoment s eig z)

def logBranchDomain {I : Type*} (s : Finset I) (eig : I → ℝ) : Set ℂ :=
  (complexMoment s eig) ⁻¹' Complex.slitPlane

theorem complexMoment_analyticAt {I : Type*} (s : Finset I) (eig : I → ℝ) (z : ℂ) :
    AnalyticAt ℂ (complexMoment s eig) z :=
  (complexMoment_entire s eig).analyticAt z

theorem logBranchDomain_isOpen {I : Type*} (s : Finset I) (eig : I → ℝ) :
    IsOpen (logBranchDomain s eig) :=
  Complex.isOpen_slitPlane.preimage (complexMoment_entire s eig).continuous

theorem real_mem_logBranchDomain {I : Type*} (s : Finset I) (eig : I → ℝ)
    (hs : s.Nonempty) (n : ℝ) : (n : ℂ) ∈ logBranchDomain s eig := by
  change complexMoment s eig (n : ℂ) ∈ Complex.slitPlane
  rw [complexMoment_ofReal]
  exact Complex.ofReal_mem_slitPlane.mpr (realMoment_pos s eig n hs)

theorem complexLogMoment_hasDerivAt {I : Type*} (s : Finset I) (eig : I → ℝ)
    (z : ℂ) (hz : z ∈ logBranchDomain s eig) :
    HasDerivAt (complexLogMoment s eig)
      ((∑ i ∈ s, Complex.exp (z * (Real.log (eig i) : ℂ)) *
        (Real.log (eig i) : ℂ)) / complexMoment s eig z) z := by
  exact (complexMoment_hasDerivAt s eig z).clog hz

theorem complexLogMoment_exp {I : Type*} (s : Finset I) (eig : I → ℝ)
    (z : ℂ) (hz : z ∈ logBranchDomain s eig) :
    Complex.exp (complexLogMoment s eig z) = complexMoment s eig z :=
  Complex.exp_log (Complex.slitPlane_ne_zero hz)

theorem complexLogMoment_analyticAt {I : Type*} (s : Finset I) (eig : I → ℝ)
    (z : ℂ) (hz : z ∈ logBranchDomain s eig) :
    AnalyticAt ℂ (complexLogMoment s eig) z :=
  (complexMoment_analyticAt s eig z).clog hz

theorem complexLogMoment_ofReal {I : Type*} (s : Finset I) (eig : I → ℝ)
    (hs : s.Nonempty) (n : ℝ) :
    complexLogMoment s eig (n : ℂ) = (Real.log (realMoment s eig n) : ℂ) := by
  unfold complexLogMoment
  rw [complexMoment_ofReal, ← Complex.ofReal_log (realMoment_pos s eig n hs).le]

noncomputable def complexRenyiEntropy {I : Type*} (s : Finset I) (eig : I → ℝ)
    (z : ℂ) : ℂ := complexLogMoment s eig z / (1 - z)

theorem complexRenyiEntropy_ofReal {I : Type*} (s : Finset I) (eig : I → ℝ)
    (hs : s.Nonempty) (n : ℝ) :
    complexRenyiEntropy s eig (n : ℂ) = (renyiEntropy s eig n : ℂ) := by
  simp only [complexRenyiEntropy, complexLogMoment_ofReal s eig hs n,
    renyiEntropy, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one]

theorem complexRenyiEntropy_differentiableAt {I : Type*} (s : Finset I) (eig : I → ℝ)
    (z : ℂ) (hz : z ∈ logBranchDomain s eig) (hz1 : z ≠ 1) :
    DifferentiableAt ℂ (complexRenyiEntropy s eig) z := by
  exact (complexLogMoment_hasDerivAt s eig z hz).differentiableAt.div
    ((differentiableAt_const (c := (1 : ℂ))).sub differentiableAt_id)
    (sub_ne_zero.mpr hz1.symm)

/-- A local holomorphic logarithm exists around every real replica index. -/
theorem local_logarithm_branch {I : Type*} (s : Finset I) (eig : I → ℝ)
    (hs : s.Nonempty) (n : ℝ) :
    ∃ U : Set ℂ, IsOpen U ∧ (n : ℂ) ∈ U ∧
      ∀ z ∈ U, DifferentiableAt ℂ (complexLogMoment s eig) z ∧
        Complex.exp (complexLogMoment s eig z) = complexMoment s eig z := by
  refine ⟨logBranchDomain s eig, logBranchDomain_isOpen s eig,
    real_mem_logBranchDomain s eig hs n, ?_⟩
  intro z hz
  exact ⟨(complexLogMoment_hasDerivAt s eig z hz).differentiableAt,
    complexLogMoment_exp s eig z hz⟩

/-- The divided difference supplies the removable value at replica index one. -/
noncomputable def regularizedComplexRenyiEntropy {I : Type*}
    (s : Finset I) (eig : I → ℝ) (z : ℂ) : ℂ :=
  -dslope (complexLogMoment s eig) 1 z

theorem regularizedComplexRenyiEntropy_analyticAt_one {I : Type*}
    (s : Finset I) (eig : I → ℝ) (hs : s.Nonempty) :
    AnalyticAt ℂ (regularizedComplexRenyiEntropy s eig) 1 := by
  have h1 : (1 : ℂ) ∈ logBranchDomain s eig := by
    simpa using real_mem_logBranchDomain s eig hs 1
  have hU := logBranchDomain_isOpen s eig
  have hd : DifferentiableOn ℂ (complexLogMoment s eig) (logBranchDomain s eig) :=
    fun z hz => (complexLogMoment_hasDerivAt s eig z hz).differentiableAt.differentiableWithinAt
  have hds := (Complex.differentiableOn_dslope (hU.mem_nhds h1)).mpr hd
  exact (hds.neg.analyticOnNhd hU) 1 h1

theorem complexLogMoment_one {I : Type*} (s : Finset I) (eig : I → ℝ)
    (heig : ∀ i ∈ s, 0 < eig i) (hnorm : ∑ i ∈ s, eig i = 1) :
    complexLogMoment s eig 1 = 0 := by
  have h1 : complexMoment s eig 1 = 1 := by
    rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) by norm_cast,
      complexMoment_ofReal, realMoment_one s eig heig, hnorm]
  simp [complexLogMoment, h1]

theorem regularizedComplexRenyiEntropy_eq_off_one {I : Type*}
    (s : Finset I) (eig : I → ℝ) (heig : ∀ i ∈ s, 0 < eig i)
    (hnorm : ∑ i ∈ s, eig i = 1) (z : ℂ) (hz : z ≠ 1) :
    regularizedComplexRenyiEntropy s eig z = complexRenyiEntropy s eig z := by
  rw [regularizedComplexRenyiEntropy, dslope_of_ne _ hz,
    slope, complexLogMoment_one s eig heig hnorm]
  simp only [vsub_eq_sub, sub_zero, smul_eq_mul, complexRenyiEntropy]
  change -((z - 1)⁻¹ * complexLogMoment s eig z) =
    complexLogMoment s eig z / (1 - z)
  rw [show (1 : ℂ) - z = -(z - 1) by ring, div_neg, div_eq_mul_inv]
  ring

theorem complexLogMoment_hasDerivAt_one {I : Type*}
    (s : Finset I) (eig : I → ℝ) (heig : ∀ i ∈ s, 0 < eig i)
    (hnorm : ∑ i ∈ s, eig i = 1) :
    HasDerivAt (complexLogMoment s eig)
      ((∑ i ∈ s, eig i * Real.log (eig i) : ℝ) : ℂ) 1 := by
  have h1 : complexMoment s eig 1 = 1 := by
    rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) by norm_cast,
      complexMoment_ofReal, realMoment_one s eig heig, hnorm]
  have hsum : (∑ i ∈ s, Complex.exp ((1 : ℂ) * (Real.log (eig i) : ℂ)) *
      (Real.log (eig i) : ℂ)) = ((∑ i ∈ s, eig i * Real.log (eig i) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [one_mul, ← Complex.ofReal_exp, Real.exp_log (heig i hi), Complex.ofReal_mul]
  have hz : (1 : ℂ) ∈ logBranchDomain s eig := by
    change complexMoment s eig 1 ∈ Complex.slitPlane
    rw [h1]
    exact Complex.one_mem_slitPlane
  simpa only [h1, hsum, div_one] using complexLogMoment_hasDerivAt s eig 1 hz

/-- The removable analytic value is exactly the von Neumann spectral entropy. -/
theorem regularizedComplexRenyiEntropy_one {I : Type*}
    (s : Finset I) (eig : I → ℝ) (heig : ∀ i ∈ s, 0 < eig i)
    (hnorm : ∑ i ∈ s, eig i = 1) :
    regularizedComplexRenyiEntropy s eig 1 = (spectralEntropy s eig : ℂ) := by
  rw [regularizedComplexRenyiEntropy, dslope_same,
    (complexLogMoment_hasDerivAt_one s eig heig hnorm).deriv]
  simp only [spectralEntropy, Complex.ofReal_neg]

end ReflectedEntropy.FiniteRealReplica

#print axioms ReflectedEntropy.FiniteRealReplica.logBranchDomain_isOpen
#print axioms ReflectedEntropy.FiniteRealReplica.real_mem_logBranchDomain
#print axioms ReflectedEntropy.FiniteRealReplica.complexLogMoment_hasDerivAt
#print axioms ReflectedEntropy.FiniteRealReplica.complexLogMoment_exp
#print axioms ReflectedEntropy.FiniteRealReplica.complexLogMoment_ofReal
#print axioms ReflectedEntropy.FiniteRealReplica.complexRenyiEntropy_ofReal
#print axioms ReflectedEntropy.FiniteRealReplica.complexRenyiEntropy_differentiableAt
#print axioms ReflectedEntropy.FiniteRealReplica.local_logarithm_branch
#print axioms ReflectedEntropy.FiniteRealReplica.complexMoment_analyticAt
#print axioms ReflectedEntropy.FiniteRealReplica.complexLogMoment_analyticAt
#print axioms ReflectedEntropy.FiniteRealReplica.regularizedComplexRenyiEntropy_analyticAt_one
#print axioms ReflectedEntropy.FiniteRealReplica.complexLogMoment_one
#print axioms ReflectedEntropy.FiniteRealReplica.regularizedComplexRenyiEntropy_eq_off_one
#print axioms ReflectedEntropy.FiniteRealReplica.complexLogMoment_hasDerivAt_one
#print axioms ReflectedEntropy.FiniteRealReplica.regularizedComplexRenyiEntropy_one
