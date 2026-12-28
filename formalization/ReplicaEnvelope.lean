import RealIndexEnvelope
import FiniteCutGap
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Convex.Function

/-!
# The finite envelope of real replica costs

The minimum here is an actual nonempty finite minimum of affine branches.
It is continuous and concave, including at optimizer changes. Continuity
supplies the p→1 endpoint of F(p/2)/p. A unique finite outer minimum produces
its own positive gap and a stable branch to the right of n=1.

These are geometric scalar facts; identification with random matrix moments
and their probabilistic asymptotics is not asserted by this module.
-/

namespace ReflectedEntropy.ReplicaEnvelope

noncomputable section

open Filter Topology

variable {I : Type*}

/-- The actual finite lower envelope of the geometric branch costs. -/
def envelope (s : Finset I) (hs : s.Nonempty)
    (outerGap internal : I → ℝ) (n : ℝ) : ℝ :=
  s.inf' hs (fun i => ReflectedEntropy.replicaCost n (outerGap i) (internal i))

/-- Every branch dominates the finite envelope. -/
theorem envelope_le_branch (s : Finset I) (hs : s.Nonempty)
    (outerGap internal : I → ℝ) (n : ℝ) (i : I) (hi : i ∈ s) :
    envelope s hs outerGap internal n ≤
      ReflectedEntropy.replicaCost n (outerGap i) (internal i) := by
  exact Finset.inf'_le _ hi

/-- The envelope is attained by an actual member of the family. -/
theorem envelope_attained (s : Finset I) (hs : s.Nonempty)
    (outerGap internal : I → ℝ) (n : ℝ) :
    ∃ i ∈ s, envelope s hs outerGap internal n =
      ReflectedEntropy.replicaCost n (outerGap i) (internal i) := by
  exact Finset.exists_mem_eq_inf' hs _

/-- Each scalar replica-cost branch is continuous in its real index. -/
theorem continuous_branch (gap internal : ℝ) :
    Continuous (fun n : ℝ => ReflectedEntropy.replicaCost n gap internal) := by
  unfold ReflectedEntropy.replicaCost
  exact (continuous_id.mul continuous_const).add
    ((continuous_const.mul (continuous_id.sub continuous_const)).mul continuous_const)

/-- Finitely many competing branches remain continuous at optimizer switches. -/
theorem continuous_envelope (s : Finset I) (hs : s.Nonempty)
    (outerGap internal : I → ℝ) :
    Continuous (envelope s hs outerGap internal) := by
  unfold envelope
  exact Continuous.finset_inf'_apply hs (fun i _ =>
    continuous_branch (outerGap i) (internal i))

/-- Every branch is exactly affine; no index integrality is involved. -/
theorem branch_affine (gap internal x y a b : ℝ) (hab : a + b = 1) :
    ReflectedEntropy.replicaCost (a * x + b * y) gap internal =
      a * ReflectedEntropy.replicaCost x gap internal +
        b * ReflectedEntropy.replicaCost y gap internal := by
  calc
    _ = a * ReflectedEntropy.replicaCost x gap internal +
        b * ReflectedEntropy.replicaCost y gap internal +
        2 * internal * (a + b - 1) := by
      unfold ReflectedEntropy.replicaCost
      ring
    _ = _ := by rw [hab]; ring

/-- The finite lower envelope of affine replica costs is concave. -/
theorem concave_envelope (s : Finset I) (hs : s.Nonempty)
    (outerGap internal : I → ℝ) :
    ConcaveOn ℝ Set.univ (envelope s hs outerGap internal) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  simp only [smul_eq_mul]
  apply Finset.le_inf' hs
  intro i hi
  calc
    a * envelope s hs outerGap internal x + b * envelope s hs outerGap internal y ≤
        a * ReflectedEntropy.replicaCost x (outerGap i) (internal i) +
        b * ReflectedEntropy.replicaCost y (outerGap i) (internal i) :=
      add_le_add
        (mul_le_mul_of_nonneg_left (envelope_le_branch s hs outerGap internal x i hi) ha)
        (mul_le_mul_of_nonneg_left (envelope_le_branch s hs outerGap internal y i hi) hb)
    _ = ReflectedEntropy.replicaCost (a * x + b * y) (outerGap i) (internal i) :=
      (branch_affine (outerGap i) (internal i) x y a b hab).symm

/-- The normalized envelope has the CCNR endpoint limit. This is a
finite-envelope continuity fact rather than an interpolation assumption. -/
theorem normalized_endpoint_tendsto (s : Finset I) (hs : s.Nonempty)
    (outerGap internal : I → ℝ) :
    Tendsto (fun p : ℝ => envelope s hs outerGap internal (p / 2) / p)
      (𝓝 1) (𝓝 (envelope s hs outerGap internal (1 / 2))) := by
  have hcomp : Continuous (fun p : ℝ => envelope s hs outerGap internal (p / 2)) :=
    (continuous_envelope s hs outerGap internal).comp (continuous_id.div_const 2)
  simpa using (hcomp.continuousAt.div continuousAt_id (by norm_num : (1 : ℝ) ≠ 0)).tendsto

/-- In particular, the endpoint is valid when approached through p>1. -/
theorem normalized_endpoint_right_tendsto (s : Finset I) (hs : s.Nonempty)
    (outerGap internal : I → ℝ) :
    Tendsto (fun p : ℝ => envelope s hs outerGap internal (p / 2) / p)
      (𝓝[Set.Ioi 1] 1) (𝓝 (envelope s hs outerGap internal (1 / 2))) := by
  exact (normalized_endpoint_tendsto s hs outerGap internal).mono_left nhdsWithin_le_nhds

/-- Finite uniqueness of the outer minimum suffices for stability near n=1;
the positive gap and the interval are constructed rather than assumed. -/
theorem stable_branch_of_unique_outer_minimum
    (s : Finset I) (hs : s.Nonempty) (cost internal : I → ℝ)
    (base : I) (hbase : base ∈ s)
    (hmin : ∀ i ∈ s, cost base ≤ cost i)
    (hunique : ∀ i ∈ s, cost i = cost base → i = base)
    (hinternal : ∀ i ∈ s, 0 ≤ internal i) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℝ, 1 < n → n < 1 + δ →
      envelope s hs (fun i => cost i - cost base) internal n =
        2 * (n - 1) * internal base := by
  obtain ⟨gap, hgap, hbound⟩ :=
    ReflectedEntropy.FiniteCutGap.exists_positive_gap_of_unique_minimum
      s cost base hmin hunique
  have hden : 0 < 2 * internal base + 1 := by
    have := hinternal base hbase
    linarith
  refine ⟨gap / (2 * internal base + 1), div_pos hgap hden, ?_⟩
  intro n hn hnear
  apply le_antisymm
  · have hle := envelope_le_branch s hs (fun i => cost i - cost base) internal n base hbase
    simpa [ReflectedEntropy.replicaCost] using hle
  · apply Finset.le_inf' hs
    intro i hi
    by_cases hib : i = base
    · subst i
      simp [ReflectedEntropy.replicaCost]
    · have houter : gap ≤ cost i - cost base := by
        have := hbound i hi hib
        linarith
      have hlt := ReflectedEntropy.explicit_interval_excludes_competitor n gap
        (cost i - cost base) (internal i) (internal base)
        hn hgap houter (hinternal i hi) (hinternal base hbase) (by linarith)
      simpa [ReflectedEntropy.replicaCost] using le_of_lt hlt

/-- The stable geometric entropy coefficient is therefore 2a_base on the
same right neighborhood; this is an identity for the actual finite minimum. -/
theorem stable_entropy_coefficient_of_unique_outer_minimum
    (s : Finset I) (hs : s.Nonempty) (cost internal : I → ℝ)
    (base : I) (hbase : base ∈ s)
    (hmin : ∀ i ∈ s, cost base ≤ cost i)
    (hunique : ∀ i ∈ s, cost i = cost base → i = base)
    (hinternal : ∀ i ∈ s, 0 ≤ internal i) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℝ, 1 < n → n < 1 + δ →
      envelope s hs (fun i => cost i - cost base) internal n / (n - 1) =
        2 * internal base := by
  obtain ⟨δ, hδ, hstable⟩ := stable_branch_of_unique_outer_minimum
    s hs cost internal base hbase hmin hunique hinternal
  refine ⟨δ, hδ, ?_⟩
  intro n hn hnear
  rw [hstable n hn hnear]
  have hne : n - 1 ≠ 0 := ne_of_gt (by linarith)
  field_simp
  ring

#print axioms envelope_le_branch
#print axioms envelope_attained
#print axioms continuous_branch
#print axioms continuous_envelope
#print axioms branch_affine
#print axioms concave_envelope
#print axioms normalized_endpoint_tendsto
#print axioms normalized_endpoint_right_tendsto
#print axioms stable_branch_of_unique_outer_minimum
#print axioms stable_entropy_coefficient_of_unique_outer_minimum

end

end ReflectedEntropy.ReplicaEnvelope
