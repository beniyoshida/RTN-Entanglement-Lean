import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scalar diagonal counterexample to the rank-uniform estimate in Lemma 32

For each rank `Λ = k+2`, the positive diagonal entries below have sum one.
Their exact scalar ℓ¹ distance from the uniform diagonal is
`2*(1-ε)/Λ`, while the first eigenvalue multiplied by `Λ` is always `ε`.
Consequently any fixed positive spectral value `f(log ε)` eventually
exceeds any fixed constant times that distance.

The final section realizes these data as an actual positive definite
complex matrix of trace one, evaluates its explicit diagonal spectral
function on a Euclidean unit vector, and proves the same failure of a
uniform bound with the sum of absolute diagonal spectral deviations.
The spectral function is defined in the given diagonal eigenbasis;
no identification with a generic continuous-functional-calculus API is
asserted. A general matrix trace-norm theorem is also not asserted.
-/

namespace ReflectedEntropy.Lemma32Counterexample

open Filter Topology
open scoped ComplexOrder Matrix

/-- The diagonal entries of the rank-`k+2` density matrix in the counterexample. -/
noncomputable def eigenvalue (ε : ℝ) (k : ℕ) (i : Fin (k + 2)) : ℝ :=
  if i = 0 then ε / ((k : ℝ) + 2)
  else (1 - ε / ((k : ℝ) + 2)) / ((k : ℝ) + 1)

/-- Scalar ℓ¹ distance of these entries from the uniform diagonal. -/
noncomputable def l1Distance (ε : ℝ) (k : ℕ) : ℝ :=
  ∑ i : Fin (k + 2), |eigenvalue ε k i - 1 / ((k : ℝ) + 2)|

theorem rank_pos (k : ℕ) : 0 < (k : ℝ) + 2 := by positivity

theorem other_count_pos (k : ℕ) : 0 < (k : ℝ) + 1 := by positivity

@[simp]
theorem eigenvalue_zero (ε : ℝ) (k : ℕ) :
    eigenvalue ε k 0 = ε / ((k : ℝ) + 2) := by
  simp [eigenvalue]

@[simp]
theorem eigenvalue_succ (ε : ℝ) (k : ℕ) (i : Fin (k + 1)) :
    eigenvalue ε k i.succ =
      (1 - ε / ((k : ℝ) + 2)) / ((k : ℝ) + 1) := by
  simp [eigenvalue]

/-- Every diagonal entry is strictly positive for `0 < ε < 1`. -/
theorem eigenvalue_pos (ε : ℝ) (k : ℕ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (i : Fin (k + 2)) : 0 < eigenvalue ε k i := by
  unfold eigenvalue
  split_ifs
  · exact div_pos hε0 (rank_pos k)
  · apply div_pos _ (other_count_pos k)
    apply sub_pos.mpr
    apply (div_lt_one (rank_pos k)).mpr
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith

/-- The diagonal entries sum exactly to one at every rank. -/
theorem eigenvalue_sum_one (ε : ℝ) (k : ℕ) :
    (∑ i : Fin (k + 2), eigenvalue ε k i) = 1 := by
  rw [Fin.sum_univ_succ]
  simp only [eigenvalue_zero, eigenvalue_succ, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  field_simp [ne_of_gt (rank_pos k), ne_of_gt (other_count_pos k)]
  ring

/-- The exceptional entry remains below the uniform eigenvalue. -/
theorem first_entry_lt_uniform (ε : ℝ) (k : ℕ) (hε1 : ε < 1) :
    eigenvalue ε k 0 < 1 / ((k : ℝ) + 2) := by
  rw [eigenvalue_zero]
  exact (div_lt_div_iff_of_pos_right (rank_pos k)).mpr hε1

/-- Exact signed difference of each repeated entry from the uniform entry. -/
theorem other_entry_difference (ε : ℝ) (k : ℕ) :
    (1 - ε / ((k : ℝ) + 2)) / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) =
      (1 - ε) / (((k : ℝ) + 2) * ((k : ℝ) + 1)) := by
  field_simp [ne_of_gt (rank_pos k), ne_of_gt (other_count_pos k)]
  ring

/-- The repeated entries are strictly above the uniform eigenvalue. -/
theorem other_entry_gt_uniform (ε : ℝ) (k : ℕ) (hε1 : ε < 1)
    (i : Fin (k + 1)) :
    1 / ((k : ℝ) + 2) < eigenvalue ε k i.succ := by
  rw [eigenvalue_succ, ← sub_pos, other_entry_difference]
  exact div_pos (sub_pos.mpr hε1) (mul_pos (rank_pos k) (other_count_pos k))

/-- Exact absolute deviation of the exceptional entry. -/
theorem first_entry_abs_difference (ε : ℝ) (k : ℕ) (hε1 : ε < 1) :
    |eigenvalue ε k 0 - 1 / ((k : ℝ) + 2)| =
      (1 - ε) / ((k : ℝ) + 2) := by
  rw [abs_of_neg (sub_neg.mpr (first_entry_lt_uniform ε k hε1)), eigenvalue_zero]
  ring

/-- Exact absolute deviation of each repeated entry. -/
theorem other_entry_abs_difference (ε : ℝ) (k : ℕ) (hε1 : ε < 1)
    (i : Fin (k + 1)) :
    |eigenvalue ε k i.succ - 1 / ((k : ℝ) + 2)| =
      (1 - ε) / (((k : ℝ) + 2) * ((k : ℝ) + 1)) := by
  rw [abs_of_pos (sub_pos.mpr (other_entry_gt_uniform ε k hε1 i)),
    eigenvalue_succ, other_entry_difference]

/-- The scalar ℓ¹ distance is exactly `2*(1-ε)/Λ`, not merely bounded above. -/
theorem l1Distance_eq (ε : ℝ) (k : ℕ) (hε1 : ε < 1) :
    l1Distance ε k = 2 * (1 - ε) / ((k : ℝ) + 2) := by
  unfold l1Distance
  rw [Fin.sum_univ_succ, first_entry_abs_difference ε k hε1]
  simp only [other_entry_abs_difference ε k hε1, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  field_simp [ne_of_gt (rank_pos k), ne_of_gt (other_count_pos k)]
  ring

/-- The exceptional rescaled eigenvalue is independent of rank. -/
theorem rescaled_first_eigenvalue (ε : ℝ) (k : ℕ) :
    ((k : ℝ) + 2) * eigenvalue ε k 0 = ε := by
  rw [eigenvalue_zero]
  field_simp [ne_of_gt (rank_pos k)]

/-- Consequently its logarithm is also independent of rank. -/
theorem rescaled_first_log (ε : ℝ) (k : ℕ) :
    Real.log (((k : ℝ) + 2) * eigenvalue ε k 0) = Real.log ε := by
  rw [rescaled_first_eigenvalue]

/-- The scalar diagonal distance tends to zero as rank grows. -/
theorem l1Distance_tendsto_zero (ε : ℝ) (hε1 : ε < 1) :
    Tendsto (l1Distance ε) atTop (𝓝 0) := by
  have h := (tendsto_const_div_atTop_nhds_zero_nat (2 * (1 - ε))).comp
    (tendsto_add_atTop_nat 2)
  have h' : Tendsto (fun k : ℕ => 2 * (1 - ε) / ((k : ℝ) + 2)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_ofNat] using h
  exact (tendsto_congr (fun k => l1Distance_eq ε k hε1)).mpr h'

/-- Every fixed constant times the distance eventually lies below
any fixed strictly positive left-hand side. The constant can be arbitrary real. -/
theorem eventually_violates_bound (ε C lhs : ℝ) (hε1 : ε < 1) (hlhs : 0 < lhs) :
    ∀ᶠ k : ℕ in atTop, C * l1Distance ε k < lhs := by
  have h : Tendsto (fun k => C * l1Distance ε k) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (l1Distance_tendsto_zero ε hε1)
  exact h.eventually (gt_mem_nhds hlhs)

/-- There is no rank-uniform bound with a fixed positive left-hand side. -/
theorem no_rank_uniform_bound (ε C lhs : ℝ) (hε1 : ε < 1) (hlhs : 0 < lhs) :
    ¬∀ k : ℕ, lhs ≤ C * l1Distance ε k := by
  intro hbound
  obtain ⟨k, hk⟩ := (eventually_violates_bound ε C lhs hε1 hlhs).exists
  exact (not_le_of_gt hk) (hbound k)

/-- Specialization to the scalar spectral value occurring in Lemma 32.
The only property of the fixed function needed is positivity at `log ε`.
Smoothness, Fourier assumptions, and matrix functional calculus are not
asserted or silently imported into this finite scalar statement. -/
theorem no_uniform_bound_for_spectral_value (ε C : ℝ) (f : ℝ → ℝ)
    (hε1 : ε < 1) (hf : 0 < f (Real.log ε)) :
    ¬∀ k : ℕ,
      f (Real.log (((k : ℝ) + 2) * eigenvalue ε k 0)) ≤ C * l1Distance ε k := by
  simpa only [rescaled_first_log] using no_rank_uniform_bound ε C (f (Real.log ε)) hε1 hf

/-- All certified scalar properties assembled into a single counterexample
witness: a strictly positive normalized diagonal, exact vanishing distance,
fixed rescaled first eigenvalue, and a violated fixed-constant bound. -/
theorem exists_positive_normalized_counterexample (ε C : ℝ) (f : ℝ → ℝ)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hf : 0 < f (Real.log ε)) :
    ∃ k : ℕ,
      (∀ i : Fin (k + 2), 0 < eigenvalue ε k i) ∧
      (∑ i : Fin (k + 2), eigenvalue ε k i) = 1 ∧
      l1Distance ε k = 2 * (1 - ε) / ((k : ℝ) + 2) ∧
      ((k : ℝ) + 2) * eigenvalue ε k 0 = ε ∧
      C * l1Distance ε k < f (Real.log (((k : ℝ) + 2) * eigenvalue ε k 0)) := by
  obtain ⟨k, hk⟩ := (eventually_violates_bound ε C (f (Real.log ε)) hε1 hf).exists
  refine ⟨k, eigenvalue_pos ε k hε0 hε1, eigenvalue_sum_one ε k,
    l1Distance_eq ε k hε1, rescaled_first_eigenvalue ε k, ?_⟩
  simpa only [rescaled_first_log] using hk

/-! ## Actual complex density matrix and its diagonal spectral function -/

/-- An actual complex matrix with the specified diagonal eigenvalues. -/
noncomputable def densityMatrix (ε : ℝ) (k : ℕ) : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ :=
  Matrix.diagonal (fun i => (eigenvalue ε k i : ℂ))

/-- The rank-`k+2` maximally mixed matrix in the same eigenbasis. -/
noncomputable def uniformMatrix (k : ℕ) : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ :=
  Matrix.diagonal (fun _ => ((1 / ((k : ℝ) + 2) : ℝ) : ℂ))

/-- The counterexample matrix has trace one. -/
theorem densityMatrix_trace_one (ε : ℝ) (k : ℕ) :
    Matrix.trace (densityMatrix ε k) = 1 := by
  rw [densityMatrix, Matrix.trace_diagonal]
  simpa only [Complex.ofReal_sum, Complex.ofReal_one] using
    congrArg Complex.ofReal (eigenvalue_sum_one ε k)

/-- Strict positivity of every eigenvalue gives a positive definite matrix. -/
theorem densityMatrix_posDef (ε : ℝ) (k : ℕ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    (densityMatrix ε k).PosDef := by
  apply Matrix.PosDef.diagonal
  intro i
  exact Complex.zero_lt_real.mpr (eigenvalue_pos ε k hε0 hε1 i)

/-- In particular the normalized matrix is positive semidefinite. -/
theorem densityMatrix_posSemidef (ε : ℝ) (k : ℕ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    (densityMatrix ε k).PosSemidef :=
  (densityMatrix_posDef ε k hε0 hε1).posSemidef

/-- The operator is Hermitian in the complex Hilbert space. -/
theorem densityMatrix_isHermitian (ε : ℝ) (k : ℕ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    (densityMatrix ε k).IsHermitian :=
  (densityMatrix_posSemidef ε k hε0 hε1).isHermitian

/-- The diagonal difference's sum of spectral absolute values is exactly
the scalar ℓ¹ distance. This is not a general matrix trace-norm theorem. -/
theorem diagonal_difference_norm_sum (ε : ℝ) (k : ℕ) :
    (∑ i : Fin (k + 2), ‖(densityMatrix ε k - uniformMatrix k) i i‖) =
      l1Distance ε k := by
  apply Finset.sum_congr rfl
  intro i hi
  simp only [densityMatrix, uniformMatrix, Matrix.sub_apply,
    Matrix.diagonal_apply_eq, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs]

/-- Explicit spectral definition of `f(log(Λρ))` in the displayed
diagonal eigenbasis, with no appeal to an unproved generic CFC bridge. -/
noncomputable def diagonalSpectralCutoff (ε : ℝ) (k : ℕ) (f : ℝ → ℝ) :
    Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ :=
  Matrix.diagonal (fun i =>
    (f (Real.log (((k : ℝ) + 2) * eigenvalue ε k i)) : ℂ))

/-- The logarithm appearing in the spectral definition is precisely
`log ρ + log Λ` on every diagonal entry when all eigenvalues are positive. -/
theorem diagonal_scaled_log_eq_shift (ε : ℝ) (k : ℕ)
    (hε0 : 0 < ε) (hε1 : ε < 1) (i : Fin (k + 2)) :
    Real.log (((k : ℝ) + 2) * eigenvalue ε k i) =
      Real.log (eigenvalue ε k i) + Real.log ((k : ℝ) + 2) := by
  rw [Real.log_mul (ne_of_gt (rank_pos k)) (ne_of_gt (eigenvalue_pos ε k hε0 hε1 i))]
  exact add_comm _ _

/-- The exceptional spectral cutoff entry is fixed independently of rank. -/
theorem diagonalSpectralCutoff_first_entry (ε : ℝ) (k : ℕ) (f : ℝ → ℝ) :
    diagonalSpectralCutoff ε k f 0 0 = (f (Real.log ε) : ℂ) := by
  simp only [diagonalSpectralCutoff, Matrix.diagonal_apply_eq, rescaled_first_log]

/-- The first coordinate vector in the actual Euclidean Hilbert space. -/
noncomputable def firstUnitVector (k : ℕ) : EuclideanSpace ℂ (Fin (k + 2)) :=
  EuclideanSpace.single 0 1

/-- It has Euclidean norm one, as required in the disputed estimate. -/
theorem firstUnitVector_norm (k : ℕ) : ‖firstUnitVector k‖ = 1 := by
  simp [firstUnitVector]

/-- Its coordinates are the usual single-coordinate function. -/
theorem firstUnitVector_coe (k : ℕ) :
    (fun i => firstUnitVector k i) = Pi.single (0 : Fin (k + 2)) (1 : ℂ) := by
  ext i
  simp [firstUnitVector, EuclideanSpace.single_apply, Pi.single_apply]

/-- The tested sesquilinear matrix element on a coordinate unit vector
is the corresponding diagonal matrix entry. -/
theorem coordinate_matrix_element {N : Type*} [Fintype N] [DecidableEq N]
    (M : Matrix N N ℂ) (i : N) :
    dotProduct (star (Pi.single i (1 : ℂ))) (M *ᵥ Pi.single i 1) = M i i := by
  rw [← Pi.single_star, star_one, single_dotProduct, one_mul, Matrix.mulVec_single_one]
  rfl

/-- Evaluation of the actual spectral matrix on the tested Euclidean unit vector. -/
theorem tested_spectral_matrix_entry (ε : ℝ) (k : ℕ) (f : ℝ → ℝ) :
    dotProduct (star (fun i => firstUnitVector k i))
      (diagonalSpectralCutoff ε k f *ᵥ (fun i => firstUnitVector k i)) =
      (f (Real.log ε) : ℂ) := by
  rw [firstUnitVector_coe, coordinate_matrix_element, diagonalSpectralCutoff_first_entry]

/-- For a positive cutoff value, the absolute tested matrix element
is exactly that positive value at every rank. -/
theorem tested_spectral_matrix_entry_norm (ε : ℝ) (k : ℕ) (f : ℝ → ℝ)
    (hf : 0 < f (Real.log ε)) :
    ‖dotProduct (star (fun i => firstUnitVector k i))
      (diagonalSpectralCutoff ε k f *ᵥ (fun i => firstUnitVector k i))‖ =
      f (Real.log ε) := by
  rw [tested_spectral_matrix_entry, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hf]

/-- Failure of a uniform matrix-entry bound in the explicit diagonal
spectral realization, with the right side the exact diagonal spectral ℓ¹ sum. -/
theorem no_uniform_diagonal_matrix_entry_bound (ε C : ℝ) (f : ℝ → ℝ)
    (hε1 : ε < 1) (hf : 0 < f (Real.log ε)) :
    ¬∀ k : ℕ,
      ‖dotProduct (star (fun i => firstUnitVector k i))
        (diagonalSpectralCutoff ε k f *ᵥ (fun i => firstUnitVector k i))‖ ≤
        C * ∑ i : Fin (k + 2), ‖(densityMatrix ε k - uniformMatrix k) i i‖ := by
  simpa only [tested_spectral_matrix_entry_norm ε _ f hf, diagonal_difference_norm_sum] using
    no_rank_uniform_bound ε C (f (Real.log ε)) hε1 hf

/-- A single actual positive-semidefinite, trace-one operator and unit vector
violating any proposed fixed-constant diagonal spectral bound. -/
theorem exists_density_matrix_counterexample (ε C : ℝ) (f : ℝ → ℝ)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hf : 0 < f (Real.log ε)) :
    ∃ k : ℕ,
      (densityMatrix ε k).PosSemidef ∧ Matrix.trace (densityMatrix ε k) = 1 ∧
      ‖firstUnitVector k‖ = 1 ∧
      C * (∑ i : Fin (k + 2), ‖(densityMatrix ε k - uniformMatrix k) i i‖) <
        ‖dotProduct (star (fun i => firstUnitVector k i))
          (diagonalSpectralCutoff ε k f *ᵥ (fun i => firstUnitVector k i))‖ := by
  obtain ⟨k, hk⟩ := (eventually_violates_bound ε C (f (Real.log ε)) hε1 hf).exists
  refine ⟨k, densityMatrix_posSemidef ε k hε0 hε1, densityMatrix_trace_one ε k,
    firstUnitVector_norm k, ?_⟩
  simpa only [diagonal_difference_norm_sum, tested_spectral_matrix_entry_norm ε k f hf] using hk

end ReflectedEntropy.Lemma32Counterexample

#print axioms ReflectedEntropy.Lemma32Counterexample.rank_pos
#print axioms ReflectedEntropy.Lemma32Counterexample.other_count_pos
#print axioms ReflectedEntropy.Lemma32Counterexample.eigenvalue_zero
#print axioms ReflectedEntropy.Lemma32Counterexample.eigenvalue_succ
#print axioms ReflectedEntropy.Lemma32Counterexample.eigenvalue_pos
#print axioms ReflectedEntropy.Lemma32Counterexample.eigenvalue_sum_one
#print axioms ReflectedEntropy.Lemma32Counterexample.first_entry_lt_uniform
#print axioms ReflectedEntropy.Lemma32Counterexample.other_entry_difference
#print axioms ReflectedEntropy.Lemma32Counterexample.other_entry_gt_uniform
#print axioms ReflectedEntropy.Lemma32Counterexample.first_entry_abs_difference
#print axioms ReflectedEntropy.Lemma32Counterexample.other_entry_abs_difference
#print axioms ReflectedEntropy.Lemma32Counterexample.l1Distance_eq
#print axioms ReflectedEntropy.Lemma32Counterexample.rescaled_first_eigenvalue
#print axioms ReflectedEntropy.Lemma32Counterexample.rescaled_first_log
#print axioms ReflectedEntropy.Lemma32Counterexample.l1Distance_tendsto_zero
#print axioms ReflectedEntropy.Lemma32Counterexample.eventually_violates_bound
#print axioms ReflectedEntropy.Lemma32Counterexample.no_rank_uniform_bound
#print axioms ReflectedEntropy.Lemma32Counterexample.no_uniform_bound_for_spectral_value
#print axioms ReflectedEntropy.Lemma32Counterexample.exists_positive_normalized_counterexample
#print axioms ReflectedEntropy.Lemma32Counterexample.densityMatrix_trace_one
#print axioms ReflectedEntropy.Lemma32Counterexample.densityMatrix_posDef
#print axioms ReflectedEntropy.Lemma32Counterexample.densityMatrix_posSemidef
#print axioms ReflectedEntropy.Lemma32Counterexample.densityMatrix_isHermitian
#print axioms ReflectedEntropy.Lemma32Counterexample.diagonal_difference_norm_sum
#print axioms ReflectedEntropy.Lemma32Counterexample.diagonal_scaled_log_eq_shift
#print axioms ReflectedEntropy.Lemma32Counterexample.diagonalSpectralCutoff_first_entry
#print axioms ReflectedEntropy.Lemma32Counterexample.firstUnitVector_norm
#print axioms ReflectedEntropy.Lemma32Counterexample.firstUnitVector_coe
#print axioms ReflectedEntropy.Lemma32Counterexample.coordinate_matrix_element
#print axioms ReflectedEntropy.Lemma32Counterexample.tested_spectral_matrix_entry
#print axioms ReflectedEntropy.Lemma32Counterexample.tested_spectral_matrix_entry_norm
#print axioms ReflectedEntropy.Lemma32Counterexample.no_uniform_diagonal_matrix_entry_bound
#print axioms ReflectedEntropy.Lemma32Counterexample.exists_density_matrix_counterexample
