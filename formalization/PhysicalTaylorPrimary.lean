import PhysicalTaylorInterpolation
import PhysicalTaylorComponentIdentity
import NetworkComponentGeometry
import SchattenFiniteSum

/-! # Actual primary Taylor moment upper bound from finite network geometry -/
namespace ReflectedEntropy.PhysicalTaylorPrimary
noncomputable section
open Equiv Matrix MeasureTheory Triway TensorContractions TensorNetworkWick
open GaussianBlockConditional MatrixBlockConditional MixedBlockConditional
open PhysicalTaylorMoment PhysicalTaylorPolynomial PhysicalTaylorInterpolation
open PhysicalCenteredPowers PhysicalCenteredMomentScaling PhysicalTaylorComponentIdentity
open UnequalReplicaMoment UnequalReplicaEnsemble CenteredNetworkNormalization
open GraphBoundarySewing ThreeBoundarySewing NetworkReplicaPhysicalCorrelation NetworkReplicaTaylorCorrelation
open FlowExistence QuotientCut UnequalNetworkEnergy NetworkComponentGeometry SchattenFiniteSum SingularValueMoments
open scoped BigOperators
attribute [local instance] Classical.propDecidable
local instance (priority := 3000) squareDecidableEq (X : Type*) : DecidableEq (X × X) := Classical.decEq _
set_option maxHeartbeats 400000
set_option maxRecDepth 14000
set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [Fintype E]

theorem taylorComponent_congr_bulkU (p : Polynomial ℝ) (ends : E → V × V)
    (dim : E → ℕ) (active : V → Bool) (A B W U U' : Finset V)
    (hU : bulkSet active U = bulkSet active U') (χ C0 : ℝ)
    (x : (v : V) → LocalIndex ends dim v → Bool → ℝ) :
    taylorComponent p ends dim active A B W U χ C0 x =
      taylorComponent p ends dim active A B W U' χ C0 x := by
  unfold taylorComponent scaledCenteredPower centeredRawPower
  rw [hU]

theorem bulkSet_eq_self_of_subset (active : V → Bool) (W J : Finset V)
    (hJ : J ⊆ bulkSet active W) : bulkSet active J = J := by
  apply Finset.filter_eq_self.mpr
  intro v hv
  exact (Finset.mem_filter.mp (hJ hv)).2

/-- The actual Taylor component of each bulk subset obeys the same optimized
real-index exponent, derived from its genuine finite cut geometry. -/
theorem taylor_component_primary_upper (p : Polynomial ℝ)
    (ends : E → V × V) (dim : E → ℕ) (w : E → ℝ) (A B C : Finset V)
    (hAB : Disjoint A B) (hABC : Disjoint (A ∪ B) C)
    (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty)
    (chosen base : V → Bool) (a : (V → Bool) → ℝ) (n : ℝ)
    (hgeo : DualDiagramAsymptotics.Geometry ends w (outerBoundary A B C)
      (internalBoundary A B) chosen base a n)
    (J : Finset V) (hJ : J ⊆ bulkSet (bulkMask A B C) (regionSet base))
    (χ : ℝ) (hχ : 1 ≤ χ) (hdim : ∀ e, (dim e : ℝ) = χ ^ w e) :
    (∫ x, singularMoment (Realignment.realign
      (taylorComponent p ends dim (bulkMask A B C) A B (regionSet base) J
        χ (cutCost ends w base) x)) (2 * n)
      ∂tensorEnsemble (LocalIndex ends dim)) ≤
      realTaylorMomentConstant p (Nat.floor n) n (Fintype.card V) *
        χ^(-replicaCost n (cutCost ends w chosen - cutCost ends w base) (a chosen)) := by
  obtain ⟨D, hcut, _, hcost⟩ := exists_component_cutGeometry ends w A B C hAB hABC
    hA hB hC chosen base a n hgeo J hJ
  have hbulk : bulkSet (bulkMask A B C) ((A ∪ B) ∪ J) = J := by
    have hb : FiniteCutGap.BooleanBoundaryFeasible (outerBoundary A B C)
        (setRegion (regionSet base)) := by simpa using hgeo.base_feasible
    obtain ⟨hABW, hCW⟩ := (outer_feasible_iff A B C _ hABC).mp hb
    exact (component_feasible A B C (regionSet base) J hABC hABW hCW hJ).2.2
  have hsame := taylorComponent_congr_bulkU p ends dim (bulkMask A B C) A B
    (regionSet base) J ((A ∪ B) ∪ J)
    ((bulkSet_eq_self_of_subset _ _ _ hJ).trans hbulk.symm) χ (cutCost ends w base)
  have he : (fun x => singularMoment (Realignment.realign
      (taylorComponent p ends dim (bulkMask A B C) A B (regionSet base) J
        χ (cutCost ends w base) x)) (2 * n)) =
    (fun x => singularMoment (Realignment.realign
      (taylorComponent p ends dim (bulkMask A B C) A B (regionSet base) ((A ∪ B) ∪ J)
        χ (cutCost ends w base) x)) (2 * n)) :=
    funext (fun x => congrArg (fun M => singularMoment (Realignment.realign M) (2 * n)) (hsame x))
  rw [he]
  have H := taylor_real_moment_upper n hgeo.index_gt_one.le p ends dim w A B C
    (regionSet base) ((A ∪ B) ∪ J) D hcut χ hχ hdim
  have hW : cutCapacity ends w (regionSet base) = cutCost ends w base := by
    rw [cutCapacity_eq_cutCost, setRegion_regionSet]
  rw [hW] at H hcost
  exact H.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hχ (neg_le_neg hcost))
    (realTaylorMomentConstant_nonneg _ _ _ _))

/-- The constant for the full finite Hoeffding sum depends on the number of
bulk vertices, Taylor polynomial and index, and is independent of χ. -/
def primaryMomentConstant (p : Polynomial ℝ) (n : ℝ) (vertices bulkVertices : ℕ) : ℝ :=
  ((2 ^ bulkVertices : ℕ) : ℝ) ^ (2 * n) *
    realTaylorMomentConstant p (Nat.floor n) n vertices

theorem primaryMomentConstant_nonneg (p : Polynomial ℝ) (n : ℝ) (vertices bulkVertices : ℕ) :
    0 ≤ primaryMomentConstant p n vertices bulkVertices :=
  mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (realTaylorMomentConstant_nonneg _ _ _ _)

/-- Full actual primary moment bound. Exact physical polynomial sewing,
whole-power conditioning, actual Wick integration, all component cut bounds,
adjacent real-order interpolation and the finite component sum are discharged. -/
theorem physicalPolynomial_primary_upper (p : Polynomial ℝ) (hp0 : p.eval 0 = 0)
    (ends : E → V × V) (dim : E → ℕ) (w : E → ℝ) (A B C : Finset V)
    (hAB : Disjoint A B) (hABC : Disjoint (A ∪ B) C)
    (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty)
    (chosen base : V → Bool) (a : (V → Bool) → ℝ) (n : ℝ)
    (hgeo : DualDiagramAsymptotics.Geometry ends w (outerBoundary A B C)
      (internalBoundary A B) chosen base a n)
    (χ : ℝ) (hχ : 1 ≤ χ) (hdim : ∀ e, (dim e : ℝ) = χ ^ w e) :
    (∫ x, singularMoment (physicalPolynomial p χ (cutCost ends w base) ends dim
      (bulkMask A B C) (terminalRegion (bulkMask A B C) A B) x) (2 * n)
      ∂tensorEnsemble (LocalIndex ends dim)) ≤
      primaryMomentConstant p n (Fintype.card V)
        (bulkSet (bulkMask A B C) (regionSet base)).card *
        χ^(-replicaCost n (cutCost ends w chosen - cutCost ends w base) (a chosen)) := by
  let s := (bulkSet (bulkMask A B C) (regionSet base)).powerset
  let f := fun J x => Realignment.realign (taylorComponent p ends dim (bulkMask A B C)
    A B (regionSet base) J χ (cutCost ends w base) x)
  have hp : 1 < 2 * n := by linarith [hgeo.index_gt_one]
  have hI : ∀ J ∈ s, Integrable (fun x => singularMoment (f J x) (2 * n))
      (tensorEnsemble (LocalIndex ends dim)) := fun J _ =>
    taylorComponent_singularMoment_integrable p ends dim (bulkMask A B C) A B
      (regionSet base) J χ (cutCost ends w base) (2 * n) hp
  have hsum (x : (v : V) → LocalIndex ends dim v → Bool → ℝ) :
      (∑ J ∈ s, f J x) = physicalPolynomial p χ (cutCost ends w base) ends dim
        (bulkMask A B C) (terminalRegion (bulkMask A B C) A B) x :=
    sum_realign_taylorComponent ends dim (bulkMask A B C) A B p hp0 (regionSet base) χ _ x
  calc
    _ ≤ ∫ x, (s.card : ℝ) ^ (2 * n - 1) * ∑ J ∈ s, singularMoment (f J x) (2 * n)
        ∂tensorEnsemble (LocalIndex ends dim) := by
      apply integral_mono_of_nonneg (ae_of_all _ (fun _ => singularMoment_nonneg _ _))
        ((integrable_finset_sum s hI).const_mul _)
      exact ae_of_all _ (fun x => by
        dsimp only
        rw [← hsum x]
        exact singularMoment_sum_le s (fun J => f J x) _ hp)
    _ = (s.card : ℝ) ^ (2 * n - 1) * ∑ J ∈ s,
        (∫ x, singularMoment (f J x) (2 * n) ∂tensorEnsemble (LocalIndex ends dim)) := by
      rw [integral_const_mul, integral_finset_sum s hI]
    _ ≤ (s.card : ℝ) ^ (2 * n - 1) * ∑ J ∈ s,
        realTaylorMomentConstant p (Nat.floor n) n (Fintype.card V) *
          χ^(-replicaCost n (cutCost ends w chosen - cutCost ends w base) (a chosen)) := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      apply Finset.sum_le_sum
      intro J hJ
      exact taylor_component_primary_upper p ends dim w A B C hAB hABC hA hB hC
        chosen base a n hgeo J (Finset.mem_powerset.mp hJ) χ hχ hdim
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      change (s.card : ℝ) ^ (2 * n - 1) * ((s.card : ℝ) * _) = _
      have hs : 0 < (s.card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr (Finset.powerset_nonempty _)
      have hfactor : (s.card : ℝ) ^ (2 * n - 1) * (s.card : ℝ) =
          (s.card : ℝ) ^ (2 * n) := by
        calc
          _ = (s.card : ℝ) ^ (2 * n - 1) * (s.card : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = (s.card : ℝ) ^ ((2 * n - 1) + 1) := (Real.rpow_add hs _ _).symm
          _ = _ := by rw [sub_add_cancel]
      rw [← mul_assoc, hfactor]
      simp only [s, Finset.card_powerset, primaryMomentConstant]
      ring

/-- The actual Taylor family used by the entropy theorem, with its canonical
outer-boundary bulk mask and a χ-independent explicit moment constant. -/
theorem scalarTaylor_primary_upper (m : ℝ) (degree : ℕ)
    (ends : E → V × V) (dim : E → ℕ) (w : E → ℝ) (A B C : Finset V)
    (hAB : Disjoint A B) (hABC : Disjoint (A ∪ B) C)
    (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty)
    (chosen base : V → Bool) (a : (V → Bool) → ℝ) (n : ℝ)
    (hgeo : DualDiagramAsymptotics.Geometry ends w (outerBoundary A B C)
      (internalBoundary A B) chosen base a n)
    (χ : ℝ) (hχ : 1 ≤ χ) (hdim : ∀ e, (dim e : ℝ) = χ ^ w e) :
    (∫ x, singularMoment (physicalPolynomial (PurificationTaylor.scalarPolynomial (m / 2) degree)
      χ (cutCost ends w base) ends dim (NetworkReplicaDualEnsemble.bulk (outerBoundary A B C))
      (terminalRegion (NetworkReplicaDualEnsemble.bulk (outerBoundary A B C)) A B) x) (2 * n)
      ∂tensorEnsemble (LocalIndex ends dim)) ≤
      primaryMomentConstant (PurificationTaylor.scalarPolynomial (m / 2) degree) n (Fintype.card V)
        (bulkSet (bulkMask A B C) (regionSet base)).card *
        χ^(-replicaCost n (cutCost ends w chosen - cutCost ends w base) (a chosen)) := by
  have he := congrArg (fun active : V → Bool =>
    ∫ x, singularMoment (physicalPolynomial (PurificationTaylor.scalarPolynomial (m / 2) degree)
      χ (cutCost ends w base) ends dim active (terminalRegion active A B) x) (2 * n)
      ∂tensorEnsemble (LocalIndex ends dim)) (bulk_outerBoundary A B C)
  dsimp only at he
  rw [he]
  exact physicalPolynomial_primary_upper
    (PurificationTaylor.scalarPolynomial (m / 2) degree)
    (PurificationTaylor.scalarPolynomial_zero (m / 2) degree)
    ends dim w A B C hAB hABC hA hB hC chosen base a n hgeo χ hχ hdim

#print axioms taylorComponent_congr_bulkU
#print axioms bulkSet_eq_self_of_subset
#print axioms taylor_component_primary_upper
#print axioms primaryMomentConstant_nonneg
#print axioms physicalPolynomial_primary_upper
#print axioms scalarTaylor_primary_upper
end
end ReflectedEntropy.PhysicalTaylorPrimary
