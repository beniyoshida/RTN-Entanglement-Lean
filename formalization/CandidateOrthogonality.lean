import CandidateNetworkEntropy

/-! # Actual averaged orthogonality of centered candidate vectors

The statement is entrywise covariance zero, hence stronger than vanishing
averaged Hilbert-Schmidt pairing. It does not assert samplewise orthogonality
or orthogonal supports of normalized marginals.
-/
namespace ReflectedEntropy.CandidateOrthogonality
noncomputable section
open Matrix MeasureTheory Equiv ComplexGaussianWick TensorNetworkWick
  TensorContractions
  CenteredNetworkWick NetworkReplicaHermitian NetworkReplicaGraph
  NetworkReplicaDualSewing NetworkReplicaSewing CandidateNetworkEntropy
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι]

theorem centered_mean_zero (i j : ι) :
    (∫ x, centeredDouble x i j ∂complexGaussianEnsemble ι)=0 := by
  have H := centered_wick (fun _ : Unit => i) (fun _ : Unit => j)
  have hs : ∀ σ : Perm Unit, ¬∀ r, σ r≠r := fun σ h => h () (Subsingleton.elim _ _)
  simpa [hs] using H

def localFactor (active center : Bool) (i j : ι) (x : ι → Bool → ℝ) : ℂ :=
  if active=true then if center=true then centeredDouble x i j else delta i j else 1

theorem local_covariance_integrable (active U W : Bool) (i j k l : ι) :
    Integrable (fun x => localFactor active U i j x * star (localFactor active W k l x))
      (complexGaussianEnsemble ι) := by
  have H1 (i j : ι) : Integrable (fun x => centeredDouble x i j) (complexGaussianEnsemble ι) := by
    simpa only [Fintype.prod_unique] using centered_integrable (fun _ : Unit => i) (fun _ : Unit => j)
  have H2 : Integrable (fun x => centeredDouble x i j * centeredDouble x l k)
      (complexGaussianEnsemble ι) := by
    have H := centered_integrable (fun b : Bool => if b then i else l)
      (fun b : Bool => if b then j else k)
    simpa using H
  cases active <;> cases U <;> cases W <;>
    simp only [localFactor, Bool.false_eq_true, if_false, if_true, star_one, one_mul] <;>
    first
    | exact integrable_const _
    | simpa only [star_centeredDouble] using H2
    | exact (H1 i j).mul_const _
    | simpa only [star_centeredDouble] using (H1 l k).const_mul _

theorem local_covariance_zero (U W : Bool) (hUW : U≠W) (i j k l : ι) :
    (∫ x, localFactor true U i j x * star (localFactor true W k l x)
      ∂complexGaussianEnsemble ι)=0 := by
  cases U <;> cases W <;> simp_all only [ne_eq, not_true_eq_false]
  · simp only [localFactor, if_true, Bool.false_eq_true, if_false, star_centeredDouble]
    rw [integral_const_mul, centered_mean_zero, mul_zero]
  · simp only [localFactor, if_true, Bool.false_eq_true, if_false]
    rw [integral_mul_const, centered_mean_zero, zero_mul]

variable {V K L : Type*} [Fintype V] [Fintype K] [Fintype L]
  {J : V → Type*} [∀ v, Fintype (J v)]

def term (active U : V → Bool) (a b : (v : V) → J v)
    (x : (v : V) → J v → Bool → ℝ) : ℂ :=
  ∏ v, localFactor (active v) (U v) (a v) (b v) (x v)

theorem term_covariance_integrable (active U W : V → Bool)
    (a b c d : (v : V) → J v) :
    Integrable (fun x => term active U a b x * star (term active W c d x)) (tensorEnsemble J) := by
  letI : ∀ v, MeasureSpace (J v → Bool → ℝ) := fun v => ⟨complexGaussianEnsemble (J v)⟩
  letI : ∀ v, IsProbabilityMeasure (volume : Measure (J v → Bool → ℝ)) :=
    fun v => inferInstanceAs (IsProbabilityMeasure (complexGaussianEnsemble (J v)))
  simp only [term, star_prod, ← Finset.prod_mul_distrib]
  change Integrable (fun x : (v : V) → J v → Bool → ℝ =>
    ∏ v, localFactor (active v) (U v) (a v) (b v) (x v) *
      star (localFactor (active v) (W v) (c v) (d v) (x v))) volume
  exact Integrable.fintype_prod_dep (fun v : V =>
    local_covariance_integrable (active v) (U v) (W v) (a v) (b v) (c v) (d v))

theorem term_covariance_zero (active U W : V → Bool)
    (a b c d : (v : V) → J v) (v : V) (hv : active v=true) (hUW : U v≠W v) :
    (∫ x, term active U a b x * star (term active W c d x) ∂tensorEnsemble J)=0 := by
  letI : ∀ v, MeasureSpace (J v → Bool → ℝ) := fun v => ⟨complexGaussianEnsemble (J v)⟩
  letI : ∀ v, IsProbabilityMeasure (volume : Measure (J v → Bool → ℝ)) :=
    fun v => inferInstanceAs (IsProbabilityMeasure (complexGaussianEnsemble (J v)))
  simp only [term, star_prod, ← Finset.prod_mul_distrib]
  change (∫ x : (v : V) → J v → Bool → ℝ,
    ∏ v, localFactor (active v) (U v) (a v) (b v) (x v) *
      star (localFactor (active v) (W v) (c v) (d v) (x v)))=0
  rw [integral_fintype_prod_eq_prod V (E := fun v : V => J v → Bool → ℝ)
    (fun v x => localFactor (active v) (U v) (a v) (b v) x *
      star (localFactor (active v) (W v) (c v) (d v) x))]
  apply Finset.prod_eq_zero (Finset.mem_univ v)
  rw [hv]
  exact local_covariance_zero _ _ hUW _ _ _ _

theorem sum_covariance_zero {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : K → Ω → ℂ) (g : L → Ω → ℂ)
    (hi : ∀ k l, Integrable (fun x => f k x * star (g l x)) μ)
    (hz : ∀ k l, (∫ x, f k x * star (g l x) ∂μ)=0) :
    (∫ x, (∑ k, f k x)*star (∑ l, g l x) ∂μ)=0 := by
  simp only [star_sum, Finset.sum_mul, Finset.mul_sum]
  rw [integral_finset_sum _ (fun l _ => integrable_finset_sum _ (fun k _ => hi k l))]
  simp_rw [integral_finset_sum _ (fun k _ => hi k _), hz, Finset.sum_const_zero]

def contraction (active U : V → Bool) (a b : K → (v : V) → J v)
    (weights : K → ℂ) (x : (v : V) → J v → Bool → ℝ) : ℂ :=
  ∑ k, weights k * term active U (a k) (b k) x

theorem contraction_covariance (active U W : V → Bool)
    (a b : K → (v : V) → J v) (c d : L → (v : V) → J v)
    (weights : K → ℂ) (weights' : L → ℂ)
    (v : V) (hv : active v=true) (hUW : U v≠W v) :
    (∫ x, contraction active U a b weights x * star (contraction active W c d weights' x)
      ∂tensorEnsemble J)=0 := by
  apply sum_covariance_zero
  · intro k l
    have H := (term_covariance_integrable active U W (a k) (b k) (c l) (d l)).const_mul
      (weights k*star (weights' l))
    convert H using 1
    funext x
    simp only [StarMul.star_mul]
    ring
  · intro k l
    have HE (x : (v : V) → J v → Bool → ℝ) :
        (weights k*term active U (a k) (b k) x)*star (weights' l*term active W (c l) (d l) x)=
        (weights k*star (weights' l))*(term active U (a k) (b k) x*star (term active W (c l) (d l) x)) := by
      simp only [StarMul.star_mul]
      ring
    simp_rw [HE]
    rw [integral_const_mul, term_covariance_zero active U W _ _ _ _ v hv hUW, mul_zero]

variable {E : Type*} [Fintype E]

theorem openDouble_eq_contraction (ends : E → V × V) (dim : E → ℕ)
    (active U : V → Bool) (b c : Boundary ends dim active)
    (x : (v : V) → LocalIndex ends dim v → Bool → ℝ) :
    openDouble ends dim active (componentLocal ends dim active U x) b c =
      contraction active U
        (fun ij v => graphAssignment ends dim v ij.1)
        (fun ij v => graphAssignment ends dim v ij.2)
        (fun ij : ((e : E) → Fin (dim e)) × ((e : E) → Fin (dim e)) =>
          boundaryKernel ends dim active b ij.1 * boundaryKernel ends dim active c ij.2) x := by
  unfold openDouble contraction
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  have H := vertex_split active
    (fun v => if U v=true then centeredDouble (x v) (graphAssignment ends dim v i) (graphAssignment ends dim v j)
      else delta (graphAssignment ends dim v i) (graphAssignment ends dim v j)) (fun _ => 1)
  have H' := H.symm
  simp only [componentLocal, Finset.prod_const_one, mul_one] at H'
  refine H'.trans ?_
  apply Finset.prod_congr rfl
  intro v _
  unfold localFactor
  split_ifs <;> first
  | rfl
  | exact congrArg (fun q : DecidableEq (LocalIndex ends dim v) =>
      @centeredDouble _ q (x v) (graphAssignment ends dim v i)
        (graphAssignment ends dim v j)) (Subsingleton.elim _ _)
  | exact congrArg (fun q : DecidableEq (LocalIndex ends dim v) =>
      @delta _ q (graphAssignment ends dim v i)
        (graphAssignment ends dim v j)) (Subsingleton.elim _ _)

theorem openDouble_covariance_zero (ends : E → V × V) (dim : E → ℕ)
    (active U W : V → Bool) (v : V) (hv : active v=true) (hUW : U v≠W v)
    (b c d e : Boundary ends dim active) :
    (∫ x, openDouble ends dim active (componentLocal ends dim active U x) b c *
      star (openDouble ends dim active (componentLocal ends dim active W x) d e)
      ∂tensorEnsemble (LocalIndex ends dim))=0 := by
  simp_rw [openDouble_eq_contraction]
  exact contraction_covariance active U W _ _ _ _ _ _ v hv hUW

#print axioms centered_mean_zero
#print axioms local_covariance_integrable
#print axioms local_covariance_zero
#print axioms term_covariance_integrable
#print axioms term_covariance_zero
#print axioms sum_covariance_zero
#print axioms contraction_covariance
#print axioms openDouble_eq_contraction
#print axioms openDouble_covariance_zero
end
end ReflectedEntropy.CandidateOrthogonality
