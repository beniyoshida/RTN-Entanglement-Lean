import TensorScaling
import ComplexGaussianWick
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Actual Gaussian tensor-contraction moments

The observable is the explicit boundary amplitude from `TensorScaling`, with
independent complex Gaussian tensor entries at every vertex. Its replica
integrals are expanded into internal-index sums and genuine vertex Wick sums.
No contraction formula or desired index-loop identity is a hypothesis.
-/

namespace ReflectedEntropy.TensorNetworkWick

open MeasureTheory
open TensorScaling ComplexGaussianWick
open scoped BigOperators

attribute [local instance] Classical.propDecidable

variable {V I B α : Type*} [Fintype V] [Fintype I] [Fintype α]
variable {J : V → Type*} [∀ v, Fintype (J v)]

/-- Independent actual Gaussian tensors, with arbitrary finite local indices. -/
noncomputable def tensorEnsemble (J : V → Type*) [∀ v, Fintype (J v)] :
    Measure ((v : V) → J v → Bool → ℝ) :=
  Measure.pi (fun v => complexGaussianEnsemble (J v))

instance : IsProbabilityMeasure (tensorEnsemble J) := by
  constructor
  rw [tensorEnsemble, Measure.pi_univ]
  simp

/-- A random tensor entry in the actual product ensemble. -/
noncomputable def tensorEntry (x : (v : V) → J v → Bool → ℝ) (v : V) (j : J v) : ℂ :=
  coordinate (x v) j

/-- An actual boundary amplitude with these Gaussian tensors. -/
noncomputable def gaussianAmplitude (K : B → I → ℂ)
    (localAssignment : (v : V) → I → J v)
    (x : (v : V) → J v → Bool → ℝ) : B → ℂ :=
  contractionAmplitude K localAssignment (tensorEntry x)

/-- Products of vertex replica monomials are integrable. -/
theorem vertex_replica_integrable
    (a b : (v : V) → α → J v) :
    Integrable (fun x => ∏ v, ((∏ r, tensorEntry x v (a v r)) *
      ∏ r, star (tensorEntry x v (b v r)))) (tensorEnsemble J) := by
  letI : ∀ v, MeasureSpace (J v → Bool → ℝ) := fun v => ⟨complexGaussianEnsemble (J v)⟩
  letI : ∀ v, IsProbabilityMeasure (volume : Measure (J v → Bool → ℝ)) :=
    fun v => inferInstanceAs (IsProbabilityMeasure (complexGaussianEnsemble (J v)))
  change Integrable (fun x : (v : V) → J v → Bool → ℝ =>
    ∏ v, ((∏ r, coordinate (x v) (a v r)) * ∏ r, star (coordinate (x v) (b v r)))) volume
  exact Integrable.fintype_prod_dep (fun v => replica_mixed_integrable (a v) (b v))

/-- Genuine independent-vertex Wick integration. -/
theorem vertex_replica_wick
    (a b : (v : V) → α → J v) :
    (∫ x, ∏ v, ((∏ r, tensorEntry x v (a v r)) *
      ∏ r, star (tensorEntry x v (b v r))) ∂tensorEnsemble J) =
      ∏ v, ∑ σ : Equiv.Perm α, ∏ r,
        if b v (σ r) = a v r then (1 : ℂ) else 0 := by
  letI : ∀ v, MeasureSpace (J v → Bool → ℝ) := fun v => ⟨complexGaussianEnsemble (J v)⟩
  letI : ∀ v, IsProbabilityMeasure (volume : Measure (J v → Bool → ℝ)) :=
    fun v => inferInstanceAs (IsProbabilityMeasure (complexGaussianEnsemble (J v)))
  change (∫ x : (v : V) → J v → Bool → ℝ,
    ∏ v, ((∏ r, coordinate (x v) (a v r)) * ∏ r, star (coordinate (x v) (b v r)))) = _
  rw [integral_fintype_prod_eq_prod V
    (fun v x => (∏ r, coordinate x (a v r)) * ∏ r, star (coordinate x (b v r)))]
  exact Finset.prod_congr rfl (fun v _ => complexGaussian_wick (a v) (b v))

/-- The deterministic coefficient for a full replica assignment. -/
def replicaCoefficient (K : B → I → ℂ) (boundary : α → B) (indices : α → I) : ℂ :=
  ∏ r, K (boundary r) (indices r)

omit [∀ v, Fintype (J v)] in
/-- Exact finite expansion of a product of boundary contraction amplitudes. -/
theorem contraction_replica_expansion (K : B → I → ℂ)
    (localAssignment : (v : V) → I → J v) (T : (v : V) → J v → ℂ)
    (boundary : α → B) :
    (∏ r, contractionAmplitude K localAssignment T (boundary r)) =
      ∑ indices : α → I, replicaCoefficient K boundary indices *
        ∏ v, ∏ r, T v (localAssignment v (indices r)) := by
  simp only [contractionAmplitude]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro indices _
  rw [Finset.prod_mul_distrib, Finset.prod_comm]
  rfl

omit [∀ v, Fintype (J v)] in
/-- The actual ket-bra replica observable is a finite sum of independent
vertex monomials. The deterministic bonds and boundary constraints are arbitrary. -/
theorem contraction_mixed_expansion (K : B → I → ℂ)
    (localAssignment : (v : V) → I → J v) (T : (v : V) → J v → ℂ)
    (ket bra : α → B) :
    ((∏ r, contractionAmplitude K localAssignment T (ket r)) *
      ∏ r, star (contractionAmplitude K localAssignment T (bra r))) =
      ∑ i : α → I, ∑ j : α → I,
        (replicaCoefficient K ket i * star (replicaCoefficient K bra j)) *
        ∏ v, ((∏ r, T v (localAssignment v (i r))) *
          ∏ r, star (T v (localAssignment v (j r)))) := by
  have hstar : (∏ r, star (contractionAmplitude K localAssignment T (bra r))) =
      star (∏ r, contractionAmplitude K localAssignment T (bra r)) := by simp
  rw [hstar, contraction_replica_expansion, contraction_replica_expansion]
  simp only [star_sum, star_mul, star_prod]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.prod_mul_distrib]
  ring

/-- The actual mixed boundary contraction is integrable at every replica order. -/
theorem gaussianAmplitude_mixed_integrable (K : B → I → ℂ)
    (localAssignment : (v : V) → I → J v) (ket bra : α → B) :
    Integrable (fun x => (∏ r, gaussianAmplitude K localAssignment x (ket r)) *
      ∏ r, star (gaussianAmplitude K localAssignment x (bra r))) (tensorEnsemble J) := by
  have H : (fun x => (∏ r, gaussianAmplitude K localAssignment x (ket r)) *
      ∏ r, star (gaussianAmplitude K localAssignment x (bra r))) =
      fun x => ∑ i : α → I, ∑ j : α → I,
        (replicaCoefficient K ket i * star (replicaCoefficient K bra j)) *
        ∏ v, ((∏ r, tensorEntry x v (localAssignment v (i r))) *
          ∏ r, star (tensorEntry x v (localAssignment v (j r)))) := by
    funext x
    exact contraction_mixed_expansion K localAssignment (tensorEntry x) ket bra
  rw [H]
  apply integrable_finset_sum
  intro i _
  apply integrable_finset_sum
  intro j _
  exact (vertex_replica_integrable (fun v r => localAssignment v (i r))
    (fun v r => localAssignment v (j r))).const_mul _

/-- Exact Wick moment formula for the actual tensor-network boundary amplitudes.
This includes cyclic networks, parallel bonds, and arbitrary boundary tensors
through the explicit finite contraction data. -/
theorem gaussianAmplitude_mixed_wick (K : B → I → ℂ)
    (localAssignment : (v : V) → I → J v) (ket bra : α → B) :
    (∫ x, (∏ r, gaussianAmplitude K localAssignment x (ket r)) *
      ∏ r, star (gaussianAmplitude K localAssignment x (bra r)) ∂tensorEnsemble J) =
      ∑ i : α → I, ∑ j : α → I,
        (replicaCoefficient K ket i * star (replicaCoefficient K bra j)) *
        ∏ v, ∑ σ : Equiv.Perm α, ∏ r,
          if localAssignment v (j (σ r)) = localAssignment v (i r) then (1 : ℂ) else 0 := by
  have H : (fun x => (∏ r, gaussianAmplitude K localAssignment x (ket r)) *
      ∏ r, star (gaussianAmplitude K localAssignment x (bra r))) =
      fun x => ∑ i : α → I, ∑ j : α → I,
        (replicaCoefficient K ket i * star (replicaCoefficient K bra j)) *
        ∏ v, ((∏ r, tensorEntry x v (localAssignment v (i r))) *
          ∏ r, star (tensorEntry x v (localAssignment v (j r)))) := by
    funext x
    exact contraction_mixed_expansion K localAssignment (tensorEntry x) ket bra
  have hint (i j : α → I) :=
    (vertex_replica_integrable (fun v r => localAssignment v (i r))
      (fun v r => localAssignment v (j r))).const_mul
      (replicaCoefficient K ket i * star (replicaCoefficient K bra j))
  rw [H, integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => hint i j))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finset_sum _ (fun j _ => hint i j)]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_const_mul, vertex_replica_wick]

/-- Replica moments with unit deterministic contraction weights. -/
theorem gaussianAmplitude_unweighted_wick
    (localAssignment : (v : V) → I → J v) :
    (∫ x, (∏ _r : α, gaussianAmplitude (fun (_ : Unit) (_ : I) => 1)
      localAssignment x ()) *
      ∏ _r : α, star (gaussianAmplitude (fun (_ : Unit) (_ : I) => 1)
        localAssignment x ()) ∂tensorEnsemble J) =
      ∑ i : α → I, ∑ j : α → I, ∏ v, ∑ σ : Equiv.Perm α, ∏ r,
        if localAssignment v (j (σ r)) = localAssignment v (i r) then (1 : ℂ) else 0 := by
  simpa only [replicaCoefficient, Finset.prod_const_one, star_one, one_mul]
    using gaussianAmplitude_mixed_wick (fun (_ : Unit) (_ : I) => 1)
      localAssignment (fun _ : α => ()) (fun _ : α => ())

/-- A product with Gaussian replica entries at selected vertices and
deterministic boundary wiring at the other vertices is integrable. -/
theorem vertex_masked_replica_integrable (active : V → Bool)
    (a b : (v : V) → α → J v) (c : V → ℂ) :
    Integrable (fun x => ∏ v, match active v with
      | true => (∏ r, tensorEntry x v (a v r)) * ∏ r, star (tensorEntry x v (b v r))
      | false => c v) (tensorEnsemble J) := by
  letI : ∀ v, MeasureSpace (J v → Bool → ℝ) := fun v => ⟨complexGaussianEnsemble (J v)⟩
  letI : ∀ v, IsProbabilityMeasure (volume : Measure (J v → Bool → ℝ)) :=
    fun v => inferInstanceAs (IsProbabilityMeasure (complexGaussianEnsemble (J v)))
  let f : (v : V) → (J v → Bool → ℝ) → ℂ := fun v x => match active v with
    | true => (∏ r, coordinate x (a v r)) * ∏ r, star (coordinate x (b v r))
    | false => c v
  change Integrable (fun x : (v : V) → J v → Bool → ℝ => ∏ v, f v (x v)) volume
  apply Integrable.fintype_prod_dep
  intro v
  cases h : active v <;> simp only [f, h]
  · exact integrable_const (c v)
  · exact replica_mixed_integrable (a v) (b v)

/-- Actual independent Gaussian integration at selected vertices leaves
fixed terminal contraction factors untouched. -/
theorem vertex_masked_replica_wick (active : V → Bool)
    (a b : (v : V) → α → J v) (c : V → ℂ) :
    (∫ x, ∏ v, match active v with
      | true => (∏ r, tensorEntry x v (a v r)) * ∏ r, star (tensorEntry x v (b v r))
      | false => c v
      ∂tensorEnsemble J) =
      ∏ v, match active v with
        | true => ∑ σ : Equiv.Perm α, ∏ r,
            if b v (σ r) = a v r then (1 : ℂ) else 0
        | false => c v := by
  letI : ∀ v, MeasureSpace (J v → Bool → ℝ) := fun v => ⟨complexGaussianEnsemble (J v)⟩
  letI : ∀ v, IsProbabilityMeasure (volume : Measure (J v → Bool → ℝ)) :=
    fun v => inferInstanceAs (IsProbabilityMeasure (complexGaussianEnsemble (J v)))
  let f : (v : V) → (J v → Bool → ℝ) → ℂ := fun v x => match active v with
    | true => (∏ r, coordinate x (a v r)) * ∏ r, star (coordinate x (b v r))
    | false => c v
  change (∫ x : (v : V) → J v → Bool → ℝ, ∏ v, f v (x v)) = _
  rw [integral_fintype_prod_eq_prod V f]
  apply Finset.prod_congr rfl
  intro v _
  cases h : active v <;> simp only [f, h]
  · simp
  · exact complexGaussian_wick (a v) (b v)

section GramWords

variable {C : Type*} [Fintype B] [Fintype C]

/-- The actual reduced Gram matrix of a tensor-network boundary state. -/
noncomputable def gaussianGram (K : B × C → I → ℂ)
    (localAssignment : (v : V) → I → J v)
    (x : (v : V) → J v → Bool → ℝ) (b b' : B) : ℂ :=
  ∑ c : C, gaussianAmplitude K localAssignment x (b, c) *
    star (gaussianAmplitude K localAssignment x (b', c))

/-- A permutation contraction of an arbitrary mixed word of actual Gram
matrices. Choosing the replica cycle gives the usual mixed trace word. -/
noncomputable def gaussianGramWord (K : α → B × C → I → ℂ)
    (localAssignment : (v : V) → I → J v) (σ : Equiv.Perm α)
    (x : (v : V) → J v → Bool → ℝ) : ℂ :=
  ∑ b : α → B, ∏ r, gaussianGram (K r) localAssignment x (b r) (b (σ r))

/-- Replica tags allow different deterministic boundary weights at every
position of a mixed Gram word. -/
def wordKernel (K : α → B × C → I → ℂ) (z : α × B × C) : I → ℂ := K z.1 z.2

omit [∀ v, Fintype (J v)] in
/-- The actual Gram matrix contraction expands into ket-bra boundary
amplitudes, including arbitrary mixed words. -/
theorem gaussianGramWord_expansion (K : α → B × C → I → ℂ)
    (localAssignment : (v : V) → I → J v) (σ : Equiv.Perm α)
    (x : (v : V) → J v → Bool → ℝ) :
    gaussianGramWord K localAssignment σ x =
      ∑ b : α → B, ∑ c : α → C,
        (∏ r, gaussianAmplitude (wordKernel K) localAssignment x (r, b r, c r)) *
        ∏ r, star (gaussianAmplitude (wordKernel K) localAssignment x (r, b (σ r), c r)) := by
  unfold gaussianGramWord gaussianGram
  apply Finset.sum_congr rfl
  intro b _
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.prod_mul_distrib]
  rfl

/-- Every actual mixed Gram word has a genuine finite Gaussian integral. -/
theorem gaussianGramWord_integrable (K : α → B × C → I → ℂ)
    (localAssignment : (v : V) → I → J v) (σ : Equiv.Perm α) :
    Integrable (gaussianGramWord K localAssignment σ) (tensorEnsemble J) := by
  have H : gaussianGramWord K localAssignment σ =
      fun x => ∑ b : α → B, ∑ c : α → C,
        (∏ r, gaussianAmplitude (wordKernel K) localAssignment x (r, b r, c r)) *
        ∏ r, star (gaussianAmplitude (wordKernel K) localAssignment x (r, b (σ r), c r)) :=
    funext (gaussianGramWord_expansion K localAssignment σ)
  rw [H]
  apply integrable_finset_sum
  intro b _
  apply integrable_finset_sum
  intro c _
  exact gaussianAmplitude_mixed_integrable (wordKernel K) localAssignment
    (fun r => (r, b r, c r)) (fun r => (r, b (σ r), c r))

/-- Exact Wick integration for arbitrary actual mixed Gram matrix words.
The Gram matrices are constructed from the tensor-network amplitudes above. -/
theorem gaussianGramWord_wick (K : α → B × C → I → ℂ)
    (localAssignment : (v : V) → I → J v) (σ : Equiv.Perm α) :
    (∫ x, gaussianGramWord K localAssignment σ x ∂tensorEnsemble J) =
      ∑ b : α → B, ∑ c : α → C, ∑ i : α → I, ∑ j : α → I,
        (replicaCoefficient (wordKernel K) (fun r => (r, b r, c r)) i *
          star (replicaCoefficient (wordKernel K) (fun r => (r, b (σ r), c r)) j)) *
        ∏ v, ∑ τ : Equiv.Perm α, ∏ r,
          if localAssignment v (j (τ r)) = localAssignment v (i r) then (1 : ℂ) else 0 := by
  have H : gaussianGramWord K localAssignment σ =
      fun x => ∑ b : α → B, ∑ c : α → C,
        (∏ r, gaussianAmplitude (wordKernel K) localAssignment x (r, b r, c r)) *
        ∏ r, star (gaussianAmplitude (wordKernel K) localAssignment x (r, b (σ r), c r)) :=
    funext (gaussianGramWord_expansion K localAssignment σ)
  have hint (b : α → B) (c : α → C) :=
    gaussianAmplitude_mixed_integrable (wordKernel K) localAssignment
      (fun r => (r, b r, c r)) (fun r => (r, b (σ r), c r))
  rw [H, integral_finset_sum _ (fun b _ => integrable_finset_sum _ (fun c _ => hint b c))]
  apply Finset.sum_congr rfl
  intro b _
  rw [integral_finset_sum _ (fun c _ => hint b c)]
  exact Finset.sum_congr rfl (fun c _ =>
    gaussianAmplitude_mixed_wick (wordKernel K) localAssignment
      (fun r => (r, b r, c r)) (fun r => (r, b (σ r), c r)))

end GramWords

end ReflectedEntropy.TensorNetworkWick

#print axioms ReflectedEntropy.TensorNetworkWick.vertex_replica_integrable
#print axioms ReflectedEntropy.TensorNetworkWick.vertex_replica_wick
#print axioms ReflectedEntropy.TensorNetworkWick.contraction_replica_expansion
#print axioms ReflectedEntropy.TensorNetworkWick.contraction_mixed_expansion
#print axioms ReflectedEntropy.TensorNetworkWick.gaussianAmplitude_mixed_integrable
#print axioms ReflectedEntropy.TensorNetworkWick.gaussianAmplitude_mixed_wick
#print axioms ReflectedEntropy.TensorNetworkWick.gaussianAmplitude_unweighted_wick
#print axioms ReflectedEntropy.TensorNetworkWick.vertex_masked_replica_integrable
#print axioms ReflectedEntropy.TensorNetworkWick.vertex_masked_replica_wick
#print axioms ReflectedEntropy.TensorNetworkWick.gaussianGramWord_expansion
#print axioms ReflectedEntropy.TensorNetworkWick.gaussianGramWord_integrable
#print axioms ReflectedEntropy.TensorNetworkWick.gaussianGramWord_wick
