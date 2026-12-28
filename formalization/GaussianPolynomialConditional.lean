import GaussianBlockConditional
import NetworkPolynomial

/-! # Conditional Gaussian integrability of actual tensor polynomials -/
namespace ReflectedEntropy.GaussianPolynomialConditional
noncomputable section
open MeasureTheory MvPolynomial GaussianStein NetworkPolynomial GaussianBlockConditional
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
variable {V : Type*} [Fintype V] {ι : V → Type*} [∀ v, Fintype (ι v)]

/-- Substitute fixed coordinates outside the averaging set and retain actual
Gaussian polynomial variables inside it. -/
def restrictedPolynomial (S : Finset V) (x : TensorSample ι) (p : Poly ι) :
    Poly (fun v : {v : V // v ∈ S} => ι v.val) :=
  eval₂Hom C (fun q : ScalarIndex ι => if h : q.1 ∈ S then X ⟨⟨q.1, h⟩, q.2⟩
    else C ((flattenTensor x q : ℝ) : ℂ)) p

omit [Fintype V] [∀ v, Fintype (ι v)] in
theorem eval_restrictedPolynomial (S : Finset V) (x : TensorSample ι) (p : Poly ι)
    (y : (v : {v : V // v ∈ S}) → ι v.val → Bool → ℝ) :
    evalReal (restrictedPolynomial S x p) (flattenTensor y) =
      evalReal p (flattenTensor (merge S x y)) := by
  unfold restrictedPolynomial evalReal
  rw [map_eval₂Hom]
  apply eval₂Hom_congr ?_ ?_ rfl
  · ext c
    simp
  · funext q
    dsimp [flattenTensor, merge]
    split <;> rename_i h <;> simp [h]

omit [Fintype V] in
/-- Every actual complex polynomial in Gaussian tensor coordinates remains
integrable after fixing any complementary set of tensor coordinates. -/
theorem polynomial_merge_integrable (S : Finset V) (x : TensorSample ι) (p : Poly ι) :
    Integrable (fun y => evalReal p (flattenTensor (merge S x y)))
      (TensorNetworkWick.tensorEnsemble (fun v : {v : V // v ∈ S} => ι v.val)) := by
  have hi := evalReal_integrable (restrictedPolynomial S x p)
  have h := ((flattenTensor_measurePreserving
    (J := fun v : {v : V // v ∈ S} => ι v.val)).integrable_comp
      hi.aestronglyMeasurable).mpr hi
  have he : (fun y => evalReal (restrictedPolynomial S x p) (flattenTensor y)) =
      (fun y => evalReal p (flattenTensor (merge S x y))) := funext (eval_restrictedPolynomial S x p)
  exact he ▸ h

#print axioms eval_restrictedPolynomial
#print axioms polynomial_merge_integrable
end
end ReflectedEntropy.GaussianPolynomialConditional
