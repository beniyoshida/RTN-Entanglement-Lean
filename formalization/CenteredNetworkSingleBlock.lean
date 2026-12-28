import CenteredNetworkBlocks

/-! # Actual single whole-block averaging and dual centering

In the mixed dual correlation only the distinguished factor is centered.
These identities derive exactly the corresponding one-block Wick restriction.
-/
namespace ReflectedEntropy.CenteredNetworkSingleBlock
noncomputable section
open MeasureTheory Equiv ComplexGaussianWick CenteredNetworkWick CenteredNetworkBlocks
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
variable {α β ι : Type*} [Fintype α] [Fintype β] [Fintype ι]

def rawWord (a b : α → ι) (x : ι → Bool → ℝ) : ℂ :=
  ∏ r, gaussianDouble x (a r) (b r)

theorem rawWord_integrable (a b : α → ι) :
    Integrable (rawWord a b) (complexGaussianEnsemble ι) := by
  unfold rawWord
  simp only [gaussianDouble, Finset.prod_mul_distrib]
  exact replica_mixed_integrable _ _

theorem rawWord_wick (a b : α → ι) :
    (∫ x, rawWord a b x ∂complexGaussianEnsemble ι) =
      ∑ σ : Perm α, ∏ r, delta (a r) (b (σ r)) := by
  unfold rawWord
  simp only [gaussianDouble, Finset.prod_mul_distrib]
  rw [complexGaussian_wick]
  apply Finset.sum_congr (by ext; simp)
  intro σ _
  apply Finset.prod_congr rfl
  intro r _
  unfold delta
  split_ifs <;> rfl

/-- The distinguished factor is actually replaced by its Gaussian mean. -/
def averagedWord (tag : α → β) (a b : α → ι) (c : β) : (ι → Bool → ℝ) → ℂ :=
  partialProduct tag {c} a b

/-- Subtracting the actual one-factor mean is genuine centering of that
factor within the full Gaussian replica word. -/
def centeredWord (tag : α → β) (a b : α → ι) (c : β) (x : ι → Bool → ℝ) : ℂ :=
  rawWord a b x - averagedWord tag a b c x

theorem averagedWord_integrable (tag : α → β) (a b : α → ι) (c : β) :
    Integrable (averagedWord tag a b c) (complexGaussianEnsemble ι) :=
  partialProduct_integrable tag {c} a b

theorem centeredWord_integrable (tag : α → β) (a b : α → ι) (c : β) :
    Integrable (centeredWord tag a b c) (complexGaussianEnsemble ι) :=
  (rawWord_integrable a b).sub (averagedWord_integrable tag a b c)

/-- Gaussian averaging of one whole factor retains exactly its
block-preserving permutations. -/
theorem averagedWord_wick (tag : α → β) (a b : α → ι) (c : β) :
    (∫ x, averagedWord tag a b c x ∂complexGaussianEnsemble ι) =
      ∑ σ : Perm α, (if preservesBlock tag σ c then (1 : ℂ) else 0) *
        ∏ r, delta (a r) (b (σ r)) := by
  unfold averagedWord
  rw [partialProduct_wick, Finset.sum_filter]
  simp only [Finset.singleton_subset_iff, mem_preservedBlocks]
  apply Finset.sum_congr rfl
  intro σ _
  split_ifs <;> simp

/-- Actual single-factor centering retains precisely the permutations
which connect that whole factor to a different block. -/
theorem centeredWord_wick (tag : α → β) (a b : α → ι) (c : β) :
    (∫ x, centeredWord tag a b c x ∂complexGaussianEnsemble ι) =
      ∑ σ : Perm α, (if ¬preservesBlock tag σ c then (1 : ℂ) else 0) *
        ∏ r, delta (a r) (b (σ r)) := by
  unfold centeredWord
  rw [integral_sub (rawWord_integrable a b) (averagedWord_integrable tag a b c),
    rawWord_wick, averagedWord_wick, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro σ _
  by_cases h : preservesBlock tag σ c <;> simp [h]


/-- The actual averaged word factors as the selected factor's genuine mean
and the raw words in every other factor. -/
theorem averagedWord_factor (tag : α → β) (a b : α → ι) (c : β)
    (x : ι → Bool → ℝ) :
    averagedWord tag a b c x = blockMean tag a b c *
      ∏ q ∈ (Finset.univ : Finset β).erase c, blockWord tag a b q x := by
  classical
  unfold averagedWord partialProduct
  rw [← Finset.mul_prod_erase (Finset.univ : Finset β)
    (fun q => if q ∈ ({c} : Finset β) then blockMean tag a b q else blockWord tag a b q x)
    (Finset.mem_univ c)]
  simp only [Finset.mem_singleton, if_pos rfl]
  apply congrArg (fun z : ℂ => blockMean tag a b c * z)
  apply Finset.prod_congr rfl
  intro q hq
  exact if_neg (Finset.ne_of_mem_erase hq)

/-- Single-block centering is exactly centering its actual whole factor,
with all remaining factor words unchanged. -/
theorem centeredWord_factor (tag : α → β) (a b : α → ι) (c : β)
    (x : ι → Bool → ℝ) :
    centeredWord tag a b c x = (blockWord tag a b c x - blockMean tag a b c) *
      ∏ q ∈ (Finset.univ : Finset β).erase c, blockWord tag a b q x := by
  classical
  unfold centeredWord rawWord
  rw [← product_blockWord tag a b x, averagedWord_factor,
    ← Finset.mul_prod_erase (Finset.univ : Finset β)
      (fun q => blockWord tag a b q x) (Finset.mem_univ c)]
  ring

/-- Preserving a singleton block is precisely fixing its unique replica. -/
theorem preserves_singleton_iff (tag : α → β) (c : β) (r₀ : α)
    (hfiber : ∀ r, tag r = c ↔ r = r₀) (σ : Perm α) :
    preservesBlock tag σ c ↔ σ r₀ = r₀ := by
  rw [preservesBlock_iff]
  constructor
  · intro h
    exact (hfiber (σ r₀)).mp (h r₀ ((hfiber r₀).mpr rfl))
  · intro h r hr
    have he : r = r₀ := (hfiber r).mp hr
    rw [he, h]
    exact (hfiber r₀).mpr rfl

/-- The actual local dual-correlation factor: its distinguished whole block
is centered in U and averaged outside U; the other factor remains random. -/
def dualWord (center : Bool) (tag : α → β) (a b : α → ι) (c : β)
    (x : ι → Bool → ℝ) : ℂ :=
  if center = true then centeredWord tag a b c x else averagedWord tag a b c x

def dualAllowed (center : Bool) (tag : α → β) (c : β) (σ : Perm α) : Prop :=
  if center = true then ¬preservesBlock tag σ c else preservesBlock tag σ c

theorem dualWord_integrable (center : Bool) (tag : α → β) (a b : α → ι) (c : β) :
    Integrable (dualWord center tag a b c) (complexGaussianEnsemble ι) := by
  unfold dualWord
  by_cases h : center = true
  · simp only [h, if_true]
    exact centeredWord_integrable tag a b c
  · simp only [h, Bool.false_eq_true, if_false]
    exact averagedWord_integrable tag a b c

theorem dualWord_wick (center : Bool) (tag : α → β) (a b : α → ι) (c : β) :
    (∫ x, dualWord center tag a b c x ∂complexGaussianEnsemble ι) =
      ∑ σ : Perm α, (if dualAllowed center tag c σ then (1 : ℂ) else 0) *
        ∏ r, delta (a r) (b (σ r)) := by
  unfold dualWord dualAllowed
  by_cases h : center = true
  · simp only [h, if_true]
    exact centeredWord_wick tag a b c
  · simp only [h, Bool.false_eq_true, if_false]
    exact averagedWord_wick tag a b c

#print axioms rawWord_integrable
#print axioms rawWord_wick
#print axioms averagedWord_integrable
#print axioms centeredWord_integrable
#print axioms averagedWord_wick
#print axioms centeredWord_wick
#print axioms dualWord_integrable
#print axioms dualWord_wick
#print axioms averagedWord_factor
#print axioms centeredWord_factor
#print axioms preserves_singleton_iff
end
end ReflectedEntropy.CenteredNetworkSingleBlock
