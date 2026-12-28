import CenteredNetworkWick

/-! # Gaussian averaging and centering of whole replica blocks

Each block is a product of any number of Gaussian doubles. The fiber Wick
identity below derives the block-preserving permutation restriction from
actual integrals and the explicit permutation fiber equivalence.
-/
namespace ReflectedEntropy.CenteredNetworkBlocks
noncomputable section
open MeasureTheory Equiv ComplexGaussianWick CenteredNetworkWick
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
variable {α β ι : Type*} [Fintype α] [Fintype β] [Fintype ι]

/-- The actual Gaussian word formed by one whole replica block. -/
def blockWord (tag : α → β) (a b : α → ι) (c : β) (x : ι → Bool → ℝ) : ℂ :=
  ∏ r : {r : α // tag r = c}, gaussianDouble x (a r.val) (b r.val)

/-- Its genuine Gaussian mean. -/
def blockMean (tag : α → β) (a b : α → ι) (c : β) : ℂ :=
  ∫ x, blockWord tag a b c x ∂complexGaussianEnsemble ι

theorem blockWord_integrable (tag : α → β) (a b : α → ι) (c : β) :
    Integrable (blockWord tag a b c) (complexGaussianEnsemble ι) := by
  unfold blockWord
  simp only [gaussianDouble, Finset.prod_mul_distrib]
  exact replica_mixed_integrable _ _

/-- Actual block means are their full within-block Wick sums. -/
theorem blockMean_wick (tag : α → β) (a b : α → ι) (c : β) :
    blockMean tag a b c =
      ∑ σ : Perm {r : α // tag r = c}, ∏ r : {r : α // tag r = c},
        delta (a r.val) (b (σ r).val) := by
  unfold blockMean blockWord
  simp only [gaussianDouble, Finset.prod_mul_distrib]
  rw [complexGaussian_wick]
  apply Finset.sum_congr (by ext; simp)
  intro σ _
  apply Finset.prod_congr rfl
  intro r _
  unfold delta
  split_ifs <;> rfl

/-- Genuine whole-block averaging restricts Wick permutations to preserve
all block fibers, derived from actual Gaussian means and an explicit bijection. -/
theorem product_blockMean_wick (tag : α → β) (a b : α → ι) :
    (∏ c, blockMean tag a b c) =
      ∑ σ : {σ : Perm α // ∀ r, tag (σ r) = tag r},
        ∏ r, delta (a r) (b (σ.val r)) := by
  classical
  simp_rw [blockMean_wick]
  rw [Fintype.prod_sum]
  symm
  apply Fintype.sum_equiv (matchingFiberEquiv tag tag)
  intro σ
  rw [← Fintype.prod_fiberwise tag (fun r => delta (a r) (b (σ.val r)))]
  apply Finset.prod_congr rfl
  intro c _
  apply Finset.prod_congr (by ext; simp)
  intro r _
  rfl

/-- Grouping actual Gaussian doubles by their whole replica blocks is exact. -/
theorem product_blockWord (tag : α → β) (a b : α → ι) (x : ι → Bool → ℝ) :
    (∏ c, blockWord tag a b c x) = ∏ r, gaussianDouble x (a r) (b r) := by
  classical
  unfold blockWord
  exact Fintype.prod_fiberwise tag (fun r => gaussianDouble x (a r) (b r))

/-- Selected blocks acquire independent averaging labels; all unaveraged
blocks retain the common Gaussian label `none`. -/
def partialTag (tag : α → β) (S : Finset β) (r : α) : Option β :=
  if tag r ∈ S then some (tag r) else none

/-- Exact fiber equivalence of an independently averaged selected block. -/
def selectedFiberEquiv (tag : α → β) (S : Finset β) (c : β) (hc : c ∈ S) :
    {r : α // partialTag tag S r = some c} ≃ {r : α // tag r = c} :=
  Equiv.subtypeEquivRight (fun r => by
    unfold partialTag
    by_cases hr : tag r ∈ S
    · simp [hr]
    · simp only [hr, if_false, reduceCtorEq, false_iff]
      intro h
      exact hr (h ▸ hc))

/-- Exact fiber equivalence of the remaining common Gaussian block. -/
def remainingFiberEquiv (tag : α → β) (S : Finset β) :
    {r : α // partialTag tag S r = none} ≃ {r : α // tag r ∉ S} :=
  Equiv.subtypeEquivRight (fun r => by simp [partialTag])

/-- An unselected individual fiber is empty in the resampled label set. -/
theorem unselectedFiber_empty (tag : α → β) (S : Finset β) (c : β) (hc : c ∉ S) :
    IsEmpty {r : α // partialTag tag S r = some c} := by
  constructor
  rintro ⟨r, hr⟩
  unfold partialTag at hr
  split_ifs at hr with h
  · exact hc (Option.some.inj hr ▸ h)

/-- The resampled selected block word is the actual original block word. -/
theorem selected_blockWord (tag : α → β) (S : Finset β) (a b : α → ι)
    (c : β) (hc : c ∈ S) (x : ι → Bool → ℝ) :
    blockWord (partialTag tag S) a b (some c) x = blockWord tag a b c x := by
  unfold blockWord
  have H := Equiv.prod_comp (selectedFiberEquiv tag S c hc)
    (fun r => gaussianDouble x (a r.val) (b r.val))
  refine Eq.trans ?_ H
  apply Finset.prod_congr (by ext; simp)
  intro r _
  rfl

/-- The common unaveraged block contains exactly the remaining replicas. -/
theorem remaining_blockWord (tag : α → β) (S : Finset β) (a b : α → ι)
    (x : ι → Bool → ℝ) :
    blockWord (partialTag tag S) a b none x =
      ∏ r : {r : α // tag r ∉ S}, gaussianDouble x (a r.val) (b r.val) := by
  unfold blockWord
  have H := Equiv.prod_comp (remainingFiberEquiv tag S)
    (fun r => gaussianDouble x (a r.val) (b r.val))
  refine Eq.trans ?_ H
  apply Finset.prod_congr (by ext; simp)
  intro r _
  rfl


/-- Products of all unaveraged whole blocks are one actual Gaussian word
on precisely their union of replica labels. -/
theorem remaining_product (tag : α → β) (S : Finset β) (a b : α → ι)
    (x : ι → Bool → ℝ) :
    (∏ c, if c ∈ S then (1 : ℂ) else blockWord tag a b c x) =
      ∏ r : {r : α // tag r ∉ S}, gaussianDouble x (a r.val) (b r.val) := by
  classical
  have H := Fintype.prod_fiberwise tag
    (fun r => if tag r ∈ S then (1 : ℂ) else gaussianDouble x (a r) (b r))
  have HF : (∏ c, ∏ r : {r : α // tag r = c},
      if tag r.val ∈ S then (1 : ℂ) else gaussianDouble x (a r.val) (b r.val)) =
      ∏ c, if c ∈ S then (1 : ℂ) else blockWord tag a b c x := by
    apply Finset.prod_congr rfl
    intro c _
    have he : (fun r : {r : α // tag r = c} =>
        if tag r.val ∈ S then (1 : ℂ) else gaussianDouble x (a r.val) (b r.val)) =
        (fun r : {r : α // tag r = c} =>
          if c ∈ S then (1 : ℂ) else gaussianDouble x (a r.val) (b r.val)) := by
      funext r
      rw [r.property]
    rw [he]
    by_cases hc : c ∈ S <;> simp [hc, blockWord]
  rw [HF] at H
  rw [H]
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun r => tag r ∈ S)]
  have HA : (∏ r : {r : α // tag r ∈ S},
      if tag r.val ∈ S then (1 : ℂ) else gaussianDouble x (a r.val) (b r.val)) = 1 := by
    apply Finset.prod_eq_one
    intro r _
    exact if_pos r.property
  rw [HA, one_mul]
  apply Finset.prod_congr rfl
  intro r _
  rw [if_neg r.property]

/-- The actual partial averaging operation on whole Gaussian blocks. -/
def partialProduct (tag : α → β) (S : Finset β) (a b : α → ι)
    (x : ι → Bool → ℝ) : ℂ :=
  ∏ c, if c ∈ S then blockMean tag a b c else blockWord tag a b c x

/-- Partial averaging separates its true means from its remaining random word. -/
theorem partialProduct_factor (tag : α → β) (S : Finset β) (a b : α → ι)
    (x : ι → Bool → ℝ) :
    partialProduct tag S a b x =
      (∏ c, if c ∈ S then blockMean tag a b c else (1 : ℂ)) *
      blockWord (partialTag tag S) a b none x := by
  rw [remaining_blockWord, ← remaining_product, ← Finset.prod_mul_distrib]
  unfold partialProduct
  apply Finset.prod_congr rfl
  intro c _
  by_cases hc : c ∈ S <;> simp only [hc, if_true, if_false, mul_one, one_mul]

theorem partialProduct_integrable (tag : α → β) (S : Finset β) (a b : α → ι) :
    Integrable (partialProduct tag S a b) (complexGaussianEnsemble ι) := by
  have H : partialProduct tag S a b = fun x =>
      (∏ c, if c ∈ S then blockMean tag a b c else (1 : ℂ)) *
        blockWord (partialTag tag S) a b none x :=
    funext (partialProduct_factor tag S a b)
  rw [H]
  exact (blockWord_integrable (partialTag tag S) a b none).const_mul _

/-- The means of the independently resampled fibers are the actual selected
block means, with mean one on the empty unselected fibers. -/
theorem partialTag_mean (tag : α → β) (S : Finset β) (a b : α → ι) (c : β) :
    blockMean (partialTag tag S) a b (some c) =
      if c ∈ S then blockMean tag a b c else 1 := by
  classical
  by_cases hc : c ∈ S
  · rw [if_pos hc]
    unfold blockMean
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (selected_blockWord tag S a b c hc)
  · rw [if_neg hc]
    letI := unselectedFiber_empty tag S c hc
    simp [blockMean, blockWord]

/-- The genuine partially averaged integral equals the product of means of
its resampled block fibers. -/
theorem partialProduct_integral (tag : α → β) (S : Finset β) (a b : α → ι) :
    (∫ x, partialProduct tag S a b x ∂complexGaussianEnsemble ι) =
      ∏ c : Option β, blockMean (partialTag tag S) a b c := by
  simp_rw [partialProduct_factor]
  rw [integral_const_mul, Fintype.prod_option]
  simp_rw [partialTag_mean]
  exact mul_comm _ _


/-- A permutation preserves a whole block as a set. -/
def preservesBlock (tag : α → β) (σ : Perm α) (c : β) : Prop :=
  ∀ r, tag (σ r) = c ↔ tag r = c

/-- For a finite replica set, preservation as a set is equivalent to forward
preservation of every replica in the block. -/
theorem preservesBlock_iff (tag : α → β) (σ : Perm α) (c : β) :
    preservesBlock tag σ c ↔ ∀ r, tag r = c → tag (σ r) = c := by
  classical
  constructor
  · intro h r hr
    exact (h r).mpr hr
  · intro h r
    constructor
    · intro hr
      let f : {r : α // tag r = c} → {r : α // tag r = c} :=
        fun s => ⟨σ s.val, h s.val s.property⟩
      have hi : Function.Injective f := by
        intro s t hst
        apply Subtype.ext
        exact σ.injective (congrArg Subtype.val hst)
      obtain ⟨s, hs⟩ := Finite.surjective_of_injective hi ⟨σ r, hr⟩
      have he : s.val = r := σ.injective (congrArg Subtype.val hs)
      exact he ▸ s.property
    · exact h r

/-- The independent resampling labels are preserved exactly when every
selected whole block is preserved. -/
theorem partialTag_preserved_iff (tag : α → β) (S : Finset β) (σ : Perm α) :
    (∀ r, partialTag tag S (σ r) = partialTag tag S r) ↔
      ∀ c ∈ S, preservesBlock tag σ c := by
  classical
  constructor
  · intro h c hc r
    constructor
    · intro hr
      have hh : partialTag tag S (σ r) = some c := by simp [partialTag, hr, hc]
      have he : partialTag tag S r = some c := (h r).symm.trans hh
      by_cases hs : tag r ∈ S
      · exact Option.some.inj (by simpa [partialTag, hs] using he)
      · simp [partialTag, hs] at he
    · intro hr
      have hh : partialTag tag S r = some c := by simp [partialTag, hr, hc]
      have he : partialTag tag S (σ r) = some c := (h r).trans hh
      by_cases hs : tag (σ r) ∈ S
      · exact Option.some.inj (by simpa [partialTag, hs] using he)
      · simp [partialTag, hs] at he
  · intro h r
    unfold partialTag
    by_cases hr : tag r ∈ S
    · have he := (h (tag r) hr r).mpr rfl
      rw [if_pos hr, if_pos (he ▸ hr), he]
    · have hs : tag (σ r) ∉ S := by
        intro hs
        have he := (h (tag (σ r)) hs r).mp rfl
        exact hr (he ▸ hs)
      rw [if_neg hr, if_neg hs]

/-- The actual set of individually preserved whole blocks. -/
def preservedBlocks (tag : α → β) (σ : Perm α) : Finset β :=
  Finset.univ.filter (preservesBlock tag σ)

@[simp] theorem mem_preservedBlocks (tag : α → β) (σ : Perm α) (c : β) :
    c ∈ preservedBlocks tag σ ↔ preservesBlock tag σ c := by
  simp [preservedBlocks]

/-- Actual partial whole-block Gaussian averaging yields exactly the
permutations preserving every averaged block. -/
theorem partialProduct_wick (tag : α → β) (S : Finset β) (a b : α → ι) :
    (∫ x, partialProduct tag S a b x ∂complexGaussianEnsemble ι) =
      ∑ σ ∈ (Finset.univ : Finset (Perm α)).filter
        (fun σ => S ⊆ preservedBlocks tag σ),
        ∏ r, delta (a r) (b (σ r)) := by
  rw [partialProduct_integral, product_blockMean_wick]
  have hpred (σ : Perm α) : (∀ r, partialTag tag S (σ r) = partialTag tag S r) ↔
      S ⊆ preservedBlocks tag σ := by
    rw [partialTag_preserved_iff]
    simp only [Finset.subset_iff, mem_preservedBlocks]
  exact (Finset.sum_subtype
    (p := fun σ : Perm α => ∀ r, partialTag tag S (σ r) = partialTag tag S r)
    ((Finset.univ : Finset (Perm α)).filter (fun σ => S ⊆ preservedBlocks tag σ))
    (fun σ => by
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using (hpred σ).symm)
    (fun σ => ∏ r, delta (a r) (b (σ r)))).symm

/-- Centering actual whole block words expands into actual partial Gaussian
means, rather than into independently centered individual doubles. -/
theorem centered_block_expansion (tag : α → β) (a b : α → ι) (x : ι → Bool → ℝ) :
    (∏ c, (blockWord tag a b c x - blockMean tag a b c)) =
      ∑ S ∈ (Finset.univ : Finset β).powerset, (-1 : ℂ)^S.card *
        partialProduct tag S a b x := by
  classical
  rw [Finset.prod_sub]
  apply Finset.sum_congr rfl
  intro S hS
  have HP := Finset.prod_piecewise (Finset.univ : Finset β) S
    (fun c => blockMean tag a b c) (fun c => blockWord tag a b c x)
  simp only [Finset.piecewise, Finset.univ_inter] at HP
  unfold partialProduct
  rw [HP]
  ring

theorem centered_blocks_integrable (tag : α → β) (a b : α → ι) :
    Integrable (fun x => ∏ c, (blockWord tag a b c x - blockMean tag a b c))
      (complexGaussianEnsemble ι) := by
  simp_rw [centered_block_expansion]
  apply integrable_finset_sum
  intro S _
  exact (partialProduct_integrable tag S a b).const_mul _

/-- The whole-block centering coefficient is exactly one when no block is
preserved, and zero otherwise. -/
theorem block_coefficient (tag : α → β) (σ : Perm α) :
    (∑ S ∈ (Finset.univ : Finset β).powerset,
      if S ⊆ preservedBlocks tag σ then (-1 : ℂ)^S.card else 0) =
      if ∀ c, ¬preservesBlock tag σ c then 1 else 0 := by
  classical
  rw [← Finset.sum_filter]
  have H : (Finset.univ : Finset β).powerset.filter
      (fun S => S ⊆ preservedBlocks tag σ) = (preservedBlocks tag σ).powerset := by
    ext S
    simp
  rw [H, CenteredWick.powerset_alternating_sum]
  have HE : preservedBlocks tag σ = ∅ ↔ ∀ c, ¬preservesBlock tag σ c := by
    simp only [Finset.eq_empty_iff_forall_not_mem, mem_preservedBlocks]
  simp only [HE]

/-- Genuine Gaussian whole-block centering theorem. The surviving Wick
permutations preserve no individual block; every survivor has coefficient one.
Block sizes may be unequal and tensor-entry labels may repeat. -/
theorem centered_blocks_wick (tag : α → β) (a b : α → ι) :
    (∫ x, ∏ c, (blockWord tag a b c x - blockMean tag a b c)
      ∂complexGaussianEnsemble ι) =
      ∑ σ ∈ (Finset.univ : Finset (Perm α)).filter
        (fun σ => ∀ c, ¬preservesBlock tag σ c),
        ∏ r, delta (a r) (b (σ r)) := by
  classical
  simp_rw [centered_block_expansion]
  rw [integral_finset_sum _ (fun S _ => (partialProduct_integrable tag S a b).const_mul _)]
  simp_rw [integral_const_mul, partialProduct_wick]
  simp only [Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  have H := congrArg (fun z : ℂ => z * ∏ r, delta (a r) (b (σ r)))
    (block_coefficient tag σ)
  simpa only [Finset.sum_mul, ite_mul, zero_mul, one_mul] using H


/-- The actual local operation needed for the Hoeffding components:
center each whole factor, average each whole factor, or retain the raw word. -/
def modeWord (center average : Bool) (tag : α → β) (a b : α → ι)
    (x : ι → Bool → ℝ) : ℂ :=
  if center = true then ∏ c, (blockWord tag a b c x - blockMean tag a b c)
  else if average = true then ∏ c, blockMean tag a b c
  else (∏ r, coordinate x (a r)) * ∏ r, star (coordinate x (b r))

def modeAllowed (center average : Bool) (tag : α → β) (σ : Perm α) : Prop :=
  if center = true then ∀ c, ¬preservesBlock tag σ c
  else if average = true then ∀ r, tag (σ r) = tag r
  else True

theorem modeWord_integrable (center average : Bool) (tag : α → β) (a b : α → ι) :
    Integrable (modeWord center average tag a b) (complexGaussianEnsemble ι) := by
  unfold modeWord
  by_cases hc : center = true
  · simp only [hc, if_true]
    exact centered_blocks_integrable tag a b
  · simp only [hc, Bool.false_eq_true, if_false]
    by_cases ha : average = true
    · simp only [ha, if_true]
      exact integrable_const _
    · simp only [ha, if_false]
      exact replica_mixed_integrable _ _

/-- Genuine local Wick rule for whole-block conditional centering/averaging.
No contraction identity or block-survival rule is assumed. -/
theorem modeWord_wick (center average : Bool) (tag : α → β) (a b : α → ι) :
    (∫ x, modeWord center average tag a b x ∂complexGaussianEnsemble ι) =
      ∑ σ : Perm α, (if modeAllowed center average tag σ then (1 : ℂ) else 0) *
        ∏ r, delta (a r) (b (σ r)) := by
  classical
  unfold modeWord modeAllowed
  by_cases hc : center = true
  · simp only [hc, if_true]
    rw [centered_blocks_wick, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro σ _
    split_ifs <;> simp
  · simp only [hc, Bool.false_eq_true, if_false]
    by_cases ha : average = true
    · simp only [ha, Bool.false_eq_true, if_true, if_false, integral_const, Measure.real, measure_univ, ENNReal.toReal_one,
        one_smul]
      rw [product_blockMean_wick]
      letI : Fintype {σ : Perm α // ∀ r, tag (σ r) = tag r} := Subtype.fintype _
      have H := Finset.sum_subtype (F := inferInstance)
        (p := fun σ : Perm α => ∀ r, tag (σ r) = tag r)
        ((Finset.univ : Finset (Perm α)).filter (fun σ => ∀ r, tag (σ r) = tag r))
        (fun σ => by simp) (fun σ => ∏ r, delta (a r) (b (σ r)))
      rw [← H, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro σ _
      split_ifs <;> simp
    · simp only [ha, Bool.false_eq_true, if_false, if_true, one_mul]
      rw [complexGaussian_wick]
      apply Finset.sum_congr (by ext; simp)
      intro σ _
      apply Finset.prod_congr rfl
      intro r _
      unfold delta
      split_ifs <;> rfl

#print axioms blockWord_integrable
#print axioms blockMean_wick
#print axioms product_blockMean_wick
#print axioms product_blockWord
#print axioms selectedFiberEquiv
#print axioms remainingFiberEquiv
#print axioms unselectedFiber_empty
#print axioms selected_blockWord
#print axioms remaining_blockWord
#print axioms remaining_product
#print axioms partialProduct_factor
#print axioms partialProduct_integrable
#print axioms partialTag_mean
#print axioms partialProduct_integral
#print axioms preservesBlock_iff
#print axioms partialTag_preserved_iff
#print axioms mem_preservedBlocks
#print axioms partialProduct_wick
#print axioms centered_block_expansion
#print axioms centered_blocks_integrable
#print axioms block_coefficient
#print axioms centered_blocks_wick
#print axioms modeWord_integrable
#print axioms modeWord_wick
end
end ReflectedEntropy.CenteredNetworkBlocks
