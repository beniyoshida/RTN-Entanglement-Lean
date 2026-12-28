import GaussianOrthogonal
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.WithDensity

/-! # Canonical sphere measure and radial probability laws

The sphere law is the normalized surface measure `volume.toSphere` from
mathlib's polar-coordinate construction, defined independently of Gaussians.
-/

namespace ReflectedEntropy.GaussianHaarRadial
noncomputable section
open MeasureTheory MeasureTheory.Measure Set Metric
open scoped ENNReal NNReal
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false

theorem measurePreserving_withDensity {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} (hf : MeasurePreserving f μ ν)
    (g : β → ℝ≥0∞) (hg : Measurable g) :
    MeasurePreserving f (μ.withDensity (g ∘ f)) (ν.withDensity g) := by
  refine ⟨hf.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply hf.measurable hs, withDensity_apply _ (hf.measurable hs),
    withDensity_apply _ hs]
  exact hf.setLIntegral_comp_preimage hs hg

theorem comap_subtype_withDensity {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {s : Set α} (hs : MeasurableSet s) (g : α → ℝ≥0∞) :
    (μ.withDensity g).comap (Subtype.val : s → α) =
      (μ.comap (Subtype.val : s → α)).withDensity (fun x => g x.val) := by
  ext t ht
  rw [comap_subtype_coe_apply hs, withDensity_apply _
    ((MeasurableEmbedding.subtype_coe hs).measurableSet_image.mpr ht), withDensity_apply _ ht]
  exact (setLIntegral_subtype hs t g).symm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]

def sphereProbability : Measure (sphere (0 : E) 1) :=
  ((volume : Measure E).toSphere Set.univ)⁻¹ • (volume : Measure E).toSphere

def normalize (e : sphere (0 : E) 1) (x : E) : sphere (0 : E) 1 :=
  ⟨if x = 0 then e.val else ‖x‖⁻¹ • x, by
    split_ifs with hx
    · exact e.property
    · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]⟩

theorem normalize_measurable (e : sphere (0 : E) 1) : Measurable (normalize e) := by
  apply Measurable.subtype_mk
  exact measurable_const.ite (measurableSet_singleton (0 : E))
    (measurable_norm.inv.smul measurable_id)

theorem normalize_of_ne_zero (e : sphere (0 : E) 1) {x : E} (hx : x ≠ 0) :
    (normalize e x).val = ‖x‖⁻¹ • x := by simp only [normalize, if_neg hx]

/-- Polar coordinates separate every genuinely radial density into its
canonical surface measure and its actual radial measure. -/
theorem radial_polar_map (w : ℝ → ℝ≥0∞) (hw : Measurable w) :
    ((volume.withDensity (fun x : E => w ‖x‖)).comap
      (Subtype.val : ({0}ᶜ : Set E) → E)).map (homeomorphUnitSphereProd E) =
      (volume : Measure E).toSphere.prod
        ((Measure.volumeIoiPow (Module.finrank ℝ E - 1)).withDensity (fun r => w r.val)) := by
  rw [comap_subtype_withDensity _ (measurableSet_singleton (0 : E)).compl]
  have H := measurePreserving_withDensity
    ((volume : Measure E).measurePreserving_homeomorphUnitSphereProd)
    (fun z : sphere (0 : E) 1 × Ioi (0 : ℝ) => w z.2.val)
    (hw.comp (measurable_subtype_coe.comp measurable_snd))
  have heq : (fun x : ({0}ᶜ : Set E) => w ‖x.val‖) =
      (fun z : sphere (0 : E) 1 × Ioi (0 : ℝ) => w z.2.val) ∘
        (homeomorphUnitSphereProd E) := rfl
  rw [heq, H.map_eq]
  exact (prod_withDensity_right (hw.comp measurable_subtype_coe)).symm

/-- Every radial probability density has precisely the canonical normalized
surface law for its direction. The sphere law is not defined from this density. -/
theorem radial_normalize_map (w : ℝ → ℝ≥0∞) (hw : Measurable w)
    [IsProbabilityMeasure (volume.withDensity (fun x : E => w ‖x‖))]
    (e : sphere (0 : E) 1) :
    (volume.withDensity (fun x : E => w ‖x‖)).map (normalize e) = sphereProbability := by
  let μ : Measure E := volume.withDensity (fun x : E => w ‖x‖)
  let ρ := (Measure.volumeIoiPow (Module.finrank ℝ E - 1)).withDensity (fun r => w r.val)
  have hzero : μ {0} = 0 := withDensity_absolutelyContinuous _ _ (measure_singleton _)
  have hcoe : (μ.comap (Subtype.val : ({0}ᶜ : Set E) → E)).map Subtype.val = μ := by
    rw [map_comap_subtype_coe (measurableSet_singleton (0 : E)).compl,
      restrict_eq_self_of_ae_mem]
    simpa only [ae_iff, Set.mem_compl_iff, not_not, Set.setOf_mem_eq] using hzero
  have hdir : (μ.map (normalize e)) = ρ Set.univ • (volume : Measure E).toSphere := by
    calc
      _ = ((μ.comap (Subtype.val : ({0}ᶜ : Set E) → E)).map
          (homeomorphUnitSphereProd E)).map Prod.fst := by
        have hmap := congrArg (fun ν : Measure E => ν.map (normalize e)) hcoe
        dsimp only at hmap
        rw [Measure.map_map (normalize_measurable e) measurable_subtype_coe] at hmap
        rw [← hmap, Measure.map_map measurable_fst (homeomorphUnitSphereProd E).measurable]
        congr 1
        funext x
        apply Subtype.ext
        exact normalize_of_ne_zero e x.property
      _ = _ := by rw [radial_polar_map w hw, Measure.map_fst_prod]
  have htotal : ρ Set.univ * (volume : Measure E).toSphere Set.univ = 1 := by
    have H := congrArg (fun ν : Measure (sphere (0 : E) 1) => ν Set.univ) hdir
    simpa only [Measure.map_apply (normalize_measurable e) MeasurableSet.univ,
      Set.preimage_univ, measure_univ, smul_apply, smul_eq_mul] using H.symm
  rw [hdir, ENNReal.eq_inv_of_mul_eq_one_left htotal]
  rfl

#print axioms measurePreserving_withDensity
#print axioms comap_subtype_withDensity
#print axioms normalize_measurable
#print axioms normalize_of_ne_zero
#print axioms radial_polar_map
#print axioms radial_normalize_map

end
end ReflectedEntropy.GaussianHaarRadial
