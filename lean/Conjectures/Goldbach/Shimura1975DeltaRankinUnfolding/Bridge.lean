import Conjectures.Goldbach.Shimura1975DeltaRankinUnfolding.Eisen
noncomputable section
namespace DeltaRankin
open Complex MeasureTheory DRMeasure
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
open scoped UpperHalfPlane ENNReal

def dom := {z : ℂ | 0 < z.im ∧ |z.re| ≤ 1/2 ∧ 1 ≤ ‖z‖}

lemma dom_pre : dom = measurableEquivRealProd ⁻¹' DRMeasure.gapF := by
  ext z
  change (0 < z.im ∧ |z.re| ≤ 1/2 ∧ 1 ≤ ‖z‖) ↔
    (|z.re| ≤ 1/2 ∧ 1 ≤ z.re^2 + z.im^2 ∧ 0 < z.im)
  have h : 1 ≤ ‖z‖ ↔ 1 ≤ z.re^2 + z.im^2 := by
    rw [← show Complex.normSq z = z.re^2 + z.im^2 by simp only [normSq_apply,pow_two],
      normSq_eq_norm_sq]
    constructor <;> intro hh <;> nlinarith [norm_nonneg z]
  rw [h]
  tauto

lemma convertDom (f : ℂ → ℂ) :
    (IntegrableOn f dom ↔ IntegrableOn (fun z : ℍ => (z.im:ℂ)^2 * f z) ModularGroup.fdo) ∧
    (∫ z in dom, f z) = ∫ z in ModularGroup.fdo, (z.im:ℂ)^2 * f z := by
  let g := fun p : ℝ × ℝ => f (measurableEquivRealProd.symm p)
  have he : f = g ∘ measurableEquivRealProd := by
    ext z <;> simp [g]
  have h := volume_preserving_equiv_real_prod
  have h1 := h.integrableOn_comp_preimage measurableEquivRealProd.measurableEmbedding
    (f := g) (s := DRMeasure.gapF)
  have h2 := h.setIntegral_preimage_emb measurableEquivRealProd.measurableEmbedding g DRMeasure.gapF
  rw [dom_pre]
  constructor
  · exact (show IntegrableOn f (measurableEquivRealProd ⁻¹' DRMeasure.gapF) ↔
      IntegrableOn g DRMeasure.gapF by rw [he]; exact h1).trans
      (integrableOn_fdo_sq_mul_iff_gapF (fun x y => g (x,y))).symm
  · refine Eq.trans ?_ (setIntegral_fdo_sq_mul_eq_gapF (fun x y => g (x,y))).symm
    rw [he]
    exact h2

def folded (f : ℍ → ℂ) (z : ℍ) := ∑' r : CosetIdx, f (r.out⁻¹ • z)
lemma unfoldInt {f : ℍ → ℂ} (hc : Continuous f)
    (hp : ∀ z : ℍ, f ((1:ℝ) +ᵥ z) = f z)
    (hi : IntegrableOn f unitHorocycleStrip) :
    IntegrableOn (folded f) ModularGroup.fdo ∧
    (∫ z in ModularGroup.fdo, folded f z) = ∫ z in unitHorocycleStrip, f z := by
  have hn : ∫⁻ z in ModularGroup.fdo, ∑' r : CosetIdx, ‖f (r.out⁻¹ • z)‖ₑ < ⊤ := by
    rw [lintegral_unfold_cosets (W := fun z => ‖f z‖ₑ) hc.measurable.enorm
      (fun z => congrArg (fun x : ℂ => ‖x‖ₑ) (hp z))]
    exact hi.2
  refine ⟨intSum (f := fun r : CosetIdx => fun z => f (r.out⁻¹ • z)) ?_ hn,
    (unfold_cosets hc.stronglyMeasurable hp hn).2⟩
  exact fun r => (hc.measurable.comp (measurable_const_smul r.out⁻¹)).aestronglyMeasurable
