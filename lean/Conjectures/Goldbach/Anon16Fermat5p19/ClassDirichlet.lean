import Conjectures.Goldbach.Anon16Fermat5p19.OrbitIntegral

namespace Fermat519.Mixed
noncomputable section
open NumberField
open scoped nonZeroDivisors Classical
variable {K : Type*} [Field K] [NumberField K]

lemma hasSum_fibres {α ι : Type*} [Fintype ι] (f : α → ℂ) (g : ι → ℂ) (π : α → ι)
    (h : ∀ i, HasSum (fun a : {a // π a = i} => f a.val) (g i)) : HasSum f (∑ i, g i) := by
  have hh (i : ι) (_ : i ∈ Finset.univ) : HasSum ({a | π a = i}.indicator f) (g i) :=
    hasSum_subtype_iff_indicator.mp (h i)
  refine (hasSum_sum hh).congr_fun fun a => ?_
  simp only [Set.indicator,Set.mem_ofPred_eq]
  simp

lemma quad_inverse (χ : ClassGroup (𝓞 K) →* ℂ) (hχ : ∀ c, (χ c)^2 = 1)
    (c : ClassGroup (𝓞 K)) : χ (c⁻¹) = χ c := by
  have h : χ c * χ c = 1 := by rw [←sq,hχ]
  calc
    _ = χ (c⁻¹) * (χ c * χ c) := by rw [h,mul_one]
    _ = _ := by rw [←mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul]

lemma hasSum_class_ideal (χ : ClassGroup (𝓞 K) →* ℂ) (hχ : ∀ c, (χ c)^2 = 1)
    {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun I : (Ideal (𝓞 K))⁰ =>
      classScale K s * (χ (ClassGroup.mk0 I) * ((I.val.absNorm:ℂ) ^ (-s))))
      (∑ c, χ c * mellin (fun y => classTheta c y - 1) s) := by
  apply hasSum_fibres _ _ (fun I => (ClassGroup.mk0 I)⁻¹)
  intro c
  obtain ⟨J,rfl⟩ := ClassGroup.mk0_surjective c
  let e : {I : IntIdeal K // (ClassGroup.mk0 I)⁻¹ = ClassGroup.mk0 J} ≃ RelIdeals J :=
    Equiv.subtypeEquivRight (fun I => inv_eq_iff_eq_inv)
  have h := (hasSum_class J hs).mul_left (χ (ClassGroup.mk0 J))
  refine (e.hasSum_iff.mpr h).congr_fun ?_
  intro I
  have he : χ (ClassGroup.mk0 I.val) = χ (ClassGroup.mk0 J) := by
    exact (quad_inverse χ hχ _).symm.trans (congrArg χ I.property)
  change classScale K s * (χ (ClassGroup.mk0 I.val) * ((I.val.val.absNorm:ℂ) ^ (-s))) =
    χ (ClassGroup.mk0 J) * (classScale K s * ((I.val.val.absNorm:ℂ) ^ (-s)))
  rw [he,mul_left_comm]

lemma summable_class_ideal (χ : ClassGroup (𝓞 K) →* ℂ) (hχ : ∀ c, (χ c)^2 = 1)
    {s : ℂ} (hs : 1 < s.re) :
    Summable (fun I : (Ideal (𝓞 K))⁰ =>
      χ (ClassGroup.mk0 I) * ((I.val.absNorm:ℂ) ^ (-s))) := by
  have h := (hasSum_class_ideal χ hχ hs).summable.mul_left (classScale K s)⁻¹
  simpa only [inv_mul_cancel_left₀ (classScale_ne_zero K (zero_lt_one.trans hs))] using h

lemma class_mellin (χ : ClassGroup (𝓞 K) →* ℂ) (hχ : ∀ c, (χ c)^2 = 1)
    {s : ℂ} (hs : 1 < s.re) :
    ∑ c, χ c * mellin (fun y => classTheta c y - 1) s =
    classScale K s * (∑' I : (Ideal (𝓞 K))⁰, χ (ClassGroup.mk0 I) * ((I.val.absNorm:ℂ)^(-s))) := by
  rw [← (hasSum_class_ideal χ hχ hs).tsum_eq,tsum_mul_left]

end
end Fermat519.Mixed
