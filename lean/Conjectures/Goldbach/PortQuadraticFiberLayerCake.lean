import Mathlib

-- Independent implementation of the identity integral_quad_superlevel_width from
-- Nero-17/goldbach-below-two, commit 42aa1e5976dce65dc63631490c0f67958089c104.
open MeasureTheory Set

private lemma quadSliceBounds (y x : ℝ) (hy : y ≤ 1/4) :
    y ≤ x - x^2 ↔ 1/2 - Real.sqrt (1/4-y) ≤ x ∧ x ≤ 1/2 + Real.sqrt (1/4-y) := by
  have h : y ≤ x - x^2 ↔ (x-1/2)^2 ≤ (Real.sqrt (1/4-y))^2 := by
    rw [Real.sq_sqrt (sub_nonneg.mpr hy)]
    constructor <;> intro h <;> nlinarith
  rw [h, sq_le_sq, abs_of_nonneg (Real.sqrt_nonneg _), abs_le]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

theorem Conjectures.Goldbach.PortQuadraticFiberLayerCake : (by
  classical
  exact
    ∀ x₀ x₁ : ℝ, 0 ≤ x₀ → x₀ ≤ x₁ → x₁ ≤ 1 →
      let M : ℝ := if x₁ ≤ 1/2 then x₁*(1-x₁)
        else if 1/2 ≤ x₀ then x₀*(1-x₀) else 1/4
      (∫ y in (0 : ℝ)..M,
          min x₁ (1/2 + Real.sqrt (1/4-y)) - max x₀ (1/2 - Real.sqrt (1/4-y))) =
        (x₁^2/2-x₁^3/3)-(x₀^2/2-x₀^3/3)) := by
  intro a b ha hab hb M
  let f : ℝ → ℝ := fun x => x - x^2
  have fm : ∀ x ∈ Icc a b, f x ≤ M := by
    rintro x ⟨hax, hxb⟩
    dsimp [M, f]
    split_ifs with h k
    · nlinarith [mul_nonneg (sub_nonneg.mpr hxb) (show 0 ≤ 1-b-x by linarith)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hax) (show 0 ≤ a+x-1 by linarith)]
    · nlinarith [sq_nonneg (x - 1/2)]
  obtain ⟨c, hc, hfc⟩ : ∃ c ∈ Icc a b, f c = M := by
    dsimp [M, f]
    split_ifs with h k
    · exact ⟨b, ⟨hab, le_rfl⟩, by ring⟩
    · exact ⟨a, ⟨le_rfl, hab⟩, by ring⟩
    · exact ⟨1/2, ⟨le_of_not_ge k, le_of_not_ge h⟩, by ring⟩
  have fn : ∀ x ∈ Icc a b, 0 ≤ f x := by
    rintro x ⟨hax, hxb⟩
    dsimp [f]
    nlinarith [mul_nonneg (ha.trans hax) (sub_nonneg.mpr (hxb.trans hb))]
  have hM : 0 ≤ M := hfc ▸ fn c hc
  have hM' : M ≤ 1/4 := by rw [← hfc]; dsimp [f]; nlinarith [sq_nonneg (c - 1/2)]
  have fi : Integrable f (volume.restrict (Icc a b)) :=
    (show Continuous f by unfold f; fun_prop).integrableOn_Icc
  have cake := fi.integral_eq_integral_Ioc_meas_le (M := M)
    ((ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall fn))
    ((ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall fm))
  rw [intervalIntegral.integral_of_le hM]
  trans ∫ x in Icc a b, f x
  · rw [cake]
    refine setIntegral_congr_fun measurableSet_Ioc fun y hy => ?_
    have hs := fun x => quadSliceBounds y x (hy.2.trans hM')
    have he : {x | y ≤ f x} ∩ Icc a b =
        Icc (max a (1/2 - Real.sqrt (1/4-y))) (min b (1/2 + Real.sqrt (1/4-y))) := by
      ext x
      simp only [mem_inter_iff, mem_ofPred_eq, f, hs, mem_Icc, max_le_iff, le_min_iff]
      tauto
    have hc' := (hs c).mp (show y ≤ f c by rw [hfc]; exact hy.2)
    rw [measureReal_restrict_apply' measurableSet_Icc, he, Real.volume_real_Icc_of_le
      ((max_le hc.1 hc'.1).trans (le_min hc.2 hc'.2))]
  · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
    unfold f
    rw [intervalIntegral.integral_sub ((show Continuous (fun x : ℝ => x) by fun_prop).intervalIntegrable _ _)
      ((show Continuous (fun x : ℝ => x^2) by fun_prop).intervalIntegrable _ _), integral_id, integral_pow]
    push_cast
    ring

