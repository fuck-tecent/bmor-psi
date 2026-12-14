import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic
import Conjectures.Goldbach.AgfRealZsqrtElevenHinzTpChenTheorem.Part000
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

-- Adapted from AntZsqrt3HinzTotallyPositiveChenV2/Part001.lean (hengbote, 3b82b896a, Apache-2.0).
-- The discriminant-44 version uses new arithmetic and compatible estimates.
section
namespace Zsqrt3Chen.GoldenAdditiveSieve

noncomputable section

open Finset Filter Topology MeasureTheory
open scoped BigOperators Classical

def gnorm (z : GaussianInt) : ℕ := (z.re^2+z.im^2).natAbs

private theorem gnorm_eq_real (z : GaussianInt) :
    (gnorm z : ℝ) = (z.re : ℝ)^2 + (z.im : ℝ)^2 := by
  have h : 0 ≤ z.re^2+z.im^2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  unfold gnorm
  rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_nonneg h]
  push_cast
  rfl


lemma sq_intervalIntegral_le {a b : ℝ} (hab : a < b) {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ t in a..b, g t) ^ 2 ≤ (b - a) * ∫ t in a..b, (g t) ^ 2 := by
  let c : ℝ := (∫ t in a..b, g t) / (b - a)
  have hba : 0 < b - a := sub_pos.2 hab
  have hnn : 0 ≤ ∫ t in a..b, (g t - c) ^ 2 :=
    intervalIntegral.integral_nonneg hab.le fun t _ => sq_nonneg _
  have hexp : ∫ t in a..b, (g t - c) ^ 2 =
      (∫ t in a..b, (g t) ^ 2) - 2 * c * (∫ t in a..b, g t) + c ^ 2 * (b - a) := by
    have h1 : ∀ t, (g t - c) ^ 2 = (g t) ^ 2 - 2 * c * g t + c ^ 2 := fun t => by ring
    simp_rw [h1]
    have hi1 : IntervalIntegrable (fun t => (g t) ^ 2) volume a b := (hg.pow 2).intervalIntegrable a b
    have hi2 : IntervalIntegrable (fun t => 2 * c * g t) volume a b :=
      (continuous_const.mul hg).intervalIntegrable a b
    have hi3 : IntervalIntegrable (fun _ => c ^ 2) volume a b :=
      continuous_const.intervalIntegrable a b
    rw [intervalIntegral.integral_add (hi1.sub hi2) hi3,
      intervalIntegral.integral_sub hi1 hi2,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul, mul_comm (b - a)]
  rw [hexp] at hnn
  have halg : (∫ t in a..b, (g t) ^ 2) - 2 * c * (∫ t in a..b, g t) + c ^ 2 * (b - a) =
      (∫ t in a..b, (g t) ^ 2) - (∫ t in a..b, g t) ^ 2 / (b - a) := by
    dsimp only [c]; field_simp [hba.ne']; ring
  rw [halg] at hnn
  have hdiv : (∫ t in a..b, g t) ^ 2 / (b - a) ≤ ∫ t in a..b, (g t) ^ 2 := by linarith
  have hmul := (div_le_iff₀ hba).1 hdiv
  linarith


lemma sobolev_1d_sq {f f' : ℝ → ℂ} (hf : Continuous f) (hf' : Continuous f')
    (hderiv : ∀ t, HasDerivAt f (f' t) t) (x0 : ℝ) {η : ℝ} (hη : 0 < η) :
    ‖f x0‖ ^ 2 ≤
      (2 / η) * (∫ u in (x0 - η / 2)..(x0 + η / 2), ‖f u‖ ^ 2) +
      2 * η * (∫ t in (x0 - η / 2)..(x0 + η / 2), ‖f' t‖ ^ 2) := by
  let a := x0 - η / 2
  let b := x0 + η / 2
  have hab : a < b := by dsimp only [a, b]; linarith
  have hba : b - a = η := by dsimp only [a, b]; ring
  have hpt : ∀ u ∈ Set.Icc a b, ‖f x0‖ ≤ ‖f u‖ + ∫ t in a..b, ‖f' t‖ := by
    intro u hu
    have hftc : ∫ t in u..x0, f' t = f x0 - f u :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
        (hf'.intervalIntegrable u x0)
    have hnorm_sub : ‖f x0‖ ≤ ‖f u‖ + ‖∫ t in u..x0, f' t‖ := by
      calc ‖f x0‖ = ‖f u + (f x0 - f u)‖ := by ring_nf
        _ ≤ ‖f u‖ + ‖f x0 - f u‖ := norm_add_le _ _
        _ = ‖f u‖ + ‖∫ t in u..x0, f' t‖ := by rw [hftc]
    have hseg : ‖∫ t in u..x0, f' t‖ ≤ ∫ t in a..b, ‖f' t‖ := by
      have hx0_mem : x0 ∈ Set.Icc a b := ⟨by dsimp only [a]; linarith, by dsimp only [b]; linarith⟩
      rcases le_total u x0 with hux | hxu
      · calc ‖∫ t in u..x0, f' t‖
            ≤ ∫ t in u..x0, ‖f' t‖ := intervalIntegral.norm_integral_le_integral_norm hux
          _ ≤ ∫ t in a..b, ‖f' t‖ :=
              intervalIntegral.integral_mono_interval hu.1 hux hx0_mem.2
                (ae_of_all _ fun _ => norm_nonneg _) (hf'.norm.intervalIntegrable a b)
      · rw [intervalIntegral.integral_symm, norm_neg]
        calc ‖∫ t in x0..u, f' t‖
            ≤ ∫ t in x0..u, ‖f' t‖ := intervalIntegral.norm_integral_le_integral_norm hxu
          _ ≤ ∫ t in a..b, ‖f' t‖ :=
              intervalIntegral.integral_mono_interval hx0_mem.1 hxu hu.2
                (ae_of_all _ fun _ => norm_nonneg _) (hf'.norm.intervalIntegrable a b)
    linarith
  have hint_le : η * ‖f x0‖ ≤ (∫ u in a..b, ‖f u‖) + η * (∫ t in a..b, ‖f' t‖) := by
    have h1 : ∫ _u in a..b, ‖f x0‖ ≤ ∫ u in a..b, (‖f u‖ + ∫ t in a..b, ‖f' t‖) := by
      refine intervalIntegral.integral_mono_on hab.le (continuous_const.intervalIntegrable a b)
        ((hf.norm.add continuous_const).intervalIntegrable a b) hpt
    rw [intervalIntegral.integral_const, smul_eq_mul, hba,
      intervalIntegral.integral_add (hf.norm.intervalIntegrable a b)
        (continuous_const.intervalIntegrable a b),
      intervalIntegral.integral_const, smul_eq_mul, hba] at h1
    exact h1
  have hlin : ‖f x0‖ ≤ (1 / η) * (∫ u in a..b, ‖f u‖) + ∫ t in a..b, ‖f' t‖ := by
    have := (le_div_iff₀' hη).2 hint_le
    calc ‖f x0‖ ≤ ((∫ u in a..b, ‖f u‖) + η * ∫ t in a..b, ‖f' t‖) / η := this
      _ = (1 / η) * (∫ u in a..b, ‖f u‖) + ∫ t in a..b, ‖f' t‖ := by
          field_simp [hη.ne']
  have hcs1 : (∫ u in a..b, ‖f u‖) ^ 2 ≤ η * ∫ u in a..b, ‖f u‖ ^ 2 := by
    simpa [hba] using sq_intervalIntegral_le hab hf.norm
  have hcs2 : (∫ t in a..b, ‖f' t‖) ^ 2 ≤ η * ∫ t in a..b, ‖f' t‖ ^ 2 := by
    simpa [hba] using sq_intervalIntegral_le hab hf'.norm
  have hsq : ‖f x0‖ ^ 2 ≤
      2 * ((1 / η) * (∫ u in a..b, ‖f u‖)) ^ 2 + 2 * (∫ t in a..b, ‖f' t‖) ^ 2 := by
    have h0 : 0 ≤ ‖f x0‖ := norm_nonneg _
    have h2 : ((1 / η) * (∫ u in a..b, ‖f u‖) + ∫ t in a..b, ‖f' t‖) ^ 2 ≤
        2 * ((1 / η) * (∫ u in a..b, ‖f u‖)) ^ 2 + 2 * (∫ t in a..b, ‖f' t‖) ^ 2 := by
      nlinarith [sq_nonneg ((1 / η) * (∫ u in a..b, ‖f u‖) - ∫ t in a..b, ‖f' t‖)]
    exact le_trans (pow_le_pow_left₀ h0 hlin 2) h2
  have hterm1 : 2 * ((1 / η) * (∫ u in a..b, ‖f u‖)) ^ 2 ≤
      (2 / η) * ∫ u in a..b, ‖f u‖ ^ 2 := by
    have hrew : 2 * ((1 / η) * (∫ u in a..b, ‖f u‖)) ^ 2 =
        (2 / η ^ 2) * (∫ u in a..b, ‖f u‖) ^ 2 := by ring
    rw [hrew]
    calc (2 / η ^ 2) * (∫ u in a..b, ‖f u‖) ^ 2
        ≤ (2 / η ^ 2) * (η * ∫ u in a..b, ‖f u‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hcs1 (by positivity)
      _ = (2 / η) * ∫ u in a..b, ‖f u‖ ^ 2 := by field_simp [hη.ne']
  have hterm2 : 2 * (∫ t in a..b, ‖f' t‖) ^ 2 ≤ 2 * η * ∫ t in a..b, ‖f' t‖ ^ 2 := by
    linarith
  linarith


lemma continuous_intervalIntegral_of_continuous {G : ℝ → ℝ → ℝ}
    (hG : Continuous (Function.uncurry G)) (c d : ℝ) :
    Continuous (fun x => ∫ y in c..d, G x y) := by
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ c d
  simpa [Function.uncurry] using hG


lemma sobolev_2d_sq {F Fx Fy Fxy : ℝ → ℝ → ℂ}
    (hF : Continuous (Function.uncurry F))
    (hFx : Continuous (Function.uncurry Fx))
    (hFy : Continuous (Function.uncurry Fy))
    (hFxy : Continuous (Function.uncurry Fxy))
    (hdx : ∀ x y, HasDerivAt (fun t => F t y) (Fx x y) x)
    (hdy : ∀ x y, HasDerivAt (fun t => F x t) (Fy x y) y)
    (hdxy : ∀ x y, HasDerivAt (fun t => Fx x t) (Fxy x y) y)
    (x0 y0 : ℝ) {η : ℝ} (hη : 0 < η) :
    ‖F x0 y0‖ ^ 2 ≤
      (4 / η ^ 2) * (∫ x in (x0 - η / 2)..(x0 + η / 2), ∫ y in (y0 - η / 2)..(y0 + η / 2), ‖F x y‖ ^ 2) +
      4 * (∫ x in (x0 - η / 2)..(x0 + η / 2), ∫ y in (y0 - η / 2)..(y0 + η / 2), ‖Fy x y‖ ^ 2) +
      4 * (∫ x in (x0 - η / 2)..(x0 + η / 2), ∫ y in (y0 - η / 2)..(y0 + η / 2), ‖Fx x y‖ ^ 2) +
      4 * η ^ 2 * (∫ x in (x0 - η / 2)..(x0 + η / 2), ∫ y in (y0 - η / 2)..(y0 + η / 2), ‖Fxy x y‖ ^ 2) := by
  let ax := x0 - η / 2; let bx := x0 + η / 2
  let ay := y0 - η / 2; let by_ := y0 + η / 2
  have habx : ax ≤ bx := by dsimp only [ax, bx]; linarith
  have h1 := sobolev_1d_sq
    (hF.comp (continuous_id.prodMk continuous_const))
    (hFx.comp (continuous_id.prodMk continuous_const))
    (fun t => hdx t y0) x0 hη
  have hstep1 : ∫ x in ax..bx, ‖F x y0‖ ^ 2 ≤
      (2 / η) * (∫ x in ax..bx, ∫ y in ay..by_, ‖F x y‖ ^ 2) +
      2 * η * (∫ x in ax..bx, ∫ y in ay..by_, ‖Fy x y‖ ^ 2) := by
    have hpt : ∀ x, ‖F x y0‖ ^ 2 ≤
        (2 / η) * (∫ y in ay..by_, ‖F x y‖ ^ 2) + 2 * η * (∫ y in ay..by_, ‖Fy x y‖ ^ 2) := fun x =>
      sobolev_1d_sq
        (hF.comp (continuous_const.prodMk continuous_id))
        (hFy.comp (continuous_const.prodMk continuous_id))
        (fun t => hdy x t) y0 hη
    have hc1 : Continuous (fun x => ∫ y in ay..by_, ‖F x y‖ ^ 2) :=
      continuous_intervalIntegral_of_continuous (G := fun x y => ‖F x y‖ ^ 2)
        ((continuous_pow 2).comp hF.norm) ay by_
    have hc2 : Continuous (fun x => ∫ y in ay..by_, ‖Fy x y‖ ^ 2) :=
      continuous_intervalIntegral_of_continuous (G := fun x y => ‖Fy x y‖ ^ 2)
        ((continuous_pow 2).comp hFy.norm) ay by_
    have hi_lhs : IntervalIntegrable (fun x => ‖F x y0‖ ^ 2) volume ax bx :=
      (((hF.comp (continuous_id.prodMk continuous_const)).norm.pow 2)).intervalIntegrable ax bx
    have hi1 : IntervalIntegrable (fun x => (2 / η) * ∫ y in ay..by_, ‖F x y‖ ^ 2) volume ax bx :=
      (continuous_const.mul hc1).intervalIntegrable ax bx
    have hi2 : IntervalIntegrable (fun x => (2 * η) * ∫ y in ay..by_, ‖Fy x y‖ ^ 2) volume ax bx :=
      (continuous_const.mul hc2).intervalIntegrable ax bx
    have hmono := intervalIntegral.integral_mono_on habx hi_lhs (hi1.add hi2) (fun x _ => hpt x)
    rw [intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
    exact hmono
  have hstep2 : ∫ x in ax..bx, ‖Fx x y0‖ ^ 2 ≤
      (2 / η) * (∫ x in ax..bx, ∫ y in ay..by_, ‖Fx x y‖ ^ 2) +
      2 * η * (∫ x in ax..bx, ∫ y in ay..by_, ‖Fxy x y‖ ^ 2) := by
    have hpt : ∀ x, ‖Fx x y0‖ ^ 2 ≤
        (2 / η) * (∫ y in ay..by_, ‖Fx x y‖ ^ 2) + 2 * η * (∫ y in ay..by_, ‖Fxy x y‖ ^ 2) := fun x =>
      sobolev_1d_sq
        (hFx.comp (continuous_const.prodMk continuous_id))
        (hFxy.comp (continuous_const.prodMk continuous_id))
        (fun t => hdxy x t) y0 hη
    have hc1 : Continuous (fun x => ∫ y in ay..by_, ‖Fx x y‖ ^ 2) :=
      continuous_intervalIntegral_of_continuous (G := fun x y => ‖Fx x y‖ ^ 2)
        ((continuous_pow 2).comp hFx.norm) ay by_
    have hc2 : Continuous (fun x => ∫ y in ay..by_, ‖Fxy x y‖ ^ 2) :=
      continuous_intervalIntegral_of_continuous (G := fun x y => ‖Fxy x y‖ ^ 2)
        ((continuous_pow 2).comp hFxy.norm) ay by_
    have hi_lhs : IntervalIntegrable (fun x => ‖Fx x y0‖ ^ 2) volume ax bx :=
      (((hFx.comp (continuous_id.prodMk continuous_const)).norm.pow 2)).intervalIntegrable ax bx
    have hi1 : IntervalIntegrable (fun x => (2 / η) * ∫ y in ay..by_, ‖Fx x y‖ ^ 2) volume ax bx :=
      (continuous_const.mul hc1).intervalIntegrable ax bx
    have hi2 : IntervalIntegrable (fun x => (2 * η) * ∫ y in ay..by_, ‖Fxy x y‖ ^ 2) volume ax bx :=
      (continuous_const.mul hc2).intervalIntegrable ax bx
    have hmono := intervalIntegral.integral_mono_on habx hi_lhs (hi1.add hi2) (fun x _ => hpt x)
    rw [intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
    exact hmono
  have hm1 := mul_le_mul_of_nonneg_left hstep1 (by positivity : 0 ≤ 2 / η)
  have hm2 := mul_le_mul_of_nonneg_left hstep2 (by positivity : 0 ≤ 2 * η)
  have halg1 : (2 / η) * ((2 / η) * (∫ x in ax..bx, ∫ y in ay..by_, ‖F x y‖ ^ 2) +
      2 * η * (∫ x in ax..bx, ∫ y in ay..by_, ‖Fy x y‖ ^ 2)) =
      (4 / η ^ 2) * (∫ x in ax..bx, ∫ y in ay..by_, ‖F x y‖ ^ 2) +
      4 * (∫ x in ax..bx, ∫ y in ay..by_, ‖Fy x y‖ ^ 2) := by
    field_simp [hη.ne']; ring
  have halg2 : (2 * η) * ((2 / η) * (∫ x in ax..bx, ∫ y in ay..by_, ‖Fx x y‖ ^ 2) +
      2 * η * (∫ x in ax..bx, ∫ y in ay..by_, ‖Fxy x y‖ ^ 2)) =
      4 * (∫ x in ax..bx, ∫ y in ay..by_, ‖Fx x y‖ ^ 2) +
      4 * η ^ 2 * (∫ x in ax..bx, ∫ y in ay..by_, ‖Fxy x y‖ ^ 2) := by
    field_simp [hη.ne']; ring
  dsimp only [Function.comp_apply, Function.uncurry_apply_pair, id_eq] at h1
  linarith only [h1, hm1, hm2, halg1, halg2]


def wrapIco (a η : ℝ) : Set ℝ :=
  {u : ℝ | u ∈ Set.Ico (0 : ℝ) 1 ∧ ∃ m : ℤ, u + (m : ℝ) ∈ Set.Ico a (a + η)}

lemma wrapIco_subset_Ico (a η : ℝ) : wrapIco a η ⊆ Set.Ico (0 : ℝ) 1 :=
  fun _ hu => hu.1

lemma wrapIco_eq_of_le (a η : ℝ) (hle : a + η ≤ (Int.floor a : ℝ) + 1) :
    wrapIco a η = Set.Ico (a - (Int.floor a : ℝ)) (a + η - (Int.floor a : ℝ)) := by
  let k := Int.floor a
  have hk1 : (k : ℝ) ≤ a := Int.floor_le a
  have hk2 : a < (k : ℝ) + 1 := Int.lt_floor_add_one a
  ext u
  simp only [wrapIco, Set.mem_ofPred_eq, Set.mem_Ico]
  constructor
  · rintro ⟨⟨hu0, hu1⟩, m, hm1, hm2⟩
    have hm_eq : m = k := by
      have hlt1 : (m : ℝ) < (k : ℝ) + 1 := by linarith
      have hlt2 : (k : ℝ) < (m : ℝ) + 1 := by linarith
      have h1 : m < k + 1 := by exact_mod_cast (by push_cast; exact hlt1 : (m : ℝ) < ((k + 1 : ℤ) : ℝ))
      have h2 : k < m + 1 := by exact_mod_cast (by push_cast; exact hlt2 : (k : ℝ) < ((m + 1 : ℤ) : ℝ))
      omega
    subst hm_eq
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨by linarith, by linarith⟩, k, by linarith, by linarith⟩

lemma wrapIco_eq_of_gt (a η : ℝ) (hη1 : η ≤ 1 / 2) (hgt : (Int.floor a : ℝ) + 1 < a + η) :
    wrapIco a η = Set.Ico (a - (Int.floor a : ℝ)) 1 ∪
      Set.Ico (0 : ℝ) (a + η - ((Int.floor a : ℝ) + 1)) := by
  let k := Int.floor a
  have hk1 : (k : ℝ) ≤ a := Int.floor_le a
  have hk2 : a < (k : ℝ) + 1 := Int.lt_floor_add_one a
  ext u
  simp only [wrapIco, Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ico]
  constructor
  · rintro ⟨⟨hu0, hu1⟩, m, hm1, hm2⟩
    have hm_cases : m = k ∨ m = k + 1 := by
      have hlt1 : (m : ℝ) < (k : ℝ) + 2 := by linarith
      have hlt2 : (k : ℝ) - 1 < (m : ℝ) := by linarith
      have h1 : m < k + 2 := by exact_mod_cast (by push_cast; exact hlt1 : (m : ℝ) < ((k + 2 : ℤ) : ℝ))
      have h2 : k - 1 < m := by exact_mod_cast (by push_cast; exact hlt2 : ((k - 1 : ℤ) : ℝ) < (m : ℝ))
      omega
    rcases hm_cases with rfl | rfl
    · left; exact ⟨by linarith, hu1⟩
    · right; push_cast at hm1 hm2; exact ⟨hu0, by linarith⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨⟨by linarith, h2⟩, k, by linarith, by linarith⟩
    · refine ⟨⟨h1, by linarith⟩, k + 1, ?_, ?_⟩
      · push_cast; linarith
      · push_cast; linarith

lemma wrapIco_measurableSet (a η : ℝ) (hη1 : η ≤ 1 / 2) :
    MeasurableSet (wrapIco a η) := by
  by_cases hle : a + η ≤ (Int.floor a : ℝ) + 1
  · rw [wrapIco_eq_of_le a η hle]; exact measurableSet_Ico
  · push Not at hle
    rw [wrapIco_eq_of_gt a η hη1 hle]
    exact measurableSet_Ico.union measurableSet_Ico

lemma setIntegral_Ico_eq_intervalIntegral {a b : ℝ} (hab : a ≤ b) (g : ℝ → ℝ) :
    ∫ u in Set.Ico a b, g u = ∫ t in a..b, g t := by
  rw [intervalIntegral.integral_of_le hab, MeasureTheory.integral_Ico_eq_integral_Ioo,
    MeasureTheory.integral_Ioc_eq_integral_Ioo]

lemma setIntegral_wrapIco_eq {g : ℝ → ℝ} (hg : Continuous g)
    (hper : ∀ x : ℝ, ∀ m : ℤ, g (x + (m : ℝ)) = g x)
    (a : ℝ) {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 2) :
    ∫ u in wrapIco a η, g u = ∫ t in a..(a + η), g t := by
  let k := Int.floor a
  have hk1 : (k : ℝ) ≤ a := Int.floor_le a
  have hk2 : a < (k : ℝ) + 1 := Int.lt_floor_add_one a
  by_cases hle : a + η ≤ (k : ℝ) + 1
  · rw [wrapIco_eq_of_le a η hle, setIntegral_Ico_eq_intervalIntegral (by linarith)]
    have hshift := intervalIntegral.integral_comp_add_right g (-(k : ℝ)) (a := a) (b := a + η)
    have hper' : ∀ t, g (t + -(k : ℝ)) = g t := fun t => by
      have := hper t (-k); simpa using this
    simp_rw [hper'] at hshift
    simpa [sub_eq_add_neg] using hshift.symm
  · push Not at hle
    rw [wrapIco_eq_of_gt a η hη1 hle]
    have hdisj : Disjoint (Set.Ico (a - (k : ℝ)) 1) (Set.Ico (0 : ℝ) (a + η - ((k : ℝ) + 1))) := by
      rw [Set.disjoint_left]
      intro u hu1 hu2
      linarith [hu1.1, hu2.2, hk1, hk2, hη1]
    have hi1 : IntegrableOn g (Set.Ico (a - (k : ℝ)) 1) volume :=
      (hg.integrableOn_Icc).mono_set Set.Ico_subset_Icc_self
    have hi2 : IntegrableOn g (Set.Ico (0 : ℝ) (a + η - ((k : ℝ) + 1))) volume :=
      (hg.integrableOn_Icc).mono_set Set.Ico_subset_Icc_self
    rw [MeasureTheory.setIntegral_union hdisj measurableSet_Ico hi1 hi2,
      setIntegral_Ico_eq_intervalIntegral (by linarith),
      setIntegral_Ico_eq_intervalIntegral (by linarith)]
    have h1 : ∫ t in (a - (k : ℝ))..1, g t = ∫ t in a..((k : ℝ) + 1), g t := by
      have hs := intervalIntegral.integral_comp_add_right g (-(k : ℝ)) (a := a) (b := (k : ℝ) + 1)
      have hper' : ∀ t, g (t + -(k : ℝ)) = g t := fun t => by
        have := hper t (-k); simpa using this
      simp_rw [hper'] at hs
      simpa [sub_eq_add_neg, add_assoc] using hs.symm
    have h2 : ∫ t in (0 : ℝ)..(a + η - ((k : ℝ) + 1)), g t = ∫ t in ((k : ℝ) + 1)..(a + η), g t := by
      have hs := intervalIntegral.integral_comp_add_right g (-((k : ℝ) + 1)) (a := (k : ℝ) + 1) (b := a + η)
      have hper' : ∀ t, g (t + -((k : ℝ) + 1)) = g t := fun t => by
        have := hper t (-(k + 1)); push_cast at this; simpa [sub_eq_add_neg, add_assoc] using this
      simp_rw [hper'] at hs
      simpa [sub_eq_add_neg] using hs.symm
    rw [h1, h2, intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]


lemma sum_periodic_squares_le_unit_square {ι : Type*} (I : Finset ι) (pts : ι → ℝ × ℝ)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 2)
    (hsep : ∀ r1 ∈ I, ∀ r2 ∈ I, r1 ≠ r2 → ∀ m1 m2 : ℤ,
      η ≤ max |(pts r1).1 - (pts r2).1 - (m1 : ℝ)| |(pts r1).2 - (pts r2).2 - (m2 : ℝ)|)
    {G : ℝ → ℝ → ℝ} (hG : Continuous (Function.uncurry G))
    (hGnn : ∀ x y, 0 ≤ G x y)
    (hGper : ∀ x y : ℝ, ∀ m n : ℤ, G (x + (m : ℝ)) (y + (n : ℝ)) = G x y) :
    ∑ r ∈ I, (∫ x in ((pts r).1 - η / 2)..((pts r).1 + η / 2),
        ∫ y in ((pts r).2 - η / 2)..((pts r).2 + η / 2), G x y) ≤
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, G x y := by
  let S : ι → Set (ℝ × ℝ) := fun r =>
    wrapIco ((pts r).1 - η / 2) η ×ˢ wrapIco ((pts r).2 - η / 2) η
  let U : Set (ℝ × ℝ) := Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1
  have hS_sub : ∀ r, S r ⊆ U := fun r =>
    Set.prod_mono (wrapIco_subset_Ico _ _) (wrapIco_subset_Ico _ _)
  have hS_meas : ∀ r, MeasurableSet (S r) := fun r =>
    (wrapIco_measurableSet _ _ hη1).prod (wrapIco_measurableSet _ _ hη1)
  have hS_disj : Set.PairwiseDisjoint (I : Set ι) S := by
    intro r1 hr1 r2 hr2 hne
    rw [Function.onFun, Set.disjoint_left]
    rintro ⟨u, v⟩ ⟨hu1, hv1⟩ ⟨hu2, hv2⟩
    rcases hu1.2 with ⟨m1, hm1a, hm1b⟩
    rcases hu2.2 with ⟨m2, hm2a, hm2b⟩
    rcases hv1.2 with ⟨n1, hn1a, hn1b⟩
    rcases hv2.2 with ⟨n2, hn2a, hn2b⟩
    have hx : |(pts r1).1 - (pts r2).1 - ((m1 - m2 : ℤ) : ℝ)| < η := by
      push_cast; rw [abs_lt]; constructor <;> linarith
    have hy : |(pts r1).2 - (pts r2).2 - ((n1 - n2 : ℤ) : ℝ)| < η := by
      push_cast; rw [abs_lt]; constructor <;> linarith
    have hmax := hsep r1 hr1 r2 hr2 hne (m1 - m2) (n1 - n2)
    have hlt : max |(pts r1).1 - (pts r2).1 - ((m1 - m2 : ℤ) : ℝ)|
        |(pts r1).2 - (pts r2).2 - ((n1 - n2 : ℤ) : ℝ)| < η := max_lt hx hy
    linarith
  have hIntU : IntegrableOn (Function.uncurry G) U volume := by
    have hsub : U ⊆ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 :=
      Set.prod_mono Set.Ico_subset_Icc_self Set.Ico_subset_Icc_self
    have hcomp : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
      isCompact_Icc.prod isCompact_Icc
    exact (hG.continuousOn.integrableOn_compact hcomp).mono_set hsub
  have hSr_eq : ∀ r, ∫ p in S r, Function.uncurry G p =
      ∫ x in ((pts r).1 - η / 2)..((pts r).1 + η / 2),
        ∫ y in ((pts r).2 - η / 2)..((pts r).2 + η / 2), G x y := by
    intro r
    have hprod : ∫ p in S r, Function.uncurry G p =
        ∫ x in wrapIco ((pts r).1 - η / 2) η,
          ∫ y in wrapIco ((pts r).2 - η / 2) η, G x y := by
      rw [MeasureTheory.Measure.volume_eq_prod]
      exact MeasureTheory.setIntegral_prod (Function.uncurry G) (hIntU.mono_set (hS_sub r))
    rw [hprod]
    have hinner : ∀ x, ∫ y in wrapIco ((pts r).2 - η / 2) η, G x y =
        ∫ y in ((pts r).2 - η / 2)..((pts r).2 + η / 2), G x y := by
      intro x
      have h := setIntegral_wrapIco_eq
        (hG.comp (continuous_const.prodMk continuous_id))
        (fun y n => by simpa using hGper x y 0 n)
        ((pts r).2 - η / 2) hη0 hη1
      have hend : (pts r).2 - η / 2 + η = (pts r).2 + η / 2 := by ring
      rwa [hend] at h
    simp_rw [hinner]
    have houter := setIntegral_wrapIco_eq
      (continuous_intervalIntegral_of_continuous hG ((pts r).2 - η / 2) ((pts r).2 + η / 2))
      (fun x m => by
        refine intervalIntegral.integral_congr fun y _ => ?_
        simpa using hGper x y m 0)
      ((pts r).1 - η / 2) hη0 hη1
    have hend : (pts r).1 - η / 2 + η = (pts r).1 + η / 2 := by ring
    rwa [hend] at houter
  have hU_eq : ∫ p in U, Function.uncurry G p =
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, G x y := by
    have hprod : ∫ p in U, Function.uncurry G p =
        ∫ x in Set.Ico (0 : ℝ) 1, ∫ y in Set.Ico (0 : ℝ) 1, G x y := by
      rw [MeasureTheory.Measure.volume_eq_prod]
      exact MeasureTheory.setIntegral_prod (Function.uncurry G) hIntU
    rw [hprod]
    simp_rw [setIntegral_Ico_eq_intervalIntegral (by norm_num : (0 : ℝ) ≤ 1)]
  calc ∑ r ∈ I, (∫ x in ((pts r).1 - η / 2)..((pts r).1 + η / 2),
          ∫ y in ((pts r).2 - η / 2)..((pts r).2 + η / 2), G x y)
      = ∑ r ∈ I, ∫ p in S r, Function.uncurry G p := Finset.sum_congr rfl fun r _ => (hSr_eq r).symm
    _ = ∫ p in ⋃ r ∈ I, S r, Function.uncurry G p := by
        symm
        exact MeasureTheory.integral_biUnion_finset I (fun r _ => hS_meas r) hS_disj
          (fun r _ => hIntU.mono_set (hS_sub r))
    _ ≤ ∫ p in U, Function.uncurry G p := by
        refine MeasureTheory.setIntegral_mono_set hIntU
          (ae_of_all _ fun p => hGnn p.1 p.2)
          (Eventually.of_forall fun p hp => ?_)
        simp only [Set.mem_iUnion] at hp
        rcases hp with ⟨r, _, hpr⟩
        exact hS_sub r hpr
    _ = ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, G x y := hU_eq


def gTrigPoly (s : Finset GaussianInt) (c : GaussianInt → ℂ) (x y : ℝ) : ℂ :=
  ∑ n ∈ s, c n * Complex.exp (2 * Real.pi * Complex.I * (((n.re : ℝ) * x - (n.im : ℝ) * y : ℝ) : ℂ))

lemma continuous_sum_finset {α β M : Type*} [TopologicalSpace α] [AddCommMonoid M]
    [TopologicalSpace M] [ContinuousAdd M] (s : Finset β) (f : β → α → M)
    (hf : ∀ b ∈ s, Continuous (f b)) : Continuous (fun a => ∑ b ∈ s, f b a) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert b t hbt ih =>
    have hrew : (fun a => ∑ x ∈ insert b t, f x a) = fun a => f b a + ∑ x ∈ t, f x a := by
      ext a; exact Finset.sum_insert hbt
    rw [hrew]
    exact (hf b (mem_insert_self b t)).add (ih fun x hx => hf x (mem_insert_of_mem hx))

lemma intervalIntegrable_sum_finset {β : Type*} (s : Finset β) (f : β → ℝ → ℂ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun τ => ∑ i ∈ s, f i τ) volume a b := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x t hxt ih =>
    have hrew : (fun τ => ∑ i ∈ insert x t, f i τ) = fun τ => f x τ + ∑ i ∈ t, f i τ := by
      ext τ; exact Finset.sum_insert hxt
    rw [hrew]
    exact (hf x (mem_insert_self x t)).add (ih (fun i hi => hf i (mem_insert_of_mem hi)))

lemma intervalIntegral_sum_finset {β : Type*} (s : Finset β) (f : β → ℝ → ℂ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ τ in a..b, ∑ i ∈ s, f i τ = ∑ i ∈ s, ∫ τ in a..b, f i τ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x t hxt ih =>
    have hrew : (fun τ => ∑ i ∈ insert x t, f i τ) = fun τ => f x τ + ∑ i ∈ t, f i τ := by
      ext τ; exact Finset.sum_insert hxt
    rw [hrew, Finset.sum_insert hxt, intervalIntegral.integral_add
      (hf x (mem_insert_self x t))
      (intervalIntegrable_sum_finset t f a b (fun i hi => hf i (mem_insert_of_mem hi)))]
    rw [ih (fun i hi => hf i (mem_insert_of_mem hi))]

lemma gTrigPoly_continuous (s : Finset GaussianInt) (c : GaussianInt → ℂ) :
    Continuous (Function.uncurry (gTrigPoly s c)) := by
  unfold Function.uncurry gTrigPoly
  refine continuous_sum_finset s _ fun n _ => continuous_const.mul ?_
  refine Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp ?_))
  exact (continuous_const.mul continuous_fst).sub (continuous_const.mul continuous_snd)

lemma gTrigPoly_periodic (s : Finset GaussianInt) (c : GaussianInt → ℂ) (x y : ℝ) (m k : ℤ) :
    gTrigPoly s c (x + (m : ℝ)) (y + (k : ℝ)) = gTrigPoly s c x y := by
  unfold gTrigPoly
  refine Finset.sum_congr rfl fun n _ => ?_
  congr 1
  have harg :
      2 * (Real.pi : ℂ) * Complex.I * (((n.re : ℝ) * (x + (m : ℝ)) - (n.im : ℝ) * (y + (k : ℝ)) : ℝ) : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I * (((n.re : ℝ) * x - (n.im : ℝ) * y : ℝ) : ℂ) +
      ((n.re * m - n.im * k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma gTrigPoly_hasDerivAt_x (s : Finset GaussianInt) (c : GaussianInt → ℂ) (x y : ℝ) :
    HasDerivAt (fun t => gTrigPoly s c t y)
      (gTrigPoly s (fun n => (2 * Real.pi * Complex.I * (n.re : ℂ)) * c n) x y) x := by
  unfold gTrigPoly
  have h := HasDerivAt.fun_sum (u := s) fun n _ => by
    have hlin : HasDerivAt (fun t : ℝ => (((n.re : ℝ) * t - (n.im : ℝ) * y : ℝ) : ℂ))
        ((n.re : ℂ)) x := by
      have h1 : HasDerivAt (fun t : ℝ => (n.re : ℝ) * t - (n.im : ℝ) * y) (n.re : ℝ) x := by
        simpa using ((hasDerivAt_id x).const_mul (n.re : ℝ)).sub_const ((n.im : ℝ) * y)
      convert h1.ofReal_comp using 1
    have hmul : HasDerivAt
        (fun t : ℝ => 2 * (Real.pi : ℂ) * Complex.I * (((n.re : ℝ) * t - (n.im : ℝ) * y : ℝ) : ℂ))
        (2 * (Real.pi : ℂ) * Complex.I * (n.re : ℂ)) x :=
      hlin.const_mul (2 * (Real.pi : ℂ) * Complex.I)
    have hexp := hmul.cexp.const_mul (c n)
    exact hexp
  convert h using 1
  refine Finset.sum_congr rfl fun n _ => by ring

lemma gTrigPoly_hasDerivAt_y (s : Finset GaussianInt) (c : GaussianInt → ℂ) (x y : ℝ) :
    HasDerivAt (fun t => gTrigPoly s c x t)
      (gTrigPoly s (fun n => (-(2 * Real.pi * Complex.I * (n.im : ℂ))) * c n) x y) y := by
  unfold gTrigPoly
  have h := HasDerivAt.fun_sum (u := s) fun n _ => by
    have hlin : HasDerivAt (fun t : ℝ => (((n.re : ℝ) * x - (n.im : ℝ) * t : ℝ) : ℂ))
        (-(n.im : ℂ)) y := by
      have h1 : HasDerivAt (fun t : ℝ => (n.re : ℝ) * x - (n.im : ℝ) * t) (-(n.im : ℝ)) y := by
        simpa using (((hasDerivAt_id y).const_mul (n.im : ℝ)).const_sub ((n.re : ℝ) * x))
      convert h1.ofReal_comp using 1
      rcases n with ⟨nr, ni⟩; simp
    have hmul : HasDerivAt
        (fun t : ℝ => 2 * (Real.pi : ℂ) * Complex.I * (((n.re : ℝ) * x - (n.im : ℝ) * t : ℝ) : ℂ))
        (2 * (Real.pi : ℂ) * Complex.I * (-(n.im : ℂ))) y :=
      hlin.const_mul (2 * (Real.pi : ℂ) * Complex.I)
    exact hmul.cexp.const_mul (c n)
  convert h using 1
  refine Finset.sum_congr rfl fun n _ => by ring

lemma integral_exp_two_pi_I_int (k : ℤ) :
    ∫ t in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) =
      if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk; simp
  · simp only [hk, ↓reduceIte]
    let α : ℂ := 2 * Real.pi * Complex.I * (k : ℂ)
    have hα : α ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero) ?_
      · exact_mod_cast Real.pi_ne_zero
      · exact_mod_cast hk
    have hderiv : ∀ t : ℝ, HasDerivAt (fun u : ℝ => α⁻¹ * Complex.exp (α * (u : ℂ)))
        (Complex.exp (α * (t : ℂ))) t := by
      intro t
      have h1 : HasDerivAt (fun u : ℝ => α * (u : ℂ)) α t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul α
      have h2 := h1.cexp.const_mul α⁻¹
      have hsimp : α⁻¹ * (Complex.exp (α * (t : ℂ)) * α) = Complex.exp (α * (t : ℂ)) := by
        field_simp [hα]
      rwa [hsimp] at h2
    have hcont : Continuous (fun t : ℝ => Complex.exp (α * (t : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
      (hcont.intervalIntegrable 0 1)]
    have h1 : Complex.exp (α * ((1 : ℝ) : ℂ)) = 1 := by
      have : α * ((1 : ℝ) : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) := by dsimp only [α]; push_cast; ring
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    have h0 : Complex.exp (α * ((0 : ℝ) : ℂ)) = 1 := by simp
    rw [h1, h0, sub_self]


lemma parseval_2d_trigPoly (s : Finset GaussianInt) (c : GaussianInt → ℂ) :
    ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ‖gTrigPoly s c x y‖ ^ 2 =
      ∑ n ∈ s, ‖c n‖ ^ 2 := by
  suffices hc : ((∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ‖gTrigPoly s c x y‖ ^ 2 : ℝ) : ℂ) =
      ((∑ n ∈ s, ‖c n‖ ^ 2 : ℝ) : ℂ) by exact_mod_cast hc
  rw [← intervalIntegral.integral_ofReal]
  have hinner_ofReal : ∀ x : ℝ,
      ((∫ y in (0 : ℝ)..1, ‖gTrigPoly s c x y‖ ^ 2 : ℝ) : ℂ) =
      ∫ y in (0 : ℝ)..1, ((‖gTrigPoly s c x y‖ ^ 2 : ℝ) : ℂ) := fun x =>
    (intervalIntegral.integral_ofReal).symm
  simp_rw [hinner_ofReal]
  have hexp : ∀ x y : ℝ, ((‖gTrigPoly s c x y‖ ^ 2 : ℝ) : ℂ) =
      ∑ n1 ∈ s, ∑ n2 ∈ s,
        c n1 * starRingEnd ℂ (c n2) *
          Complex.exp (2 * Real.pi * Complex.I * ((n1.re - n2.re : ℤ) : ℂ) * (x : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * ((n2.im - n1.im : ℤ) : ℂ) * (y : ℂ)) := by
    intro x y
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    unfold gTrigPoly
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n1 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n2 _ => ?_
    rw [map_mul, ← Complex.exp_conj]
    have hconj : starRingEnd ℂ
        (2 * (Real.pi : ℂ) * Complex.I * (((n2.re : ℝ) * x - (n2.im : ℝ) * y : ℝ) : ℂ)) =
        -(2 * (Real.pi : ℂ) * Complex.I * (((n2.re : ℝ) * x - (n2.im : ℝ) * y : ℝ) : ℂ)) := by
      rw [map_mul, map_mul, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.conj_ofReal]
      ring
    rw [hconj]
    have hexp_mul :
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((n1.re : ℝ) * x - (n1.im : ℝ) * y : ℝ) : ℂ)) *
        Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (((n2.re : ℝ) * x - (n2.im : ℝ) * y : ℝ) : ℂ))) =
        Complex.exp (2 * Real.pi * Complex.I * ((n1.re - n2.re : ℤ) : ℂ) * (x : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((n2.im - n1.im : ℤ) : ℂ) * (y : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [mul_mul_mul_comm, hexp_mul]
    ring
  simp_rw [hexp]
  have hint_y : ∀ x : ℝ,
      ∫ y in (0 : ℝ)..1,
        ∑ n1 ∈ s, ∑ n2 ∈ s,
          c n1 * starRingEnd ℂ (c n2) *
            Complex.exp (2 * Real.pi * Complex.I * ((n1.re - n2.re : ℤ) : ℂ) * (x : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I * ((n2.im - n1.im : ℤ) : ℂ) * (y : ℂ)) =
      ∑ n1 ∈ s, ∑ n2 ∈ s,
        c n1 * starRingEnd ℂ (c n2) *
          Complex.exp (2 * Real.pi * Complex.I * ((n1.re - n2.re : ℤ) : ℂ) * (x : ℂ)) *
          (if n2.im - n1.im = 0 then (1 : ℂ) else 0) := by
    intro x
    rw [intervalIntegral_sum_finset]
    · refine Finset.sum_congr rfl fun n1 _ => ?_
      rw [intervalIntegral_sum_finset]
      · refine Finset.sum_congr rfl fun n2 _ => ?_
        rw [intervalIntegral.integral_const_mul, integral_exp_two_pi_I_int]
      · intro n2 _
        exact (continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable 0 1
    · intro n1 _
      exact (continuous_sum_finset s _ fun n2 _ =>
        continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable 0 1
  simp_rw [hint_y]
  rw [intervalIntegral_sum_finset]
  · have hstep_x : ∀ n1 ∈ s,
        ∫ x in (0 : ℝ)..1,
          ∑ n2 ∈ s, c n1 * starRingEnd ℂ (c n2) *
            Complex.exp (2 * Real.pi * Complex.I * ((n1.re - n2.re : ℤ) : ℂ) * (x : ℂ)) *
            (if n2.im - n1.im = 0 then (1 : ℂ) else 0) =
        ((‖c n1‖ ^ 2 : ℝ) : ℂ) := by
      intro n1 hn1
      rw [intervalIntegral_sum_finset]
      · have hterm : ∀ n2 ∈ s,
            ∫ x in (0 : ℝ)..1,
              c n1 * starRingEnd ℂ (c n2) *
                Complex.exp (2 * Real.pi * Complex.I * ((n1.re - n2.re : ℤ) : ℂ) * (x : ℂ)) *
                (if n2.im - n1.im = 0 then (1 : ℂ) else 0) =
            if n2 = n1 then ((‖c n1‖ ^ 2 : ℝ) : ℂ) else 0 := by
          intro n2 _
          have hmul_c : ∀ x : ℝ,
              c n1 * starRingEnd ℂ (c n2) *
                Complex.exp (2 * Real.pi * Complex.I * ((n1.re - n2.re : ℤ) : ℂ) * (x : ℂ)) *
                (if n2.im - n1.im = 0 then (1 : ℂ) else 0) =
              (c n1 * starRingEnd ℂ (c n2) * (if n2.im - n1.im = 0 then (1 : ℂ) else 0)) *
                Complex.exp (2 * Real.pi * Complex.I * ((n1.re - n2.re : ℤ) : ℂ) * (x : ℂ)) :=
            fun x => by ring
          simp_rw [hmul_c]
          rw [intervalIntegral.integral_const_mul, integral_exp_two_pi_I_int]
          by_cases heq : n2 = n1
          · subst heq
            simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]
          · simp only [heq, ↓reduceIte]
            by_cases hre : n1.re - n2.re = 0
            · have him : n2.im - n1.im ≠ 0 := by
                intro him0
                exact heq (Zsqrtd.ext (by omega) (by omega))
              simp [hre, him]
            · simp [hre]
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
        simp [hn1]
      · intro n2 _
        exact ((continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal))).mul continuous_const).intervalIntegrable 0 1
    rw [Finset.sum_congr rfl hstep_x, Complex.ofReal_sum]
  · intro n1 _
    exact (continuous_sum_finset s _ fun n2 _ =>
      (continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).mul continuous_const).intervalIntegrable 0 1


lemma additive_large_sieve_2d {ι : Type*} (I : Finset ι) (pts : ι → ℝ × ℝ)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hsep : ∀ r1 ∈ I, ∀ r2 ∈ I, r1 ≠ r2 → ∀ m1 m2 : ℤ,
      δ ≤ max |(pts r1).1 - (pts r2).1 - (m1 : ℝ)| |(pts r1).2 - (pts r2).2 - (m2 : ℝ)|)
    (M : ℕ) (hM : 1 ≤ M) (s : Finset GaussianInt) (hs : ∀ n ∈ s, gnorm n ≤ M)
    (b : GaussianInt → ℂ) :
    ∑ r ∈ I, ‖gTrigPoly s b (pts r).1 (pts r).2‖ ^ 2 ≤
      (4 / δ ^ 2 + 7000 * (M : ℝ)) * ∑ n ∈ s, ‖b n‖ ^ 2 := by
  let η : ℝ := min δ (1 / Real.sqrt (M : ℝ))
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hη0 : 0 < η := lt_min hδ0 (by positivity)
  have hη_le_δ : η ≤ δ := min_le_left _ _
  have hη1 : η ≤ 1 / 2 := le_trans hη_le_δ hδ1
  have hη_le_inv : η ≤ 1 / Real.sqrt (M : ℝ) := min_le_right _ _
  have hsep_η : ∀ r1 ∈ I, ∀ r2 ∈ I, r1 ≠ r2 → ∀ m1 m2 : ℤ,
      η ≤ max |(pts r1).1 - (pts r2).1 - (m1 : ℝ)| |(pts r1).2 - (pts r2).2 - (m2 : ℝ)| :=
    fun r1 hr1 r2 hr2 hne m1 m2 => le_trans hη_le_δ (hsep r1 hr1 r2 hr2 hne m1 m2)
  let bx : GaussianInt → ℂ := fun n => (2 * Real.pi * Complex.I * (n.re : ℂ)) * b n
  let by_ : GaussianInt → ℂ := fun n => (-(2 * Real.pi * Complex.I * (n.im : ℂ))) * b n
  let bxy : GaussianInt → ℂ := fun n =>
    (-(2 * Real.pi * Complex.I * (n.im : ℂ))) * ((2 * Real.pi * Complex.I * (n.re : ℂ)) * b n)
  let F := gTrigPoly s b
  let Fx := gTrigPoly s bx
  let Fy := gTrigPoly s by_
  let Fxy := gTrigPoly s bxy

  have hsob : ∀ r ∈ I,
      ‖F (pts r).1 (pts r).2‖ ^ 2 ≤
        (4 / η ^ 2) * (∫ x in ((pts r).1 - η / 2)..((pts r).1 + η / 2),
          ∫ y in ((pts r).2 - η / 2)..((pts r).2 + η / 2), ‖F x y‖ ^ 2) +
        4 * (∫ x in ((pts r).1 - η / 2)..((pts r).1 + η / 2),
          ∫ y in ((pts r).2 - η / 2)..((pts r).2 + η / 2), ‖Fy x y‖ ^ 2) +
        4 * (∫ x in ((pts r).1 - η / 2)..((pts r).1 + η / 2),
          ∫ y in ((pts r).2 - η / 2)..((pts r).2 + η / 2), ‖Fx x y‖ ^ 2) +
        4 * η ^ 2 * (∫ x in ((pts r).1 - η / 2)..((pts r).1 + η / 2),
          ∫ y in ((pts r).2 - η / 2)..((pts r).2 + η / 2), ‖Fxy x y‖ ^ 2) := fun r _ =>
    sobolev_2d_sq
      (gTrigPoly_continuous s b) (gTrigPoly_continuous s bx)
      (gTrigPoly_continuous s by_) (gTrigPoly_continuous s bxy)
      (gTrigPoly_hasDerivAt_x s b) (gTrigPoly_hasDerivAt_y s b)
      (gTrigPoly_hasDerivAt_y s bx) (pts r).1 (pts r).2 hη0
  have hsum_sob := Finset.sum_le_sum hsob
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_sob

  have hpack : ∀ c : GaussianInt → ℂ,
      ∑ r ∈ I, (∫ x in ((pts r).1 - η / 2)..((pts r).1 + η / 2),
        ∫ y in ((pts r).2 - η / 2)..((pts r).2 + η / 2), ‖gTrigPoly s c x y‖ ^ 2) ≤
      ∑ n ∈ s, ‖c n‖ ^ 2 := by
    intro c
    calc ∑ r ∈ I, (∫ x in ((pts r).1 - η / 2)..((pts r).1 + η / 2),
            ∫ y in ((pts r).2 - η / 2)..((pts r).2 + η / 2), ‖gTrigPoly s c x y‖ ^ 2)
        ≤ ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ‖gTrigPoly s c x y‖ ^ 2 :=
          sum_periodic_squares_le_unit_square I pts hη0 hη1 hsep_η
            ((continuous_pow 2).comp (gTrigPoly_continuous s c).norm)
            (fun _ _ => sq_nonneg _)
            (fun x y m k => by rw [gTrigPoly_periodic])
      _ = ∑ n ∈ s, ‖c n‖ ^ 2 := parseval_2d_trigPoly s c
  have hB := hpack b
  have hBx : ∑ n ∈ s, ‖bx n‖ ^ 2 ≤ (4 * Real.pi ^ 2 * (M : ℝ)) * ∑ n ∈ s, ‖b n‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn => ?_
    have hle : (n.re : ℝ) ^ 2 ≤ (M : ℝ) := by
      have h1 := gnorm_eq_real n
      have h2 : (gnorm n : ℝ) ≤ (M : ℝ) := by exact_mod_cast hs n hn
      nlinarith [sq_nonneg (n.im : ℝ)]
    have hnorm : ‖bx n‖ ^ 2 = 4 * Real.pi ^ 2 * (n.re : ℝ) ^ 2 * ‖b n‖ ^ 2 := by
      simp only [bx, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_I, Complex.norm_intCast, abs_of_pos Real.pi_pos, mul_one]
      calc (2 * Real.pi * |(n.re : ℝ)| * ‖b n‖) ^ 2
          = 4 * Real.pi ^ 2 * |(n.re : ℝ)| ^ 2 * ‖b n‖ ^ 2 := by ring
        _ = 4 * Real.pi ^ 2 * (n.re : ℝ) ^ 2 * ‖b n‖ ^ 2 := by rw [sq_abs]
    rw [hnorm]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hle (by positivity)) (sq_nonneg _)
  have hBy : ∑ n ∈ s, ‖by_ n‖ ^ 2 ≤ (4 * Real.pi ^ 2 * (M : ℝ)) * ∑ n ∈ s, ‖b n‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn => ?_
    have hle : (n.im : ℝ) ^ 2 ≤ (M : ℝ) := by
      have h1 := gnorm_eq_real n
      have h2 : (gnorm n : ℝ) ≤ (M : ℝ) := by exact_mod_cast hs n hn
      nlinarith [sq_nonneg (n.re : ℝ)]
    have hnorm : ‖by_ n‖ ^ 2 = 4 * Real.pi ^ 2 * (n.im : ℝ) ^ 2 * ‖b n‖ ^ 2 := by
      simp only [by_, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_I, Complex.norm_intCast, abs_of_pos Real.pi_pos, mul_one]
      calc (2 * Real.pi * |(n.im : ℝ)| * ‖b n‖) ^ 2
          = 4 * Real.pi ^ 2 * |(n.im : ℝ)| ^ 2 * ‖b n‖ ^ 2 := by ring
        _ = 4 * Real.pi ^ 2 * (n.im : ℝ) ^ 2 * ‖b n‖ ^ 2 := by rw [sq_abs]
    rw [hnorm]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hle (by positivity)) (sq_nonneg _)
  have hBxy : ∑ n ∈ s, ‖bxy n‖ ^ 2 ≤ (16 * Real.pi ^ 4 * (M : ℝ) ^ 2) * ∑ n ∈ s, ‖b n‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn => ?_
    have hre : (n.re : ℝ) ^ 2 ≤ (M : ℝ) := by
      have h1 := gnorm_eq_real n
      have h2 : (gnorm n : ℝ) ≤ (M : ℝ) := by exact_mod_cast hs n hn
      nlinarith [sq_nonneg (n.im : ℝ)]
    have him : (n.im : ℝ) ^ 2 ≤ (M : ℝ) := by
      have h1 := gnorm_eq_real n
      have h2 : (gnorm n : ℝ) ≤ (M : ℝ) := by exact_mod_cast hs n hn
      nlinarith [sq_nonneg (n.re : ℝ)]
    have hprod_le : (n.im : ℝ) ^ 2 * (n.re : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 := by nlinarith
    have hnorm : ‖bxy n‖ ^ 2 = 16 * Real.pi ^ 4 * ((n.im : ℝ) ^ 2 * (n.re : ℝ) ^ 2) * ‖b n‖ ^ 2 := by
      simp only [bxy, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_I, Complex.norm_intCast, abs_of_pos Real.pi_pos, mul_one]
      have hr : |(n.re : ℝ)| ^ 2 = (n.re : ℝ) ^ 2 := sq_abs _
      have hi : |(n.im : ℝ)| ^ 2 = (n.im : ℝ) ^ 2 := sq_abs _
      calc (2 * Real.pi * |(n.im : ℝ)| * (2 * Real.pi * |(n.re : ℝ)| * ‖b n‖)) ^ 2
          = 16 * Real.pi ^ 4 * (|(n.im : ℝ)| ^ 2 * |(n.re : ℝ)| ^ 2) * ‖b n‖ ^ 2 := by ring
        _ = 16 * Real.pi ^ 4 * ((n.im : ℝ) ^ 2 * (n.re : ℝ) ^ 2) * ‖b n‖ ^ 2 := by rw [hr, hi]
    rw [hnorm]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hprod_le (by positivity)) (sq_nonneg _)
  have hη_inv_sq : 1 / η ^ 2 ≤ 1 / δ ^ 2 + (M : ℝ) := by
    by_cases hle : δ ≤ 1 / Real.sqrt (M : ℝ)
    · have hηeq : η = δ := min_eq_left hle
      rw [hηeq]; linarith
    · push Not at hle
      have hηeq : η = 1 / Real.sqrt (M : ℝ) := min_eq_right hle.le
      rw [hηeq]
      have hsq : 1 / (1 / Real.sqrt (M : ℝ)) ^ 2 = (M : ℝ) := by
        rw [one_div_pow, one_div_one_div, Real.sq_sqrt hMpos.le]
      rw [hsq]
      have : 0 ≤ 1 / δ ^ 2 := by positivity
      linarith
  have hη_sq_M : η ^ 2 * (M : ℝ) ^ 2 ≤ (M : ℝ) := by
    have hsq : η ^ 2 ≤ (1 / Real.sqrt (M : ℝ)) ^ 2 := pow_le_pow_left₀ hη0.le hη_le_inv 2
    have h1 : (1 / Real.sqrt (M : ℝ)) ^ 2 = 1 / (M : ℝ) := by
      rw [one_div_pow, Real.sq_sqrt hMpos.le]
    rw [h1] at hsq
    calc η ^ 2 * (M : ℝ) ^ 2 ≤ (1 / (M : ℝ)) * (M : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      _ = (M : ℝ) := by field_simp [hMpos.ne']
  have hpi_sq : Real.pi ^ 2 < 10 := by
    have h1 := Real.pi_lt_d2
    have h2 := Real.pi_pos
    nlinarith only [h1, h2]
  have hpi_four : Real.pi ^ 4 < 100 := by nlinarith only [hpi_sq, sq_nonneg Real.pi]
  have hsum_nn : 0 ≤ ∑ n ∈ s, ‖b n‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hpack_x := (hpack bx).trans hBx
  have hpack_y := (hpack by_).trans hBy
  have hpack_xy := (hpack bxy).trans hBxy
  have h1 : (4 / η ^ 2) * ∑ n ∈ s, ‖b n‖ ^ 2 ≤ (4 / δ ^ 2 + 4 * (M : ℝ)) * ∑ n ∈ s, ‖b n‖ ^ 2 := by
    have h4 : 4 / η ^ 2 ≤ 4 / δ ^ 2 + 4 * (M : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hη_inv_sq (by norm_num : (0 : ℝ) ≤ 4)
      linarith only [hm, show 4 * (1 / η ^ 2) = 4 / η ^ 2 by ring,
        show 4 * (1 / δ ^ 2 + (M : ℝ)) = 4 / δ ^ 2 + 4 * (M : ℝ) by ring]
    exact mul_le_mul_of_nonneg_right h4 hsum_nn
  have h2 : 4 * η ^ 2 * ((16 * Real.pi ^ 4 * (M : ℝ) ^ 2) * ∑ n ∈ s, ‖b n‖ ^ 2) ≤
      (6400 * (M : ℝ)) * ∑ n ∈ s, ‖b n‖ ^ 2 := by
    have hcoeff : 4 * η ^ 2 * (16 * Real.pi ^ 4 * (M : ℝ) ^ 2) ≤ 6400 * (M : ℝ) := by
      have hrew : 4 * η ^ 2 * (16 * Real.pi ^ 4 * (M : ℝ) ^ 2) = 64 * Real.pi ^ 4 * (η ^ 2 * (M : ℝ) ^ 2) := by ring
      rw [hrew]
      have h1' : 64 * Real.pi ^ 4 ≤ 6400 := by linarith only [hpi_four]
      have h2' : 0 ≤ η ^ 2 * (M : ℝ) ^ 2 := by positivity
      calc 64 * Real.pi ^ 4 * (η ^ 2 * (M : ℝ) ^ 2)
          ≤ 6400 * (η ^ 2 * (M : ℝ) ^ 2) := mul_le_mul_of_nonneg_right h1' h2'
        _ ≤ 6400 * (M : ℝ) := mul_le_mul_of_nonneg_left hη_sq_M (by norm_num)
    have hrew : 4 * η ^ 2 * ((16 * Real.pi ^ 4 * (M : ℝ) ^ 2) * ∑ n ∈ s, ‖b n‖ ^ 2) =
        (4 * η ^ 2 * (16 * Real.pi ^ 4 * (M : ℝ) ^ 2)) * ∑ n ∈ s, ‖b n‖ ^ 2 := by ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_right hcoeff hsum_nn
  have hcoeff_sum :
      (4 / δ ^ 2 + 4 * (M : ℝ)) + 4 * (4 * Real.pi ^ 2 * (M : ℝ)) +
        4 * (4 * Real.pi ^ 2 * (M : ℝ)) + 6400 * (M : ℝ) ≤
      4 / δ ^ 2 + 7000 * (M : ℝ) := by nlinarith only [hpi_sq, hMpos]
  have hcombine :
      (4 / η ^ 2) * (∑ n ∈ s, ‖b n‖ ^ 2) +
      4 * ((4 * Real.pi ^ 2 * (M : ℝ)) * ∑ n ∈ s, ‖b n‖ ^ 2) +
      4 * ((4 * Real.pi ^ 2 * (M : ℝ)) * ∑ n ∈ s, ‖b n‖ ^ 2) +
      4 * η ^ 2 * ((16 * Real.pi ^ 4 * (M : ℝ) ^ 2) * ∑ n ∈ s, ‖b n‖ ^ 2) ≤
      (4 / δ ^ 2 + 7000 * (M : ℝ)) * ∑ n ∈ s, ‖b n‖ ^ 2 := by
    calc _ ≤ (4 / δ ^ 2 + 4 * (M : ℝ)) * ∑ n ∈ s, ‖b n‖ ^ 2 +
            4 * ((4 * Real.pi ^ 2 * (M : ℝ)) * ∑ n ∈ s, ‖b n‖ ^ 2) +
            4 * ((4 * Real.pi ^ 2 * (M : ℝ)) * ∑ n ∈ s, ‖b n‖ ^ 2) +
            (6400 * (M : ℝ)) * ∑ n ∈ s, ‖b n‖ ^ 2 := by linarith only [h1, h2]
      _ = ((4 / δ ^ 2 + 4 * (M : ℝ)) + 4 * (4 * Real.pi ^ 2 * (M : ℝ)) +
            4 * (4 * Real.pi ^ 2 * (M : ℝ)) + 6400 * (M : ℝ)) * ∑ n ∈ s, ‖b n‖ ^ 2 := by ring
      _ ≤ (4 / δ ^ 2 + 7000 * (M : ℝ)) * ∑ n ∈ s, ‖b n‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hcoeff_sum hsum_nn
  have hη_sq_nn : 0 ≤ 4 * η ^ 2 := by positivity
  have h4inv_nn : 0 ≤ 4 / η ^ 2 := by positivity
  have hm1 := mul_le_mul_of_nonneg_left hB h4inv_nn
  have hm2 := mul_le_mul_of_nonneg_left hpack_y (by norm_num : (0 : ℝ) ≤ 4)
  have hm3 := mul_le_mul_of_nonneg_left hpack_x (by norm_num : (0 : ℝ) ≤ 4)
  have hm4 := mul_le_mul_of_nonneg_left hpack_xy hη_sq_nn
  linarith only [hsum_sob, hm1, hm2, hm3, hm4, hcombine]


end
end Zsqrt3Chen.GoldenAdditiveSieve

end

section
namespace Zsqrt3Chen.GoldenSieveBridge
open HinzBridge GoldenAdditiveSieve
open scoped BigOperators

abbrev GZ := QuadraticAlgebra ℤ 2 6
abbrev GQ := QuadraticAlgebra ℚ 2 6

noncomputable def tracePoint (z : GQ) : ℝ × ℝ :=
  (((goldenTracePair z).1 : ℝ), -((goldenTracePair z).2 : ℝ))


theorem trace_pair_product (x z : GQ) :
    (goldenTracePair (x*z)).1 =
      x.re * (goldenTracePair z).1 + x.im * (goldenTracePair z).2 := by
  simp only [goldenTracePair, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
  ring


theorem golden_trace_additive_large_sieve {ι : Type*} (I : Finset ι)
    (Q : ℚ) (hQ : 1 ≤ Q) (z : ι → GQ) (d a : ι → GZ)
    (hd : ∀ i ∈ I, d i ≠ 0)
    (hnorm : ∀ i ∈ I, |((QuadraticAlgebra.norm (d i) : ℤ) : ℚ)| ≤ Q)
    (hclear : ∀ i ∈ I, toRat (d i * differentGenerator) * z i = toRat (a i))
    (hdist : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ¬ d i*d j ∣ d j*a i-d i*a j)
    (M : ℕ) (hM : 1 ≤ M) (S : Finset GaussianInt) (hS : ∀ n ∈ S, gnorm n ≤ M)
    (b : GaussianInt → ℂ) :
    (∑ i ∈ I, ‖gTrigPoly S b (tracePoint (z i)).1 (tracePoint (z i)).2‖ ^ 2) ≤
      (36 * ((Q : ℝ)^2) + 7000 * (M : ℝ)) * ∑ n ∈ S, ‖b n‖ ^ 2 := by
  let δ : ℝ := 1 / (3*(Q:ℝ))
  have hQr : (1:ℝ) ≤ (Q:ℝ) := by exact_mod_cast hQ
  have hQp : (0:ℝ) < (Q:ℝ) := zero_lt_one.trans_le hQr
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ₂ : δ ≤ 1/2 := by
    dsimp [δ]
    apply (div_le_iff₀ (by positivity : (0:ℝ) < 3*(Q:ℝ))).mpr
    linarith
  have hsep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ m n : ℤ,
      δ ≤ max |(tracePoint (z i)).1 - (tracePoint (z j)).1 - (m:ℝ)|
        |(tracePoint (z i)).2 - (tracePoint (z j)).2 - (n:ℝ)| := by
    intro i hi j hj hne m n
    have h := trace_frequency_pair_separation Q (zero_lt_one.trans_le hQ) (z i) (z j)
      (d i) (d j) (a i) (a j) (hd i hi) (hd j hj) (hnorm i hi) (hnorm j hj)
      (hclear i hi) (hclear j hj) (hdist i hi j hj hne) m (-n)
    have hr : (1 / (3*(Q:ℝ))) ≤
        max |((goldenTracePair (z i)).1:ℝ)-((goldenTracePair (z j)).1:ℝ)-(m:ℝ)|
          |((goldenTracePair (z i)).2:ℝ)-((goldenTracePair (z j)).2:ℝ)-((-n:ℤ):ℝ)| := by
      exact_mod_cast h
    simp only [tracePoint]
    rw [show -((goldenTracePair (z i)).2:ℝ) - (-((goldenTracePair (z j)).2:ℝ)) - (n:ℝ) =
      -(((goldenTracePair (z i)).2:ℝ)-((goldenTracePair (z j)).2:ℝ)-((-n:ℤ):ℝ)) by
        push_cast; ring, abs_neg]
    exact hr
  have h := additive_large_sieve_2d I (fun i => tracePoint (z i)) hδ hδ₂ hsep M hM S hS b
  have heq : 4/δ^2 = 36 * (Q:ℝ)^2 := by
    dsimp [δ]
    field_simp; ring
  rw [heq] at h
  exact h

private noncomputable def qPhase (x : ℚ) : ℂ :=
  Complex.exp ((x : ℂ) * (2 * (Real.pi : ℂ) * Complex.I))

private theorem qPhase_eq_one_iff (x : ℚ) :
    qPhase x = 1 ↔ ∃ k : ℤ, x = (k : ℚ) := by
  rw [qPhase, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨k,hk⟩
    have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)
    have hC : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) hp) Complex.I_ne_zero
    have hh := mul_right_cancel₀ hC hk
    exact ⟨k,by exact_mod_cast hh⟩
  · rintro ⟨k,rfl⟩
    exact ⟨k,by simp⟩


theorem trace_phase_trivial_iff (z : GQ) :
    (∀ x : GZ, qPhase (goldenTracePair (toRat x * z)).1 = 1) ↔
      ∃ w : GZ, toRat differentGenerator * z = toRat w := by
  constructor
  · intro h
    obtain ⟨m,hm⟩ := (qPhase_eq_one_iff _).mp (h 1)
    have hm' : (goldenTracePair z).1 = (m:ℚ) := by simpa only [map_one,one_mul] using hm
    obtain ⟨n,hn⟩ := (qPhase_eq_one_iff _).mp (h ⟨0,1⟩)
    rw [trace_pair_product] at hn
    have hn' : (goldenTracePair z).2 = (n:ℚ) := by simpa [toRat] using hn
    exact (integral_trace_pair_iff_different_multiple z).mp ⟨m,n,Prod.ext hm' hn'⟩
  · intro h x
    obtain ⟨m,n,hpair⟩ := (integral_trace_pair_iff_different_multiple z).mpr h
    have hm := congrArg Prod.fst hpair
    have hn := congrArg Prod.snd hpair
    apply (qPhase_eq_one_iff _).mpr
    refine ⟨x.re*m+x.im*n,?_⟩
    rw [trace_pair_product,hm,hn]
    simp [toRat]


theorem modulus_trace_phase_kernel {d a : GZ} (hd : d ≠ 0) {z : GQ}
    (hclear : toRat (d*differentGenerator)*z = toRat a) :
    (∀ x : GZ, qPhase (goldenTracePair (toRat x*z)).1 = 1) ↔ d ∣ a := by
  rw [trace_phase_trivial_iff]
  have hclear' : toRat d * (toRat differentGenerator * z) = toRat a := by
    rwa [map_mul, mul_assoc] at hclear
  constructor
  · rintro ⟨w,hw⟩
    rw [hw, ← map_mul] at hclear'
    exact ⟨w, (toRat_injective hclear').symm⟩
  · rintro ⟨w,hw⟩
    have hdN : QuadraticAlgebra.norm (toRat d) ≠ 0 := by
      rw [norm_toRat]
      exact_mod_cast norm_ne_zero hd
    have hdU : IsUnit (toRat d) :=
      QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr (isUnit_iff_ne_zero.mpr hdN)
    obtain ⟨u,hu⟩ := hdU
    rw [hw,map_mul,←hu] at hclear'
    have hh := congrArg (fun v : GQ => ((u⁻¹ : GQˣ) : GQ) * v) hclear'
    exact ⟨w,by simpa only [← mul_assoc, Units.inv_mul, one_mul] using hh⟩

private theorem qPhase_add (x y : ℚ) : qPhase (x+y) = qPhase x * qPhase y := by
  rw [qPhase, qPhase, qPhase, ← Complex.exp_add]
  congr 1
  push_cast
  ring

noncomputable def goldenTraceChar (z : GQ) : AddChar GZ ℂ where
  toFun := fun x => qPhase (goldenTracePair (toRat x*z)).1
  map_zero_eq_one' := by
    rw [map_zero,zero_mul]
    apply (qPhase_eq_one_iff _).mpr
    exact ⟨0,by simp [goldenTracePair]⟩
  map_add_eq_mul' := by
    intro x y
    simp only [map_add,add_mul]
    rw [← qPhase_add]
    congr 1
    simp [goldenTracePair, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add]
    ring

private theorem goldenTraceChar_on_modulus {d a : GZ} {z : GQ}
    (hclear : toRat (d*differentGenerator)*z = toRat a) (y : GZ) :
    goldenTraceChar z (d*y) = 1 := by
  have hD : toRat differentGenerator * (toRat d*z) = toRat a := by
    rw [← mul_assoc,mul_comm (toRat differentGenerator),← map_mul,hclear]
  have h := ((trace_phase_trivial_iff (toRat d*z)).mpr ⟨a,hD⟩) y
  change qPhase (goldenTracePair (toRat (d*y)*z)).1 = 1
  rw [map_mul,mul_comm (toRat d),mul_assoc]
  exact h


noncomputable def goldenQuotientChar {d a : GZ} {z : GQ}
    (hclear : toRat (d*differentGenerator)*z = toRat a) :
    AddChar (GZ ⧸ Ideal.span ({d} : Set GZ)) ℂ where
  toFun := Quotient.lift (goldenTraceChar z) (by
    intro x y hxy
    have hmem := (Submodule.quotientRel_def (Ideal.span ({d} : Set GZ))).mp hxy
    obtain ⟨k,hk⟩ := Ideal.mem_span_singleton.mp hmem
    have hxy' : x = y+d*k := by linear_combination hk
    rw [hxy', AddChar.map_add_eq_mul, goldenTraceChar_on_modulus hclear, mul_one])
  map_zero_eq_one' := (goldenTraceChar z).map_zero_eq_one
  map_add_eq_mul' := by
    intro x y
    refine Quotient.inductionOn₂' x y ?_
    intro u v
    exact (goldenTraceChar z).map_add_eq_mul u v


theorem goldenQuotientChar_trivial {d a : GZ} (hd : d ≠ 0) {z : GQ}
    (hclear : toRat (d*differentGenerator)*z = toRat a) :
    (∀ x, goldenQuotientChar hclear x = 1) ↔ d ∣ a := by
  rw [← modulus_trace_phase_kernel hd hclear]
  constructor
  · intro h x
    exact h (Ideal.Quotient.mk (Ideal.span ({d} : Set GZ)) x)
  · intro h x
    exact Quotient.inductionOn' x h


theorem goldenQuotientChar_isPrimitive {d : GZ} (hd : d ≠ 0) {z : GQ}
    (hclear : toRat (d*differentGenerator)*z = toRat (1 : GZ)) :
    (goldenQuotientChar hclear).IsPrimitive := by
  intro c hc hshift
  let D : Ideal GZ := Ideal.span ({d} : Set GZ)
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective (I := D) c
  have hza : toRat (d*differentGenerator)*(toRat a*z) = toRat a := by
    rw [mul_left_comm, hclear, map_one, mul_one]
  have ht (y : GZ) : goldenQuotientChar hza (Ideal.Quotient.mk D y) = 1 := by
    have hh := congrArg (fun f : AddChar (GZ ⧸ D) ℂ => f (Ideal.Quotient.mk D y)) hshift
    simp only [AddChar.mulShift_apply, AddChar.one_apply, ← map_mul] at hh
    change qPhase (goldenTracePair (toRat (a*y)*z)).1 = 1 at hh
    change qPhase (goldenTracePair (toRat y*(toRat a*z))).1 = 1
    simpa only [map_mul, mul_assoc, mul_left_comm] using hh
  have hdiv := (goldenQuotientChar_trivial hd hza).mp (fun y => Quotient.inductionOn' y ht)
  exact hc (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hdiv))


theorem golden_trace_character_orthogonality {d : GZ} (hd : d ≠ 0) {z : GQ}
    (hclear : toRat (d*differentGenerator)*z = toRat (1 : GZ))
    [Fintype (GZ ⧸ Ideal.span ({d} : Set GZ))]
    [DecidableEq (GZ ⧸ Ideal.span ({d} : Set GZ))]
    (x : GZ ⧸ Ideal.span ({d} : Set GZ)) :
    (∑ y, goldenQuotientChar hclear (y*x)) =
      if x = 0 then (Fintype.card (GZ ⧸ Ideal.span ({d} : Set GZ)) : ℂ) else 0 :=
  by simpa only [Nat.cast_ite, Nat.cast_zero] using
    AddChar.sum_mulShift x (goldenQuotientChar_isPrimitive hd hclear)

end Zsqrt3Chen.GoldenSieveBridge

end

section
namespace Zsqrt3Chen.GoldenMultiplicativeSieve

open HinzBridge GoldenGauss GoldenAdditiveSieve
open GoldenModulus (GMod GZ)
open GoldenSieveBridge (GQ goldenQuotientChar goldenQuotientChar_isPrimitive tracePoint)
open scoped Classical BigOperators


def goldenCoeff (n : GaussianInt) : GZ := ⟨n.re, n.im⟩

abbrev reduce (d : GZ) : GZ →+* GMod d := Ideal.Quotient.mk (Ideal.span ({d} : Set GZ))

noncomputable def unitRep {d : GZ} (u : (GMod d)ˣ) : GZ :=
  (Ideal.Quotient.mk_surjective (I := Ideal.span ({d} : Set GZ)) (u : GMod d)).choose

@[simp]
theorem reduce_unitRep {d : GZ} (u : (GMod d)ˣ) : reduce d (unitRep u) = (u : GMod d) :=
  (Ideal.Quotient.mk_surjective (I := Ideal.span ({d} : Set GZ)) (u : GMod d)).choose_spec

theorem coprime_unitRep {d : GZ} (u : (GMod d)ˣ) : IsCoprime d (unitRep u) := by
  have hzero : reduce d (1-unitRep u * unitRep u⁻¹) = 0 := by
    rw [map_sub,map_one,map_mul,reduce_unitRep,reduce_unitRep,Units.mul_inv,sub_self]
  obtain ⟨k,hk⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hzero)
  exact ⟨k,unitRep u⁻¹,by linear_combination -hk⟩

theorem div_diff_unitRep_iff {d : GZ} (u v : (GMod d)ˣ) :
    d ∣ unitRep u - unitRep v ↔ u = v := by
  constructor
  · intro h
    have hh : reduce d (unitRep u - unitRep v) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr h)
    rw [map_sub,reduce_unitRep,reduce_unitRep,sub_eq_zero] at hh
    exact Units.ext hh
  · rintro rfl
    simp

theorem inverseDifferentParameter_exists {d : GZ} (hd : d ≠ 0) :
    ∃ z : GQ, toRat (d*differentGenerator)*z = toRat (1 : GZ) := by
  have hD : QuadraticAlgebra.norm differentGenerator = -44 := by decide
  have hN : QuadraticAlgebra.norm (toRat (d*differentGenerator)) ≠ 0 := by
    rw [norm_toRat]
    exact_mod_cast (by rw [map_mul,hD]; exact mul_ne_zero (norm_ne_zero hd) (by decide) :
      QuadraticAlgebra.norm (d*differentGenerator) ≠ 0)
  obtain ⟨u,hu⟩ := QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr (isUnit_iff_ne_zero.mpr hN)
  exact ⟨(↑u⁻¹ : GQ),by rw [←hu, Units.mul_inv,map_one]⟩


theorem shifted_trace_poly {d : GZ} {z : GQ}
    (hz : toRat (d*differentGenerator)*z = toRat (1 : GZ)) (u : (GMod d)ˣ)
    (S : Finset GaussianInt) (b : GaussianInt → ℂ) :
    ∑ n ∈ S, b n * goldenQuotientChar hz ((u : GMod d)*reduce d (goldenCoeff n)) =
      gTrigPoly S b (tracePoint (toRat (unitRep u)*z)).1
        (tracePoint (toRat (unitRep u)*z)).2 := by
  apply Finset.sum_congr rfl
  intro n _
  congr 1
  rw [←reduce_unitRep u, ←map_mul]
  change Complex.exp (((goldenTracePair (toRat (unitRep u * goldenCoeff n)*z)).1 : ℂ) *
    (2*(Real.pi : ℂ)*Complex.I)) = _
  have hprod : toRat (unitRep u * goldenCoeff n)*z =
      toRat (goldenCoeff n)*(toRat (unitRep u)*z) := by rw [map_mul]; ring
  rw [hprod,GoldenSieveBridge.trace_pair_product]
  congr 1
  simp [tracePoint,toRat,goldenCoeff]
  simp only [← GaussianInt.intCast_re,← GaussianInt.intCast_im,Complex.ofReal_intCast]
  ring


theorem unitRep_separated {ι : Type*} (D : ι → GZ) (hd : ∀ i, D i ≠ 0)
    (hdis : ∀ i j, i ≠ j → ¬ Associated (D i) (D j))
    (x y : (i : ι) × (GMod (D i))ˣ) (hne : x ≠ y) :
    ¬ D x.1 * D y.1 ∣ D y.1*unitRep x.2 - D x.1*unitRep y.2 := by
  rcases x with ⟨i,u⟩
  rcases y with ⟨j,v⟩
  by_cases hij : i=j
  · subst j
    apply distinct_residues_with_same_denominator _ _ _ (hd i)
    intro hh
    have huv := (div_diff_unitRep_iff u v).mp hh
    exact hne (congrArg (Sigma.mk i) huv)
  · exact primitive_distinct_denominators _ _ _ _ (coprime_unitRep u) (coprime_unitRep v)
      (hdis i j hij)


theorem golden_multiplicative_large_sieve {ι : Type*} [Fintype ι] (D : ι → GZ)
    (hd : ∀ i, D i ≠ 0) (hdis : ∀ i j, i ≠ j → ¬ Associated (D i) (D j))
    (Q : ℚ) (hQ : 1 ≤ Q) (hN : ∀ i, |((QuadraticAlgebra.norm (D i) : ℤ) : ℚ)| ≤ Q)
    (J : ∀ i, Finset (MulChar (GMod (D i)) ℂ))
    (hJ : ∀ i, ∀ χ ∈ J i, PrimitiveOnCongruenceKernels χ)
    (M : ℕ) (hM : 1 ≤ M) (S : Finset GaussianInt) (hS : ∀ n ∈ S, gnorm n ≤ M)
    (b : GaussianInt → ℂ) :
    (∑ i, (((QuadraticAlgebra.norm (D i)).natAbs : ℝ) / (Nat.card (GMod (D i))ˣ : ℝ)) *
      ∑ χ ∈ J i, ‖∑ n ∈ S, b n * χ (reduce (D i) (goldenCoeff n))‖^2) ≤
      (36*((Q : ℝ)^2)+7000*(M : ℝ))*∑ n ∈ S, ‖b n‖^2 := by
  let : ∀ i, Fintype (GMod (D i)) := fun i => GoldenModulus.fintypeGMod (hd i)
  let : ∀ i, Fintype (MulChar (GMod (D i)) ℂ) := fun _ => Fintype.ofFinite _
  choose z hz using fun i => inverseDifferentParameter_exists (hd i)
  let F := (i : ι) × (GMod (D i))ˣ
  let freq (r : F) : GQ := toRat (unitRep r.2) * z r.1
  let val (r : F) : ℝ := ‖gTrigPoly S b (tracePoint (freq r)).1 (tracePoint (freq r)).2‖^2
  have hloc (i : ι) :
      (((QuadraticAlgebra.norm (D i)).natAbs : ℝ) / (Nat.card (GMod (D i))ˣ : ℝ)) *
        (∑ χ ∈ J i, ‖∑ n ∈ S, b n*χ (reduce (D i) (goldenCoeff n))‖^2) ≤
          ∑ u : (GMod (D i))ˣ, val ⟨i,u⟩ := by
    have hh := GoldenModulus.golden_modulus_gauss_bound S (fun n => reduce (D i) (goldenCoeff n))
      b (goldenQuotientChar (hz i)) (goldenQuotientChar_isPrimitive (hd i) (hz i))
        (J i) (hJ i)
    rw [Nat.card_eq_fintype_card]
    apply hh.trans_eq
    exact Finset.sum_congr rfl fun u _ => by rw [shifted_trace_poly]
  have hclear (r : F) : toRat (D r.1*differentGenerator)*freq r = toRat (unitRep r.2) := by
    dsimp [freq]
    rw [mul_left_comm,hz,map_one,mul_one]
  calc
    _ ≤ ∑ i, ∑ u : (GMod (D i))ˣ, val ⟨i,u⟩ := Finset.sum_le_sum (fun i _ => hloc i)
    _ = ∑ r : F, val r := (Fintype.sum_sigma val).symm
    _ ≤ _ := GoldenSieveBridge.golden_trace_additive_large_sieve Finset.univ Q hQ freq
      (fun r => D r.1) (fun r => unitRep r.2) (fun r _ => hd r.1)
      (fun r _ => hN r.1) (fun r _ => hclear r)
      (fun r _ s _ hne => unitRep_separated D hd hdis r s hne) M hM S hS b


def goldenCoords : GZ ≃ GaussianInt where
  toFun x := ⟨x.re,x.im⟩
  invFun := goldenCoeff
  left_inv _ := rfl
  right_inv _ := rfl

def coordRadiusSq (x : GZ) : ℕ := (x.re^2+x.im^2).natAbs

theorem golden_multiplicative_large_sieve_order {ι : Type*} [Fintype ι] (D : ι → GZ)
    (hd : ∀ i, D i ≠ 0) (hdis : ∀ i j, i ≠ j → ¬ Associated (D i) (D j))
    (Q : ℚ) (hQ : 1 ≤ Q) (hN : ∀ i, |((QuadraticAlgebra.norm (D i) : ℤ) : ℚ)| ≤ Q)
    (J : ∀ i, Finset (MulChar (GMod (D i)) ℂ))
    (hJ : ∀ i, ∀ χ ∈ J i, PrimitiveOnCongruenceKernels χ)
    (M : ℕ) (hM : 1 ≤ M) (S : Finset GZ) (hS : ∀ n ∈ S, coordRadiusSq n ≤ M)
    (b : GZ → ℂ) :
    (∑ i, (((QuadraticAlgebra.norm (D i)).natAbs : ℝ) / (Nat.card (GMod (D i))ˣ : ℝ)) *
      ∑ χ ∈ J i, ‖∑ n ∈ S, b n * χ (reduce (D i) n)‖^2) ≤
      (36*((Q : ℝ)^2)+7000*(M : ℝ))*∑ n ∈ S, ‖b n‖^2 := by
  have hh := golden_multiplicative_large_sieve D hd hdis Q hQ hN J hJ M hM
    (S.map goldenCoords.toEmbedding) (by
      intro x hx
      obtain ⟨n,hn,rfl⟩ := Finset.mem_map.mp hx
      exact hS n hn) (fun z => b (goldenCoeff z))
  have hcancel (n : GZ) : goldenCoeff (goldenCoords.toEmbedding n) = n := goldenCoords.left_inv n
  simpa only [Finset.sum_map,hcancel] using hh

theorem coordRadiusSq_le_embeddings {r s : ℝ} (htr : r+s=6) (hnm : r*s= -2) (n : GZ) :
    (coordRadiusSq n : ℝ) ≤ ((n.re : ℝ)+(n.im : ℝ)*r)^2+((n.re : ℝ)+(n.im : ℝ)*s)^2 := by
  have hnat : ((coordRadiusSq n : ℕ) : ℤ) = n.re^2+n.im^2 := by
    rw [coordRadiusSq,Int.natCast_natAbs,abs_of_nonneg]; positivity
  have hreal : (coordRadiusSq n : ℝ) = (n.re : ℝ)^2+(n.im : ℝ)^2 := by exact_mod_cast hnat
  have hsq : r^2+s^2=40 := by linear_combination (r+s+6)*htr - 2*hnm
  rw [hreal]
  have heq : ((n.re : ℝ)+(n.im : ℝ)*r)^2+((n.re : ℝ)+(n.im : ℝ)*s)^2 =
      2*(n.re : ℝ)^2+12*(n.re : ℝ)*(n.im : ℝ)+40*(n.im : ℝ)^2 := by
    linear_combination 2*(n.re : ℝ)*(n.im : ℝ)*htr + (n.im : ℝ)^2*hsq
  rw [heq]
  nlinarith [sq_nonneg ((n.re : ℝ)+6*(n.im : ℝ)),sq_nonneg (n.im : ℝ)]

theorem coordRadiusSq_le_embedding_box {r s X Y : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    (n : GZ) (hx : |(n.re : ℝ)+(n.im : ℝ)*r| ≤ X)
    (hy : |(n.re : ℝ)+(n.im : ℝ)*s| ≤ Y) : coordRadiusSq n ≤ ⌈X^2+Y^2⌉₊ := by
  have hX := (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans hx)).mpr hx
  have hY := (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans hy)).mpr hy
  simp only [sq_abs] at hX hY
  exact_mod_cast ((coordRadiusSq_le_embeddings htr hnm n).trans (add_le_add hX hY)).trans
    (Nat.le_ceil (X^2+Y^2))


noncomputable def evalRoot (r : ℝ) (hr : r*r=2+6*r) : GZ →* ℝ where
  toFun n := (n.re : ℝ)+(n.im : ℝ)*r
  map_one' := by simp [QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]
  map_mul' x y := by
    simp only [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,Int.cast_add,Int.cast_mul,Int.cast_ofNat]
    linear_combination -((x.im : ℝ)*(y.im : ℝ))*hr

private def balanceUnit : GZˣ :=
  ⟨⟨1,3⟩,⟨19,-3⟩,by decide,by decide⟩

private theorem eval_unit_zpow (r : ℝ) (hr : r*r=2+6*r) (u : GZˣ) (k : ℤ) :
    evalRoot r hr ((u^k : GZˣ) : GZ) = (evalRoot r hr u)^k := by
  let f := Units.map (evalRoot r hr)
  change ((f (u^k) : ℝˣ) : ℝ) = ((f u : ℝˣ) : ℝ)^k
  rw [map_zpow,Units.val_zpow_eq_zpow_val]


theorem balance_entire_box {r s X Y : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    (hr1 : 3<r) (hX : 0<X) (hY : 0<Y) :
    ∃ u : GZˣ, ∀ n : GZ, |(n.re : ℝ)+(n.im : ℝ)*r| ≤ X →
      |(n.re : ℝ)+(n.im : ℝ)*s| ≤ Y → coordRadiusSq ((u : GZ)*n) ≤ ⌈50*X*Y⌉₊ := by
  have hr : r*r=2+6*r := by linear_combination r*htr - hnm
  have hs : s*s=2+6*s := by linear_combination s*htr - hnm
  have hr2 : r < 19/3 := by
    by_contra! h
    nlinarith
  let K := 1+3*r
  have hK : 1 < K := by dsimp [K]; linarith
  have hK0 := zero_lt_one.trans hK
  have hK4 : K ≤ 20 := by dsimp [K]; linarith
  have hsinv : 1+3*s = K⁻¹ := by
    apply (mul_left_cancel₀ hK0.ne')
    rw [mul_inv_cancel₀ hK0.ne']
    dsimp [K]
    linear_combination 3*htr + 9*hnm
  let T := Real.sqrt (X*Y)
  have hT : 0<T := Real.sqrt_pos.mpr (mul_pos hX hY)
  have hT2 : T^2=X*Y := Real.sq_sqrt (mul_pos hX hY).le
  obtain ⟨k,hlo,hhi⟩ := exists_mem_Ico_zpow (div_pos (show 0<5*T by positivity) hX) hK
  let A := K^k * X
  have hA0 : 0<A := mul_pos (zpow_pos hK0 _) hX
  have hA : A ≤ 5*T := (le_div_iff₀ hX).mp hlo
  have hA' : 5*T < K*A := by
    have hh := (div_lt_iff₀ hX).mp hhi
    rw [zpow_add_one₀ hK0.ne'] at hh
    dsimp [A]; simpa only [mul_assoc,mul_comm,mul_left_comm] using hh
  let B := (K^k)⁻¹ * Y
  have hB0 : 0<B := mul_pos (inv_pos.mpr (zpow_pos hK0 _)) hY
  have hAB : A*B = T^2 := by
    dsimp [A,B]; rw [hT2]; field_simp
  have hB : B ≤ 5*T := by
    apply (mul_le_mul_iff_right₀ hA0).mp
    rw [hAB]
    have hh := mul_lt_mul_of_pos_right hA' hT
    have h4 := mul_le_mul_of_nonneg_right hK4 (mul_pos hA0 hT).le
    linarith only [hh,h4,mul_pos hA0 hT]
  refine ⟨balanceUnit^k,fun n hx hy => ?_⟩
  have heu : evalRoot r hr ((balanceUnit^k : GZˣ) : GZ) = K^k := by
    rw [eval_unit_zpow,show evalRoot r hr balanceUnit = K by simp [evalRoot,balanceUnit,K]]
  have hev : |evalRoot s hs ((balanceUnit^k : GZˣ) : GZ)| = (K^k)⁻¹ := by
    rw [eval_unit_zpow,show evalRoot s hs balanceUnit = K⁻¹ by
      simpa [evalRoot,balanceUnit] using hsinv, inv_zpow,abs_of_pos (inv_pos.mpr (zpow_pos hK0 k))]
  have hx' : |evalRoot r hr (((balanceUnit^k : GZˣ) : GZ)*n)| ≤ A := by
    rw [map_mul,heu,abs_mul,abs_of_pos (zpow_pos hK0 _)]
    exact mul_le_mul_of_nonneg_left hx (zpow_pos hK0 k).le
  have hy' : |evalRoot s hs (((balanceUnit^k : GZˣ) : GZ)*n)| ≤ B := by
    rw [map_mul,abs_mul,hev]
    exact mul_le_mul_of_nonneg_left hy (inv_pos.mpr (zpow_pos hK0 k)).le
  apply (coordRadiusSq_le_embedding_box htr hnm _ (hx'.trans hA) (hy'.trans hB)).trans
  apply Nat.ceil_mono
  nlinarith only [hT2,sq_nonneg T]


theorem sum_unit_twist_norm {d : GZ} (hd : d ≠ 0) (u : GZˣ)
    (χ : MulChar (GMod d) ℂ) (S : Finset GZ) (b : GZ → ℂ) :
    ‖∑ n ∈ S.map u.mulLeft.toEmbedding, b (u.mulLeft.symm n) * χ (reduce d n)‖ =
      ‖∑ n ∈ S, b n * χ (reduce d n)‖ := by
  let : Fintype (GMod d) := GoldenModulus.fintypeGMod hd
  have hn : ‖χ (reduce d (u : GZ))‖ = 1 := by
    let v : (GMod d)ˣ := Units.map (reduce d).toMonoidHom u
    have hh := Complex.norm_eq_one_of_mem_rootsOfUnity (χ.apply_mem_rootsOfUnity v)
    rw [MulChar.coe_equivToUnitHom] at hh
    exact hh
  rw [Finset.sum_map]
  simp only [Equiv.toEmbedding_apply,Equiv.symm_apply_apply]
  simp only [Units.mulLeft_apply,map_mul]
  have hx : (∑ n ∈ S, b n * (χ (reduce d (u : GZ)) * χ (reduce d n))) =
      χ (reduce d (u : GZ)) * ∑ n ∈ S, b n * χ (reduce d n) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ => by ring
  rw [hx,norm_mul,hn,one_mul]


theorem golden_large_sieve_after_scaling {ι : Type*} [Fintype ι] (D : ι → GZ)
    (hd : ∀ i, D i ≠ 0) (hdis : ∀ i j, i ≠ j → ¬ Associated (D i) (D j))
    (Q : ℚ) (hQ : 1 ≤ Q) (hN : ∀ i, |((QuadraticAlgebra.norm (D i) : ℤ) : ℚ)| ≤ Q)
    (J : ∀ i, Finset (MulChar (GMod (D i)) ℂ))
    (hJ : ∀ i, ∀ χ ∈ J i, PrimitiveOnCongruenceKernels χ)
    (M : ℕ) (hM : 1 ≤ M) (u : GZˣ) (S : Finset GZ)
    (hS : ∀ n ∈ S, coordRadiusSq ((u : GZ)*n) ≤ M) (b : GZ → ℂ) :
    (∑ i, (((QuadraticAlgebra.norm (D i)).natAbs : ℝ) / (Nat.card (GMod (D i))ˣ : ℝ)) *
      ∑ χ ∈ J i, ‖∑ n ∈ S, b n * χ (reduce (D i) n)‖^2) ≤
      (36*((Q : ℝ)^2)+7000*(M : ℝ))*∑ n ∈ S, ‖b n‖^2 := by
  have hh := golden_multiplicative_large_sieve_order D hd hdis Q hQ hN J hJ M hM
    (S.map u.mulLeft.toEmbedding) (by
      intro x hx
      obtain ⟨n,hn,rfl⟩ := Finset.mem_map.mp hx
      exact hS n hn) (fun x => b (u.mulLeft.symm x))
  simp_rw [sum_unit_twist_norm (hd _) u] at hh
  simpa only [Finset.sum_map,Equiv.toEmbedding_apply,Equiv.symm_apply_apply] using hh


theorem golden_large_sieve_box_area {ι : Type*} [Fintype ι] (D : ι → GZ)
    (hd : ∀ i, D i ≠ 0) (hdis : ∀ i j, i ≠ j → ¬ Associated (D i) (D j))
    (Q : ℚ) (hQ : 1 ≤ Q) (hN : ∀ i, |((QuadraticAlgebra.norm (D i) : ℤ) : ℚ)| ≤ Q)
    (J : ∀ i, Finset (MulChar (GMod (D i)) ℂ))
    (hJ : ∀ i, ∀ χ ∈ J i, PrimitiveOnCongruenceKernels χ)
    {r s X Y : ℝ} (htr : r+s=6) (hnm : r*s= -2) (hr1 : 3<r) (hX : 0<X) (hY : 0<Y)
    (S : Finset GZ) (hS : ∀ n ∈ S, |(n.re : ℝ)+(n.im : ℝ)*r| ≤ X ∧
      |(n.re : ℝ)+(n.im : ℝ)*s| ≤ Y) (b : GZ → ℂ) :
    (∑ i, (((QuadraticAlgebra.norm (D i)).natAbs : ℝ) / (Nat.card (GMod (D i))ˣ : ℝ)) *
      ∑ χ ∈ J i, ‖∑ n ∈ S, b n * χ (reduce (D i) n)‖^2) ≤
      (36*((Q : ℝ)^2)+7000*(max 1 ⌈50*X*Y⌉₊ : ℕ))*∑ n ∈ S, ‖b n‖^2 := by
  obtain ⟨u,hu⟩ := balance_entire_box htr hnm hr1 hX hY
  exact golden_large_sieve_after_scaling D hd hdis Q hQ hN J hJ _ (le_max_left _ _) u S
    (fun n hn => (hu n (hS n hn).1 (hS n hn).2).trans (le_max_right _ _)) b


theorem norm_reduced_char_le_one {d : GZ} (hd : d ≠ 0) (χ : MulChar (GMod d) ℂ)
    (t : GZ) : ‖χ (reduce d t)‖ ≤ 1 := by
  let : Fintype (GMod d) := GoldenModulus.fintypeGMod hd
  by_cases h : IsUnit (reduce d t)
  · obtain ⟨v,hv⟩ := h
    have hh := Complex.norm_eq_one_of_mem_rootsOfUnity (χ.apply_mem_rootsOfUnity v)
    rw [MulChar.coe_equivToUnitHom,hv] at hh
    exact hh.le
  · simp [MulChar.map_nonunit χ h]


theorem golden_large_sieve_box_multiples {ι : Type*} [Fintype ι] (D : ι → GZ)
    (hd : ∀ i, D i ≠ 0) (hdis : ∀ i j, i ≠ j → ¬ Associated (D i) (D j))
    (Q : ℚ) (hQ : 1 ≤ Q) (hN : ∀ i, |((QuadraticAlgebra.norm (D i) : ℤ) : ℚ)| ≤ Q)
    (J : ∀ i, Finset (MulChar (GMod (D i)) ℂ))
    (hJ : ∀ i, ∀ χ ∈ J i, PrimitiveOnCongruenceKernels χ)
    {r s X Y : ℝ} (htr : r+s=6) (hnm : r*s= -2) (hr1 : 3<r) (hX : 0<X) (hY : 0<Y)
    (t : GZ) (ht : t ≠ 0) (S : Finset GZ) (hdiv : ∀ n ∈ S, t ∣ n)
    (hS : ∀ n ∈ S, |(n.re : ℝ)+(n.im : ℝ)*r| ≤ X ∧
      |(n.re : ℝ)+(n.im : ℝ)*s| ≤ Y) (b : GZ → ℂ) :
    (∑ i, (((QuadraticAlgebra.norm (D i)).natAbs : ℝ) / (Nat.card (GMod (D i))ˣ : ℝ)) *
      ∑ χ ∈ J i, ‖∑ n ∈ S, b n * χ (reduce (D i) n)‖^2) ≤
      (36*((Q : ℝ)^2)+7000*(max 1 ⌈50*X*Y/(QuadraticAlgebra.norm t).natAbs⌉₊ : ℕ))*
        ∑ n ∈ S, ‖b n‖^2 := by
  let : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
  let e : GZ ↪ GZ := ⟨(t*·), fun _ _ hh => mul_left_cancel₀ ht hh⟩
  let T := S.preimage e e.injective.injOn
  have hmap : T.map e = S := by
    ext n
    constructor
    · intro h
      obtain ⟨m,hm,rfl⟩ := Finset.mem_map.mp h
      exact Finset.mem_preimage.mp hm
    · intro h
      obtain ⟨m,hm⟩ := hdiv n h
      subst n; exact Finset.mem_map.mpr ⟨m,Finset.mem_preimage.mpr h,rfl⟩
  have hsum {A : Type} [AddCommMonoid A] (f : GZ → A) :
      ∑ n ∈ S, f n = ∑ n ∈ T, f (t*n) := by
    calc _ = ∑ n ∈ T.map e, f n := congrArg (fun U : Finset GZ => ∑ n ∈ U, f n) hmap.symm
         _ = _ := Finset.sum_map T e f
  have hr : r*r=2+6*r := by linear_combination r*htr - hnm
  have hs : s*s=2+6*s := by linear_combination s*htr - hnm
  let R := evalRoot r hr
  let W := evalRoot s hs
  have heq : ((QuadraticAlgebra.norm t : ℤ) : ℝ) = R t * W t := by
    simp only [R,W,evalRoot,MonoidHom.coe_mk,OneHom.coe_mk,QuadraticAlgebra.norm_def,
      Int.cast_ofNat,Int.cast_mul,Int.cast_add,Int.cast_sub]
    linear_combination -((t.re : ℝ)*(t.im : ℝ))*htr - (t.im : ℝ)^2*hnm
  have hp : R t * W t ≠ 0 := heq ▸ (by exact_mod_cast HinzBridge.norm_ne_zero ht)
  have hR := abs_pos.mpr (left_ne_zero_of_mul hp)
  have hW := abs_pos.mpr (right_ne_zero_of_mul hp)
  have hT (n : GZ) (hn : n ∈ T) :
      |R n| ≤ X/|R t| ∧ |W n| ≤ Y/|W t| := by
    have hh := hS (t*n) (Finset.mem_preimage.mp hn)
    change |R (t*n)| ≤ X ∧ |W (t*n)| ≤ Y at hh
    rw [map_mul,map_mul,abs_mul,abs_mul] at hh
    exact ⟨(le_div_iff₀ hR).mpr (by simpa only [mul_comm |R n| |R t|] using hh.1),
      (le_div_iff₀ hW).mpr (by simpa only [mul_comm |W n| |W t|] using hh.2)⟩
  have hh := golden_large_sieve_box_area D hd hdis Q hQ hN J hJ htr hnm hr1
    (div_pos hX hR) (div_pos hY hW) T hT (fun m => b (t*m))
  have hscaled : 50*(X/|R t|)*(Y/|W t|) = 50*X*Y/(QuadraticAlgebra.norm t).natAbs := by
    rw [Nat.cast_natAbs,Int.cast_abs,heq,abs_mul]; ring
  rw [hscaled] at hh
  suffices hleft : (∑ i, (((QuadraticAlgebra.norm (D i)).natAbs : ℝ) / (Nat.card (GMod (D i))ˣ : ℝ)) *
      ∑ χ ∈ J i, ‖∑ n ∈ S, b n*χ (reduce (D i) n)‖^2) ≤ (∑ i, (((QuadraticAlgebra.norm (D i)).natAbs : ℝ) / (Nat.card (GMod (D i))ˣ : ℝ)) *
      ∑ χ ∈ J i, ‖∑ m ∈ T, b (t*m) * χ (reduce (D i) m)‖^2) by
    rw [hsum (fun n => ‖b n‖^2)]; exact hleft.trans hh
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro χ _
  rw [hsum (fun n => b n * χ (reduce (D i) n))]
  have hfact : (∑ m ∈ T, b (t*m)*χ (reduce (D i) (t*m))) =
      χ (reduce (D i) t) * ∑ m ∈ T, b (t*m)*χ (reduce (D i) m) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ => by rw [map_mul,map_mul]; ring
  rw [hfact,norm_mul]
  exact (sq_le_sq₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)).mpr
    (mul_le_of_le_one_left (norm_nonneg _) (norm_reduced_char_le_one (hd i) χ t))


theorem golden_large_sieve_box_ideal {ι : Type*} [Fintype ι] (D : ι → GZ)
    (hd : ∀ i, D i ≠ 0) (hdis : ∀ i j, i ≠ j → ¬ Associated (D i) (D j))
    (Q : ℚ) (hQ : 1 ≤ Q) (hN : ∀ i, |((QuadraticAlgebra.norm (D i) : ℤ) : ℚ)| ≤ Q)
    (J : ∀ i, Finset (MulChar (GMod (D i)) ℂ))
    (hJ : ∀ i, ∀ χ ∈ J i, PrimitiveOnCongruenceKernels χ)
    {r s X Y : ℝ} (htr : r+s=6) (hnm : r*s= -2) (hr1 : 3<r) (hX : 0<X) (hY : 0<Y)
    (A : Ideal GZ) (hA : A ≠ ⊥) (S : Finset GZ) (hmem : ∀ n ∈ S, n ∈ A)
    (hS : ∀ n ∈ S, |(n.re : ℝ)+(n.im : ℝ)*r| ≤ X ∧
      |(n.re : ℝ)+(n.im : ℝ)*s| ≤ Y) (b : GZ → ℂ) :
    (∑ i, (((QuadraticAlgebra.norm (D i)).natAbs : ℝ) / (Nat.card (GMod (D i))ˣ : ℝ)) *
      ∑ χ ∈ J i, ‖∑ n ∈ S, b n * χ (reduce (D i) n)‖^2) ≤
      (36*((Q : ℝ)^2)+7000*(max 1 ⌈50*X*Y/Nat.card (GZ ⧸ A)⌉₊ : ℕ))*
        ∑ n ∈ S, ‖b n‖^2 := by
  let : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
  obtain ⟨t,ht⟩ := (inferInstance : A.IsPrincipal).principal
  change A = Ideal.span ({t} : Set GZ) at ht
  have htz : t ≠ 0 := by rintro rfl; exact hA (ht.trans Ideal.span_singleton_zero)
  have hdiv (n) (hn : n ∈ S) : t ∣ n :=
    Ideal.mem_span_singleton.mp (ht ▸ hmem n hn)
  have hcard : Nat.card (GZ ⧸ A) = (QuadraticAlgebra.norm t).natAbs := by
    rw [ht]; exact GoldenModulus.golden_quotient_card t
  rw [hcard]
  exact golden_large_sieve_box_multiples D hd hdis Q hQ hN J hJ htr hnm hr1 hX hY t htz
    S hdiv hS b


end Zsqrt3Chen.GoldenMultiplicativeSieve

end
