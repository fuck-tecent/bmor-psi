import Mathlib
import Conjectures.Goldbach.AntParamBanerjeeRahamanZneg2Chen.Zneg2Arithmetic
import Conjectures.Goldbach.AntParamBanerjeeRahamanZneg2Chen.Zneg2Characters

namespace Zneg2Chen

noncomputable section

open Finset Filter Topology MeasureTheory
open scoped BigOperators Classical

/-! ### Part 1: 1D and 2D Gallagher-Sobolev inequalities -/

/-- Elementary Cauchy-Schwarz for continuous real functions on a compact interval. -/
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

/-- 1D Gallagher-Sobolev L2 inequality:
    ‖f(x0)‖^2 ≤ (2 / η) ∫_{x0-η/2}^{x0+η/2} ‖f‖^2 + 2 η ∫_{x0-η/2}^{x0+η/2} ‖f'‖^2. -/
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

/-- Continuity of parameter-dependent interval integrals for continuous functions on R x R. -/
lemma continuous_intervalIntegral_of_continuous {G : ℝ → ℝ → ℝ}
    (hG : Continuous (Function.uncurry G)) (c d : ℝ) :
    Continuous (fun x => ∫ y in c..d, G x y) := by
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ c d
  simpa [Function.uncurry] using hG

/-- 2D Gallagher-Sobolev L2 inequality obtained by applying the 1D inequality in x then y. -/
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

/-! ### Part 2: Disjoint periodic square packing on the 2-torus -/

/-- Image of [a, a + η) mod Z inside [0, 1). -/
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

/-- Sum of integrals of a nonneg Z^2-periodic function over η-separated η x η squares
    is at most its integral over the unit square [0, 1]^2. -/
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

/-! ### Part 3: 2D trigonometric polynomials and exact Parseval identity -/

/-- 2D exponential polynomial matching gAddChar:
    ∑_{n ∈ s} c(n) exp(2 pi i (n.re * x - n.im * y)). -/
def gTrigPoly (s : Finset ZInt) (c : ZInt → ℂ) (x y : ℝ) : ℂ :=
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

lemma gTrigPoly_continuous (s : Finset ZInt) (c : ZInt → ℂ) :
    Continuous (Function.uncurry (gTrigPoly s c)) := by
  unfold Function.uncurry gTrigPoly
  refine continuous_sum_finset s _ fun n _ => continuous_const.mul ?_
  refine Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp ?_))
  exact (continuous_const.mul continuous_fst).sub (continuous_const.mul continuous_snd)

lemma gTrigPoly_periodic (s : Finset ZInt) (c : ZInt → ℂ) (x y : ℝ) (m k : ℤ) :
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

lemma gTrigPoly_hasDerivAt_x (s : Finset ZInt) (c : ZInt → ℂ) (x y : ℝ) :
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

lemma gTrigPoly_hasDerivAt_y (s : Finset ZInt) (c : ZInt → ℂ) (x y : ℝ) :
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

/-- Exact 2D Parseval identity for gTrigPoly over [0, 1]^2. -/
lemma parseval_2d_trigPoly (s : Finset ZInt) (c : ZInt → ℂ) :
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

/-! ### Part 4: 2D Additive Large Sieve and Huxley's Multiplicative Large Sieve in Z[i] -/

/-- 2D Additive Large Sieve for δ-separated points in R^2 / Z^2 and frequencies of norm <= M. -/
lemma additive_large_sieve_2d {ι : Type*} (I : Finset ι) (pts : ι → ℝ × ℝ)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hsep : ∀ r1 ∈ I, ∀ r2 ∈ I, r1 ≠ r2 → ∀ m1 m2 : ℤ,
      δ ≤ max |(pts r1).1 - (pts r2).1 - (m1 : ℝ)| |(pts r1).2 - (pts r2).2 - (m2 : ℝ)|)
    (M : ℕ) (hM : 1 ≤ M) (s : Finset ZInt) (hs : ∀ n ∈ s, gnorm n ≤ M)
    (b : ZInt → ℂ) :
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
  let bx : ZInt → ℂ := fun n => (2 * Real.pi * Complex.I * (n.re : ℂ)) * b n
  let by_ : ZInt → ℂ := fun n => (-(2 * Real.pi * Complex.I * (n.im : ℂ))) * b n
  let bxy : ZInt → ℂ := fun n =>
    (-(2 * Real.pi * Complex.I * (n.im : ℂ))) * ((2 * Real.pi * Complex.I * (n.re : ℂ)) * b n)
  let F := gTrigPoly s b
  let Fx := gTrigPoly s bx
  let Fy := gTrigPoly s by_
  let Fxy := gTrigPoly s bxy
  -- Apply 2D Sobolev to each point r in I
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
  -- Pack each of the 4 square sums into [0, 1]^2 and apply 2D Parseval
  have hpack : ∀ c : ZInt → ℂ,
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

/-- Sum of squared character sums over all primitive characters mod d (0 if d = 0). -/
def gPrimCharSum (d : ZInt) (s : Finset ZInt) (b : ZInt → ℂ) : ℝ :=
  if hd : d = 0 then 0
  else
    letI : Fintype (GaussianChar d) := fintypeGaussianChar hd
    ∑ χ ∈ (Finset.univ : Finset (GaussianChar d)).filter gIsPrimitive,
      ‖∑ n ∈ s, b n * gCharEval χ n‖ ^ 2

/-- Canonical Fintype on Units (GMod d) for nonzero d. -/
def fintypeGModUnits {d : ZInt} (hd : d ≠ 0) : Fintype (Units (GMod d)) := by
  haveI : Finite (GMod d) := finite_gMod hd
  exact Fintype.ofFinite _

/-- Canonical lift of each unit residue class in GMod d to a Gaussian integer representative. -/
def gUnitReps (d : ZInt) : Finset ZInt :=
  if hd : d = 0 then ∅
  else
    (@Finset.univ (Units (GMod d)) (fintypeGModUnits hd)).image
      (fun u : Units (GMod d) => Classical.choose (gModMk_surjective d u.val))

lemma isCoprime_of_mem_gUnitReps {d r : ZInt} (hr : r ∈ gUnitReps d) :
    IsCoprime r d := by
  unfold gUnitReps at hr
  split_ifs at hr with hd
  · exact absurd hr (notMem_empty _)
  · rcases mem_image.1 hr with ⟨u, _, rfl⟩
    rw [← isUnit_gModMk_iff, Classical.choose_spec (gModMk_surjective d u.val)]
    exact u.isUnit

lemma gUnitReps_inj {d r1 r2 : ZInt} (h1 : r1 ∈ gUnitReps d) (h2 : r2 ∈ gUnitReps d)
    (hmod : gModMk d r1 = gModMk d r2) : r1 = r2 := by
  unfold gUnitReps at h1 h2
  split_ifs at h1 h2 with hd
  · exact absurd h1 (notMem_empty _)
  · rcases mem_image.1 h1 with ⟨u1, _, rfl⟩
    rcases mem_image.1 h2 with ⟨u2, _, rfl⟩
    rw [Classical.choose_spec (gModMk_surjective d u1.val),
      Classical.choose_spec (gModMk_surjective d u2.val)] at hmod
    have hu : u1 = u2 := Units.ext hmod
    subst hu
    rfl

lemma gPrimCharSum_le_gUnitReps {d : ZInt} (hd : d ≠ 0)
    (s : Finset ZInt) (b : ZInt → ℂ) :
    ((gnorm d : ℝ) / (gPhi d : ℝ)) * gPrimCharSum d s b ≤
      ∑ r ∈ gUnitReps d, ‖∑ n ∈ s, b n * gAddChar d (gModMk d r * gModMk d n)‖ ^ 2 := by
  unfold gPrimCharSum gUnitReps
  rw [dite_eq_right hd, dite_eq_right hd]
  have hconv := @sum_primitive_norm_sq_le_additive d hd (fintypeGMod hd) (fintypeGaussianChar hd) s b
  refine hconv.trans (le_of_eq ?_)
  have himg :
      ∑ r ∈ (@Finset.univ (Units (GMod d)) (fintypeGModUnits hd)).image
          (fun u : Units (GMod d) => Classical.choose (gModMk_surjective d u.val)),
        ‖∑ n ∈ s, b n * gAddChar d (gModMk d r * gModMk d n)‖ ^ 2 =
      ∑ u ∈ @Finset.univ (Units (GMod d)) (fintypeGModUnits hd),
        ‖∑ n ∈ s, b n * gAddChar d (u.val * gModMk d n)‖ ^ 2 := by
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun u _ => ?_
      rw [Classical.choose_spec (gModMk_surjective d u.val)]
    · intro u1 _ u2 _ heq
      dsimp only at heq
      have h1 := Classical.choose_spec (gModMk_surjective d u1.val)
      have h2 := Classical.choose_spec (gModMk_surjective d u2.val)
      exact Units.ext (by rw [← h1, ← h2, heq])
  rw [himg]
  let : Fintype (GMod d) := fintypeGMod hd
  symm
  refine Finset.sum_nbij (fun u : Units (GMod d) => u.val) ?_ ?_ ?_ ?_
  · intro u _
    exact Finset.mem_filter.2 ⟨@Finset.mem_univ _ (fintypeGMod hd) u.val, u.isUnit⟩
  · intro u1 _ u2 _ h; exact Units.ext h
  · intro a ha
    rw [Finset.mem_coe, Finset.mem_filter] at ha
    exact ⟨ha.2.unit, Finset.mem_coe.2 (@Finset.mem_univ _ (fintypeGModUnits hd) _), ha.2.unit_spec⟩
  · intro _ _; rfl

/-- Huxley's 2D Multiplicative Large Sieve in Z[i]:
    ∑_{N(d) ≤ L} (N(d) / φ(d)) ∑^*_{χ mod d} |∑_{n ∈ s} b(n) χ(n)|^2 ≤ 7000 (L^2 + M) ∑_{n ∈ s} |b(n)|^2. -/
theorem gaussian_large_sieve (L M : ℕ) (hL : 1 ≤ L) (hM : 1 ≤ M)
    (s : Finset ZInt) (hs : ∀ n ∈ s, gnorm n ≤ M) (b : ZInt → ℂ) :
    ∑ d ∈ gPrimaryBall L, ((gnorm d : ℝ) / (gPhi d : ℝ)) * gPrimCharSum d s b ≤
      7000 * ((L : ℝ) ^ 2 + (M : ℝ)) * ∑ n ∈ s, ‖b n‖ ^ 2 := by
  let Pairs : Finset (ZInt × ZInt) :=
    (gPrimaryBall L).biUnion (fun d => (gUnitReps d).image (fun r => (d, r)))
  let pts : ZInt × ZInt → ℝ × ℝ := fun p =>
    ((toC p.2 / toC p.1).im / Real.sqrt 2, -(toC p.2 / toC p.1).re)
  have htrig_eq : ∀ (d r : ZInt),
      gTrigPoly s b (pts (d, r)).1 (pts (d, r)).2 =
      ∑ n ∈ s, b n * gAddChar d (gModMk d r * gModMk d n) := by
    intro d r
    unfold gTrigPoly
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← map_mul, gAddChar_mk, gE]
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
    have him : (toC (r * n) / toC d).im / Real.sqrt 2 =
        (n.re : ℝ) * (pts (d, r)).1 - (n.im : ℝ) * (pts (d, r)).2 := by
      have hmul : toC (r * n) / toC d = (toC r / toC d) * toC n := by
        rw [map_mul]; ring
      rw [hmul, Complex.mul_im, toC_re, toC_im]
      dsimp only [pts]
      field_simp [hs2]
      ring
    rw [him]
  have hstep1 :
      ∑ d ∈ gPrimaryBall L, ((gnorm d : ℝ) / (gPhi d : ℝ)) * gPrimCharSum d s b ≤
      ∑ p ∈ Pairs, ‖gTrigPoly s b (pts p).1 (pts p).2‖ ^ 2 := by
    have hdisj : Set.PairwiseDisjoint (gPrimaryBall L : Set ZInt)
        (fun d => (gUnitReps d).image (fun r => (d, r))) := by
      intro d1 _ d2 _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp1 hp2
      rcases mem_image.1 hp1 with ⟨_, _, rfl⟩
      rcases mem_image.1 hp2 with ⟨_, _, h2⟩
      exact hne (congrArg Prod.fst h2).symm
    rw [Finset.sum_biUnion hdisj]
    refine Finset.sum_le_sum fun d hd => ?_
    have hd0 : d ≠ 0 := isPrimary_ne_zero (mem_gPrimaryBall.1 hd).1
    rw [Finset.sum_image (fun r1 _ r2 _ h => congrArg Prod.snd h)]
    have hrew : ∑ r ∈ gUnitReps d, ‖gTrigPoly s b (pts (d, r)).1 (pts (d, r)).2‖ ^ 2 =
        ∑ r ∈ gUnitReps d, ‖∑ n ∈ s, b n * gAddChar d (gModMk d r * gModMk d n)‖ ^ 2 :=
      Finset.sum_congr rfl fun r _ => by rw [htrig_eq]
    rw [hrew]
    exact gPrimCharSum_le_gUnitReps hd0 s b
  let δ : ℝ := 1 / (4 * (L : ℝ))
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 2 := by
    have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    dsimp only [δ]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hsep : ∀ p1 ∈ Pairs, ∀ p2 ∈ Pairs, p1 ≠ p2 → ∀ m1 m2 : ℤ,
      δ ≤ max |(pts p1).1 - (pts p2).1 - (m1 : ℝ)| |(pts p1).2 - (pts p2).2 - (m2 : ℝ)| := by
    intro p1 hp1 p2 hp2 hne m1 m2
    rcases mem_biUnion.1 hp1 with ⟨d1, hd1, hp1'⟩
    rcases mem_image.1 hp1' with ⟨r1, hr1, rfl⟩
    rcases mem_biUnion.1 hp2 with ⟨d2, hd2, hp2'⟩
    rcases mem_image.1 hp2' with ⟨r2, hr2, rfl⟩
    have hd1_prim := (mem_gPrimaryBall.1 hd1).1
    have hd1_le := (mem_gPrimaryBall.1 hd1).2
    have hd2_prim := (mem_gPrimaryBall.1 hd2).1
    have hd2_le := (mem_gPrimaryBall.1 hd2).2
    have hd1_ne : d1 ≠ 0 := isPrimary_ne_zero hd1_prim
    have hd2_ne : d2 ≠ 0 := isPrimary_ne_zero hd2_prim
    have hr1_cop : IsCoprime r1 d1 := isCoprime_of_mem_gUnitReps hr1
    have hr2_cop : IsCoprime r2 d2 := isCoprime_of_mem_gUnitReps hr2
    let m : ZInt := ⟨-m2, m1⟩
    let num : ZInt := r1 * d2 - r2 * d1 - m * d1 * d2
    have hnum_ne : num ≠ 0 := by
      intro h0
      have hsub : r1 * d2 - r2 * d1 = m * d1 * d2 := by linear_combination h0
      have hd1_dvd_d2 : d1 ∣ d2 := by
        have h1 : d1 ∣ r1 * d2 := ⟨r2 + m * d2, by linear_combination hsub⟩
        exact hr1_cop.symm.dvd_of_dvd_mul_left h1
      have hd2_dvd_d1 : d2 ∣ d1 := by
        have h1 : d2 ∣ r2 * d1 := ⟨r1 - m * d1, by linear_combination -hsub⟩
        exact hr2_cop.symm.dvd_of_dvd_mul_left h1
      have hd_eq : d1 = d2 := primary_unique hd1_prim hd2_prim (associated_of_dvd_dvd hd1_dvd_d2 hd2_dvd_d1)
      subst hd_eq
      have hmod_eq : gModMk d1 r1 = gModMk d1 r2 := by
        rw [gModMk_eq_iff]
        have hmul : d1 * (r1 - r2 - m * d1) = 0 := by linear_combination h0
        have hsub0 : r1 - r2 - m * d1 = 0 := (mul_eq_zero.1 hmul).resolve_left hd1_ne
        exact ⟨m, by linear_combination hsub0⟩
      have hr_eq : r1 = r2 := gUnitReps_inj hr1 hr2 hmod_eq
      subst hr_eq
      exact hne rfl
    have hnum_gn : 1 ≤ gnorm num := (gnorm_pos_iff num).2 hnum_ne
    have hdiff_c : toC r1 / toC d1 - toC r2 / toC d2 - toC m =
        toC num / (toC d1 * toC d2) := by
      have hd1c : toC d1 ≠ 0 := (toC_ne_zero_iff d1).2 hd1_ne
      have hd2c : toC d2 ≠ 0 := (toC_ne_zero_iff d2).2 hd2_ne
      simp only [num, map_sub, map_mul]
      field_simp [hd1c, hd2c]
    have hnorm_ge : (1 : ℝ) / (L : ℝ) ≤ ‖toC r1 / toC d1 - toC r2 / toC d2 - toC m‖ := by
      rw [hdiff_c, norm_div, norm_mul, norm_toC_eq_sqrt_gnorm,
        norm_toC_eq_sqrt_gnorm, norm_toC_eq_sqrt_gnorm]
      have hnum_ge1 : (1 : ℝ) ≤ Real.sqrt (gnorm num : ℝ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hnum_gn)
      have hden_le : Real.sqrt (gnorm d1 : ℝ) * Real.sqrt (gnorm d2 : ℝ) ≤ (L : ℝ) := by
        have h1 : Real.sqrt (gnorm d1 : ℝ) ≤ Real.sqrt (L : ℝ) :=
          Real.sqrt_le_sqrt (by exact_mod_cast hd1_le)
        have h2 : Real.sqrt (gnorm d2 : ℝ) ≤ Real.sqrt (L : ℝ) :=
          Real.sqrt_le_sqrt (by exact_mod_cast hd2_le)
        calc Real.sqrt (gnorm d1 : ℝ) * Real.sqrt (gnorm d2 : ℝ)
            ≤ Real.sqrt (L : ℝ) * Real.sqrt (L : ℝ) :=
              mul_le_mul h1 h2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
          _ = (L : ℝ) := Real.mul_self_sqrt hLpos.le
      have hden_pos : 0 < Real.sqrt (gnorm d1 : ℝ) * Real.sqrt (gnorm d2 : ℝ) := by
        have h1 : 0 < (gnorm d1 : ℝ) := by exact_mod_cast (gnorm_pos_iff d1).2 hd1_ne
        have h2 : 0 < (gnorm d2 : ℝ) := by exact_mod_cast (gnorm_pos_iff d2).2 hd2_ne
        positivity
      calc (1 : ℝ) / (L : ℝ) ≤ 1 / (Real.sqrt (gnorm d1 : ℝ) * Real.sqrt (gnorm d2 : ℝ)) :=
            one_div_le_one_div_of_le hden_pos hden_le
        _ ≤ Real.sqrt (gnorm num : ℝ) / (Real.sqrt (gnorm d1 : ℝ) * Real.sqrt (gnorm d2 : ℝ)) :=
            div_le_div_of_nonneg_right hnum_ge1 hden_pos.le
    by_contra hlt
    push Not at hlt
    have hx : |(pts (d1, r1)).1 - (pts (d2, r2)).1 - (m1 : ℝ)| < δ := lt_of_le_of_lt (le_max_left _ _) hlt
    have hy : |(pts (d1, r1)).2 - (pts (d2, r2)).2 - (m2 : ℝ)| < δ := lt_of_le_of_lt (le_max_right _ _) hlt
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
    have hre_eq : (toC r1 / toC d1 - toC r2 / toC d2 - toC m).re =
        -((pts (d1, r1)).2 - (pts (d2, r2)).2 - (m2 : ℝ)) := by
      simp [pts, m, toC_re]; ring
    have him_eq : (toC r1 / toC d1 - toC r2 / toC d2 - toC m).im =
        Real.sqrt 2 * ((pts (d1, r1)).1 - (pts (d2, r2)).1 - (m1 : ℝ)) := by
      simp only [Complex.sub_im, pts, m, toC_im]
      field_simp [hs2]
    have hnsq_lt : ‖toC r1 / toC d1 - toC r2 / toC d2 - toC m‖ ^ 2 < (1 / (L : ℝ)) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hre_eq, him_eq]
      have hx2 : ((pts (d1, r1)).1 - (pts (d2, r2)).1 - (m1 : ℝ)) ^ 2 < δ ^ 2 := by
        rw [← sq_abs]; exact pow_lt_pow_left₀ hx (abs_nonneg _) (by norm_num)
      have hy2 : ((pts (d1, r1)).2 - (pts (d2, r2)).2 - (m2 : ℝ)) ^ 2 < δ ^ 2 := by
        rw [← sq_abs]; exact pow_lt_pow_left₀ hy (abs_nonneg _) (by norm_num)
      have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      have h3δ : 3 * δ ^ 2 < (1 / (L : ℝ)) ^ 2 := by
        dsimp only [δ]
        have hL2 : (0 : ℝ) < (L : ℝ) ^ 2 := sq_pos_of_pos hLpos
        rw [div_pow, div_pow, one_pow]
        have : 3 * (1 / (4 * (L : ℝ)) ^ 2) = 3 / (16 * (L : ℝ) ^ 2) := by field_simp; ring
        rw [this]
        rw [div_lt_div_iff₀ (by positivity) hL2]
        nlinarith
      have hmul2 : (Real.sqrt 2 * ((pts (d1, r1)).1 - (pts (d2, r2)).1 - (m1 : ℝ))) *
          (Real.sqrt 2 * ((pts (d1, r1)).1 - (pts (d2, r2)).1 - (m1 : ℝ))) =
          2 * ((pts (d1, r1)).1 - (pts (d2, r2)).1 - (m1 : ℝ)) ^ 2 := by
        calc _ = (Real.sqrt 2 * Real.sqrt 2) * ((pts (d1, r1)).1 - (pts (d2, r2)).1 - (m1 : ℝ)) ^ 2 := by ring
          _ = _ := by rw [hsq2]
      rw [hmul2]
      have hsqy : (-((pts (d1, r1)).2 - (pts (d2, r2)).2 - (m2 : ℝ))) *
          (-((pts (d1, r1)).2 - (pts (d2, r2)).2 - (m2 : ℝ))) =
          ((pts (d1, r1)).2 - (pts (d2, r2)).2 - (m2 : ℝ)) ^ 2 := by ring
      rw [hsqy]
      nlinarith
    have hnsq_ge : (1 / (L : ℝ)) ^ 2 ≤ ‖toC r1 / toC d1 - toC r2 / toC d2 - toC m‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hnorm_ge 2
    linarith
  have hadd := additive_large_sieve_2d Pairs pts hδ0 hδ1 hsep M hM s hs b
  have h4δ : 4 / δ ^ 2 + 7000 * (M : ℝ) ≤ 7000 * ((L : ℝ) ^ 2 + (M : ℝ)) := by
    have h1 : 4 / δ ^ 2 = 64 * (L : ℝ) ^ 2 := by
      dsimp only [δ]; field_simp [hLpos.ne']; ring
    rw [h1]
    nlinarith [sq_nonneg (L : ℝ)]
  have hsum_nn : 0 ≤ ∑ n ∈ s, ‖b n‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc ∑ d ∈ gPrimaryBall L, ((gnorm d : ℝ) / (gPhi d : ℝ)) * gPrimCharSum d s b
      ≤ ∑ p ∈ Pairs, ‖gTrigPoly s b (pts p).1 (pts p).2‖ ^ 2 := hstep1
    _ ≤ (4 / δ ^ 2 + 7000 * (M : ℝ)) * ∑ n ∈ s, ‖b n‖ ^ 2 := hadd
    _ ≤ 7000 * ((L : ℝ) ^ 2 + (M : ℝ)) * ∑ n ∈ s, ‖b n‖ ^ 2 :=
        mul_le_mul_of_nonneg_right h4δ hsum_nn

end
end Zneg2Chen
