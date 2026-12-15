import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.ExcCore

/-!
Layer 4 (Part 1): Pascadi (2024, arXiv:2404.04239) sparse-Fourier exceptional Maass
large sieve on `Dyadic2kLitHighModulusGhClosure`'s `R15Gram` + `ExcCore` infrastructure.

For any packet `s : ℍ → ℂ` supported on `y ∈ [a, b]` (`b ≤ K² a`) satisfying the
peak decay bound `‖s (point x y)‖ ≤ √y * Z * R15.peak D x ^ 2`, we separate
centered Kloosterman residues `r₁, r₂ ∈ (-q/2, q/2]` (`r₁ r₂ ≡ 1 [ZMOD q]`) into:
- small `q < 4 K` or `min(|r₁|, |r₂|) ≤ 2 K`: `≤ 80 K² * min(1/q, 1/D)`,
- large `q ≥ 4 K` and `|r₁|, |r₂| > 2 K`: since `r₁ r₂ ≠ 1`, `|r₁ r₂| ≥ q - 1 ≥ q/2`,
  eliminating the `+ 1` in `BilateralLocal.hyperbola_card` and yielding
  `≤ 4096 K * τ_q / D²` (with ZERO log loss in `costAt`).

Summing over `q` gives single-level and level-averaged `Y^(2σ)`-weighted exceptional
Maass large sieve bounds matching Pascadi (2024) Theorems 1.2 & 2.2.
-/

noncomputable section

namespace Bfi47Spec.Sparse

open Finset Filter MeasureTheory Set
open scoped UpperHalfPlane ComplexConjugate BigOperators
open Goldbach.Dyadic2k.HighModulus
open Goldbach.Dyadic2k.HighModulus.BilateralLocal
open Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
open Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson.Window
open Bfi47Spec.Exc

/-! ### 1. Centered representatives modulo `q` -/

private theorem natAbs_cast_real (z : ℤ) : (z.natAbs : ℝ) = |(z : ℝ)| := by
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]

/-- Centered representative of `a ∈ {0, ..., q - 1}` in `(-q/2, q/2]`. -/
def centered (q a : ℕ) : ℤ :=
  if 2 * a ≤ q then (a : ℤ) else (a : ℤ) - (q : ℤ)

theorem centered_modEq (q a : ℕ) : centered q a ≡ (a : ℤ) [ZMOD (q : ℤ)] := by
  unfold centered
  split_ifs
  · rfl
  · rw [Int.modEq_iff_dvd]
    exact ⟨1, by ring⟩

theorem two_mul_abs_centered_le {q a : ℕ} (ha : a < q) :
    2 * |centered q a| ≤ (q : ℤ) := by
  unfold centered
  split_ifs with h
  · rw [abs_of_nonneg (Int.natCast_nonneg a)]
    omega
  · rw [abs_of_neg (by omega : (a : ℤ) - (q : ℤ) < 0)]
    omega

theorem abs_centered_le_half {q a : ℕ} (ha : a < q) :
    |(centered q a : ℝ)| ≤ (q : ℝ) / 2 := by
  have h : 2 * |(centered q a : ℝ)| ≤ (q : ℝ) := by
    rw [← Int.cast_abs]
    exact_mod_cast two_mul_abs_centered_le ha
  linarith

theorem centered_injOn (q : ℕ) : Set.InjOn (centered q) {a : ℕ | a < q} := by
  intro a ha b hb hab
  have hmod : (a : ℤ) ≡ (b : ℤ) [ZMOD (q : ℤ)] :=
    (centered_modEq q a).symm.trans (hab ▸ centered_modEq q b)
  have hnat : a ≡ b [MOD q] := Int.natCast_modEq_iff.mp hmod
  rw [Nat.ModEq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hnat
  exact hnat

/-- Centered representative of a unit `u ∈ (ZMod q)ˣ`. -/
def unitRep {q : ℕ} [NeZero q] (u : (ZMod q)ˣ) : ℤ :=
  centered q (u : ZMod q).val

theorem unitRep_injective {q : ℕ} [NeZero q] : Function.Injective (@unitRep q _) := by
  intro u v huv
  have hval : (u : ZMod q).val = (v : ZMod q).val :=
    centered_injOn q (ZMod.val_lt (u : ZMod q)) (ZMod.val_lt (v : ZMod q)) huv
  exact Units.ext (ZMod.val_injective q hval)

theorem unitRep_mul_inv_modEq {q : ℕ} [NeZero q] (u : (ZMod q)ˣ) :
    unitRep u * unitRep u⁻¹ ≡ 1 [ZMOD (q : ℤ)] := by
  have h1 : ((u : ZMod q).val : ℤ) * (((u⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℤ) ≡ 1
      [ZMOD (q : ℤ)] := by
    apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
    simpa only [Int.cast_mul, Int.cast_one, Int.cast_natCast, ZMod.natCast_zmod_val] using
      (show (u : ZMod q) * (↑u⁻¹ : ZMod q) = 1 from u.val_inv)
  exact ((centered_modEq q _).mul (centered_modEq q _)).trans h1

theorem abs_unitRep_le_half {q : ℕ} [NeZero q] (u : (ZMod q)ˣ) :
    |(unitRep u : ℝ)| ≤ (q : ℝ) / 2 :=
  abs_centered_le_half (ZMod.val_lt (u : ZMod q))

theorem shift_sub_unitRep_div {q : ℕ} [NeZero q] (u : (ZMod q)ˣ) :
    ∃ k : ℤ, R15Gram.shift q u - (unitRep u : ℝ) / (q : ℝ) = (k : ℝ) := by
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  unfold R15Gram.shift unitRep centered
  split_ifs with h
  · exact ⟨0, by push_cast; ring⟩
  · refine ⟨1, ?_⟩
    push_cast
    field_simp [hq]
    ring

/-! ### 2. Peak periodicity, distance lower bounds, and `L²` integrals -/

theorem peak_periodic_int (D θ : ℝ) (k : ℤ) :
    R15.peak D (θ + (k : ℝ)) = R15.peak D θ := by
  have h1 : |θ + (k : ℝ) - (round (θ + (k : ℝ)) : ℝ)| ≤ |θ - (round θ : ℝ)| := by
    refine (round_le (θ + (k : ℝ)) (round θ + k)).trans_eq ?_
    push_cast
    ring_nf
  have h2 : |θ - (round θ : ℝ)| ≤ |θ + (k : ℝ) - (round (θ + (k : ℝ)) : ℝ)| := by
    refine (round_le θ (round (θ + (k : ℝ)) - k)).trans_eq ?_
    push_cast
    ring_nf
  simp only [R15.peak, le_antisymm h1 h2]

theorem peak_le_of_dist_lower {D θ δ : ℝ} (hD : 0 < D) (hδ : 0 < δ)
    (h : ∀ m : ℤ, δ ≤ |θ - (m : ℝ)|) :
    R15.peak D θ ≤ min 1 ((D * δ)⁻¹) := by
  refine le_min (R15.peak_le_one D θ) ?_
  unfold R15.peak
  refine inv_anti₀ (mul_pos hD hδ) ?_
  exact (mul_le_mul_of_nonneg_left (h (round θ)) hD.le).trans (le_max_right _ _)

theorem peak_unit_le {q : ℕ} [NeZero q] {D K x : ℝ} (hD : 0 < D) (hK : 1 ≤ K)
    (hqK : 4 * K ≤ (q : ℝ)) (hx : |x| ≤ K / (q : ℝ)) {u : (ZMod q)ˣ}
    (hr : 2 * K < |(unitRep u : ℝ)|) :
    R15.peak D (x - R15Gram.shift q u) ≤
      min 1 (2 * (q : ℝ) / (D * |(unitRep u : ℝ)|)) := by
  have hq : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  obtain ⟨k, hk⟩ := shift_sub_unitRep_div u
  have hshift : x - R15Gram.shift q u = (x - (unitRep u : ℝ) / (q : ℝ)) + ((-k : ℤ) : ℝ) := by
    push_cast
    linarith
  rw [hshift, peak_periodic_int]
  set r : ℝ := (unitRep u : ℝ)
  have hr_pos : 0 < |r| := by linarith
  have hr_half : |r| ≤ (q : ℝ) / 2 := abs_unitRep_le_half u
  set δ : ℝ := |r| / (2 * (q : ℝ))
  have hδ : 0 < δ := by positivity
  have hbound : R15.peak D (x - r / (q : ℝ)) ≤ min 1 ((D * δ)⁻¹) := by
    refine peak_le_of_dist_lower hD hδ fun m => ?_
    by_cases hm : m = 0
    · subst hm
      simp only [Int.cast_zero, sub_zero]
      have htri : |r / (q : ℝ)| - |x| ≤ |x - r / (q : ℝ)| := by
        rw [abs_sub_comm x (r / (q : ℝ))]
        exact abs_sub_abs_le_abs_sub (r / (q : ℝ)) x
      rw [abs_div, abs_of_pos hq] at htri
      have hKq : K / (q : ℝ) ≤ |r| / (2 * (q : ℝ)) := by
        rw [div_le_div_iff₀ hq (by positivity)]
        nlinarith
      unfold δ
      have hdiff : |r| / (q : ℝ) - |r| / (2 * (q : ℝ)) = |r| / (2 * (q : ℝ)) := by ring
      linarith
    · have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by
        rw [← Int.cast_abs]
        exact_mod_cast Int.one_le_abs hm
      have hθ : |x - r / (q : ℝ)| ≤ 3 / 4 := by
        have h1 : |x - r / (q : ℝ)| ≤ |x| + |r| / (q : ℝ) := by
          have := abs_sub x (r / (q : ℝ))
          rwa [abs_div, abs_of_pos hq] at this
        have h2 : K / (q : ℝ) ≤ 1 / 4 := by
          rw [div_le_iff₀ hq]
          linarith only [hqK]
        have h3 : |r| / (q : ℝ) ≤ 1 / 2 := (div_le_iff₀ hq).mpr (by linarith)
        linarith
      have htri : |(m : ℝ)| - |x - r / (q : ℝ)| ≤ |x - r / (q : ℝ) - (m : ℝ)| := by
        rw [abs_sub_comm (x - r / (q : ℝ)) (m : ℝ)]
        exact abs_sub_abs_le_abs_sub (m : ℝ) (x - r / (q : ℝ))
      have hδ4 : δ ≤ 1 / 4 := by
        unfold δ
        rw [div_le_iff₀ (by positivity)]
        linarith
      linarith
  refine hbound.trans_eq ?_
  congr 1
  unfold δ
  field_simp [hD.ne', hq.ne', hr_pos.ne']

theorem peak_unit_inv_le {q : ℕ} [NeZero q] {D K x' : ℝ} (hD : 0 < D) (hK : 1 ≤ K)
    (hqK : 4 * K ≤ (q : ℝ)) (hx' : |x'| ≤ K / (q : ℝ)) {u : (ZMod q)ˣ}
    (hr : 2 * K < |(unitRep u⁻¹ : ℝ)|) :
    R15.peak D (R15Gram.shift q u⁻¹ - x') ≤
      min 1 (2 * (q : ℝ) / (D * |(unitRep u⁻¹ : ℝ)|)) := by
  rw [← R15.peak_neg_eq, neg_sub]
  exact peak_unit_le hD hK hqK hx' hr

theorem abs_le_abs_sub_round_of_abs_le_half {t : ℝ} (ht : |t| ≤ 1 / 2) :
    |t| ≤ |t - (round t : ℝ)| := by
  by_cases hm : round t = 0
  · simp [hm]
  · have hm1 : (1 : ℝ) ≤ |(round t : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hm
    have htri : |(round t : ℝ)| - |t| ≤ |t - (round t : ℝ)| := by
      rw [abs_sub_comm t (round t : ℝ)]
      exact abs_sub_abs_le_abs_sub (round t : ℝ) t
    linarith

theorem measurable_peak_sq (D : ℝ) : Measurable (fun t : ℝ => R15.peak D t ^ 2) := by
  unfold R15.peak
  have hmono : Monotone (round : ℝ → ℤ) := fun a b hab => by
    rw [round_eq, round_eq]
    exact Int.floor_mono (by linarith)
  have hround : Measurable (fun t : ℝ => (round t : ℝ)) :=
    measurable_from_top.comp hmono.measurable
  exact ((measurable_const.max (measurable_const.mul (measurable_id.sub hround).abs)).inv).pow_const 2

theorem integrableOn_peak_sq_Icc (D α a b : ℝ) :
    IntegrableOn (fun x : ℝ => R15.peak D (x - α) ^ 2) (Set.Icc a b) := by
  have hm : Measurable (fun x : ℝ => R15.peak D (x - α) ^ 2) :=
    (measurable_peak_sq D).comp (measurable_id.sub measurable_const)
  refine (integrableOn_const (s := Set.Icc a b) (C := (1 : ℝ)) (by simp)).mono'
    hm.aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact (pow_le_pow_left₀ (R15.peak_pos _ _).le (R15.peak_le_one _ _) 2).trans_eq (one_pow 2)

private theorem intervalIntegral_inv_sq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ t in a..b, (t ^ 2)⁻¹) = a⁻¹ - b⁻¹ := by
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun x : ℝ => -x⁻¹) ((t ^ 2)⁻¹) t := by
    intro t ht
    have htpos : 0 < t := lt_of_lt_of_le ha (by rw [Set.uIcc_of_le hab] at ht; exact ht.1)
    have h1 := (hasDerivAt_inv htpos.ne').neg
    convert h1 using 1
    ring
  have hint : IntervalIntegrable (fun t : ℝ => (t ^ 2)⁻¹) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    refine (continuousOn_id.pow 2).inv₀ fun t ht => ?_
    have htpos : 0 < t := lt_of_lt_of_le ha (by rw [Set.uIcc_of_le hab] at ht; exact ht.1)
    exact pow_ne_zero 2 htpos.ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

private theorem integral_peak_sq_right {D : ℝ} (hD2 : 2 < D) :
    (∫ t in D⁻¹..(1 / 2 : ℝ), R15.peak D t ^ 2) ≤ 1 / D := by
  have hDpos : 0 < D := by linarith
  have hd_lt : (D⁻¹ : ℝ) < 1 / 2 := by
    rw [inv_eq_one_div, div_lt_div_iff₀ hDpos (by norm_num)]
    linarith
  have hint_p : IntervalIntegrable (fun t => R15.peak D t ^ 2) volume D⁻¹ (1 / 2) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hd_lt.le).mpr
      (by simpa only [sub_zero] using integrableOn_peak_sq_Icc D 0 D⁻¹ (1 / 2))
  have hct : IntervalIntegrable (fun t : ℝ => (D ^ 2)⁻¹ * (t ^ 2)⁻¹) volume D⁻¹ (1 / 2) := by
    have hcont : ContinuousOn (fun t : ℝ => (D ^ 2)⁻¹ * (t ^ 2)⁻¹) (Set.uIcc D⁻¹ (1 / 2)) :=
      continuousOn_const.mul ((continuousOn_id.pow 2).inv₀ fun t ht => by
        have htpos : 0 < t := lt_of_lt_of_le (inv_pos.mpr hDpos)
          (by rw [Set.uIcc_of_le hd_lt.le] at ht; exact ht.1)
        exact pow_ne_zero 2 htpos.ne')
    exact hcont.intervalIntegrable
  have hle :
      (∫ t in D⁻¹..(1 / 2 : ℝ), R15.peak D t ^ 2) ≤
        ∫ t in D⁻¹..(1 / 2 : ℝ), (D ^ 2)⁻¹ * (t ^ 2)⁻¹ := by
    refine intervalIntegral.integral_mono_on hd_lt.le hint_p hct fun t ht => ?_
    have htpos : 0 < t := lt_of_lt_of_le (inv_pos.mpr hDpos) ht.1
    have htabs : |t| ≤ 1 / 2 := by rw [abs_of_pos htpos]; exact ht.2
    have hdist := abs_le_abs_sub_round_of_abs_le_half htabs
    rw [abs_of_pos htpos] at hdist
    have hp : R15.peak D t ≤ (D * t)⁻¹ := by
      unfold R15.peak
      refine inv_anti₀ (mul_pos hDpos htpos) ?_
      exact (mul_le_mul_of_nonneg_left hdist hDpos.le).trans (le_max_right _ _)
    refine (pow_le_pow_left₀ (R15.peak_pos _ _).le hp 2).trans_eq ?_
    rw [mul_inv, mul_pow, inv_pow, inv_pow]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral_inv_sq (inv_pos.mpr hDpos) hd_lt.le, inv_inv] at hle
  have hcalc : (D ^ 2)⁻¹ * (D - (1 / 2 : ℝ)⁻¹) = 1 / D - 2 / D ^ 2 := by
    field_simp [hDpos.ne']
  rw [hcalc] at hle
  have hnn : (0 : ℝ) ≤ 2 / D ^ 2 := by positivity
  linarith

theorem integral_peak_sq_unit {D : ℝ} (hD : 1 ≤ D) :
    (∫ t in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), R15.peak D t ^ 2) ≤ 4 / D := by
  have hDpos : 0 < D := by linarith
  by_cases hD2 : D ≤ 2
  · have hint0 : IntegrableOn (fun t : ℝ => R15.peak D t ^ 2) (Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) := by
      simpa only [sub_zero] using integrableOn_peak_sq_Icc D 0 (-(1 / 2)) (1 / 2)
    have hle : (∫ t in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), R15.peak D t ^ 2) ≤
        ∫ _ in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), (1 : ℝ) := by
      refine integral_mono_ae hint0 (integrableOn_const (by simp)) ?_
      filter_upwards with t
      exact (pow_le_pow_left₀ (R15.peak_pos _ _).le (R15.peak_le_one _ _) 2).trans_eq (one_pow 2)
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by norm_num)] at hle
    have h4 : (1 : ℝ) ≤ 4 / D := (le_div_iff₀ hDpos).mpr (by linarith)
    linarith
  · push Not at hD2
    have hd_pos : (0 : ℝ) < D⁻¹ := inv_pos.mpr hDpos
    have hd_lt : (D⁻¹ : ℝ) < 1 / 2 := by
      rw [inv_eq_one_div, div_lt_div_iff₀ hDpos (by norm_num)]
      linarith
    have h1 : (∫ t in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), R15.peak D t ^ 2) =
        ∫ t in (-(1 / 2 : ℝ))..(1 / 2), R15.peak D t ^ 2 := by
      rw [intervalIntegral.integral_of_le (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2),
        integral_Ioc_eq_integral_Ioo, integral_Icc_eq_integral_Ioo]
    rw [h1]
    have hint_iv (u v : ℝ) (huv : u ≤ v) :
        IntervalIntegrable (fun t => R15.peak D t ^ 2) volume u v :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le huv).mpr
        (by simpa only [sub_zero] using integrableOn_peak_sq_Icc D 0 u v)
    have hsplit :
        (∫ t in (-(1 / 2 : ℝ))..(1 / 2), R15.peak D t ^ 2) =
          (∫ t in (-(1 / 2 : ℝ))..(-D⁻¹), R15.peak D t ^ 2) +
          (∫ t in (-D⁻¹)..D⁻¹, R15.peak D t ^ 2) +
          (∫ t in D⁻¹..(1 / 2 : ℝ), R15.peak D t ^ 2) := by
      have s1 := intervalIntegral.integral_add_adjacent_intervals
        (hint_iv (-(1/2)) (-D⁻¹) (by linarith))
        (hint_iv (-D⁻¹) D⁻¹ (by linarith))
      have s2 := intervalIntegral.integral_add_adjacent_intervals
        (hint_iv (-(1/2)) D⁻¹ (by linarith))
        (hint_iv D⁻¹ (1/2) hd_lt.le)
      linarith
    rw [hsplit]
    have hmid : (∫ t in (-D⁻¹)..D⁻¹, R15.peak D t ^ 2) ≤ 2 / D := by
      have hle := intervalIntegral.integral_mono_on (by linarith : -D⁻¹ ≤ D⁻¹)
        (hint_iv (-D⁻¹) D⁻¹ (by linarith)) intervalIntegrable_const
        (fun t _ => (pow_le_pow_left₀ (R15.peak_pos _ _).le (R15.peak_le_one _ _) 2).trans_eq (one_pow 2))
      rw [intervalIntegral.integral_const, smul_eq_mul] at hle
      have : (D⁻¹ - -D⁻¹) * 1 = 2 / D := by ring
      linarith
    have hright : (∫ t in D⁻¹..(1 / 2 : ℝ), R15.peak D t ^ 2) ≤ 1 / D :=
      integral_peak_sq_right hD2
    have hleft : (∫ t in (-(1 / 2 : ℝ))..(-D⁻¹), R15.peak D t ^ 2) ≤ 1 / D := by
      have hsymm :
          (∫ t in (-(1 / 2 : ℝ))..(-D⁻¹), R15.peak D t ^ 2) =
            ∫ t in D⁻¹..(1 / 2 : ℝ), R15.peak D t ^ 2 := by
        rw [← intervalIntegral.integral_comp_neg]
        refine intervalIntegral.integral_congr fun t _ => ?_
        simp [R15.peak_neg_eq]
      rw [hsymm]
      exact hright
    have htot : 1 / D + 2 / D + 1 / D = 4 / D := by ring
    linarith

private theorem integral_peak_sq_shift (D L α : ℝ) :
    (∫ x in Set.Icc (-L) L, R15.peak D (x - α) ^ 2) =
      ∫ t in Set.Icc (-L - α) (L - α), R15.peak D t ^ 2 := by
  have h1 := MeasureTheory.integral_sub_right_eq_self (μ := volume)
    (fun t => (Set.Icc (-L - α) (L - α)).indicator (fun u => R15.peak D u ^ 2) t) α
  rw [MeasureTheory.integral_indicator measurableSet_Icc] at h1
  have h2 : (fun x => (Set.Icc (-L - α) (L - α)).indicator (fun u => R15.peak D u ^ 2) (x - α)) =
      (Set.Icc (-L) L).indicator (fun x => R15.peak D (x - α) ^ 2) := by
    funext x
    by_cases hx : x ∈ Set.Icc (-L) L
    · have hx' : x - α ∈ Set.Icc (-L - α) (L - α) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx']
    · have hx' : x - α ∉ Set.Icc (-L - α) (L - α) := fun h =>
        hx ⟨by linarith [h.1], by linarith [h.2]⟩
      rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx']
  rw [h2, MeasureTheory.integral_indicator measurableSet_Icc] at h1
  exact h1

private theorem integral_peak_sq_int_cell {D : ℝ} (hD : 1 ≤ D) (m : ℤ) :
    (∫ t in Set.Icc ((m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2), R15.peak D t ^ 2) ≤ 4 / D := by
  have h1 := MeasureTheory.integral_add_right_eq_self (μ := volume)
    (fun t => (Set.Icc ((m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2)).indicator (fun w => R15.peak D w ^ 2) t)
    (m : ℝ)
  rw [MeasureTheory.integral_indicator measurableSet_Icc] at h1
  have h2 :
      (fun u => (Set.Icc ((m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2)).indicator
        (fun w => R15.peak D w ^ 2) (u + (m : ℝ))) =
      (Set.Icc (-(1 / 2 : ℝ)) (1 / 2)).indicator (fun u => R15.peak D u ^ 2) := by
    funext u
    by_cases hu : u ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)
    · have hu' : u + (m : ℝ) ∈ Set.Icc ((m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2) :=
        ⟨by linarith [hu.1], by linarith [hu.2]⟩
      rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu', peak_periodic_int]
    · have hu' : u + (m : ℝ) ∉ Set.Icc ((m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2) := fun h =>
        hu ⟨by linarith [h.1], by linarith [h.2]⟩
      rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu']
  rw [h2, MeasureTheory.integral_indicator measurableSet_Icc] at h1
  rw [← h1]
  exact integral_peak_sq_unit hD

private theorem integrableOn_peak_sq_zero (D a b : ℝ) :
    IntegrableOn (fun t : ℝ => R15.peak D t ^ 2) (Set.Icc a b) := by
  simpa only [sub_zero] using integrableOn_peak_sq_Icc D 0 a b

private theorem intervalIntegral_peak_sq_cells {D : ℝ} (hD : 1 ≤ D) (m₀ : ℤ) (N : ℕ) :
    (∫ t in ((m₀ : ℝ) - 1 / 2)..((m₀ : ℝ) + (N : ℝ) - 1 / 2), R15.peak D t ^ 2) ≤
      (N : ℝ) * (4 / D) := by
  induction N with
  | zero =>
    simp
  | succ N ih =>
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (a := (m₀ : ℝ) - 1 / 2) (b := (m₀ : ℝ) + (N : ℝ) - 1 / 2)
      (c := (m₀ : ℝ) + ((N + 1 : ℕ) : ℝ) - 1 / 2)
      (f := fun t => R15.peak D t ^ 2) (μ := volume)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le
          (by have : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg _; linarith)).mpr
        (integrableOn_peak_sq_zero D _ _))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le (by push_cast; linarith)).mpr
        (integrableOn_peak_sq_zero D _ _))
    rw [← hsplit]
    have hcell :
        (∫ t in ((m₀ : ℝ) + (N : ℝ) - 1 / 2)..((m₀ : ℝ) + ((N + 1 : ℕ) : ℝ) - 1 / 2),
            R15.peak D t ^ 2) ≤ 4 / D := by
      have heq :
          (∫ t in ((m₀ : ℝ) + (N : ℝ) - 1 / 2)..((m₀ : ℝ) + ((N + 1 : ℕ) : ℝ) - 1 / 2),
              R15.peak D t ^ 2) =
            ∫ t in Set.Icc (((m₀ + (N : ℤ) : ℤ) : ℝ) - 1 / 2) (((m₀ + (N : ℤ) : ℤ) : ℝ) + 1 / 2),
              R15.peak D t ^ 2 := by
        rw [intervalIntegral.integral_of_le (by push_cast; linarith),
          integral_Ioc_eq_integral_Ioo, ← integral_Icc_eq_integral_Ioo]
        have hset :
            Set.Icc ((m₀ : ℝ) + (N : ℝ) - 1 / 2) ((m₀ : ℝ) + ((N + 1 : ℕ) : ℝ) - 1 / 2) =
              Set.Icc (((m₀ + (N : ℤ) : ℤ) : ℝ) - 1 / 2) (((m₀ + (N : ℤ) : ℤ) : ℝ) + 1 / 2) := by
          push_cast
          congr 1; ring
        rw [hset]
      rw [heq]
      exact integral_peak_sq_int_cell hD (m₀ + (N : ℤ))
    push_cast at hcell ⊢
    linarith

theorem integral_peak_sq_Icc_le {D L α : ℝ} (hD : 1 ≤ D) (hL : 0 < L) :
    (∫ x in Set.Icc (-L) L, R15.peak D (x - α) ^ 2) ≤
      min (2 * L) (4 * ((⌈2 * L⌉₊ : ℝ) + 1) / D) := by
  refine le_min ?_ ?_
  · have hle : (∫ x in Set.Icc (-L) L, R15.peak D (x - α) ^ 2) ≤
        ∫ _ in Set.Icc (-L) L, (1 : ℝ) := by
      refine integral_mono_ae (integrableOn_peak_sq_Icc D α (-L) L)
        (integrableOn_const (by simp)) ?_
      filter_upwards with x
      exact (pow_le_pow_left₀ (R15.peak_pos _ _).le (R15.peak_le_one _ _) 2).trans_eq (one_pow 2)
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)] at hle
    linarith
  · rw [integral_peak_sq_shift]
    set m₀ : ℤ := ⌊-L - α + 1 / 2⌋
    set N : ℕ := ⌈2 * L⌉₊ + 1
    have hsub : Set.Icc (-L - α) (L - α) ⊆
        Set.Icc ((m₀ : ℝ) - 1 / 2) ((m₀ : ℝ) + (N : ℝ) - 1 / 2) := by
      have hfloor := Int.floor_le (-L - α + 1 / 2)
      have hfloor_lt := Int.lt_floor_add_one (-L - α + 1 / 2)
      have hceil : 2 * L ≤ (⌈2 * L⌉₊ : ℝ) := Nat.le_ceil _
      intro t ht
      refine ⟨by linarith [ht.1], ?_⟩
      unfold N; push_cast; linarith [ht.2]
    have hmono :
        (∫ t in Set.Icc (-L - α) (L - α), R15.peak D t ^ 2) ≤
          ∫ t in Set.Icc ((m₀ : ℝ) - 1 / 2) ((m₀ : ℝ) + (N : ℝ) - 1 / 2), R15.peak D t ^ 2 :=
      setIntegral_mono_set (integrableOn_peak_sq_zero D _ _)
        (Eventually.of_forall fun _ => sq_nonneg _) (Filter.Eventually.of_forall hsub)
    have hiv :
        (∫ t in Set.Icc ((m₀ : ℝ) - 1 / 2) ((m₀ : ℝ) + (N : ℝ) - 1 / 2), R15.peak D t ^ 2) =
          ∫ t in ((m₀ : ℝ) - 1 / 2)..((m₀ : ℝ) + (N : ℝ) - 1 / 2), R15.peak D t ^ 2 := by
      rw [intervalIntegral.integral_of_le (by have : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg _; linarith),
        integral_Ioc_eq_integral_Ioo, integral_Icc_eq_integral_Ioo]
    refine (hmono.trans_eq hiv).trans ((intervalIntegral_peak_sq_cells hD m₀ N).trans ?_)
    unfold N
    push_cast
    ring_nf
    exact le_rfl

/-! ### 3. Dyadic geometric sum and hyperbola box count -/

private theorem geom_sum_two_pow (m : ℕ) :
    (∑ i ∈ Finset.range (m + 1), (2 : ℝ) ^ i) ≤ 2 * (2 : ℝ) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ]
    linarith

private theorem geom_sum_inv_two_pow (L : ℕ) :
    (∑ k ∈ Finset.range L, ((2 : ℝ) ^ k)⁻¹) ≤ 2 := by
  have haux : ∀ n : ℕ, (∑ k ∈ Finset.range n, ((2 : ℝ) ^ k)⁻¹) = 2 - 2 * ((2 : ℝ) ^ n)⁻¹ := by
    intro n
    induction n with
    | zero => simp
    | succ n ihn =>
      rw [Finset.sum_range_succ, ihn, pow_succ]
      have hpos : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
      field_simp [hpos]
      ring
  rw [haux L]
  have : (0 : ℝ) ≤ 2 * ((2 : ℝ) ^ L)⁻¹ := by positivity
  linarith

theorem dyadic_min_sq_sum_le {α : ℝ} (hα : 0 < α) (L : ℕ) :
    (∑ i ∈ Finset.range L, (2 : ℝ) ^ i * (min 1 (α / (2 : ℝ) ^ i)) ^ 2) ≤ 4 * α := by
  let A := (Finset.range L).filter (fun i => (2 : ℝ) ^ i ≤ α)
  let B := (Finset.range L).filter (fun i => ¬ ((2 : ℝ) ^ i ≤ α))
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range L) (fun i => (2 : ℝ) ^ i ≤ α)]
  have hA : (∑ i ∈ A, (2 : ℝ) ^ i * (min 1 (α / (2 : ℝ) ^ i)) ^ 2) ≤ 2 * α := by
    rcases A.eq_empty_or_nonempty with h | hne
    · rw [h, Finset.sum_empty]; positivity
    · set m := A.max' hne
      have hm_mem : m ∈ A := Finset.max'_mem A hne
      have hm_le : (2 : ℝ) ^ m ≤ α := (Finset.mem_filter.mp hm_mem).2
      have hsub : A ⊆ Finset.range (m + 1) := by
        intro i hi
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' A i hi))
      calc
        ∑ i ∈ A, (2 : ℝ) ^ i * (min 1 (α / (2 : ℝ) ^ i)) ^ 2
            ≤ ∑ i ∈ A, (2 : ℝ) ^ i := by
              refine Finset.sum_le_sum fun i _ => ?_
              have hmin : (min 1 (α / (2 : ℝ) ^ i)) ^ 2 ≤ 1 := by
                have hnn : 0 ≤ min 1 (α / (2 : ℝ) ^ i) := le_min zero_le_one (by positivity)
                exact (pow_le_pow_left₀ hnn (min_le_left _ _) 2).trans_eq (one_pow 2)
              exact mul_le_of_le_one_right (by positivity) hmin
        _ ≤ ∑ i ∈ Finset.range (m + 1), (2 : ℝ) ^ i :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ ≤ 2 * (2 : ℝ) ^ m := geom_sum_two_pow m
        _ ≤ 2 * α := by linarith
  have hB : (∑ i ∈ B, (2 : ℝ) ^ i * (min 1 (α / (2 : ℝ) ^ i)) ^ 2) ≤ 2 * α := by
    rcases B.eq_empty_or_nonempty with h | hne
    · rw [h, Finset.sum_empty]; positivity
    · set m := B.min' hne
      have hm_mem : m ∈ B := Finset.min'_mem B hne
      have hm_gt : α < (2 : ℝ) ^ m := not_le.mp (Finset.mem_filter.mp hm_mem).2
      have hle_B :
          (∑ i ∈ B, (2 : ℝ) ^ i * (min 1 (α / (2 : ℝ) ^ i)) ^ 2) ≤
            α ^ 2 * ((2 : ℝ) ^ m)⁻¹ * ∑ k ∈ Finset.range L, ((2 : ℝ) ^ k)⁻¹ := by
        have h1 :
            (∑ i ∈ B, (2 : ℝ) ^ i * (min 1 (α / (2 : ℝ) ^ i)) ^ 2) ≤
              ∑ i ∈ B, α ^ 2 * ((2 : ℝ) ^ m)⁻¹ * ((2 : ℝ) ^ (i - m))⁻¹ := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hmi : m ≤ i := Finset.min'_le B i hi
          have hnn : 0 ≤ min 1 (α / (2 : ℝ) ^ i) := le_min zero_le_one (by positivity)
          have hsq : (min 1 (α / (2 : ℝ) ^ i)) ^ 2 ≤ (α / (2 : ℝ) ^ i) ^ 2 :=
            pow_le_pow_left₀ hnn (min_le_right _ _) 2
          have hpow : (2 : ℝ) ^ i = (2 : ℝ) ^ m * (2 : ℝ) ^ (i - m) := by
            rw [← pow_add, Nat.add_sub_of_le hmi]
          refine (mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq ?_
          rw [div_pow, hpow]
          have hm0 : (2 : ℝ) ^ m ≠ 0 := by positivity
          have hd0 : (2 : ℝ) ^ (i - m) ≠ 0 := by positivity
          field_simp [hm0, hd0]
        refine h1.trans ?_
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hinj : Set.InjOn (fun i : ℕ => i - m) (B : Set ℕ) := by
          intro i hi j hj hij
          have hmi : m ≤ i := Finset.min'_le B i hi
          have hmj : m ≤ j := Finset.min'_le B j hj
          dsimp only at hij
          omega
        have heq :
            (∑ i ∈ B, ((2 : ℝ) ^ (i - m))⁻¹) =
              ∑ k ∈ B.image (fun i => i - m), ((2 : ℝ) ^ k)⁻¹ :=
          (Finset.sum_image (f := fun k => ((2 : ℝ) ^ k)⁻¹) hinj).symm
        rw [heq]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
        intro k hk
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
        have hiL : i < L := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
        exact Finset.mem_range.mpr (by omega)
      refine hle_B.trans ?_
      have h2 := mul_le_mul_of_nonneg_left (geom_sum_inv_two_pow L)
        (show 0 ≤ α ^ 2 * ((2 : ℝ) ^ m)⁻¹ by positivity)
      refine h2.trans ?_
      have hinv : ((2 : ℝ) ^ m)⁻¹ ≤ α⁻¹ := inv_anti₀ hα hm_gt.le
      calc
        α ^ 2 * ((2 : ℝ) ^ m)⁻¹ * 2 ≤ α ^ 2 * α⁻¹ * 2 := by gcongr
        _ = 2 * α := by field_simp [hα.ne']
  linarith

theorem dyadic_unit_shell_card {q τ : ℕ} [NeZero q] {K : ℝ} (hK : 1 ≤ K)
    (hqK : 4 * K ≤ (q : ℝ))
    (hτ : ∀ m : ℕ, 0 < m → m ≤ q ^ 2 → m.divisors.card ≤ τ) (i j : ℕ) :
    let U := (Finset.univ : Finset (ZMod q)ˣ).filter (fun u =>
      2 * K < |(unitRep u : ℝ)| ∧ 2 * K < |(unitRep u⁻¹ : ℝ)| ∧
      2 ^ i ≤ (unitRep u).natAbs ∧ (unitRep u).natAbs < 2 ^ (i + 1) ∧
      2 ^ j ≤ (unitRep u⁻¹).natAbs ∧ (unitRep u⁻¹).natAbs < 2 ^ (j + 1))
    (U.card : ℝ) ≤ 32 * (τ : ℝ) * (2 : ℝ) ^ i * (2 : ℝ) ^ j / (q : ℝ) := by
  intro U
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hq4 : 4 ≤ q := by
    have : (4 : ℝ) ≤ (q : ℝ) := by linarith
    exact_mod_cast this
  rcases U.eq_empty_or_nonempty with hempty | ⟨u₀, hu₀⟩
  · rw [hempty, Finset.card_empty, Nat.cast_zero]
    positivity
  have hq_le : (q : ℝ) ≤ 8 * (2 : ℝ) ^ i * (2 : ℝ) ^ j := by
    have hf₀ := (Finset.mem_filter.mp hu₀).2
    have h1 : 3 ≤ (unitRep u₀).natAbs := by
      have : (2 : ℝ) < ((unitRep u₀).natAbs : ℝ) := by
        rw [natAbs_cast_real]; linarith [hf₀.1]
      exact_mod_cast this
    have h2 : 3 ≤ (unitRep u₀⁻¹).natAbs := by
      have : (2 : ℝ) < ((unitRep u₀⁻¹).natAbs : ℝ) := by
        rw [natAbs_cast_real]; linarith [hf₀.2.1]
      exact_mod_cast this
    have hprod_ge : 9 ≤ (unitRep u₀ * unitRep u₀⁻¹).natAbs := by
      rw [Int.natAbs_mul]; nlinarith
    have hne1 : unitRep u₀ * unitRep u₀⁻¹ - 1 ≠ 0 := by
      intro heq
      have : unitRep u₀ * unitRep u₀⁻¹ = 1 := sub_eq_zero.mp heq
      rw [this] at hprod_ge; norm_num at hprod_ge
    have hdvd : (q : ℤ) ∣ unitRep u₀ * unitRep u₀⁻¹ - 1 :=
      Int.modEq_iff_dvd.mp (unitRep_mul_inv_modEq u₀).symm
    have hq_dvd : q ∣ (unitRep u₀ * unitRep u₀⁻¹ - 1).natAbs :=
      Int.natCast_dvd.mp hdvd
    have hq_le_sub : q ≤ (unitRep u₀ * unitRep u₀⁻¹ - 1).natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr hne1) hq_dvd
    have hsub_le : (unitRep u₀ * unitRep u₀⁻¹ - 1).natAbs ≤
        (unitRep u₀).natAbs * (unitRep u₀⁻¹).natAbs + 1 := by
      have : |unitRep u₀ * unitRep u₀⁻¹ - 1| ≤ |unitRep u₀ * unitRep u₀⁻¹| + 1 := by
        have := abs_sub (unitRep u₀ * unitRep u₀⁻¹) 1
        simpa using this
      rw [← Int.natCast_natAbs, ← Int.natCast_natAbs, Int.natAbs_mul] at this
      exact_mod_cast this
    have hprod_lt : (unitRep u₀).natAbs * (unitRep u₀⁻¹).natAbs < 4 * 2 ^ i * 2 ^ j := by
      have a1 : (unitRep u₀).natAbs < 2 * 2 ^ i := by
        simpa [pow_succ, mul_comm] using hf₀.2.2.2.1
      have a2 : (unitRep u₀⁻¹).natAbs < 2 * 2 ^ j := by
        simpa [pow_succ, mul_comm] using hf₀.2.2.2.2.2
      calc
        (unitRep u₀).natAbs * (unitRep u₀⁻¹).natAbs < (2 * 2 ^ i) * (2 * 2 ^ j) :=
          Nat.mul_lt_mul_of_lt_of_lt a1 a2
        _ = 4 * 2 ^ i * 2 ^ j := by ring
    have hq_nat : q ≤ 8 * 2 ^ i * 2 ^ j := by
      have h4 : q ≤ 4 * 2 ^ i * 2 ^ j := Nat.le_of_lt_succ (lt_of_le_of_lt (hq_le_sub.trans hsub_le)
        (Nat.add_lt_add_right hprod_lt 1))
      nlinarith
    exact_mod_cast hq_nat
  let S : Finset (ℤ × ℤ) := U.image (fun u => (unitRep u, unitRep u⁻¹))
  have hinj : Set.InjOn (fun u : (ZMod q)ˣ => (unitRep u, unitRep u⁻¹)) (U : Set (ZMod q)ˣ) := by
    intro u _ v _ huv
    exact unitRep_injective (Prod.ext_iff.mp huv).1
  have hcard_eq : U.card = S.card := (Finset.card_image_of_injOn hinj).symm
  have h2i_pos : 0 < 2 ^ i := Nat.pow_pos (by decide)
  have h2j_pos : 0 < 2 ^ j := Nat.pow_pos (by decide)
  have hhyp : S.card ≤ (((8 * (2 : ℤ) ^ i * (2 : ℤ) ^ j) / (q : ℤ)).toNat + 1) * (2 * τ) := by
    refine hyperbola_card S (M := (q : ℤ)) (N := 8 * (2 : ℤ) ^ i * (2 : ℤ) ^ j) (A := 1)
      (by omega) (by positivity) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
      have hf := (Finset.mem_filter.mp hu).2
      have h1 : (unitRep u).natAbs ≠ 0 := (lt_of_lt_of_le h2i_pos hf.2.2.1).ne'
      have h2 : (unitRep u⁻¹).natAbs ≠ 0 := (lt_of_lt_of_le h2j_pos hf.2.2.2.2.1).ne'
      exact mul_ne_zero (Int.natAbs_ne_zero.mp h1) (Int.natAbs_ne_zero.mp h2)
    · intro p hp
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hp
      exact unitRep_mul_inv_modEq u
    · intro p hp p' hp'
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp'
      have hbd (w : (ZMod q)ˣ) (hw : w ∈ U) : |unitRep w * unitRep w⁻¹| ≤ 4 * (2 : ℤ) ^ i * (2 : ℤ) ^ j := by
        have hf := (Finset.mem_filter.mp hw).2
        have a1 : (unitRep w).natAbs ≤ 2 * 2 ^ i := by
          have := hf.2.2.2.1; rw [pow_succ, mul_comm] at this; exact this.le
        have a2 : (unitRep w⁻¹).natAbs ≤ 2 * 2 ^ j := by
          have := hf.2.2.2.2.2; rw [pow_succ, mul_comm] at this; exact this.le
        have hmul : (unitRep w * unitRep w⁻¹).natAbs ≤ 4 * 2 ^ i * 2 ^ j := by
          rw [Int.natAbs_mul]
          calc
            (unitRep w).natAbs * (unitRep w⁻¹).natAbs ≤ (2 * 2 ^ i) * (2 * 2 ^ j) :=
              Nat.mul_le_mul a1 a2
            _ = 4 * 2 ^ i * 2 ^ j := by ring
        rw [← Int.natCast_natAbs]
        exact_mod_cast hmul
      exact (abs_sub _ _).trans (by linarith [hbd u hu, hbd v hv])
    · intro p hp
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
      have hf := (Finset.mem_filter.mp hu).2
      have h1 : 0 < (unitRep u).natAbs := lt_of_lt_of_le h2i_pos hf.2.2.1
      have h2 : 0 < (unitRep u⁻¹).natAbs := lt_of_lt_of_le h2j_pos hf.2.2.2.2.1
      have hpos : 0 < (unitRep u * unitRep u⁻¹).natAbs := by
        rw [Int.natAbs_mul]; exact Nat.mul_pos h1 h2
      have hle_q2 : (unitRep u * unitRep u⁻¹).natAbs ≤ q ^ 2 := by
        have b1 : (unitRep u).natAbs ≤ q := by
          have h := two_mul_abs_centered_le (ZMod.val_lt (u : ZMod q))
          rw [← Int.natCast_natAbs] at h
          change 2 * ((unitRep u).natAbs : ℤ) ≤ (q : ℤ) at h
          omega
        have b2 : (unitRep u⁻¹).natAbs ≤ q := by
          have h := two_mul_abs_centered_le (ZMod.val_lt ((u⁻¹ : (ZMod q)ˣ) : ZMod q))
          rw [← Int.natCast_natAbs] at h
          change 2 * ((unitRep u⁻¹).natAbs : ℤ) ≤ (q : ℤ) at h
          omega
        rw [Int.natAbs_mul, sq]
        exact Nat.mul_le_mul b1 b2
      exact hτ _ hpos hle_q2
  rw [hcard_eq]
  have hcast : (S.card : ℝ) ≤
      ((((8 * (2 : ℤ) ^ i * (2 : ℤ) ^ j) / (q : ℤ)).toNat : ℝ) + 1) * (2 * (τ : ℝ)) := by
    exact_mod_cast hhyp
  have hdiv_le : (((8 * (2 : ℤ) ^ i * (2 : ℤ) ^ j) / (q : ℤ)).toNat : ℝ) ≤
      8 * (2 : ℝ) ^ i * (2 : ℝ) ^ j / (q : ℝ) := by
    have hnn : 0 ≤ (8 * (2 : ℤ) ^ i * (2 : ℤ) ^ j) / (q : ℤ) := by positivity
    rw [le_div_iff₀ hqpos]
    have hmul : ((8 * (2 : ℤ) ^ i * (2 : ℤ) ^ j) / (q : ℤ)) * (q : ℤ) ≤
        8 * (2 : ℤ) ^ i * (2 : ℤ) ^ j := Int.ediv_mul_le _ (by omega)
    have heq : ((((8 * (2 : ℤ) ^ i * (2 : ℤ) ^ j) / (q : ℤ)).toNat : ℤ)) =
        (8 * (2 : ℤ) ^ i * (2 : ℤ) ^ j) / (q : ℤ) := Int.toNat_of_nonneg hnn
    exact_mod_cast (heq ▸ hmul)
  have hone_le : (1 : ℝ) ≤ 8 * (2 : ℝ) ^ i * (2 : ℝ) ^ j / (q : ℝ) :=
    (one_le_div hqpos).mpr hq_le
  calc
    (S.card : ℝ) ≤ (8 * (2 : ℝ) ^ i * (2 : ℝ) ^ j / (q : ℝ) + 8 * (2 : ℝ) ^ i * (2 : ℝ) ^ j / (q : ℝ)) *
        (2 * (τ : ℝ)) := by
      refine hcast.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      linarith
    _ = 32 * (τ : ℝ) * (2 : ℝ) ^ i * (2 : ℝ) ^ j / (q : ℝ) := by ring

/-! ### 4. Separated `costAt` bound for peak-bounded packets -/

/-- A continuous upper-half-plane packet supported on `y ∈ [a, b]` obeying a `√y * Z * peak²` bound. -/
structure PeakBound (s : ℍ → ℂ) (a b Z D : ℝ) : Prop where
  cont : Continuous s
  supp : R15Gram.Supported s a b
  hZ : 0 ≤ Z
  pointwise : ∀ x y : ℝ, y ∈ Set.Icc a b →
    ‖s (R15Gram.point x y)‖ ≤ Real.sqrt y * Z * R15.peak D x ^ 2

private theorem mixedKernel_support_and_bound {s : ℍ → ℂ} {a b K Z D y x : ℝ}
    {q : ℕ} [NeZero q] (ha : 0 < a) (hK : 1 ≤ K) (hba : b ≤ K ^ 2 * a)
    (hs : PeakBound s a b Z D) (hy : y ∈ Set.Icc a b) (u : (ZMod q)ˣ)
    (hpos : 0 < R15Gram.mixedKernel s s q u y x) :
    let Δ := (q : ℝ) ^ 2 * (x ^ 2 + y ^ 2)
    y / Δ ∈ Set.Icc a b ∧ |x| ≤ K / (q : ℝ) ∧ |x / Δ| ≤ K / (q : ℝ) ∧
    R15Gram.mixedKernel s s q u y x ≤
      y * K * Z ^ 2 * R15.peak D (x - R15Gram.shift q u) ^ 2 *
        R15.peak D (R15Gram.shift q u⁻¹ - x / Δ) ^ 2 := by
  intro Δ
  have hypos : 0 < y := ha.trans_le hy.1
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hΔpos : 0 < Δ := by unfold Δ; positivity
  have hyΔ : y / Δ ∈ Set.Icc a b := by
    by_contra hne
    have h0 := hs.supp (R15Gram.point (R15Gram.shift q u⁻¹ - x / Δ) (y / Δ))
      (by rw [R15Gram.point_im _ (div_pos hypos hΔpos)]; exact hne)
    change 0 < ‖s _‖ * ‖s (R15Gram.point (R15Gram.shift q u⁻¹ - x / Δ) (y / Δ))‖ at hpos
    simp [h0] at hpos
  have hret := R15.return_of_band ha hqpos hK hba hy hyΔ
  have hx : |x| ≤ K / (q : ℝ) := by
    have h1 := hret.hx
    rw [abs_mul, abs_of_pos hqpos] at h1
    exact (le_div_iff₀' hqpos).mpr h1
  have hx' : |x / Δ| ≤ K / (q : ℝ) := by
    have h1 := hret.ht
    rw [abs_mul, abs_of_pos hqpos] at h1
    exact (le_div_iff₀' hqpos).mpr h1
  have hΔ_inv : Δ⁻¹ ≤ K ^ 2 := by
    have h1 : y / Δ ≤ K ^ 2 * y := hyΔ.2.trans (hba.trans (mul_le_mul_of_nonneg_left hy.1 (sq_nonneg K)))
    rw [div_eq_mul_inv] at h1
    have h2 : y * Δ⁻¹ ≤ y * K ^ 2 := by linarith
    exact le_of_mul_le_mul_left h2 hypos
  have hsqrt_prod : Real.sqrt y * Real.sqrt (y / Δ) ≤ y * K := by
    rw [Real.sqrt_div hypos.le, mul_div_assoc', ← sq (Real.sqrt y), Real.sq_sqrt hypos.le,
      div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ hypos.le
    rw [← Real.sqrt_inv]
    exact (Real.sqrt_le_sqrt hΔ_inv).trans_eq (Real.sqrt_sq (by linarith))
  have h1 := hs.pointwise (x - R15Gram.shift q u) y hy
  have h2 := hs.pointwise (R15Gram.shift q u⁻¹ - x / Δ) (y / Δ) hyΔ
  refine ⟨hyΔ, hx, hx', ?_⟩
  change ‖s (R15Gram.point (x - R15Gram.shift q u) y)‖ *
      ‖s (R15Gram.point (R15Gram.shift q u⁻¹ - x / Δ) (y / Δ))‖ ≤ _
  have hm := mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
  refine hm.trans ?_
  calc
    Real.sqrt y * Z * R15.peak D (x - R15Gram.shift q u) ^ 2 *
        (Real.sqrt (y / Δ) * Z * R15.peak D (R15Gram.shift q u⁻¹ - x / Δ) ^ 2)
        = (Real.sqrt y * Real.sqrt (y / Δ)) * (Z ^ 2 * R15.peak D (x - R15Gram.shift q u) ^ 2 *
            R15.peak D (R15Gram.shift q u⁻¹ - x / Δ) ^ 2) := by ring
    _ ≤ (y * K) * (Z ^ 2 * R15.peak D (x - R15Gram.shift q u) ^ 2 *
            R15.peak D (R15Gram.shift q u⁻¹ - x / Δ) ^ 2) :=
        mul_le_mul_of_nonneg_right hsqrt_prod (by positivity)
    _ = _ := by ring

private theorem single_unit_integral_le {s : ℍ → ℂ} {a b K Z D y : ℝ}
    {q : ℕ} [NeZero q] (ha : 0 < a) (hK : 1 ≤ K) (hba : b ≤ K ^ 2 * a) (hD : 1 ≤ D)
    (hs : PeakBound s a b Z D) (hy : y ∈ Set.Icc a b) (u : (ZMod q)ˣ) :
    (∫ x, R15Gram.mixedKernel s s q u y x) ≤
      y * K * Z ^ 2 * min (2 * K / (q : ℝ)) (4 * ((⌈2 * K / (q : ℝ)⌉₊ : ℝ) + 1) / D) := by
  have hypos : 0 < y := ha.trans_le hy.1
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hL : 0 < K / (q : ℝ) := div_pos (by linarith) hqpos
  let g (x : ℝ) : ℝ :=
    (Set.Icc (-(K / (q : ℝ))) (K / (q : ℝ))).indicator
      (fun t => y * K * Z ^ 2 * R15.peak D (t - R15Gram.shift q u) ^ 2) x
  have hint_on :
      IntegrableOn (fun t => y * K * Z ^ 2 * R15.peak D (t - R15Gram.shift q u) ^ 2)
        (Set.Icc (-(K / (q : ℝ))) (K / (q : ℝ))) :=
    (integrableOn_peak_sq_Icc D (R15Gram.shift q u) _ _).const_mul _
  have hint_g : Integrable g := hint_on.integrable_indicator measurableSet_Icc
  have hint_k : Integrable (R15Gram.mixedKernel s s q u y) :=
    R15Gram.mixed_integrable ha hs.cont hs.cont hs.supp hs.supp u hypos
  have hmono : (∫ x, R15Gram.mixedKernel s s q u y x) ≤ ∫ x, g x := by
    refine integral_mono hint_k hint_g fun x => ?_
    by_cases hpos : 0 < R15Gram.mixedKernel s s q u y x
    · obtain ⟨_, hx, _, hbd⟩ := mixedKernel_support_and_bound ha hK hba hs hy u hpos
      have hxI : x ∈ Set.Icc (-(K / (q : ℝ))) (K / (q : ℝ)) := abs_le.mp hx
      unfold g
      rw [Set.indicator_of_mem hxI]
      have hp2 : R15.peak D (R15Gram.shift q u⁻¹ - x / ((q : ℝ) ^ 2 * (x ^ 2 + y ^ 2))) ^ 2 ≤ 1 :=
        (pow_le_pow_left₀ (R15.peak_pos _ _).le (R15.peak_le_one _ _) 2).trans_eq (one_pow 2)
      exact hbd.trans (mul_le_of_le_one_right (by positivity) hp2)
    · have h0 : R15Gram.mixedKernel s s q u y x ≤ 0 := le_of_not_gt hpos
      refine h0.trans ?_
      unfold g
      exact Set.indicator_nonneg (fun _ _ => by positivity) _
  refine hmono.trans ?_
  unfold g
  rw [integral_indicator measurableSet_Icc, integral_const_mul]
  have hp := integral_peak_sq_Icc_le (α := R15Gram.shift q u) hD hL
  have h2L : 2 * (K / (q : ℝ)) = 2 * K / (q : ℝ) := by ring
  rw [h2L] at hp
  exact mul_le_mul_of_nonneg_left hp (by positivity)

private theorem small_rep_units_card {q : ℕ} [NeZero q] {K : ℝ} (hK : 1 ≤ K) :
    (((Finset.univ : Finset (ZMod q)ˣ).filter
      (fun u => |(unitRep u : ℝ)| ≤ 2 * K ∨ |(unitRep u⁻¹ : ℝ)| ≤ 2 * K)).card : ℝ) ≤
      10 * K := by
  let S₁ := (Finset.univ : Finset (ZMod q)ˣ).filter (fun u => |(unitRep u : ℝ)| ≤ 2 * K)
  let S₂ := (Finset.univ : Finset (ZMod q)ˣ).filter (fun u => |(unitRep u⁻¹ : ℝ)| ≤ 2 * K)
  have hsub :
      (Finset.univ : Finset (ZMod q)ˣ).filter
        (fun u => |(unitRep u : ℝ)| ≤ 2 * K ∨ |(unitRep u⁻¹ : ℝ)| ≤ 2 * K) ⊆ S₁ ∪ S₂ := by
    intro u hu
    rcases (Finset.mem_filter.mp hu).2 with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have hS₁ : (S₁.card : ℝ) ≤ 5 * K := by
    set B : ℤ := ⌊2 * K⌋
    have hB_nn : 0 ≤ B := Int.floor_nonneg.mpr (by linarith)
    have hmap : S₁.card ≤ (Finset.Icc (-B) B).card := by
      refine Finset.card_le_card_of_injOn unitRep ?_ (fun u _ v _ h => unitRep_injective h)
      intro u hu
      have hle : |(unitRep u : ℝ)| ≤ 2 * K := (Finset.mem_filter.mp hu).2
      rw [← Int.cast_abs] at hle
      have hleZ : |unitRep u| ≤ B := Int.le_floor.mpr hle
      exact Finset.mem_Icc.mpr (abs_le.mp hleZ)
    have hIcc : ((Finset.Icc (-B) B).card : ℝ) = 2 * (B : ℝ) + 1 := by
      have : (Finset.Icc (-B) B).card = (2 * B + 1).toNat := by
        rw [Int.card_Icc]; omega
      rw [this]
      exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ 2 * B + 1)
    have hBf : (B : ℝ) ≤ 2 * K := Int.floor_le (2 * K)
    exact (Nat.cast_le.mpr hmap).trans (by linarith)
  have hS₂ : S₂.card = S₁.card := by
    refine Finset.card_bij (fun u _ => u⁻¹) ?_ ?_ ?_
    · intro u hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩
    · intro u _ v _ huv
      exact inv_injective huv
    · intro v hv
      refine ⟨v⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, inv_inv v⟩
      simpa using (Finset.mem_filter.mp hv).2
  have hunion : ((S₁ ∪ S₂).card : ℝ) ≤ (S₁.card : ℝ) + (S₂.card : ℝ) := by
    exact_mod_cast Finset.card_union_le S₁ S₂
  have hc : (((Finset.univ : Finset (ZMod q)ˣ).filter
      (fun u => |(unitRep u : ℝ)| ≤ 2 * K ∨ |(unitRep u⁻¹ : ℝ)| ≤ 2 * K)).card : ℝ) ≤
      ((S₁ ∪ S₂).card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsub)
  rw [hS₂] at hunion
  linarith

private theorem sum_product_factor (c : ℝ) (L : ℕ) (f : ℕ → ℝ) :
    (∑ p ∈ Finset.range L ×ˢ Finset.range L, c * f p.1 * f p.2) =
      c * (∑ i ∈ Finset.range L, f i) * (∑ j ∈ Finset.range L, f j) := by
  rw [Finset.sum_product]
  simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [← Finset.sum_mul]

private theorem fiber_sum_bigU_le {s : ℍ → ℂ} {a b K Z D y : ℝ}
    {q τ : ℕ} [NeZero q] (ha : 0 < a) (hK : 1 ≤ K) (hba : b ≤ K ^ 2 * a) (hD : 1 ≤ D)
    (hqK : 4 * K ≤ (q : ℝ)) (hs : PeakBound s a b Z D) (hy : y ∈ Set.Icc a b)
    (hτ : ∀ m : ℕ, 0 < m → m ≤ q ^ 2 → m.divisors.card ≤ τ) :
    (∑ u ∈ (Finset.univ : Finset (ZMod q)ˣ).filter
        (fun u => ¬ (|(unitRep u : ℝ)| ≤ 2 * K ∨ |(unitRep u⁻¹ : ℝ)| ≤ 2 * K)),
      ∫ x, R15Gram.mixedKernel s s q u y x) ≤
      y * K * Z ^ 2 * (4096 * K * (τ : ℝ) / D ^ 2) := by
  have hypos : 0 < y := ha.trans_le hy.1
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hDpos : 0 < D := by linarith
  let BigU := (Finset.univ : Finset (ZMod q)ˣ).filter
    (fun u => ¬ (|(unitRep u : ℝ)| ≤ 2 * K ∨ |(unitRep u⁻¹ : ℝ)| ≤ 2 * K))
  set L : ℕ := Nat.log 2 q + 1
  let Shell (p : ℕ × ℕ) : Finset (ZMod q)ˣ :=
    (Finset.univ : Finset (ZMod q)ˣ).filter (fun u =>
      2 * K < |(unitRep u : ℝ)| ∧ 2 * K < |(unitRep u⁻¹ : ℝ)| ∧
      2 ^ p.1 ≤ (unitRep u).natAbs ∧ (unitRep u).natAbs < 2 ^ (p.1 + 1) ∧
      2 ^ p.2 ≤ (unitRep u⁻¹).natAbs ∧ (unitRep u⁻¹).natAbs < 2 ^ (p.2 + 1))
  have hcov : BigU ⊆ (Finset.range L ×ˢ Finset.range L).biUnion Shell := by
    intro u hu
    have hnot := (Finset.mem_filter.mp hu).2
    rw [not_or, not_le, not_le] at hnot
    have h1pos : 0 < (unitRep u).natAbs := by
      have : (0 : ℝ) < ((unitRep u).natAbs : ℝ) := by rw [natAbs_cast_real]; linarith [hnot.1]
      exact_mod_cast this
    have h2pos : 0 < (unitRep u⁻¹).natAbs := by
      have : (0 : ℝ) < ((unitRep u⁻¹).natAbs : ℝ) := by rw [natAbs_cast_real]; linarith [hnot.2]
      exact_mod_cast this
    have h1le : (unitRep u).natAbs ≤ q := by
      have h := two_mul_abs_centered_le (ZMod.val_lt (u : ZMod q))
      rw [← Int.natCast_natAbs] at h; change 2 * ((unitRep u).natAbs : ℤ) ≤ (q : ℤ) at h; omega
    have h2le : (unitRep u⁻¹).natAbs ≤ q := by
      have h := two_mul_abs_centered_le (ZMod.val_lt ((u⁻¹ : (ZMod q)ˣ) : ZMod q))
      rw [← Int.natCast_natAbs] at h; change 2 * ((unitRep u⁻¹).natAbs : ℤ) ≤ (q : ℤ) at h; omega
    set i := Nat.log 2 (unitRep u).natAbs
    set j := Nat.log 2 (unitRep u⁻¹).natAbs
    refine Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (b := 2) h1le))
    · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (b := 2) h2le))
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot.1, hnot.2,
        Nat.pow_log_le_self 2 h1pos.ne', Nat.lt_pow_succ_log_self (by decide) _,
        Nat.pow_log_le_self 2 h2pos.ne', Nat.lt_pow_succ_log_self (by decide) _⟩
  have hdisj :
      (↑(Finset.range L ×ˢ Finset.range L) : Set (ℕ × ℕ)).PairwiseDisjoint Shell := by
    intro p _ p' _ hne
    refine Finset.disjoint_left.mpr fun u hu hu' => hne ?_
    have hp := (Finset.mem_filter.mp hu).2
    have hp' := (Finset.mem_filter.mp hu').2
    have heq1 : p.1 = p'.1 := by
      by_contra h1
      rcases lt_or_gt_of_ne h1 with hlt | hgt
      · have : 2 ^ (p.1 + 1) ≤ 2 ^ p'.1 := Nat.pow_le_pow_right (by decide) hlt
        omega
      · have : 2 ^ (p'.1 + 1) ≤ 2 ^ p.1 := Nat.pow_le_pow_right (by decide) hgt
        omega
    have heq2 : p.2 = p'.2 := by
      by_contra h2
      rcases lt_or_gt_of_ne h2 with hlt | hgt
      · have : 2 ^ (p.2 + 1) ≤ 2 ^ p'.2 := Nat.pow_le_pow_right (by decide) hlt
        omega
      · have : 2 ^ (p'.2 + 1) ≤ 2 ^ p.2 := Nat.pow_le_pow_right (by decide) hgt
        omega
    exact Prod.ext heq1 heq2
  have hsum_shells :
      (∑ u ∈ BigU, ∫ x, R15Gram.mixedKernel s s q u y x) ≤
        ∑ p ∈ Finset.range L ×ˢ Finset.range L,
          ∑ u ∈ Shell p, ∫ x, R15Gram.mixedKernel s s q u y x := by
    rw [← Finset.sum_biUnion hdisj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hcov
      (fun u _ _ => integral_nonneg fun x => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hunit_shell (p : ℕ × ℕ) (u : (ZMod q)ˣ) (hu : u ∈ Shell p) :
      (∫ x, R15Gram.mixedKernel s s q u y x) ≤
        y * K * Z ^ 2 * (2 * K / (q : ℝ)) *
          (min 1 (2 * (q : ℝ) / (D * (2 : ℝ) ^ p.1))) ^ 2 *
          (min 1 (2 * (q : ℝ) / (D * (2 : ℝ) ^ p.2))) ^ 2 := by
    have hf := (Finset.mem_filter.mp hu).2
    set C := y * K * Z ^ 2 *
      (min 1 (2 * (q : ℝ) / (D * (2 : ℝ) ^ p.1))) ^ 2 *
      (min 1 (2 * (q : ℝ) / (D * (2 : ℝ) ^ p.2))) ^ 2
    have hC_nn : 0 ≤ C := by positivity
    let g : ℝ → ℝ := (Set.Icc (-(K / (q : ℝ))) (K / (q : ℝ))).indicator (fun _ => C)
    have hint_g : Integrable g :=
      (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc
    have hint_k : Integrable (R15Gram.mixedKernel s s q u y) :=
      R15Gram.mixed_integrable ha hs.cont hs.cont hs.supp hs.supp u hypos
    have hmono : (∫ x, R15Gram.mixedKernel s s q u y x) ≤ ∫ x, g x := by
      refine integral_mono hint_k hint_g fun x => ?_
      by_cases hpos : 0 < R15Gram.mixedKernel s s q u y x
      · obtain ⟨_, hx, hx', hbd⟩ := mixedKernel_support_and_bound ha hK hba hs hy u hpos
        have hxI : x ∈ Set.Icc (-(K / (q : ℝ))) (K / (q : ℝ)) := abs_le.mp hx
        unfold g
        rw [Set.indicator_of_mem hxI]
        have hp1 : R15.peak D (x - R15Gram.shift q u) ≤
            min 1 (2 * (q : ℝ) / (D * (2 : ℝ) ^ p.1)) := by
          refine (peak_unit_le hDpos hK hqK hx hf.1).trans (min_le_min le_rfl ?_)
          have hge : (2 : ℝ) ^ p.1 ≤ |(unitRep u : ℝ)| := by
            rw [← natAbs_cast_real]; exact_mod_cast hf.2.2.1
          gcongr
        have hp2 : R15.peak D (R15Gram.shift q u⁻¹ - x / ((q : ℝ) ^ 2 * (x ^ 2 + y ^ 2))) ≤
            min 1 (2 * (q : ℝ) / (D * (2 : ℝ) ^ p.2)) := by
          refine (peak_unit_inv_le hDpos hK hqK hx' hf.2.1).trans (min_le_min le_rfl ?_)
          have hge : (2 : ℝ) ^ p.2 ≤ |(unitRep u⁻¹ : ℝ)| := by
            rw [← natAbs_cast_real]; exact_mod_cast hf.2.2.2.2.1
          gcongr
        have hp1_sq := pow_le_pow_left₀ (R15.peak_pos _ _).le hp1 2
        have hp2_sq := pow_le_pow_left₀ (R15.peak_pos _ _).le hp2 2
        refine hbd.trans ?_
        unfold C
        exact mul_le_mul (mul_le_mul_of_nonneg_left hp1_sq (by positivity)) hp2_sq
          (sq_nonneg _) (by positivity)
      · exact (le_of_not_gt hpos).trans (Set.indicator_nonneg (fun _ _ => hC_nn) _)
    refine hmono.trans ?_
    have hKq_nn : 0 ≤ K / (q : ℝ) := by positivity
    unfold g
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
      Real.volume_real_Icc_of_le (by linarith)]
    unfold C
    ring_nf
    exact le_rfl
  let F (k : ℕ) : ℝ := (2 : ℝ) ^ k * (min 1 ((2 * (q : ℝ) / D) / (2 : ℝ) ^ k)) ^ 2
  have hstep :
      (∑ p ∈ Finset.range L ×ˢ Finset.range L,
        ∑ u ∈ Shell p, ∫ x, R15Gram.mixedKernel s s q u y x) ≤
      ∑ p ∈ Finset.range L ×ˢ Finset.range L,
        (y * K * Z ^ 2 * (64 * K * (τ : ℝ) / (q : ℝ) ^ 2)) * F p.1 * F p.2 := by
    refine Finset.sum_le_sum fun p _ => ?_
    refine (Finset.sum_le_sum fun u hu => hunit_shell p u hu).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Shell p).card : ℝ) ≤ 32 * (τ : ℝ) * (2 : ℝ) ^ p.1 * (2 : ℝ) ^ p.2 / (q : ℝ) :=
      dyadic_unit_shell_card hK hqK hτ p.1 p.2
    refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq ?_
    unfold F
    have hd1 : 2 * (q : ℝ) / (D * (2 : ℝ) ^ p.1) = (2 * (q : ℝ) / D) / (2 : ℝ) ^ p.1 := by
      rw [div_div]
    have hd2 : 2 * (q : ℝ) / (D * (2 : ℝ) ^ p.2) = (2 * (q : ℝ) / D) / (2 : ℝ) ^ p.2 := by
      rw [div_div]
    rw [hd1, hd2]
    ring
  rw [sum_product_factor] at hstep
  refine (hsum_shells.trans hstep).trans ?_
  have hαpos : 0 < 2 * (q : ℝ) / D := by positivity
  have hdF : (∑ i ∈ Finset.range L, F i) ≤ 4 * (2 * (q : ℝ) / D) := dyadic_min_sq_sum_le hαpos L
  have hFnn : 0 ≤ ∑ i ∈ Finset.range L, F i := Finset.sum_nonneg fun _ _ => by unfold F; positivity
  calc
    y * K * Z ^ 2 * (64 * K * (τ : ℝ) / (q : ℝ) ^ 2) *
        (∑ i ∈ Finset.range L, F i) * (∑ j ∈ Finset.range L, F j)
        ≤ y * K * Z ^ 2 * (64 * K * (τ : ℝ) / (q : ℝ) ^ 2) *
            (4 * (2 * (q : ℝ) / D)) * (4 * (2 * (q : ℝ) / D)) := by gcongr
    _ = y * K * Z ^ 2 * (4096 * K * (τ : ℝ) / D ^ 2) := by
        field_simp [hqpos.ne', hDpos.ne']
        ring

private theorem fiber_sum_mixedKernel_le {s : ℍ → ℂ} {a b K Z D y : ℝ}
    {q τ : ℕ} [NeZero q] (ha : 0 < a) (hK : 1 ≤ K) (hba : b ≤ K ^ 2 * a) (hD : 1 ≤ D)
    (hs : PeakBound s a b Z D) (hy : y ∈ Set.Icc a b)
    (hτ : ∀ m : ℕ, 0 < m → m ≤ q ^ 2 → m.divisors.card ≤ τ) :
    (∑ u : (ZMod q)ˣ, ∫ x, R15Gram.mixedKernel s s q u y x) ≤
      y * K * Z ^ 2 *
        (80 * K ^ 2 * min ((q : ℝ)⁻¹) D⁻¹ + 4096 * K * (τ : ℝ) / D ^ 2) := by
  have hypos : 0 < y := ha.trans_le hy.1
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hDpos : 0 < D := by linarith
  by_cases hqK : (q : ℝ) < 4 * K
  · have hcard : (Fintype.card (ZMod q)ˣ : ℝ) ≤ (q : ℝ) := by
      have h1 : Fintype.card (ZMod q)ˣ ≤ Fintype.card (ZMod q) :=
        Fintype.card_le_of_injective (fun u : (ZMod q)ˣ => (u : ZMod q)) (fun _ _ h => Units.ext h)
      rw [ZMod.card q] at h1
      exact_mod_cast h1
    have hceil : ((⌈2 * K / (q : ℝ)⌉₊ : ℝ) + 1) ≤ 4 * K := by
      have h1 : (⌈2 * K / (q : ℝ)⌉₊ : ℝ) < 2 * K / (q : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : 2 * K / (q : ℝ) ≤ 2 * K := div_le_self (by positivity) (by exact_mod_cast NeZero.one_le)
      linarith
    have hunit (u : (ZMod q)ˣ) :
        (∫ x, R15Gram.mixedKernel s s q u y x) ≤
          y * K * Z ^ 2 * min (2 * K / (q : ℝ)) (16 * K / D) := by
      refine (single_unit_integral_le ha hK hba hD hs hy u).trans ?_
      refine mul_le_mul_of_nonneg_left (min_le_min le_rfl ?_) (by positivity)
      exact div_le_div_of_nonneg_right (by linarith) hDpos.le
    have hsum :
        (∑ u : (ZMod q)ˣ, ∫ x, R15Gram.mixedKernel s s q u y x) ≤
          (q : ℝ) * (y * K * Z ^ 2 * min (2 * K / (q : ℝ)) (16 * K / D)) := by
      refine (Finset.sum_le_sum fun u _ => hunit u).trans ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard (by positivity)
    have hmin : (q : ℝ) * min (2 * K / (q : ℝ)) (16 * K / D) ≤
        64 * K ^ 2 * min ((q : ℝ)⁻¹) D⁻¹ := by
      rw [mul_min_of_nonneg _ _ hqpos.le, mul_min_of_nonneg _ _ (by positivity)]
      refine min_le_min ?_ ?_
      · rw [mul_div_cancel₀ _ hqpos.ne']
        have h1 : (q : ℝ)⁻¹ ≥ (4 * K)⁻¹ := inv_anti₀ hqpos hqK.le
        have : 2 * K ≤ 64 * K ^ 2 * (4 * K)⁻¹ := by
          have : 64 * K ^ 2 * (4 * K)⁻¹ = 16 * K := by field_simp [show K ≠ 0 by linarith]; ring
          linarith
        nlinarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ 64 * K ^ 2 by positivity)]
      · calc
          (q : ℝ) * (16 * K / D) ≤ (4 * K) * (16 * K / D) := by gcongr
          _ = 64 * K ^ 2 * D⁻¹ := by ring
    refine hsum.trans ?_
    have hstep :
        (q : ℝ) * (y * K * Z ^ 2 * min (2 * K / (q : ℝ)) (16 * K / D)) =
          y * K * Z ^ 2 * ((q : ℝ) * min (2 * K / (q : ℝ)) (16 * K / D)) := by ring
    rw [hstep]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hnn1 : 0 ≤ min ((q : ℝ)⁻¹) D⁻¹ := le_min (by positivity) (by positivity)
    have hnn2 : 0 ≤ 4096 * K * (τ : ℝ) / D ^ 2 := by positivity
    nlinarith [sq_nonneg K]
  · push Not at hqK
    let SmallU := (Finset.univ : Finset (ZMod q)ˣ).filter
      (fun u => |(unitRep u : ℝ)| ≤ 2 * K ∨ |(unitRep u⁻¹ : ℝ)| ≤ 2 * K)
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun u : (ZMod q)ˣ => |(unitRep u : ℝ)| ≤ 2 * K ∨ |(unitRep u⁻¹ : ℝ)| ≤ 2 * K)]
    have hsub1 :
        (∑ u ∈ SmallU, ∫ x, R15Gram.mixedKernel s s q u y x) ≤
          y * K * Z ^ 2 * (80 * K ^ 2 * min ((q : ℝ)⁻¹) D⁻¹) := by
      have hceil1 : (⌈2 * K / (q : ℝ)⌉₊ : ℝ) + 1 ≤ 2 := by
        have hle1 : 2 * K / (q : ℝ) ≤ 1 := (div_le_one hqpos).mpr (by linarith)
        have hc1 : ⌈2 * K / (q : ℝ)⌉₊ ≤ 1 := Nat.ceil_le.mpr (by simpa using hle1)
        have hc1R : (⌈2 * K / (q : ℝ)⌉₊ : ℝ) ≤ 1 := by exact_mod_cast hc1
        linarith
      have heach (u : (ZMod q)ˣ) :
          (∫ x, R15Gram.mixedKernel s s q u y x) ≤
            y * K * Z ^ 2 * (8 * K * min ((q : ℝ)⁻¹) D⁻¹) := by
        refine (single_unit_integral_le ha hK hba hD hs hy u).trans ?_
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [mul_min_of_nonneg _ _ (by positivity)]
        refine min_le_min ?_ ?_
        · rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        · calc
            4 * ((⌈2 * K / (q : ℝ)⌉₊ : ℝ) + 1) / D ≤ 4 * 2 / D := by gcongr
            _ ≤ 8 * K * D⁻¹ := by rw [div_eq_mul_inv]; nlinarith [inv_nonneg.mpr hDpos.le]
      refine (Finset.sum_le_sum fun u _ => heach u).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      calc
        (SmallU.card : ℝ) * (y * K * Z ^ 2 * (8 * K * min ((q : ℝ)⁻¹) D⁻¹))
            ≤ (10 * K) * (y * K * Z ^ 2 * (8 * K * min ((q : ℝ)⁻¹) D⁻¹)) :=
          mul_le_mul_of_nonneg_right (small_rep_units_card hK)
            (mul_nonneg (by positivity) (mul_nonneg (by positivity) (le_min (by positivity) (by positivity))))
        _ = y * K * Z ^ 2 * (80 * K ^ 2 * min ((q : ℝ)⁻¹) D⁻¹) := by ring
    have hsub2 := fiber_sum_bigU_le ha hK hba hD hqK hs hy hτ
    linarith

/-- Separated `R15.costAt` bound for peak-bounded packets (ZERO log factors). -/
theorem costAt_peak_le {s : ℍ → ℂ} {a b K Z D : ℝ} {q τ : ℕ} [NeZero q]
    (ha : 0 < a) (hab : a ≤ b) (hK : 1 ≤ K) (hba : b ≤ K ^ 2 * a) (hD : 1 ≤ D)
    (hs : PeakBound s a b Z D)
    (hτ : ∀ m : ℕ, 0 < m → m ≤ q ^ 2 → m.divisors.card ≤ τ) :
    R15.costAt s s a b q ≤
      Real.log (b / a) * K * Z ^ 2 *
        (80 * K ^ 2 * min ((q : ℝ)⁻¹) D⁻¹ + 4096 * K * (τ : ℝ) / D ^ 2) := by
  have hbpos : 0 < b := ha.trans_le hab
  set W : ℝ := K * Z ^ 2 * (80 * K ^ 2 * min ((q : ℝ)⁻¹) D⁻¹ + 4096 * K * (τ : ℝ) / D ^ 2)
  have hf (u : (ZMod q)ˣ) := R15Gram.mixed_orbital_integrable ha hs.cont hs.cont hs.supp hs.supp u
  unfold R15.costAt
  rw [← integral_finsetSum _ (fun u _ => hf u)]
  have hint_inv : IntegrableOn (fun y : ℝ => W * y⁻¹) (Set.Icc a b) := by
    have hcont : ContinuousOn (fun y : ℝ => W * y⁻¹) (Set.Icc a b) :=
      continuousOn_const.mul (continuousOn_id.inv₀ fun y hy => (ha.trans_le hy.1).ne')
    exact hcont.integrableOn_Icc
  have hle :
      (∫ y in Set.Icc a b, ∑ u : (ZMod q)ˣ, (y ^ 2)⁻¹ * ∫ x, R15Gram.mixedKernel s s q u y x) ≤
        ∫ y in Set.Icc a b, W * y⁻¹ := by
    refine integral_mono_ae (integrable_finsetSum _ (fun u _ => hf u)) hint_inv ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    have hypos : 0 < y := ha.trans_le hy.1
    rw [← Finset.mul_sum]
    have hfib : (∑ u : (ZMod q)ˣ, ∫ x, R15Gram.mixedKernel s s q u y x) ≤ y * W := by
      have h := fiber_sum_mixedKernel_le ha hK hba hD hs hy hτ
      exact h.trans_eq (by unfold W; ring)
    refine (mul_le_mul_of_nonneg_left hfib (by positivity)).trans_eq ?_
    field_simp [hypos.ne']
  refine hle.trans_eq ?_
  rw [integral_const_mul]
  have hlog : (∫ y in Set.Icc a b, y⁻¹) = Real.log (b / a) := by
    have h1 : (∫ y in Set.Icc a b, y⁻¹) = ∫ y in a..b, y⁻¹ := by
      rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo,
        integral_Icc_eq_integral_Ioo]
    rw [h1]
    have hderiv : ∀ y ∈ Set.uIcc a b, HasDerivAt Real.log y⁻¹ y := by
      intro y hy
      rw [Set.uIcc_of_le hab] at hy
      exact Real.hasDerivAt_log (ha.trans_le hy.1).ne'
    have hint : IntervalIntegrable (fun y : ℝ => y⁻¹) volume a b := by
      have hcont : ContinuousOn (fun y : ℝ => y⁻¹) (Set.uIcc a b) :=
        continuousOn_id.inv₀ fun y hy => by
          rw [Set.uIcc_of_le hab] at hy
          exact (ha.trans_le hy.1).ne'
      exact hcont.intervalIntegrable
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
      Real.log_div hbpos.ne' ha.ne']
  rw [hlog]
  unfold W
  ring

/-! ### 5. Harmonic sum and single-level / level-averaged off-diagonal bounds -/

private theorem inv_succ_le_log_div (k : ℕ) (hk : 1 ≤ k) :
    ((k + 1 : ℕ) : ℝ)⁻¹ ≤ Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk1pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hk1pos hkpos)
  refine le_trans ?_ h1
  push_cast
  field_simp [hkpos.ne', (show (k : ℝ) + 1 ≠ 0 by linarith)]
  ring_nf
  exact le_rfl

theorem harmonic_sum_le (M : ℕ) :
    (∑ k ∈ Finset.Icc 1 M, ((k : ℝ)⁻¹)) ≤ 1 + Real.log (max 1 (M : ℝ)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    cases M with
    | zero => simp
    | succ m =>
      have hM : 1 ≤ m + 1 := Nat.succ_pos m
      have hIcc : Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have hmax1 : max (1 : ℝ) ((m + 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) :=
        max_eq_right (by exact_mod_cast hM)
      have hmax2 : max (1 : ℝ) ((m + 2 : ℕ) : ℝ) = ((m + 2 : ℕ) : ℝ) :=
        max_eq_right (by exact_mod_cast (show 1 ≤ m + 2 by omega))
      rw [hmax1] at ih
      rw [hmax2]
      have hstep := inv_succ_le_log_div (m + 1) hM
      have hlog_add :
          Real.log (((m + 1 : ℕ) : ℝ)) + Real.log (((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) =
            Real.log (((m + 2 : ℕ) : ℝ)) := by
        rw [← Real.log_mul (by positivity) (by positivity), mul_div_cancel₀ _ (by positivity)]
      linarith

/-- Single-level off-diagonal bound for any peak-bounded packet `s`. -/
theorem off_peak_le (N : ℕ) [NeZero N] {s : ℍ → ℂ} {a b K Z D : ℝ} {τ : ℕ}
    (ha : 0 < a) (hab : a ≤ b) (hK : 1 ≤ K) (hba : b ≤ K ^ 2 * a) (hD : 1 ≤ D)
    (hs : PeakBound s a b Z D)
    (hτ : ∀ m : ℕ, 0 < m → m ≤ ⌊1 / a⌋₊ ^ 2 → m.divisors.card ≤ τ) :
    R15.off N s s a b ≤
      Real.log (b / a) * K * Z ^ 2 * (N : ℝ)⁻¹ *
        (80 * K ^ 2 * (1 + Real.log (max 1 (1 / (a * (N : ℝ))))) +
          4096 * K * (τ : ℝ) / (a * D ^ 2)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hlog_nn : 0 ≤ Real.log (b / a) := Real.log_nonneg ((one_le_div ha).mpr hab)
  have hZ := hs.hZ
  set M : ℕ := ⌊1 / (a * (N : ℝ))⌋₊
  have hq_le_a (q : R13Mass.EisensteinDenominator N) (hq : q ∈ R15Gram.moduli N a) :
      q.val ≤ ⌊1 / a⌋₊ := Nat.le_floor ((R15Gram.mem_moduli q).mp hq)
  have hstep :
      R15.off N s s a b ≤
        Real.log (b / a) * K * Z ^ 2 *
          ∑ q ∈ R15Gram.moduli N a,
            (80 * K ^ 2 * (q.val : ℝ)⁻¹ + 4096 * K * (τ : ℝ) / D ^ 2) := by
    unfold R15.off
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun q hq => ?_
    let : NeZero q.val := ⟨q.property.1.ne'⟩
    have hτq : ∀ m : ℕ, 0 < m → m ≤ q.val ^ 2 → m.divisors.card ≤ τ := fun m hm hmq =>
      hτ m hm (hmq.trans (Nat.pow_le_pow_left (hq_le_a q hq) 2))
    refine (costAt_peak_le ha hab hK hba hD hs hτq).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)) le_rfl
  refine hstep.trans ?_
  have hsum_inv :
      (∑ q ∈ R15Gram.moduli N a, (q.val : ℝ)⁻¹) ≤
        (N : ℝ)⁻¹ * (1 + Real.log (max 1 (1 / (a * (N : ℝ))))) := by
    let φ (q : R13Mass.EisensteinDenominator N) : ℕ := q.val / N
    have hq_eq (q : R13Mass.EisensteinDenominator N) : N * φ q = q.val :=
      Nat.mul_div_cancel' q.property.2
    have hinj : Set.InjOn φ (R15Gram.moduli N a : Set (R13Mass.EisensteinDenominator N)) := by
      intro q _ r _ hqr
      exact Subtype.ext (by rw [← hq_eq q, hqr, hq_eq r])
    have hmem (q : R13Mass.EisensteinDenominator N) (hq : q ∈ R15Gram.moduli N a) :
        φ q ∈ Finset.Icc 1 M := by
      refine Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd q.property.1 q.property.2) (NeZero.pos N), ?_⟩
      apply Nat.le_floor
      rw [div_mul_eq_div_div, le_div_iff₀' hNpos, ← Nat.cast_mul, hq_eq]
      exact (R15Gram.mem_moduli q).mp hq
    have hrew :
        (∑ q ∈ R15Gram.moduli N a, (q.val : ℝ)⁻¹) =
          (N : ℝ)⁻¹ * ∑ k ∈ (R15Gram.moduli N a).image φ, ((k : ℝ)⁻¹) := by
      rw [Finset.sum_image hinj, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [← hq_eq q, Nat.cast_mul, mul_inv]
    rw [hrew]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmem)
      (fun _ _ _ => by positivity)).trans ?_
    refine (harmonic_sum_le M).trans ?_
    have hMf : (M : ℝ) ≤ 1 / (a * (N : ℝ)) := Nat.floor_le (by positivity)
    gcongr
  have hcard : ((R15Gram.moduli N a).card : ℝ) ≤ 1 / (a * (N : ℝ)) := by
    let φ (q : R13Mass.EisensteinDenominator N) : ℕ := q.val / N
    have hq_eq (q : R13Mass.EisensteinDenominator N) : N * φ q = q.val :=
      Nat.mul_div_cancel' q.property.2
    have hle : (R15Gram.moduli N a).card ≤ (Finset.Icc 1 M).card := by
      refine Finset.card_le_card_of_injOn φ ?_ ?_
      · intro q hq
        refine Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd q.property.1 q.property.2) (NeZero.pos N), ?_⟩
        apply Nat.le_floor
        rw [div_mul_eq_div_div, le_div_iff₀' hNpos, ← Nat.cast_mul, hq_eq]
        exact (R15Gram.mem_moduli q).mp hq
      · intro q _ r _ hqr
        exact Subtype.ext (by rw [← hq_eq q, hqr, hq_eq r])
    have hIcc : (Finset.Icc 1 M).card = M := by rw [Nat.card_Icc]; omega
    rw [hIcc] at hle
    exact (Nat.cast_le.mpr hle).trans (Nat.floor_le (by positivity))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  have h1 :
      80 * K ^ 2 * ∑ q ∈ R15Gram.moduli N a, (q.val : ℝ)⁻¹ +
        ((R15Gram.moduli N a).card : ℝ) * (4096 * K * (τ : ℝ) / D ^ 2) ≤
      (N : ℝ)⁻¹ * (80 * K ^ 2 * (1 + Real.log (max 1 (1 / (a * (N : ℝ))))) +
        4096 * K * (τ : ℝ) / (a * D ^ 2)) := by
    calc
      80 * K ^ 2 * ∑ q ∈ R15Gram.moduli N a, (q.val : ℝ)⁻¹ +
          ((R15Gram.moduli N a).card : ℝ) * (4096 * K * (τ : ℝ) / D ^ 2)
          ≤ 80 * K ^ 2 * ((N : ℝ)⁻¹ * (1 + Real.log (max 1 (1 / (a * (N : ℝ)))))) +
              (1 / (a * (N : ℝ))) * (4096 * K * (τ : ℝ) / D ^ 2) := by
        exact add_le_add (mul_le_mul_of_nonneg_left hsum_inv (by positivity))
          (mul_le_mul_of_nonneg_right hcard (by positivity))
      _ = (N : ℝ)⁻¹ * (80 * K ^ 2 * (1 + Real.log (max 1 (1 / (a * (N : ℝ))))) +
            4096 * K * (τ : ℝ) / (a * D ^ 2)) := by
        field_simp [hNpos.ne', ha.ne', (show D ≠ 0 by linarith)]
  calc
    Real.log (b / a) * K * Z ^ 2 *
        (80 * K ^ 2 * ∑ q ∈ R15Gram.moduli N a, (q.val : ℝ)⁻¹ +
          ((R15Gram.moduli N a).card : ℝ) * (4096 * K * (τ : ℝ) / D ^ 2))
        ≤ Real.log (b / a) * K * Z ^ 2 *
            ((N : ℝ)⁻¹ * (80 * K ^ 2 * (1 + Real.log (max 1 (1 / (a * (N : ℝ))))) +
              4096 * K * (τ : ℝ) / (a * D ^ 2))) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := by ring

/-! ### 6. Pascadi (2024) single-level & level-averaged sparse-Fourier exceptional Maass sieves -/

/-- Universal height-ratio constant `K₀ = exp 9` covering `[lowHeight d J, highHeight d J]`
(and even `[lowHeight d J, 2 * highHeight d J]`). -/
def heightK : ℝ := Real.exp 9

theorem one_le_heightK : 1 ≤ heightK := by
  unfold heightK; exact Real.one_le_exp (by norm_num)

theorem highHeight_le_heightK_sq {d J : ℝ} (hd : 0 < d) (hJ : 0 < J) :
    highHeight d J ≤ heightK ^ 2 * lowHeight d J := by
  unfold highHeight lowHeight heightK
  have h1 : (2 : ℝ) * Real.exp 8 ≤ Real.exp 9 ^ 2 * Real.exp (-8) := by
    have he2 : (4 : ℝ) ≤ Real.exp 2 := by
      have h := Real.add_one_le_exp (1 : ℝ)
      have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) (by linarith : (2 : ℝ) ≤ Real.exp 1) 2
      rw [← Real.exp_nat_mul] at hsq
      norm_num at hsq ⊢
      exact hsq
    have hmul : Real.exp 9 ^ 2 * Real.exp (-8) = Real.exp 2 * Real.exp 8 := by
      rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    rw [hmul]
    nlinarith [Real.exp_pos 8]
  rw [div_eq_mul_inv, div_eq_mul_inv, show (2 * Real.pi * J)⁻¹ = 2 * (4 * Real.pi * J)⁻¹ by
    field_simp [Real.pi_pos.ne', hJ.ne']; ring]
  have hnn : 0 ≤ d * (4 * Real.pi * J)⁻¹ := by positivity
  nlinarith [mul_le_mul_of_nonneg_right h1 hnn]

theorem two_highHeight_le_heightK_sq {d J : ℝ} (hd : 0 < d) (hJ : 0 < J) :
    2 * highHeight d J ≤ heightK ^ 2 * lowHeight d J := by
  unfold highHeight lowHeight heightK
  have h1 : (4 : ℝ) * Real.exp 8 ≤ Real.exp 9 ^ 2 * Real.exp (-8) := by
    have he2 : (4 : ℝ) ≤ Real.exp 2 := by
      have h := Real.add_one_le_exp (1 : ℝ)
      have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) (by linarith : (2 : ℝ) ≤ Real.exp 1) 2
      rw [← Real.exp_nat_mul] at hsq
      norm_num at hsq ⊢
      exact hsq
    have hmul : Real.exp 9 ^ 2 * Real.exp (-8) = Real.exp 2 * Real.exp 8 := by
      rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    rw [hmul]
    nlinarith [Real.exp_pos 8]
  rw [div_eq_mul_inv, div_eq_mul_inv, show (2 * Real.pi * J)⁻¹ = 2 * (4 * Real.pi * J)⁻¹ by
    field_simp [Real.pi_pos.ne', hJ.ne']; ring]
  have hnn : 0 ≤ d * (4 * Real.pi * J)⁻¹ := by positivity
  nlinarith [mul_le_mul_of_nonneg_right h1 hnn]

/-- Single-level Pascadi (2024) sparse-Fourier exceptional Maass large sieve (Theorem 1.2):
for any sequence `c` whose packet at height scale `small / Y` obeys `PeakBound _ _ _ Z D`,
the `Y^(2σ)`-weighted exceptional spectral sum is bounded by
`C₀ * (‖c‖₂² + (Z² / N) * (1 + log(max 1 (4π Y J / (small * e^{-8} * N))) + τ * Y J / D²))`. -/
theorem sparse_single_level_sieve {ι : Type} [Fintype ι] {N : ℕ} [NeZero N]
    {ε : ℤ} (hε : ε ≠ 0) {f : ι → ℍ → ℂ} {B : ι → ℕ → ℂ} {σ : ι → ℝ}
    (hf : maassFamily N f) (he : ∀ i, whittakerTable (f i) ε (B i) (exceptionalK (σ i)))
    (hσ : ∀ i, 0 ≤ σ i ∧ σ i ≤ 1 / 3)
    {Y J Z D : ℝ} (hY : 1 ≤ Y) {S : Finset ℕ} (hJ : freqBox S J) (hD : 1 ≤ D)
    {τ : ℕ} (c : ℕ → ℂ)
    (hpeak : PeakBound
      (R15Gram.packet (-ε) (R15Spec.profile 0 (R15Spec.small / Y)) S c)
      (lowHeight (R15Spec.small / Y) J) (highHeight (R15Spec.small / Y) J) Z D)
    (hτ : ∀ m : ℕ, 0 < m → m ≤ ⌊1 / lowHeight (R15Spec.small / Y) J⌋₊ ^ 2 →
      m.divisors.card ≤ τ) :
    (∑ i, Y ^ (2 * σ i) * ‖amplitude B S c i‖ ^ 2) ≤
      (exceptionalMinimum ^ 2)⁻¹ *
        (17 * coeffSq S c +
          17 * heightK * Z ^ 2 * (N : ℝ)⁻¹ *
            (80 * heightK ^ 2 *
                (1 + Real.log (max 1 (1 / (lowHeight (R15Spec.small / Y) J * (N : ℝ))))) +
              4096 * heightK * (τ : ℝ) / (lowHeight (R15Spec.small / Y) J * D ^ 2))) := by
  have hd : 0 < R15Spec.small / Y := div_pos R15Spec.small_pos (by linarith)
  have hJpos : 0 < J := by linarith [hJ.1]
  obtain ⟨ha, hab, hlog⟩ := R15Gram.heights hd hJpos
  have hgram := exceptional_weighted_le_gram hε hf he hσ hY hJ c
  refine hgram.trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by have := exceptionalMinimum_pos; positivity)
  refine add_le_add le_rfl ?_
  have hoff := off_peak_le N ha hab one_le_heightK (highHeight_le_heightK_sq hd hJpos) hD hpeak hτ
  refine hoff.trans ?_
  have hZ := hpeak.hZ
  have hKnn : 0 ≤ heightK := by unfold heightK; positivity
  have hRnn : 0 ≤ (80 * heightK ^ 2 *
      (1 + Real.log (max 1 (1 / (lowHeight (R15Spec.small / Y) J * (N : ℝ))))) +
      4096 * heightK * (τ : ℝ) / (lowHeight (R15Spec.small / Y) J * D ^ 2)) := by
    have hlognn : 0 ≤ Real.log (max 1 (1 / (lowHeight (R15Spec.small / Y) J * (N : ℝ)))) :=
      Real.log_nonneg (le_max_left _ _)
    positivity
  gcongr

/-- Level-averaged Pascadi (2024) sparse-Fourier exceptional Maass large sieve (Theorem 2.2):
averaging over any finite set of positive levels `L`, gaining the reciprocal sum `∑_{N ∈ L} N⁻¹`
(which is `≤ 2` for `L ⊆ [Q, 2Q]`) with NO extra divisor factor! -/
theorem sparse_level_avg_sieve (L : Finset ℕ) (hL : ∀ N ∈ L, 0 < N)
    {ε : ℤ} (hε : ε ≠ 0)
    (ι : ℕ → Type) [∀ N, Fintype (ι N)]
    (f : ∀ N, ι N → ℍ → ℂ) (B : ∀ N, ι N → ℕ → ℂ) (σ : ∀ N, ι N → ℝ)
    (hf : ∀ N ∈ L, maassFamily N (f N))
    (he : ∀ N ∈ L, ∀ i, whittakerTable (f N i) ε (B N i) (exceptionalK (σ N i)))
    (hσ : ∀ N ∈ L, ∀ i, 0 ≤ σ N i ∧ σ N i ≤ 1 / 3)
    {Y J Z D : ℝ} (hY : 1 ≤ Y) {S : Finset ℕ} (hJ : freqBox S J) (hD : 1 ≤ D)
    {τ : ℕ} (c : ℕ → ℂ)
    (hpeak : PeakBound
      (R15Gram.packet (-ε) (R15Spec.profile 0 (R15Spec.small / Y)) S c)
      (lowHeight (R15Spec.small / Y) J) (highHeight (R15Spec.small / Y) J) Z D)
    (hτ : ∀ m : ℕ, 0 < m → m ≤ ⌊1 / lowHeight (R15Spec.small / Y) J⌋₊ ^ 2 →
      m.divisors.card ≤ τ) :
    (∑ N ∈ L, ∑ i, Y ^ (2 * σ N i) * ‖amplitude (B N) S c i‖ ^ 2) ≤
      (exceptionalMinimum ^ 2)⁻¹ *
        (17 * (L.card : ℝ) * coeffSq S c +
          17 * heightK * Z ^ 2 * (∑ N ∈ L, (N : ℝ)⁻¹) *
            (80 * heightK ^ 2 *
                (1 + Real.log (max 1 (1 / lowHeight (R15Spec.small / Y) J))) +
              4096 * heightK * (τ : ℝ) / (lowHeight (R15Spec.small / Y) J * D ^ 2))) := by
  have hd : 0 < R15Spec.small / Y := div_pos R15Spec.small_pos (by linarith)
  have hJpos : 0 < J := by linarith [hJ.1]
  have ha : 0 < lowHeight (R15Spec.small / Y) J := (R15Gram.heights hd hJpos).1
  set a := lowHeight (R15Spec.small / Y) J
  have hstep :
      (∑ N ∈ L, ∑ i, Y ^ (2 * σ N i) * ‖amplitude (B N) S c i‖ ^ 2) ≤
        ∑ N ∈ L, (exceptionalMinimum ^ 2)⁻¹ *
          (17 * coeffSq S c +
            17 * heightK * Z ^ 2 * (N : ℝ)⁻¹ *
              (80 * heightK ^ 2 * (1 + Real.log (max 1 (1 / a))) +
                4096 * heightK * (τ : ℝ) / (a * D ^ 2))) := by
    refine Finset.sum_le_sum fun N hN => ?_
    have hNpos : 0 < N := hL N hN
    let : NeZero N := ⟨hNpos.ne'⟩
    refine (sparse_single_level_sieve hε (hf N hN) (he N hN) (hσ N hN) hY hJ hD c hpeak hτ).trans ?_
    refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_)
      (by have := exceptionalMinimum_pos; positivity)
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNpos
    have hdiv : 1 / (a * (N : ℝ)) ≤ 1 / a := by
      rw [div_mul_eq_div_div]
      exact div_le_self (by positivity) hN1
    have hlog : Real.log (max 1 (1 / (a * (N : ℝ)))) ≤ Real.log (max 1 (1 / a)) :=
      Real.log_le_log (by positivity) (max_le_max le_rfl hdiv)
    have hZ := hpeak.hZ
    have hKnn : 0 ≤ heightK := by unfold heightK; positivity
    gcongr
  refine hstep.trans_eq ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.sum_mul, ← Finset.mul_sum]
  ring

end Bfi47Spec.Sparse
end
