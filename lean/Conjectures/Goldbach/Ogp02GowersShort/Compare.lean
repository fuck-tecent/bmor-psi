import Conjectures.Goldbach.Ogp02GowersShort.DualStep
import Conjectures.Goldbach.Ogp02GowersShort.Transport

noncomputable section
namespace OGPWindow.High
open Finset
open scoped BigOperators Classical

theorem sum_zero {X N : ℕ} [NeZero N] (hx : X < N) (f : ℕ → ℂ) (F : ZMod N → ℂ) :
    ∑ x : ZMod N, zeroMod X f x * F x =
      ∑ n ∈ Ioc 0 X, extZero f n * F (n : ZMod N) := by
  let S := (univ : Finset (ZMod N)).filter (fun x => 1 ≤ x.val ∧ x.val ≤ X)
  have hs : ∀ x : ZMod N, x ∈ S ↔ 1 ≤ x.val ∧ x.val ≤ X :=
    fun x => mem_filter.trans (and_iff_right (mem_univ _))
  rw [← sum_subset (subset_univ S) (f := fun x => zeroMod X f x * F x) (by
    intro x _ hh
    rw [hs] at hh
    rw [zeroMod, ite_eq_right hh, zero_mul])]
  refine sum_nbij' ZMod.val (fun n => (n : ZMod N))
    (fun x h => mem_Ioc.mpr ((hs x).mp h)) ?_ (fun _ _ => ZMod.natCast_zmod_val _)
    (fun n h => ZMod.val_natCast_of_lt ((mem_Ioc.mp h).2.trans_lt hx)) ?_
  · intro n hn
    rw [hs, ZMod.val_natCast_of_lt ((mem_Ioc.mp hn).2.trans_lt hx)]
    exact mem_Ioc.mp hn
  · intro x hh
    have hv := (hs x).mp hh
    rw [zeroMod, ite_eq_left hv, ext_pos hv.1, ZMod.natCast_zmod_val]

theorem cube_sum {s X N : ℕ} [NeZero N] (hx : X < N) {D : ℝ} (hd : 0 < D)
    {f : ℕ → ℂ} (hn : 1 / D ≤ ‖cube s (zeroMod (R := N) X f)‖) :
    (X : ℝ) / D ≤ ‖∑ n ∈ Ioc 0 X, extZero f n *
      dual s (zeroMod (R := N) X f) (n : ZMod N)‖ := by
  rw [cube_dual, expect_eq_sum_div_card, card_univ, ZMod.card, sum_zero hx, norm_div,
    Complex.norm_natCast] at hn
  have hn' := (le_div_iff₀ (by exact_mod_cast NeZero.pos N : (0 : ℝ) < N)).mp hn
  rw [one_div, inv_mul_eq_div] at hn'
  exact (div_le_div_of_nonneg_right (by exact_mod_cast hx.le) hd.le).trans hn'

theorem cube_small {s X N : ℕ} [NeZero N] (hs : 2 ≤ s) (hx : 1 ≤ X) (hn : 4 * X < N)
    {f : ℕ → ℂ} (hf : B f) :
    ‖cube s (zeroMod (R := N) X f)‖ ≤ U s X f := by
  have hcard : ((cubes s X).card : ℝ) ≤ (N : ℝ) ^ (s + 1) := by
    have h1 : B (fun _ => 1) := by constructor <;> simp
    have hw : ‖cube s (zeroMod (R := N) X (fun _ => 1))‖ ≤ 1 :=
      av_one (fun _ _ => av_one (fun _ _ => full_one (zeroMod_bound h1) _ _ _))
    rw [cube_ratio, ← transfer_card hs hx hn, norm_div, norm_pow, Complex.norm_natCast,
      Complex.norm_natCast] at hw
    have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
    exact (div_le_one (by positivity)).mp hw
  rw [cube_ratio, ← transfer hs hx hn, norm_div, norm_pow, Complex.norm_natCast]
  have hpos : (0 : ℝ) < (cubes s X).card := by exact_mod_cast card_pos.mpr (cubes_nonempty s hx)
  have hw := div_le_div_of_nonneg_left (norm_nonneg (total s X f)) hpos hcard
  rw [← U_pow] at hw
  exact hw.trans (pow_le_of_le_one (U_nonneg _ _ _) (U_le_one hx hf) (by positivity))

theorem cube_large {s X : ℕ} [NeZero (5 * X)] (hs : 2 ≤ s) (hx : 1 ≤ X)
    {f : ℕ → ℂ} {η d : ℝ} (hp : 0 < η) (hh : η ≤ U s X f)
    (hd : (5 * ((s : ℝ) + 1)) ^ (s + 1) ≤ d) :
    1 / (d / η ^ (2 ^ s : ℕ)) ≤ ‖cube s (zeroMod (R := 5 * X) X f)‖ := by
  have hx' : (0 : ℝ) < X := by exact_mod_cast hx
  have hpos : 0 < (5 * ((s : ℝ) + 1)) ^ (s + 1) := by positivity
  rw [cube_ratio, ← transfer hs hx (by omega : 4 * X < 5 * X), norm_div, norm_pow,
    Complex.norm_natCast, Nat.cast_mul, Nat.cast_ofNat]
  refine (one_div_le_one_div_of_le (by positivity)
    (div_le_div_of_nonneg_right hd (by positivity))).trans ?_
  rw [le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) (large_total hx hp.le hh)
  rw [mul_pow, mul_pow, div_pow]
  field_simp

end OGPWindow.High
