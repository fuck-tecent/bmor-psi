import Conjectures.Goldbach.AlgfWaringGaussianFiveOddPrimeSquaresConjecture.FiniteFourier
import Conjectures.Goldbach.AlgfWaringGaussianFiveOddPrimeSquaresConjecture.LinearSums
import Conjectures.Goldbach.AlgfWaringGaussianFiveOddPrimeSquaresConjecture.Foundations

section

/-!
# Small complex frequencies and one-dimensional geometric sums

For |t| ≤ 1/4 there is no wrap-around on the real torus.  A line sum
is bounded both by its length and by a reciprocal of |t|.
-/

namespace GaussianFive.Arch
open Finset Real GaussianInt
open scoped Classical
noncomputable section

def interval (X : ℕ) (k : ℤ) : Finset ℤ :=
  Icc (max (-(X:ℤ)) (-X-k)) (min (X:ℤ) (X-k))

theorem mem_interval {X : ℕ} {k j : ℤ} :
    j ∈ interval X k ↔ j.natAbs ≤ X ∧ (j+k).natAbs ≤ X := by
  rw [interval, Finset.mem_Icc]
  omega

theorem interval_card {X : ℕ} (hX : 1 ≤ (X:ℝ)) (k : ℤ) :
    ((interval X k).card : ℝ) ≤ 3 * X := by
  have h : interval X k ⊆ Icc (-(X:ℤ)) (X:ℤ) := by
    intro i hi
    have := (mem_interval.mp hi).1
    rw [Finset.mem_Icc]
    omega
  refine le_trans (Nat.cast_le.mpr (Finset.card_le_card h)) ?_
  rw [Minor.row_card]
  push_cast
  linarith

def lin (t : ℝ) (n : ℤ) : ℂ :=
  Complex.exp ((2 * (Real.pi : ℂ) * Complex.I) * ((t * n : ℝ) : ℂ))

theorem lin_norm (t : ℝ) (n : ℤ) : ‖lin t n‖ = 1 := by
  rw [lin, Complex.norm_exp]
  simp

theorem lin_succ (t : ℝ) (n : ℤ) : lin t (n+1) = lin t 1 * lin t n := by
  simp only [lin, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem lin_sum_Icc (t : ℝ) (a b : ℤ) :
    ‖lin t 1 - 1‖ * ‖∑ n ∈ Icc a b, lin t n‖ ≤ 2 := by
  let F : ℕ → ℂ := fun n => lin t (a+n)
  let N := (b+1-a).toNat
  have h : (∑ n ∈ Icc a b, lin t n) = ∑ n ∈ Finset.range N, F n := by
    symm
    apply Finset.sum_bij (fun (n : ℕ) _ => a + (n:ℤ))
    · intro n hn
      rw [Finset.mem_range] at hn
      rw [Finset.mem_Icc]
      omega
    · intro i _ j _ hij
      omega
    · intro n hn
      rw [Finset.mem_Icc] at hn
      exact ⟨(n-a).toNat, Finset.mem_range.mpr (by omega), by omega⟩
    · intro n _
      rfl
  have ht (n : ℕ) : (lin t 1 - 1) * F n = F (n+1) - F n := by
    rw [sub_mul, one_mul]
    unfold F
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc, lin_succ]
  rw [h, ← norm_mul, Finset.mul_sum]
  simp_rw [ht]
  rw [Finset.sum_range_sub]
  exact (norm_sub_le _ _).trans (by simp only [F, lin_norm]; norm_num)

theorem lin_sum_length {X : ℕ} (hX : 1 ≤ (X:ℝ)) (k : ℤ) (t : ℝ) :
    ‖∑ n ∈ interval X k, lin t n‖ ≤ 3 * X := by
  refine (norm_sum_le _ _).trans ?_
  simp only [lin_norm, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact interval_card hX k

theorem lin_sum_freq (X : ℕ) (k : ℤ) {t : ℝ} (ht : |t| ≤ 1/4) :
    4 * |t| * ‖∑ n ∈ interval X k, lin t n‖ ≤ 2 := by
  have hround : round t = 0 := round_eq_zero_iff.mpr (by
    rw [abs_le] at ht
    exact ⟨by linarith, by linarith⟩)
  have h : 4 * |t| ≤ ‖lin t 1 - 1‖ := by simpa [hround, lin] using Minor.exp_lower t
  exact (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans (lin_sum_Icc t _ _)

def weight (m : ℤ) : ℝ := 1 / (1 + |(m : ℝ)|)

theorem weight_nonneg (m : ℤ) : 0 ≤ weight m := by unfold weight; positivity

theorem lin_sum_bound {X : ℕ} (hX : 1 ≤ (X:ℝ)) (k : ℤ) {t r : ℝ}
    (ht : |t| ≤ 1/4) (hr : 0 < r) (hrX : r * X ≤ 1/32) :
    ‖∑ n ∈ interval X k, lin t n‖ ≤ (2 / r) * weight (round (2*t/r)) := by
  let w := ‖∑ n ∈ interval X k, lin t n‖
  have hw : 0 ≤ w := norm_nonneg _
  have hn := lin_sum_length hX k t
  have hm := lin_sum_freq X k ht
  have he : |(round (2*t/r) : ℝ)| ≤ 2 * |t| / r + 1/2 := by
    have h := abs_sub_round (2*t/r)
    have he := abs_sub_abs_le_abs_sub ((round (2*t/r):ℝ)) (2*t/r)
    rw [abs_sub_comm] at h
    rw [abs_div, abs_mul, abs_of_pos hr, abs_of_pos (by norm_num : 0 < (2:ℝ))] at he
    linarith
  have ht' : r * (1 + |(round (2*t/r) : ℝ)|) ≤ 3/2 * r + 2 * |t| := by
    have hn := mul_le_mul_of_nonneg_left he hr.le
    rw [mul_add, mul_div_cancel₀ _ hr.ne'] at hn
    linarith
  change w ≤ _
  unfold weight
  rw [div_mul_div_comm, mul_one, le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left ht' hw).trans ?_
  have hwr : r*w ≤ r*(3*X) := mul_le_mul_of_nonneg_left hn hr.le
  change 4 * |t| * w ≤ 2 at hm
  linarith

theorem overlap_box (X : ℕ) (h : GaussianInt) :
    Minor.overlap (box X) h =
      ((interval X h.re) ×ˢ (interval X h.im)).map pairToG := by
  ext z
  rw [Minor.overlap, mem_filter, mem_box, mem_box, mem_map]
  constructor
  · rintro ⟨⟨h₁,h₂⟩,h₃,h₄⟩
    exact ⟨(z.re,z.im), mem_product.mpr ⟨mem_interval.mpr ⟨h₁,h₃⟩,
      mem_interval.mpr ⟨h₂,h₄⟩⟩,rfl⟩
  · rintro ⟨⟨i,j⟩,hi,rfl⟩
    obtain ⟨h₁,h₂⟩ := mem_interval.mp (mem_product.mp hi).1
    obtain ⟨h₃,h₄⟩ := mem_interval.mp (mem_product.mp hi).2
    exact ⟨⟨h₁,h₃⟩,h₂,h₄⟩

theorem lin_pair (ξ : ℂ) (i j : ℤ) :
    phase ξ (pairToG (i,j)) = lin ξ.re i * lin (-ξ.im) j := by
  change phase ξ (⟨i,j⟩ : GaussianInt) = _
  rw [phase, Complex.mul_re, GaussianInt.re_toComplex, GaussianInt.im_toComplex,
    lin, lin, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem overlap_lin (X : ℕ) (h : GaussianInt) (ξ : ℂ) :
    (∑ z ∈ Minor.overlap (box X) h, phase ξ z) =
      (∑ n ∈ interval X h.re, lin ξ.re n) * (∑ n ∈ interval X h.im, lin (-ξ.im) n) := by
  rw [overlap_box, Finset.sum_map, Finset.sum_product, Finset.sum_mul_sum]
  simp only [lin_pair]

end
end GaussianFive.Arch

end

section

/-! # Packing the small-frequency shifts into the integer grid. -/

namespace GaussianFive.Arch
open Finset Real GaussianInt
open scoped Classical
noncomputable section

def freq (β : ℂ) (h : GaussianInt) : ℂ := β * ((2 * h : GaussianInt) : ℂ)

def scaled (β : ℂ) (h : GaussianInt) : ℂ :=
  ((2/‖β‖ : ℝ) : ℂ) * freq β h

def pixel (β : ℂ) (h : GaussianInt) : GaussianInt :=
  ⟨round (scaled β h).re, round (-(scaled β h).im)⟩

theorem freq_norm (β : ℂ) (h : GaussianInt) : ‖freq β h‖ = ‖β‖ * (2 * ‖(h : ℂ)‖) := by
  rw [freq, GaussianInt.toComplex_mul, norm_mul, norm_mul, map_ofNat]
  norm_num

theorem scaled_norm {β : ℂ} (hb : β ≠ 0) (h : GaussianInt) :
    ‖scaled β h‖ = 4 * ‖(h : ℂ)‖ := by
  have hp := norm_pos_iff.mpr hb
  rw [scaled, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
    freq_norm]
  field_simp
  ring

theorem scaled_sub (β : ℂ) (h k : GaussianInt) :
    scaled β h - scaled β k = scaled β (h-k) := by
  simp only [scaled, freq, mul_sub, map_sub]

theorem pixel_re (β : ℂ) (h : GaussianInt) :
    (pixel β h).re = round (2 * (freq β h).re / ‖β‖) := by
  change round (scaled β h).re = _
  rw [scaled, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  congr 1
  ring

theorem pixel_im (β : ℂ) (h : GaussianInt) :
    (pixel β h).im = round (2 * (-(freq β h).im) / ‖β‖) := by
  change round (-(scaled β h).im) = _
  rw [scaled, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  congr 1
  ring

private theorem round_diff {x y : ℝ} (h : round x = round y) : |x-y| ≤ 1 := by
  have h₁ := abs_sub_round x
  have h₂ := abs_sub_round y
  rw [h, abs_le] at h₁
  rw [abs_le] at h₂
  rw [abs_le]
  constructor <;> linarith

theorem pixel_injective {β : ℂ} (hb : β ≠ 0) : Function.Injective (pixel β) := by
  intro h k he
  have h₁ : |(scaled β h).re - (scaled β k).re| ≤ 1 :=
    round_diff (congrArg Zsqrtd.re he)
  have h₂ : |-(scaled β h).im - (-(scaled β k).im)| ≤ 1 :=
    round_diff (congrArg Zsqrtd.im he)
  have hu := Complex.norm_le_abs_re_add_abs_im (scaled β h - scaled β k)
  rw [Complex.sub_re, Complex.sub_im, scaled_sub, scaled_norm hb] at hu
  rw [neg_sub_neg, abs_sub_comm] at h₂
  by_contra hne
  linarith [norm_one_le (sub_ne_zero.mpr hne)]

private theorem round_abs_bound (x : ℝ) : |(round x : ℝ)| ≤ |x| + 1/2 := by
  have h := abs_sub_abs_le_abs_sub (round x : ℝ) x
  rw [abs_sub_comm] at h
  linarith [abs_sub_round x]

theorem pixel_mem {X : ℕ} (hX : 1 ≤ (X:ℝ)) {β : ℂ} (hb : β ≠ 0)
    {h : GaussianInt} (hh : h ∈ box (2*X)) : pixel β h ∈ box (20*X) := by
  have hu := box_norm hh
  push_cast at hu
  have hs : ‖scaled β h‖ ≤ 16 * X := by rw [scaled_norm hb]; linarith
  rw [Minor.box_real, pixel, re_toComplex, im_toComplex]
  push_cast
  constructor
  · linarith [round_abs_bound (scaled β h).re, Complex.abs_re_le_norm (scaled β h)]
  · have hi := round_abs_bound (-(scaled β h).im)
    rw [abs_neg] at hi
    linarith [Complex.abs_im_le_norm (scaled β h)]

theorem weight_sum (N : ℕ) :
    (∑ i ∈ Icc (-(N:ℤ)) (N:ℤ), weight i) ≤ 1 + 2 * (harmonic N : ℝ) := by
  induction N with
  | zero => norm_num [weight]
  | succ n ih =>
    have he : Icc (-(n.succ : ℤ)) (n.succ : ℤ) =
        insert (n.succ:ℤ) (insert (-(n.succ:ℤ)) (Icc (-(n:ℤ)) (n:ℤ))) := by
      ext i
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [he, Finset.sum_insert (by simp only [mem_insert, mem_Icc]; omega),
      Finset.sum_insert (by rw [mem_Icc]; omega), harmonic_succ]
    have hw : weight (n.succ:ℤ) ≤ ((n:ℝ)+1)⁻¹ := by
      rw [weight, Int.cast_natCast, abs_of_nonneg (by positivity), ← one_div]
      push_cast
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    have hw' : weight (-(n.succ:ℤ)) = weight (n.succ:ℤ) := by
      rw [weight, weight, Int.cast_neg, abs_neg]
    rw [hw']
    push_cast at hw ⊢
    linarith

theorem weight_sum_log {X : ℕ} (hX : 1 ≤ (X:ℝ)) (hL : 1 ≤ Real.log X) :
    (∑ i ∈ Icc (-((20*X:ℕ):ℤ)) ((20*X:ℕ):ℤ), weight i) ≤ 50 * Real.log X := by
  apply (weight_sum _).trans
  have h := harmonic_le_one_add_log (20*X)
  rw [Nat.cast_mul, Real.log_mul (by norm_num) (by linarith)] at h
  push_cast at *
  linarith [Real.log_le_sub_one_of_pos (show 0 < (20:ℝ) by norm_num)]

def weight2 (z : GaussianInt) : ℝ := weight z.re * weight z.im

theorem pixel_sum {X : ℕ} (hX : 1 ≤ (X:ℝ)) (hL : 1 ≤ Real.log X)
    {β : ℂ} (hb : β ≠ 0) :
    (∑ h ∈ box (2*X), weight2 (pixel β h)) ≤ (50 * Real.log X)^2 := by
  rw [← Finset.sum_image (pixel_injective hb).injOn]
  have hsub : (box (2*X)).image (pixel β) ⊆ box (20*X) := by
    intro z hz
    obtain ⟨h,hh,rfl⟩ := mem_image.mp hz
    exact pixel_mem hX hb hh
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun _ _ _ => mul_nonneg (weight_nonneg _) (weight_nonneg _))).trans ?_
  rw [box, Finset.sum_map, Finset.sum_product]
  have hh := pow_le_pow_left₀ (Finset.sum_nonneg (fun i _ => weight_nonneg i))
    (weight_sum_log hX hL) 2
  rw [pow_two, Finset.sum_mul_sum] at hh
  exact hh

end
end GaussianFive.Arch

end

section

/-! # A two-dimensional Weyl estimate without wrap-around. -/

namespace GaussianFive.Arch
open Finset Real
open scoped Classical
noncomputable section

theorem overlap_bound {X : ℕ} (hX : 1 ≤ (X : ℝ)) {β : ℂ} (hb : β ≠ 0)
    (hsmall : ‖β‖ * X ≤ 1/32) {h : GaussianInt} (hh : h ∈ box (2*X)) :
    ‖∑ z ∈ Minor.overlap (box X) h, phase (freq β h) z‖ ≤
      (2 / ‖β‖)^2 * weight2 (pixel β h) := by
  have hξ : ‖freq β h‖ ≤ 1/4 := by
    rw [freq_norm]
    have hd := box_norm hh
    push_cast at hd
    nlinarith [mul_le_mul_of_nonneg_left hd (norm_nonneg β)]
  have hr := (Complex.abs_re_le_norm _).trans hξ
  have hi : |-(freq β h).im| ≤ 1/4 := by
    rw [abs_neg]
    exact (Complex.abs_im_le_norm _).trans hξ
  rw [overlap_lin, norm_mul, weight2, pixel_re, pixel_im]
  have hpos := norm_pos_iff.mpr hb
  have he := mul_le_mul (lin_sum_bound hX h.re hr hpos hsmall)
    (lin_sum_bound hX h.im hi hpos hsmall) (norm_nonneg _)
    (mul_nonneg (by positivity) (weight_nonneg _))
  exact he.trans_eq (by ring)

theorem plain_weyl {X : ℕ} (hX : 1 ≤ (X : ℝ)) (hL : 1 ≤ Real.log X)
    {β : ℂ} (hb : β ≠ 0) (hsmall : ‖β‖ * X ≤ 1/32) :
    ‖plainSum X β‖ ≤ 100 * Real.log X / ‖β‖ := by
  have hpos := norm_pos_iff.mpr hb
  have hl : 0 < Real.log X := by linarith
  have h : ‖plainSum X β‖ ^ 2 ≤
      ∑ h ∈ box (2*X), ‖∑ z ∈ Minor.overlap (box X) h, phase (freq β h) z‖ := by
    simpa only [plainSum, freq, one_mul, mul_one] using
      (Minor.quadratic_diff (X := X) (s := box X) (Finset.Subset.refl _) β 1)
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  refine (h.trans (Finset.sum_le_sum (fun h hh => overlap_bound hX hb hsmall hh))).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (pixel_sum hX hL hb) (sq_nonneg _)).trans_eq ?_
  ring

theorem plain_weyl_outer {X : ℕ} (hX : 1 ≤ (X : ℝ)) (hL : 1 ≤ Real.log X)
    {β : ℂ} (hsmall : ‖β‖ * X ≤ 1/32)
    (hlarge : Real.log X^18 / (X:ℝ)^2 < ‖β‖) :
    ‖plainSum X β‖ ≤ 100 * (X:ℝ)^2 / Real.log X^17 := by
  have hl : 0 < Real.log X := by linarith
  have hx : 0 < (X:ℝ) := by linarith
  have ht : 0 < Real.log X^18 / (X:ℝ)^2 := by positivity
  have hb := norm_pos_iff.mp (ht.trans hlarge)
  apply (plain_weyl hX hL hb hsmall).trans
  refine (div_le_div_of_nonneg_left (by positivity) ht hlarge.le).trans_eq ?_
  field_simp

end
end GaussianFive.Arch

end

section

/-! # Realness of the square-box sum and lower bounds at the origin. -/

namespace GaussianFive.Arch

open Finset Real
open scoped Classical ComplexConjugate
noncomputable section

theorem rotate_box {X : ℕ} {x : GaussianInt} (hx : x ∈ box X) : gi*x ∈ box X := by
  obtain ⟨ha,hb⟩ := mem_box.mp hx
  rw [mem_box, Zsqrtd.re_mul, Zsqrtd.im_mul]
  simpa [gi] using And.intro hb ha

theorem neg_box {X : ℕ} {x : GaussianInt} (hx : x ∈ box X) : -x ∈ box X := by
  simpa [mem_box] using hx

theorem conj_plainSum (X : ℕ) (β : ℂ) : conj (plainSum X β) = plainSum X β := by
  rw [plainSum, map_sum]
  apply Finset.sum_bij' (fun z _ => gi*z) (fun z _ => -(gi*z))
  · exact fun z hz => rotate_box hz
  · exact fun z hz => neg_box (rotate_box hz)
  · intro z _
    rw [← mul_assoc, ← pow_two, gi_sq, neg_one_mul, neg_neg]
  · intro z _
    rw [mul_neg, ← mul_assoc, ← pow_two, gi_sq, neg_one_mul, neg_neg]
  · intro z _
    rw [Minor.phase_conj, mul_pow, gi_sq, neg_one_mul, phase_neg]

theorem plainSum_im (X : ℕ) (β : ℂ) : (plainSum X β).im = 0 := by
  have he := congrArg Complex.im (conj_plainSum X β)
  rw [Complex.conj_im] at he
  linarith

theorem plainSum_real (X : ℕ) (β : ℂ) : plainSum X β = ((plainSum X β).re : ℂ) := by
  apply Complex.ext
  · rw [Complex.ofReal_re]
  · rw [plainSum_im, Complex.ofReal_im]

theorem small_phase {β : ℂ} {z : GaussianInt} (h : ‖β‖ * ‖(z:ℂ)‖ ≤ 1/16) :
    1/2 ≤ (phase β z).re := by
  have h₁ := (Complex.abs_re_le_norm _).trans (phase_close β z)
  rw [Complex.sub_re, Complex.one_re, abs_le] at h₁
  linarith

theorem small_plainSum (X : ℕ) {β : ℂ} (h : ‖β‖ * (X:ℝ)^2 ≤ 1/1000) :
    (X:ℝ)^2 ≤ (plainSum X β).re := by
  rw [plainSum, Complex.re_sum]
  calc
    _ ≤ ∑ _x ∈ box X, (1/2:ℝ) := by
      rw [sum_const, nsmul_eq_mul, box_card]
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) X]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro x hx
      apply small_phase
      rw [map_pow, norm_pow]
      have hh := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (box_norm hx) 2) (norm_nonneg β)
      linarith

def rawArch (X Y : ℕ) (z : GaussianInt) (β : ℂ) : ℂ :=
  plainSum X β ^ 4 * plainSum Y β * phase β (-z)

theorem rawArch_re (X Y : ℕ) (z : GaussianInt) (β : ℂ) :
    (rawArch X Y z β).re =
      (plainSum X β).re ^ 4 * (plainSum Y β).re * (phase β (-z)).re := by
  unfold rawArch
  calc
    _ = ((((plainSum X β).re : ℂ)^4 * ((plainSum Y β).re : ℂ)) * phase β (-z)).re := by
      rw [← plainSum_real, ← plainSum_real]
    _ = _ := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

theorem rawArch_norm (X Y : ℕ) (z : GaussianInt) (β : ℂ) :
    ‖rawArch X Y z β‖ = ‖plainSum X β‖ ^ 4 * ‖plainSum Y β‖ := by
  rw [rawArch, norm_mul, norm_mul, norm_pow, phase_norm, mul_one]

theorem rawArch_nonneg {X Y : ℕ} {z : GaussianInt} {β : ℂ}
    (hy : ‖β‖ * (Y:ℝ)^2 ≤ 1/1000) (hz : ‖β‖ * ‖(z:ℂ)‖ ≤ 1/16) :
    0 ≤ (rawArch X Y z β).re := by
  rw [rawArch_re]
  have hp : 1/2 ≤ (phase β (-z)).re := small_phase (by rw [map_neg,norm_neg]; exact hz)
  have h₁ := small_plainSum Y hy
  exact mul_nonneg (mul_nonneg (by positivity) ((sq_nonneg _).trans h₁)) (by linarith)

theorem rawArch_lower {X Y : ℕ} {z : GaussianInt} {β : ℂ}
    (hx : ‖β‖ * (X:ℝ)^2 ≤ 1/1000) (hy : ‖β‖ * (Y:ℝ)^2 ≤ 1/1000)
    (hz : ‖β‖ * ‖(z:ℂ)‖ ≤ 1/16) :
    (X:ℝ)^8 * (Y:ℝ)^2 * (1/2) ≤ (rawArch X Y z β).re := by
  rw [rawArch_re, show (X:ℝ)^8 = ((X:ℝ)^2)^4 by ring]
  have hp : 1/2 ≤ (phase β (-z)).re := small_phase (by rw [map_neg,norm_neg]; exact hz)
  have h₁ := small_plainSum X hx
  have h₂ := small_plainSum Y hy
  exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ (sq_nonneg _) h₁ 4) h₂ (sq_nonneg _)
    (by positivity)) hp (by norm_num) (mul_nonneg (by positivity) ((sq_nonneg _).trans h₂))

theorem offset_mem {W : GaussianInt} [NeZero W] {r : ℝ} {h : GaussianInt} :
    h ∈ disc (r * ‖(W:ℂ)‖) ↔ ‖offset W h‖ ≤ r := by
  rw [mem_disc, offset, norm_div, div_le_iff₀
    (norm_pos_iff.mpr (gaussian_cast_ne_zero (NeZero.ne W)))]

theorem disc_mono {a b : ℝ} (h : a ≤ b) : disc a ⊆ disc b :=
  fun _ ht => mem_disc.mpr ((mem_disc.mp ht).trans h)

end
end GaussianFive.Arch

end

section

/-! # Fourth moment and the outer part of the principal arc. -/

namespace GaussianFive.Arch
open Finset Real
open scoped Classical
noncomputable section

theorem disc_proj_inj {W : GaussianInt} [NeZero W] {r : ℝ} (hr : r ≤ 1/4)
    {s : Finset GaussianInt} (hs : s ⊆ disc (r*‖(W:ℂ)‖)) :
    Set.InjOn (proj W) (s : Set GaussianInt) := by
  intro x hx y hy hxy
  by_contra hne
  have h := dvd_norm_le (sub_ne_zero.mpr hne) (proj_eq_iff.mp hxy)
  rw [GaussianInt.toComplex_sub] at h
  have h₁ := norm_pos_iff.mpr (gaussian_cast_ne_zero (NeZero.ne W))
  have h₂ := (norm_sub_le (x:ℂ) (y:ℂ)).trans
    (add_le_add (mem_disc.mp (hs hx)) (mem_disc.mp (hs hy)))
  nlinarith

theorem plain_moment_grid {W : GaussianInt} [NeZero W] {r : ℝ} (hr : r ≤ 1/4)
    {s : Finset GaussianInt} (hs : s ⊆ disc (r*‖(W:ℂ)‖)) (X : ℕ) :
    ∑ h ∈ s, ‖plainSum X (offset W h)‖^4 ≤
      ∑ a : Residue W, ‖squareWave (box X) (fun _ => 1) (center W a)‖^4 := by
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ (s.image (proj W))) (fun _ _ _ => by positivity))
  rw [Finset.sum_image (disc_proj_inj hr hs)]
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro h _
  simp only [plainSum, squareWave, one_mul, center_mem_phase (rfl : proj W h = proj W h), offset]

def MomentBound (C : ℝ) : Prop :=
  ∀ (X : ℕ), 1 ≤ Real.log X → ∀ W : GaussianInt, ∀ [NeZero W],
    16*(X:ℝ)^2 < ‖(W:ℂ)‖ → ∀ r : ℝ, r ≤ 1/4 → ∀ s : Finset GaussianInt,
      s ⊆ disc (r*‖(W:ℂ)‖) →
      ∑ h ∈ s, ‖plainSum X (offset W h)‖^4 ≤
        ‖(W:ℂ)‖^2 * (C * (X:ℝ)^4 * Real.log X^3)

theorem exists_moment : ∃ C : ℝ, 0 < C ∧ MomentBound C := by
  obtain ⟨C,hC,h⟩ := gap_energy
  refine ⟨C,hC,?_⟩
  intro X hL W _ hW r hr s hs
  apply (plain_moment_grid hr hs X).trans
  refine (wave_fourth (Finset.Subset.refl (box X)) (f := fun _ => 1)
    (M := 1) (fun _ _ => by simp) W hW).trans ?_
  rw [one_pow, mul_one]
  exact mul_le_mul_of_nonneg_left (h X hL _ (Finset.Subset.refl _)) (by positivity)

private theorem cubic_linear {x y L : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hL : 0 < L) :
    x^3*y ≤ x^4/L^10 + L^30*y^4 := by
  rcases le_total x (L^10*y) with h | h
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx h 3) hy).trans_eq ?_
    ring
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    rw [le_div_iff₀ (by positivity)]
    convert mul_le_mul_of_nonneg_left h (pow_nonneg hx 3) using 1 <;> ring

theorem outer_mixed {X Y : ℕ} {W : GaussianInt} [NeZero W] {r C : ℝ}
    (hc : 0 < C) (hC : MomentBound C) (hX : 1 ≤ (X:ℝ)) (hL : 1 ≤ Real.log X)
    (hY : 1 ≤ Real.log Y) (hYX : Y ≤ X) (hy : (Y:ℝ) ≤ X / (Real.log X)^10)
    (hW : 16*(X:ℝ)^2 < ‖(W:ℂ)‖) (hr : r ≤ 1/4)
    {s : Finset GaussianInt} (hs : s ⊆ disc (r*‖(W:ℂ)‖)) :
    ∑ h ∈ s, ‖plainSum X (offset W h)‖^3 * ‖plainSum Y (offset W h)‖ ≤
      2 * C * ‖(W:ℂ)‖^2 * (X:ℝ)^4 / (Real.log X)^7 := by
  have hl : 0 < Real.log X := by linarith
  have hx := hC X hL W hW r hr s hs
  have hW' : 16*(Y:ℝ)^2 < ‖(W:ℂ)‖ := lt_of_le_of_lt (by gcongr) hW
  have h₁ : 0 < (Y:ℝ) := by
    by_contra! hn
    have hz : (Y:ℝ) = 0 := le_antisymm hn (by positivity)
    rw [hz, Real.log_zero] at hY
    linarith
  have h₂ : Real.log Y ≤ Real.log X := Real.log_le_log h₁ (by exact_mod_cast hYX)
  have ht : (∑ h ∈ s, ‖plainSum Y (offset W h)‖^4) ≤
      ‖(W:ℂ)‖^2 * (C * ((X:ℝ)/Real.log X^10)^4 * Real.log X^3) := by
    apply (hC Y hY W hW' r hr s hs).trans
    have : 0 < Real.log Y := by linarith
    gcongr
  refine (Finset.sum_le_sum (fun h _ => cubic_linear
    (norm_nonneg (plainSum X (offset W h))) (norm_nonneg (plainSum Y (offset W h))) hl)).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum]
  refine (add_le_add (div_le_div_of_nonneg_right hx (pow_nonneg hl.le 10))
    (mul_le_mul_of_nonneg_left ht (pow_nonneg hl.le 30))).trans_eq ?_
  field_simp
  ring

theorem outer_integral {X Y : ℕ} {W : GaussianInt} [NeZero W] {r C : ℝ}
    (hc : 0 < C) (hC : MomentBound C) (hX : 1 ≤ (X:ℝ)) (hL : 1 ≤ Real.log X)
    (hY : 1 ≤ Real.log Y) (hYX : Y ≤ X) (hy : (Y:ℝ) ≤ X / (Real.log X)^10)
    (hW : 16*(X:ℝ)^2 < ‖(W:ℂ)‖) (hr : r * X ≤ 1/32)
    {s : Finset GaussianInt} (hs : s ⊆ disc (r*‖(W:ℂ)‖))
    (hout : ∀ h ∈ s, Real.log X^18 / (X:ℝ)^2 < ‖offset W h‖) (z : GaussianInt) :
    ‖∑ h ∈ s, rawArch X Y z (offset W h)‖ ≤
      200 * C * ‖(W:ℂ)‖^2 * (X:ℝ)^6 / Real.log X^24 := by
  have hl : 0 < Real.log X := by linarith
  have hr' : r ≤ 1/4 := by nlinarith
  have hmix := outer_mixed hc hC hX hL hY hYX hy hW hr' hs
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ h ∈ s, (100 * (X:ℝ)^2 / Real.log X^17) *
        (‖plainSum X (offset W h)‖^3 * ‖plainSum Y (offset W h)‖) := by
      apply Finset.sum_le_sum
      intro h hh
      rw [rawArch_norm, show (4:ℕ) = 3+1 by rfl, pow_succ]
      have hb := mul_le_mul_of_nonneg_right (offset_mem.mp (hs hh))
        (Nat.cast_nonneg (α := ℝ) X)
      have hu := plain_weyl_outer hX hL (hb.trans hr) (hout h hh)
      rw [mul_comm (_^3), mul_assoc]
      exact mul_le_mul_of_nonneg_right hu (by positivity)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      refine (mul_le_mul_of_nonneg_left hmix
        (by positivity : 0 ≤ 100 * (X:ℝ)^2 / Real.log X^17)).trans_eq ?_
      field_simp
      ring

end
end GaussianFive.Arch

end

section

/-! # Positive mass on the small disc and control of the surrounding annulus. -/

namespace GaussianFive.Arch
open Finset Real
open scoped Classical
noncomputable section

def innerRadius (X : ℕ) : ℝ := 1 / 1000 / (X:ℝ)^2

def midRadius (X : ℕ) : ℝ := Real.log X^18 / (X:ℝ)^2

theorem inner_le_mid {X : ℕ} (hL : 1 ≤ Real.log X) :
    innerRadius X ≤ midRadius X :=
  div_le_div_of_nonneg_right ((show (1:ℝ)/1000 ≤ 1 by norm_num).trans
    (one_le_pow₀ hL)) (sq_nonneg _)

theorem middle_lower {X Y : ℕ} {z W : GaussianInt} [NeZero W]
    (hX : 1 ≤ (X:ℝ)) (hL : 1 ≤ Real.log X)
    (hY : (X:ℝ) ≤ 2 * Y * Real.log X^10)
    (hy : midRadius X * (Y:ℝ)^2 ≤ 1/1000)
    (hz : midRadius X * ‖(z:ℂ)‖ ≤ 1/16)
    {s : Finset GaussianInt} (hsub : disc (innerRadius X * ‖(W:ℂ)‖) ⊆ s)
    (hmid : ∀ h ∈ s, ‖offset W h‖ ≤ midRadius X) :
    1/32000000 * ‖(W:ℂ)‖^2 * (X:ℝ)^6 / Real.log X^20 ≤
      (∑ h ∈ s, rawArch X Y z (offset W h)).re := by
  have hx : 0 < (X:ℝ) := by linarith
  have hl : 0 < Real.log X := by linarith
  have hg : (X:ℝ)/(2 * Real.log X^10) ≤ (Y:ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hp (h : GaussianInt) (hh : h ∈ s) :
      ‖offset W h‖ * (Y:ℝ)^2 ≤ 1/1000 ∧ ‖offset W h‖ * ‖(z:ℂ)‖ ≤ 1/16 :=
    ⟨(mul_le_mul_of_nonneg_right (hmid h hh) (sq_nonneg _)).trans hy,
     (mul_le_mul_of_nonneg_right (hmid h hh) (norm_nonneg _)).trans hz⟩
  rw [Complex.re_sum]
  calc
    _ = (innerRadius X * ‖(W:ℂ)‖)^2 / 4 *
        ((X:ℝ)^8 * ((X:ℝ)/(2 * Real.log X^10))^2 * (1/2)) := by
      unfold innerRadius
      field_simp
      ring
    _ ≤ (innerRadius X * ‖(W:ℂ)‖)^2 / 4 * ((X:ℝ)^8 * (Y:ℝ)^2 * (1/2)) := by
      gcongr
    _ ≤ ∑ _h ∈ disc (innerRadius X * ‖(W:ℂ)‖), (X:ℝ)^8 * (Y:ℝ)^2 * (1/2) := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (disc_lower (by unfold innerRadius; positivity))
        (by positivity)
    _ ≤ ∑ h ∈ disc (innerRadius X * ‖(W:ℂ)‖), (rawArch X Y z (offset W h)).re := by
      apply Finset.sum_le_sum
      intro h hh
      have hh' := (le_div_iff₀ (by positivity : 0 < (X:ℝ)^2)).mp (offset_mem.mp hh)
      exact rawArch_lower hh' (hp h (hsub hh)).1 (hp h (hsub hh)).2
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro h hh _
      exact rawArch_nonneg (hp h hh).1 (hp h hh).2

theorem outer_small {X : ℕ} {C t : ℝ} (hl : 0 < Real.log X)
    (hC : 64000000 * 200 * C ≤ Real.log X^4) :
    200 * C * t^2 * (X:ℝ)^6 / Real.log X^24 ≤
      1/64000000 * t^2 * (X:ℝ)^6 / Real.log X^20 := by
  calc
    _ = (64000000 * 200 * C) * (1/64000000 * t^2 * (X:ℝ)^6 / Real.log X^24) := by ring
    _ ≤ (Real.log X^4) * (1/64000000 * t^2 * (X:ℝ)^6 / Real.log X^24) :=
      mul_le_mul_of_nonneg_right hC (by positivity)
    _ = _ := by field_simp

theorem split_bound {X Y : ℕ} {z W : GaussianInt} [NeZero W] {r C : ℝ}
    (hc : 0 < C) (hC : MomentBound C) (hX : 1 ≤ (X:ℝ)) (hL : 1 ≤ Real.log X)
    (hY : 1 ≤ Real.log Y) (hYX : Y ≤ X) (hy : (Y:ℝ) ≤ X / (Real.log X)^10)
    (hW : 16*(X:ℝ)^2 < ‖(W:ℂ)‖) (hr : r * X ≤ 1/32)
    (hy' : (X:ℝ) ≤ 2 * Y * Real.log X^10)
    (hm : midRadius X * (Y:ℝ)^2 ≤ 1/1000)
    (hz : midRadius X * ‖(z:ℂ)‖ ≤ 1/16) (hr' : midRadius X ≤ r)
    (hbig : 64000000 * 200 * C ≤ Real.log X^4) :
    1/64000000 * ‖(W:ℂ)‖^2 * (X:ℝ)^6 / Real.log X^20 ≤
      (∑ h ∈ disc (r * ‖(W:ℂ)‖), rawArch X Y z (offset W h)).re := by
  let S := disc (r * ‖(W:ℂ)‖)
  let P := fun h : GaussianInt => midRadius X < ‖offset W h‖
  have hi : disc (innerRadius X * ‖(W:ℂ)‖) ⊆ S.filter (fun h => ¬P h) := by
    intro h hh
    have h₁ := (offset_mem.mp hh).trans (inner_le_mid hL)
    exact mem_filter.mpr ⟨offset_mem.mpr (h₁.trans hr'), not_lt.mpr h₁⟩
  have hmid := middle_lower hX hL hy' hm hz hi
    (fun _ hh => le_of_not_gt (mem_filter.mp hh).2)
  have hout := outer_integral hc hC hX hL hY hYX hy hW hr (filter_subset P S)
    (fun _ hh => (mem_filter.mp hh).2) z
  have hneg := (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans
    (hout.trans (outer_small (by linarith) hbig)))
  rw [← sum_filter_add_sum_filter_not S P, Complex.add_re]
  have he : 1/32000000 * ‖(W:ℂ)‖^2 * (X:ℝ)^6 / Real.log X^20 =
      2 * (1/64000000 * ‖(W:ℂ)‖^2 * (X:ℝ)^6 / Real.log X^20) := by ring
  rw [he] at hmid
  linarith only [hmid,hneg]

end
end GaussianFive.Arch

end

section

/-! # Uniform positivity of the discrete singular integral for a fixed target. -/

namespace GaussianFive
open Finset Real Filter
open scoped Classical
noncomputable section

namespace Arch

theorem midRadius_small {X Y : ℕ} (hX : 1 ≤ (X:ℝ)) (hL : 1000 ≤ Real.log X)
    (hy : (Y:ℝ) ≤ X / Real.log X^10) : midRadius X * (Y:ℝ)^2 ≤ 1/1000 := by
  have hx : 0 < (X:ℝ) := by linarith
  have hl : 0 < Real.log X := by linarith
  calc
    _ ≤ midRadius X * ((X:ℝ) / Real.log X^10)^2 := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hy 2)
        (by unfold midRadius; positivity)
    _ = 1 / Real.log X^2 := by unfold midRadius; field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)

theorem midRadius_phase {X : ℕ} {z : GaussianInt} (hX : 1 ≤ (X:ℝ))
    (hz : 16 * ‖(z:ℂ)‖ * Real.log X^18 ≤ X) :
    midRadius X * ‖(z:ℂ)‖ ≤ 1/16 := by
  unfold midRadius
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

theorem majorRadius_small {X A : ℕ} (hX : 1 ≤ (X:ℝ))
    (hr : 32 * Real.log X^A ≤ X) : Real.log X^A / (X:ℝ)^2 * X ≤ 1/32 := by
  have hx : 0 < (X:ℝ) := by linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hr hx.le]

end Arch

open Arch in
theorem arch_lower (z : GaussianInt) (A : ℕ) (hA : 20 ≤ A) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop, ∀ W : GaussianInt, ∀ [NeZero W],
      ‖(z:ℂ)‖ + 20 * (X:ℝ)^2 < ‖(W:ℂ)‖ →
      c * ‖(W:ℂ)‖^2 * (X:ℝ)^6 / Real.log X^20 ≤
        (∑ h ∈ disc (Real.log X^A / (X:ℝ)^2 * ‖(W:ℂ)‖),
          plainSum X ((h:ℂ)/W)^4 * plainSum (smallX X) ((h:ℂ)/W) *
            phase ((h:ℂ)/W) (-z)).re := by
  obtain ⟨C,hc,hC⟩ := exists_moment
  refine ⟨1/64000000, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ), log_large 1000, log_large (64000000 * 200 * C),
    log_power_small 32 A, log_power_small (16 * ‖(z:ℂ)‖) 18, smallX_props,
    smallX_grows.eventually (log_large 1)] with X hx hl hbig hr hz hsmall hY
  intro W inst hw
  have hX : 1 ≤ (X:ℝ) := by exact_mod_cast hx
  have hL : 1 ≤ Real.log X := by linarith
  have hW : 16 * (X:ℝ)^2 < ‖(W:ℂ)‖ := by
    linarith [sq_nonneg (X:ℝ),norm_nonneg (z:ℂ)]
  obtain ⟨_,hYX,hy',hy₁,_⟩ := hsmall
  have hy := (le_div_iff₀ (by positivity : 0 < Real.log X^10)).mpr hy₁
  have hm : midRadius X ≤ Real.log X^A / (X:ℝ)^2 :=
    div_le_div_of_nonneg_right (pow_le_pow_right₀ hL (by omega : 18 ≤ A)) (sq_nonneg _)
  exact split_bound hc hC hX hL hY hYX hy hW (majorRadius_small hX hr) hy'
    (midRadius_small hX hl hy) (midRadius_phase hX hz) hm
    (hbig.trans (by simpa only [pow_one] using pow_le_pow_right₀ hL (by decide : 1 ≤ 4)))

end
end GaussianFive

end
