import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.EtaCheckDefs

/-!
Soundness of the coordinate tests, independently of how the approximations
to individual powers are computed. All bounds are first multiplied by the
fixed denominator, so no division is needed in the certificates.
-/

namespace CesOsc.EtaCheck

open Fixed Weighted

private lemma abs_sub_nat (a b : ℕ) : |(a : ℝ) - b| = (Nat.dist a b : ℝ) := by
  rcases le_total b a with h | h
  · rw [Nat.dist_eq_sub_of_le_right h, Nat.cast_sub h,
      abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
  · rw [abs_sub_comm, Nat.dist_eq_sub_of_le h, Nat.cast_sub h,
      abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]

private lemma abs_scaled (k b a : ℕ) :
    (S k : ℝ) * |v k b a| = (Nat.dist a b : ℝ) := by
  have hs := cast_S_pos k
  rw [v, abs_div, abs_of_pos hs, mul_div_cancel₀ _ hs.ne', abs_sub_nat]

private lemma coordinate_upper (k : ℕ) (q : Quad) :
    (S k : ℝ) * ‖value k q‖ ≤ ((Nat.dist q.rp q.rn + Nat.dist q.ip q.ineg : ℕ) : ℝ) := by
  refine (mul_le_mul_of_nonneg_left (Complex.norm_le_abs_re_add_abs_im (value k q))
    (cast_S_pos k).le).trans_eq ?_
  rw [mul_add, Nat.cast_add]
  exact congrArg₂ (· + ·) (abs_scaled k q.rn q.rp) (abs_scaled k q.ineg q.ip)

private lemma coordinate_lower (k : ℕ) (q : Quad) :
    ((max (Nat.dist q.rp q.rn) (Nat.dist q.ip q.ineg) : ℕ) : ℝ) ≤
      (S k : ℝ) * ‖value k q‖ := by
  rw [Nat.cast_max, ← abs_scaled k q.rn q.rp, ← abs_scaled k q.ineg q.ip]
  exact max_le
    (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm (value k q)) (cast_S_pos k).le)
    (mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm (value k q)) (cast_S_pos k).le)

private lemma add_powers {i j : ℕ} (h : i ≤ j) :
    (2 : ℝ)^i + 2^j ≤ 2^(j + 1) := by
  rw [pow_succ, mul_two]
  exact add_le_add_left (pow_le_pow_right₀ (by norm_num) h) _

/-- The truncation budget and all rounding errors together consume at most
`2^303` units at precision `k`, after division by the polynomial denominator. -/
private lemma combined_error {d n k b : ℕ} {z a : ℂ} {q : Quad}
    (hn : n ≤ 4096) (ht : 2 ^ b * S k ≤ 2 ^ 296 * d)
    (he : ‖(d : ℂ) * z - a‖ ≤ 2 ^ b)
    (hr : ‖a - value k q‖ ≤ (n : ℝ) * d * 2 ^ 290 / S k) :
    (S k : ℝ) * ‖(d : ℂ) * z - value k q‖ ≤ 2 ^ 303 * (d : ℝ) := by
  have hs := cast_S_pos k
  have ht' : (S k : ℝ) * 2 ^ b ≤ 2 ^ 296 * (d : ℝ) := by
    rw [mul_comm]
    exact_mod_cast ht
  have hn' : (n : ℝ) ≤ 4096 := by exact_mod_cast hn
  calc
    _ ≤ (S k : ℝ) * (2 ^ b + (n : ℝ) * d * 2 ^ 290 / S k) :=
      mul_le_mul_of_nonneg_left
        ((norm_sub_le_norm_sub_add_norm_sub _ a _).trans (add_le_add he hr)) hs.le
    _ = (S k : ℝ) * 2 ^ b + (n : ℝ) * d * 2 ^ 290 := by
      rw [mul_add, mul_div_cancel₀ _ hs.ne']
    _ ≤ 2 ^ 296 * (d : ℝ) + 4096 * (d : ℝ) * 2 ^ 290 := by gcongr
    _ = (2 ^ 296 + 4096 * 2 ^ 290) * (d : ℝ) := by rw [add_mul, mul_right_comm 4096]
    _ ≤ 2 ^ 303 * (d : ℝ) := by
      rw [show (4096 : ℝ) = 2 ^ 12 by norm_num, ← pow_add]
      exact mul_le_mul_of_nonneg_right (add_powers (i := 296) (j := 302) (by decide))
        (Nat.cast_nonneg d)

theorem upperTest_sound {d n k b : ℕ} {z a : ℂ} {q : Quad} (hd : 0 < d)
    (hn : n ≤ 4096) (he : ‖(d : ℂ) * z - a‖ ≤ 2 ^ b)
    (hr : ‖a - value k q‖ ≤ (n : ℝ) * d * 2 ^ 290 / S k)
    (h : upperTest d k b q = true) : ‖z‖ ≤ (2 : ℝ)^320 / S k := by
  obtain ⟨ht, hq⟩ := of_decide_eq_true h
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hs := cast_S_pos k
  have herr := combined_error hn ht he hr
  have hv : (S k : ℝ) * ‖value k q‖ ≤ 2 ^ 319 * (d : ℝ) :=
    (coordinate_upper k q).trans (by exact_mod_cast hq)
  apply (le_div_iff₀ hs).mpr
  apply (mul_le_mul_iff_left₀ hd').mp
  calc
    _ = (S k : ℝ) * ‖(d : ℂ) * z‖ := by rw [norm_mul, Complex.norm_natCast]; ring
    _ ≤ (S k : ℝ) * (‖(d : ℂ) * z - value k q‖ + ‖value k q‖) :=
      mul_le_mul_of_nonneg_left (norm_le_norm_sub_add _ _) hs.le
    _ ≤ 2 ^ 303 * (d : ℝ) + 2 ^ 319 * (d : ℝ) := by
      rw [mul_add]
      exact add_le_add herr hv
    _ ≤ 2 ^ 320 * (d : ℝ) := by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (add_powers (i := 303) (j := 319) (by decide)) hd'.le

private lemma lower_scaled {a d s z : ℝ} (hd : 0 < d) (hs : 0 < s)
    (hp : 2 * (2 ^ 64 * a) ≤ s) (h : d * s ≤ 2 ^ 64 * (a * d + s * (d * z))) :
    1 / (2 : ℝ)^65 ≤ z := by
  apply (mul_le_mul_iff_right₀ (mul_pos hd hs)).mp
  linarith only [h, mul_le_mul_of_nonneg_left hp hd.le]

theorem lowerTest_sound {d n k b : ℕ} {z a : ℂ} {q : Quad} (hd : 0 < d)
    (hk : 512 ≤ k) (hn : n ≤ 4096) (he : ‖(d : ℂ) * z - a‖ ≤ 2 ^ b)
    (hr : ‖a - value k q‖ ≤ (n : ℝ) * d * 2 ^ 290 / S k)
    (h : lowerTest d k b q = true) : 1 / (2 : ℝ)^65 ≤ ‖z‖ := by
  obtain ⟨ht, hq⟩ := of_decide_eq_true h
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hs := cast_S_pos k
  have herr := combined_error hn ht he hr
  have hv : (d : ℝ) * S k ≤ 2 ^ 64 * ((S k : ℝ) * ‖value k q‖) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (coordinate_lower k q) (by positivity))
    exact_mod_cast hq
  have hu : (S k : ℝ) * ‖value k q‖ ≤
      2 ^ 303 * (d : ℝ) + (S k : ℝ) * ((d : ℝ) * ‖z‖) := by
    have hv' := mul_le_mul_of_nonneg_left (norm_le_norm_sub_add (value k q) ((d : ℂ) * z)) hs.le
    rw [mul_add, norm_sub_rev, norm_mul, Complex.norm_natCast] at hv'
    exact hv'.trans (add_le_add_left herr _)
  have hp : (2 : ℝ) * (2 ^ 64 * 2 ^ 303) ≤ S k := by
    rw [← pow_add, ← pow_succ', S, Nat.cast_pow, Nat.cast_ofNat]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  exact lower_scaled hd' hs hp (hv.trans (mul_le_mul_of_nonneg_left hu (by positivity)))

end CesOsc.EtaCheck
