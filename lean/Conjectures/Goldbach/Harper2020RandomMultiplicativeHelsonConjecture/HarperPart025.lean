import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart013
import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart015
import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart021
import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart023

/- Copyright (c) 2026 Christopher Atherfold, Maxim Gerspach, Jad Hamdan.
Released under the Apache License, Version 2.0 (repository LICENSE).
Source: https://github.com/MaximGerspach/low-moments-extended-rademacher
Revision cc21674259519107483483117f4e7fc042c5ad7b. Adapted to the 4.36 library. -/

/- Source: RMF.Probability.Chaining -/
section HarperUnit107
open Finset MeasureTheory

namespace RMF

noncomputable def netApprox (r : ℝ) (ℓ : ℕ) (h : ℝ) : ℝ := ⌊h * 4 ^ ℓ / r⌋₊ * (r / 4 ^ ℓ)

lemma netApprox_le {r h : ℝ} (hr : 0 < r) (h0 : 0 ≤ h) (ℓ : ℕ) : netApprox r ℓ h ≤ h := by
  have hp : (0 : ℝ) < 4 ^ ℓ := by positivity
  have hfl : (⌊h * 4 ^ ℓ / r⌋₊ : ℝ) ≤ h * 4 ^ ℓ / r := Nat.floor_le (by positivity)
  unfold netApprox
  rw [← le_div_iff₀ (by positivity : (0 : ℝ) < r / 4 ^ ℓ)]
  calc (⌊h * 4 ^ ℓ / r⌋₊ : ℝ) ≤ h * 4 ^ ℓ / r := hfl
    _ = h / (r / 4 ^ ℓ) := by field_simp

lemma sub_netApprox_lt {r h : ℝ} (hr : 0 < r) (ℓ : ℕ) :
    h - netApprox r ℓ h < r / 4 ^ ℓ := by
  have hp : (0 : ℝ) < 4 ^ ℓ := by positivity
  have hfl : h * 4 ^ ℓ / r < ⌊h * 4 ^ ℓ / r⌋₊ + 1 := Nat.lt_floor_add_one _
  have hkey : h < netApprox r ℓ h + r / 4 ^ ℓ := by
    unfold netApprox
    rw [show (⌊h * 4 ^ ℓ / r⌋₊ : ℝ) * (r / 4 ^ ℓ) + r / 4 ^ ℓ
        = ((⌊h * 4 ^ ℓ / r⌋₊ : ℝ) + 1) * (r / 4 ^ ℓ) by ring,
      ← div_lt_iff₀ (by positivity : (0 : ℝ) < r / 4 ^ ℓ)] at *
    calc h / (r / 4 ^ ℓ) = h * 4 ^ ℓ / r := by field_simp
      _ < (⌊h * 4 ^ ℓ / r⌋₊ : ℝ) + 1 := hfl
  linarith

lemma netApprox_zero_eq {r h : ℝ} (hr : 0 < r) (hh : h < r) :
    netApprox r 0 h = 0 := by
  have hfl : ⌊h * 4 ^ (0 : ℕ) / r⌋₊ = 0 := by
    refine Nat.floor_eq_zero.2 ?_
    rw [pow_zero, mul_one, div_lt_one hr]
    exact hh
  unfold netApprox
  rw [hfl]
  simp

lemma netApprox_index_lt {r h : ℝ} (hr : 0 < r) (h0 : 0 ≤ h) (hh : h < r) (ℓ : ℕ) :
    ⌊h * 4 ^ ℓ / r⌋₊ < 4 ^ ℓ := by
  have hnn : (0 : ℝ) ≤ h * 4 ^ ℓ / r := by positivity
  refine (Nat.floor_lt hnn).2 ?_
  rw [div_lt_iff₀ hr]
  push_cast
  nlinarith [pow_pos (by norm_num : (0 : ℝ) < 4) ℓ]

lemma exists_mul_le_of_sum_le {L : ℕ} {a w : ℕ → ℝ} {u : ℝ} (hu : 0 < u)
    (hwsum : ∑ ℓ ∈ Finset.range L, w ℓ ≤ 1)
    (ha : u ≤ ∑ ℓ ∈ Finset.range L, a ℓ) :
    ∃ ℓ ∈ Finset.range L, u * w ℓ ≤ a ℓ := by
  by_contra hcon
  have hcon' : ∀ ℓ ∈ Finset.range L, a ℓ < u * w ℓ := by
    intro ℓ hℓ
    by_contra h
    exact hcon ⟨ℓ, hℓ, not_lt.1 h⟩
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp only [Finset.range_zero, Finset.sum_empty] at ha
    linarith
  have hne : (Finset.range L).Nonempty := Finset.nonempty_range_iff.2 hL.ne'
  have hlt : ∑ ℓ ∈ Finset.range L, a ℓ < ∑ ℓ ∈ Finset.range L, u * w ℓ :=
    Finset.sum_lt_sum_of_nonempty hne hcon'
  have heq : ∑ ℓ ∈ Finset.range L, u * w ℓ = u * ∑ ℓ ∈ Finset.range L, w ℓ :=
    (Finset.mul_sum _ _ _).symm
  nlinarith [hu.le]

lemma netApprox_succ_parent (r h : ℝ) (ℓ : ℕ) :
    netApprox r ℓ h = ((⌊h * 4 ^ (ℓ + 1) / r⌋₊ / 4 : ℕ) : ℝ) * (r / 4 ^ ℓ) := by
  have hrw : h * 4 ^ ℓ / r = (h * 4 ^ (ℓ + 1) / r) / ((4 : ℕ) : ℝ) := by
    push_cast
    rw [pow_succ]
    ring
  unfold netApprox
  rw [hrw, Nat.floor_div_natCast]

lemma sum_chainWeight_le (L : ℕ) :
    ∑ ℓ ∈ Finset.range L, (1 / 4 : ℝ) * (3 / 4) ^ ℓ ≤ 1 := by
  have hkey : (1 / 4 : ℝ) * (((3 / 4 : ℝ) ^ L - 1) / ((3 / 4 : ℝ) - 1)) = 1 - (3 / 4 : ℝ) ^ L := by
    field_simp
    ring
  rw [← Finset.mul_sum, geom_sum_eq (by norm_num : (3 / 4 : ℝ) ≠ 1), hkey]
  have hp : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ L := by positivity
  linarith

lemma exists_link_ge {S : ℝ → ℝ} {r q Lip : ℝ} {L : ℕ} (hr : 0 < r) (hq : 0 < q)
    (hLip0 : 0 ≤ Lip) (hLip : ∀ t t' : ℝ, |S t - S t'| ≤ Lip * |t - t'|)
    (hcut : Lip * (r / 4 ^ L) ≤ q / 2)
    {h : ℝ} (hh0 : 0 ≤ h) (hhr : h < r) (hS : q ≤ S h - S 0) :
    ∃ ℓ ∈ Finset.range L, ∃ i ∈ Finset.range (4 ^ (ℓ + 1)),
      q / 2 * ((1 / 4) * (3 / 4) ^ ℓ)
        ≤ S ((i : ℝ) * (r / 4 ^ (ℓ + 1)))
          - S (((4 * (i / 4) : ℕ) : ℝ) * (r / 4 ^ (ℓ + 1))) := by
  have hg0 : S (netApprox r 0 h) = S 0 := by rw [netApprox_zero_eq hr hhr]
  have htel : ∑ ℓ ∈ Finset.range L,
      (S (netApprox r (ℓ + 1) h) - S (netApprox r ℓ h))
      = S (netApprox r L h) - S (netApprox r 0 h) :=
    Finset.sum_range_sub (fun ℓ => S (netApprox r ℓ h)) L
  have hres : |S h - S (netApprox r L h)| ≤ q / 2 := by
    have h1 : |h - netApprox r L h| ≤ r / 4 ^ L := by
      rw [abs_of_nonneg (by linarith [netApprox_le hr hh0 L])]
      exact (sub_netApprox_lt (h := h) hr L).le
    have h2 := hLip h (netApprox r L h)
    have h3 : Lip * |h - netApprox r L h| ≤ Lip * (r / 4 ^ L) :=
      mul_le_mul_of_nonneg_left h1 hLip0
    linarith
  have hsum : q / 2 ≤ ∑ ℓ ∈ Finset.range L,
      (S (netApprox r (ℓ + 1) h) - S (netApprox r ℓ h)) := by
    rw [htel, hg0]
    have h4 := abs_le.1 hres
    linarith
  obtain ⟨ℓ, hℓ, hlink⟩ := exists_mul_le_of_sum_le (by linarith : (0 : ℝ) < q / 2)
    (sum_chainWeight_le L) hsum
  refine ⟨ℓ, hℓ, ⌊h * 4 ^ (ℓ + 1) / r⌋₊, ?_, ?_⟩
  · exact Finset.mem_range.2 (netApprox_index_lt hr hh0 hhr (ℓ + 1))
  · have hA : netApprox r (ℓ + 1) h = ((⌊h * 4 ^ (ℓ + 1) / r⌋₊ : ℕ) : ℝ) * (r / 4 ^ (ℓ + 1)) :=
      rfl
    have hB : netApprox r ℓ h
        = ((4 * (⌊h * 4 ^ (ℓ + 1) / r⌋₊ / 4) : ℕ) : ℝ) * (r / 4 ^ (ℓ + 1)) := by
      rw [netApprox_succ_parent r h ℓ]
      push_cast
      rw [pow_succ]
      ring
    rw [← hA, ← hB]
    exact hlink

lemma abs_localLog_sub_localLog_le {w w' z : ℂ} {θ : ℝ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ θ)
    (hw' : ‖w'‖ ≤ θ) (hθ : θ < 1) :
    |localLog w z - localLog w' z| ≤ ‖w - w'‖ / (1 - θ) := by
  have h1θ : (0 : ℝ) < 1 - θ := by linarith
  have hlow : ∀ v : ℂ, ‖v‖ ≤ θ → 1 - θ ≤ ‖1 - z * v‖ := by
    intro v hv
    have h1 : ‖z * v‖ ≤ θ := by
      rw [norm_mul]
      calc ‖z‖ * ‖v‖ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right hz (norm_nonneg _)
        _ = ‖v‖ := one_mul _
        _ ≤ θ := hv
    have h2 := norm_sub_norm_le (1 : ℂ) (z * v)
    rw [norm_one] at h2
    linarith
  have hchord : |‖1 - z * w'‖ - ‖1 - z * w‖| ≤ ‖w - w'‖ := by
    have h := abs_norm_sub_norm_le (1 - z * w') (1 - z * w)
    have he : 1 - z * w' - (1 - z * w) = z * (w - w') := by ring
    rw [he, norm_mul] at h
    calc |‖1 - z * w'‖ - ‖1 - z * w‖| ≤ ‖z‖ * ‖w - w'‖ := h
      _ ≤ 1 * ‖w - w'‖ := mul_le_mul_of_nonneg_right hz (norm_nonneg _)
      _ = ‖w - w'‖ := one_mul _
  have hstep : |localLog w z - localLog w' z|
      = |Real.log ‖1 - z * w'‖ - Real.log ‖1 - z * w‖| := by
    rw [localLog, localLog]
    congr 1
    ring
  rw [hstep]
  refine le_trans (abs_log_sub_log_le h1θ (hlow w' hw') (hlow w hw)) ?_
  exact (div_le_div_iff_of_pos_right h1θ).2 hchord

lemma abs_sum_localLog_sub_le {B : Finset ℕ} (hB : ∀ p ∈ B, Nat.Prime p) {Y : ℕ → ℂ}
    (hY : ∀ p ∈ B, ‖Y p‖ ≤ 1) {s s' : ℂ} {σ : ℝ} (hs : s.re = σ) (hs' : s'.re = σ)
    (hσ : 0 < σ) :
    |(∑ p ∈ B, localLog ((p : ℂ) ^ (-s)) (Y p)) - ∑ p ∈ B, localLog ((p : ℂ) ^ (-s')) (Y p)|
      ≤ (1 - (2 : ℝ) ^ (-σ))⁻¹ * (∑ p ∈ B, (p : ℝ) ^ (-σ) * Real.log p) * |s.im - s'.im| := by
  have hθ : (2 : ℝ) ^ (-σ) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have h1θ : (0 : ℝ) < 1 - (2 : ℝ) ^ (-σ) := by linarith
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun p hp => ?_)
  have hpp := hB p hp
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.one_lt.le
  have hnorm : ∀ u : ℂ, u.re = σ → ‖((p : ℂ)) ^ (-u)‖ = (p : ℝ) ^ (-σ) := by
    intro u hu
    rw [Complex.norm_natCast_cpow_of_pos hpp.pos, Complex.neg_re, hu]
  have hle : (p : ℝ) ^ (-σ) ≤ (2 : ℝ) ^ (-σ) := by
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
    exact Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by linarith)
  have hdiff := norm_natCast_cpow_neg_sub_le (p := p) hpp.pos hs hs'
  have hloc := abs_localLog_sub_localLog_le (θ := (2 : ℝ) ^ (-σ)) (hY p hp)
    (by rw [hnorm s hs]; exact hle) (by rw [hnorm s' hs']; exact hle) hθ
  calc |localLog ((p : ℂ) ^ (-s)) (Y p) - localLog ((p : ℂ) ^ (-s')) (Y p)|
      ≤ ‖(p : ℂ) ^ (-s) - (p : ℂ) ^ (-s')‖ / (1 - (2 : ℝ) ^ (-σ)) := hloc
    _ ≤ ((p : ℝ) ^ (-σ) * (|s.im - s'.im| * Real.log p)) / (1 - (2 : ℝ) ^ (-σ)) :=
        (div_le_div_iff_of_pos_right h1θ).2 hdiff
    _ = (1 - (2 : ℝ) ^ (-σ))⁻¹ * ((p : ℝ) ^ (-σ) * Real.log p) * |s.im - s'.im| := by
        field_simp

lemma one_add_le_pow_nine_quarters (ℓ : ℕ) : (1 : ℝ) + ℓ ≤ (9 / 4 : ℝ) ^ ℓ := by
  induction ℓ with
  | zero => norm_num
  | succ n ih =>
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hpow : (0 : ℝ) < (9 / 4 : ℝ) ^ n := by positivity
      rw [pow_succ]
      push_cast
      nlinarith

lemma geom_sum_le_inv_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (n : ℕ) :
    ∑ i ∈ Finset.range n, x ^ i ≤ (1 - x)⁻¹ := by
  have h1x : (0 : ℝ) < 1 - x := by linarith
  have he : (x ^ n - 1) / (x - 1) = (1 - x ^ n) / (1 - x) := by
    rw [div_eq_div_iff (by linarith) (by linarith)]
    ring
  rw [geom_sum_eq (by linarith : x ≠ 1), he, ← one_div]
  exact (div_le_div_iff_of_pos_right h1x).2 (by nlinarith [pow_nonneg hx0 n])

lemma sum_level_le {b : ℝ} (hb : 3 ≤ b) (L : ℕ) :
    ∑ ℓ ∈ Finset.range L, (4 : ℝ) ^ (ℓ + 1) * Real.exp (-(b * (9 / 4 : ℝ) ^ ℓ))
      ≤ 8 * Real.exp (-b) := by
  have hb0 : (0 : ℝ) ≤ b := by linarith
  have hexp0 : (0 : ℝ) < Real.exp (-b) := Real.exp_pos _
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  have he3 : (8 : ℝ) ≤ Real.exp 3 := by
    have hsplit : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add, ← Real.exp_add]
      norm_num
    rw [hsplit]
    nlinarith [he1, Real.exp_pos (1 : ℝ)]
  have hsmall : 4 * Real.exp (-b) ≤ 1 / 2 := by
    have h1 : Real.exp (-b) ≤ Real.exp (-3) := Real.exp_le_exp.2 (by linarith)
    have h2 : Real.exp (-(3 : ℝ)) = (Real.exp 3)⁻¹ := by rw [Real.exp_neg]
    have h3 : (Real.exp 3)⁻¹ ≤ (8 : ℝ)⁻¹ := by
      rw [inv_le_inv₀ (Real.exp_pos 3) (by norm_num)]
      exact he3
    rw [h2] at h1
    linarith
  have hpow : ∀ n : ℕ, Real.exp (-b) ^ n = Real.exp (-(b * n)) := by
    intro n
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hterm : ∀ ℓ ∈ Finset.range L,
      (4 : ℝ) ^ (ℓ + 1) * Real.exp (-(b * (9 / 4 : ℝ) ^ ℓ))
        ≤ 4 * Real.exp (-b) * (4 * Real.exp (-b)) ^ ℓ := by
    intro ℓ _
    have h1 : b * (1 + (ℓ : ℝ)) ≤ b * (9 / 4 : ℝ) ^ ℓ :=
      mul_le_mul_of_nonneg_left (one_add_le_pow_nine_quarters ℓ) hb0
    have h2 : Real.exp (-(b * (9 / 4 : ℝ) ^ ℓ)) ≤ Real.exp (-(b * (1 + (ℓ : ℝ)))) :=
      Real.exp_le_exp.2 (by linarith)
    have h3 : Real.exp (-(b * (1 + (ℓ : ℝ)))) = Real.exp (-b) * Real.exp (-b) ^ ℓ := by
      rw [hpow ℓ, ← Real.exp_add]
      congr 1
      ring
    have h4 : (4 : ℝ) ^ (ℓ + 1) * Real.exp (-(b * (1 + (ℓ : ℝ))))
        = 4 * Real.exp (-b) * (4 * Real.exp (-b)) ^ ℓ := by
      rw [h3, mul_pow]
      ring
    calc (4 : ℝ) ^ (ℓ + 1) * Real.exp (-(b * (9 / 4 : ℝ) ^ ℓ))
        ≤ (4 : ℝ) ^ (ℓ + 1) * Real.exp (-(b * (1 + (ℓ : ℝ)))) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 4 * Real.exp (-b) * (4 * Real.exp (-b)) ^ ℓ := h4
  calc ∑ ℓ ∈ Finset.range L, (4 : ℝ) ^ (ℓ + 1) * Real.exp (-(b * (9 / 4 : ℝ) ^ ℓ))
      ≤ ∑ ℓ ∈ Finset.range L, 4 * Real.exp (-b) * (4 * Real.exp (-b)) ^ ℓ :=
        Finset.sum_le_sum hterm
    _ = 4 * Real.exp (-b) * ∑ ℓ ∈ Finset.range L, (4 * Real.exp (-b)) ^ ℓ :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ 4 * Real.exp (-b) * (1 - 4 * Real.exp (-b))⁻¹ :=
        mul_le_mul_of_nonneg_left
          (geom_sum_le_inv_one_sub (by positivity) (by linarith) L) (by positivity)
    _ ≤ 8 * Real.exp (-b) := by
        have hinv : (1 - 4 * Real.exp (-b))⁻¹ ≤ 2 := by
          rw [inv_le_comm₀ (by linarith) (by norm_num)]
          linarith
        nlinarith [hexp0.le]

lemma sum_exp_linear_sub_sq_le {α c : ℝ} (hc : 0 < c) (N : ℕ) :
    ∑ q ∈ Finset.range N, Real.exp (α * q - c * (q : ℝ) ^ 2)
      ≤ Real.exp (α ^ 2 / (2 * c)) * (1 - Real.exp (-(c / 2)))⁻¹ := by
  have hlt : Real.exp (-(c / 2)) < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith
  have hnn : (0 : ℝ) ≤ Real.exp (-(c / 2)) := (Real.exp_pos _).le
  have hterm : ∀ q ∈ Finset.range N, Real.exp (α * q - c * (q : ℝ) ^ 2)
      ≤ Real.exp (α ^ 2 / (2 * c)) * Real.exp (-(c / 2)) ^ q := by
    intro q _
    have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
    have hsq : (q : ℝ) ≤ (q : ℝ) ^ 2 := by
      rcases Nat.eq_zero_or_pos q with rfl | hq
      · norm_num
      · have h1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
        nlinarith
    have hcs : α * q - c * (q : ℝ) ^ 2 ≤ α ^ 2 / (2 * c) - c / 2 * (q : ℝ) := by
      have hstep : α * q - c * (q : ℝ) ^ 2 ≤ α ^ 2 / (2 * c) - c / 2 * (q : ℝ) ^ 2 := by
        rw [← sub_nonneg]
        have hkey : α ^ 2 / (2 * c) - c / 2 * (q : ℝ) ^ 2 - (α * q - c * (q : ℝ) ^ 2)
            = (c * (q : ℝ) - α) ^ 2 / (2 * c) := by
          field_simp
          ring
        rw [hkey]
        positivity
      nlinarith [mul_le_mul_of_nonneg_left hsq (by linarith : (0 : ℝ) ≤ c / 2)]
    have hpow : Real.exp (-(c / 2)) ^ q = Real.exp (-(c / 2) * q) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [hpow, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    linarith
  calc ∑ q ∈ Finset.range N, Real.exp (α * q - c * (q : ℝ) ^ 2)
      ≤ ∑ q ∈ Finset.range N, Real.exp (α ^ 2 / (2 * c)) * Real.exp (-(c / 2)) ^ q :=
        Finset.sum_le_sum hterm
    _ = Real.exp (α ^ 2 / (2 * c)) * ∑ q ∈ Finset.range N, Real.exp (-(c / 2)) ^ q :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ Real.exp (α ^ 2 / (2 * c)) * (1 - Real.exp (-(c / 2)))⁻¹ :=
        mul_le_mul_of_nonneg_left (geom_sum_le_inv_one_sub hnn hlt N) (Real.exp_pos _).le

noncomputable def heightLine (σ h : ℝ) : ℂ := (σ : ℂ) + (h : ℂ) * Complex.I

@[simp] lemma re_heightLine (σ h : ℝ) : (heightLine σ h).re = σ := by
  simp [heightLine]

@[simp] lemma im_heightLine (σ h : ℝ) : (heightLine σ h).im = h := by
  simp [heightLine]

lemma pairAbscissa_zero_eq (σ h₁ h₂ : ℝ) : pairAbscissa σ h₁ h₂ 0 = heightLine σ 0 := by
  simp [pairAbscissa, heightLine]

lemma pairAbscissa_one_eq (σ h₁ h₂ : ℝ) : pairAbscissa σ h₁ h₂ 1 = heightLine σ h₁ := by
  simp [pairAbscissa, heightLine]

lemma pairAbscissa_two_eq (σ h₁ h₂ : ℝ) : pairAbscissa σ h₁ h₂ 2 = heightLine σ h₂ := by
  simp [pairAbscissa, heightLine]

lemma log_norm_randomEulerProductIco_eq {Ω : Type*} {X : ℕ → Ω → ℂ} {y₀ y : ℕ} {s : ℂ}
    (hs : 0 < s.re) {ω : Ω}
    (hω : ∀ p ∈ primesIco y₀ y, ‖X p ω‖ ≤ 1) :
    Real.log ‖randomEulerProductIco (fun ω => compMultExtension fun p => X p ω) y₀ y s ω‖
      = ∑ p ∈ primesIco y₀ y, localLog ((p : ℂ) ^ (-s)) (X p ω) := by
  have hne : ∀ p ∈ primesIco y₀ y, ‖(1 - X p ω * (p : ℂ) ^ (-s))⁻¹‖ ≠ 0 := by
    intro p hp
    have hw : ‖(p : ℂ) ^ (-s)‖ < 1 :=
      norm_prime_cpow_neg_lt_one (prime_of_mem_primesIco hp) hs
    have hpos := norm_one_sub_mul_pos (hω p hp) hw
    have : (1 : ℂ) - X p ω * (p : ℂ) ^ (-s) ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hpos
      exact lt_irrefl 0 hpos
    simpa using this
  rw [randomEulerProductIco_compMult_eq hs hω, norm_prod, Real.log_prod hne]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [norm_inv, Real.log_inv, localLog]

lemma exists_level_le {Lip r u : ℝ} (hr : 0 < r) (hu : 0 < u) :
    ∃ L : ℕ, Lip * (r / 4 ^ L) ≤ u := by
  rcases le_or_gt Lip 0 with hL | hL
  · refine ⟨0, ?_⟩
    have h4 : (0 : ℝ) < (4 : ℝ) ^ (0 : ℕ) := by positivity
    nlinarith [div_pos hr h4]
  · obtain ⟨L, hLL⟩ := pow_unbounded_of_one_lt (Lip * r / u) (by norm_num : (1 : ℝ) < 4)
    refine ⟨L, ?_⟩
    have h4 : (0 : ℝ) < (4 : ℝ) ^ L := by positivity
    rw [div_lt_iff₀ hu] at hLL
    rw [mul_div_assoc', div_le_iff₀ h4]
    linarith

lemma exists_level_link_of_exists_gt {S : ℝ → ℝ} {r V Lip : ℝ} {L Q : ℕ}
    (hr : 0 < r) (hQ : 1 ≤ Q) (hLip0 : 0 ≤ Lip)
    (hLip : ∀ u v : ℝ, |S u - S v| ≤ Lip * |u - v|)
    (hcut : Lip * (r / 4 ^ L) ≤ 1 / 2)
    (hex : ∃ h ∈ Set.Ico 0 r, V < S h) :
    V - 1 < S 0 ∨ ∃ q ∈ Finset.Icc 1 Q, ((q < Q → V - q - 1 < S 0) ∧ S 0 ≤ V - q) ∧
      ∃ ℓ ∈ Finset.range L, ∃ i ∈ Finset.range (4 ^ (ℓ + 1)),
        (q : ℝ) / 2 * ((1 / 4) * (3 / 4) ^ ℓ)
          ≤ S ((i : ℝ) * (r / 4 ^ (ℓ + 1)))
            - S (((4 * (i / 4) : ℕ) : ℝ) * (r / 4 ^ (ℓ + 1))) := by
  by_cases hbase : V - 1 < S 0
  · exact Or.inl hbase
  refine Or.inr ?_
  replace hbase : S 0 ≤ V - 1 := not_lt.1 hbase
  obtain ⟨h, hh, hSh⟩ := hex
  have hVS : (1 : ℝ) ≤ V - S 0 := by linarith
  have hVS0 : (0 : ℝ) ≤ V - S 0 := by linarith
  obtain ⟨q, hqdef⟩ : ∃ q : ℕ, q = min ⌊V - S 0⌋₊ Q := ⟨_, rfl⟩
  have hfl1 : 1 ≤ ⌊V - S 0⌋₊ := Nat.le_floor (by exact_mod_cast hVS)
  have hq1 : 1 ≤ q := by rw [hqdef]; exact le_min hfl1 hQ
  have hqQ : q ≤ Q := by rw [hqdef]; exact min_le_right _ _
  have hqfl : q ≤ ⌊V - S 0⌋₊ := by rw [hqdef]; exact min_le_left _ _
  have hqle : (q : ℝ) ≤ V - S 0 := by
    refine le_trans ?_ (Nat.floor_le hVS0)
    exact_mod_cast hqfl
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hcut' : Lip * (r / 4 ^ L) ≤ (q : ℝ) / 2 := by
    have h1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
    linarith
  have hrise : (q : ℝ) ≤ S h - S 0 := by linarith
  obtain ⟨ℓ, hℓ, i, hi, hlink⟩ :=
    exists_link_ge hr hq0 hLip0 hLip hcut' hh.1 hh.2 hrise
  refine ⟨q, Finset.mem_Icc.2 ⟨hq1, hqQ⟩, ⟨fun hlt => ?_, by linarith⟩, ℓ, hℓ, i, hi, hlink⟩
  have hqeq : q = ⌊V - S 0⌋₊ := by
    rw [hqdef] at hlt ⊢
    omega
  have := Nat.lt_floor_add_one (V - S 0)
  rw [← hqeq] at this
  linarith

lemma sq_div_sub_lower {A V u Λ : ℝ} (hA : 0 < A) (hu : 0 ≤ u) (hVΛ : V ≤ Λ * A) :
    V ^ 2 / A - 2 * Λ * u ≤ (V - u) ^ 2 / A := by
  rw [← sub_nonneg]
  have he : (V - u) ^ 2 / A - (V ^ 2 / A - 2 * Λ * u)
      = (2 * Λ * u * A - 2 * V * u + u ^ 2) / A := by
    field_simp
    ring
  rw [he]
  refine div_nonneg ?_ hA.le
  nlinarith [mul_le_mul_of_nonneg_left hVΛ hu, sq_nonneg u]

theorem IsSteinhausRMF.exists_measure_base_le {Ω : Type*} [MeasurableSpace Ω] {σ₀ Λ u₀ : ℝ}
    (hσ₀ : 1 / 3 < σ₀) (hΛ : 0 ≤ Λ) (hu₀ : 0 ≤ u₀) :
    ∃ C > 0, ∀ (f : Ω → ArithmeticFunction ℂ) (μ : Measure Ω), IsSteinhausRMF f μ →
      ∀ (σ V u : ℝ) (s : ℂ) (y₀ y : ℕ) (E : Set Ω), s.re = σ → σ₀ ≤ σ → 0 ≤ V →
        0 < (∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-2 * σ)) →
        V ≤ Λ * (∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-2 * σ)) → 0 ≤ u → u ≤ u₀ →
        MeasurableSet E → (∀ ω ∈ E, V - u ≤ Real.log ‖randomEulerProductIco f y₀ y s ω‖) →
          μ.real E ≤ C * Real.exp (-(V ^ 2 / (∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-2 * σ)))) := by
  obtain ⟨C₀, hC₀, hbound⟩ :=
    IsSteinhausRMF.exists_measure_ge_le_gaussian (Ω := Ω) (σ₀ := σ₀) (Λ := 2 * Λ) hσ₀
      (by linarith)
  refine ⟨Real.exp (C₀ + 2 * Λ * u₀) + Real.exp (Λ * u₀), by positivity, ?_⟩
  intro f μ hf σ V u s y₀ y E hs hσ hV hA hVΛ hu hu' hE hEV
  haveI := hf.isProbabilityMeasure
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = ∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-2 * σ) := ⟨_, rfl⟩
  rw [← hAdef] at hA hVΛ ⊢
  have hexp0 : (0 : ℝ) < Real.exp (-(V ^ 2 / A)) := Real.exp_pos _
  have hkey := sq_div_sub_lower hA hu hVΛ
  rcases le_or_gt 0 (V - u) with hpos | hneg
  · have h2Λ : 2 * (V - u) / A ≤ 2 * Λ := by
      rw [div_le_iff₀ hA]
      nlinarith [hA.le]
    have h := hbound f μ hf σ (V - u) s y₀ y E hpos hs hσ (hAdef ▸ hA) (by rw [← hAdef]; exact h2Λ)
      hE hEV
    rw [← hAdef] at h
    refine le_trans h ?_
    have hstep : Real.exp (C₀ - (V - u) ^ 2 / A)
        ≤ Real.exp (C₀ + 2 * Λ * u₀) * Real.exp (-(V ^ 2 / A)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      nlinarith [mul_le_mul_of_nonneg_left hu' (by linarith : (0 : ℝ) ≤ 2 * Λ)]
    nlinarith [Real.exp_pos (C₀ + 2 * Λ * u₀), Real.exp_pos (Λ * u₀)]
  · have hVu : V < u₀ := by linarith
    have hVA : V ^ 2 / A ≤ Λ * u₀ := by
      rw [div_le_iff₀ hA]
      nlinarith [hVΛ, hV, hA.le]
    have hone : μ.real E ≤ 1 := by
      have h := measureReal_mono (μ := μ) (Set.subset_univ E) (measure_ne_top μ _)
      rwa [probReal_univ] at h
    have hstep : (1 : ℝ) ≤ Real.exp (Λ * u₀) * Real.exp (-(V ^ 2 / A)) := by
      rw [← Real.exp_add]
      refine Real.one_le_exp ?_
      linarith
    nlinarith [Real.exp_pos (C₀ + 2 * Λ * u₀), hexp0]

lemma log_two_mul_sum_le_sum_mul_log (σ : ℝ) (y₀ y : ℕ) :
    Real.log 2 * (∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-2 * σ))
      ≤ ∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-2 * σ) * Real.log p := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp => ?_
  have hpp := prime_of_mem_primesIco hp
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
  have hpow : (0 : ℝ) ≤ (p : ℝ) ^ (-2 * σ) := Real.rpow_nonneg (by linarith) _
  have hlog : Real.log 2 ≤ Real.log p := Real.log_le_log (by norm_num) hp2
  nlinarith

theorem IsSteinhausRMF.exists_measure_link_le {Ω : Type*} [MeasurableSpace Ω] {σ₀ Λ : ℝ}
    (hσ₀ : 1 / 3 < σ₀) (hΛ : 0 ≤ Λ) :
    ∃ C > 0, ∀ (f : Ω → ArithmeticFunction ℂ) (μ : Measure Ω), IsSteinhausRMF f μ →
      ∀ (l₁ σ V₁ V₂ D h₁ h₂ : ℝ) (y₀ y : ℕ) (E : Set Ω),
        0 ≤ l₁ → l₁ ≤ Λ → σ₀ ≤ σ → |h₁ - h₂| ≤ D → 0 ≤ V₂ → 0 < D →
        0 < (∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-2 * σ) * Real.log p) →
        V₂ / (∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-2 * σ) * Real.log p) ≤ Λ →
        MeasurableSet E →
        (∀ ω ∈ E, V₁ ≤ Real.log ‖randomEulerProductIco f y₀ y (heightLine σ 0) ω‖) →
        (∀ ω ∈ E, V₂ ≤ Real.log ‖randomEulerProductIco f y₀ y (heightLine σ h₁) ω‖
            - Real.log ‖randomEulerProductIco f y₀ y (heightLine σ h₂) ω‖) →
          μ.real E ≤ Real.exp (l₁ ^ 2 / 4 * (∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-2 * σ))
            - l₁ * V₁ + l₁ * V₂ / 2
            - V₂ ^ 2 / (2 * (D * ∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-2 * σ) * Real.log p))
            + C) := by
  obtain ⟨C, hC, hbound⟩ :=
    IsSteinhausRMF.exists_measure_le_exp_pair (Ω := Ω) (σ₀ := σ₀) (Λ := Λ) hσ₀ hΛ
  refine ⟨C, hC, ?_⟩
  intro f μ hf l₁ σ V₁ V₂ D h₁ h₂ y₀ y E hl₁ hl₁Λ hσ hD hV₂ hD0 hP₁ hV₂P hE hE₁ hE₂
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = ∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-2 * σ) := ⟨_, rfl⟩
  obtain ⟨P, hPdef⟩ : ∃ P : ℝ,
      P = ∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-2 * σ) * Real.log p := ⟨_, rfl⟩
  rw [← hPdef] at hP₁ hV₂P
  rw [← hAdef, ← hPdef]
  have hB : (0 : ℝ) < D * P := by positivity
  obtain ⟨l₂, hl₂def⟩ : ∃ l₂ : ℝ, l₂ = V₂ / (D * P) := ⟨_, rfl⟩
  have hl₂ : (0 : ℝ) ≤ l₂ := by rw [hl₂def]; positivity
  have hl₂B : l₂ * (D * P) = V₂ := by rw [hl₂def]; field_simp
  have hl₂Λ : l₂ * |h₁ - h₂| ≤ Λ := by
    have h1 : l₂ * |h₁ - h₂| ≤ l₂ * D := mul_le_mul_of_nonneg_left hD hl₂
    have h2 : l₂ * D = V₂ / P := by rw [hl₂def]; field_simp
    linarith [h2 ▸ h1]
  have h := hbound f μ hf l₁ l₂ σ h₁ h₂ V₁ V₂ y₀ y E hl₁ hl₂ hσ hl₁Λ hl₂Λ hE
    (by rw [pairAbscissa_zero_eq σ h₁ h₂]; exact hE₁)
    (by rw [pairAbscissa_one_eq σ h₁ h₂, pairAbscissa_two_eq σ h₁ h₂]; exact hE₂)
  rw [← hAdef, ← hPdef] at h
  refine le_trans h (Real.exp_le_exp.2 ?_)
  have hcross : (l₁ * l₂ + l₂ ^ 2) / 2 * |h₁ - h₂| * P ≤ (l₁ * l₂ + l₂ ^ 2) / 2 * (D * P) := by
    have hnn : (0 : ℝ) ≤ (l₁ * l₂ + l₂ ^ 2) / 2 := by positivity
    have h1 : |h₁ - h₂| * P ≤ D * P := mul_le_mul_of_nonneg_right hD hP₁.le
    nlinarith
  have hexpand : (l₁ * l₂ + l₂ ^ 2) / 2 * (D * P) = l₁ * V₂ / 2 + V₂ ^ 2 / (2 * (D * P)) := by
    rw [hl₂def]
    field_simp
  have hl₂V : l₂ * V₂ = V₂ ^ 2 / (D * P) := by
    rw [hl₂def]
    field_simp
  have hsplit : V₂ ^ 2 / (D * P) = 2 * (V₂ ^ 2 / (2 * (D * P))) := by
    field_simp
  linarith [hexpand ▸ hcross]

lemma sum_chaining_le {W Λ c : ℝ} (hc : 0 < c)
    (T : Finset ℕ) (hT : ∀ q ∈ T, 3 ≤ c * (q : ℝ) ^ 2) (L : ℕ) :
    ∑ q ∈ T, ∑ ℓ ∈ Finset.range L,
        (4 : ℝ) ^ (ℓ + 1)
          * Real.exp (-W + 2 * Λ * ((q : ℝ) + 1) - c * (q : ℝ) ^ 2 * (9 / 4) ^ ℓ)
      ≤ 8 * Real.exp (2 * Λ)
        * (Real.exp ((2 * Λ) ^ 2 / (2 * c)) * (1 - Real.exp (-(c / 2)))⁻¹)
        * Real.exp (-W) := by
  have hstep : ∀ q ∈ T, ∑ ℓ ∈ Finset.range L,
      (4 : ℝ) ^ (ℓ + 1)
        * Real.exp (-W + 2 * Λ * ((q : ℝ) + 1) - c * (q : ℝ) ^ 2 * (9 / 4) ^ ℓ)
        ≤ 8 * Real.exp (-W) * Real.exp (2 * Λ)
          * Real.exp (2 * Λ * (q : ℝ) - c * (q : ℝ) ^ 2) := by
    intro q hq
    have hfac : ∀ ℓ : ℕ,
        (4 : ℝ) ^ (ℓ + 1)
          * Real.exp (-W + 2 * Λ * ((q : ℝ) + 1) - c * (q : ℝ) ^ 2 * (9 / 4) ^ ℓ)
          = Real.exp (-W + 2 * Λ * ((q : ℝ) + 1))
            * ((4 : ℝ) ^ (ℓ + 1) * Real.exp (-(c * (q : ℝ) ^ 2 * (9 / 4) ^ ℓ))) := by
      intro ℓ
      rw [show -W + 2 * Λ * ((q : ℝ) + 1) - c * (q : ℝ) ^ 2 * (9 / 4) ^ ℓ
          = (-W + 2 * Λ * ((q : ℝ) + 1)) + -(c * (q : ℝ) ^ 2 * (9 / 4) ^ ℓ) by ring,
        Real.exp_add]
      ring
    calc ∑ ℓ ∈ Finset.range L,
          (4 : ℝ) ^ (ℓ + 1)
            * Real.exp (-W + 2 * Λ * ((q : ℝ) + 1) - c * (q : ℝ) ^ 2 * (9 / 4) ^ ℓ)
        = Real.exp (-W + 2 * Λ * ((q : ℝ) + 1)) * ∑ ℓ ∈ Finset.range L,
            ((4 : ℝ) ^ (ℓ + 1) * Real.exp (-(c * (q : ℝ) ^ 2 * (9 / 4) ^ ℓ))) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun ℓ _ => hfac ℓ
      _ ≤ Real.exp (-W + 2 * Λ * ((q : ℝ) + 1)) * (8 * Real.exp (-(c * (q : ℝ) ^ 2))) :=
          mul_le_mul_of_nonneg_left (sum_level_le (hT q hq) L) (Real.exp_pos _).le
      _ ≤ 8 * Real.exp (-W) * Real.exp (2 * Λ)
            * Real.exp (2 * Λ * (q : ℝ) - c * (q : ℝ) ^ 2) := by
          have hL : ∀ a b : ℝ, Real.exp a * (8 * Real.exp b) = 8 * Real.exp (a + b) := by
            intro a b
            rw [Real.exp_add]
            ring
          have hR : ∀ a b d : ℝ,
              8 * Real.exp a * Real.exp b * Real.exp d = 8 * Real.exp (a + b + d) := by
            intro a b d
            rw [Real.exp_add, Real.exp_add]
            ring
          rw [hL, hR]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
          linarith
  refine le_trans (Finset.sum_le_sum hstep) ?_
  obtain ⟨N, hN⟩ : ∃ N : ℕ, T ⊆ Finset.range N := ⟨T.sup id + 1, fun q hq =>
    Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hq))⟩
  have hnn : ∀ q ∈ Finset.range N, q ∉ T →
      (0 : ℝ) ≤ 8 * Real.exp (-W) * Real.exp (2 * Λ)
        * Real.exp (2 * Λ * (q : ℝ) - c * (q : ℝ) ^ 2) := by
    intro q _ _
    positivity
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hN hnn) ?_
  rw [← Finset.mul_sum]
  have hgeo := sum_exp_linear_sub_sq_le (α := 2 * Λ) hc N
  have hpos : (0 : ℝ) ≤ 8 * Real.exp (-W) * Real.exp (2 * Λ) := by positivity
  have hle := mul_le_mul_of_nonneg_left hgeo hpos
  refine le_trans hle (le_of_eq ?_)
  ring

lemma measureReal_inter_exists_gt_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {S : ℝ → Ω → ℝ} {G : Set Ω} {r V Lip : ℝ} {L Q : ℕ}
    (hr : 0 < r) (hQ : 1 ≤ Q) (hLip0 : 0 ≤ Lip)
    (hLip : ∀ ω ∈ G, ∀ u v : ℝ, |S u ω - S v ω| ≤ Lip * |u - v|)
    (hcut : Lip * (r / 4 ^ L) ≤ 1 / 2) :
    μ.real (G ∩ {ω | ∃ h ∈ Set.Ico 0 r, V < S h ω})
      ≤ μ.real (G ∩ {ω | V - 1 < S 0 ω})
        + ∑ q ∈ Finset.Icc 1 Q,
            μ.real (⋃ ℓ ∈ Finset.range L, ⋃ i ∈ Finset.range (4 ^ (ℓ + 1)),
              (G ∩ {ω | (q < Q → V - q - 1 < S 0 ω) ∧ S 0 ω ≤ V - q}
                ∩ {ω | (q : ℝ) / 2 * ((1 / 4) * (3 / 4) ^ ℓ)
                    ≤ S ((i : ℝ) * (r / 4 ^ (ℓ + 1))) ω
                      - S (((4 * (i / 4) : ℕ) : ℝ) * (r / 4 ^ (ℓ + 1))) ω})) := by
  have hincl : G ∩ {ω | ∃ h ∈ Set.Ico 0 r, V < S h ω}
      ⊆ (G ∩ {ω | V - 1 < S 0 ω}) ∪ ⋃ q ∈ Finset.Icc 1 Q,
          ⋃ ℓ ∈ Finset.range L, ⋃ i ∈ Finset.range (4 ^ (ℓ + 1)),
            (G ∩ {ω | (q < Q → V - q - 1 < S 0 ω) ∧ S 0 ω ≤ V - q}
              ∩ {ω | (q : ℝ) / 2 * ((1 / 4) * (3 / 4) ^ ℓ)
                  ≤ S ((i : ℝ) * (r / 4 ^ (ℓ + 1))) ω
                    - S (((4 * (i / 4) : ℕ) : ℝ) * (r / 4 ^ (ℓ + 1))) ω}) := by
    rintro ω ⟨hωG, hωex⟩
    rcases exists_level_link_of_exists_gt hr hQ hLip0 (hLip ω hωG) hcut hωex with
      hb | ⟨q, hq, hbr, ℓ, hℓ, i, hi, hlink⟩
    · exact Or.inl ⟨hωG, hb⟩
    · exact Or.inr (Set.mem_biUnion hq (Set.mem_biUnion hℓ
        (Set.mem_biUnion hi ⟨⟨hωG, hbr⟩, hlink⟩)))
  calc μ.real (G ∩ {ω | ∃ h ∈ Set.Ico 0 r, V < S h ω})
      ≤ μ.real ((G ∩ {ω | V - 1 < S 0 ω}) ∪ ⋃ q ∈ Finset.Icc 1 Q,
          ⋃ ℓ ∈ Finset.range L, ⋃ i ∈ Finset.range (4 ^ (ℓ + 1)),
            (G ∩ {ω | (q < Q → V - q - 1 < S 0 ω) ∧ S 0 ω ≤ V - q}
              ∩ {ω | (q : ℝ) / 2 * ((1 / 4) * (3 / 4) ^ ℓ)
                  ≤ S ((i : ℝ) * (r / 4 ^ (ℓ + 1))) ω
                    - S (((4 * (i / 4) : ℕ) : ℝ) * (r / 4 ^ (ℓ + 1))) ω})) :=
        measureReal_mono hincl (measure_ne_top _ _)
    _ ≤ μ.real (G ∩ {ω | V - 1 < S 0 ω})
        + μ.real (⋃ q ∈ Finset.Icc 1 Q, ⋃ ℓ ∈ Finset.range L,
            ⋃ i ∈ Finset.range (4 ^ (ℓ + 1)),
              (G ∩ {ω | (q < Q → V - q - 1 < S 0 ω) ∧ S 0 ω ≤ V - q}
                ∩ {ω | (q : ℝ) / 2 * ((1 / 4) * (3 / 4) ^ ℓ)
                    ≤ S ((i : ℝ) * (r / 4 ^ (ℓ + 1))) ω
                      - S (((4 * (i / 4) : ℕ) : ℝ) * (r / 4 ^ (ℓ + 1))) ω})) :=
        measureReal_union_le _ _
    _ ≤ μ.real (G ∩ {ω | V - 1 < S 0 ω})
        + ∑ q ∈ Finset.Icc 1 Q,
            μ.real (⋃ ℓ ∈ Finset.range L, ⋃ i ∈ Finset.range (4 ^ (ℓ + 1)),
              (G ∩ {ω | (q < Q → V - q - 1 < S 0 ω) ∧ S 0 ω ≤ V - q}
                ∩ {ω | (q : ℝ) / 2 * ((1 / 4) * (3 / 4) ^ ℓ)
                    ≤ S ((i : ℝ) * (r / 4 ^ (ℓ + 1))) ω
                      - S (((4 * (i / 4) : ℕ) : ℝ) * (r / 4 ^ (ℓ + 1))) ω})) := by
        gcongr
        exact measureReal_biUnion_finset_le _ _

lemma le_log_norm_randomEulerProductIco {Ω : Type*} {X : ℕ → Ω → ℂ} {y₀ y : ℕ} {s : ℂ}
    (hs : 0 < s.re) {ω : Ω} (hω : ∀ p ∈ primesIco y₀ y, ‖X p ω‖ ≤ 1) :
    -∑ p ∈ primesIco y₀ y, Real.log (1 + ((p : ℕ) : ℝ) ^ (-s.re))
      ≤ Real.log ‖randomEulerProductIco (fun ω => compMultExtension fun p => X p ω) y₀ y s ω‖ := by
  rw [log_norm_randomEulerProductIco_eq hs hω, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun p hp => ?_
  have hpp := prime_of_mem_primesIco hp
  have hw : ‖((p : ℕ) : ℂ) ^ (-s)‖ = ((p : ℕ) : ℝ) ^ (-s.re) := by
    rw [Complex.norm_natCast_cpow_of_pos hpp.pos, Complex.neg_re]
  have hwlt : ‖((p : ℕ) : ℂ) ^ (-s)‖ < 1 := norm_prime_cpow_neg_lt_one hpp hs
  have hpos := norm_one_sub_mul_pos (hω p hp) hwlt
  have hup : ‖1 - X p ω * ((p : ℕ) : ℂ) ^ (-s)‖ ≤ 1 + ‖((p : ℕ) : ℂ) ^ (-s)‖ := by
    have h1 : ‖X p ω * ((p : ℕ) : ℂ) ^ (-s)‖ ≤ ‖((p : ℕ) : ℂ) ^ (-s)‖ := by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hω p hp)
    have h2 := norm_sub_le (1 : ℂ) (X p ω * ((p : ℕ) : ℂ) ^ (-s))
    rw [norm_one] at h2
    linarith
  rw [localLog, neg_le_neg_iff, ← hw]
  exact Real.log_le_log hpos hup

lemma sq_chainWeight_mul_pow (ℓ : ℕ) : ((3 / 4 : ℝ) ^ ℓ) ^ 2 * (4 : ℝ) ^ ℓ = (9 / 4 : ℝ) ^ ℓ := by
  rw [← pow_mul, mul_comm ℓ 2, pow_mul, ← mul_pow]
  norm_num

lemma two_mul_le_sq_div_two_mul {r P Λ : ℝ} (hr : 0 < r) (hP : 0 < P) (hΛ : 0 < Λ)
    (hrP : r * P ≤ Λ) (q ℓ : ℕ) :
    2 * (1 / (192 * Λ)) * (q : ℝ) ^ 2 * (9 / 4 : ℝ) ^ ℓ
      ≤ ((q : ℝ) / 2 * ((1 / 4) * (3 / 4) ^ ℓ)) ^ 2
        / (2 * (3 * r / 4 ^ (ℓ + 1) * P)) := by
  have hp4 : (0 : ℝ) < (4 : ℝ) ^ ℓ := by positivity
  have hq0 : (0 : ℝ) ≤ (q : ℝ) ^ 2 := by positivity
  have hw0 : (0 : ℝ) < (3 / 4 : ℝ) ^ ℓ := by positivity
  have hrP0 : (0 : ℝ) < r * P := by positivity
  have hval : ((q : ℝ) / 2 * ((1 / 4) * (3 / 4) ^ ℓ)) ^ 2
      / (2 * (3 * r / 4 ^ (ℓ + 1) * P))
      = (q : ℝ) ^ 2 * (((3 / 4 : ℝ) ^ ℓ) ^ 2 * (4 : ℝ) ^ ℓ) / (96 * (r * P)) := by
    rw [pow_succ]
    field_simp
    ring
  have hkey : 2 * (1 / (192 * Λ)) * (q : ℝ) ^ 2 * (9 / 4 : ℝ) ^ ℓ
      = ((q : ℝ) ^ 2 * (9 / 4 : ℝ) ^ ℓ) / (96 * Λ) := by
    field_simp
    ring
  have hpow0 : (0 : ℝ) < (9 / 4 : ℝ) ^ ℓ := by positivity
  rw [hval, sq_chainWeight_mul_pow, hkey,
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hrP (mul_nonneg hq0 hpow0.le)]

lemma four_mul_le_chainWeight {r P Λ : ℝ} (hr : 0 < r) (hP : 0 < P) (hΛ : 0 < Λ)
    (hrP : r * P ≤ Λ) {q : ℕ} (hq : 24 * Λ ^ 2 ≤ (q : ℝ)) (ℓ : ℕ) :
    4 * Λ * (3 * r / 4 ^ (ℓ + 1) * P) ≤ (q : ℝ) / 2 * ((1 / 4) * (3 / 4) ^ ℓ) := by
  have hp4 : (0 : ℝ) < (4 : ℝ) ^ ℓ := by positivity
  have h3l : (1 : ℝ) ≤ (3 : ℝ) ^ ℓ := one_le_pow₀ (by norm_num)
  have hlhs : 4 * Λ * (3 * r / 4 ^ (ℓ + 1) * P) = 3 * Λ * (r * P) / 4 ^ ℓ := by
    rw [pow_succ]
    field_simp
  have hrhs : (q : ℝ) / 2 * ((1 / 4) * (3 / 4) ^ ℓ) = (q : ℝ) * 3 ^ ℓ / (8 * 4 ^ ℓ) := by
    rw [div_pow]
    field_simp
    ring
  rw [hlhs, hrhs, div_le_div_iff₀ hp4 (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hrP (by positivity : (0 : ℝ) ≤ 24 * Λ * 4 ^ ℓ),
    mul_le_mul_of_nonneg_left h3l (by positivity : (0 : ℝ) ≤ (q : ℝ) * 4 ^ ℓ),
    mul_le_mul_of_nonneg_right hq hp4.le, mul_nonneg hΛ.le hp4.le]

lemma cross_le_quarter {l₁ Λ V₂ B : ℝ} (hB : 0 < B) (hV₂ : 0 ≤ V₂)
    (hl₁ : l₁ ≤ 2 * Λ) (hVD : 4 * Λ * B ≤ V₂) :
    l₁ * V₂ / 2 ≤ V₂ ^ 2 / (4 * B) := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hl₁ hV₂, mul_le_mul_of_nonneg_right hVD hV₂, hB.le]

set_option maxHeartbeats 1000000 in

theorem IsSteinhausRMF.exists_measure_exists_gt_le {Ω : Type*} [MeasurableSpace Ω] {σ₀ Λ : ℝ}
    (hσ₀ : 1 / 3 < σ₀) (hΛ : 1 ≤ Λ) :
    ∃ C > 0, ∀ (f : Ω → ArithmeticFunction ℂ) (μ : Measure Ω), IsSteinhausRMF f μ →
      ∀ (σ V r : ℝ) (y₀ y : ℕ), σ₀ ≤ σ → 0 < r → 0 ≤ V →
        1 ≤ (∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-2 * σ)) →
        V ≤ Λ * (∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-2 * σ)) →
        r * (∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-2 * σ) * Real.log p) ≤ Λ →
          μ.real {ω | ∃ h ∈ Set.Ico 0 r,
              V < Real.log ‖randomEulerProductIco f y₀ y (heightLine σ h) ω‖}
            ≤ C * Real.exp (-(V ^ 2 / ∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-2 * σ))) := by
  have hΛ0 : (0 : ℝ) < Λ := by linarith
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = 1 / (192 * Λ) := ⟨_, rfl⟩
  have hc : (0 : ℝ) < c := by rw [hcdef]; positivity
  obtain ⟨q₀, hq₀def⟩ : ∃ q₀ : ℕ, q₀ = ⌈24 * Λ ^ 2 + 24 * Λ⌉₊ := ⟨_, rfl⟩
  have hq₀ge : (24 : ℝ) * Λ ^ 2 + 24 * Λ ≤ (q₀ : ℝ) := by rw [hq₀def]; exact Nat.le_ceil _
  obtain ⟨Λ', hΛ'def⟩ : ∃ Λ' : ℝ, Λ' = 3 * Λ + (q₀ : ℝ) + 3 := ⟨_, rfl⟩
  have hΛ'0 : (0 : ℝ) ≤ Λ' := by rw [hΛ'def]; positivity
  obtain ⟨Csum, hCsumdef⟩ : ∃ Csum : ℝ, Csum = 8 * Real.exp (2 * Λ)
      * (Real.exp ((2 * Λ) ^ 2 / (2 * c)) * (1 - Real.exp (-(c / 2)))⁻¹) := ⟨_, rfl⟩
  have hCsum0 : (0 : ℝ) ≤ Csum := by
    have h1 : Real.exp (-(c / 2)) < 1 := by
      rw [Real.exp_lt_one_iff]
      linarith
    have h2 : (0 : ℝ) < 1 - Real.exp (-(c / 2)) := by linarith
    rw [hCsumdef]
    positivity
  obtain ⟨Cb, hCb, hbase⟩ := IsSteinhausRMF.exists_measure_base_le (Ω := Ω) (σ₀ := σ₀)
    (Λ := Λ) (u₀ := (q₀ : ℝ) + 1) hσ₀ (by linarith) (by positivity)
  obtain ⟨Cl, hCl, hlink⟩ := IsSteinhausRMF.exists_measure_link_le (Ω := Ω) (σ₀ := σ₀)
    (Λ := Λ') hσ₀ hΛ'0
  refine ⟨(q₀ : ℝ) * Cb + Cb + Real.exp Cl * Csum, ?_, ?_⟩
  · have := Real.exp_pos Cl
    nlinarith [Nat.cast_nonneg (α := ℝ) q₀, hCb, hCsum0]
  intro f μ hf σ V r y₀ y hσ hr hV hA1 hVΛ hrP
  obtain ⟨X, hX, rfl⟩ := hf.exists_primeValues
  have hf : IsSteinhausRMF (fun ω => compMultExtension fun p => X p ω) μ := hX.isSteinhausRMF
  haveI := hf.isProbabilityMeasure
  have hA : (0 : ℝ) < ∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-2 * σ) := by linarith
  have hP : (0 : ℝ) < ∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-2 * σ) * Real.log p := by
    have h := log_two_mul_sum_le_sum_mul_log σ y₀ y
    have hl2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    nlinarith
  have hσ0 : (0 : ℝ) < σ := by linarith
  
  obtain ⟨G, hGdef⟩ : ∃ G : Set Ω, G = {ω | ∀ p ∈ primesIco y₀ y, ‖X p ω‖ ≤ 1} := ⟨_, rfl⟩
  have hGmeas : MeasurableSet G := by
    have hrw : {ω : Ω | ∀ p ∈ primesIco y₀ y, ‖X p ω‖ ≤ 1}
        = ⋂ p ∈ primesIco y₀ y, {ω : Ω | ‖X p ω‖ ≤ 1} := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_iInter]
    rw [hGdef, hrw]
    exact (primesIco y₀ y).measurableSet_biInter fun p hp =>
      measurableSet_le ((hX.measurable p (prime_of_mem_primesIco hp)).norm)
        measurable_const
  have hGnull : μ Gᶜ = 0 := by
    have h := ae_forall_norm_le_one_primesIco hX norm_le_one_steinhausLaw y₀ y
    rw [ae_iff] at h
    rw [hGdef, Set.compl_setOf]
    exact h
  obtain ⟨S, hSdef⟩ : ∃ S : ℝ → Ω → ℝ, S = fun t ω =>
      ∑ p ∈ primesIco y₀ y, localLog ((p : ℂ) ^ (-(heightLine σ t))) (X p ω) := ⟨_, rfl⟩
  have hSmeas : ∀ t : ℝ, Measurable (S t) := by
    intro t
    simp only [hSdef]
    exact Finset.measurable_sum _ fun p hp =>
      (measurable_localLog _).comp (hX.measurable p (prime_of_mem_primesIco hp))
  have hSeq : ∀ (t : ℝ) (ω : Ω), ω ∈ G →
      S t ω = Real.log ‖randomEulerProductIco (fun ω => compMultExtension fun p => X p ω) y₀ y
        (heightLine σ t) ω‖ := by
    intro t ω hω
    rw [hGdef] at hω
    simp only [hSdef]
    exact (log_norm_randomEulerProductIco_eq (by rw [re_heightLine]; exact hσ0) hω).symm
  
  obtain ⟨Lip, hLipdef⟩ : ∃ Lip : ℝ, Lip = (1 - (2 : ℝ) ^ (-σ))⁻¹
      * ∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-σ) * Real.log p := ⟨_, rfl⟩
  have hθ : (2 : ℝ) ^ (-σ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hLip0 : (0 : ℝ) ≤ Lip := by
    have h1 : (0 : ℝ) < 1 - (2 : ℝ) ^ (-σ) := by linarith
    have h2 : (0 : ℝ) ≤ ∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-σ) * Real.log p := by
      refine Finset.sum_nonneg fun p hp => ?_
      have hpp := prime_of_mem_primesIco hp
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.one_lt.le
      have hl := Real.log_nonneg hp1
      have hr0 : (0 : ℝ) ≤ (p : ℝ) ^ (-σ) := Real.rpow_nonneg (by linarith) _
      positivity
    rw [hLipdef]
    positivity
  have hLip : ∀ ω ∈ G, ∀ u v : ℝ, |S u ω - S v ω| ≤ Lip * |u - v| := by
    intro ω hω u v
    rw [hGdef] at hω
    have h := abs_sum_localLog_sub_le (B := primesIco y₀ y)
      (fun p hp => prime_of_mem_primesIco hp) hω
      (re_heightLine σ u) (re_heightLine σ v) hσ0
    rw [im_heightLine, im_heightLine] at h
    simp only [hSdef]
    rw [hLipdef]
    exact h
  obtain ⟨L, hL⟩ := exists_level_le (Lip := Lip) hr (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨Q, hQdef⟩ : ∃ Q : ℕ, Q = ⌈V⌉₊ + q₀ + 2 := ⟨_, rfl⟩
  have hQ1 : 1 ≤ Q := by rw [hQdef]; omega
  have hq₀Q : q₀ < Q := by rw [hQdef]; omega
  have hQge : V + (q₀ : ℝ) + 2 ≤ (Q : ℝ) := by
    rw [hQdef]
    push_cast
    have := Nat.le_ceil V
    linarith
  
  have htarget : μ.real {ω | ∃ h ∈ Set.Ico 0 r,
      V < Real.log ‖randomEulerProductIco (fun ω => compMultExtension fun p => X p ω) y₀ y
        (heightLine σ h) ω‖} = μ.real (G ∩ {ω | ∃ h ∈ Set.Ico 0 r, V < S h ω}) := by
    have hset : G ∩ {ω | ∃ h ∈ Set.Ico 0 r,
        V < Real.log ‖randomEulerProductIco (fun ω => compMultExtension fun p => X p ω) y₀ y
          (heightLine σ h) ω‖} = G ∩ {ω | ∃ h ∈ Set.Ico 0 r, V < S h ω} := by
      ext ω
      constructor
      · rintro ⟨hωG, h, hh, hlt⟩
        exact ⟨hωG, h, hh, by rw [hSeq h ω hωG]; exact hlt⟩
      · rintro ⟨hωG, h, hh, hlt⟩
        exact ⟨hωG, h, hh, by rw [← hSeq h ω hωG]; exact hlt⟩
    unfold MeasureTheory.Measure.real
    rw [measure_eq_measure_inter_of_compl_null hGnull, hset]
  rw [htarget]
  refine le_trans (measureReal_inter_exists_gt_le (μ := μ) (S := S) (G := G) (V := V)
    hr hQ1 hLip0 hLip hL) ?_
  
  have hVA : V ^ 2 / (∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-2 * σ)) ≤ Λ * V := by
    rw [div_le_iff₀ hA]
    nlinarith
  have hbase0 : μ.real (G ∩ {ω | V - 1 < S 0 ω})
      ≤ Cb * Real.exp (-(V ^ 2 / ∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-2 * σ))) := by
    refine hbase _ μ hf σ V 1 (heightLine σ 0) y₀ y _ (re_heightLine σ 0) hσ hV hA hVΛ
      (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) q₀])
      (hGmeas.inter (measurableSet_lt measurable_const (hSmeas 0))) ?_
    rintro ω ⟨hωG, hlt⟩
    simp only [Set.mem_setOf_eq] at hlt
    rw [← hSeq 0 ω hωG]
    linarith
  
  have hbrmeas : ∀ q : ℕ, MeasurableSet
      {ω : Ω | (q < Q → V - q - 1 < S 0 ω) ∧ S 0 ω ≤ V - q} := by
    intro q
    by_cases hqQ : q < Q
    · have hrw : {ω : Ω | (q < Q → V - q - 1 < S 0 ω) ∧ S 0 ω ≤ V - q}
          = {ω : Ω | V - q - 1 < S 0 ω} ∩ {ω : Ω | S 0 ω ≤ V - q} := by
        ext ω
        simp only [Set.mem_setOf_eq, Set.mem_inter_iff]
        exact ⟨fun h => ⟨h.1 hqQ, h.2⟩, fun h => ⟨fun _ => h.1, h.2⟩⟩
      rw [hrw]
      exact (measurableSet_lt measurable_const (hSmeas 0)).inter
        (measurableSet_le (hSmeas 0) measurable_const)
    · have hrw : {ω : Ω | (q < Q → V - q - 1 < S 0 ω) ∧ S 0 ω ≤ V - q}
          = {ω : Ω | S 0 ω ≤ V - q} := by
        ext ω
        simp only [Set.mem_setOf_eq]
        exact ⟨fun h => h.2, fun h => ⟨fun hc => absurd hc hqQ, h⟩⟩
      rw [hrw]
      exact measurableSet_le (hSmeas 0) measurable_const
  
  have hsmall : ∀ q ∈ Finset.Ioc 0 q₀,
      μ.real (⋃ ℓ ∈ Finset.range L, ⋃ i ∈ Finset.range (4 ^ (ℓ + 1)),
        (G ∩ {ω | (q < Q → V - q - 1 < S 0 ω) ∧ S 0 ω ≤ V - q}
          ∩ {ω | (q : ℝ) / 2 * ((1 / 4) * (3 / 4) ^ ℓ)
              ≤ S ((i : ℝ) * (r / 4 ^ (ℓ + 1))) ω
                - S (((4 * (i / 4) : ℕ) : ℝ) * (r / 4 ^ (ℓ + 1))) ω}))
      ≤ Cb * Real.exp (-(V ^ 2 / ∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-2 * σ))) := by
    intro q hq
    have hq₀ : q ≤ q₀ := (Finset.mem_Ioc.1 hq).2
    have hqQ : q < Q := lt_of_le_of_lt hq₀ hq₀Q
    have hsub : (⋃ ℓ ∈ Finset.range L, ⋃ i ∈ Finset.range (4 ^ (ℓ + 1)),
        (G ∩ {ω | (q < Q → V - q - 1 < S 0 ω) ∧ S 0 ω ≤ V - q}
          ∩ {ω | (q : ℝ) / 2 * ((1 / 4) * (3 / 4) ^ ℓ)
              ≤ S ((i : ℝ) * (r / 4 ^ (ℓ + 1))) ω
                - S (((4 * (i / 4) : ℕ) : ℝ) * (r / 4 ^ (ℓ + 1))) ω}))
        ⊆ G ∩ {ω | (q < Q → V - q - 1 < S 0 ω) ∧ S 0 ω ≤ V - q} := by
      refine Set.iUnion₂_subset fun ℓ _ => Set.iUnion₂_subset fun i _ => ?_
      exact Set.inter_subset_left
    refine le_trans (measureReal_mono hsub (measure_ne_top _ _)) ?_
    refine hbase _ μ hf σ V ((q : ℝ) + 1) (heightLine σ 0) y₀ y _ (re_heightLine σ 0) hσ hV hA
      hVΛ (by positivity) ?_ (hGmeas.inter (hbrmeas q)) ?_
    · have hcast : (q : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hq₀
      linarith
    · rintro ω ⟨hωG, hbr, -⟩
      rw [← hSeq 0 ω hωG]
      have := hbr hqQ
      linarith
  
  obtain ⟨AA, hAAdef⟩ : ∃ AA : ℝ, AA = ∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-2 * σ) := ⟨_, rfl⟩
  obtain ⟨PP, hPPdef⟩ : ∃ PP : ℝ,
      PP = ∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-2 * σ) * Real.log p := ⟨_, rfl⟩
  have hPlow : Real.log 2 * AA ≤ PP := by
    rw [hAAdef, hPPdef]
    exact log_two_mul_sum_le_sum_mul_log σ y₀ y
  rw [← hAAdef] at hA hA1 hVΛ hbase0 hsmall ⊢
  rw [← hPPdef] at hP hrP
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hVA : V ^ 2 / AA ≤ Λ * V := by
    rw [div_le_iff₀ hA]
    nlinarith
  have hq₀R : (0 : ℝ) ≤ (q₀ : ℝ) := Nat.cast_nonneg q₀
  have hQupper : (Q : ℝ) ≤ V + (q₀ : ℝ) + 3 := by
    rw [hQdef]
    push_cast
    have := Nat.ceil_lt_add_one hV
    linarith
  
  have hterm : ∀ q ℓ i : ℕ, q₀ < q → q ≤ Q → ∀ E : Set Ω, MeasurableSet E → E ⊆ G →
      (∀ ω ∈ E, q < Q → V - q - 1 < S 0 ω) →
      (∀ ω ∈ E, (q : ℝ) / 2 * ((1 / 4) * (3 / 4) ^ ℓ)
        ≤ S ((i : ℝ) * (r / 4 ^ (ℓ + 1))) ω
          - S (((4 * (i / 4) : ℕ) : ℝ) * (r / 4 ^ (ℓ + 1))) ω) →
      μ.real E ≤ Real.exp Cl
        * Real.exp (-(V ^ 2 / AA) + 2 * Λ * ((q : ℝ) + 1)
          - c * (q : ℝ) ^ 2 * (9 / 4) ^ ℓ) := by
    intro q ℓ i hq₀q hqQ' E hEmeas hEG hE1 hE2
    have hqR : (24 : ℝ) * Λ ^ 2 + 24 * Λ ≤ (q : ℝ) := by
      have h1 : (q₀ : ℝ) < (q : ℝ) := by exact_mod_cast hq₀q
      linarith
    have hq0R : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
    have hqQR : (q : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hqQ'
    have hp4 : (0 : ℝ) < (4 : ℝ) ^ ℓ := by positivity
    have hgap : |(i : ℝ) * (r / 4 ^ (ℓ + 1)) - ((4 * (i / 4) : ℕ) : ℝ) * (r / 4 ^ (ℓ + 1))|
        ≤ 3 * r / 4 ^ (ℓ + 1) := by
      have hdm : 4 * (i / 4) + i % 4 = i := Nat.div_add_mod i 4
      have hcast : (i : ℝ) - ((4 * (i / 4) : ℕ) : ℝ) = ((i % 4 : ℕ) : ℝ) := by
        have h := congrArg (fun n : ℕ => (n : ℝ)) hdm
        push_cast at h ⊢
        linarith
      have hmod3 : ((i % 4 : ℕ) : ℝ) ≤ 3 := by
        have h : i % 4 ≤ 3 := by omega
        exact_mod_cast h
      have hr4 : (0 : ℝ) < r / 4 ^ (ℓ + 1) := by positivity
      rw [← sub_mul, hcast, abs_of_nonneg (by positivity),
        show 3 * r / 4 ^ (ℓ + 1) = 3 * (r / 4 ^ (ℓ + 1)) by ring]
      exact mul_le_mul_of_nonneg_right hmod3 hr4.le
    have hD0 : (0 : ℝ) < 3 * r / 4 ^ (ℓ + 1) := by positivity
    have hBpos : (0 : ℝ) < 3 * r / 4 ^ (ℓ + 1) * PP := by positivity
    have hw1 : ((3 : ℝ) / 4) ^ ℓ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hV2ge : (0 : ℝ) ≤ (q : ℝ) / 2 * ((1 / 4) * (3 / 4) ^ ℓ) := by positivity
    have hV2small : (q : ℝ) / 2 * ((1 / 4) * (3 / 4) ^ ℓ) ≤ (q : ℝ) / 8 := by
      linarith [mul_le_mul_of_nonneg_left hw1 hq0R]
    have hV2P : (q : ℝ) / 2 * ((1 / 4) * (3 / 4) ^ ℓ) / PP ≤ Λ' := by
      rw [div_le_iff₀ hP, hΛ'def]
      have h2 : V + (q₀ : ℝ) + 3 ≤ (Λ + (q₀ : ℝ) + 3) * AA := by
        have hz := mul_le_mul_of_nonneg_left hA1 (by linarith : (0 : ℝ) ≤ (q₀ : ℝ) + 3)
        linarith only [hz, hVΛ]
      have h3 : (3 * Λ + (q₀ : ℝ) + 3) * (Real.log 2 * AA)
          ≤ (3 * Λ + (q₀ : ℝ) + 3) * PP :=
        mul_le_mul_of_nonneg_left hPlow (by linarith)
      have hscal : (Λ + (q₀ : ℝ) + 3) / 8 ≤ (3 * Λ + (q₀ : ℝ) + 3) * Real.log 2 := by
        have hz := mul_le_mul_of_nonneg_left hlog2.le
          (show (0 : ℝ) ≤ 3 * Λ + (q₀ : ℝ) + 3 by linarith)
        linarith only [hz, hq₀R, hΛ0.le]
      have h4 := mul_le_mul_of_nonneg_right hscal hA.le
      linarith only [hV2small, hqQR, hQupper, h2, h3, h4]
    have hnum := two_mul_le_sq_div_two_mul hr hP hΛ0 hrP q ℓ
    rw [← hcdef] at hnum
    have hhalves : ((q : ℝ) / 2 * ((1 / 4) * (3 / 4) ^ ℓ)) ^ 2
        / (2 * (3 * r / 4 ^ (ℓ + 1) * PP))
        = 2 * (((q : ℝ) / 2 * ((1 / 4) * (3 / 4) ^ ℓ)) ^ 2
          / (4 * (3 * r / 4 ^ (ℓ + 1) * PP))) := by
      field_simp
      ring
    have hquarter : c * (q : ℝ) ^ 2 * (9 / 4) ^ ℓ
        ≤ ((q : ℝ) / 2 * ((1 / 4) * (3 / 4) ^ ℓ)) ^ 2
          / (4 * (3 * r / 4 ^ (ℓ + 1) * PP)) := by linarith
    rcases le_or_gt 0 (V - (q : ℝ) - 1) with hpos | hneg
    · have hqQ : q < Q := by
        have h1 : (q : ℝ) < (Q : ℝ) := by linarith
        exact_mod_cast h1
      have hl1 : (0 : ℝ) ≤ 2 * (V - (q : ℝ) - 1) / AA := by positivity
      have hl1two : 2 * (V - (q : ℝ) - 1) / AA ≤ 2 * Λ := by
        rw [div_le_iff₀ hA]
        linarith only [hVΛ, hq0R]
      have hl1Λ : 2 * (V - (q : ℝ) - 1) / AA ≤ Λ' := by
        rw [hΛ'def]
        linarith
      have hVD := four_mul_le_chainWeight hr hP hΛ0 hrP (by linarith : 24 * Λ ^ 2 ≤ (q : ℝ)) ℓ
      have hcross := cross_le_quarter hBpos hV2ge hl1two hVD
      have hshift := sq_div_sub_lower (A := AA) (V := V) (u := (q : ℝ) + 1) (Λ := Λ)
        hA (by positivity) hVΛ
      have hsq : (2 * (V - (q : ℝ) - 1) / AA) ^ 2 / 4 * AA
          - 2 * (V - (q : ℝ) - 1) / AA * (V - (q : ℝ) - 1)
          = -((V - ((q : ℝ) + 1)) ^ 2 / AA) := by
        field_simp
        ring
      have h := hlink _ μ hf (2 * (V - (q : ℝ) - 1) / AA) σ (V - (q : ℝ) - 1)
        ((q : ℝ) / 2 * ((1 / 4) * (3 / 4) ^ ℓ)) (3 * r / 4 ^ (ℓ + 1))
        ((i : ℝ) * (r / 4 ^ (ℓ + 1))) (((4 * (i / 4) : ℕ) : ℝ) * (r / 4 ^ (ℓ + 1))) y₀ y E
        hl1 hl1Λ hσ hgap hV2ge hD0 (hPPdef ▸ hP) (hPPdef ▸ hV2P) hEmeas
        (fun ω hω => by
          rw [← hSeq 0 ω (hEG hω)]
          exact le_of_lt (hE1 ω hω hqQ))
        (fun ω hω => by
          rw [← hSeq _ ω (hEG hω), ← hSeq _ ω (hEG hω)]
          exact hE2 ω hω)
      rw [← hAAdef, ← hPPdef] at h
      refine le_trans h ?_
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      linarith only [hsq, hshift, hcross, hquarter, hhalves]
    · obtain ⟨V₁, hV₁def⟩ : ∃ V₁ : ℝ, V₁ = -∑ p ∈ primesIco y₀ y,
          Real.log (1 + ((p : ℕ) : ℝ) ^ (-(heightLine σ 0).re)) := ⟨_, rfl⟩
      have hE1' : ∀ ω ∈ E, V₁
            ≤ Real.log ‖randomEulerProductIco (fun ω => compMultExtension fun p => X p ω) y₀ y
              (heightLine σ 0) ω‖ := by
        intro ω hω
        have hωG : ω ∈ G := hEG hω
        rw [hGdef] at hωG
        rw [hV₁def]
        exact le_log_norm_randomEulerProductIco (by rw [re_heightLine]; exact hσ0) hωG
      have hΛq : (0 : ℝ) ≤ Λ * ((q : ℝ) + 1) := by positivity
      have hΛV : Λ * V ≤ Λ * ((q : ℝ) + 1) := by
        have hz := mul_pos hΛ0 (show (0 : ℝ) < (q : ℝ) + 1 - V by linarith only [hneg])
        linarith only [hz]
      have hcq : (0 : ℝ) ≤ c * (q : ℝ) ^ 2 * (9 / 4) ^ ℓ :=
        mul_nonneg (mul_nonneg hc.le (sq_nonneg _))
          (pow_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 4) ℓ)
      have h := hlink _ μ hf 0 σ V₁
        ((q : ℝ) / 2 * ((1 / 4) * (3 / 4) ^ ℓ)) (3 * r / 4 ^ (ℓ + 1))
        ((i : ℝ) * (r / 4 ^ (ℓ + 1))) (((4 * (i / 4) : ℕ) : ℝ) * (r / 4 ^ (ℓ + 1))) y₀ y E
        le_rfl hΛ'0 hσ hgap hV2ge hD0 (hPPdef ▸ hP) (hPPdef ▸ hV2P) hEmeas hE1'
        (fun ω hω => by
          rw [← hSeq _ ω (hEG hω), ← hSeq _ ω (hEG hω)]
          exact hE2 ω hω)
      rw [← hAAdef, ← hPPdef] at h
      refine le_trans h ?_
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      linarith only [hhalves, hquarter, hVA, hΛV, hΛq, hcq]
  
  have hbig : ∀ q ∈ Finset.Ioc q₀ Q,
      μ.real (⋃ ℓ ∈ Finset.range L, ⋃ i ∈ Finset.range (4 ^ (ℓ + 1)),
        (G ∩ {ω | (q < Q → V - q - 1 < S 0 ω) ∧ S 0 ω ≤ V - q}
          ∩ {ω | (q : ℝ) / 2 * ((1 / 4) * (3 / 4) ^ ℓ)
              ≤ S ((i : ℝ) * (r / 4 ^ (ℓ + 1))) ω
                - S (((4 * (i / 4) : ℕ) : ℝ) * (r / 4 ^ (ℓ + 1))) ω}))
      ≤ Real.exp Cl * ∑ ℓ ∈ Finset.range L, (4 : ℝ) ^ (ℓ + 1)
          * Real.exp (-(V ^ 2 / AA) + 2 * Λ * ((q : ℝ) + 1)
            - c * (q : ℝ) ^ 2 * (9 / 4) ^ ℓ) := by
    intro q hq
    have hq₀q : q₀ < q := (Finset.mem_Ioc.1 hq).1
    have hqQ' : q ≤ Q := (Finset.mem_Ioc.1 hq).2
    rw [Finset.mul_sum]
    refine le_trans (measureReal_biUnion_finset_le _ _) (Finset.sum_le_sum fun ℓ _ => ?_)
    refine le_trans (measureReal_biUnion_finset_le _ _) ?_
    have hb : ∀ i ∈ Finset.range (4 ^ (ℓ + 1)),
        μ.real (G ∩ {ω | (q < Q → V - q - 1 < S 0 ω) ∧ S 0 ω ≤ V - q}
          ∩ {ω | (q : ℝ) / 2 * ((1 / 4) * (3 / 4) ^ ℓ)
              ≤ S ((i : ℝ) * (r / 4 ^ (ℓ + 1))) ω
                - S (((4 * (i / 4) : ℕ) : ℝ) * (r / 4 ^ (ℓ + 1))) ω})
        ≤ Real.exp Cl * Real.exp (-(V ^ 2 / AA) + 2 * Λ * ((q : ℝ) + 1)
            - c * (q : ℝ) ^ 2 * (9 / 4) ^ ℓ) := by
      intro i _
      refine hterm q ℓ i hq₀q hqQ' _
        ((hGmeas.inter (hbrmeas q)).inter
          (measurableSet_le measurable_const ((hSmeas _).sub (hSmeas _))))
        (fun ω hω => hω.1.1) (fun ω hω hlt => hω.1.2.1 hlt) (fun ω hω => hω.2)
    refine le_trans (Finset.sum_le_sum hb) ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    exact le_of_eq (by ring)
  
  have hIcc : (Finset.Icc 1 Q : Finset ℕ) = Finset.Ioc 0 Q := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [hIcc, ← Finset.sum_Ioc_consecutive _ (Nat.zero_le q₀) hq₀Q.le]
  have hsum1 := Finset.sum_le_sum hsmall
  rw [Finset.sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul] at hsum1
  have hsum2 := Finset.sum_le_sum hbig
  rw [← Finset.mul_sum] at hsum2
  have hT : ∀ q ∈ Finset.Ioc q₀ Q, 3 ≤ c * (q : ℝ) ^ 2 := by
    intro q hq
    have hq₀q : q₀ < q := (Finset.mem_Ioc.1 hq).1
    have h1 : (q₀ : ℝ) < (q : ℝ) := by exact_mod_cast hq₀q
    have hqR : (24 : ℝ) * Λ ≤ (q : ℝ) := by
      nlinarith only [hq₀ge, h1, hΛ0.le, sq_nonneg Λ]
    have hq2 : 576 * Λ ^ 2 ≤ (q : ℝ) ^ 2 := by nlinarith only [hqR, hΛ0.le]
    rw [hcdef, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    nlinarith only [hq2, hΛ, hΛ0.le]
  have hchain := sum_chaining_le (W := V ^ 2 / AA) (Λ := Λ) (c := c) hc
    (Finset.Ioc q₀ Q) hT L
  rw [← hCsumdef] at hchain
  have hexpCl : (0 : ℝ) < Real.exp Cl := Real.exp_pos Cl
  have hfin := mul_le_mul_of_nonneg_left hchain hexpCl.le
  nlinarith only [hbase0, hsum1, hsum2, hfin]

lemma norm_cpow_neg_mul_I {p : ℕ} (hp : 0 < p) (h₀ : ℝ) :
    ‖(p : ℂ) ^ (-((h₀ : ℂ) * Complex.I))‖ = 1 := by
  rw [Complex.norm_natCast_cpow_of_pos hp]
  simp

lemma heightLine_add (σ h₀ u : ℝ) :
    heightLine σ (h₀ + u) = heightLine σ u + (h₀ : ℂ) * Complex.I := by
  simp only [heightLine]
  push_cast
  ring

lemma localLog_cpow_neg_mul {p : ℕ} (hp : 0 < p) (h₀ : ℝ) (s z : ℂ) :
    localLog ((p : ℂ) ^ (-s)) ((p : ℂ) ^ (-((h₀ : ℂ) * Complex.I)) * z)
      = localLog ((p : ℂ) ^ (-(s + (h₀ : ℂ) * Complex.I))) z := by
  have hp0 : ((p : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne'
  have hsplit : (p : ℂ) ^ (-(s + (h₀ : ℂ) * Complex.I))
      = (p : ℂ) ^ (-s) * (p : ℂ) ^ (-((h₀ : ℂ) * Complex.I)) := by
    rw [neg_add, Complex.cpow_add _ _ hp0]
  rw [localLog, localLog, hsplit,
    show ((p : ℂ) ^ (-((h₀ : ℂ) * Complex.I)) * z) * (p : ℂ) ^ (-s)
      = z * ((p : ℂ) ^ (-s) * (p : ℂ) ^ (-((h₀ : ℂ) * Complex.I))) from by ring]

lemma log_norm_randomEulerProductIco_rotate {Ω : Type*} {X : ℕ → Ω → ℂ} {y₀ y : ℕ} {σ h₀ u : ℝ}
    (hσ : 0 < σ) {ω : Ω} (hω : ∀ p ∈ primesIco y₀ y, ‖X p ω‖ ≤ 1) :
    Real.log ‖randomEulerProductIco (fun ω => compMultExtension fun p =>
        (p : ℂ) ^ (-((h₀ : ℂ) * Complex.I)) * X p ω) y₀ y (heightLine σ u) ω‖
      = Real.log ‖randomEulerProductIco (fun ω => compMultExtension fun p => X p ω) y₀ y
          (heightLine σ (h₀ + u)) ω‖ := by
  have hω' : ∀ p ∈ primesIco y₀ y,
      ‖(p : ℂ) ^ (-((h₀ : ℂ) * Complex.I)) * X p ω‖ ≤ 1 := by
    intro p hp
    rw [norm_mul, norm_cpow_neg_mul_I (prime_of_mem_primesIco hp).pos, one_mul]
    exact hω p hp
  rw [log_norm_randomEulerProductIco_eq (by rw [re_heightLine]; exact hσ) hω',
    log_norm_randomEulerProductIco_eq (by rw [re_heightLine]; exact hσ) hω, heightLine_add]
  exact Finset.sum_congr rfl fun p hp =>
    localLog_cpow_neg_mul (prime_of_mem_primesIco hp).pos h₀ _ _

theorem IsSteinhausRMF.exists_measure_exists_gt_le_shift {Ω : Type*} [MeasurableSpace Ω]
    {σ₀ Λ : ℝ} (hσ₀ : 1 / 3 < σ₀) (hΛ : 1 ≤ Λ) :
    ∃ C > 0, ∀ (f : Ω → ArithmeticFunction ℂ) (μ : Measure Ω), IsSteinhausRMF f μ →
      ∀ (σ V r h₀ : ℝ) (y₀ y : ℕ), σ₀ ≤ σ → 0 < r → 0 ≤ V →
        1 ≤ (∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-2 * σ)) →
        V ≤ Λ * (∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-2 * σ)) →
        r * (∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-2 * σ) * Real.log p) ≤ Λ →
          μ.real {ω | ∃ h ∈ Set.Ico h₀ (h₀ + r),
              V < Real.log ‖randomEulerProductIco f y₀ y (heightLine σ h) ω‖}
            ≤ C * Real.exp (-(V ^ 2 / ∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-2 * σ))) := by
  obtain ⟨C, hC, H⟩ := IsSteinhausRMF.exists_measure_exists_gt_le (Ω := Ω) hσ₀ hΛ
  refine ⟨C, hC, ?_⟩
  intro f μ hf σ V r h₀ y₀ y hσ hr hV hA1 hVΛ hrP
  obtain ⟨X, hX, rfl⟩ := hf.exists_primeValues
  have hσ0 : (0 : ℝ) < σ := by linarith
  have hX' := hX.mul_unimodular (c := fun p : ℕ => (p : ℂ) ^ (-((h₀ : ℂ) * Complex.I)))
    (fun p hp => norm_cpow_neg_mul_I hp h₀)
  obtain ⟨G, hGdef⟩ : ∃ G : Set Ω, G = {ω | ∀ p ∈ primesIco y₀ y, ‖X p ω‖ ≤ 1} := ⟨_, rfl⟩
  have hGnull : μ Gᶜ = 0 := by
    have h := ae_forall_norm_le_one_primesIco hX norm_le_one_steinhausLaw y₀ y
    rw [ae_iff] at h
    rw [hGdef, Set.compl_setOf]
    exact h
  have hset : G ∩ {ω | ∃ h ∈ Set.Ico h₀ (h₀ + r),
        V < Real.log ‖randomEulerProductIco (fun ω => compMultExtension fun p => X p ω) y₀ y
          (heightLine σ h) ω‖}
      = G ∩ {ω | ∃ u ∈ Set.Ico (0 : ℝ) r,
        V < Real.log ‖randomEulerProductIco (fun ω => compMultExtension fun p =>
          (p : ℂ) ^ (-((h₀ : ℂ) * Complex.I)) * X p ω) y₀ y (heightLine σ u) ω‖} := by
    ext ω
    constructor
    · rintro ⟨hωG, h, hh, hlt⟩
      have hωu : ∀ p ∈ primesIco y₀ y, ‖X p ω‖ ≤ 1 := by rw [hGdef] at hωG; exact hωG
      refine ⟨hωG, h - h₀, ?_, ?_⟩
      · simp only [Set.mem_Ico] at hh ⊢
        exact ⟨by linarith [hh.1], by linarith [hh.2]⟩
      · rw [log_norm_randomEulerProductIco_rotate hσ0 hωu, show h₀ + (h - h₀) = h from by ring]
        exact hlt
    · rintro ⟨hωG, u, hu, hlt⟩
      have hωu : ∀ p ∈ primesIco y₀ y, ‖X p ω‖ ≤ 1 := by rw [hGdef] at hωG; exact hωG
      refine ⟨hωG, h₀ + u, ?_, ?_⟩
      · simp only [Set.mem_Ico] at hu ⊢
        exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
      · rw [← log_norm_randomEulerProductIco_rotate hσ0 hωu]
        exact hlt
  calc μ.real {ω | ∃ h ∈ Set.Ico h₀ (h₀ + r),
        V < Real.log ‖randomEulerProductIco (fun ω => compMultExtension fun p => X p ω) y₀ y
          (heightLine σ h) ω‖}
      = μ.real {ω | ∃ u ∈ Set.Ico (0 : ℝ) r,
          V < Real.log ‖randomEulerProductIco (fun ω => compMultExtension fun p =>
            (p : ℂ) ^ (-((h₀ : ℂ) * Complex.I)) * X p ω) y₀ y (heightLine σ u) ω‖} := by
        unfold MeasureTheory.Measure.real
        rw [measure_eq_measure_inter_of_compl_null hGnull _, hset,
          ← measure_eq_measure_inter_of_compl_null hGnull _]
    _ ≤ C * Real.exp (-(V ^ 2 / ∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-2 * σ))) :=
        H _ μ hX'.isSteinhausRMF σ V r y₀ y hσ hr hV hA1 hVΛ hrP

lemma rpow_prime_neg_two_mul_le {σ : ℝ} (hσ : 1 / 3 ≤ σ) {p : ℕ} (hp : 2 ≤ p) :
    (p : ℝ) ^ (-2 * σ) ≤ 3 / 4 := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have h1 : (p : ℝ) ^ (-2 * σ) ≤ (2 : ℝ) ^ (-2 * σ) :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by linarith)
  have h2 : (2 : ℝ) ^ (-2 * σ) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h3 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 3 / 4 := by
    rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    rw [inv_eq_one_div, div_le_iff₀ hpos]
    nlinarith [hsq, hpos]
  linarith

lemma localLog_add_localLog_neg {w z : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ < 1) :
    localLog w z + localLog w ((-1 : ℂ) * z) = -Real.log ‖1 - (z * w) ^ 2‖ := by
  have hz' : ‖(-1 : ℂ) * z‖ ≤ 1 := by rwa [norm_mul, norm_neg, norm_one, one_mul]
  have h1 := norm_one_sub_mul_pos hz hw
  have h2 := norm_one_sub_mul_pos hz' hw
  have hprod : (1 - z * w) * (1 - ((-1 : ℂ) * z) * w) = 1 - (z * w) ^ 2 := by ring
  rw [localLog, localLog, ← hprod, norm_mul, Real.log_mul (ne_of_gt h1) (ne_of_gt h2)]
  ring

lemma abs_log_norm_one_sub_le {v : ℂ} (hv : ‖v‖ < 1) :
    |Real.log ‖1 - v‖| ≤ ‖v‖ / (1 - ‖v‖) := by
  have hu0 : (0 : ℝ) ≤ ‖v‖ := norm_nonneg v
  have h1 : (0 : ℝ) < 1 - ‖v‖ := by linarith
  have hlow : 1 - ‖v‖ ≤ ‖1 - v‖ := by
    have h := norm_sub_norm_le (1 : ℂ) v
    simpa using h
  have hup : ‖1 - v‖ ≤ 1 + ‖v‖ := by
    have h := norm_sub_le (1 : ℂ) v
    simpa using h
  have hpos : (0 : ℝ) < ‖1 - v‖ := lt_of_lt_of_le h1 hlow
  have hA : Real.log (1 - ‖v‖) ≤ Real.log ‖1 - v‖ := Real.log_le_log h1 hlow
  have hB : Real.log ‖1 - v‖ ≤ Real.log (1 + ‖v‖) := Real.log_le_log hpos hup
  have hC : Real.log (1 + ‖v‖) ≤ -Real.log (1 - ‖v‖) := by
    have h2 : (1 + ‖v‖) * (1 - ‖v‖) ≤ 1 := by nlinarith
    have h3 := Real.log_le_log (by positivity : (0 : ℝ) < (1 + ‖v‖) * (1 - ‖v‖)) h2
    rw [Real.log_mul (by positivity) (ne_of_gt h1), Real.log_one] at h3
    linarith
  have hD : -Real.log (1 - ‖v‖) ≤ ‖v‖ / (1 - ‖v‖) := by
    have h := log_inv_one_sub_le (θ := ‖v‖) hv
    rw [Real.log_inv] at h
    linarith
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

lemma neg_log_norm_randomEulerProductIco_le {Ω : Type*} {X : ℕ → Ω → ℂ} {y₀ y : ℕ} {s : ℂ}
    (hs : 1 / 3 ≤ s.re) {ω : Ω} (hω : ∀ p ∈ primesIco y₀ y, ‖X p ω‖ ≤ 1) :
    -Real.log ‖randomEulerProductIco (fun ω => compMultExtension fun p => X p ω) y₀ y s ω‖
      ≤ Real.log ‖randomEulerProductIco (fun ω => compMultExtension fun p =>
            (-1 : ℂ) * X p ω) y₀ y s ω‖
          + 4 * ∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-2 * s.re) := by
  have hs0 : (0 : ℝ) < s.re := by linarith
  have hω' : ∀ p ∈ primesIco y₀ y, ‖(-1 : ℂ) * X p ω‖ ≤ 1 := by
    intro p hp
    rw [norm_mul, norm_neg, norm_one, one_mul]
    exact hω p hp
  rw [log_norm_randomEulerProductIco_eq hs0 hω, log_norm_randomEulerProductIco_eq hs0 hω']
  have hterm : ∀ p ∈ primesIco y₀ y,
      -localLog ((p : ℂ) ^ (-s)) (X p ω)
        ≤ localLog ((p : ℂ) ^ (-s)) ((-1 : ℂ) * X p ω) + 4 * (p : ℝ) ^ (-2 * s.re) := by
    intro p hp
    have hpp := prime_of_mem_primesIco hp
    have hw : ‖(p : ℂ) ^ (-s)‖ = (p : ℝ) ^ (-s.re) := by
      rw [Complex.norm_natCast_cpow_of_pos hpp.pos, Complex.neg_re]
    have hwlt : ‖(p : ℂ) ^ (-s)‖ < 1 := norm_prime_cpow_neg_lt_one hpp hs0
    have hkey := localLog_add_localLog_neg (hω p hp) hwlt
    have hsq : ((p : ℝ) ^ (-s.re)) ^ 2 = (p : ℝ) ^ (-2 * s.re) := by
      rw [← Real.rpow_natCast ((p : ℝ) ^ (-s.re)) 2, ← Real.rpow_mul (by positivity)]
      norm_num
      ring_nf
    have hnv : ‖(X p ω * (p : ℂ) ^ (-s)) ^ 2‖ ≤ (p : ℝ) ^ (-2 * s.re) := by
      rw [norm_pow, norm_mul, hw, ← hsq]
      have h0 : (0 : ℝ) ≤ (p : ℝ) ^ (-s.re) := Real.rpow_nonneg (by positivity) _
      have ha : ‖X p ω‖ ≤ 1 := hω p hp
      have ha0 : (0 : ℝ) ≤ ‖X p ω‖ := norm_nonneg _
      calc (‖X p ω‖ * (p : ℝ) ^ (-s.re)) ^ 2
          = ‖X p ω‖ ^ 2 * ((p : ℝ) ^ (-s.re)) ^ 2 := by ring
        _ ≤ 1 * ((p : ℝ) ^ (-s.re)) ^ 2 :=
            mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
        _ = ((p : ℝ) ^ (-s.re)) ^ 2 := one_mul _
    have h34 : ‖(X p ω * (p : ℂ) ^ (-s)) ^ 2‖ ≤ 3 / 4 :=
      le_trans hnv (rpow_prime_neg_two_mul_le (by linarith) hpp.two_le)
    have hvlt : ‖(X p ω * (p : ℂ) ^ (-s)) ^ 2‖ < 1 := by linarith
    have habs := abs_log_norm_one_sub_le hvlt
    have hfrac : ‖(X p ω * (p : ℂ) ^ (-s)) ^ 2‖ / (1 - ‖(X p ω * (p : ℂ) ^ (-s)) ^ 2‖)
        ≤ 4 * (p : ℝ) ^ (-2 * s.re) := by
      have hpos : (0 : ℝ) < 1 - ‖(X p ω * (p : ℂ) ^ (-s)) ^ 2‖ := by linarith
      rw [div_le_iff₀ hpos]
      nlinarith [norm_nonneg ((X p ω * (p : ℂ) ^ (-s)) ^ 2), hnv]
    have hle := (abs_le.1 habs).2
    linarith [hkey]
  calc -∑ p ∈ primesIco y₀ y, localLog ((p : ℂ) ^ (-s)) (X p ω)
      = ∑ p ∈ primesIco y₀ y, -localLog ((p : ℂ) ^ (-s)) (X p ω) := by
        rw [Finset.sum_neg_distrib]
    _ ≤ ∑ p ∈ primesIco y₀ y, (localLog ((p : ℂ) ^ (-s)) ((-1 : ℂ) * X p ω)
          + 4 * (p : ℝ) ^ (-2 * s.re)) := Finset.sum_le_sum hterm
    _ = ∑ p ∈ primesIco y₀ y, localLog ((p : ℂ) ^ (-s)) ((-1 : ℂ) * X p ω)
          + 4 * ∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-2 * s.re) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]

theorem IsSteinhausRMF.exists_measure_exists_lt_le {Ω : Type*} [MeasurableSpace Ω]
    {σ₀ Λ : ℝ} (hσ₀ : 1 / 3 < σ₀) (hΛ : 1 ≤ Λ) :
    ∃ C > 0, ∀ (f : Ω → ArithmeticFunction ℂ) (μ : Measure Ω), IsSteinhausRMF f μ →
      ∀ (σ W r h₀ : ℝ) (y₀ y : ℕ), σ₀ ≤ σ → 0 < r → 0 ≤ W →
        1 ≤ (∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-2 * σ)) →
        W ≤ Λ * (∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-2 * σ)) →
        r * (∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-2 * σ) * Real.log p) ≤ Λ →
          μ.real {ω | ∃ h ∈ Set.Ico h₀ (h₀ + r),
              W + 4 * (∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-2 * σ))
                < -Real.log ‖randomEulerProductIco f y₀ y (heightLine σ h) ω‖}
            ≤ C * Real.exp (-(W ^ 2 / ∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-2 * σ))) := by
  obtain ⟨C, hC, H⟩ := IsSteinhausRMF.exists_measure_exists_gt_le_shift (Ω := Ω) hσ₀ hΛ
  refine ⟨C, hC, ?_⟩
  intro f μ hf σ W r h₀ y₀ y hσ hr hW hA1 hWΛ hrP
  obtain ⟨X, hX, rfl⟩ := hf.exists_primeValues
  haveI := hX.isProbabilityMeasure
  have hσ13 : (1 : ℝ) / 3 ≤ σ := by linarith
  have hX' := hX.mul_unimodular (c := fun _ : ℕ => (-1 : ℂ))
    (fun _ _ => by rw [norm_neg, norm_one])
  obtain ⟨G, hGdef⟩ : ∃ G : Set Ω, G = {ω | ∀ p ∈ primesIco y₀ y, ‖X p ω‖ ≤ 1} := ⟨_, rfl⟩
  have hGnull : μ Gᶜ = 0 := by
    have h := ae_forall_norm_le_one_primesIco hX norm_le_one_steinhausLaw y₀ y
    rw [ae_iff] at h
    rw [hGdef, Set.compl_setOf]
    exact h
  have hsub : G ∩ {ω | ∃ h ∈ Set.Ico h₀ (h₀ + r),
        W + 4 * (∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-2 * σ))
          < -Real.log ‖randomEulerProductIco (fun ω => compMultExtension fun p => X p ω) y₀ y
            (heightLine σ h) ω‖}
      ⊆ {ω | ∃ h ∈ Set.Ico h₀ (h₀ + r),
          W < Real.log ‖randomEulerProductIco (fun ω => compMultExtension fun p =>
            (-1 : ℂ) * X p ω) y₀ y (heightLine σ h) ω‖} := by
    rintro ω ⟨hωG, h, hh, hlt⟩
    have hωu : ∀ p ∈ primesIco y₀ y, ‖X p ω‖ ≤ 1 := by rw [hGdef] at hωG; exact hωG
    have hre : (heightLine σ h).re = σ := re_heightLine σ h
    have hrefl := neg_log_norm_randomEulerProductIco_le (X := X) (y := y)
      (s := heightLine σ h) (by rw [hre]; exact hσ13) hωu
    rw [hre] at hrefl
    exact ⟨h, hh, by linarith⟩
  calc μ.real {ω | ∃ h ∈ Set.Ico h₀ (h₀ + r),
        W + 4 * (∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-2 * σ))
          < -Real.log ‖randomEulerProductIco (fun ω => compMultExtension fun p => X p ω) y₀ y
            (heightLine σ h) ω‖}
      = μ.real (G ∩ {ω | ∃ h ∈ Set.Ico h₀ (h₀ + r),
          W + 4 * (∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-2 * σ))
            < -Real.log ‖randomEulerProductIco (fun ω => compMultExtension fun p => X p ω) y₀ y
              (heightLine σ h) ω‖}) := by
        unfold MeasureTheory.Measure.real
        rw [measure_eq_measure_inter_of_compl_null hGnull _]
    _ ≤ μ.real {ω | ∃ h ∈ Set.Ico h₀ (h₀ + r),
          W < Real.log ‖randomEulerProductIco (fun ω => compMultExtension fun p =>
            (-1 : ℂ) * X p ω) y₀ y (heightLine σ h) ω‖} :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ C * Real.exp (-(W ^ 2 / ∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-2 * σ))) :=
        H _ μ hX'.isSteinhausRMF σ W r h₀ y₀ y hσ hr hW hA1 hWΛ hrP

end RMF
end HarperUnit107

/- Source: RMF.Probability.ChaosFirstMoment -/
section HarperUnit108
open MeasureTheory

namespace RMF

@[simp] lemma shiftLine_zero (h : ℝ) :
    shiftLine 0 h = ((1 / 2 : ℝ) : ℂ) + (h : ℂ) * Complex.I := by
  rw [shiftLine]
  norm_num

lemma exists_const_inv_log_mul_integral_normSq_le :
    ∃ C > 0, ∀ (Ω' : Type*) [MeasurableSpace Ω'] (Y : ℕ → Ω' → ℂ) (ν : Measure Ω'),
      IsSteinhausPrimeValues Y ν → ∀ x : ℝ, 2 ≤ x →
        (Real.log x)⁻¹ * ∫ ω, ‖randomEulerProduct (fun ω => compMultExtension fun p => Y p ω)
            (⌊x⌋₊ + 1) (shiftLine 0 0) ω‖ ^ 2 ∂ν ≤ C := by
  obtain ⟨CM, hCM, hM⟩ := exists_abs_log_prod_primesBelow_sub_log_log_le
  refine ⟨Real.exp CM, Real.exp_pos _, ?_⟩
  intro Ω' _ Y ν hY x hx
  have hf' : IsSteinhausRMF (fun ω => compMultExtension fun p => Y p ω) ν := hY.isSteinhausRMF
  have hsre : (0 : ℝ) < (shiftLine 0 0).re := by rw [re_shiftLine]; norm_num
  have hN2 : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have hN2' : (2 : ℝ) ≤ ((⌊x⌋₊ : ℕ) : ℝ) := by exact_mod_cast hN2
  have hNx : ((⌊x⌋₊ : ℕ) : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hlogN : (0 : ℝ) < Real.log ((⌊x⌋₊ : ℕ) : ℝ) := Real.log_pos (by linarith)
  have hlogx : Real.log ((⌊x⌋₊ : ℕ) : ℝ) ≤ Real.log x := Real.log_le_log (by linarith) hNx
  have hlogx0 : (0 : ℝ) < Real.log x := lt_of_lt_of_le hlogN hlogx
  
  have hprod : (∫ ω, ‖randomEulerProduct (fun ω => compMultExtension fun p => Y p ω)
      (⌊x⌋₊ + 1) (shiftLine 0 0) ω‖ ^ 2 ∂ν)
      = ∏ p ∈ Nat.primesBelow (⌊x⌋₊ + 1), (1 - ((p : ℝ))⁻¹)⁻¹ := by
    rw [hf'.integral_norm_randomEulerProduct_sq' (⌊x⌋₊ + 1) hsre]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [re_shiftLine, show (-2 : ℝ) * (1 / 2 + 0) = -1 by ring, Real.rpow_neg_one]
  have hppos : (0 : ℝ) < ∏ p ∈ Nat.primesBelow (⌊x⌋₊ + 1), (1 - ((p : ℝ))⁻¹)⁻¹ := by
    refine Finset.prod_pos fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast (Nat.prime_of_mem_primesBelow hp).two_le
    have hinv : ((p : ℝ))⁻¹ ≤ 1 / 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      linarith
    exact inv_pos.2 (by linarith)
  
  have hMx := abs_le.1 (hM ⌊x⌋₊ hN2)
  have hbound : (∏ p ∈ Nat.primesBelow (⌊x⌋₊ + 1), (1 - ((p : ℝ))⁻¹)⁻¹)
      ≤ Real.exp CM * Real.log ((⌊x⌋₊ : ℕ) : ℝ) := by
    have hle : Real.log (∏ p ∈ Nat.primesBelow (⌊x⌋₊ + 1), (1 - ((p : ℝ))⁻¹)⁻¹)
        ≤ CM + Real.log (Real.log ((⌊x⌋₊ : ℕ) : ℝ)) := by linarith [hMx.2]
    have h := Real.exp_le_exp.2 hle
    rwa [Real.exp_log hppos, Real.exp_add, Real.exp_log hlogN] at h
  rw [hprod, inv_mul_eq_div, div_le_iff₀ hlogx0]
  nlinarith [Real.exp_pos CM]

lemma integral_normSq_shiftLine_mono {Ω' : Type*} [MeasurableSpace Ω']
    {Y : ℕ → Ω' → ℂ} {ν : Measure Ω'} (hY : IsSteinhausPrimeValues Y ν) (N : ℕ) {σ : ℝ}
    (hσ : 0 ≤ σ) :
    (∫ ω, ‖randomEulerProduct (fun ω => compMultExtension fun p => Y p ω) N
        (shiftLine σ 0) ω‖ ^ 2 ∂ν)
      ≤ ∫ ω, ‖randomEulerProduct (fun ω => compMultExtension fun p => Y p ω) N
        (shiftLine 0 0) ω‖ ^ 2 ∂ν := by
  have hf' : IsSteinhausRMF (fun ω => compMultExtension fun p => Y p ω) ν := hY.isSteinhausRMF
  have hsre : (0 : ℝ) < (shiftLine σ 0).re := by rw [re_shiftLine]; linarith
  have hsre0 : (0 : ℝ) < (shiftLine 0 0).re := by rw [re_shiftLine]; norm_num
  rw [hf'.integral_norm_randomEulerProduct_sq' N hsre,
    hf'.integral_norm_randomEulerProduct_sq' N hsre0]
  refine Finset.prod_le_prod₀ (fun p hp => ?_) (fun p hp => ?_)
  · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast (Nat.prime_of_mem_primesBelow hp).two_le
    have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by linarith
    rw [re_shiftLine]
    have hle : ((p : ℝ)) ^ (-2 * (1 / 2 + σ)) ≤ ((p : ℝ)) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
    have hinv : ((p : ℝ)) ^ (-1 : ℝ) = ((p : ℝ))⁻¹ := Real.rpow_neg_one _
    have hhalf : ((p : ℝ))⁻¹ ≤ 1 / 2 := by
      rw [inv_le_comm₀ hp0 (by norm_num)]; linarith
    have h0 : (0 : ℝ) < 1 - ((p : ℝ)) ^ (-2 * (1 / 2 + σ)) := by
      rw [hinv] at hle; linarith
    exact (inv_pos.2 h0).le
  · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast (Nat.prime_of_mem_primesBelow hp).two_le
    have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by linarith
    rw [re_shiftLine, re_shiftLine]
    have hle : ((p : ℝ)) ^ (-2 * (1 / 2 + σ)) ≤ ((p : ℝ)) ^ (-2 * (1 / 2 + (0 : ℝ))) :=
      Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
    have hv : ((p : ℝ)) ^ (-2 * (1 / 2 + (0 : ℝ))) = ((p : ℝ))⁻¹ := by
      rw [show (-2 : ℝ) * (1 / 2 + 0) = -1 by ring, Real.rpow_neg_one]
    have hhalf : ((p : ℝ))⁻¹ ≤ 1 / 2 := by
      rw [inv_le_comm₀ hp0 (by norm_num)]; linarith
    refine inv_anti₀ ?_ ?_
    · rw [hv]; linarith
    · linarith

theorem exists_const_inv_log_mul_integral_normSq_shift_le :
    ∃ C > 0, ∀ (Ω' : Type*) [MeasurableSpace Ω'] (Y : ℕ → Ω' → ℂ) (ν : Measure Ω'),
      IsSteinhausPrimeValues Y ν → ∀ x σ : ℝ, 2 ≤ x → 0 ≤ σ →
        (Real.log x)⁻¹ * ∫ ω, ‖randomEulerProduct (fun ω => compMultExtension fun p => Y p ω)
            (⌊x⌋₊ + 1) (shiftLine σ 0) ω‖ ^ 2 ∂ν ≤ C := by
  obtain ⟨C, hC, H⟩ := exists_const_inv_log_mul_integral_normSq_le
  refine ⟨C, hC, ?_⟩
  intro Ω' _ Y ν hY x σ hx hσ
  have hlogx : (0 : ℝ) < Real.log x := Real.log_pos (by linarith)
  have hlog : (0 : ℝ) ≤ (Real.log x)⁻¹ := by positivity
  refine le_trans (mul_le_mul_of_nonneg_left (integral_normSq_shiftLine_mono hY _ hσ) hlog) ?_
  exact H Ω' Y ν hY x hx

lemma mul_le_mul_of_join_of_norm {P Q l A C M : ℝ} (hl : 0 ≤ l) (hA : 0 < A) (hM : 0 ≤ M)
    (hjoin : P ≤ A * M * Q) (hnorm : l * Q ≤ C) : l * P ≤ A * C * M := by
  nlinarith [mul_nonneg hA.le hM]

noncomputable def restrictedChaosUnitShift {Ω' : Type*} (f : Ω' → ArithmeticFunction ℂ)
    (y σ : ℝ) (G : ℝ → Set Ω') (ω : Ω') : ℝ :=
  (Real.log y)⁻¹ * ∫ h in (0 : ℝ)..1,
    Set.indicator (G h)
      (fun ω => ‖randomEulerProduct f (⌊y⌋₊ + 1) (shiftLine σ h) ω‖ ^ 2) ω

lemma integral_restrictedChaosUnitShift_eq {Ω' : Type*} [MeasurableSpace Ω']
    (f : Ω' → ArithmeticFunction ℂ) (ν : Measure Ω') (x σ : ℝ) (G : ℝ → Set Ω') :
    (∫ ω, restrictedChaosUnitShift f x σ G ω ∂ν)
      = (Real.log x)⁻¹ * ∫ ω, (∫ h in Set.Ioc (0 : ℝ) 1,
          Set.indicator (G h) (fun ω => ‖randomEulerProduct f (⌊x⌋₊ + 1)
            (shiftLine σ h) ω‖ ^ 2) ω) ∂ν := by
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  rw [restrictedChaosUnitShift, intervalIntegral.integral_of_le (by norm_num)]

noncomputable def chaosUnitShift {Ω' : Type*} (f : Ω' → ArithmeticFunction ℂ)
    (y σ : ℝ) (ω : Ω') : ℝ :=
  (Real.log y)⁻¹ * ∫ h in (0 : ℝ)..1,
    ‖randomEulerProduct f (⌊y⌋₊ + 1) (shiftLine σ h) ω‖ ^ 2

lemma chaosUnitShift_zero {Ω' : Type*} (f : Ω' → ArithmeticFunction ℂ) (y : ℝ)
    (ω : Ω') : chaosUnitShift f y 0 ω = chaosUnit f y ω := by
  have hs : ∀ h : ℝ, shiftLine 0 h = ((1 / 2 : ℝ) : ℂ) + (h : ℂ) * Complex.I := fun h => by
    rw [shiftLine]; norm_num
  rw [chaosUnitShift, chaosUnit]
  simp only [hs]

noncomputable def restrictedChaosWindowShift {Ω' : Type*}
    (f : Ω' → ArithmeticFunction ℂ) (y σ n : ℝ) (G : ℝ → Set Ω') (ω : Ω') : ℝ :=
  (Real.log y)⁻¹ * ∫ h in n..(n + 1),
    Set.indicator (G h)
      (fun ω => ‖randomEulerProduct f (⌊y⌋₊ + 1) (shiftLine σ h) ω‖ ^ 2) ω

lemma restrictedChaosWindowShift_zero {Ω' : Type*} (f : Ω' → ArithmeticFunction ℂ)
    (y σ : ℝ) (G : ℝ → Set Ω') (ω : Ω') :
    restrictedChaosWindowShift f y σ 0 G ω
      = restrictedChaosUnitShift f y σ G ω := by
  rw [restrictedChaosWindowShift, restrictedChaosUnitShift, zero_add]

noncomputable def chaosWindowShift {Ω' : Type*} (f : Ω' → ArithmeticFunction ℂ)
    (y σ n : ℝ) (ω : Ω') : ℝ :=
  (Real.log y)⁻¹ * ∫ h in n..(n + 1),
    ‖randomEulerProduct f (⌊y⌋₊ + 1) (shiftLine σ h) ω‖ ^ 2

lemma chaosWindowShift_zero {Ω' : Type*} (f : Ω' → ArithmeticFunction ℂ) (y σ : ℝ)
    (ω : Ω') : chaosWindowShift f y σ 0 ω = chaosUnitShift f y σ ω := by
  rw [chaosWindowShift, chaosUnitShift, zero_add]

lemma integral_restrictedChaosWindowShift_eq {Ω' : Type*} [MeasurableSpace Ω']
    (f : Ω' → ArithmeticFunction ℂ) (ν : Measure Ω') (x σ n : ℝ) (G : ℝ → Set Ω') :
    (∫ ω, restrictedChaosWindowShift f x σ n G ω ∂ν)
      = (Real.log x)⁻¹ * ∫ ω, (∫ h in Set.Ioc n (n + 1),
          Set.indicator (G h) (fun ω => ‖randomEulerProduct f (⌊x⌋₊ + 1)
            (shiftLine σ h) ω‖ ^ 2) ω) ∂ν := by
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  rw [restrictedChaosWindowShift, intervalIntegral.integral_of_le (by linarith)]

@[simp]
lemma restrictedChaosUnitShift_univ {Ω' : Type*} (f : Ω' → ArithmeticFunction ℂ)
    (y σ : ℝ) (ω : Ω') :
    restrictedChaosUnitShift f y σ (fun _ => Set.univ) ω
      = chaosUnitShift f y σ ω := by
  rw [restrictedChaosUnitShift, chaosUnitShift]
  congr 1
  refine intervalIntegral.integral_congr fun h _ => ?_
  simp

lemma indicator_normSq_shift_nonneg {Ω' : Type*} (f : Ω' → ArithmeticFunction ℂ) (y σ : ℝ)
    (G : ℝ → Set Ω') (h : ℝ) (ω : Ω') :
    0 ≤ Set.indicator (G h)
      (fun ω => ‖randomEulerProduct f (⌊y⌋₊ + 1) (shiftLine σ h) ω‖ ^ 2) ω :=
  Set.indicator_nonneg (fun _ _ => by positivity) ω

lemma restrictedChaosUnitShift_nonneg {Ω' : Type*} {f : Ω' → ArithmeticFunction ℂ}
    {y : ℝ} (hy : 1 < y) (σ : ℝ) (G : ℝ → Set Ω') (ω : Ω') :
    0 ≤ restrictedChaosUnitShift f y σ G ω := by
  have hlog : (0 : ℝ) < Real.log y := Real.log_pos hy
  exact mul_nonneg (inv_nonneg.2 hlog.le)
    (intervalIntegral.integral_nonneg (by norm_num) fun h _ =>
      indicator_normSq_shift_nonneg f y σ G h ω)

lemma restrictedChaosWindowShift_nonneg {Ω' : Type*} {f : Ω' → ArithmeticFunction ℂ}
    {y : ℝ} (hy : 1 < y) (σ n : ℝ) (G : ℝ → Set Ω') (ω : Ω') :
    0 ≤ restrictedChaosWindowShift f y σ n G ω := by
  have hlog : (0 : ℝ) < Real.log y := Real.log_pos hy
  exact mul_nonneg (inv_nonneg.2 hlog.le)
    (intervalIntegral.integral_nonneg (by linarith) fun h _ =>
      indicator_normSq_shift_nonneg f y σ G h ω)

lemma restrictedChaosWindowShift_univ {Ω' : Type*} (f : Ω' → ArithmeticFunction ℂ)
    (y σ n : ℝ) (ω : Ω') :
    restrictedChaosWindowShift f y σ n (fun _ => Set.univ) ω
      = chaosWindowShift f y σ n ω := by
  rw [restrictedChaosWindowShift, chaosWindowShift]
  congr 1
  refine intervalIntegral.integral_congr fun h _ => ?_
  simp

lemma chaosWindowShift_nonneg {Ω' : Type*} {f : Ω' → ArithmeticFunction ℂ} {y : ℝ}
    (hy : 2 ≤ y) (σ n : ℝ) (ω : Ω') : 0 ≤ chaosWindowShift f y σ n ω := by
  have hlog : 0 < Real.log y := Real.log_pos (by linarith)
  refine mul_nonneg (inv_nonneg.2 hlog.le) ?_
  exact intervalIntegral.integral_nonneg (by linarith) fun h _ => by positivity

lemma restrictedChaosUnitShift_eq_of_forall_mem {Ω' : Type*}
    {f : Ω' → ArithmeticFunction ℂ} {y σ : ℝ} (G : ℝ → Set Ω') {ω : Ω'}
    (hω : ∀ h ∈ Set.Ico (0 : ℝ) 1, ω ∈ G h) :
    restrictedChaosUnitShift f y σ G ω = chaosUnitShift f y σ ω := by
  rw [restrictedChaosUnitShift, chaosUnitShift]
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  have hne : ∀ᵐ h : ℝ, h ≠ 1 := by
    rw [ae_iff]
    simp
  filter_upwards [hne] with h hh1 hmem
  rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hmem
  exact Set.indicator_of_mem (hω h ⟨le_of_lt hmem.1, lt_of_le_of_ne hmem.2 hh1⟩) _

lemma chaosUnitShift_le_restricted_add {Ω' : Type*} {f : Ω' → ArithmeticFunction ℂ}
    {y : ℝ} (hy : 1 < y) (σ : ℝ) (G : ℝ → Set Ω') (ω : Ω') :
    chaosUnitShift f y σ ω
      ≤ restrictedChaosUnitShift f y σ G ω
        + Set.indicator {ω | ∃ h ∈ Set.Ico (0 : ℝ) 1, ω ∉ G h} (fun _ => (1 : ℝ)) ω
          * chaosUnitShift f y σ ω := by
  by_cases hmem : ω ∈ {ω | ∃ h ∈ Set.Ico (0 : ℝ) 1, ω ∉ G h}
  · rw [Set.indicator_of_mem hmem, one_mul]
    linarith [restrictedChaosUnitShift_nonneg (f := f) hy σ G ω]
  · rw [Set.indicator_of_notMem hmem, zero_mul, add_zero]
    refine le_of_eq (restrictedChaosUnitShift_eq_of_forall_mem G fun h hh => ?_).symm
    by_contra hc
    exact hmem ⟨h, hh, hc⟩

lemma chaosUnitShift_nonneg {Ω' : Type*} {f : Ω' → ArithmeticFunction ℂ} {y σ : ℝ}
    (hy : 2 ≤ y) (ω : Ω') : 0 ≤ chaosUnitShift f y σ ω := by
  have hlog : 0 < Real.log y := Real.log_pos (by linarith)
  refine mul_nonneg (inv_nonneg.2 hlog.le) ?_
  exact intervalIntegral.integral_nonneg (by norm_num) fun h _ => by positivity

lemma integrable_restrictedChaosUnitShift {Ω' : Type*} [MeasurableSpace Ω']
    {Y : ℕ → Ω' → ℂ} {ν : Measure Ω'} (hY : IsSteinhausPrimeValues Y ν) (x σ : ℝ)
    (hσ0 : 0 < 1 / 2 + σ)
    (L : ℝ → Set Ω') (hLmeas : ∀ t, MeasurableSet (L t))
    (hSmeas : MeasurableSet {p : Ω' × ℝ | p.1 ∈ L p.2}) :
    Integrable (restrictedChaosUnitShift
      (fun ω => compMultExtension fun p => Y p ω) x σ L) ν := by
  have hInt := integrable_uncurry_indicator_normSq hY (⌊x⌋₊ + 1) hσ0
    L hLmeas hSmeas (T := Set.Ioc (0 : ℝ) 1)
    (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have hslice := hInt.integral_prod_left
  simp only [Function.uncurry_apply_pair] at hslice
  have hrw : restrictedChaosUnitShift
        (fun ω => compMultExtension fun p => Y p ω) x σ L
      = fun ω => (Real.log x)⁻¹ * ∫ t in Set.Ioc (0 : ℝ) 1, Set.indicator (L t)
          (fun ω => ‖randomEulerProduct (fun ω => compMultExtension fun p => Y p ω) (⌊x⌋₊ + 1)
            (shiftLine σ t) ω‖ ^ 2) ω := by
    funext ω
    rw [restrictedChaosUnitShift, intervalIntegral.integral_of_le (by norm_num)]
  rw [hrw]
  exact hslice.const_mul _

lemma integrable_chaosUnitShift {Ω' : Type*} [MeasurableSpace Ω']
    {Y : ℕ → Ω' → ℂ} {ν : Measure Ω'} (hY : IsSteinhausPrimeValues Y ν) (x σ : ℝ)
    (hσ0 : 0 < 1 / 2 + σ) :
    Integrable (chaosUnitShift (fun ω => compMultExtension fun p => Y p ω) x σ) ν := by
  have h := integrable_restrictedChaosUnitShift hY x σ hσ0 (fun _ => Set.univ)
    (fun _ => MeasurableSet.univ) (by simp)
  refine h.congr (Filter.Eventually.of_forall fun ω => ?_)
  exact restrictedChaosUnitShift_univ _ x σ ω

lemma integral_chaosUnitShift_eq {Ω' : Type*} [MeasurableSpace Ω']
    {Y : ℕ → Ω' → ℂ} {ν : Measure Ω'} (hY : IsSteinhausPrimeValues Y ν) (x σ : ℝ)
    (hσ0 : 0 < 1 / 2 + σ) :
    (∫ ω, chaosUnitShift (fun ω => compMultExtension fun p => Y p ω) x σ ω ∂ν)
      = (Real.log x)⁻¹ * ∫ ω, ‖randomEulerProduct
          (fun ω => compMultExtension fun p => Y p ω) (⌊x⌋₊ + 1) (shiftLine σ 0) ω‖ ^ 2 ∂ν := by
  haveI : IsProbabilityMeasure ν := hY.isProbabilityMeasure
  have hf' : IsSteinhausRMF (fun ω => compMultExtension fun p => Y p ω) ν := hY.isSteinhausRMF
  have hInt : Integrable (Function.uncurry fun (ω : Ω') (t : ℝ) =>
      Set.indicator (Set.univ : Set Ω')
        (fun ω => ‖randomEulerProduct (fun ω => compMultExtension fun p => Y p ω) (⌊x⌋₊ + 1)
          (shiftLine σ t) ω‖ ^ 2) ω)
      (ν.prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) :=
    integrable_uncurry_indicator_normSq hY (⌊x⌋₊ + 1) hσ0
      (fun _ => Set.univ) (fun _ => MeasurableSet.univ) (by simp)
      (T := Set.Ioc (0 : ℝ) 1) (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have hpt : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      (∫ ω, Set.indicator (Set.univ : Set Ω')
        (fun ω => ‖randomEulerProduct (fun ω => compMultExtension fun p => Y p ω) (⌊x⌋₊ + 1)
          (shiftLine σ t) ω‖ ^ 2) ω ∂ν)
        = ∫ ω, ‖randomEulerProduct (fun ω => compMultExtension fun p => Y p ω) (⌊x⌋₊ + 1)
            (shiftLine σ 0) ω‖ ^ 2 ∂ν := by
    intro t _
    simp only [Set.indicator_univ]
    exact hf'.integral_normSq_shiftLine_eq (⌊x⌋₊ + 1) hσ0 t 0
  have hrw : (∫ ω, chaosUnitShift (fun ω => compMultExtension fun p => Y p ω) x σ ω ∂ν)
      = ∫ ω, restrictedChaosUnitShift (fun ω => compMultExtension fun p => Y p ω) x σ
          (fun _ => Set.univ) ω ∂ν :=
    integral_congr_ae (Filter.Eventually.of_forall fun ω =>
      (restrictedChaosUnitShift_univ _ x σ ω).symm)
  rw [hrw, integral_restrictedChaosUnitShift_eq]
  congr 1
  rw [integral_integral_swap hInt, setIntegral_congr_fun measurableSet_Ioc hpt,
    setIntegral_const, Real.volume_real_Ioc]
  simp

theorem exists_const_integral_chaosUnitShift_le :
    ∃ C > 0, ∀ (Ω' : Type*) [MeasurableSpace Ω'] (Y : ℕ → Ω' → ℂ) (ν : Measure Ω'),
      IsSteinhausPrimeValues Y ν → ∀ x σ : ℝ, 2 ≤ x → 0 ≤ σ →
        (∫ ω, chaosUnitShift (fun ω => compMultExtension fun p => Y p ω) x σ ω ∂ν)
          ≤ C := by
  obtain ⟨C, hC, H⟩ := exists_const_inv_log_mul_integral_normSq_shift_le
  refine ⟨C, hC, ?_⟩
  intro Ω' _ Y ν hY x σ hx hσ
  rw [integral_chaosUnitShift_eq hY x σ (by linarith)]
  exact H Ω' Y ν hY x σ hx hσ

theorem chaosUnitShift_le_decomposition {Ω' : Type*}
    {f : Ω' → ArithmeticFunction ℂ} {y : ℝ} (hy : 1 < y) (σ : ℝ)
    (G : ℕ → ℝ → Set Ω') (ω : Ω') (r m : ℕ) (hrm : r ≤ m) :
    chaosUnitShift f y σ ω
      ≤ restrictedChaosUnitShift f y σ (G r) ω
        + (∑ j ∈ Finset.Ico r m,
            Set.indicator {ω | ∃ h ∈ Set.Ico (0 : ℝ) 1, ω ∉ G j h} (fun _ => (1 : ℝ)) ω
              * restrictedChaosUnitShift f y σ (G (j + 1)) ω)
        + Set.indicator {ω | ∃ h ∈ Set.Ico (0 : ℝ) 1, ω ∉ G m h} (fun _ => (1 : ℝ)) ω
            * chaosUnitShift f y σ ω := by
  refine le_add_sum_add_of_le_add_mul (Z := chaosUnitShift f y σ ω)
    (R := fun j => restrictedChaosUnitShift f y σ (G j) ω)
    (I := fun j => Set.indicator {ω | ∃ h ∈ Set.Ico (0 : ℝ) 1, ω ∉ G j h}
      (fun _ => (1 : ℝ)) ω)
    ?_ ?_ ?_ (fun j => chaosUnitShift_le_restricted_add hy σ (G j) ω) r m hrm
  · have hlog : (0 : ℝ) < Real.log y := Real.log_pos hy
    exact mul_nonneg (inv_nonneg.2 hlog.le)
      (intervalIntegral.integral_nonneg (by norm_num) fun h _ => by positivity)
  · exact fun j => Set.indicator_nonneg (fun _ _ => zero_le_one) ω
  · exact fun j => Set.indicator_apply_le' (fun _ => le_rfl) (fun _ => zero_le_one)

theorem exists_const_integral_restrictedChaosUnitShift_le_of_le (E₀ : ℝ) (hE₀ : 0 ≤ E₀) :
    ∃ (D n₀ : ℕ) (x₀ a₀ C : ℝ), 4 ≤ D ∧ 0 < C ∧
      ∀ (Ω' : Type*) [MeasurableSpace Ω'] (Y : ℕ → Ω' → ℂ) (ν : Measure Ω'),
        IsSteinhausPrimeValues Y ν →
        ∀ (x σ η a : ℝ) (r : ℕ) (hf : ℕ → ℝ),
          x₀ ≤ x → 0 ≤ σ → 0 ≤ η → η ≤ E₀ → |σ| * Real.log x ≤ η →
          a₀ ≤ a → 1 ≤ a →
          1 ≤ r → r ≤ harperBlockCount D x → (r : ℝ) ≤ a / 4 + 1 →
          n₀ ≤ harperBlockCount D x - r →
          (∀ j, 1 ≤ j → j ≤ harperBlockCount D x → |hf j| ≤ 10 * Real.log j) →
            (∫ ω, restrictedChaosUnitShift
                (fun ω => compMultExtension fun p => Y p ω) x σ
                (fun t => {ω | ∀ j, r ≤ j → j ≤ harperBlockCount D x →
                  walk (fun m ω => ∑ p ∈ primeBlockSub (harperOffset D x) m,
                    localLog (((p : ℕ) : ℂ) ^ (-(shiftLine σ t)))
                      (Y ((p : Nat.Primes) : ℕ) ω)) j ω
                    ∈ Set.Icc (-a - blockSlopeOf E₀ 125 * (j : ℝ))
                        (a + (j : ℝ) + hf j)}) ω ∂ν)
              ≤ C * min 1 (a / Real.sqrt ((harperBlockCount D x : ℝ) - r)) := by
  obtain ⟨D, n₀, x₀, a₀, A, hD, hA, H⟩ := exists_integral_restricted_normSq_le_of_le E₀ hE₀
  obtain ⟨CM, hCM, hMert⟩ := exists_const_inv_log_mul_integral_normSq_shift_le
  refine ⟨D, n₀, max x₀ 2, max a₀ 0, A * CM, hD, by positivity, ?_⟩
  intro Ω' _ Y ν hY x σ η a r hf hx hσ0 hη0 hηE hσ ha ha1 hr1 hrn hra hn₀ hhf
  have hxx₀ : x₀ ≤ x := le_trans (le_max_left _ _) hx
  have hx2 : (2 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have haa₀ : a₀ ≤ a := le_trans (le_max_left _ _) ha
  have ha0 : (0 : ℝ) ≤ a := le_trans (le_max_right _ _) ha
  have hlogx0 : (0 : ℝ) < Real.log x := Real.log_pos (by linarith)
  have hmin0 : (0 : ℝ) ≤ min 1 (a / Real.sqrt ((harperBlockCount D x : ℝ) - r)) :=
    le_min zero_le_one (div_nonneg ha0 (Real.sqrt_nonneg _))
  rw [integral_restrictedChaosUnitShift_eq]
  have hjoin := H Ω' Y ν hY x σ η a r (Set.Ioc (0 : ℝ) 1) hf hxx₀ hσ0 hη0
    hηE hσ haa₀ ha1 hr1 hrn hra hn₀ measurableSet_Ioc
    (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top) hhf
  have hvol : (volume (Set.Ioc (0 : ℝ) 1)).toReal = 1 := by
    rw [Real.volume_Ioc]
    norm_num
  rw [hvol, one_mul] at hjoin
  exact mul_le_mul_of_join_of_norm (inv_nonneg.2 hlogx0.le) hA hmin0 hjoin
    (hMert Ω' Y ν hY x σ hx2 hσ0)

theorem exists_const_integral_restrictedChaosUnitShift_le_of_top :
    ∃ (D n₀ : ℕ) (a₀ C : ℝ), 4 ≤ D ∧ 0 < C ∧
      ∀ (d : ℕ) (E₀ : ℝ), 0 ≤ E₀ → E₀ ≤ Real.exp d → ∃ x₀ : ℝ,
      ∀ (Ω' : Type*) [MeasurableSpace Ω'] (Y : ℕ → Ω' → ℂ) (ν : Measure Ω'),
        IsSteinhausPrimeValues Y ν →
        ∀ (x σ η a : ℝ) (r : ℕ) (hf : ℕ → ℝ),
          x₀ ≤ x → 0 ≤ σ → 0 ≤ η → η ≤ E₀ → |σ| * Real.log x ≤ η →
          a₀ ≤ a → 1 ≤ a →
          1 ≤ r → r ≤ harperBlockCount D x → (r : ℝ) ≤ a / 4 + 1 →
          2 * d ≤ harperBlockCount D x - r → n₀ ≤ harperBlockCount D x - r - d →
          (∀ j, 1 ≤ j → j ≤ harperBlockCount D x - d → |hf j| ≤ 10 * Real.log j) →
            (∫ ω, restrictedChaosUnitShift
                (fun ω => compMultExtension fun p => Y p ω) x σ
                (fun t => {ω | ∀ j, r ≤ j → j ≤ harperBlockCount D x - d →
                  walk (fun m ω => ∑ p ∈ primeBlockSub (harperOffset D x) m,
                    localLog (((p : ℕ) : ℂ) ^ (-(shiftLine σ t)))
                      (Y ((p : Nat.Primes) : ℕ) ω)) j ω
                    ∈ Set.Icc (-a - blockSlope 125 * (j : ℝ))
                        (a + (j : ℝ) + hf j)}) ω ∂ν)
              ≤ C * min 1 (a / Real.sqrt (((harperBlockCount D x - d : ℕ) : ℝ) - r)) := by
  obtain ⟨D, n₀, a₀, A, hD, hA, H⟩ := exists_integral_restricted_normSq_le_of_top
  obtain ⟨CM, hCM, hMert⟩ := exists_const_inv_log_mul_integral_normSq_shift_le
  refine ⟨D, n₀, max a₀ 0, A * CM, hD, by positivity, ?_⟩
  intro d E₀ hE₀ hEd
  obtain ⟨x₀, H⟩ := H d E₀ hE₀ hEd
  refine ⟨max x₀ 2, ?_⟩
  intro Ω' _ Y ν hY x σ η a r hf hx hσ0 hη0 hηE hσ ha ha1 hr1 hrn hra hdn hn₀ hhf
  have hxx₀ : x₀ ≤ x := le_trans (le_max_left _ _) hx
  have hx2 : (2 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have haa₀ : a₀ ≤ a := le_trans (le_max_left _ _) ha
  have ha0 : (0 : ℝ) ≤ a := le_trans (le_max_right _ _) ha
  have hlogx0 : (0 : ℝ) < Real.log x := Real.log_pos (by linarith)
  have hmin0 : (0 : ℝ) ≤ min 1 (a / Real.sqrt (((harperBlockCount D x - d : ℕ) : ℝ) - r)) :=
    le_min zero_le_one (div_nonneg ha0 (Real.sqrt_nonneg _))
  rw [integral_restrictedChaosUnitShift_eq]
  have hjoin := H Ω' Y ν hY x σ η a r (Set.Ioc (0 : ℝ) 1) hf hxx₀ hσ0 hη0
    hηE hσ haa₀ ha1 hr1 hrn hra hdn hn₀ measurableSet_Ioc
    (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top) hhf
  have hvol : (volume (Set.Ioc (0 : ℝ) 1)).toReal = 1 := by
    rw [Real.volume_Ioc]
    norm_num
  rw [hvol, one_mul] at hjoin
  exact mul_le_mul_of_join_of_norm (inv_nonneg.2 hlogx0.le) hA hmin0 hjoin
    (hMert Ω' Y ν hY x σ hx2 hσ0)

end RMF
end HarperUnit108

/- Source: RMF.Probability.StrongBarrier -/
section HarperUnit109
open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace RMF

theorem exists_blockMatchedVarAdd_concrete_top_wide :
    ∃ Tsh c m₀ : ℝ, 0 < Tsh ∧ 0 < c ∧
      ∀ (Ω : Type*) [MeasurableSpace Ω] (X : ℕ → Ω → ℂ) (μ : Measure Ω),
        IsRademacherPrimeValues X μ →
      ∀ (θ σ η : ℝ) (m y : ℕ) (s u : ℂ) (w : Nat.Primes → ℂ),
      0 < s.re → s.re = 1 / 2 + σ → u.re = 1 / 2 + σ →
      (9 : ℝ) ≤ (m : ℝ) + θ → m₀ ≤ (m : ℝ) + θ → 0 ≤ θ → 0 ≤ η → η ≤ 1 / 10 →
      |σ| * Real.log (blockScale θ (m + 1)) ≤ η →
      0 < 2 * u.im →
      (2 * u.im) ^ 2 ≤ Real.exp (c / 2 * Real.exp (((m : ℝ) + θ) / 10)) →
      Tsh ≤ 2 * u.im * Real.exp ((m : ℝ) + θ) →
      (∀ p ∈ primeBlockSub θ m, w p = ((p : ℕ) : ℂ) ^ (-u)) →
      primeBlockSub θ m ⊆ primesBelowSub y →
      1 / 8 ≤ 2 * ((blockMatchedVarAdd X μ y s w (primeBlockSub θ m) : ℝ≥0) : ℝ)
        ∧ 2 * ((blockMatchedVarAdd X μ y s w (primeBlockSub θ m) : ℝ≥0) : ℝ) ≤ 9 := by
  obtain ⟨Tsh, c, m₀, hTsh0, hc, hbr⟩ := exists_sum_re_cpow_neg_sq_primeBlockSub_bounds_wide
  refine ⟨Tsh, c, m₀, hTsh0, hc, ?_⟩
  intro Ω _ X μ hX θ σ η m y s u w hs hres hu hmθ hm0 hθ hη hη' hσ hτ hτ2 hTsh hwv hB
  have hm3 : (3 : ℝ) ≤ (m : ℝ) + θ := by linarith
  have hσ1 : |σ| * Real.log (blockScale θ (m + 1)) ≤ 1 := by linarith
  
  have hwn : ∀ p ∈ primeBlockSub θ m, ‖w p‖ ^ 2 = ((p : ℕ) : ℝ) ^ (-1 - 2 * σ) := fun p hp => by
    rw [hwv p hp]
    exact norm_sq_prime_cpow_neg p hu
  have han : ∀ p ∈ primeBlockSub θ m,
      ‖((p : ℕ) : ℂ) ^ (-s)‖ ^ 2 = ((p : ℕ) : ℝ) ^ (-1 - 2 * σ) := fun p _ =>
    norm_sq_prime_cpow_neg p hres
  have hw5 : ∀ p ∈ primeBlockSub θ m, ‖w p‖ ≤ 1 / 5 := fun p hp => by
    rw [hwv p hp]
    exact norm_prime_cpow_le_fifth hm3 hu hσ1 hp
  
  have hcube := sum_norm_cube_primeBlockSub_le_of_nine hmθ hσ1 hwn
  have hterm : ∀ p ∈ primeBlockSub θ m,
      42 * ‖w p‖ ^ 3 + 48 * ‖((p : ℕ) : ℂ) ^ (-s)‖ ^ 2 * ‖w p‖ ^ 2
        ≤ 52 * ‖w p‖ ^ 3 := fun p hp => by
    have heq : ‖((p : ℕ) : ℂ) ^ (-s)‖ ^ 2 = ‖w p‖ ^ 2 := by rw [han p hp, hwn p hp]
    have h5 := hw5 p hp
    have h0 : (0 : ℝ) ≤ ‖w p‖ := norm_nonneg _
    rw [heq]
    nlinarith [mul_nonneg (mul_nonneg h0 h0) h0, pow_nonneg h0 3]
  have herr : (∑ p ∈ primeBlockSub θ m,
      (42 * ‖w p‖ ^ 3 + 48 * ‖((p : ℕ) : ℂ) ^ (-s)‖ ^ 2 * ‖w p‖ ^ 2)) ≤ 52 / 1000 := by
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum]
    linarith
  
  have hsum : (∑ p ∈ primeBlockSub θ m, (w p).re ^ 2)
      = ∑ p ∈ primeBlockSub θ m, ((((p : ℕ) : ℂ)) ^ (-u)).re ^ 2 :=
    Finset.sum_congr rfl fun p hp => by rw [hwv p hp]
  obtain ⟨hlo, hhi⟩ := hbr θ σ η m u hu hmθ hm0 hθ hη hη' hσ hτ hτ2 hTsh
  have hgap := abs_coe_blockMatchedVarAdd_sub_le hX y hs hB hw5
  rw [abs_le] at hgap
  rw [hsum] at hgap
  constructor <;> linarith [hgap.1, hgap.2]

theorem exists_blockMatchedVarAdd_concrete_of_offset_top_wide :
    ∃ Tsh c m₀ : ℝ, 0 < Tsh ∧ 0 < c ∧
      ∀ (Ω : Type*) [MeasurableSpace Ω] (X : ℕ → Ω → ℂ) (μ : Measure Ω),
        IsRademacherPrimeValues X μ →
      ∀ (θ σ η : ℝ) (t : ℕ → ℝ) (m y : ℕ) (s : ℂ),
      0 < s.re → s.re = 1 / 2 + σ →
      (9 : ℝ) ≤ (m : ℝ) + θ → m₀ ≤ (m : ℝ) + θ → 0 ≤ θ → 0 ≤ η → η ≤ 1 / 10 →
      |σ| * Real.log (blockScale θ (m + 1)) ≤ η →
      0 < 2 * (s.im + t m) →
      (2 * (s.im + t m)) ^ 2 ≤ Real.exp (c / 2 * Real.exp (((m : ℝ) + θ) / 10)) →
      Tsh ≤ 2 * (s.im + t m) * Real.exp ((m : ℝ) + θ) →
      primeBlockSub θ m ⊆ primesBelowSub y →
      1 / 8 ≤ 2 * ((blockMatchedVarAdd X μ y s (blockOffsetWeight θ t s)
          (primeBlockSub θ m) : ℝ≥0) : ℝ)
        ∧ 2 * ((blockMatchedVarAdd X μ y s (blockOffsetWeight θ t s)
          (primeBlockSub θ m) : ℝ≥0) : ℝ) ≤ 9 := by
  obtain ⟨Tsh, c, m₀, hTsh0, hc, H⟩ := exists_blockMatchedVarAdd_concrete_top_wide
  refine ⟨Tsh, c, m₀, hTsh0, hc, ?_⟩
  intro Ω _ X μ hX θ σ η t m y s hs hres hmθ hm0 hθ hη hη' hσ hτ hτ2 hTsh hB
  have hre : (s + (t m : ℂ) * Complex.I).re = 1 / 2 + σ := by
    simp [hres]
  have him : (s + (t m : ℂ) * Complex.I).im = s.im + t m := by
    simp
  refine H _ X μ hX θ σ η m y s (s + (t m : ℂ) * Complex.I) (blockOffsetWeight θ t s)
    hs hres hre hmθ hm0 hθ
    hη hη' hσ (by rw [him]; exact hτ) (by rw [him]; exact hτ2) (by rw [him]; exact hTsh)
    (fun p hp => blockOffsetWeight_eq_of_mem hp) hB

set_option maxHeartbeats 400000 in

theorem exists_const_proposition5_rademacher_of_offset_of_cutoff_wide :
    ∃ (ϑ₀ : ℝ) (n₀ : ℕ) (a₀ α A B Tsh c : ℝ),
      0 < α ∧ 0 < A ∧ 20 ≤ B ∧ 0 < Tsh ∧ 0 < c ∧
      ∀ (Ω' : Type*) [MeasurableSpace Ω'] (Y : ℕ → Ω' → ℂ) (ν : Measure Ω'),
        IsRademacherPrimeValues Y ν →
        ∀ (ϑ σ a : ℝ) (n y : ℕ) (s : ℂ) (t hf : ℕ → ℝ),
          ϑ₀ ≤ ϑ → blockCutoff ϑ n ≤ y → s.re = 1 / 2 + σ →
          |σ| * Real.log (blockScale ϑ (n + 1)) ≤ 1 / 10 →
          (∀ m, m < n →
            |t m| * Real.log (blockScale ϑ (m + 1)) ≤ ((m : ℝ) + 1) ^ (-((2 : ℝ) / 3))) →
          (∀ m, m ≤ n →
            0 < 2 * s.im + t m
              ∧ (2 * s.im + t m) ^ 2 ≤ Real.exp (c / 2 * Real.exp (ϑ / 10))
              ∧ Tsh ≤ (2 * s.im + t m) * Real.exp ϑ
              ∧ 0 < 2 * (s.im + t m)
              ∧ (2 * (s.im + t m)) ^ 2 ≤ Real.exp (c / 2 * Real.exp (ϑ / 10))
              ∧ Tsh ≤ 2 * (s.im + t m) * Real.exp ϑ) →
          a₀ ≤ a → n₀ ≤ n →
          (∀ j, 1 ≤ j → j ≤ n → |hf j| ≤ 10 * Real.log j) →
            α * min 1 (a / Real.sqrt n)
                ≤ ((tiltedMeasure (fun ω => squarefreeExtension fun p => Y p ω)
                      (y) s ν)
                    (barrierEvent
                      (fun m ω => ∑ p ∈ primeBlockSub ϑ m,
                        localLogAdd (blockOffsetWeight ϑ t s p) (Y (p : ℕ) ω)) n
                      (fun j => -a - B * j) (fun j => a + j + hf j))).toReal
              ∧ ((tiltedMeasure (fun ω => squarefreeExtension fun p => Y p ω)
                      (y) s ν)
                    (barrierEvent
                      (fun m ω => ∑ p ∈ primeBlockSub ϑ m,
                        localLogAdd (blockOffsetWeight ϑ t s p) (Y (p : ℕ) ω)) n
                      (fun j => -a - B * j) (fun j => a + j + hf j))).toReal
                  ≤ A * min 1 (a / Real.sqrt n) := by
  obtain ⟨n₀, hn₀⟩ := exists_blockSizeThreshold
  obtain ⟨Tsh, cV, mV, hTsh0, hcV, HV⟩ := exists_blockMatchedVarAdd_concrete_of_offset_top_wide
  obtain ⟨K, cK, mK, hK0, hcK, HK⟩ := exists_abs_sum_cos_primeBlockSub_rpow_le_wide
  obtain ⟨c, hccV, hccK, hc0⟩ : ∃ c : ℝ, c ≤ cV ∧ c ≤ cK ∧ 0 < c :=
    ⟨min cV cK, min_le_left _ _, min_le_right _ _, lt_min hcV hcK⟩
  set Kd : ℝ := 3 / 2 * (K / Tsh) with hKddef
  have hKd : (0 : ℝ) ≤ Kd := by
    rw [hKddef]
    positivity
  have hB0 : (0 : ℝ) < blockSlopeAdd Kd 125 := blockSlopeAdd_pos hKd
  have hB20 : (20 : ℝ) ≤ blockSlopeAdd Kd 125 := twenty_le_blockSlopeAdd hKd
  have hdc0 : (0 : ℝ) ≤ driftConstAdd Kd 125 := driftConstAdd_nonneg hKd
  have hRC1 : (1 : ℝ) ≤ result1Const (1 / 16) (9 / 2) := one_le_result1Const _ _
  have h2s : (1 : ℝ) ≤ Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨max (blockOffsetThresholdAdd Kd) (max mV mK), n₀,
    max (max 1 (result2Threshold (1 / 16) (9 / 2) + 2 + driftConstAdd Kd 125))
      (max (4 + 2 * driftConstAdd Kd 125) (max 1 (result1Threshold (1 / 16) (9 / 2)))),
    result1LowerConst (1 / 16) (9 / 2) / 2 / 4,
    2 * result1Const (1 / 16) (9 / 2)
      * (Real.sqrt 2 * (15 + blockSlopeAdd Kd 125 + 2 * driftConstAdd Kd 125 + 10 * Real.log 2)),
    blockSlopeAdd Kd 125, Tsh, c, ?_, ?_, hB20, hTsh0, hc0, ?_⟩
  · have hlc : (0 : ℝ) < result1LowerConst (1 / 16) (9 / 2) :=
      result1LowerConst_pos (by norm_num) (by norm_num)
    linarith
  · have hp1 : (0 : ℝ) < 2 * result1Const (1 / 16) (9 / 2) := by linarith
    have hin : (0 : ℝ)
        < 15 + blockSlopeAdd Kd 125 + 2 * driftConstAdd Kd 125 + 10 * Real.log 2 := by
      linarith
    exact mul_pos hp1 (by nlinarith [h2s, hin])
  intro Ω' _ Y ν hY ϑ σ a n y s t hf hϑ hy hres hσtop ht hfreq ha hn hhf
  have hϑb : blockOffsetThresholdAdd Kd ≤ ϑ := le_trans (le_max_left _ _) hϑ
  have hmV : mV ≤ ϑ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hϑ
  have hmK : mK ≤ ϑ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hϑ
  have h125 : (125 : ℝ) ≤ ϑ := le_trans (le_blockOffsetThresholdAdd Kd) hϑb
  have hϑ0 : (0 : ℝ) ≤ ϑ := by linarith
  obtain ⟨hn4, hbig, hbig2⟩ := hn₀ n hn
  have hn1 : 1 ≤ n := by omega
  have hσtop1 : |σ| * Real.log (blockScale ϑ (n + 1)) ≤ 1 := by linarith
  have hσm : ∀ m : ℕ, m ≤ n → |σ| * Real.log (blockScale ϑ (m + 1)) ≤ 1 / 10 := by
    intro m hmn
    have h := sigma_le_mul_exp_sub ϑ σ (1 / 10) hσtop (m := m) (n := n)
    have hle : Real.exp ((m : ℝ) - n) ≤ 1 := by
      refine Real.exp_le_one_iff.2 ?_
      have : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
      linarith
    nlinarith [h, hle, Real.exp_pos ((m : ℝ) - n)]
  have hm3' : (3 : ℝ) ≤ ((0 : ℕ) : ℝ) + ϑ := by
    push_cast
    linarith
  have hweak : ∀ d : ℝ, c ≤ d → ∀ m : ℕ,
      Real.exp (c / 2 * Real.exp (ϑ / 10))
        ≤ Real.exp (d / 2 * Real.exp (((m : ℝ) + ϑ) / 10)) := by
    intro d hd m
    refine Real.exp_le_exp.2 ?_
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
    have hmono : Real.exp (ϑ / 10) ≤ Real.exp (((m : ℝ) + ϑ) / 10) :=
      Real.exp_le_exp.2 (by linarith)
    have h1 : c / 2 * Real.exp (ϑ / 10) ≤ d / 2 * Real.exp (ϑ / 10) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    have h2 : d / 2 * Real.exp (ϑ / 10) ≤ d / 2 * Real.exp (((m : ℝ) + ϑ) / 10) :=
      mul_le_mul_of_nonneg_left hmono (by linarith)
    linarith
  have hs : 0 < s.re := re_pos_of_block hm3' hres (hsigma_of_top hσtop1 0 (Nat.zero_le n))
  
  have hV : ∀ m, m ≤ n →
      1 / 8 ≤ 2 * ((blockMatchedVarAdd Y ν (y) s (blockOffsetWeight ϑ t s)
          (primeBlockSub ϑ m) : ℝ≥0) : ℝ)
        ∧ 2 * ((blockMatchedVarAdd Y ν (y) s (blockOffsetWeight ϑ t s)
          (primeBlockSub ϑ m) : ℝ≥0) : ℝ) ≤ 9 := by
    intro m hmn
    obtain ⟨-, -, -, hτ0, hτsq, hT⟩ := hfreq m hmn
    have hm9 : (9 : ℝ) ≤ (m : ℝ) + ϑ := by
      have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith
    have hexp : Real.exp ϑ ≤ Real.exp ((m : ℝ) + ϑ) := by
      refine Real.exp_le_exp.2 ?_
      have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith
    refine HV Ω' Y ν hY ϑ σ (1 / 10) t m (y) s hs hres hm9 (by linarith) hϑ0
      (by norm_num) le_rfl (hσm m hmn) hτ0 (le_trans hτsq (hweak cV hccV m)) ?_
      (primeBlockSub_subset_primesBelowSub_of_le hmn hy)
    exact le_trans hT (mul_le_mul_of_nonneg_left hexp (by linarith))
  
  have hosc : ∀ m, m < n →
      |∑ p ∈ primeBlockSub ϑ m,
          Real.cos ((2 * s.im + t m) * Real.log ((p : ℕ) : ℝ)) * ((p : ℕ) : ℝ) ^ (-1 - 2 * σ)|
        + |∑ p ∈ primeBlockSub ϑ m,
            Real.cos (2 * (s.im + t m) * Real.log ((p : ℕ) : ℝ))
              * ((p : ℕ) : ℝ) ^ (-1 - 2 * σ)| / 2
        ≤ Kd * Real.exp (-(m : ℝ)) := by
    intro m hmn
    obtain ⟨hτ10, hτ1sq, hT1, hτ20, hτ2sq, hT2⟩ := hfreq m hmn.le
    have hσ1 : |σ| * Real.log (blockScale ϑ (m + 1)) ≤ 1 := by
      linarith [hσm m hmn.le]
    have hexp : Real.exp ϑ ≤ Real.exp ((m : ℝ) + ϑ) := by
      refine Real.exp_le_exp.2 ?_
      have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith
    have hA := HK (2 * s.im + t m) σ ϑ m hτ10 hϑ0 (by linarith)
      (le_trans hτ1sq (hweak cK hccK m)) hσ1
    have hC := HK (2 * (s.im + t m)) σ ϑ m hτ20 hϑ0 (by linarith)
      (le_trans hτ2sq (hweak cK hccK m)) hσ1
    exact abs_sum_cos_pair_le_of_threshold hK0 hTsh0 hA hC hτ10 hτ20 hT1 hT2

  clear hfreq HV HK hweak hccV hccK hcV hcK hmV hmK hϑ hc0
  clear cV cK mV mK c
  
  set M : ℕ → ℝ := fun j =>
    (3 + blockSlopeAdd Kd 125) * min a (j : ℝ) + blockSlopeAdd Kd 125 * (j : ℝ) + (j : ℝ)
      + 20 * Real.log (j : ℝ) with hMdef
  set M' : ℕ → ℝ := fun m => M m + M (m + 1) + blockWindow m with hM'def
  have ha1 : (1 : ℝ) ≤ a := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ha
  have ha0 : (0 : ℝ) ≤ a := by linarith
  have hlogn : ∀ j : ℕ, (0 : ℝ) ≤ Real.log (j : ℝ) := by
    intro j
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp
    · exact Real.log_nonneg (by exact_mod_cast hj)
  have henvc : ∀ m, m < n →
      M' m + blockWindow m + 21
        ≤ 1 / 40 * Real.sqrt (Real.log (blockScale ϑ (m + 1))) := by
    intro m _
    have hW0 : (0 : ℝ) < blockWindow m := blockWindow_pos m
    have hW : blockWindow m ≤ 1 := by
      rw [blockWindow, div_le_one (by positivity)]
      nlinarith [Nat.cast_nonneg (α := ℝ) m]
    have hlogm : Real.log (m : ℝ) ≤ Real.log ((m : ℝ) + 1) := by
      rcases Nat.eq_zero_or_pos m with rfl | hm0
      · simp
      · exact Real.log_le_log (by exact_mod_cast hm0) (by linarith)
    have hminmono : min a (m : ℝ) ≤ min a ((m : ℝ) + 1) := min_le_min le_rfl (by linarith)
    have hmm : (3 + blockSlopeAdd Kd 125) * min a (m : ℝ)
        ≤ (3 + blockSlopeAdd Kd 125) * min a ((m : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left hminmono (by linarith)
    have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    have hbud := envelope_of_le_add (Kd := Kd) (ϑ := ϑ) (a := a) (m := m) hKd hϑb ha1
    simp only [hM'def, hMdef, hcast]
    nlinarith [hbud, hlogm, hW, hW0, hmm]
  have hM0 : ∀ j, 0 ≤ M j := by
    intro j
    have hmin : (0 : ℝ) ≤ min a (j : ℝ) := le_min ha0 (Nat.cast_nonneg j)
    simp only [hMdef]
    nlinarith [hlogn j, Nat.cast_nonneg (α := ℝ) j, hB0, ha0, hmin]
  have hMcap : ∀ j, 1 ≤ j → j ≤ n →
      blockSlopeAdd Kd 125 * j ≤ M j ∧
        blockSlopeAdd Kd 125 * j + j + hf j ≤ M j := by
    intro j hj1 hjn
    have habs := abs_le.1 (hhf j hj1 hjn)
    have hmin : (0 : ℝ) ≤ min a (j : ℝ) := le_min ha0 (Nat.cast_nonneg j)
    simp only [hMdef]
    exact ⟨by nlinarith [hlogn j, ha0, hB0, hmin],
      by nlinarith [habs.2, hlogn j, ha0, hB0, hmin]⟩
  have hMup : ∀ j : ℕ, a < (j : ℝ) → j ≤ n →
      (3 + blockSlopeAdd Kd 125) * a + blockSlopeAdd Kd 125 * j + j
        + 20 * Real.log j ≤ M j := by
    intro j hj _
    have hmin : min a (j : ℝ) = a := min_eq_left hj.le
    simp only [hMdef, hmin]
    exact le_rfl
  have hMM : ∀ m, m < n → M m + M (m + 1) + blockWindow m ≤ M' m := by
    intro m _
    simp only [hM'def]
    exact le_rfl
  have hdc : driftConstAdd Kd ϑ ≤ driftConstAdd Kd 125 := driftConstAdd_antitone h125
  have halow : max (max 1 (result2Threshold (1 / 16) (9 / 2) + 2 + driftConstAdd Kd ϑ))
      (4 + 2 * driftConstAdd Kd ϑ) ≤ a := by
    refine max_le (max_le ?_ ?_) ?_
    · exact ha1
    · refine le_trans ?_ ha
      refine le_trans ?_ (le_max_left _ _)
      refine le_trans ?_ (le_max_right _ _)
      linarith
    · refine le_trans ?_ ha
      refine le_trans ?_ (le_max_right _ _)
      refine le_trans ?_ (le_max_left _ _)
      linarith
  have haup : max 1 (result1Threshold (1 / 16) (9 / 2)) ≤ a :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ha
  refine ⟨proposition5_lower_rademacher_of_offset_of_cutoff hY h125 hy hres hσtop1 ht hKd
      hosc hV henvc
      hM0 hMcap hMM halow hn1 hbig hbig2 hhf, ?_⟩
  refine le_trans (proposition5_upper_rademacher_of_offset_of_cutoff hY h125 hy hres hσtop1
    ht hKd hosc hV henvc hM0 hMup hMM haup hn4 hbig hbig2 hhf) ?_
  have hmin0 : (0 : ℝ) ≤ min 1 (a / Real.sqrt n) := le_min zero_le_one (by positivity)
  refine mul_le_mul_of_nonneg_right ?_ hmin0
  have hstep : 15 + blockSlopeAdd Kd 125 + 2 * driftConstAdd Kd ϑ + 10 * Real.log 2
      ≤ 15 + blockSlopeAdd Kd 125 + 2 * driftConstAdd Kd 125 + 10 * Real.log 2 := by linarith
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hstep (by linarith))
    (by linarith)

theorem exists_const_proposition5_rademacher_of_cutoff_wide :
    ∃ (ϑ₀ : ℝ) (n₀ : ℕ) (a₀ α A B Tsh c : ℝ),
      0 < α ∧ 0 < A ∧ 20 ≤ B ∧ 0 < Tsh ∧ 0 < c ∧
      ∀ (Ω' : Type*) [MeasurableSpace Ω'] (Y : ℕ → Ω' → ℂ) (ν : Measure Ω'),
        IsRademacherPrimeValues Y ν →
        ∀ (ϑ σ a : ℝ) (n y : ℕ) (s : ℂ) (hf : ℕ → ℝ),
          ϑ₀ ≤ ϑ → blockCutoff ϑ n ≤ y → s.re = 1 / 2 + σ →
          |σ| * Real.log (blockScale ϑ (n + 1)) ≤ 1 / 10 →
          0 < 2 * s.im →
          (2 * s.im) ^ 2 ≤ Real.exp (c / 2 * Real.exp (ϑ / 10)) →
          Tsh ≤ 2 * s.im * Real.exp ϑ →
          a₀ ≤ a → n₀ ≤ n →
          (∀ j, 1 ≤ j → j ≤ n → |hf j| ≤ 10 * Real.log j) →
            α * min 1 (a / Real.sqrt n)
                ≤ ((tiltedMeasure (fun ω => squarefreeExtension fun p => Y p ω)
                      (y) s ν)
                    (barrierEvent
                      (fun m ω => ∑ p ∈ primeBlockSub ϑ m,
                        localLogAdd (((p : ℕ) : ℂ) ^ (-s)) (Y (p : ℕ) ω)) n
                      (fun j => -a - B * j) (fun j => a + j + hf j))).toReal
              ∧ ((tiltedMeasure (fun ω => squarefreeExtension fun p => Y p ω)
                      (y) s ν)
                    (barrierEvent
                      (fun m ω => ∑ p ∈ primeBlockSub ϑ m,
                        localLogAdd (((p : ℕ) : ℂ) ^ (-s)) (Y (p : ℕ) ω)) n
                      (fun j => -a - B * j) (fun j => a + j + hf j))).toReal
                  ≤ A * min 1 (a / Real.sqrt n) := by
  obtain ⟨ϑ₀, n₀, a₀, α, A, B, Tsh, c, hα, hA, hB, hTsh, hc, H⟩ :=
    exists_const_proposition5_rademacher_of_offset_of_cutoff_wide
  refine ⟨ϑ₀, n₀, a₀, α, A, B, Tsh, c, hα, hA, hB, hTsh, hc, ?_⟩
  intro Ω' _ Y ν hY ϑ σ a n y s hf hϑ hy hres hσtop hτ0 hτsq hT ha hn hhf
  have h := H Ω' Y ν hY ϑ σ a n y s (fun _ => 0) hf hϑ hy hres hσtop
    (fun m _ => by
      simpa using Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1) _)
    (fun m _ => by
      exact ⟨by simpa using hτ0, by simpa using hτsq, by simpa using hT,
        by simpa using hτ0, by simpa using hτsq, by simpa using hT⟩)
    ha hn hhf
  simpa only [blockOffsetWeight_zero] using h

theorem exists_const_freeStart_barrier_le_rademacher_of_cutoff_wide :
    ∃ (ϑ₀ : ℝ) (n₀ : ℕ) (a₀ C B Tsh c : ℝ), 0 < C ∧ 20 ≤ B ∧ 0 < Tsh ∧ 0 < c ∧
      ∀ (Ω' : Type*) [MeasurableSpace Ω'] (Y : ℕ → Ω' → ℂ) (ν : Measure Ω'),
        IsRademacherPrimeValues Y ν →
        ∀ (ϑ σ a : ℝ) (n r y : ℕ) (s : ℂ) (hf : ℕ → ℝ),
          ϑ₀ ≤ ϑ → blockCutoff ϑ n ≤ y → s.re = 1 / 2 + σ → 0 < s.re →
          |σ| * Real.log (blockScale ϑ (n + 1)) ≤ 1 / 10 →
          0 < 2 * s.im →
          (2 * s.im) ^ 2 ≤ Real.exp (c / 2 * Real.exp (ϑ / 10)) →
          Tsh ≤ 2 * s.im * Real.exp ϑ →
          a₀ ≤ a → 1 ≤ a → n₀ ≤ n - r → 1 ≤ r → r ≤ n → (r : ℝ) ≤ a / 4 + 1 →
          (∀ j, 1 ≤ j → j ≤ n → |hf j| ≤ 10 * Real.log j) →
            ((tiltedMeasure (fun ω => squarefreeExtension fun p => Y p ω)
                (y) s ν)
                {ω | ∀ j, r ≤ j → j ≤ n →
                  walk (fun m ω => ∑ p ∈ primeBlockSub ϑ m,
                    localLogAdd (((p : ℕ) : ℂ) ^ (-s)) (Y (p : ℕ) ω)) j ω
                    ∈ Set.Icc (-a - B * (j : ℝ)) (a + (j : ℝ) + hf j)}).toReal
              ≤ C * min 1 (a / Real.sqrt ((n : ℝ) - r)) := by
  obtain ⟨ϑ₀, n₀, a₀, α, A, B, Tsh, c, hα, hA, hB, hTsh, hcpos, H⟩ :=
    exists_const_proposition5_rademacher_of_cutoff_wide
  have hB0 : (0 : ℝ) < B := by linarith only [hB]
  refine ⟨ϑ₀, n₀, a₀, A * (29 + 2 * B), B, Tsh, c, by positivity, hB, hTsh, hcpos, ?_⟩
  intro Ω' _ Y ν hY ϑ σ a n r y s hf hϑ hy hres hspos hσ hτ0 hτsq hT ha₀ ha1 hn₀ hr1 hrn hra hhf
  haveI := isProbabilityMeasure_tiltedMeasure_rademacher hY (y) hspos
  set a' := shiftedHeight a B hf r with ha'def
  have hc : (0 : ℝ) ≤ B := by linarith only [hB]
  have hrr : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
  have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hscale : blockScale (ϑ + r) (n - r + 1) = blockScale ϑ (n + 1) := by
    rw [← blockScale_add, show n - r + 1 + r = n + 1 from by omega]
  have ha'0 : a ≤ a' := by
    rw [ha'def, shiftedHeight]
    have h1 : (0 : ℝ) ≤ (B + 1) * (r : ℝ) := by positivity
    have h2 : (0 : ℝ) ≤ |hf r| := abs_nonneg _
    have h3 : (0 : ℝ) ≤ Real.log (1 + (r : ℝ)) := Real.log_nonneg (by linarith)
    linarith

  have hexpr : Real.exp ϑ ≤ Real.exp (ϑ + (r : ℝ)) := Real.exp_le_exp.2 (by linarith)
  have hexpc : Real.exp (c / 2 * Real.exp (ϑ / 10))
      ≤ Real.exp (c / 2 * Real.exp ((ϑ + (r : ℝ)) / 10)) :=
    Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by linarith))
  have hp1 : ϑ₀ ≤ ϑ + (r : ℝ) := by linarith
  have hp2 : |σ| * Real.log (blockScale (ϑ + r) (n - r + 1)) ≤ 1 / 10 := by
    rw [hscale]; exact hσ
  have hp3 : a₀ ≤ a' := by linarith
  have hpsq : (2 * s.im) ^ 2 ≤ Real.exp (c / 2 * Real.exp ((ϑ + (r : ℝ)) / 10)) :=
    le_trans hτsq hexpc
  have hpT : Tsh ≤ 2 * s.im * Real.exp (ϑ + (r : ℝ)) :=
    le_trans hT (mul_le_mul_of_nonneg_left hexpr (by linarith))
  have hp4 : ∀ j : ℕ, 1 ≤ j → j ≤ n - r →
      |(fun m : ℕ => 10 * Real.log m) j| ≤ 10 * Real.log j := by
    intro j hj1 _
    have hl : (0 : ℝ) ≤ Real.log j := Real.log_nonneg (by exact_mod_cast hj1)
    simp only
    rw [abs_of_nonneg (by linarith)]
  have hy' : blockCutoff (ϑ + r) (n - r) ≤ y :=
    le_of_eq_of_le (blockCutoff_add hrn) hy
  have hP5 := (H Ω' Y ν hY (ϑ + r) σ a' (n - r) y s (fun m => 10 * Real.log m)
    hp1 hy' hres hp2 hτ0 hpsq hpT hp3 hn₀ hp4).2
  rw [Nat.cast_sub hrn] at hP5
  
  have hXshift : (fun m (ω : Ω') => ∑ p ∈ primeBlockSub ϑ (m + r),
        localLogAdd (((p : ℕ) : ℂ) ^ (-s)) (Y (p : ℕ) ω))
      = fun m ω => ∑ p ∈ primeBlockSub (ϑ + r) m,
        localLogAdd (((p : ℕ) : ℂ) ^ (-s)) (Y (p : ℕ) ω) := by
    funext m
    rw [primeBlockSub_add]
  have hsub := freeStart_subset_barrierEvent (X := fun m (ω : Ω') => ∑ p ∈ primeBlockSub ϑ m,
    localLogAdd (((p : ℕ) : ℂ) ^ (-s)) (Y (p : ℕ) ω)) (a := a) (c := B) (hf := hf) hrn hhf
  rw [hXshift] at hsub
  have hmono := measure_mono (μ := tiltedMeasure
    (fun ω => squarefreeExtension fun p => Y p ω) (y) s ν) hsub
  refine le_trans (le_trans (ENNReal.toReal_mono (measure_ne_top _ _) hmono) hP5) ?_
  
  have hheight : a' ≤ (29 + 2 * B) * a :=
    shiftedHeight_le ha1 hc hr1 hra (hhf r hr1 hrn)
  have hK : (1 : ℝ) ≤ 29 + 2 * B := by linarith
  have hsq : (0 : ℝ) ≤ Real.sqrt ((n : ℝ) - r) := Real.sqrt_nonneg _
  have hdiv : a' / Real.sqrt ((n : ℝ) - r)
      ≤ (29 + 2 * B) * (a / Real.sqrt ((n : ℝ) - r)) := by
    rw [← mul_div_assoc]
    gcongr
  have h1 := min_one_le_mul_min_one hK hdiv
  calc A * min 1 (a' / Real.sqrt ((n : ℝ) - r))
      ≤ A * ((29 + 2 * B) * min 1 (a / Real.sqrt ((n : ℝ) - r))) :=
        mul_le_mul_of_nonneg_left h1 hA.le
    _ = A * (29 + 2 * B) * min 1 (a / Real.sqrt ((n : ℝ) - r)) := by ring

end RMF
end HarperUnit109

/- Source: RMF.Probability.RademacherHarperScales -/
section HarperUnit110
open MeasureTheory
open scoped ENNReal NNReal

namespace RMF

lemma sigma_le_tenth_of_drop {θ σ K : ℝ} {n r : ℕ} (hK : 10 * K ≤ Real.exp r) (hrn : r ≤ n)
    (hσ : |σ| * Real.log (blockScale θ (n + 1)) ≤ K) :
    |σ| * Real.log (blockScale θ (n - r + 1)) ≤ 1 / 10 := by
  refine le_trans (sigma_le_mul_exp_sub θ σ K hσ) ?_
  have hcast : ((n - r : ℕ) : ℝ) = (n : ℝ) - (r : ℝ) := Nat.cast_sub hrn
  rw [hcast, show (n : ℝ) - (r : ℝ) - (n : ℝ) = -(r : ℝ) by ring, Real.exp_neg,
    inv_eq_one_div, mul_one_div, div_le_iff₀ (Real.exp_pos _)]
  linarith

theorem exists_const_freeStart_barrier_harper_le_rademacher_of_offset_of_drop :
    ∃ (D₀ n₀ : ℕ) (x₀ a₀ C B Tsh : ℝ), 4 ≤ D₀ ∧ 0 < C ∧ 20 ≤ B ∧ 0 < Tsh ∧
      ∀ (Ω' : Type*) [MeasurableSpace Ω'] (Y : ℕ → Ω' → ℂ) (ν : Measure Ω'),
        IsRademacherPrimeValues Y ν →
        ∀ (x σ a η : ℝ) (D r d : ℕ) (s : ℂ) (hf : ℕ → ℝ),
          x₀ ≤ x → D₀ ≤ D → (D : ℝ) ≤ Real.log (Real.log x) →
          s.re = 1 / 2 + σ → 0 < s.re →
          |σ| * Real.log x ≤ η → 10 * η ≤ Real.exp d →
          0 < 2 * s.im → (2 * s.im) ^ 2 ≤ Real.exp (harperOffset D x) →
          Tsh ≤ 2 * s.im * Real.exp (harperOffset D x) →
          a₀ ≤ a → 1 ≤ a →
          1 ≤ r → r ≤ harperBlockCount D x - d → (r : ℝ) ≤ a / 4 + 1 →
          n₀ ≤ harperBlockCount D x - d - r →
          (∀ j, 1 ≤ j → j ≤ harperBlockCount D x - d → |hf j| ≤ 10 * Real.log j) →
            ((tiltedMeasure (fun ω => squarefreeExtension fun p => Y p ω) (⌊x⌋₊ + 1) s ν)
                {ω | ∀ j, r ≤ j → j ≤ harperBlockCount D x - d →
                  walk (fun m ω => ∑ p ∈ primeBlockSub (harperOffset D x) m,
                    localLogAdd (((p : ℕ) : ℂ) ^ (-s)) (Y (p : ℕ) ω)) j ω
                    ∈ Set.Icc (-a - B * (j : ℝ)) (a + (j : ℝ) + hf j)}).toReal
              ≤ C * min 1 (a / Real.sqrt (((harperBlockCount D x - d : ℕ) : ℝ) - r)) := by
  obtain ⟨ϑ₀, n₀, a₀, C, B, Tsh, hC, hB, hTsh, H⟩ :=
    exists_const_freeStart_barrier_le_rademacher_of_cutoff
  refine ⟨⌈ϑ₀⌉₊ + 5, n₀, Real.exp 3, a₀, C, B, Tsh, by omega, hC, hB, hTsh, ?_⟩
  intro Ω' _ Y ν hY x σ a η D r d s hf hx hD₀ hDlog hres hspos hσ hη hτ0 hτsq hT ha ha1 hr1
    hrn hra hn₀ hhf
  have hx1 : 1 < x := by
    have h1 : (1 : ℝ) < Real.exp 3 := by
      linarith [Real.add_one_le_exp (3 : ℝ)]
    linarith
  have hϑ : ϑ₀ ≤ harperOffset D x := by
    refine le_harperOffset_of_le x ?_
    have hD₀' : ((⌈ϑ₀⌉₊ + 5 : ℕ) : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD₀
    have := le_ceil_add_sub_one ϑ₀ 5 (by norm_num)
    linarith
  have hdc : d ≤ harperBlockCount D x := by omega
  have hσ' : |σ| * Real.log (blockScale (harperOffset D x)
      (harperBlockCount D x - d + 1)) ≤ 1 / 10 := by
    refine sigma_le_tenth_of_drop hη hdc ?_
    rw [log_blockScale_harperOffset_top hx1 hDlog]
    exact hσ
  have hcut : blockCutoff (harperOffset D x) (harperBlockCount D x) = ⌊x⌋₊ + 1 :=
    blockCutoff_harperOffset hx1 hDlog
  have hy : blockCutoff (harperOffset D x) (harperBlockCount D x - d) ≤ ⌊x⌋₊ + 1 :=
    le_of_le_of_eq (blockCutoff_mono _ (Nat.sub_le _ _)) hcut
  exact H Ω' Y ν hY (harperOffset D x) σ a (harperBlockCount D x - d) r (⌊x⌋₊ + 1) s hf hϑ hy
    hres hspos hσ' hτ0 hτsq hT ha ha1 hn₀ hr1 hrn hra hhf

end RMF
end HarperUnit110
