import Conjectures.Cuts.Refute454b0da1ab5fd4a28fc8e8cc.RigTest

namespace TFI.Rig
open Finset

variable {q : ℕ} [Fact q.Prime] {a : ZMod q} {t r : ℝ} {g f : ZMod q → ℝ}

private theorem image_norm (h8 : q % 8 = 3) (hf : supp f) (hb : ∀ z, |f z| ≤ 2) :
    nrm (L f) ≤ 4 * (q:ℝ) := by
  have hid := L_dot h8 hf hf
  simp only [← sq] at hid
  have hs : (∑ z, f z ^ 2) ≤ (q:ℝ) * 4 := by
    calc
      _ ≤ ∑ _z : ZMod q, (4:ℝ) := by
        refine sum_le_sum fun z _ => ?_
        have h := sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2) |>.2 (hb z)
        simpa only [sq_abs, show (2:ℝ)^2 = 4 by norm_num] using h
      _ = _ := by simp [ZMod.card]
  apply le_of_sq_le_sq _ (by positivity)
  rw [nrm_sq, hid]
  nlinarith only [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α:=ℝ) q),
    sq_nonneg (q:ℝ)]

private theorem spike_dot (ha : a ≠ 0) (h0 : L f 0 = -2) (h1 : L f a = 1) :
    (∑ z, spike a t z * L f z) = 8*t := by
  have hn : L f (-a) = 1 := by
    have hneg : ∀ z, Y z (-a) = Y z a := by
      intro z
      rw [Y, Y, sub_neg_eq_add, ← sub_eq_add_neg, add_comm]
    simp only [L, hneg] at h1 ⊢
    exact h1
  have he : ∀ z, spike a t z * L f z =
      (if z = 0 then 4 * t else 0) + (if z = a then 2*t else 0) +
      (if z = -a then 2*t else 0) := by
    intro z
    by_cases hz : z = 0
    · simp [hz, spike, h0, Ne.symm ha, ha]
      ring
    rw [spike, ite_eq_right hz, δ, δ, ite_eq_right hz]
    by_cases hu : z = a
    · rw [hu, h1]
      split_ifs <;> ring
    by_cases hv : z = -a
    · rw [hv, hn]
      split_ifs <;> ring
    simp [hu,hv]
  simp only [he, sum_add_distrib]
  simp
  ring

private theorem projection_aux (h : Normal a t r g) (h8 : q % 8 = 3)
    (ha : a ≠ 0) (hf : supp f) (hb : ∀ z, |f z| ≤ 2)
    (h0 : L f 0 = -2) (h1 : L f a = 1) :
    2 * (q:ℝ) * |∑ z, g z * f z| ≤ nrm (R a t g) * (4 * (q:ℝ)) + 8*|t| := by
  have he : (∑ z, L g z * L f z) =
      (∑ z, R a t g z * L f z) + ∑ z, spike a t z * L f z := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun z _ => ?_
    rw [R]
    ring
  have hq : 0 ≤ 2 * (q:ℝ) := by positivity
  rw [← abs_of_nonneg hq, ← abs_mul, ← L_dot h8 h.support hf, he, spike_dot ha h0 h1]
  apply (abs_add_le _ _).trans
  refine add_le_add ((dot_le _ _).trans ?_) ?_
  · exact mul_le_mul_of_nonneg_left (image_norm h8 hf hb) (nrm_nonneg _)
  · rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 8)]

theorem Normal.projection (h : Normal a t r g) (hq : 10^12 ≤ q) (h8 : q % 8 = 3)
    (ha : a ≠ 0) (ht : |t| ≤ 3) (hv : nrm (R a t g) ≤ 1/250) :
    |∑ z, g z * Y a z| ≤ 1/100 := by
  have hs := h.sq.resolve_left ha
  have hb : ∀ z, |test a z| ≤ 2 := by
    intro z
    unfold test
    split
    · exact (abs_add_le _ _).trans ((add_le_add (χ_abs _) (χ_abs _)).trans (by norm_num))
    · norm_num
  have he : (∑ z, g z * Y a z) = ∑ z, g z * test a z := by
    refine sum_congr rfl fun z _ => ?_
    by_cases hz : χ z = 1
    · simp only [test, ite_eq_left hz]
    · simp only [h.support z hz, zero_mul]
  rw [he]
  have hq' : (10:ℝ)^12 ≤ q := by exact_mod_cast hq
  apply le_of_mul_le_mul_left _ (show 0 < 2 * (q:ℝ) by linarith)
  refine (projection_aux h h8 ha (test_supp a) hb (test_zero h8 hs) (test_hit h8 hs)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hv (show 0 ≤ 4 * (q:ℝ) by positivity), ht, hq']

end TFI.Rig
