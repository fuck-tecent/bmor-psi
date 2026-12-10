import Mathlib
import Main
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P105

/- Original component Conjectures.Goldbach.KcShiftLem45LargeSieveSmallMeasure.
Source SHA256 766f4dac0216b7f43369d4ed7b02833db7265b564b6006fe57ea1f906d83787b; Git blob f26e966316825bd1a02f77b70b0a298b6107e338.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart001


-- Sidon.NumberTheory.RiemannGaussian.PhaseIncrementInverse
section

/-
Copyright (c) 2026 David Sanftenberg. All rights reserved.
Released under Apache 2.0 license as described in LICENSES/Apache-2.0.txt.
Authors: David Sanftenberg
-/
/- Adapted from dbsanfte/RiemannGaussian; provenance and modifications are
recorded in docs/rg-extraction-manifest.json. -/

namespace RiemannGaussian.PhaseIncrementInverse
noncomputable section

def rotation (x : ℝ) : ℂ := Complex.exp ((x : ℂ) * Complex.I)

def inverseStep (x : ℝ) : ℂ := (rotation x - 1)⁻¹

theorem norm_rotation (x : ℝ) : ‖rotation x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I x

theorem rotation_add (x y : ℝ) : rotation (x + y) = rotation x * rotation y := by
  simp only [rotation, Complex.ofReal_add, add_mul, Complex.exp_add]

theorem norm_rotation_sub_one (x : ℝ) :
    ‖rotation x - 1‖ = 2 * |Real.sin (x / 2)| := by
  rw [rotation, mul_comm, Complex.norm_exp_I_mul_ofReal_sub_one,
    Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

theorem rotation_sub_one_ne_zero {x : ℝ} (hx : x ∈ Set.Ioo 0 (2 * Real.pi)) :
    rotation x - 1 ≠ 0 := by
  apply norm_ne_zero_iff.mp
  rw [norm_rotation_sub_one]
  have hs : 0 < Real.sin (x / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2])
  positivity

private theorem inverseStep_two_mul (x : ℝ) (hx : Real.sin x ≠ 0) :
    inverseStep (2 * x) = ⟨-(1 / 2 : ℝ), -Real.cot x / 2⟩ := by
  unfold inverseStep
  apply inv_eq_of_mul_eq_one_right
  simp only [rotation, Complex.exp_ofReal_mul_I,
    Real.cos_two_mul_eq_one_sub, Real.sin_two_mul, Real.cot_eq_cos_div_sin]
  apply Complex.ext <;>
    simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
      zero_mul, mul_zero, zero_add, add_zero, sub_zero] <;>
    field_simp <;> nlinarith [Real.sin_sq_add_cos_sq x]

theorem inverseStep_eq {x : ℝ} (hx : x ∈ Set.Ioo 0 (2 * Real.pi)) :
    inverseStep x = ⟨-(1 / 2 : ℝ), -Real.cot (x / 2) / 2⟩ := by
  have hs : Real.sin (x / 2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2])).ne'
  simpa only [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using
    inverseStep_two_mul (x / 2) hs

theorem inverseStep_re {x : ℝ} (hx : x ∈ Set.Ioo 0 (2 * Real.pi)) :
    (inverseStep x).re = -(1 / 2 : ℝ) := by
  rw [inverseStep_eq hx]

theorem inverseStep_im {x : ℝ} (hx : x ∈ Set.Ioo 0 (2 * Real.pi)) :
    (inverseStep x).im = -Real.cot (x / 2) / 2 := by
  rw [inverseStep_eq hx]

theorem cot_antitoneOn : AntitoneOn Real.cot (Set.Ioo 0 Real.pi) := by
  intro x hx y hy hxy
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin]
  apply (div_le_div_iff₀ (Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2)
    (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2)).mpr
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hxy)
    (show y - x ≤ Real.pi by linarith [hx.1, hy.2])
  rw [Real.sin_sub] at hs
  nlinarith

theorem inverseStep_im_monotoneOn :
    MonotoneOn (fun x ↦ (inverseStep x).im) (Set.Ioo 0 (2 * Real.pi)) := by
  intro x hx y hy hxy
  change (inverseStep x).im ≤ (inverseStep y).im
  rw [inverseStep_im hx, inverseStep_im hy]
  have hc := cot_antitoneOn
    (show x / 2 ∈ Set.Ioo 0 Real.pi by constructor <;> linarith [hx.1, hx.2])
    (show y / 2 ∈ Set.Ioo 0 Real.pi by constructor <;> linarith [hy.1, hy.2])
    (show x / 2 ≤ y / 2 by linarith)
  linarith

theorem sin_half_lower {η x : ℝ} (hη : 0 < η)
    (hx : x ∈ Set.Icc η (2 * Real.pi - η)) : η / Real.pi ≤ Real.sin (x / 2) := by
  by_cases hc : x ≤ Real.pi
  · have hs := Real.mul_le_sin (show 0 ≤ x / 2 by linarith [hx.1])
      (show x / 2 ≤ Real.pi / 2 by linarith)
    have he : 2 / Real.pi * (x / 2) = x / Real.pi := by ring
    rw [he] at hs
    exact (div_le_div_of_nonneg_right hx.1 Real.pi_pos.le).trans hs
  · have hs := Real.mul_le_sin (show 0 ≤ Real.pi - x / 2 by linarith [hx.2])
      (show Real.pi - x / 2 ≤ Real.pi / 2 by linarith)
    rw [Real.sin_pi_sub] at hs
    have hh : η / Real.pi ≤ 2 / Real.pi * (Real.pi - x / 2) := by
      apply (div_le_iff₀ Real.pi_pos).mpr
      field_simp
      linarith [hx.2]
    exact hh.trans hs

theorem norm_inverseStep_le {η x : ℝ} (hη : 0 < η)
    (hx : x ∈ Set.Icc η (2 * Real.pi - η)) :
    ‖inverseStep x‖ ≤ Real.pi / (2 * η) := by
  have hs := sin_half_lower hη hx
  have hsp : 0 < Real.sin (x / 2) := lt_of_lt_of_le (div_pos hη Real.pi_pos) hs
  rw [inverseStep, norm_inv, norm_rotation_sub_one, abs_of_pos hsp]
  have hb := one_div_le_one_div_of_le (mul_pos (by norm_num : (0 : ℝ) < 2)
    (div_pos hη Real.pi_pos)) (mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 2))
  calc
    (2 * Real.sin (x / 2))⁻¹ ≤ 1 / (2 * (η / Real.pi)) := by
      simpa only [one_div] using hb
    _ = Real.pi / (2 * η) := by field_simp

end
end RiemannGaussian.PhaseIncrementInverse

end


-- Sidon.NumberTheory.RiemannGaussian.FiniteKuzminLandau
section

/-
Copyright (c) 2026 David Sanftenberg. All rights reserved.
Released under Apache 2.0 license as described in LICENSES/Apache-2.0.txt.
Authors: David Sanftenberg
-/
/- Adapted from dbsanfte/RiemannGaussian; provenance and modifications are
recorded in docs/rg-extraction-manifest.json. -/

namespace RiemannGaussian.FiniteKuzminLandau
noncomputable section
open RiemannGaussian.PhaseIncrementInverse
open scoped Classical

theorem summation_by_parts (c z : ℕ → ℂ) (N : ℕ) :
    (∑ n ∈ Finset.range (N + 1), c n * (z (n + 1) - z n)) =
      c N * z (N + 1) - c 0 * z 0 +
        ∑ n ∈ Finset.range N, (c n - c (n + 1)) * z (n + 1) := by
  induction N with
  | zero => simp [mul_sub]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

private theorem norm_sub_vertical {z w : ℂ} (hre : z.re = w.re) :
    ‖z - w‖ = |z.im - w.im| := by
  have he : z - w = ((z.im - w.im : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [hre]
  rw [he, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

theorem variation_le (c : ℕ → ℂ) (N : ℕ) {M : ℝ}
    (hre : ∀ n ≤ N, (c n).re = (c 0).re)
    (hnorm : ∀ n ≤ N, ‖c n‖ ≤ M)
    (hmono : MonotoneOn (fun n ↦ (c n).im) (Set.Icc 0 N) ∨
      AntitoneOn (fun n ↦ (c n).im) (Set.Icc 0 N)) :
    (∑ n ∈ Finset.range N, ‖c n - c (n + 1)‖) ≤ 2 * M := by
  have hn (n : ℕ) (hn : n < N) :
      ‖c n - c (n + 1)‖ = |(c n).im - (c (n + 1)).im| :=
    norm_sub_vertical ((hre n (by omega)).trans (hre (n + 1) (by omega)).symm)
  have hzero := abs_le.mp ((Complex.abs_im_le_norm (c 0)).trans (hnorm 0 (by omega)))
  have hlast := abs_le.mp ((Complex.abs_im_le_norm (c N)).trans (hnorm N le_rfl))
  rcases hmono with hmono | hanti
  · have he : (∑ n ∈ Finset.range N, ‖c n - c (n + 1)‖) = (c N).im - (c 0).im := by
      rw [← Finset.sum_range_sub (fun n ↦ (c n).im) N]
      apply Finset.sum_congr rfl
      intro n hmem
      have hn' := Finset.mem_range.mp hmem
      rw [hn n hn', abs_of_nonpos]
      · ring
      · exact sub_nonpos.mpr (hmono ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by omega))
    rw [he]
    linarith [hzero.1, hlast.2]
  · have he : (∑ n ∈ Finset.range N, ‖c n - c (n + 1)‖) = (c 0).im - (c N).im := by
      rw [← Finset.sum_range_sub' (fun n ↦ (c n).im) N]
      apply Finset.sum_congr rfl
      intro n hmem
      have hn' := Finset.mem_range.mp hmem
      rw [hn n hn', abs_of_nonneg]
      exact sub_nonneg.mpr (hanti ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by omega))
    rw [he]
    linarith [hzero.2, hlast.1]

def increment (φ : ℕ → ℝ) (n : ℕ) : ℝ := φ (n + 1) - φ n

theorem inverseStep_mul_difference {a b : ℝ}
    (hab : b - a ∈ Set.Ioo 0 (2 * Real.pi)) :
    inverseStep (b - a) * (rotation b - rotation a) = rotation a := by
  calc
    _ = inverseStep (b - a) * ((rotation (b - a) - 1) * rotation a) := by
      rw [sub_mul, one_mul, ← rotation_add, sub_add_cancel]
    _ = _ := by
      rw [← mul_assoc, inverseStep, inv_mul_cancel₀ (rotation_sub_one_ne_zero hab), one_mul]

theorem phase_sum_identity (φ : ℕ → ℝ) (N : ℕ)
    (hd : ∀ n ≤ N, increment φ n ∈ Set.Ioo 0 (2 * Real.pi)) :
    (∑ n ∈ Finset.range (N + 1), rotation (φ n)) =
      inverseStep (increment φ N) * rotation (φ (N + 1)) -
        inverseStep (increment φ 0) * rotation (φ 0) +
          ∑ n ∈ Finset.range N,
            (inverseStep (increment φ n) - inverseStep (increment φ (n + 1))) *
              rotation (φ (n + 1)) := by
  calc
    _ = ∑ n ∈ Finset.range (N + 1), inverseStep (increment φ n) *
        (rotation (φ (n + 1)) - rotation (φ n)) := by
      apply Finset.sum_congr rfl
      intro n hn
      exact (inverseStep_mul_difference (hd n (by simpa using Finset.mem_range.mp hn))).symm
    _ = _ := summation_by_parts (fun n ↦ inverseStep (increment φ n)) (fun n ↦ rotation (φ n)) N

theorem bound (φ : ℕ → ℝ) (N : ℕ) {η : ℝ} (hη : 0 < η)
    (hd : ∀ n ≤ N, increment φ n ∈ Set.Icc η (2 * Real.pi - η))
    (hmono : MonotoneOn (increment φ) (Set.Icc 0 N) ∨
      AntitoneOn (increment φ) (Set.Icc 0 N)) :
    ‖∑ n ∈ Finset.range (N + 1), rotation (φ n)‖ ≤ 2 * Real.pi / η := by
  let c : ℕ → ℂ := fun n ↦ inverseStep (increment φ n)
  let M : ℝ := Real.pi / (2 * η)
  have hdom (n : ℕ) (hn : n ≤ N) : increment φ n ∈ Set.Ioo 0 (2 * Real.pi) :=
    ⟨by linarith [(hd n hn).1], by linarith [(hd n hn).2]⟩
  have hcnorm (n : ℕ) (hn : n ≤ N) : ‖c n‖ ≤ M := norm_inverseStep_le hη (hd n hn)
  have hcre (n : ℕ) (hn : n ≤ N) : (c n).re = (c 0).re := by
    rw [inverseStep_re (hdom n hn), inverseStep_re (hdom 0 (by omega))]
  have hcmono : MonotoneOn (fun n ↦ (c n).im) (Set.Icc 0 N) ∨
      AntitoneOn (fun n ↦ (c n).im) (Set.Icc 0 N) := by
    rcases hmono with hm | hm
    · left
      intro i hi j hj hij
      exact inverseStep_im_monotoneOn (hdom i hi.2) (hdom j hj.2) (hm hi hj hij)
    · right
      intro i hi j hj hij
      exact inverseStep_im_monotoneOn (hdom j hj.2) (hdom i hi.2) (hm hi hj hij)
  have hv := variation_le c N hcre hcnorm hcmono
  have hid := phase_sum_identity φ N hdom
  change (∑ n ∈ Finset.range (N + 1), rotation (φ n)) =
    c N * rotation (φ (N + 1)) - c 0 * rotation (φ 0) +
      ∑ n ∈ Finset.range N, (c n - c (n + 1)) * rotation (φ (n + 1)) at hid
  rw [hid]
  calc
    _ ≤ ‖c N * rotation (φ (N + 1)) - c 0 * rotation (φ 0)‖ +
        ‖∑ n ∈ Finset.range N, (c n - c (n + 1)) * rotation (φ (n + 1))‖ := norm_add_le _ _
    _ ≤ (‖c N * rotation (φ (N + 1))‖ + ‖c 0 * rotation (φ 0)‖) +
        ∑ n ∈ Finset.range N, ‖(c n - c (n + 1)) * rotation (φ (n + 1))‖ := by
      exact add_le_add (norm_sub_le _ _) (norm_sum_le _ _)
    _ = (‖c N‖ + ‖c 0‖) + ∑ n ∈ Finset.range N, ‖c n - c (n + 1)‖ := by
      simp only [norm_mul, norm_rotation, mul_one]
    _ ≤ (M + M) + 2 * M := add_le_add (add_le_add (hcnorm N le_rfl) (hcnorm 0 (by omega))) hv
    _ = _ := by dsimp [M]; ring

end
end RiemannGaussian.FiniteKuzminLandau


end

namespace Lem44Part1
open RiemannGaussian.PhaseIncrementInverse RiemannGaussian.FiniteKuzminLandau

theorem log_succ_sub_bounds {m : ℝ} (hm : 0 < m) :
    1 / (m + 1) ≤ Real.log (m + 1) - Real.log m ∧ Real.log (m + 1) - Real.log m ≤ 1 / m := by
  have hm1 : 0 < m + 1 := by linarith
  constructor
  · have h := Real.log_le_sub_one_of_pos (div_pos hm hm1)
    rw [Real.log_div hm.ne' hm1.ne'] at h
    have : m / (m + 1) - 1 = -(1 / (m + 1)) := by field_simp; ring
    linarith
  · have h := Real.log_le_sub_one_of_pos (div_pos hm1 hm)
    rw [Real.log_div hm1.ne' hm.ne'] at h
    have : (m + 1) / m - 1 = 1 / m := by field_simp; ring
    linarith

theorem cpow_eq_rotation (w : ℝ) (m : ℕ) (hm : 0 < m) :
    (m : ℂ) ^ (Complex.I * (w : ℂ)) = RiemannGaussian.PhaseIncrementInverse.rotation (w * Real.log m) := by
  rw [RiemannGaussian.PhaseIncrementInverse.rotation, Complex.cpow_def_of_ne_zero (by exact_mod_cast hm.ne'), ← Complex.ofReal_natCast,
    ← Complex.ofReal_log (Nat.cast_nonneg m)]
  push_cast; ring_nf

theorem rotation_add_two_pi_nat (y : ℝ) (k : ℕ) :
    RiemannGaussian.PhaseIncrementInverse.rotation (y + 2 * Real.pi * k) = RiemannGaussian.PhaseIncrementInverse.rotation y := by
  rw [rotation_add]
  have : RiemannGaussian.PhaseIncrementInverse.rotation (2 * Real.pi * k) = 1 := by
    rw [RiemannGaussian.PhaseIncrementInverse.rotation]
    have := Complex.exp_nat_mul_two_pi_mul_I k
    rw [← this]; congr 1; push_cast; ring
  rw [this, mul_one]

/-- Kusmin–Landau for `n^{iw}` on a block `(a, a + N + 1]` inside `(M, 2M]`. -/
theorem block_bound {M w : ℝ} (hM : 2 ≤ M) (hw1 : 1 ≤ |w|) (hwM : |w| ≤ M) {a N : ℕ}
    (ha : M ≤ (a : ℝ) + 1) (hb : (a : ℝ) + N + 1 ≤ 2 * M) :
    ‖∑ k ∈ Finset.range (N + 1), ((a + 1 + k : ℕ) : ℂ) ^ (Complex.I * (w : ℂ))‖ ≤
      5 * Real.pi * M / |w| := by
  set η : ℝ := |w| / (2 * M + 1) with hη_def
  have hMpos : 0 < M := by linarith
  have hη : 0 < η := by rw [hη_def]; apply div_pos (by linarith) (by linarith)
  have hη1 : η ≤ 1 := by
    rw [hη_def, div_le_one (by linarith)]; linarith
  have hfinal : 2 * Real.pi / η ≤ 5 * Real.pi * M / |w| := by
    rw [hη_def, div_div_eq_mul_div, div_le_div_iff_of_pos_right (by linarith)]
    nlinarith [Real.pi_pos]
  -- increments of w * log
  have hinc : ∀ k : ℕ, k ≤ N →
      |w| / (2 * M + 1) ≤ |w| * (Real.log ((a + 1 + (k + 1) : ℕ) : ℝ) - Real.log ((a + 1 + k : ℕ) : ℝ)) ∧
      |w| * (Real.log ((a + 1 + (k + 1) : ℕ) : ℝ) - Real.log ((a + 1 + k : ℕ) : ℝ)) ≤ 1 := by
    intro k hk
    have hkN : (k : ℝ) ≤ N := by exact_mod_cast hk
    set m : ℝ := ((a + 1 + k : ℕ) : ℝ) with hm_def
    have hm_eq : ((a + 1 + (k + 1) : ℕ) : ℝ) = m + 1 := by rw [hm_def]; push_cast; ring
    have hmM : M ≤ m := by rw [hm_def]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
    have hm2 : m ≤ 2 * M := by rw [hm_def]; push_cast; linarith
    have hm0 : 0 < m := by linarith
    obtain ⟨h1, h2⟩ := log_succ_sub_bounds hm0
    rw [hm_eq]
    constructor
    · calc |w| / (2 * M + 1) ≤ |w| * (1 / (m + 1)) := by
            rw [mul_one_div]; apply div_le_div_of_nonneg_left (abs_nonneg _) (by linarith) (by linarith)
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    · calc |w| * (Real.log (m + 1) - Real.log m) ≤ |w| * (1 / m) := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
        _ ≤ 1 := by rw [mul_one_div, div_le_one hm0]; linarith
  have hanti : AntitoneOn (fun k : ℕ => Real.log ((a + 1 + (k + 1) : ℕ) : ℝ) - Real.log ((a + 1 + k : ℕ) : ℝ))
      (Set.Icc 0 N) := by
    intro i _ j _ hij
    simp only
    have hi0 : (0 : ℝ) < ((a + 1 + i : ℕ) : ℝ) := by positivity
    have hj0 : (0 : ℝ) < ((a + 1 + j : ℕ) : ℝ) := by positivity
    rw [← Real.log_div (by positivity) hi0.ne', ← Real.log_div (by positivity) hj0.ne']
    apply Real.log_le_log (by positivity)
    have hij' : ((a + 1 + i : ℕ) : ℝ) ≤ ((a + 1 + j : ℕ) : ℝ) := by exact_mod_cast (by omega)
    rw [div_le_div_iff₀ hj0 hi0]
    push_cast at hij' ⊢
    nlinarith
  rcases le_or_gt 0 w with hw0 | hw0
  · -- w ≥ 0
    have habs : |w| = w := abs_of_nonneg hw0
    let φ : ℕ → ℝ := fun k => w * Real.log ((a + 1 + k : ℕ) : ℝ)
    have hsum : ∑ k ∈ Finset.range (N + 1), ((a + 1 + k : ℕ) : ℂ) ^ (Complex.I * (w : ℂ)) =
        ∑ k ∈ Finset.range (N + 1), RiemannGaussian.PhaseIncrementInverse.rotation (φ k) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      exact cpow_eq_rotation w _ (by omega)
    rw [hsum]
    refine le_trans (bound φ N hη ?_ ?_) hfinal
    · intro k hk
      obtain ⟨h1, h2⟩ := hinc k hk
      rw [habs] at h1 h2
      have he : increment φ k = w * (Real.log ((a + 1 + (k + 1) : ℕ) : ℝ) - Real.log ((a + 1 + k : ℕ) : ℝ)) := by
        simp only [increment, φ]; ring
      rw [he, hη_def, habs]
      constructor
      · exact h1
      · have : |w| / (2 * M + 1) ≤ 1 := hη1
        rw [habs] at this
        linarith [Real.pi_gt_three]
    · right
      intro i hi j hj hij
      have := hanti hi hj hij
      simp only [increment, φ]
      have e1 : w * Real.log ((a + 1 + (i + 1) : ℕ) : ℝ) - w * Real.log ((a + 1 + i : ℕ) : ℝ) =
        w * (Real.log ((a + 1 + (i + 1) : ℕ) : ℝ) - Real.log ((a + 1 + i : ℕ) : ℝ)) := by ring
      have e2 : w * Real.log ((a + 1 + (j + 1) : ℕ) : ℝ) - w * Real.log ((a + 1 + j : ℕ) : ℝ) =
        w * (Real.log ((a + 1 + (j + 1) : ℕ) : ℝ) - Real.log ((a + 1 + j : ℕ) : ℝ)) := by ring
      have hcast : ∀ t : ℕ, ((a + 1 + (t + 1) : ℕ) : ℝ) = ((a + 1 + t + 1 : ℕ) : ℝ) := by
        intro t; push_cast; ring
      simp only [hcast] at e1 e2 this ⊢
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_left this hw0
  · -- w < 0
    have habs : |w| = -w := abs_of_neg hw0
    let φ : ℕ → ℝ := fun k => w * Real.log ((a + 1 + k : ℕ) : ℝ) + 2 * Real.pi * k
    have hsum : ∑ k ∈ Finset.range (N + 1), ((a + 1 + k : ℕ) : ℂ) ^ (Complex.I * (w : ℂ)) =
        ∑ k ∈ Finset.range (N + 1), RiemannGaussian.PhaseIncrementInverse.rotation (φ k) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [cpow_eq_rotation w _ (by omega)]
      exact (rotation_add_two_pi_nat _ k).symm
    rw [hsum]
    refine le_trans (bound φ N hη ?_ ?_) hfinal
    · intro k hk
      obtain ⟨h1, h2⟩ := hinc k hk
      rw [habs] at h1 h2
      have he : increment φ k = 2 * Real.pi - (-w) * (Real.log ((a + 1 + (k + 1) : ℕ) : ℝ) - Real.log ((a + 1 + k : ℕ) : ℝ)) := by
        simp only [increment, φ]; push_cast; ring
      rw [he, hη_def, habs]
      have : -w / (2 * M + 1) ≤ 1 := by rw [← habs]; exact hη1
      constructor
      · linarith [Real.pi_gt_three]
      · linarith
    · left
      intro i hi j hj hij
      have := hanti hi hj hij
      simp only [increment, φ]
      have hcast : ∀ t : ℕ, ((a + 1 + (t + 1) : ℕ) : ℝ) = ((a + 1 + t + 1 : ℕ) : ℝ) := by
        intro t; push_cast; ring
      simp only [hcast] at this ⊢
      push_cast at this ⊢
      nlinarith

end Lem44Part1

namespace Lem44Part1

theorem part_i : ∃ C₄ : ℝ, 0 < C₄ ∧ ∀ M : ℝ, 2 ≤ M → ∀ u v : ℝ, M ≤ u → u ≤ v → v ≤ 2 * M → ∀ w : ℝ, 1 ≤ |w| → |w| ≤ M →
    ‖∑ n ∈ Finset.Ioc (Nat.floor u) (Nat.floor v), (n : ℂ) ^ (Complex.I * (w : ℂ))‖ ≤ C₄ * M / |w| := by
  refine ⟨5 * Real.pi, by positivity, ?_⟩
  intro M hM u v hMu huv hv w hw1 hwM
  have hu0 : 0 ≤ u := by linarith
  set a := Nat.floor u with ha_def
  set b := Nat.floor v with hb_def
  have hab : a ≤ b := Nat.floor_le_floor huv
  rcases Nat.eq_or_lt_of_le hab with heq | hlt
  · rw [heq, Finset.Ioc_self, Finset.sum_empty, norm_zero]
    have : 0 < |w| := by linarith
    positivity
  · obtain ⟨N, hN⟩ : ∃ N, b = a + N + 1 := ⟨b - a - 1, by omega⟩
    have hIoc : ∑ n ∈ Finset.Ioc a b, (n : ℂ) ^ (Complex.I * (w : ℂ)) =
        ∑ k ∈ Finset.range (N + 1), ((a + 1 + k : ℕ) : ℂ) ^ (Complex.I * (w : ℂ)) := by
      rw [hN, ← Finset.Ico_add_one_add_one_eq_Ioc, Finset.sum_Ico_eq_sum_range]
      congr 1
      · congr 1; omega
    rw [hIoc]
    apply block_bound hM hw1 hwM
    · have := Nat.lt_floor_add_one u
      rw [← ha_def] at this; linarith
    · have h1 : ((a + N + 1 : ℕ) : ℝ) ≤ v := by rw [← hN, hb_def]; exact Nat.floor_le (by linarith)
      push_cast at h1; linarith

end Lem44Part1

section Lem44Sec
open Complex MeasureTheory AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.DirichletSeries

namespace Lem44Test

theorem integral_inv_abs_add_two_le' {T : ℝ} (hT : 1 ≤ T) :
    ∫ t in (-T)..T, (|t| + 2)⁻¹ ≤ 2 * Real.log (T + 2) := by
  have hcont : Continuous (fun t : ℝ ↦ (|t| + 2)⁻¹) :=
    (continuous_abs.add continuous_const).inv₀ fun t ↦ by
      change |t| + 2 ≠ 0
      linarith [abs_nonneg t]
  have hi1 : IntervalIntegrable (fun t : ℝ ↦ (|t| + 2)⁻¹) volume (-T) 0 :=
    hcont.intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun t : ℝ ↦ (|t| + 2)⁻¹) volume 0 T :=
    hcont.intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have hpos_int : ∫ t in (0 : ℝ)..T, (|t| + 2)⁻¹ ≤ Real.log (T + 2) := by
    have hcongr : ∫ t in (0 : ℝ)..T, (|t| + 2)⁻¹ = ∫ t in (0 : ℝ)..T, (t + 2)⁻¹ := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le (by linarith)] at ht
      rw [abs_of_nonneg ht.1]
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) T, HasDerivAt (fun u : ℝ ↦ Real.log (u + 2)) (t + 2)⁻¹ t := by
      intro t ht
      rw [Set.uIcc_of_le (by linarith)] at ht
      have hpos : t + 2 ≠ 0 := by linarith [ht.1]
      simpa using ((hasDerivAt_id t).add_const (2 : ℝ)).log hpos
    have hint2 : IntervalIntegrable (fun t : ℝ ↦ (t + 2)⁻¹) volume 0 T :=
      ((continuousOn_id.add continuousOn_const).inv₀ fun t ht ↦ by
        rw [Set.uIcc_of_le (by linarith)] at ht
        change t + 2 ≠ 0
        linarith [ht.1]).intervalIntegrable
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint2]
    have hlog2 : 0 ≤ Real.log (0 + 2) := Real.log_nonneg (by norm_num)
    linarith
  have hneg_int : ∫ t in (-T)..(0 : ℝ), (|t| + 2)⁻¹ ≤ Real.log (T + 2) := by
    have hcongr : ∫ t in (-T)..(0 : ℝ), (|t| + 2)⁻¹ = ∫ t in (-T)..(0 : ℝ), (2 - t)⁻¹ := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le (by linarith)] at ht
      rw [abs_of_nonpos ht.2, show -t + 2 = 2 - t by ring]
    have hderiv : ∀ t ∈ Set.uIcc (-T) 0,
        HasDerivAt (fun u : ℝ ↦ -Real.log (2 - u)) (2 - t)⁻¹ t := by
      intro t ht
      rw [Set.uIcc_of_le (by linarith)] at ht
      have hpos : 2 - t ≠ 0 := by linarith [ht.2]
      have hd : HasDerivAt (fun u : ℝ ↦ 2 - u) (-1) t :=
        ((hasDerivAt_id t).const_sub (2 : ℝ)).congr_deriv (by ring)
      have hneg := (hd.log hpos).neg
      change HasDerivAt (fun u : ℝ ↦ -Real.log (2 - u)) _ t at hneg
      exact hneg.congr_deriv (by ring)
    have hint2 : IntervalIntegrable (fun t : ℝ ↦ (2 - t)⁻¹) volume (-T) 0 :=
      ((continuousOn_const.sub continuousOn_id).inv₀ fun t ht ↦ by
        rw [Set.uIcc_of_le (by linarith)] at ht
        change 2 - t ≠ 0
        linarith [ht.2]).intervalIntegrable
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint2]
    have hlog2 : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
    have h2T : 2 - (-T) = T + 2 := by ring
    rw [sub_zero, h2T]
    linarith
  linarith

theorem LSeries_cpowI_eq (w : ℝ) {z : ℂ} (hz : 1 < z.re) :
    LSeries (fun n : ℕ => (n : ℂ) ^ (I * (w : ℂ))) z = riemannZeta (z - I * (w : ℂ)) := by
  have hre : 1 < (z - I * (w : ℂ)).re := by simpa using hz
  rw [zeta_eq_tsum_one_div_nat_cpow hre, LSeries]
  congr 1
  funext n
  rw [LSeries.term_def]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hne : z - I * (w : ℂ) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    simp [Complex.zero_cpow hne]
  · have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [if_neg hn.ne', Complex.cpow_sub _ _ hn0]
    field_simp

/-- Contour shift for the shifted zeta function, rectangle of height |w|/2 (pole outside). -/
theorem contour_bound {C η : ℝ} (hC : 0 < C) (hη : 0 < η)
    (hbd : ∀ ⦃σ t : ℝ⦄, (3/4 : ℝ) ≤ σ → 4 ≤ |t| →
      ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C * (|t| + 2) ^ η)
    {w x : ℝ} (hw : 8 ≤ |w|) (hx : 1 ≤ x) :
    ‖dirichletContourIntegral (fun n : ℕ => (n : ℂ) ^ (I * (w : ℂ))) x (17/16) (|w| / 2)‖ ≤
      C * (2 * |w|) ^ η * (16 * x ^ (3/4 : ℝ) * Real.log (|w| / 2 + 2) + x ^ (17/16 : ℝ) / (|w| / 2)) := by
  set c : ℝ := 17/16 with hc_def
  set c' : ℝ := 3/4 with hc'_def
  set T : ℝ := |w| / 2 with hT_def
  have hx_pos : 0 < x := by linarith
  have hT_pos : 0 < T := by rw [hT_def]; linarith
  have hT4 : 4 ≤ T := by rw [hT_def]; linarith
  have hcc' : c' < c := by norm_num [hc_def, hc'_def]
  let a : ℕ → ℂ := fun n => (n : ℂ) ^ (I * (w : ℂ))
  let B₀ : ℝ := C * (2 * |w|) ^ η
  have hB₀ : 0 ≤ B₀ := by positivity
  -- pointwise zeta bound on the rectangle
  have hzeta : ∀ σ t : ℝ, c' ≤ σ → |t| ≤ T →
      ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I - I * (w : ℂ))‖ ≤ B₀ := by
    intro σ t hσ ht
    have heq : (σ : ℂ) + (t : ℂ) * I - I * (w : ℂ) = (σ : ℂ) + ((t - w : ℝ) : ℂ) * I := by
      push_cast; ring
    rw [heq]
    have h1 : |w| - |t| ≤ |t - w| := by
      have := abs_sub_abs_le_abs_sub w t; rw [abs_sub_comm] at this; linarith
    have h4 : 4 ≤ |t - w| := by rw [hT_def] at ht; linarith
    have h2 : |t - w| + 2 ≤ 2 * |w| := by
      have := abs_sub t w; rw [hT_def] at ht; linarith
    calc ‖riemannZeta ((σ : ℂ) + ((t - w : ℝ) : ℂ) * I)‖ ≤ C * (|t - w| + 2) ^ η := hbd hσ h4
      _ ≤ B₀ := by
        apply mul_le_mul_of_nonneg_left _ hC.le
        exact Real.rpow_le_rpow (by positivity) h2 hη.le
  let F : ℂ → ℂ := fun s => riemannZeta (s - I * (w : ℂ)) * (x : ℂ) ^ s / s
  have hF_diff : DifferentiableOn ℂ F (Set.uIcc c' c ×ℂ Set.uIcc (-T) T) := by
    intro s hs
    have hs_re : c' ≤ s.re := by
      have hmem := hs.1
      rw [Set.uIcc_of_le hcc'.le] at hmem
      exact hmem.1
    have hs_im : |s.im| ≤ T := by
      have hmem := hs.2
      rw [Set.uIcc_of_le (by linarith)] at hmem
      exact abs_le.mpr hmem
    have hs0 : s ≠ 0 := fun h ↦ by
      rw [h] at hs_re; simp [hc'_def] at hs_re; linarith
    have hs1 : s - I * (w : ℂ) ≠ 1 := fun h ↦ by
      have := congrArg Complex.im h
      simp at this
      rw [hT_def] at hs_im
      have hw' : s.im = w := by linarith
      rw [hw'] at hs_im
      linarith
    have hz_at : DifferentiableAt ℂ (fun s => riemannZeta (s - I * (w : ℂ))) s :=
      (differentiableAt_riemannZeta hs1).comp s (differentiableAt_id.sub_const _)
    have hpow_at : DifferentiableAt ℂ (fun u : ℂ ↦ (x : ℂ) ^ u) s :=
      differentiableAt_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hx_pos.ne'))
    exact ((hz_at.mul hpow_at).div differentiableAt_id hs0).differentiableWithinAt
  have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F
    ((c' : ℂ) + (-T : ℂ) * I) ((c : ℂ) + (T : ℂ) * I)
    (by convert hF_diff using 2 <;> simp)
  have hre_z : ((c' : ℂ) + (-T : ℂ) * I).re = c' := by simp
  have him_z : ((c' : ℂ) + (-T : ℂ) * I).im = -T := by simp
  have hre_w : ((c : ℂ) + (T : ℂ) * I).re = c := by simp
  have him_w : ((c : ℂ) + (T : ℂ) * I).im = T := by simp
  rw [hre_z, him_z, hre_w, him_w] at hcauchy
  simp only [smul_eq_mul] at hcauchy
  have hright_eq : I * ∫ t in (-T)..T, F ((c : ℂ) + (t : ℂ) * I) =
      I * ∫ t in (-T)..T, LSeries a ((c : ℂ) + (t : ℂ) * I) * (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) /
        ((c : ℂ) + (t : ℂ) * I) := by
    congr 1
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hre1 : 1 < ((c : ℂ) + (t : ℂ) * I).re := by simp [hc_def]; norm_num
    simp only [F, a]
    rw [LSeries_cpowI_eq w hre1]
  have hcontour_eq : dirichletContourIntegral a x c T =
      (1 / (2 * Real.pi * I)) *
        ((I * ∫ t in (-T)..T, F ((c' : ℂ) + (t : ℂ) * I)) +
          (∫ σ in c'..c, F ((σ : ℂ) + (T : ℂ) * I)) -
          (∫ σ in c'..c, F ((σ : ℂ) + -(T : ℂ) * I))) := by
    rw [← dirichletContourIntegral_eq_div_two_pi_mul_I, ← hright_eq]
    congr 1
    simp only [Complex.ofReal_neg] at hcauchy
    linear_combination hcauchy
  -- left vertical side
  have hleft_bd : ‖∫ t in (-T)..T, F ((c' : ℂ) + (t : ℂ) * I)‖ ≤
      B₀ * x ^ c' * (16 * Real.log (T + 2)) := by
    have hpt : ∀ t ∈ Set.Icc (-T) T, ‖F ((c' : ℂ) + (t : ℂ) * I)‖ ≤
        (8 * B₀ * x ^ c') * (|t| + 2)⁻¹ := by
      intro t ht
      have ht_abs : |t| ≤ T := abs_le.mpr ht
      have hz := hzeta c' t le_rfl ht_abs
      have hcpow : ‖(x : ℂ) ^ ((c' : ℂ) + (t : ℂ) * I)‖ = x ^ c' := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]; simp
      have hden_ge : (|t| + 2) / 8 ≤ ‖(c' : ℂ) + (t : ℂ) * I‖ := by
        have him : |t| ≤ ‖(c' : ℂ) + (t : ℂ) * I‖ := by
          simpa using Complex.abs_im_le_norm ((c' : ℂ) + (t : ℂ) * I)
        have hre : 1 / 2 ≤ ‖(c' : ℂ) + (t : ℂ) * I‖ := by
          have hre0 : 1 / 2 ≤ ((c' : ℂ) + (t : ℂ) * I).re := by simp [hc'_def]; norm_num
          exact hre0.trans (Complex.re_le_norm _)
        linarith
      have hinv_le : ‖(c' : ℂ) + (t : ℂ) * I‖⁻¹ ≤ 8 * (|t| + 2)⁻¹ := by
        have hpos1 : 0 < (|t| + 2) / 8 := by positivity
        have h1 : ‖(c' : ℂ) + (t : ℂ) * I‖⁻¹ ≤ ((|t| + 2) / 8)⁻¹ := inv_anti₀ hpos1 hden_ge
        have h2 : ((|t| + 2) / 8)⁻¹ = 8 * (|t| + 2)⁻¹ := by field_simp
        linarith
      simp only [F]
      rw [norm_div, norm_mul, hcpow, div_eq_mul_inv]
      calc ‖riemannZeta ((c' : ℂ) + (t : ℂ) * I - I * (w : ℂ))‖ * x ^ c' *
            ‖(c' : ℂ) + (t : ℂ) * I‖⁻¹ ≤ B₀ * x ^ c' * (8 * (|t| + 2)⁻¹) := by
              gcongr
        _ = (8 * B₀ * x ^ c') * (|t| + 2)⁻¹ := by ring
    have hF_int : IntervalIntegrable (fun t : ℝ ↦ ‖F ((c' : ℂ) + (t : ℂ) * I)‖) volume (-T) T := by
      refine ContinuousOn.intervalIntegrable ?_
      have hd : ∀ t ∈ Set.uIcc (-T) T, ((c' : ℂ) + (t : ℂ) * I) ∈ Set.uIcc c' c ×ℂ Set.uIcc (-T) T := by
        intro t ht
        refine ⟨?_, ?_⟩
        · simp [Set.uIcc_of_le hcc'.le, hcc'.le]
        · simpa using ht
      have hcl : ContinuousOn (fun t : ℝ ↦ (c' : ℂ) + (t : ℂ) * I) (Set.uIcc (-T) T) :=
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
      exact (hF_diff.continuousOn.comp hcl hd).norm
    have hB_int : IntervalIntegrable (fun t : ℝ ↦ (8 * B₀ * x ^ c') * (|t| + 2)⁻¹) volume (-T) T :=
      ((continuous_abs.add continuous_const).inv₀ fun t ↦ by
        change |t| + 2 ≠ 0
        linarith [abs_nonneg t]).const_mul _ |>.intervalIntegrable _ _
    have hmono := intervalIntegral.integral_mono_on (by linarith : -T ≤ T) hF_int hB_int hpt
    have hint_norm := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
      (f := fun t : ℝ ↦ F ((c' : ℂ) + (t : ℂ) * I)) (by linarith : -T ≤ T)
    rw [intervalIntegral.integral_const_mul] at hmono
    have hI := integral_inv_abs_add_two_le' (by linarith : 1 ≤ T)
    calc ‖∫ t in (-T)..T, F ((c' : ℂ) + (t : ℂ) * I)‖
        ≤ ∫ t in (-T)..T, ‖F ((c' : ℂ) + (t : ℂ) * I)‖ := hint_norm
      _ ≤ (8 * B₀ * x ^ c') * ∫ t in (-T)..T, (|t| + 2)⁻¹ := hmono
      _ ≤ (8 * B₀ * x ^ c') * (2 * Real.log (T + 2)) := by gcongr
      _ = B₀ * x ^ c' * (16 * Real.log (T + 2)) := by ring
  -- horizontal sides
  have hhoriz_bd : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
      ‖∫ σ in c'..c, F ((σ : ℂ) + ((sgn * T : ℝ) : ℂ) * I)‖ ≤ B₀ * x ^ c / T / 2 := by
    intro sgn hsgn
    have hsgn_abs : |sgn * T| = T := by
      rcases hsgn with rfl | rfl <;> simp [abs_of_pos hT_pos]
    have hpt : ∀ σ ∈ Set.uIoc c' c,
        ‖F ((σ : ℂ) + ((sgn * T : ℝ) : ℂ) * I)‖ ≤ B₀ * x ^ c / T := by
      intro σ hσ
      rw [Set.uIoc_of_le hcc'.le] at hσ
      have hz := hzeta σ (sgn * T) hσ.1.le (le_of_eq hsgn_abs)
      have hcpow : ‖(x : ℂ) ^ ((σ : ℂ) + ((sgn * T : ℝ) : ℂ) * I)‖ ≤ x ^ c := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
        have hre : ((σ : ℂ) + ((sgn * T : ℝ) : ℂ) * I).re = σ := by simp
        rw [hre]
        exact Real.rpow_le_rpow_of_exponent_le hx hσ.2
      have hden_ge : T ≤ ‖(σ : ℂ) + ((sgn * T : ℝ) : ℂ) * I‖ := by
        have him : |sgn * T| ≤ ‖(σ : ℂ) + ((sgn * T : ℝ) : ℂ) * I‖ := by
          simpa using Complex.abs_im_le_norm ((σ : ℂ) + ((sgn * T : ℝ) : ℂ) * I)
        simpa [hsgn_abs] using him
      have hinv : ‖(σ : ℂ) + ((sgn * T : ℝ) : ℂ) * I‖⁻¹ ≤ T⁻¹ := inv_anti₀ hT_pos hden_ge
      simp only [F]
      rw [norm_div, norm_mul, div_eq_mul_inv, div_eq_mul_inv]
      gcongr
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := c') (b := c)
      (C := B₀ * x ^ c / T) hpt
    have hlen : |c - c'| = 5 / 16 := by
      rw [hc_def, hc'_def]; norm_num
    rw [hlen] at hnorm
    have hnn : 0 ≤ B₀ * x ^ c / T := by positivity
    linarith
  have htop : ‖∫ σ in c'..c, F ((σ : ℂ) + (T : ℂ) * I)‖ ≤ B₀ * x ^ c / T / 2 := by
    simpa only [one_mul] using hhoriz_bd 1 (Or.inl rfl)
  have hbot : ‖∫ σ in c'..c, F ((σ : ℂ) + -(T : ℂ) * I)‖ ≤ B₀ * x ^ c / T / 2 := by
    simpa only [neg_one_mul, Complex.ofReal_neg] using hhoriz_bd (-1) (Or.inr rfl)
  have hpi_norm : ‖(1 : ℂ) / (2 * Real.pi * I)‖ = 1 / (2 * Real.pi) := by
    rw [norm_div, norm_one, norm_mul, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  have hcomb : ‖(I * ∫ t in (-T)..T, F ((c' : ℂ) + (t : ℂ) * I)) +
        (∫ σ in c'..c, F ((σ : ℂ) + (T : ℂ) * I)) -
        (∫ σ in c'..c, F ((σ : ℂ) + -(T : ℂ) * I))‖ ≤
      B₀ * x ^ c' * (16 * Real.log (T + 2)) + B₀ * x ^ c / T := by
    calc _ ≤ ‖I * ∫ t in (-T)..T, F ((c' : ℂ) + (t : ℂ) * I)‖ +
              ‖∫ σ in c'..c, F ((σ : ℂ) + (T : ℂ) * I)‖ +
              ‖∫ σ in c'..c, F ((σ : ℂ) + -(T : ℂ) * I)‖ :=
            (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ = ‖∫ t in (-T)..T, F ((c' : ℂ) + (t : ℂ) * I)‖ +
            ‖∫ σ in c'..c, F ((σ : ℂ) + (T : ℂ) * I)‖ +
            ‖∫ σ in c'..c, F ((σ : ℂ) + -(T : ℂ) * I)‖ := by
          rw [norm_mul, Complex.norm_I, one_mul]
      _ ≤ _ := by linarith
  have hpi : 1 / (2 * Real.pi) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [Real.pi_gt_three]
  have hRHS_nn : 0 ≤ B₀ * x ^ c' * (16 * Real.log (T + 2)) + B₀ * x ^ c / T := by
    have : 0 ≤ Real.log (T + 2) := Real.log_nonneg (by linarith)
    positivity
  calc ‖dirichletContourIntegral a x c T‖
      = ‖(1 : ℂ) / (2 * Real.pi * I)‖ *
          ‖(I * ∫ t in (-T)..T, F ((c' : ℂ) + (t : ℂ) * I)) +
            (∫ σ in c'..c, F ((σ : ℂ) + (T : ℂ) * I)) -
            (∫ σ in c'..c, F ((σ : ℂ) + -(T : ℂ) * I))‖ := by
        rw [hcontour_eq, norm_mul]
    _ ≤ 1 * (B₀ * x ^ c' * (16 * Real.log (T + 2)) + B₀ * x ^ c / T) := by
        rw [hpi_norm]; exact mul_le_mul hpi hcomb (norm_nonneg _) zero_le_one
    _ = _ := by simp only [B₀]; ring


theorem sum_range_inv_le (n : ℕ) : ∑ i ∈ Finset.range n, (1:ℝ)/(i+1) ≤ 1 + Real.log n := by
  have h := harmonic_le_one_add_log n
  rw [harmonic] at h
  push_cast at h
  simpa [one_div] using h

theorem harm_bound (K : ℕ) :
    ∑ n ∈ Finset.Icc 1 (2 * K + 1), 1 / |((K : ℝ) + 1 / 2) - n| ≤ 4 * (1 + Real.log (K + 1)) := by
  set f : ℕ → ℝ := fun n => 1 / |((K : ℝ) + 1 / 2) - n| with hf
  have hIcc : ∑ n ∈ Finset.Icc 1 (2 * K + 1), f n = ∑ i ∈ Finset.range (K + (K + 1)), f (1 + i) := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
      show 2 * K + 1 + 1 - 1 = K + (K + 1) by omega]
  rw [hIcc, Finset.sum_range_add]
  have hA : ∑ i ∈ Finset.range K, f (1 + i) ≤ 2 * (1 + Real.log (K + 1)) := by
    rw [← Finset.sum_range_reflect]
    calc ∑ j ∈ Finset.range K, f (1 + (K - 1 - j)) ≤ ∑ j ∈ Finset.range K, 2 * ((1:ℝ) / (j + 1)) := by
          apply Finset.sum_le_sum
          intro j hj
          have hjK := Finset.mem_range.mp hj
          have hcast : ((1 + (K - 1 - j) : ℕ) : ℝ) = (K : ℝ) - j := by
            rw [Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
          simp only [hf, hcast]
          have : |(K : ℝ) + 1 / 2 - (K - j)| = j + 1 / 2 := by
            rw [show (K : ℝ) + 1 / 2 - (K - j) = j + 1 / 2 by ring]; exact abs_of_pos (by positivity)
          rw [this]
          rw [div_le_iff₀ (by positivity)]
          field_simp
          nlinarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]
      _ = 2 * ∑ j ∈ Finset.range K, (1:ℝ) / (j + 1) := by rw [Finset.mul_sum]
      _ ≤ 2 * (1 + Real.log K) := by gcongr; exact sum_range_inv_le K
      _ ≤ 2 * (1 + Real.log (K + 1)) := by
          have : Real.log K ≤ Real.log (K + 1) := by
            rcases Nat.eq_zero_or_pos K with hK | hK
            · subst hK; simp
            · exact Real.log_le_log (by exact_mod_cast hK) (by linarith)
          linarith
  have hB : ∑ i ∈ Finset.range (K + 1), f (1 + (K + i)) ≤ 2 * (1 + Real.log (K + 1)) := by
    calc ∑ i ∈ Finset.range (K + 1), f (1 + (K + i)) ≤ ∑ i ∈ Finset.range (K + 1), 2 * ((1:ℝ) / (i + 1)) := by
          apply Finset.sum_le_sum
          intro i _
          simp only [hf]
          have : |(K : ℝ) + 1 / 2 - ((1 + (K + i) : ℕ) : ℝ)| = i + 1 / 2 := by
            push_cast
            rw [show (K : ℝ) + 1 / 2 - (1 + (K + i)) = -(i + 1 / 2) by ring, abs_neg]
            exact abs_of_pos (by positivity)
          rw [this, div_le_iff₀ (by positivity)]
          field_simp
          nlinarith [(Nat.cast_nonneg i : (0:ℝ) ≤ i)]
      _ = 2 * ∑ i ∈ Finset.range (K + 1), (1:ℝ) / (i + 1) := by rw [Finset.mul_sum]
      _ ≤ 2 * (1 + Real.log ((K + 1 : ℕ) : ℝ)) := by gcongr; exact sum_range_inv_le (K + 1)
      _ = 2 * (1 + Real.log (K + 1)) := by push_cast; ring
  linarith

/-- Perron at the half-integer `K + 1/2`, with the sharp near-band estimate. -/
theorem perron_K (K : ℕ) (w : ℝ) (hw : 8 ≤ |w|) :
    ‖∑ n ∈ Finset.Icc 1 K, (n : ℂ) ^ (I * (w : ℂ))‖ ≤
      ‖dirichletContourIntegral (fun n : ℕ => (n : ℂ) ^ (I * (w : ℂ))) ((K : ℝ) + 1/2) (17/16) (|w| / 2)‖ +
      (((K : ℝ) + 1/2) ^ (17/16 : ℝ) / (Real.pi * (|w| / 2) * Real.log 2)) *
          ∑' n : ℕ, ‖LSeries.term (1 : ℕ → ℂ) ((17/16 : ℝ) : ℂ) n‖ +
      (2 ^ (17/16 : ℝ) * (2 * ((K : ℝ) + 1/2)) / (Real.pi * (|w| / 2))) * (4 * (1 + Real.log (K + 1))) := by
  set a : ℕ → ℂ := fun n => (n : ℂ) ^ (I * (w : ℂ)) with ha_def
  set x : ℝ := (K : ℝ) + 1/2 with hx_def
  set c : ℝ := 17/16 with hc_def
  set T : ℝ := |w| / 2 with hT_def
  have hx : 0 < x := by positivity
  have hT : 0 < T := by rw [hT_def]; linarith
  have hnorm_a : ∀ n : ℕ, n ≠ 0 → ‖a n‖ = 1 := by
    intro n hn
    simp only [ha_def]
    rw [Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]; simp
  have hnorm_a_le : ∀ n : ℕ, ‖a n‖ ≤ 1 := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [ha_def]
      have : Complex.I * (w : ℂ) ≠ 0 := by
        intro h; have := congrArg Complex.im h; simp at this; rw [this] at hw; norm_num at hw
      simp [Complex.zero_cpow this]
    · exact (hnorm_a n hn.ne').le
  have hsumm : LSeriesSummable a (c : ℂ) := by
    apply LSeriesSummable_of_le_const_mul_rpow (x := 1) (by simp [hc_def]; norm_num)
    refine ⟨1, fun n hn => ?_⟩
    simp [hnorm_a n hn]
  have hP := perron_truncated_explicit hx (by norm_num [hc_def] : (0:ℝ) < c) hT hsumm
  have hfloor : ⌊x⌋₊ = K := by
    rw [hx_def, Nat.floor_eq_iff (by positivity)]; constructor <;> linarith
  have hfloor2 : ⌊2 * x⌋₊ = 2 * K + 1 := by
    have : 2 * x = ((2 * K + 1 : ℕ) : ℝ) := by rw [hx_def]; push_cast; ring
    rw [this, Nat.floor_natCast]
  rw [hfloor, hfloor2] at hP
  have hhit : ∑ n ∈ Finset.Icc 1 (2 * K + 1), (if (n : ℝ) = x then ‖a n‖ * (1 / 2 + c / (Real.pi * T)) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro n _
    rw [if_neg]
    intro h
    have h2 : (2 * n : ℝ) = 2 * K + 1 := by rw [h, hx_def]; ring
    have h3 : (2 * n : ℕ) = 2 * K + 1 := by exact_mod_cast h2
    omega
  have hser : ∑' n : ℕ, ‖LSeries.term a (c : ℂ) n‖ = ∑' n : ℕ, ‖LSeries.term (1 : ℕ → ℂ) (c : ℂ) n‖ := by
    congr 1; funext n
    rw [LSeries.norm_term_eq, LSeries.norm_term_eq]
    split_ifs with hn
    · rfl
    · rw [hnorm_a n hn]; simp
  have hnear : ∑ n ∈ Finset.Icc 1 (2 * K + 1),
      (if x / 2 ≤ n ∧ (n : ℝ) ≠ x then ‖a n‖ * (2 ^ c * (2 * x) / (Real.pi * T * |x - n|)) else 0) ≤
      (2 ^ c * (2 * x) / (Real.pi * T)) * (4 * (1 + Real.log (K + 1))) := by
    calc _ ≤ ∑ n ∈ Finset.Icc 1 (2 * K + 1), (2 ^ c * (2 * x) / (Real.pi * T)) * (1 / |x - n|) := by
          apply Finset.sum_le_sum
          intro n _
          split_ifs with h
          · have hpos : 0 < |x - n| := abs_pos.mpr (sub_ne_zero.mpr h.2.symm)
            calc ‖a n‖ * (2 ^ c * (2 * x) / (Real.pi * T * |x - n|)) ≤ 1 * (2 ^ c * (2 * x) / (Real.pi * T * |x - n|)) := by
                  gcongr; exact hnorm_a_le n
              _ = _ := by field_simp
          · have hpos : 0 ≤ (1 / |x - n|) := by positivity
            positivity
      _ = (2 ^ c * (2 * x) / (Real.pi * T)) * ∑ n ∈ Finset.Icc 1 (2 * K + 1), 1 / |x - n| := by
          rw [Finset.mul_sum]
      _ ≤ _ := by gcongr; exact harm_bound K
  rw [hhit, add_zero, hser] at hP
  calc ‖∑ n ∈ Finset.Icc 1 K, a n‖
      ≤ ‖dirichletContourIntegral a x c T‖ + ‖dirichletContourIntegral a x c T - ∑ n ∈ Finset.Icc 1 K, a n‖ := by
        have := norm_sub_le (dirichletContourIntegral a x c T)
          (dirichletContourIntegral a x c T - ∑ n ∈ Finset.Icc 1 K, a n)
        simpa using this
    _ ≤ _ := by linarith


theorem hRH_lem44 : RiemannHypothesisProp := riemannHypothesisProp_iff_mathlib.mpr riemannHypothesis

set_option maxHeartbeats 1600000 in
/-- Per-endpoint bound, all in powers of `M`. -/
theorem S_bound {δ C Cser : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1/2) (hC : 0 < C) (hCser : 0 ≤ Cser)
    (hbd : ∀ ⦃σ t : ℝ⦄, (3/4 : ℝ) ≤ σ → 4 ≤ |t| →
      ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C * (|t| + 2) ^ (δ / 32))
    (hCser_def : ∑' n : ℕ, ‖LSeries.term (1 : ℕ → ℂ) ((17/16 : ℝ) : ℂ) n‖ = Cser)
    {X M w : ℝ} (hX : 1 ≤ X) (hXM : X ^ δ ≤ M) (hM : 16 ≤ M) (hwM : M ≤ |w|) (hwX : |w| ≤ 5 * X ^ 2)
    (K : ℕ) (hK1 : M - 1 ≤ (K : ℝ)) (hK2 : (K : ℝ) ≤ 2 * M) :
    ‖∑ n ∈ Finset.Icc 1 K, (n : ℂ) ^ (I * (w : ℂ))‖ ≤
      (153600 * C / δ + 180 * C + 9 * Cser + 4704) * M ^ (7/8 : ℝ) := by
  set η : ℝ := δ / 32 with hη_def
  have hη : 0 < η := by positivity
  have hη1 : η ≤ 1 := by rw [hη_def]; linarith
  have hM0 : 0 < M := by linarith
  have hM1 : 1 ≤ M := by linarith
  have hw8 : 8 ≤ |w| := by linarith
  set x : ℝ := (K : ℝ) + 1/2 with hx_def
  have hx1 : 1 ≤ x := by rw [hx_def]; linarith
  have hx3 : x ≤ 3 * M := by rw [hx_def]; linarith
  have hP := perron_K K w hw8
  have hCt := contour_bound hC hη hbd hw8 hx1
  rw [hCser_def] at hP
  -- basic power facts
  have hM16 : M ^ (1/16 : ℝ) ≤ M ^ (7/8 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
  have hM16' : 1 ≤ M ^ (1/16 : ℝ) := Real.one_le_rpow hM1 (by norm_num)
  have hpow10 : (10 * X ^ 2) ^ η ≤ 10 * M ^ (1/16 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) (by positivity)]
    have h1 : (10 : ℝ) ^ η ≤ 10 := by
      calc (10:ℝ) ^ η ≤ 10 ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hη1
        _ = 10 := Real.rpow_one 10
    have h2 : (X ^ 2) ^ η ≤ M ^ (1/16 : ℝ) := by
      have he : (X ^ 2) ^ η = (X ^ δ) ^ (1/16 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), ← Real.rpow_mul (by linarith)]
        congr 1; rw [hη_def]; push_cast; ring
      rw [he]
      exact Real.rpow_le_rpow (by positivity) hXM (by norm_num)
    exact mul_le_mul h1 h2 (by positivity) (by norm_num)
  have hB0 : (2 * |w|) ^ η ≤ 10 * M ^ (1/16 : ℝ) :=
    (Real.rpow_le_rpow (by positivity) (by nlinarith) hη.le).trans hpow10
  have hlog : Real.log (|w| / 2 + 2) ≤ (320 / δ) * M ^ (1/16 : ℝ) := by
    have h1 : Real.log (|w| / 2 + 2) ≤ Real.log (10 * X ^ 2) :=
      Real.log_le_log (by positivity) (by nlinarith)
    have h2 := Real.log_le_rpow_div (x := 10 * X ^ 2) (by positivity) hη
    calc Real.log (|w| / 2 + 2) ≤ (10 * X ^ 2) ^ η / η := h1.trans h2
      _ ≤ (10 * M ^ (1/16 : ℝ)) / η := by gcongr
      _ = (320 / δ) * M ^ (1/16 : ℝ) := by rw [hη_def]; field_simp; ring
  have hx34 : x ^ (3/4 : ℝ) ≤ 3 * M ^ (3/4 : ℝ) := by
    calc x ^ (3/4 : ℝ) ≤ (3 * M) ^ (3/4 : ℝ) := Real.rpow_le_rpow (by linarith) hx3 (by norm_num)
      _ = 3 ^ (3/4 : ℝ) * M ^ (3/4 : ℝ) := Real.mul_rpow (by norm_num) hM0.le
      _ ≤ 3 * M ^ (3/4 : ℝ) := by
          gcongr
          calc (3:ℝ) ^ (3/4 : ℝ) ≤ 3 ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 3 := Real.rpow_one 3
  have hx1716 : x ^ (17/16 : ℝ) ≤ 9 * M ^ (17/16 : ℝ) := by
    calc x ^ (17/16 : ℝ) ≤ (3 * M) ^ (17/16 : ℝ) := Real.rpow_le_rpow (by linarith) hx3 (by norm_num)
      _ = 3 ^ (17/16 : ℝ) * M ^ (17/16 : ℝ) := Real.mul_rpow (by norm_num) hM0.le
      _ ≤ 9 * M ^ (17/16 : ℝ) := by
          gcongr
          calc (3:ℝ) ^ (17/16 : ℝ) ≤ 3 ^ (2:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 9 := by norm_num
  have hMsplit : M ^ (17/16 : ℝ) = M * M ^ (1/16 : ℝ) := by
    rw [show (17/16 : ℝ) = 1 + 1/16 by norm_num, Real.rpow_add hM0, Real.rpow_one]
  have hM78 : M ^ (1/16 : ℝ) * M ^ (3/4 : ℝ) * M ^ (1/16 : ℝ) = M ^ (7/8 : ℝ) := by
    rw [← Real.rpow_add hM0, ← Real.rpow_add hM0]; norm_num
  have hwinv : 1 / (|w| / 2) ≤ 2 / M := by
    rw [div_le_div_iff₀ (by linarith) hM0]; linarith
  -- Term 1 + 2 (contour)
  have hT1 : C * (2 * |w|) ^ η * (16 * x ^ (3/4 : ℝ) * Real.log (|w| / 2 + 2) + x ^ (17/16 : ℝ) / (|w| / 2)) ≤
      (153600 * C / δ + 180 * C) * M ^ (7/8 : ℝ) := by
    have hlog0 : 0 ≤ Real.log (|w| / 2 + 2) := Real.log_nonneg (by linarith)
    have hA : 16 * x ^ (3/4 : ℝ) * Real.log (|w| / 2 + 2) ≤ 16 * (3 * M ^ (3/4 : ℝ)) * ((320 / δ) * M ^ (1/16 : ℝ)) := by
      gcongr
    have hB : x ^ (17/16 : ℝ) / (|w| / 2) ≤ 9 * M ^ (17/16 : ℝ) * (2 / M) := by
      rw [div_eq_mul_one_div]; gcongr
    have hB' : 9 * M ^ (17/16 : ℝ) * (2 / M) = 18 * M ^ (1/16 : ℝ) := by
      rw [hMsplit]; field_simp; ring
    calc C * (2 * |w|) ^ η * (16 * x ^ (3/4 : ℝ) * Real.log (|w| / 2 + 2) + x ^ (17/16 : ℝ) / (|w| / 2))
        ≤ C * (10 * M ^ (1/16 : ℝ)) * (16 * (3 * M ^ (3/4 : ℝ)) * ((320 / δ) * M ^ (1/16 : ℝ)) + 18 * M ^ (1/16 : ℝ)) := by
          gcongr
          · rw [← hB']; exact hB
      _ = (153600 * C / δ) * (M ^ (1/16 : ℝ) * M ^ (3/4 : ℝ) * M ^ (1/16 : ℝ)) + 180 * C * (M ^ (1/16 : ℝ) * M ^ (1/16 : ℝ)) := by
          field_simp; ring
      _ ≤ (153600 * C / δ) * M ^ (7/8 : ℝ) + 180 * C * M ^ (7/8 : ℝ) := by
          rw [hM78]
          gcongr
          rw [← Real.rpow_add hM0]
          exact Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
      _ = _ := by ring
  -- Term 3
  have hpl : 2 ≤ Real.pi * Real.log 2 := by
    have := Real.log_two_gt_d9
    nlinarith [Real.pi_gt_three]
  have hw2 : M / 2 ≤ |w| / 2 := by linarith
  have hD : M ≤ Real.pi * (|w| / 2) * Real.log 2 := by
    calc M = 2 * (M / 2) := by ring
      _ ≤ (Real.pi * Real.log 2) * (|w| / 2) := mul_le_mul hpl hw2 (by positivity) (by positivity)
      _ = Real.pi * (|w| / 2) * Real.log 2 := by ring
  have hDpos : 0 < Real.pi * (|w| / 2) * Real.log 2 := lt_of_lt_of_le hM0 hD
  have hM16n : 0 ≤ M ^ (1/16 : ℝ) := by positivity
  have h3a : x ^ (17/16 : ℝ) / (Real.pi * (|w| / 2) * Real.log 2) ≤ 9 * M ^ (1/16 : ℝ) := by
    rw [div_le_iff₀ hDpos]
    calc x ^ (17/16 : ℝ) ≤ 9 * M ^ (17/16 : ℝ) := hx1716
      _ = 9 * M ^ (1/16 : ℝ) * M := by rw [hMsplit]; ring
      _ ≤ 9 * M ^ (1/16 : ℝ) * (Real.pi * (|w| / 2) * Real.log 2) :=
          mul_le_mul_of_nonneg_left hD (by positivity)
  have hT3 : x ^ (17/16 : ℝ) / (Real.pi * (|w| / 2) * Real.log 2) * Cser ≤ 9 * Cser * M ^ (7/8 : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right h3a hCser
    have h2 : 9 * M ^ (1/16 : ℝ) * Cser ≤ 9 * M ^ (7/8 : ℝ) * Cser :=
      mul_le_mul_of_nonneg_right (by linarith) hCser
    linarith
  -- Term 4
  have h2c : (2:ℝ) ^ (17/16 : ℝ) ≤ 4 := by
    calc (2:ℝ) ^ (17/16 : ℝ) ≤ 2 ^ (2:ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 4 := by norm_num
  have hden : M ≤ Real.pi * (|w| / 2) := by
    have h3 := mul_nonneg (sub_nonneg.mpr Real.pi_gt_three.le) (by positivity : (0:ℝ) ≤ |w| / 2)
    nlinarith
  have hdenpos : 0 < Real.pi * (|w| / 2) := lt_of_lt_of_le hM0 hden
  have hx0 : 0 ≤ x := by linarith
  have hfac : 2 ^ (17/16 : ℝ) * (2 * x) / (Real.pi * (|w| / 2)) ≤ 24 := by
    rw [div_le_iff₀ hdenpos]
    have h5 : 2 ^ (17/16 : ℝ) * (2 * x) ≤ 4 * (2 * x) :=
      mul_le_mul_of_nonneg_right h2c (by linarith)
    nlinarith
  have hfac0 : 0 ≤ 2 ^ (17/16 : ℝ) * (2 * x) / (Real.pi * (|w| / 2)) := by positivity
  have hK0 : (0:ℝ) ≤ K := Nat.cast_nonneg K
  have hlogK : Real.log ((K : ℝ) + 1) ≤ 48 * M ^ (1/16 : ℝ) := by
    have h1 : Real.log ((K : ℝ) + 1) ≤ ((K : ℝ) + 1) ^ (1/16 : ℝ) / (1/16) :=
      Real.log_le_rpow_div (by positivity) (by norm_num)
    have h2 : ((K : ℝ) + 1) ^ (1/16 : ℝ) ≤ (3 * M) ^ (1/16 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
    have h3 : (3 * M) ^ (1/16 : ℝ) ≤ 3 * M ^ (1/16 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) hM0.le]
      have h33 : (3:ℝ) ^ (1/16 : ℝ) ≤ 3 := by
        calc (3:ℝ) ^ (1/16 : ℝ) ≤ 3 ^ (1:ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 3 := Real.rpow_one 3
      exact mul_le_mul_of_nonneg_right h33 hM16n
    have h4 : ((K : ℝ) + 1) ^ (1/16 : ℝ) / (1/16) = 16 * ((K : ℝ) + 1) ^ (1/16 : ℝ) := by ring
    rw [h4] at h1
    linarith
  have hlog0 : 0 ≤ Real.log ((K : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hT4 : 2 ^ (17/16 : ℝ) * (2 * x) / (Real.pi * (|w| / 2)) * (4 * (1 + Real.log (K + 1))) ≤
      4704 * M ^ (7/8 : ℝ) := by
    have h1 : 2 ^ (17/16 : ℝ) * (2 * x) / (Real.pi * (|w| / 2)) * (4 * (1 + Real.log (K + 1))) ≤
        24 * (4 * (1 + 48 * M ^ (1/16 : ℝ))) :=
      mul_le_mul hfac (by linarith) (by linarith) (by norm_num)
    linarith
  have hfin := hCt.trans hT1
  linarith [hP, hfin, hT3, hT4]


theorem sum_Ioc_eq_sub (f : ℕ → ℂ) {a b : ℕ} (hab : a ≤ b) :
    ∑ n ∈ Finset.Ioc a b, f n = ∑ n ∈ Finset.Icc 1 b, f n - ∑ n ∈ Finset.Icc 1 a, f n := by
  have e : ∀ K : ℕ, Finset.Icc 1 K = Finset.Ioc 0 K := by
    intro K
    ext n
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [e, e, ← Finset.sum_Ioc_consecutive f (Nat.zero_le a) hab]
  ring

theorem part_ii : ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 → ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
    ∀ M : ℝ, x ^ δ ≤ M → M ≤ x → ∀ u v : ℝ, M ≤ u → u ≤ v → v ≤ 2 * M → ∀ w : ℝ, M ≤ |w| →
      |w| ≤ 5 * x ^ 2 →
      ‖∑ n ∈ Finset.Ioc (Nat.floor u) (Nat.floor v), (n : ℂ) ^ (Complex.I * (w : ℂ))‖ ≤
        M ^ (1 - δ ^ 2 / 600) := by
  intro δ hδ hδ2
  obtain ⟨C, hC, hbd0⟩ := riemannZeta_and_inv_bounds_of_riemannHypothesisProp hRH_lem44
    (σ₀ := 3 / 4) (ε := δ / 32) (by norm_num) (by positivity)
  have hbd : ∀ ⦃σ t : ℝ⦄, (3 / 4 : ℝ) ≤ σ → 4 ≤ |t| →
      ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C * (|t| + 2) ^ (δ / 32) :=
    fun σ t hσ ht => (hbd0 hσ ht).1
  obtain ⟨Cser, hCser_def⟩ : ∃ Cser : ℝ,
      ∑' n : ℕ, ‖LSeries.term (1 : ℕ → ℂ) ((17 / 16 : ℝ) : ℂ) n‖ = Cser := ⟨_, rfl⟩
  have hCser : 0 ≤ Cser := by
    rw [← hCser_def]
    exact tsum_nonneg (fun _ => norm_nonneg _)
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = 153600 * C / δ + 180 * C + 9 * Cser + 4704 := ⟨_, rfl⟩
  have hA : 0 < A := by
    rw [hAdef]
    positivity
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = max 16 ((2 * A) ^ (16 : ℕ)) := ⟨_, rfl⟩
  have hB16 : 16 ≤ B := by
    rw [hBdef]
    exact le_max_left _ _
  have hBA : (2 * A) ^ (16 : ℕ) ≤ B := by
    rw [hBdef]
    exact le_max_right _ _
  have hB0 : 0 < B := by linarith
  refine ⟨max 3 (B ^ (1 / δ)), le_max_left _ _, ?_⟩
  intro x hx M hxM hMx u v hMu huv hv w hwM hwx
  have hx3 : 3 ≤ x := (le_max_left _ _).trans hx
  have hxB : B ^ (1 / δ) ≤ x := (le_max_right _ _).trans hx
  have hBM : B ≤ M := by
    have h1 : (B ^ (1 / δ)) ^ δ ≤ x ^ δ :=
      Real.rpow_le_rpow (Real.rpow_nonneg hB0.le _) hxB hδ.le
    have h2 : (B ^ (1 / δ)) ^ δ = B := by
      rw [← Real.rpow_mul hB0.le, one_div, inv_mul_cancel₀ hδ.ne', Real.rpow_one]
    rw [h2] at h1
    exact h1.trans hxM
  have hM16 : 16 ≤ M := hB16.trans hBM
  have hM0 : 0 < M := by linarith
  have hM1 : 1 ≤ M := by linarith
  have hu0 : 0 ≤ u := by linarith
  have hv0 : 0 ≤ v := by linarith
  have hab : Nat.floor u ≤ Nat.floor v := Nat.floor_le_floor huv
  have hKu1 : M - 1 ≤ ((Nat.floor u : ℕ) : ℝ) := by
    have := Nat.lt_floor_add_one u
    linarith
  have hKu2 : ((Nat.floor u : ℕ) : ℝ) ≤ 2 * M := by
    have := Nat.floor_le hu0
    linarith
  have hKv1 : M - 1 ≤ ((Nat.floor v : ℕ) : ℝ) := by
    have := Nat.lt_floor_add_one v
    linarith
  have hKv2 : ((Nat.floor v : ℕ) : ℝ) ≤ 2 * M := by
    have := Nat.floor_le hv0
    linarith
  have hSu := S_bound hδ hδ2 hC hCser hbd hCser_def (by linarith : (1 : ℝ) ≤ x) hxM hM16 hwM hwx
    (Nat.floor u) hKu1 hKu2
  have hSv := S_bound hδ hδ2 hC hCser hbd hCser_def (by linarith : (1 : ℝ) ≤ x) hxM hM16 hwM hwx
    (Nat.floor v) hKv1 hKv2
  rw [← hAdef] at hSu hSv
  rw [sum_Ioc_eq_sub _ hab]
  have h78 : 0 ≤ M ^ (7 / 8 : ℝ) := Real.rpow_nonneg hM0.le _
  have h2A : 2 * A ≤ M ^ (1 / 16 : ℝ) := by
    have h1 : ((2 * A) ^ (16 : ℕ)) ^ (1 / 16 : ℝ) ≤ M ^ (1 / 16 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (hBA.trans hBM) (by norm_num)
    have h2 : ((2 * A) ^ (16 : ℕ)) ^ (1 / 16 : ℝ) = 2 * A := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [h2] at h1
    exact h1
  have hexp : M ^ (1 / 16 : ℝ) * M ^ (7 / 8 : ℝ) ≤ M ^ (1 - δ ^ 2 / 600) := by
    rw [← Real.rpow_add hM0]
    apply Real.rpow_le_rpow_of_exponent_le hM1
    have : δ ^ 2 ≤ 1 / 4 := by nlinarith
    linarith
  calc ‖∑ n ∈ Finset.Icc 1 (Nat.floor v), (n : ℂ) ^ (Complex.I * (w : ℂ)) -
        ∑ n ∈ Finset.Icc 1 (Nat.floor u), (n : ℂ) ^ (Complex.I * (w : ℂ))‖
      ≤ ‖∑ n ∈ Finset.Icc 1 (Nat.floor v), (n : ℂ) ^ (Complex.I * (w : ℂ))‖ +
        ‖∑ n ∈ Finset.Icc 1 (Nat.floor u), (n : ℂ) ^ (Complex.I * (w : ℂ))‖ := norm_sub_le _ _
    _ ≤ A * M ^ (7 / 8 : ℝ) + A * M ^ (7 / 8 : ℝ) := add_le_add hSv hSu
    _ = (2 * A) * M ^ (7 / 8 : ℝ) := by ring
    _ ≤ M ^ (1 / 16 : ℝ) * M ^ (7 / 8 : ℝ) := mul_le_mul_of_nonneg_right h2A h78
    _ ≤ M ^ (1 - δ ^ 2 / 600) := hexp

end Lem44Test

end Lem44Sec

namespace Lem45
open MeasureTheory

/-- Abstract Schur test in dual form: a bound for the row integrals of the kernel
`K t t' = ∑ n, e n t * conj (e n t')` gives the large sieve bound for `∑ n, b n * e n t`. -/
theorem schur_dual {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (I : Finset ℕ) (e : ℕ → α → ℂ) (he : ∀ n, Measurable (e n)) (he1 : ∀ n t, ‖e n t‖ ≤ 1)
    (A : ℝ) (hA : 0 ≤ A)
    (hrow : ∀ᵐ t ∂μ, ∫ t', ‖∑ n ∈ I, e n t * (starRingEnd ℂ) (e n t')‖ ∂μ ≤ A)
    (b : ℕ → ℂ) :
    ∫ t, ‖∑ n ∈ I, b n * e n t‖ ^ 2 ∂μ ≤ A * ∑ n ∈ I, ‖b n‖ ^ 2 := by
  classical
  obtain ⟨F, hF⟩ : ∃ F : α → ℂ, ∀ t, F t = ∑ n ∈ I, b n * e n t := ⟨_, fun _ => rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : α → α → ℂ, ∀ t t', K t t' = ∑ n ∈ I, e n t * (starRingEnd ℂ) (e n t') :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = ∑ n ∈ I, ‖b n‖ := ⟨_, rfl⟩
  simp_rw [← hF]
  simp_rw [← hK] at hrow
  have hFm : Measurable F := by
    have : F = fun t => ∑ n ∈ I, b n * e n t := funext hF
    rw [this]; fun_prop
  have hKm : Measurable (fun z : α × α => K z.1 z.2) := by
    have : (fun z : α × α => K z.1 z.2) = fun z : α × α => ∑ n ∈ I, e n z.1 * (starRingEnd ℂ) (e n z.2) :=
      funext fun z => hK z.1 z.2
    rw [this]; fun_prop
  have hB0 : 0 ≤ B := hB ▸ Finset.sum_nonneg fun n _ => norm_nonneg _
  have hFb : ∀ t, ‖F t‖ ≤ B := fun t => by
    rw [hF, hB]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
    rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (he1 n t)
  have hKb : ∀ t t', ‖K t t'‖ ≤ I.card := fun t t' => by
    rw [hK]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ n ∈ I, ‖e n t * (starRingEnd ℂ) (e n t')‖ ≤ ∑ n ∈ I, (1 : ℝ) :=
          Finset.sum_le_sum fun n _ => by
            rw [norm_mul, RCLike.norm_conj]
            calc ‖e n t‖ * ‖e n t'‖ ≤ 1 * 1 := mul_le_mul (he1 n t) (he1 n t') (norm_nonneg _) zero_le_one
              _ = 1 := mul_one 1
      _ = I.card := by simp
  have hKsymm : ∀ t t', ‖K t' t‖ = ‖K t t'‖ := fun t t' => by
    have : K t' t = (starRingEnd ℂ) (K t t') := by
      rw [hK, hK, map_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [map_mul, Complex.conj_conj, mul_comm]
    rw [this, RCLike.norm_conj]
  obtain ⟨J, hJ⟩ : ∃ J : ℝ, J = ∫ t, ‖F t‖ ^ 2 ∂μ := ⟨_, rfl⟩
  rw [← hJ]
  have hJ0 : 0 ≤ J := hJ ▸ integral_nonneg fun t => sq_nonneg _
  have hFsq : Integrable (fun t => ‖F t‖ ^ 2) μ :=
    Integrable.of_bound (by fun_prop) (B ^ 2) (ae_of_all _ fun t => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hFb t) 2)
  have hgi : ∀ n, Integrable (fun t => (starRingEnd ℂ) (F t) * e n t) μ := fun n =>
    Integrable.of_bound (by fun_prop) B (ae_of_all _ fun t => by
      rw [norm_mul, RCLike.norm_conj]
      calc ‖F t‖ * ‖e n t‖ ≤ B * 1 := mul_le_mul (hFb t) (he1 n t) (norm_nonneg _) hB0
        _ = B := mul_one B)
  have hgi' : ∀ n, Integrable (fun t => (starRingEnd ℂ) ((starRingEnd ℂ) (F t) * e n t)) μ := fun n =>
    Integrable.of_bound (by fun_prop) B (ae_of_all _ fun t => by
      rw [RCLike.norm_conj, norm_mul, RCLike.norm_conj]
      calc ‖F t‖ * ‖e n t‖ ≤ B * 1 := mul_le_mul (hFb t) (he1 n t) (norm_nonneg _) hB0
        _ = B := mul_one B)
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℂ, ∀ n, c n = ∫ t, (starRingEnd ℂ) (F t) * e n t ∂μ := ⟨_, fun _ => rfl⟩
  -- D1
  have hD1 : (J : ℂ) = ∑ n ∈ I, b n * c n := by
    have h1 : ∀ n ∈ I, b n * c n = ∫ t, b n * ((starRingEnd ℂ) (F t) * e n t) ∂μ := fun n _ => by
      rw [integral_const_mul, hc]
    rw [Finset.sum_congr rfl h1, ← integral_finsetSum _ (fun n _ => (hgi n).const_mul (b n)), hJ,
      ← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    show ((‖F t‖ ^ 2 : ℝ) : ℂ) = ∑ n ∈ I, b n * ((starRingEnd ℂ) (F t) * e n t)
    rw [Complex.ofReal_pow, ← Complex.conj_mul']
    rw [show (starRingEnd ℂ) (F t) * F t = (starRingEnd ℂ) (F t) * ∑ n ∈ I, b n * e n t from by
      rw [← hF t], Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ => by ring
  -- D2
  have hD2 : ∑ n ∈ I, ‖c n‖ ^ 2 ≤ A * J := by
    have h1 : ((∑ n ∈ I, ‖c n‖ ^ 2 : ℝ) : ℂ) =
        ∫ z : α × α, (starRingEnd ℂ) (F z.1) * F z.2 * K z.1 z.2 ∂(μ.prod μ) := by
      have h2 : ∀ n ∈ I, ((‖c n‖ ^ 2 : ℝ) : ℂ) =
          ∫ z : α × α, ((starRingEnd ℂ) (F z.1) * e n z.1) *
            (starRingEnd ℂ) ((starRingEnd ℂ) (F z.2) * e n z.2) ∂(μ.prod μ) := fun n _ => by
        rw [integral_prod_mul (fun t => (starRingEnd ℂ) (F t) * e n t)
          (fun t => (starRingEnd ℂ) ((starRingEnd ℂ) (F t) * e n t)), integral_conj, ← hc,
          Complex.ofReal_pow, ← Complex.mul_conj']
      rw [Complex.ofReal_sum, Finset.sum_congr rfl h2,
        ← integral_finsetSum _ (fun n _ => Integrable.mul_prod (hgi n) (hgi' n))]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      show ∑ n ∈ I, ((starRingEnd ℂ) (F z.1) * e n z.1) *
            (starRingEnd ℂ) ((starRingEnd ℂ) (F z.2) * e n z.2) =
          (starRingEnd ℂ) (F z.1) * F z.2 * K z.1 z.2
      rw [hK, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [map_mul, Complex.conj_conj]; ring
    obtain ⟨Φ, hΦ⟩ : ∃ Φ : α × α → ℝ, ∀ z, Φ z = ‖F z.1‖ ^ 2 * ‖K z.1 z.2‖ := ⟨_, fun _ => rfl⟩
    have hΦm : Measurable Φ := by
      have : Φ = fun z : α × α => ‖F z.1‖ ^ 2 * ‖K z.1 z.2‖ := funext hΦ
      rw [this]; fun_prop
    have hΦi : Integrable Φ (μ.prod μ) :=
      Integrable.of_bound hΦm.aestronglyMeasurable (B ^ 2 * I.card) (ae_of_all _ fun z => by
        rw [hΦ, Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (norm_nonneg _))]
        exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hFb _) 2) (hKb _ _) (norm_nonneg _)
          (sq_nonneg _))
    have hΦs : Integrable (fun z : α × α => Φ z.swap) (μ.prod μ) := hΦi.swap
    have h3 : ∑ n ∈ I, ‖c n‖ ^ 2 ≤ ∫ z, (Φ z + Φ z.swap) / 2 ∂(μ.prod μ) := by
      have h0 : ∑ n ∈ I, ‖c n‖ ^ 2 = ‖((∑ n ∈ I, ‖c n‖ ^ 2 : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun n _ => sq_nonneg _)]
      rw [h0, h1]
      refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
        (ae_of_all _ fun z => norm_nonneg _) ((hΦi.add hΦs).div_const 2) (ae_of_all _ fun z => ?_))
      show ‖(starRingEnd ℂ) (F z.1) * F z.2 * K z.1 z.2‖ ≤ (Φ z + Φ z.swap) / 2
      rw [hΦ, hΦ, norm_mul, norm_mul, RCLike.norm_conj]
      show ‖F z.1‖ * ‖F z.2‖ * ‖K z.1 z.2‖ ≤
        (‖F z.1‖ ^ 2 * ‖K z.1 z.2‖ + ‖F z.2‖ ^ 2 * ‖K z.2 z.1‖) / 2
      rw [hKsymm z.1 z.2]
      nlinarith [mul_nonneg (sq_nonneg (‖F z.1‖ - ‖F z.2‖)) (norm_nonneg (K z.1 z.2))]
    have h4 : ∫ z, (Φ z + Φ z.swap) / 2 ∂(μ.prod μ) = ∫ z, Φ z ∂(μ.prod μ) := by
      have hsw : ∫ z, Φ z.swap ∂(μ.prod μ) = ∫ z, Φ z ∂(μ.prod μ) := integral_prod_swap Φ
      rw [integral_div, integral_add hΦi hΦs, hsw]; ring
    have h5 : ∫ z, Φ z ∂(μ.prod μ) ≤ A * J := by
      rw [integral_prod _ hΦi]
      have h6 : ∀ t, ∫ t', Φ (t, t') ∂μ = ‖F t‖ ^ 2 * ∫ t', ‖K t t'‖ ∂μ := fun t => by
        rw [← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun t' => hΦ (t, t'))
      have h7 : Integrable (fun t => ‖F t‖ ^ 2 * ∫ t', ‖K t t'‖ ∂μ) μ :=
        (hΦi.integral_prod_left).congr (ae_of_all _ h6)
      calc ∫ t, ∫ t', Φ (t, t') ∂μ ∂μ = ∫ t, ‖F t‖ ^ 2 * ∫ t', ‖K t t'‖ ∂μ ∂μ :=
            integral_congr_ae (ae_of_all _ h6)
        _ ≤ ∫ t, ‖F t‖ ^ 2 * A ∂μ := by
            refine integral_mono_ae h7 (hFsq.mul_const A) ?_
            filter_upwards [hrow] with t ht
            exact mul_le_mul_of_nonneg_left ht (sq_nonneg _)
        _ = A * J := by rw [integral_mul_const, hJ, mul_comm]
    exact h3.trans (h4.le.trans h5)
  have hJle : J ≤ ∑ n ∈ I, ‖b n‖ * ‖c n‖ := by
    have h0 : J = ‖(J : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hJ0]
    rw [h0, hD1]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => (norm_mul _ _).le)
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq I (fun n => ‖b n‖) (fun n => ‖c n‖)
  have hS0 : 0 ≤ ∑ n ∈ I, ‖b n‖ ^ 2 := Finset.sum_nonneg fun n _ => sq_nonneg _
  have hJ2 : J ^ 2 ≤ (∑ n ∈ I, ‖b n‖ ^ 2) * (A * J) :=
    calc J ^ 2 ≤ (∑ n ∈ I, ‖b n‖ * ‖c n‖) ^ 2 := pow_le_pow_left₀ hJ0 hJle 2
      _ ≤ (∑ n ∈ I, ‖b n‖ ^ 2) * ∑ n ∈ I, ‖c n‖ ^ 2 := hCS
      _ ≤ (∑ n ∈ I, ‖b n‖ ^ 2) * (A * J) := mul_le_mul_of_nonneg_left hD2 hS0
  rcases hJ0.eq_or_lt with h0 | hpos
  · rw [← h0]; exact mul_nonneg hA hS0
  · have h8 : J * J ≤ (A * ∑ n ∈ I, ‖b n‖ ^ 2) * J := by nlinarith
    exact le_of_mul_le_mul_right h8 hpos

theorem cpow_kernel {n : ℕ} (hn : 0 < n) (t t' : ℝ) :
    (n : ℂ) ^ (Complex.I * (t : ℂ)) * (starRingEnd ℂ) ((n : ℂ) ^ (Complex.I * (t' : ℂ))) =
      (n : ℂ) ^ (Complex.I * ((t - t' : ℝ) : ℂ)) := by
  have hne : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [Complex.cpow_def_of_ne_zero hne, Complex.cpow_def_of_ne_zero hne, Complex.cpow_def_of_ne_zero hne,
    ← Complex.exp_conj, ← Complex.exp_add, ← Complex.natCast_log]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring

theorem norm_cpowI_le (n : ℕ) (t : ℝ) : ‖(n : ℂ) ^ (Complex.I * (t : ℂ))‖ ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · by_cases h : Complex.I * (t : ℂ) = 0
    · rw [h, Complex.cpow_zero]; simp
    · rw [Nat.cast_zero, Complex.zero_cpow h]; simp
  · rw [Complex.norm_natCast_cpow_of_pos hn]; simp

theorem triv_bound {M u v : ℝ} (hM : 0 ≤ M) (hMu : M ≤ u) (huv : u ≤ v) (hv : v ≤ 2 * M) (s : ℝ) :
    ‖∑ n ∈ Finset.Ioc (Nat.floor u) (Nat.floor v), (n : ℂ) ^ (Complex.I * (s : ℂ))‖ ≤ M + 1 := by
  have hu0 : 0 ≤ u := le_trans hM hMu
  have hcard : ((Finset.Ioc (Nat.floor u) (Nat.floor v)).card : ℝ) ≤ M + 1 := by
    rw [Nat.card_Ioc, Nat.cast_sub (Nat.floor_le_floor huv)]
    have h1 := Nat.floor_le (le_trans hu0 huv)
    have h2 := Nat.lt_floor_add_one u
    linarith
  refine (norm_sum_le _ _).trans (le_trans ?_ hcard)
  calc ∑ n ∈ Finset.Ioc (Nat.floor u) (Nat.floor v), ‖(n : ℂ) ^ (Complex.I * (s : ℂ))‖
      ≤ ∑ n ∈ Finset.Ioc (Nat.floor u) (Nat.floor v), (1 : ℝ) :=
        Finset.sum_le_sum fun n _ => norm_cpowI_le n s
    _ = ((Finset.Ioc (Nat.floor u) (Nat.floor v)).card : ℝ) := by simp

/-- The integrable majorant of the kernel on `|s| ≤ M`. -/
theorem exists_majorant (C M : ℝ) (hC : 0 ≤ C) (hM : 1 ≤ M) :
    ∃ Ψ : ℝ → ℝ, (∀ s, 0 ≤ Ψ s) ∧ Integrable Ψ ∧
      (∫ s, Ψ s = 2 * (M + 1) + C * M * Real.log M) ∧
      (∀ s, |s| ≤ 1 → M + 1 ≤ Ψ s) ∧ (∀ s, 1 ≤ s → s ≤ M → C * M / s ≤ Ψ s) := by
  have hM0 : 0 < M := by linarith
  have hc1 : ∀ s : ℝ, 0 ≤ Set.indicator (Set.Icc (-1 : ℝ) 1) (fun _ => M + 1) s :=
    fun s => Set.indicator_nonneg (fun _ _ => by linarith) s
  have hc2 : ∀ s : ℝ, 0 ≤ Set.indicator (Set.Icc (1 : ℝ) M) (fun r => C * M * r⁻¹) s :=
    fun s => Set.indicator_nonneg (fun r hr => by
      have hr0 : 0 < r := lt_of_lt_of_le one_pos hr.1
      positivity) s
  have hi1 : Integrable (Set.indicator (Set.Icc (-1 : ℝ) 1) (fun _ => M + 1)) :=
    (integrable_indicator_iff measurableSet_Icc).mpr (continuousOn_const.integrableOn_Icc)
  have hi2 : Integrable (Set.indicator (Set.Icc (1 : ℝ) M) (fun r => C * M * r⁻¹)) :=
    (integrable_indicator_iff measurableSet_Icc).mpr (ContinuousOn.integrableOn_Icc
      (continuousOn_const.mul (continuousOn_inv₀.mono fun r hr =>
        ne_of_gt (lt_of_lt_of_le one_pos hr.1))))
  refine ⟨fun s => Set.indicator (Set.Icc (-1 : ℝ) 1) (fun _ => M + 1) s +
    Set.indicator (Set.Icc (1 : ℝ) M) (fun r => C * M * r⁻¹) s, fun s => add_nonneg (hc1 s) (hc2 s),
    hi1.add hi2, ?_, ?_, ?_⟩
  · rw [integral_add hi1 hi2, integral_indicator measurableSet_Icc, integral_indicator measurableSet_Icc,
      setIntegral_const, Real.volume_real_Icc_of_le (by norm_num), integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hM, intervalIntegral.integral_const_mul,
      integral_inv_of_pos one_pos hM0, div_one, smul_eq_mul]
    ring
  · intro s hs
    have hmem : s ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp hs
    have := hc2 s
    show M + 1 ≤ Set.indicator (Set.Icc (-1 : ℝ) 1) (fun _ => M + 1) s +
      Set.indicator (Set.Icc (1 : ℝ) M) (fun r => C * M * r⁻¹) s
    rw [Set.indicator_of_mem hmem]
    linarith
  · intro s hs1 hsM
    have hmem : s ∈ Set.Icc (1 : ℝ) M := ⟨hs1, hsM⟩
    have := hc1 s
    show C * M / s ≤ Set.indicator (Set.Icc (-1 : ℝ) 1) (fun _ => M + 1) s +
      Set.indicator (Set.Icc (1 : ℝ) M) (fun r => C * M * r⁻¹) s
    rw [Set.indicator_of_mem hmem, div_eq_mul_inv]
    linarith

theorem row_bound {T : Set ℝ} (hT : MeasurableSet T) (hfin : volume T ≠ ⊤) {Ψ : ℝ → ℝ}
    (hΨ0 : ∀ s, 0 ≤ Ψ s) (hΨi : Integrable Ψ) {g : ℝ → ℝ} {D : ℝ} (t : ℝ) (hg0 : ∀ s, 0 ≤ g s)
    (hg : ∀ t' ∈ T, g (t - t') ≤ Ψ (t - t') + Ψ (t' - t) + D) :
    (∫ t' in T, g (t - t')) ≤ 2 * (∫ s, Ψ s) + volume.real T * D := by
  have h1 : Integrable (fun t' => Ψ (t - t')) := hΨi.comp_sub_left t
  have h2 : Integrable (fun t' => Ψ (t' - t)) := hΨi.comp_sub_right t
  have hfm : IsFiniteMeasure (volume.restrict T) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hfin⟩
  have h1r : Integrable (fun t' => Ψ (t - t')) (volume.restrict T) := h1.restrict
  have h2r : Integrable (fun t' => Ψ (t' - t)) (volume.restrict T) := h2.restrict
  have e0 : (∫ t' in T, g (t - t')) ≤ ∫ t' in T, (Ψ (t - t') + Ψ (t' - t) + D) := by
    refine integral_mono_of_nonneg (ae_of_all _ fun t' => hg0 _)
      ((h1r.add h2r).add (integrable_const D)) ?_
    exact (ae_restrict_iff' hT).mpr (ae_of_all _ fun t' ht' => hg t' ht')
  have e1 : (∫ t' in T, (Ψ (t - t') + Ψ (t' - t) + D)) =
      (∫ t' in T, (Ψ (t - t') + Ψ (t' - t))) + ∫ t' in T, D :=
    integral_add (h1r.add h2r) (integrable_const D)
  have e2 : (∫ t' in T, (Ψ (t - t') + Ψ (t' - t))) =
      (∫ t' in T, Ψ (t - t')) + ∫ t' in T, Ψ (t' - t) := integral_add h1r h2r
  have e3 : (∫ t' in T, D) = volume.real T * D := by rw [setIntegral_const, smul_eq_mul]
  have ha : (∫ t' in T, Ψ (t - t')) ≤ ∫ t', Ψ (t - t') :=
    setIntegral_le_integral h1 (ae_of_all _ fun _ => hΨ0 _)
  have hb : (∫ t' in T, Ψ (t' - t)) ≤ ∫ t', Ψ (t' - t) :=
    setIntegral_le_integral h2 (ae_of_all _ fun _ => hΨ0 _)
  have e4 : (∫ t', Ψ (t - t')) = ∫ s, Ψ s := integral_sub_left_eq_self Ψ volume t
  have e5 : (∫ t', Ψ (t' - t)) = ∫ s, Ψ s := integral_sub_right_eq_self Ψ t
  rw [e1, e2, e3] at e0
  rw [e4] at ha
  rw [e5] at hb
  linarith

theorem main_of_parts
    (hI : ∃ C₄ : ℝ, 0 < C₄ ∧ ∀ M : ℝ, 2 ≤ M → ∀ u v : ℝ, M ≤ u → u ≤ v → v ≤ 2 * M → ∀ w : ℝ,
      1 ≤ |w| → |w| ≤ M →
      ‖∑ n ∈ Finset.Ioc (Nat.floor u) (Nat.floor v), (n : ℂ) ^ (Complex.I * (w : ℂ))‖ ≤ C₄ * M / |w|)
    (hII : ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 → ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
      ∀ M : ℝ, x ^ δ ≤ M → M ≤ x → ∀ u v : ℝ, M ≤ u → u ≤ v → v ≤ 2 * M → ∀ w : ℝ, M ≤ |w| →
      |w| ≤ 5 * x ^ 2 →
      ‖∑ n ∈ Finset.Ioc (Nat.floor u) (Nat.floor v), (n : ℂ) ^ (Complex.I * (w : ℂ))‖ ≤
        M ^ (1 - δ ^ 2 / 600)) :
    ∃ C₅ : ℝ, 0 < C₅ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 → ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ M₂ : ℝ, x ^ δ ≤ M₂ → M₂ ≤ x →
    ∀ u v : ℝ, M₂ ≤ u → u ≤ v → v ≤ 2 * M₂ →
      ∀ T₀ : ℝ, ∀ T : Set ℝ, MeasurableSet T → T ⊆ Set.Icc T₀ (T₀ + 5 * x ^ 2) →
        MeasureTheory.volume.real T ≤ M₂ ^ (δ ^ 2 / 600) →
          ∀ b : ℕ → ℂ,
            ∫ τ in T, ‖∑ n ∈ Finset.Ioc (Nat.floor u) (Nat.floor v), b n * (n : ℂ) ^ (Complex.I * (τ : ℂ))‖ ^ 2 ≤
              C₅ * M₂ * Real.log x * ∑ n ∈ Finset.Ioc (Nat.floor u) (Nat.floor v), ‖b n‖ ^ 2 := by
  obtain ⟨C₄, hC₄, hi⟩ := hI
  refine ⟨2 * C₄ + 9, by positivity, fun δ hδ hδ2 => ?_⟩
  obtain ⟨x₁, hx₁, hii⟩ := hII δ hδ hδ2
  refine ⟨max x₁ ((2 : ℝ) ^ (1 / δ)), le_max_of_le_left hx₁, ?_⟩
  intro x hx M hxM hMx u v hMu huv hv T₀ T hT hTsub hvol b
  have hx1 : x₁ ≤ x := le_trans (le_max_left _ _) hx
  have hx2 : (2 : ℝ) ^ (1 / δ) ≤ x := le_trans (le_max_right _ _) hx
  have hx3 : 3 ≤ x := le_trans hx₁ hx1
  have hM2 : 2 ≤ M := by
    have h := Real.rpow_le_rpow (by positivity) hx2 hδ.le
    rw [← Real.rpow_mul (by norm_num), one_div, inv_mul_cancel₀ hδ.ne', Real.rpow_one] at h
    linarith
  have hM0 : 0 < M := by linarith
  have hlogx : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hlogM : Real.log M ≤ Real.log x := Real.log_le_log hM0 hMx
  have hlogM0 : 0 ≤ Real.log M := Real.log_nonneg (by linarith)
  have hfin : volume T ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) (measure_mono hTsub)
  have hfm : IsFiniteMeasure (volume.restrict T) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hfin⟩
  obtain ⟨Ψ, hΨ0, hΨi, hΨint, hΨ1, hΨ2⟩ := exists_majorant C₄ M hC₄.le (by linarith)
  have hpow0 : 0 ≤ M ^ (1 - δ ^ 2 / 600) := Real.rpow_nonneg hM0.le _
  have hvm : volume.real T * M ^ (1 - δ ^ 2 / 600) ≤ M :=
    calc volume.real T * M ^ (1 - δ ^ 2 / 600) ≤ M ^ (δ ^ 2 / 600) * M ^ (1 - δ ^ 2 / 600) :=
          mul_le_mul_of_nonneg_right hvol hpow0
      _ = M := by rw [← Real.rpow_add hM0]; simp
  have hrow : ∀ t ∈ T, ∫ t' in T, ‖∑ n ∈ Finset.Ioc (Nat.floor u) (Nat.floor v),
      (n : ℂ) ^ (Complex.I * (t : ℂ)) * (starRingEnd ℂ) ((n : ℂ) ^ (Complex.I * (t' : ℂ)))‖ ≤
      2 * (2 * (M + 1) + C₄ * M * Real.log M) + M := by
    intro t ht
    have hker : ∀ t' : ℝ, ∑ n ∈ Finset.Ioc (Nat.floor u) (Nat.floor v),
        (n : ℂ) ^ (Complex.I * (t : ℂ)) * (starRingEnd ℂ) ((n : ℂ) ^ (Complex.I * (t' : ℂ))) =
        ∑ n ∈ Finset.Ioc (Nat.floor u) (Nat.floor v), (n : ℂ) ^ (Complex.I * ((t - t' : ℝ) : ℂ)) :=
      fun t' => Finset.sum_congr rfl fun n hn =>
        cpow_kernel (lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp hn).1) t t'
    simp_rw [hker]
    have hpt : ∀ t' ∈ T, ‖∑ n ∈ Finset.Ioc (Nat.floor u) (Nat.floor v),
        (n : ℂ) ^ (Complex.I * ((t - t' : ℝ) : ℂ))‖ ≤
        Ψ (t - t') + Ψ (t' - t) + M ^ (1 - δ ^ 2 / 600) := by
      intro t' ht'
      have hs : |t - t'| ≤ 5 * x ^ 2 := by
        have h1 := hTsub ht
        have h2 := hTsub ht'
        rw [abs_le]
        constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
      have hneg : t' - t = -(t - t') := by ring
      rw [hneg]
      generalize t - t' = s at hs ⊢
      have hp1 := hΨ0 s
      have hp2 := hΨ0 (-s)
      rcases le_or_gt |s| 1 with h1 | h1
      · have hb := triv_bound hM0.le hMu huv hv s
        have hp := hΨ1 s h1
        linarith
      · rcases le_or_gt |s| M with h2 | h2
        · have hb := hi M hM2 u v hMu huv hv s h1.le h2
          rcases le_or_gt 0 s with hs0 | hs0
          · rw [abs_of_nonneg hs0] at h1 h2 hb
            have hp := hΨ2 s h1.le h2
            linarith
          · rw [abs_of_neg hs0] at h1 h2 hb
            have hp := hΨ2 (-s) h1.le h2
            linarith
        · have hb := hii x hx1 M hxM hMx u v hMu huv hv s h2.le hs
          linarith
    have hrb := row_bound hT hfin hΨ0 hΨi
      (g := fun s => ‖∑ n ∈ Finset.Ioc (Nat.floor u) (Nat.floor v), (n : ℂ) ^ (Complex.I * (s : ℂ))‖)
      (D := M ^ (1 - δ ^ 2 / 600)) t (fun s => norm_nonneg _) hpt
    rw [hΨint] at hrb
    exact hrb.trans (by linarith)
  have hA0 : 0 ≤ 2 * (2 * (M + 1) + C₄ * M * Real.log M) + M := by positivity
  have hS := schur_dual (volume.restrict T) (Finset.Ioc (Nat.floor u) (Nat.floor v))
    (fun n t => (n : ℂ) ^ (Complex.I * (t : ℂ))) (fun n => by fun_prop) norm_cpowI_le _ hA0
    ((ae_restrict_iff' hT).mpr (ae_of_all _ hrow)) b
  have hAle : 2 * (2 * (M + 1) + C₄ * M * Real.log M) + M ≤ (2 * C₄ + 9) * M * Real.log x := by
    have e1 : C₄ * M * Real.log M ≤ C₄ * M * Real.log x :=
      mul_le_mul_of_nonneg_left hlogM (by positivity)
    have e2 : M ≤ M * Real.log x := le_mul_of_one_le_right hM0.le hlogx
    nlinarith
  exact hS.trans (mul_le_mul_of_nonneg_right hAle (Finset.sum_nonneg fun n _ => sq_nonneg _))

end Lem45

theorem Conjectures.Goldbach.KcShiftLem45LargeSieveSmallMeasure : (∃ C₅ : ℝ, 0 < C₅ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 → ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ M₂ : ℝ, x ^ δ ≤ M₂ → M₂ ≤ x →
    ∀ u v : ℝ, M₂ ≤ u → u ≤ v → v ≤ 2 * M₂ →
      ∀ T₀ : ℝ, ∀ T : Set ℝ, MeasurableSet T → T ⊆ Set.Icc T₀ (T₀ + 5 * x ^ 2) →
        MeasureTheory.volume.real T ≤ M₂ ^ (δ ^ 2 / 600) →
          ∀ b : ℕ → ℂ,
            ∫ τ in T, ‖∑ n ∈ Finset.Ioc (Nat.floor u) (Nat.floor v), b n * (n : ℂ) ^ (Complex.I * (τ : ℂ))‖ ^ 2 ≤
              C₅ * M₂ * Real.log x * ∑ n ∈ Finset.Ioc (Nat.floor u) (Nat.floor v), ‖b n‖ ^ 2) := by
  exact Lem45.main_of_parts Lem44Part1.part_i Lem44Test.part_ii

end SourcePart001

