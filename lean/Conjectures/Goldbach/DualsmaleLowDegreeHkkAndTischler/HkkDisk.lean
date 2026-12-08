import Conjectures.Goldbach.DualsmaleLowDegreeHkkAndTischler.HkkBoundary
import Conjectures.Goldbach.DualsmaleLowDegreeHkkAndTischler.WallRouth
import Mathlib.Analysis.Complex.AbsMax

open scoped BigOperators
open Metric Set DualSmale

namespace DualSmaleHkk

noncomputable def g (n : ℕ) (w : ℂ) : ℂ := hkkPolynomial n (1 - w)

theorem mul_hkk_eq_rn {n : ℕ} (hn : 1 ≤ n) (a : ℂ) :
    (n : ℂ) * hkkPolynomial n a = RnPoly (n + 1) a := by
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [hkkPolynomial, RnPoly, Nat.add_sub_cancel, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hjn := (Finset.mem_range.mp hj).le
  rw [Nat.cast_sub hjn]
  field_simp

theorem g_eq_gn {n : ℕ} (hn : 1 ≤ n) (w : ℂ) :
    g n w = ((n + 1 : ℕ) : ℂ) * GnPoly (n + 1) w := by
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (show n ≠ 0 by omega) : (n : ℂ) ≠ 0)
  rw [g, mul_hkk_eq_rn hn]
  have h := GnPoly_eq_RnPoly (show 2 ≤ n + 1 by omega) w
  rw [Nat.add_sub_cancel] at h
  linear_combination -h

private theorem normSq_boundary {n : ℕ} (hn : 1 ≤ n) (hn6 : n ≤ 6) {w : ℂ} (hw : ‖w‖ = 1) :
    Complex.normSq (g n w) = 1 + boundaryDefect n (1 - w.re) := by
  have hwSq : w.re ^ 2 + w.im ^ 2 = 1 := by
    have h := Complex.sq_norm w
    rw [hw, Complex.normSq_apply] at h
    linarith
  have ha : (1 - w : ℂ).im ^ 2 = 2 * (1 - w : ℂ).re - (1 - w : ℂ).re ^ 2 := by
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
    linarith
  simpa [g] using hkk_boundary_normSq n (1 - w) hn hn6 ha

private theorem norm_boundary {n : ℕ} (hn : 1 ≤ n) (hn6 : n ≤ 6) {w : ℂ}
    (hw : ‖w‖ = 1) : 1 ≤ ‖g n w‖ := by
  have hre : 0 ≤ 1 - w.re := by linarith [(Complex.abs_re_le_norm w).trans_eq hw, le_abs_self w.re]
  have hd : 0 ≤ boundaryDefect n (1 - w.re) := by
    generalize hx_eq : 1 - w.re = x at *
    interval_cases n <;> simp only [boundaryDefect] <;> positivity
  have hs := normSq_boundary hn hn6 hw
  rw [← Complex.sq_norm] at hs
  nlinarith [norm_nonneg (g n w)]

theorem g_zero_norm_gt {n : ℕ} (hn : 2 ≤ n) (hn6 : n ≤ 6) : 1 < ‖g n 0‖ := by
  interval_cases n <;>
    norm_num [g, hkkPolynomial, Finset.sum_range_succ, ← Complex.ofReal_natCast,
      ← Complex.ofReal_div, ← Complex.ofReal_sub, ← Complex.ofReal_ofNat, ← Complex.ofReal_add]

private theorem g_diffContOnCl_inv {n : ℕ} (hn : 1 ≤ n) (hn6 : n ≤ 6) :
    DiffContOnCl ℂ (fun w : ℂ => (g n w)⁻¹) (ball 0 1) := by
  have hg : Differentiable ℂ (g n) := by
    unfold g hkkPolynomial
    fun_prop
  apply DifferentiableOn.diffContOnCl
  rw [closure_ball (0 : ℂ) (by norm_num : (1 : ℝ) ≠ 0)]
  apply hg.differentiableOn.inv
  intro w hw
  have hnz := RnPoly_one_sub_ne_zero_le_7 (show 2 ≤ n + 1 by omega)
    (show n + 1 ≤ 7 by omega) (by simpa [mem_closedBall_zero_iff] using hw : ‖w‖ ≤ 1)
  rw [← mul_hkk_eq_rn hn] at hnz
  exact right_ne_zero_of_mul hnz

theorem g_disk {n : ℕ} (hn : 1 ≤ n) (hn6 : n ≤ 6) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    1 ≤ ‖g n w‖ := by
  have hc : w ∈ closure (ball (0 : ℂ) 1) := by
    rw [closure_ball (0 : ℂ) (by norm_num : (1 : ℝ) ≠ 0), mem_closedBall_zero_iff]
    exact hw
  have hC (x : ℂ) (hx : x ∈ frontier (ball (0 : ℂ) 1)) : ‖(g n x)⁻¹‖ ≤ 1 := by
    rw [frontier_ball (0 : ℂ) (by norm_num : (1 : ℝ) ≠ 0), mem_sphere_zero_iff_norm] at hx
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ (norm_boundary hn hn6 hx)
  have h := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    (g_diffContOnCl_inv hn hn6) hC hc
  rw [norm_inv] at h
  have hne := RnPoly_one_sub_ne_zero_le_7 (show 2 ≤ n + 1 by omega)
    (show n + 1 ≤ 7 by omega) hw
  rw [← mul_hkk_eq_rn hn] at hne
  exact (inv_le_one₀ (norm_pos_iff.mpr (right_ne_zero_of_mul hne))).mp h

theorem g_norm_one_boundary {n : ℕ} (hn : 2 ≤ n) (hn6 : n ≤ 6) {w : ℂ}
    (hw : ‖w‖ ≤ 1) (he : ‖g n w‖ = 1) : ‖w‖ = 1 := by
  by_contra hne
  have hw' : w ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (lt_of_le_of_ne hw hne)
  have hmax : IsMaxOn (norm ∘ (fun x : ℂ => (g n x)⁻¹)) (ball 0 1) w := by
    intro z hz
    change ‖(g n z)⁻¹‖ ≤ ‖(g n w)⁻¹‖
    rw [norm_inv, norm_inv, he, inv_one]
    exact inv_le_one_of_one_le₀ (g_disk (by omega) hn6 (mem_ball_zero_iff.mp hz).le)
  have hconst := Complex.norm_eqOn_of_isPreconnected_of_isMaxOn (convex_ball (0 : ℂ) 1).isPreconnected
    isOpen_ball (g_diffContOnCl_inv (by omega) hn6).differentiableOn hw' hmax
  have h0 := hconst (mem_ball_self (by norm_num) : (0 : ℂ) ∈ ball 0 1)
  change ‖(g n 0)⁻¹‖ = ‖(g n w)⁻¹‖ at h0
  rw [norm_inv, norm_inv, he, inv_one] at h0
  have hlt : ‖g n 0‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ (g_zero_norm_gt hn hn6)
  linarith

theorem g_norm_one_cases {n : ℕ} (hn : 2 ≤ n) (hn6 : n ≤ 6) {w : ℂ}
    (hw : ‖w‖ ≤ 1) (he : ‖g n w‖ = 1) :
    w = 1 ∨ (n = 6 ∧ w ^ 2 - w + 1 = 0) := by
  have hnorm := g_norm_one_boundary hn hn6 hw he
  have hsq : w.re ^ 2 + w.im ^ 2 = 1 := by
    have h := Complex.sq_norm w
    rw [hnorm, Complex.normSq_apply] at h
    linarith
  have hdef := normSq_boundary (by omega) hn6 hnorm
  rw [← Complex.sq_norm, he] at hdef
  have hz : boundaryDefect n (1 - w.re) = 0 := by linarith
  have hx : 0 ≤ 1 - w.re := by linarith [(Complex.abs_re_le_norm w).trans_eq hnorm, le_abs_self w.re]
  have hor : 1 - w.re = 0 ∨ (n = 6 ∧ 2 * (1 - w.re) - 1 = 0) := by
    generalize hx_eq : 1 - w.re = x at *
    by_cases h0 : x = 0
    · exact Or.inl h0
    have hx' : 0 < x := lt_of_le_of_ne hx (Ne.symm h0)
    right
    interval_cases n
    · exfalso
      simp only [boundaryDefect] at hz
      nlinarith
    · exfalso
      exact (ne_of_gt (by simpa only [boundaryDefect] using
        (show 0 < x * (8 / 9 + 8 / 3 * x) by positivity))) hz
    · exfalso
      exact (ne_of_gt (by simpa only [boundaryDefect] using
        (show 0 < x * (5 / 8 + 5 * x^2) by positivity))) hz
    · exfalso
      exact (ne_of_gt (by simpa only [boundaryDefect] using
        (show 0 < x * (2596 / 6075 + (48 / 5) * (x - 2 / 9)^2 * (x + 1 / 9)) by positivity))) hz
    · refine ⟨rfl, ?_⟩
      simp only [boundaryDefect] at hz
      rcases mul_eq_zero.mp hz with hz' | hz'
      · rcases mul_eq_zero.mp hz' with hz'' | hs
        · exact False.elim ((mul_ne_zero (by norm_num) h0) hz'')
        · exact by_contra fun hne => pow_ne_zero 2 hne hs
      · exact False.elim ((ne_of_gt (show 0 < (12*x^2 + 4*x + 1 : ℝ) by positivity)) hz')
  rcases hor with h1 | ⟨h6, hhalf⟩
  · left
    have hre : w.re = 1 := by linarith
    rw [hre] at hsq
    apply Complex.ext
    · simpa using hre
    · simp only [Complex.one_im]
      nlinarith
  · right
    have hre : w.re = 1 / 2 := by linarith
    refine ⟨h6, Complex.ext ?_ ?_⟩
    · simp only [pow_two, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.one_re, Complex.zero_re]
      rw [hre] at *
      nlinarith
    · simp [pow_two, Complex.mul_im, hre]
      ring

theorem g_one {n : ℕ} (hn : 1 ≤ n) : g n 1 = 1 := by
  rw [g_eq_gn hn, GnPoly_at_one (by omega)]
  have : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

theorem g_six_exception {w : ℂ} (hq : w ^ 2 - w + 1 = 0) : g 6 w = 1 - w := by
  norm_num [g, hkkPolynomial, Finset.sum_range_succ]
  linear_combination (-w ^ 3 + 6 * w ^ 2 - 14 * w + 15) / 6 * hq

theorem g_level_unique {n : ℕ} (hn : 2 ≤ n) (hn6 : n ≤ 6) {b w : ℂ}
    (hb : ‖b‖ ≤ 1) (hw : ‖w‖ ≤ 1) (he : ‖g n b‖ = 1)
    (h : g n w = g n b) : w = b := by
  have hew : ‖g n w‖ = 1 := h ▸ he
  rcases g_norm_one_cases hn hn6 hb he with rfl | ⟨rfl, hqb⟩ <;>
    rcases g_norm_one_cases hn hn6 hw hew with rfl | ⟨hn', hqw⟩
  · rfl
  · subst n
    rw [g_six_exception hqw, g_one (by omega)] at h
    have : w = 0 := by linear_combination -h
    simp [this] at hqw
  · rw [g_one (by omega), g_six_exception hqb] at h
    have : b = 0 := by linear_combination h
    simp [this] at hqb
  · rw [g_six_exception hqb, g_six_exception hqw] at h
    linear_combination -h

end DualSmaleHkk
