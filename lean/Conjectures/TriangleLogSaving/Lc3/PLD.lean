import Conjectures.TriangleLogSaving.Lc3.PBase

noncomputable section
namespace TwP
open Complex MeasureTheory Set Filter Goldbach GoldbachSmoothing
open scoped Topology

lemma logB {B : ℝ} (hB : 4 ≤ B) : 1 ≤ Real.log B := by
  have h := Real.log_le_log (by norm_num) hB
  rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow] at h
  norm_num at h
  linarith only [h,Real.log_two_gt_d9]

lemma polyB {B : ℝ} (hB : 4 ≤ B) : 2*B*(2+B+B^3) ≤ B^6 := by
  have h0 : 0 ≤ B := by linarith
  have h₁ : 4 ≤ B^2 := by nlinarith
  have h₂ : 2+B ≤ B^3 := by nlinarith only [hB,mul_le_mul_of_nonneg_right h₁ h0]
  calc
    _ ≤ 2*B*(B^3+B^3) := by gcongr
    _ = 4*B^4 := by ring
    _ ≤ B^2*B^4 := by gcongr
    _ = _ := by ring

theorem ld_est (hg : GRH) :
    ∃ K : ℝ, 0 < K ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (B t : ℝ)
    (s : ℂ), 4 ≤ B → (q:ℝ) ≤ B → |t| ≤ B → (Real.log B)⁻¹ ≤ s.re →
    s.re ≤ 3/2 → |s.im| ≤ B^3 →
    ‖logDeriv (regularizedL χ) (twist t + s)‖ ≤ K * Real.log B ^ 2 := by
  obtain ⟨C,hC,hu⟩ := norm_logDeriv_regularizedL_le
  refine ⟨12*C,by positivity,?_⟩
  intro q inst χ B t s hB hq ht hsr hsl hsi
  have h0 := logB hB
  have hL : 0 < Real.log B := by linarith
  have hi : 0 < (Real.log B)⁻¹ := by positivity
  let z := twist t + s
  have hz : z.re = 1/2 + s.re := by simp [z,re_twist]
  have hz' : |z.im| ≤ B + B^3 := by
    rw [show z.im= -t+s.im by simp [z,im_twist]]
    exact (abs_add_le _ _).trans (add_le_add (by simpa using ht) hsi)
  have hd (ρ : ℂ) (hρ : 0<ρ.re) (hρz : regularizedL χ ρ=0) :
      (Real.log B)⁻¹ ≤ ‖z - ρ‖ := by
    have h := regularizedL_zero_line χ hg hρ hρz
    apply le_trans _ (Complex.re_le_norm (z-ρ))
    rw [sub_re,hz,h]
    linarith
  have hb := hu q χ z.im z.re (Real.log B)⁻¹ (by linarith) (by linarith) hi hd
  have hq0 : 0 < (q:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hu' : 2*(q:ℝ)*(2+|z.im|) ≤ B^6 := by
    apply le_trans _ (polyB hB)
    rw [add_assoc 2 B]
    gcongr
  have hl := Real.log_le_log (by positivity) hu'
  rw [Real.log_pow] at hl
  rw [inv_inv] at hb
  refine hb.trans ?_
  calc
    _ ≤ C * ((6:ℕ) * Real.log B) * (2 * Real.log B) := by
      apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl hC.le) (by positivity))
      gcongr
      linarith
    _ = _ := by norm_num; ring

def VM (n : ℕ) := (ArithmeticFunction.vonMangoldt n : ℂ)

theorem ld_right :
    ∃ J : ℝ, 0 ≤ J ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ s : ℂ, s.re = 2 → ‖logDeriv (regularizedL χ) s‖ ≤ J := by
  refine ⟨∑' n, ‖LSeries.term VM 2 n‖, tsum_nonneg (fun n => norm_nonneg _), ?_⟩
  intro q inst χ hχ s hs
  have h : regularizedL χ = DirichletCharacter.LFunction χ := by simp [regularizedL,hχ]
  rw [h, ← norm_neg, ← LSeries_twistedCoefficient_eq χ (by linarith : 1 < s.re)]
  have ha : LSeriesSummable (twistedCoefficient χ) s :=
    χ.LSeriesSummable_twist_vonMangoldt (by linarith)
  have hb : Summable fun n => ‖LSeries.term VM 2 n‖ :=
    summable_norm_iff.mpr (ArithmeticFunction.LSeriesSummable_vonMangoldt (by norm_num))
  refine (show Summable (LSeries.term (twistedCoefficient χ) s) from ha).hasSum.norm_le_of_bounded
    hb.hasSum ?_
  intro n
  by_cases hn : n=0
  · simp [hn]
  have hp : 0 < n := Nat.pos_of_ne_zero hn
  rw [LSeries.term_of_ne_zero hn,LSeries.term_of_ne_zero hn,norm_div,norm_div,
    norm_natCast_cpow_of_pos hp,norm_natCast_cpow_of_pos hp,hs]
  simp only [twistedCoefficient,Pi.mul_apply,norm_mul,VM,Complex.re_ofNat]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (by positivity) (χ.norm_le_one _))
    (by positivity)

end TwP
end
