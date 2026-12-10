import Mathlib

namespace FoldedIntegral
open Complex
theorem bracket_bound (u : ℝ) (h : ℂ) (hu : 0 ≤ u) (hu' : u ≤ 1) (hh : 1 ≤ h.re) :
    let c := 1/2-3*u/(2*(1+u))
    ‖1+(c:ℂ)/h‖ ≤ if u ≤ 1/2 then (3/2:ℝ) else 1 := by
  dsimp only
  let c := 1/2-3*u/(2*(1+u))
  have H : 1 ≤ ‖h‖ := hh.trans (Complex.re_le_norm _)
  have hn : h ≠ 0 := norm_pos_iff.mp (by linarith)
  have hc : c = (1-2*u)/(2*(1+u)) := by dsimp [c]; field_simp; ring
  split_ifs with ha
  · have h₁ : 0 ≤ c := by rw [hc]; apply div_nonneg <;> linarith
    have h₂ : c ≤ 1/2 := by dsimp [c]; linarith [show 0 ≤ 3*u/(2*(1+u)) by positivity]
    apply (norm_add_le _ _).trans
    rw [norm_one,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h₁]
    have : c/‖h‖ ≤ c := div_le_self h₁ H
    linarith
  · have h₁ : c ≤ 0 := by rw [hc]; apply div_nonpos_of_nonpos_of_nonneg <;> linarith
    have h₂ : -1 ≤ c := by rw [hc]; apply (le_div_iff₀ (by positivity)).mpr; linarith
    change ‖1+(c:ℂ)/h‖ ≤ 1
    rw [show (1:ℂ)+(c:ℂ)/h=(h+c)/h by field_simp, norm_div,div_le_one (norm_pos_iff.mpr hn)]
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply]
    simp only [Complex.add_re,Complex.ofReal_re,Complex.add_im,Complex.ofReal_im,add_zero]
    nlinarith [mul_nonpos_of_nonpos_of_nonneg h₁ (show 0 ≤ 2*h.re+c by linarith)]

theorem scalar_bound (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    u/(1+u)/Real.sqrt (1+u)*(if u≤1/2 then (3/2:ℝ) else 1) ≤ 7/16 := by
  have h₁ : 1 ≤ Real.sqrt (1+u) := (Real.one_le_sqrt).mpr (by linarith)
  have hs : 0 < Real.sqrt (1+u) := by positivity
  have hd : 0 < 1+u := by positivity
  by_cases hu₀ : u ≤ 1/3
  · rw [if_pos (show u ≤ 1/2 by linarith)]
    have h := div_le_self (show 0 ≤ u/(1+u) by positivity) h₁
    have h' : u/(1+u) ≤ 1/4 := (div_le_iff₀ hd).mpr (by linarith)
    linarith
  · have hs' : 8/7 ≤ Real.sqrt (1+u) := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
    split_ifs with ha
    · have h' : u/(1+u) ≤ 1/3 := (div_le_iff₀ hd).mpr (by linarith)
      have h : u/(1+u)/Real.sqrt (1+u) ≤ 7/24 := (div_le_iff₀ hs).mpr (by linarith)
      linarith
    · rw [mul_one]; apply (div_le_iff₀ hs).mpr
      have h' : u/(1+u) ≤ 1/2 := (div_le_iff₀ hd).mpr (by linarith)
      linarith
end FoldedIntegral
