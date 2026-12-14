import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring


theorem Conjectures.Erdos.SmoothTriplesTwoRadiusBinomialTail : by
  classical
  exact ∀ (I : Finset ℕ) (b : ℕ → ℂ) (W A : ℝ), 0 ≤ W → 0 < A →
    let J := I.filter (fun j : ℕ => W / 200 < (j : ℝ) ∧ (j : ℝ) < 2 * W / 125)
    (∑ j ∈ I, ‖b j‖ * ((1 : ℝ) / 200) ^ j) ≤ A * Real.exp (W / 200) →
    (∑ j ∈ I, ‖b j‖ * ((2 : ℝ) / 125) ^ j) ≤ A * Real.exp (2 * W / 125) →
    (∑ j ∈ I \ J, ‖b j‖ * ((1 : ℝ) / 100) ^ j) ≤ 2 * A * Real.exp (17 * W / 2000) := by
  classical
  intro I b W A hW hA
  dsimp only
  intro hsmall hlarge
  let J := I.filter (fun j : ℕ => W / 200 < (j : ℝ) ∧ (j : ℝ) < 2 * W / 125)
  let S := I \ J
  let P (j : ℕ) := (j : ℝ) ≤ W/200
  let F := S.filter P
  let G := S.filter (fun j => ¬ P j)
  change (∑ j ∈ S, ‖b j‖ * ((1 : ℝ) / 100) ^ j) ≤ _
  have hlog2 : Real.log 2 ≤ (7:ℝ)/10 := Real.log_two_lt_d9.le.trans (by norm_num)
  have hlog5 : Real.log ((5:ℝ)/8) ≤ -(15:ℝ)/32 := by
    have h := Real.sum_range_le_log_div (x := (3:ℝ)/13) (by norm_num) (by norm_num) 2
    have h1 : (1 + (3:ℝ)/13)/(1-(3:ℝ)/13) = 8/5 := by norm_num
    rw [h1] at h
    norm_num [Finset.sum_range_succ] at h
    rw [show (5:ℝ)/8 = ((8:ℝ)/5)⁻¹ by norm_num,Real.log_inv]
    linarith
  have hpow (x : ℝ) (hx : 0 < x) (j : ℕ) :
      x^j = Real.exp ((j:ℝ)*Real.log x) := by
    rw [Real.exp_nat_mul,Real.exp_log hx]
  have hF (j : ℕ) (hj : j ∈ F) :
      ‖b j‖ * ((1:ℝ)/100)^j ≤ (‖b j‖ * ((1:ℝ)/200)^j)*Real.exp (7*W/2000) := by
    have hj' : (j:ℝ) ≤ W/200 := (Finset.mem_filter.mp hj).2
    have hh₁ := mul_le_mul_of_nonneg_left hlog2 (show 0 ≤ (j:ℝ) by positivity)
    have hh₂ : (j:ℝ)*(7/10) ≤ 7*W/2000 := by linarith
    have hh : (2:ℝ)^j ≤ Real.exp (7*W/2000) := by
      rw [hpow 2 (by norm_num) j]
      exact Real.exp_le_exp.mpr (hh₁.trans hh₂)
    rw [show (1:ℝ)/100 = (1/200)*2 by norm_num,mul_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_left hh (by positivity)
  have hG (j : ℕ) (hj : j ∈ G) :
      ‖b j‖ * ((1:ℝ)/100)^j ≤ (‖b j‖ * ((2:ℝ)/125)^j)*Real.exp (-15*W/2000) := by
    have hN := Finset.mem_filter.mp hj
    have hJ := Finset.mem_sdiff.mp hN.1
    have hlo : W/200 < (j:ℝ) := lt_of_not_ge hN.2
    have hhi : 2*W/125 ≤ (j:ℝ) := le_of_not_gt (fun hh => hJ.2 (Finset.mem_filter.mpr ⟨hJ.1,hlo,hh⟩))
    have hh₁ := mul_le_mul_of_nonneg_left hlog5 (show 0 ≤ (j:ℝ) by positivity)
    have hh₂ : (j:ℝ)*(-15/32) ≤ -15*W/2000 := by linarith
    have hh : ((5:ℝ)/8)^j ≤ Real.exp (-15*W/2000) := by
      rw [hpow (5/8) (by norm_num) j]
      exact Real.exp_le_exp.mpr (hh₁.trans hh₂)
    rw [show (1:ℝ)/100 = (2/125)*(5/8) by norm_num,mul_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_left hh (by positivity)
  have hlo : (∑ j ∈ F, ‖b j‖ * ((1:ℝ)/100)^j) ≤ A*Real.exp (17*W/2000) := by
    have hs : (∑ j ∈ F, ‖b j‖ * ((1:ℝ)/200)^j) ≤ A*Real.exp (W/200) :=
      (Finset.sum_le_sum_of_subset_of_nonneg
        (fun j hj => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hj).1).1)
        (fun _ _ _ => by positivity)).trans hsmall
    calc
      _ ≤ ∑ j ∈ F, (‖b j‖ * ((1:ℝ)/200)^j)*Real.exp (7*W/2000) := Finset.sum_le_sum hF
      _ ≤ (A*Real.exp (W/200))*Real.exp (7*W/2000) := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right hs (Real.exp_pos _).le
      _ = _ := by rw [mul_assoc,← Real.exp_add]; congr 2; ring
  have hhi : (∑ j ∈ G, ‖b j‖ * ((1:ℝ)/100)^j) ≤ A*Real.exp (17*W/2000) := by
    have hs : (∑ j ∈ G, ‖b j‖ * ((2:ℝ)/125)^j) ≤ A*Real.exp (2*W/125) :=
      (Finset.sum_le_sum_of_subset_of_nonneg
        (fun j hj => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hj).1).1)
        (fun _ _ _ => by positivity)).trans hlarge
    calc
      _ ≤ ∑ j ∈ G, (‖b j‖ * ((2:ℝ)/125)^j)*Real.exp (-15*W/2000) := Finset.sum_le_sum hG
      _ ≤ (A*Real.exp (2*W/125))*Real.exp (-15*W/2000) := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right hs (Real.exp_pos _).le
      _ = _ := by rw [mul_assoc,← Real.exp_add]; congr 2; ring
  rw [← Finset.sum_filter_add_sum_filter_not S P]
  nlinarith only [hlo,hhi]

