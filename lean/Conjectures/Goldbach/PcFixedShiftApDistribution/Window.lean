import Conjectures.Goldbach.PcErhPrimeMobiusFourier

noncomputable section
open Finset ArithmeticFunction
open KcOmegaVeryShortAsymptotic.Basic PCFourier
open scoped Classical ComplexConjugate
namespace PCDist

theorem chooseL {Y X J T q : ℕ} (hJ : 1 ≤ J) (hJX : X ≤ J * T)
    (hq : 1 ≤ q) (hqJ : q ≤ J) (hYJ : 1000 * J ≤ Y) (hYX : Y ≤ X) :
    ∃ L : ℕ, 1 ≤ L ∧ L ≤ Y / 100 ∧ 2 * L ≤ q * T ∧ q * Y ≤ 2000 * L * J := by
  let L := q * Y / (1000 * J)
  have hpos : 0 < 1000 * J := by omega
  have hL : 1 ≤ L := (Nat.le_div_iff_mul_le hpos).mpr (by
    rw [one_mul]
    exact hYJ.trans (Nat.le_mul_of_pos_left Y hq))
  have hlow : L * (1000 * J) ≤ q * Y := Nat.div_mul_le_self _ _
  have hup : q * Y < (L+1) * (1000 * J) :=
    (Nat.div_lt_iff_lt_mul hpos).mp (Nat.lt_succ_self L)
  refine ⟨L,hL,?_,?_,?_⟩
  · apply (Nat.le_div_iff_mul_le (by decide : 0 < 100)).mpr
    apply Nat.le_of_mul_le_mul_right _ hJ
    nlinarith only [hlow,Nat.mul_le_mul_right Y hqJ,Nat.zero_le (L * J)]
  · apply Nat.le_of_mul_le_mul_right _ hJ
    nlinarith only [hlow, Nat.mul_le_mul_left q (hYX.trans hJX), Nat.zero_le (L*J)]
  · nlinarith only [hup, Nat.mul_le_mul_right J hL]

set_option maxHeartbeats 600000 in
theorem segment (grh : SingleN2sSelberg.GRHProp) :
    ∃ E : ℝ, 0 < E ∧ ∀ (X J T q m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m)
      (β : ℝ) (A Y : ℕ), 10 ≤ X → X ≤ J * T → 1 ≤ q → q ≤ J →
      |β| ≤ 1 / ((q : ℝ) * T) → 1000 * J ≤ Y → m ≤ Y → Y ≤ X → Y / 2 ≤ A → A ≤ Y →
      Real.sqrt q * ‖block (err χ) β A Y‖ ≤ E * Real.sqrt J * Real.sqrt Y * logs X ^ 3 := by
  obtain ⟨C,hC,hS⟩ := selberg_windows grh
  obtain ⟨D,hD,hP⟩ := err_sums grh
  refine ⟨100 * Real.sqrt C + 40*D,by positivity,?_⟩
  intro X J T q m _ χ β A Y hX hJX hq hqJ hβ hYJ hYT hYX hA hAY
  have hJ := hq.trans hqJ
  have hqY : m ≤ Y := by omega
  have hR : 0 ≤ logs X := le_trans zero_le_one (one_le_logs hX)
  obtain ⟨L,hL,hLY,hLq,hqL⟩ := chooseL hJ hJX hq hqJ hYJ hYX
  have hl : |β| ≤ 1 / (2 * (L:ℝ)) := by
    have hLp : (0 : ℝ) < L := by exact_mod_cast hL
    exact hβ.trans (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hLq))
  have hs := smooth_block (f := err χ) (A := A) (B := Y)
    (H := D * Real.sqrt Y * logs X ^ 3) (by positivity) hAY hL hl
    (fun n hn hn' => hP X Y m χ n hX hYX hqY (by omega) (by omega))
  apply combine_windows hC.le hD.le hR hL hqJ hqL
  refine hs.trans (add_le_add (window_l1 hC.le hR ?_) le_rfl)
  refine (hS m χ A Y L (by omega) hqY hL hLY hA).trans ?_
  have h1 : (10:ℝ) ≤ X := by exact_mod_cast hX
  have h2 : (Y:ℝ) ≤ X := by exact_mod_cast hYX
  have h3 : Real.log (4 * (Y:ℝ) + 2) ≤ logs X := small_log hX (by positivity) (by nlinarith)
  have h4 : 0 ≤ Real.log (4 * (Y:ℝ) + 2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) Y])
  gcongr

theorem interval (grh : SingleN2sSelberg.GRHProp) :
    ∃ E : ℝ, 0 < E ∧ ∀ (X J T q m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m)
      (β : ℝ) (A Y : ℕ), 10 ≤ X → X ≤ J * T → 1 ≤ q → q ≤ J →
      |β| ≤ 1 / ((q : ℝ) * T) → 1000 * J ≤ A → m ≤ A → Y ≤ X →
      Real.sqrt q * ‖block (err χ) β A Y‖ ≤ E * Real.sqrt J * Real.sqrt Y * logs X ^ 3 := by
  obtain ⟨E,hE,h⟩ := segment grh
  refine ⟨4*E, by positivity, ?_⟩
  intro X J T q m _ χ β A Y hX hJX hq hqJ hβ hAJ hAT hYX
  have hR : 0 ≤ logs X := le_trans zero_le_one (one_le_logs hX)
  induction Y using Nat.strong_induction_on with
  | ind Y ih =>
    by_cases hy : Y ≤ A
    · rw [block, Ioc_eq_empty (not_lt.mpr hy), sum_empty, norm_zero, mul_zero]
      positivity
    have hseg := h X J T q m χ β (max A (Y/2)) Y hX hJX hq hqJ hβ (by omega) (by omega) hYX
      (by omega) (by omega)
    by_cases ha : Y / 2 ≤ A
    · rw [max_eq_left ha] at hseg
      refine hseg.trans ?_
      have hnn : 0 ≤ E * Real.sqrt J * Real.sqrt Y * logs X ^ 3 := by positivity
      linarith only [hnn]
    rw [max_eq_right (by omega : A ≤ Y / 2)] at hseg
    have hprev := ih (Y / 2) (by omega) (by omega)
    rw [← join_blocks _ _ (by omega : A ≤ Y / 2) (by omega : Y / 2 ≤ Y)]
    have hsum := mul_le_mul_of_nonneg_left (norm_add_le (block (err χ) β A (Y/2))
        (block (err χ) β (Y/2) Y)) (Real.sqrt_nonneg q)
    have hh := mul_le_mul_of_nonneg_right (halve Y)
      (show 0 ≤ E * Real.sqrt J * logs X ^ 3 by positivity)
    linarith only [hsum,hseg,hprev,hh]

end PCDist
