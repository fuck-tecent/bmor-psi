import Conjectures.Goldbach.KcOmegaSliceBound.Core

open Finset Real

set_option maxHeartbeats 1000000 in
theorem Conjectures.Goldbach.KcOmegaSliceBound : (by
  classical
  exact
    ∀ (b : ℤ) (C υ : ℝ), b ≠ 0 → Even b → 1 ≤ C → 0 < υ →
      let P : ℕ := sInf {p : ℕ | Nat.Prime p ∧ ¬ ((p:ℤ) ∣ b)}
      let P' : ℕ := sInf {p : ℕ | Nat.Prime p ∧ P < p ∧ ¬ ((p:ℤ) ∣ b)}
      υ < (P' : ℝ) →
      ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
        let L : ℝ := Real.log x
        let L2 : ℝ := Real.log L
        ∀ h i : ℕ, (h:ℝ) ≤ C * L2 → (i:ℝ) ≤ C * L2 →
          let wh : ℝ := if h = 0 then 1 else ((P:ℝ)-1)/((P:ℝ)-2)
          let Nhi : ℕ := ((Finset.range (Nat.floor x + 1)).filter (fun p => Nat.Prime p ∧ (p:ℤ) ≠ b ∧ (Int.natAbs ((p:ℤ) - b)).factorization P = h ∧ ArithmeticFunction.cardFactors ((Int.natAbs ((p:ℤ) - b)) / P^h) = i + 1)).card
          (Nhi : ℝ) ≤ K * (wh * x / ((P:ℝ)^h * L^2)) * Real.exp (υ * L2) * υ^(-(i:ℝ))) := by
  classical
  intro b C u hb hbe hC hu P P' huP
  obtain ⟨K, hK, x0, hx0⟩ := KcSlice.integer_bound b hb hbe C u hC hu huP
  refine ⟨K * 2 * (2 : ℝ) ^ u, by positivity, max 16 (x0 : ℝ), ?_⟩
  intro X hX L L2 h i hh hi w Nhi
  have hX16 : 16 ≤ X := (le_max_left _ _).trans hX
  have hX0 : 0 < X := by linarith
  let Y := Nat.ceil X
  have hXY : X ≤ (Y : ℝ) := Nat.le_ceil X
  have hY0 : 0 < (Y : ℝ) := hX0.trans_le hXY
  have hx0Y : x0 ≤ Y := by
    have hh : (x0 : ℝ) ≤ (Y : ℝ) := ((le_max_right _ _).trans hX).trans hXY
    exact_mod_cast hh
  have hY2 : (Y : ℝ) ≤ 2 * X := by
    have hc := Nat.ceil_le_floor_add_one X
    have hcR : (Y : ℝ) ≤ (Nat.floor X : ℝ) + 1 := by exact_mod_cast hc
    have hf := Nat.floor_le hX0.le
    linarith
  have hlog16 : Real.log 16 ≤ L := Real.log_le_log (by norm_num) hX16
  have hL0 : 0 < L := by linarith [KcSieve.log_sixteen_gt]
  have hlogXY : L ≤ Real.log (Y : ℝ) := Real.log_le_log hX0 hXY
  have hlogY0 : 0 < Real.log (Y : ℝ) := hL0.trans_le hlogXY
  have hL2Y : L2 ≤ Real.log (Real.log (Y : ℝ)) := Real.log_le_log hL0 hlogXY
  have hlogY2 : Real.log (Y : ℝ) ≤ 2 * L := by
    have hc := Real.log_le_log hY0 hY2
    rw [Real.log_mul (by norm_num) hX0.ne'] at hc
    have hlog2 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by linarith : (2 : ℝ) ≤ X)
    linarith
  have hL2Y2 : Real.log (Real.log (Y : ℝ)) ≤ Real.log 2 + L2 := by
    have hc := Real.log_le_log hlogY0 hlogY2
    rw [Real.log_mul (by norm_num) hL0.ne'] at hc
    exact hc
  have hP3 : 3 ≤ P := KcSieve.Pb_ge_three b hb hbe
  have hw : 1 ≤ w := by
    have hg := KcSieve.g_ge_one P hP3
    dsimp only [w]
    split_ifs <;> linarith
  have hw0 : 0 ≤ w := by linarith
  have hcnt : Nhi ≤ (KcSlice.sliceSet b Y h i).card := by
    apply Finset.card_le_card
    intro p hp
    obtain ⟨hprange, hpred⟩ := Finset.mem_filter.mp hp
    apply Finset.mem_filter.mpr
    refine ⟨?_, hpred⟩
    have hfY : Nat.floor X ≤ Y := by
      exact_mod_cast (Nat.floor_le hX0.le).trans hXY
    have hpN := Finset.mem_range.mp hprange
    exact Finset.mem_range.mpr (by omega)
  have hc := hx0 Y hx0Y h i
    (hh.trans (mul_le_mul_of_nonneg_left hL2Y (by linarith)))
    (hi.trans (mul_le_mul_of_nonneg_left hL2Y (by linarith)))
  have hnum : w * (Y : ℝ) ≤ 2 * (w * X) := by nlinarith
  have hden : (P : ℝ) ^ h * L ^ 2 ≤ (P : ℝ) ^ h * Real.log (Y : ℝ) ^ 2 := by gcongr
  have hden0 : 0 < (P : ℝ) ^ h * L ^ 2 := by
    have hP0 : (0 : ℝ) < P := by exact_mod_cast (show 0 < P by omega)
    positivity
  have hdiv := mul_le_mul hnum (one_div_le_one_div_of_le hden0 hden)
    (by positivity : 0 ≤ 1 / ((P : ℝ) ^ h * Real.log (Y : ℝ) ^ 2)) (by positivity : 0 ≤ 2 * (w * X))
  have hdiv' : w * (Y : ℝ) / ((P : ℝ) ^ h * Real.log (Y : ℝ) ^ 2) ≤
      2 * (w * X / ((P : ℝ) ^ h * L ^ 2)) := by convert hdiv using 1 <;> ring
  have hexp : Real.exp (u * Real.log (Real.log (Y : ℝ))) ≤ (2 : ℝ) ^ u * Real.exp (u * L2) := by
    have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hL2Y2 hu.le)
    have heq : Real.exp (u * (Real.log 2 + L2)) = (2 : ℝ) ^ u * Real.exp (u * L2) := by
      rw [mul_add, Real.exp_add, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      congr 2
      ring
    rwa [heq] at he
  have hcntR : (Nhi : ℝ) ≤ ((KcSlice.sliceSet b Y h i).card : ℝ) := by exact_mod_cast hcnt
  calc
    (Nhi : ℝ) ≤ K * ((w * (Y : ℝ) / ((P : ℝ) ^ h * Real.log (Y : ℝ) ^ 2)) *
      Real.exp (u * Real.log (Real.log (Y : ℝ))) * u ^ (-(i : ℝ))) := hcntR.trans hc
    _ ≤ K * ((2 * (w * X / ((P : ℝ) ^ h * L ^ 2))) *
      ((2 : ℝ) ^ u * Real.exp (u * L2)) * u ^ (-(i : ℝ))) := by gcongr
    _ = _ := by ring
