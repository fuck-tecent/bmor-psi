import Conjectures.Goldbach.Anon05Sign.AsSBlock
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Finset Real Filter
namespace Conjectures.Goldbach.Anon05Sign_aux

theorem as_saving {X Y : ℝ} (hX : 100≤X)
    (h1 : Real.log (Real.exp 4265200 + 2) ≤ Real.sqrt X)
    (h2 : 20000000000000 ≤ X^(0.48:ℝ))
    (hY : 18 * X ≤ Y) (hY' : Y ≤ X^(1.01:ℝ)) :
    ∃ l : ℕ, 8 ≤ l ∧ 2*l*X ≤ Y ∧ Y ≤ (2*l+2)*X ∧
      (Real.exp 4265200 + 2) * Real.exp (-X/(10000000000000*(l:ℝ)^2))
        ≤ Real.exp (-Real.sqrt X) := by
  have hX' : 0 < X := by linarith
  let l := ⌊Y/(2*X)⌋₊
  have hl : 8 ≤ l := by
    apply Nat.le_floor
    rw [le_div_iff₀ (by positivity)]
    norm_num
    linarith
  have hY0 : 0 ≤ Y := by linarith
  have hL : 2*l*X ≤ Y := by
    have hL' : (l:ℝ) ≤ Y/(2*X) := Nat.floor_le (by positivity)
    rw [le_div_iff₀ (by positivity)] at hL'
    linarith
  have hU : Y ≤ (2*l+2)*X := by
    have hU' : Y/(2*X) < (l:ℝ)+1 := Nat.lt_floor_add_one _
    rw [div_lt_iff₀ (by positivity)] at hU'
    linarith
  refine ⟨l,hl,hL,hU,?_⟩
  have hl0 : 0 < (l:ℝ) := by exact_mod_cast (show 0 < l by omega)
  have hll : (l:ℝ) ≤ X^(0.01:ℝ) := by
    apply le_of_mul_le_mul_right _ hX'
    rw [←Real.rpow_add_one hX'.ne', show (0.01:ℝ)+1=1.01 by norm_num]
    nlinarith only [hL,hY',mul_nonneg hl0.le hX'.le]
  have hh : 2 * Real.sqrt X ≤ X/(10000000000000*(l:ℝ)^2) := by
    rw [le_div_iff₀ (by positivity)]
    calc
      _ = Real.sqrt X * (20000000000000 * (l:ℝ)^2) := by ring
      _ ≤ Real.sqrt X * (X^(0.48:ℝ) * (X^(0.01:ℝ))^2) := by
        apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
        exact mul_le_mul h2 (pow_le_pow_left₀ hl0.le hll 2) (sq_nonneg _) (by positivity)
      _ = X := by
        rw [Real.sqrt_eq_rpow, ←Real.rpow_mul_natCast hX'.le, ←Real.rpow_add hX',
          ←Real.rpow_add hX']
        norm_num
  rw [neg_div, ←Real.exp_log (by positivity : 0 < Real.exp 4265200 + 2),
    ←Real.exp_add,Real.exp_le_exp]
  linarith only [hh,h1]

theorem as_bilin : ∀ᶠ N : ℝ in Filter.atTop, ∀ (ξ w : ℂ) (a : ℕ),
    N^18 ≤ ‖ξ‖ → ‖ξ‖ ≤ Real.exp ((Real.log N)^(1.01:ℝ)) →
    N ≤ ‖w‖ → ‖w‖ ≤ 2*N → ‖w‖/2 ≤ |w.im| →
    N^(1/3:ℝ) ≤ (a:ℝ) → (a:ℝ) ≤ N^(0.375:ℝ) →
    ‖∑ p ∈ Icc 1 (a:ℤ) ×ˢ Icc 1 (a:ℤ),
      Complex.exp (Complex.I * ((ξ * Complex.log (1 + (p.1:ℂ)*p.2/w)).re:ℂ))‖ ≤
      (a:ℝ)^2 * Real.exp (-Real.sqrt (Real.log N)) := by
  filter_upwards [eventually_gt_atTop (0:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 100),
    (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop).eventually
      (eventually_ge_atTop (Real.log (Real.exp 4265200 + 2))),
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<0.48)).comp Real.tendsto_log_atTop).eventually
      (eventually_ge_atTop 20000000000000)] with N hN hX h1 h2 ξ w a ht ht' hn hu hang ha ha'
  have hξ : 0 < ‖ξ‖ := (pow_pos hN 18).trans_le ht
  have ha0 : 0 < (a:ℝ) := (Real.rpow_pos_of_pos hN _).trans_le ha
  have htlo := Real.log_le_log (pow_pos hN _) ht
  rw [Real.log_pow] at htlo
  have hthi := Real.log_le_log hξ ht'
  rw [Real.log_exp] at hthi
  have haN := Real.log_le_log (Real.rpow_pos_of_pos hN _) ha
  have hA := Real.log_le_log ha0 ha'
  rw [Real.log_rpow hN] at haN hA
  obtain ⟨l,hl,hT,hT',hF⟩ := as_saving hX h1 h2 (by exact_mod_cast htlo) hthi
  apply (as_local_exp hN hX hn hu hang hξ hl hT hT' (by exact_mod_cast ha0 : 0<a)
    (by linarith only [haN]) (by linarith only [hA])).trans
  exact mul_le_mul_of_nonneg_left hF (sq_nonneg _)

end Conjectures.Goldbach.Anon05Sign_aux
