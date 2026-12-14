import Conjectures.Cuts.Refute454b0da1ab5fd4a28fc8e8cc.Base

open Finset Filter
open scoped Classical
namespace TFI
noncomputable section

theorem prime_scale (L : ℕ) :
    ∃ K q : ℕ, L ≤ K ∧ q.Prime ∧ q % 8 = 3 ∧ K^20 ≤ q ∧ q ≤ 2*K^20 := by
  let B := max L 100
  obtain ⟨q, hq, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq (B^20)
    (q := 8) (a := 3) (by decide) (by decide)
  let K := Nat.findGreatest (fun u : ℕ => u^20 ≤ q) q
  have hBq : B ≤ q := (Nat.le_self_pow (by decide : 20 ≠ 0) B).trans hq.le
  have hBK : B ≤ K := Nat.le_findGreatest (P := fun u : ℕ => u^20 ≤ q) hBq hq.le
  refine ⟨K,q,(le_max_left ..).trans hBK,hp,hmod,
    Nat.findGreatest_spec (P := fun u : ℕ => u^20 ≤ q) hBq hq.le,?_⟩
  have hs : q < (K+1)^20 := by
    by_contra! hn
    have h' := (Nat.le_self_pow (by decide : 20 ≠ 0) (K+1)).trans hn
    exact (Nat.findGreatest_is_greatest (P := fun u : ℕ => u^20 ≤ q)
      (n := q) (k := K+1) (Nat.lt_succ_self K) h') hn
  have hk : 100 ≤ K := (le_max_right ..).trans hBK
  have ha : 100 * (K+1) ≤ 101 * K := by omega
  apply hs.le.trans
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 100^20 by decide)
  calc
    _ = (100 * (K+1))^20 := (mul_pow ..).symm
    _ ≤ (101 * K)^20 := Nat.pow_le_pow_left ha _
    _ = 101^20 * K^20 := mul_pow ..
    _ ≤ (100^20 * 2) * K^20 := Nat.mul_le_mul_right _ (by decide)
    _ = _ := Nat.mul_assoc ..

theorem scale_log :
    ∀ᶠ K : ℕ in atTop, ∀ N : ℕ, 1 ≤ N → N ≤ K^80 →
      Real.log N ^ 2 ≤ (K : ℝ) / 1000000 := by
  have lim := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [lim.eventually (gt_mem_nhds (show (0:ℝ) < 1 / 6400000000 by norm_num)),
    eventually_ge_atTop 1] with K h hK N hN hNK
  have hKp : 0 < (K : ℝ) := Nat.cast_pos.mpr hK
  have hk : Real.log K ^ 2 / K < 1 / 6400000000 := by
    simpa only [Function.comp_apply, one_mul, add_zero] using h
  have h0 : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have h1 : Real.log N ≤ 80 * Real.log K := calc
    _ ≤ Real.log ((K:ℝ) ^ 80) :=
      Real.log_le_log (by linarith) (by exact_mod_cast hNK)
    _ = _ := by rw [Real.log_pow]; norm_num
  have h2 := pow_le_pow_left₀ (Real.log_nonneg h0) h1 2
  have h3 := (div_lt_iff₀ hKp).mp hk
  linarith

theorem scale_tail :
    ∀ᶠ K : ℕ in atTop, ∀ N : ℕ, K^80 < N →
      wt K N ^ 2 * (K:ℝ)^200 ≤ 1 := by
  have lim := (Real.tendsto_exp_div_pow_atTop 200).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [lim.eventually_ge_atTop 1, eventually_ge_atTop 1] with K h hK N hN
  have hK1 : 1 ≤ (K:ℝ) := by exact_mod_cast hK
  have hKp : 0 < (K : ℝ) := by linarith
  have h0 : (K : ℝ)^200 ≤ Real.exp K := by
    have hh : 1 ≤ Real.exp (K:ℝ) / (K:ℝ)^200 := h
    exact (one_le_div (by positivity)).mp hh
  have h1 : (K : ℝ) ≤ N / (K : ℝ)^78 := by
    rw [le_div_iff₀ (by positivity)]
    calc
      _ = (K:ℝ)^79 := by ring
      _ ≤ (K:ℝ)^80 := pow_le_pow_right₀ hK1 (by decide)
      _ ≤ _ := by exact_mod_cast hN.le
  unfold wt
  rw [neg_div, Real.exp_neg, inv_pow, inv_mul_le_iff₀ (by positivity), mul_one]
  exact h0.trans ((Real.exp_le_exp.mpr h1).trans (le_self_pow₀
    (Real.one_le_exp_iff.mpr (by linarith)) (by decide)))

end
end TFI
