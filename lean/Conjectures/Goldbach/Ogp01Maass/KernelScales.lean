import Conjectures.Goldbach.Ogp01Maass.KernelTransfer

noncomputable section
namespace MaassReduction.Harcos.KernelAux
open Finset Filter MaassMode
open scoped Topology ContDiff

lemma beat_poly {b : ℝ} (hb : 1 < b) (k : ℕ) (A : ℝ) :
    ∃ L : ℕ, ∀ n : ℕ, L ≤ n → A * n^k ≤ b^n := by
  have hp : 0 < b := by linarith
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt k hb).const_mul A
  rw [mul_zero] at ht
  obtain ⟨L,hL⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds zero_lt_one))
  refine ⟨L, fun n hn => ?_⟩
  have he : A * ((n:ℝ)^k / b^n) < 1 := hL n hn
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul] at he
  exact he.le

set_option maxRecDepth 4096 in
lemma index_growth {b : ℝ} (hb : 1 < b) {C : ℝ} (hc : 0 < C) :
    ∃ L : ℕ, ∀ n : ℕ, L ≤ n → ((C*((n:ℝ)+3)^2)^2) ^ (431:ℕ) ≤ b^n := by
  obtain ⟨L,hL⟩ := beat_poly hb 1724 (((C*4^2)^2)^431)
  refine ⟨max 1 L,fun n hn => ?_⟩
  obtain ⟨h,h'⟩ := max_le_iff.mp hn
  have hi : (1:ℝ) ≤ n := by exact_mod_cast h
  calc
    _ ≤ ((C*(4*(n:ℝ))^2)^2)^431 := by gcongr; linarith
    _ = ((C*4^2)^2)^431 * (n:ℝ)^1724 := by
      rw [mul_pow 4,← mul_assoc,mul_pow (C*4^2),mul_pow ((C*4^2)^2),← pow_mul (n:ℝ),← pow_mul (n:ℝ)]
    _ ≤ _ := hL n h'

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
lemma scales {b : ℝ} (hb : 1 < b) {C : ℝ} (hc : 0 < C) (N : ℕ) :
    ∃ L : ℕ, ∀ R : ℕ, L ≤ R → ∀ M : ℝ, 1 ≤ M → M^1724 ≤ 2*(R:ℝ)^430 →
    ∃ m : ℕ, 2 ≤ (R:ℝ) ∧ (N:ℝ) ≤ R ∧ M ≤ R ∧
      b*(2*(R:ℝ)^430) ≤ b^m ∧ Real.sqrt (b^m) ≤ 2*b*(R:ℝ)^215 ∧
      C*((m:ℝ)+1)^2*M^2 ≤ R := by
  obtain ⟨L,hL⟩ := index_growth hb hc
  obtain ⟨P,hP⟩ := exists_nat_gt (b^L)
  refine ⟨max (max 2 N) P,fun R hr M hm hk => ?_⟩
  obtain ⟨h,h'⟩ := max_le_iff.mp hr
  obtain ⟨h₂,hN⟩ := max_le_iff.mp h
  have hR : 2 ≤ (R:ℝ) := by exact_mod_cast h₂
  have hR' : 1 ≤ (R:ℝ) := by linarith
  have hb' : 0 < b := by linarith
  have hx : (R:ℝ) ≤ 2*(R:ℝ)^430 :=
    (le_self_pow₀ hR' (by decide : 430 ≠ 0)).trans (by linarith [show 0 ≤ (R:ℝ)^430 by positivity])
  have hu : 2*(R:ℝ)^430 ≤ (R:ℝ)^431 := by
    rw [show 431 = 430+1 by rfl,pow_succ _ 430,mul_comm 2]
    gcongr
  obtain ⟨n,hl,hh⟩ := exists_nat_pow_near (hR'.trans hx) hb
  have hn : L ≤ n := by
    by_contra! he
    exact (hP.trans_le ((Nat.cast_le.mpr h').trans hx)).not_ge
      (hh.le.trans (pow_le_pow_right₀ hb.le he))
  have hM : M^4 ≤ (R:ℝ) := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 431 ≠ 0)).mp
    rw [← pow_mul]
    exact hk.trans hu
  refine ⟨n+2,hR,by exact_mod_cast hN,(le_self_pow₀ hm (by decide)).trans hM,?_,?_,?_⟩
  · rw [show n+2=n+1+1 by rfl,pow_succ,mul_comm b]
    exact mul_le_mul_of_nonneg_right hh.le hb'.le
  · rw [Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    rw [pow_add,mul_pow (2*b),← pow_mul (R:ℝ),mul_pow 2]
    change b^n*b^2 ≤ 2^2*b^2*(R:ℝ)^430
    refine (mul_le_mul_of_nonneg_right hl (sq_nonneg b)).trans ?_
    nlinarith only [show 0 ≤ b^2*(R:ℝ)^430 by positivity]
  · have h₁ : (C*((n:ℝ)+3)^2)^2 ≤ R := by
      apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 431 ≠ 0)).mp
      exact (hL n hn).trans (hl.trans hu)
    push_cast
    rw [show (n:ℝ)+2+1 = n+3 by ring]
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2 ≠ 0)).mp
    rw [mul_pow (C*((n:ℝ)+3)^2),← pow_mul M,sq (R:ℝ)]
    exact mul_le_mul h₁ hM (by positivity) (by positivity)

end MaassReduction.Harcos.KernelAux
end

