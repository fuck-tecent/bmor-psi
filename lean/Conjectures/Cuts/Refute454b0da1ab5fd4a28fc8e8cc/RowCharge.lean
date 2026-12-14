import Conjectures.Cuts.Refute454b0da1ab5fd4a28fc8e8cc.UpperBudget
import Conjectures.Cuts.Refute454b0da1ab5fd4a28fc8e8cc.RowZero

open Finset Filter
open scoped Classical
namespace TFI
noncomputable section

lemma rowCost_le {q : ℕ} [Fact q.Prime] (K N : ℕ) (U : ℝ)
    (hr : row (q:=q) K N (center K q N) ≤ U) (hU : 0 ≤ U) :
    rowCost K q N ≤ U := by
  have hw : wt K N ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity))
  have hw0 : 0 ≤ wt K N := (Real.exp_pos _).le
  have hw2 := pow_le_pow_left₀ hw0 hw 2
  calc
    _ ≤ wt K N ^ 2 * U := mul_le_mul_of_nonneg_left hr (sq_nonneg _)
    _ ≤ 1 ^ (2:ℕ) * U := mul_le_mul_of_nonneg_right hw2 hU
    _ = _ := by simp

private lemma before_range {K q N : ℕ} [Fact q.Prime] (hK : 100 ≤ K)
    (hq : q ≤ 2*K^20) (hn : N < q^2) : rowCost K q N ≤ (K:ℝ)^102 := by
  have hk : 100 ≤ (K:ℝ) := by exact_mod_cast hK
  apply rowCost_le _ _ _ _ (by positivity)
  rw [center, ite_eq_right (by exact fun h => hn.not_ge h.1)]
  have hn1 : (N:ℝ)+1 ≤ (q:ℝ)^2 := by exact_mod_cast (show N+1 ≤ q^2 from hn)
  have hq' : (q:ℝ) ≤ 2*(K:ℝ)^20 := by exact_mod_cast hq
  calc
    _ ≤ (q:ℝ)*((N:ℝ)+1)^2 := row_zero K N
    _ ≤ (q:ℝ)*((q:ℝ)^2)^2 := by gcongr
    _ = (q:ℝ)^5 := by ring
    _ ≤ (2*(K:ℝ)^20)^5 := pow_le_pow_left₀ (by positivity) hq' 5
    _ = (K:ℝ)^100 * 32 := by ring
    _ ≤ (K:ℝ)^100 * (K:ℝ)^2 :=
      mul_le_mul_of_nonneg_left (by nlinarith only [hk]) (by positivity)
    _ = _ := by ring

private lemma after_range {K q N : ℕ} [Fact q.Prime] (hK : 100 ≤ K)
    (hq : q ≤ 2*K^20) (hn : K^80 < N) (ht : N ≤ 2*K^80)
    (he : wt K N^2 * (K:ℝ)^200 ≤ 1) : rowCost K q N ≤ (K:ℝ)^65 := by
  have hk : 100 ≤ (K:ℝ) := by exact_mod_cast hK
  have hk1 : 1 ≤ (K:ℝ) := by linarith
  have hq' : (q:ℝ) ≤ 2*(K:ℝ)^20 := by exact_mod_cast hq
  have ht' : (N:ℝ) ≤ 2*(K:ℝ)^80 := by exact_mod_cast ht
  have hn' : (N:ℝ)+1 ≤ 3*(K:ℝ)^80 := by linarith only [ht',one_le_pow₀ hk1 (n:=80)]
  have hb : row (q:=q) K N (center K q N) ≤ (K:ℝ)^200 := by
    rw [center, ite_eq_right (by exact fun h => hn.not_ge h.2.1)]
    calc
      _ ≤ (q:ℝ)*((N:ℝ)+1)^2 := row_zero K N
      _ ≤ (2*(K:ℝ)^20) * (3*(K:ℝ)^80)^2 := by gcongr
      _ = (K:ℝ)^180 * 18 := by ring
      _ ≤ (K:ℝ)^180 * (K:ℝ)^20 := mul_le_mul_of_nonneg_left
        ((show 18 ≤ (K:ℝ) by linarith only [hk]).trans
          (le_self_pow₀ hk1 (by decide))) (by positivity)
      _ = _ := by ring
  exact (mul_le_mul_of_nonneg_left hb (sq_nonneg (wt K N))).trans
    (he.trans (one_le_pow₀ hk1))

theorem cost_le_charge {K q N : ℕ} [Fact q.Prime] (hK : 100 ≤ K)
    (hq : q ≤ 2*K^20) (ht : N ≤ 2*K^80)
    (he : K^80 < N → wt K N^2 * (K:ℝ)^200 ≤ 1)
    (hrows : RowBounds K q) : rowCost K q N ≤ charge K q N := by
  have hk : 100 ≤ (K:ℝ) := by exact_mod_cast hK
  have h0 : (K:ℝ)^65 ≤ charge K q N := by
    unfold charge
    exact le_add_of_nonneg_left (by positivity)
  by_cases hn : K^80 < N
  · exact (after_range hK hq hn ht (he hn)).trans h0
  have hn' : N ≤ K^80 := le_of_not_gt hn
  by_cases hN : N < q^2
  · refine (before_range hK hq hN).trans ?_
    rw [charge, ite_eq_left (mem_Icc.mpr ⟨Nat.zero_le _,hN.le⟩)]
    exact le_trans (le_add_of_nonneg_right (by positivity))
      (le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity)))
  have hh : q^2 ≤ N := le_of_not_gt hN
  by_cases heven : Even N
  · have hcenter : center K q N = mu N q := ite_eq_left ⟨hh,hn',heven⟩
    obtain ⟨h1,h2⟩ := hrows N hh hn' heven
    have hc : rowCost K q N ≤ (K:ℝ)^21*N :=
      rowCost_le _ _ _ (by rw [hcenter]; exact h1) (by positivity)
    by_cases hs : N < K^63
    · have hs' : (N:ℝ) ≤ (K:ℝ)^63 := by exact_mod_cast hs.le
      calc
        _ ≤ (K:ℝ)^21*N := hc
        _ ≤ (K:ℝ)^21*(K:ℝ)^63 := mul_le_mul_of_nonneg_left hs' (by positivity)
        _ = (K:ℝ)^84 := by ring
        _ ≤ _ := by
          rw [charge, ite_eq_left (mem_Icc.mpr ⟨Nat.zero_le _,hs.le⟩)]
          exact le_trans (le_add_of_nonneg_left (by positivity))
            (le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity)))
    have hs' := le_of_not_gt hs
    by_cases hbad : M N * K < (N:ℝ)
    · have hmem : N ∈ smallSet K := mem_filter.mpr
        ⟨mem_Icc.mpr ⟨(one_le_pow₀ (by omega : 1 ≤ K)).trans hs',hn'⟩,heven,hbad⟩
      calc
        _ ≤ (K:ℝ)^21*N := hc
        _ ≤ (K:ℝ)^21*(K:ℝ)^80 :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hn') (by positivity)
        _ = (K:ℝ)^101 := by ring
        _ ≤ _ := by
          rw [charge, ite_eq_left hmem]
          exact le_trans (le_add_of_nonneg_left (by positivity)) (le_add_of_nonneg_right (by positivity))
    refine le_trans (rowCost_le _ _ _ ?_ (by positivity)) h0
    rw [hcenter]
    exact h2 hs' (le_of_not_gt hbad)
  refine le_trans (rowCost_le _ _ _ ?_ (by positivity)) h0
  rw [center, ite_eq_right (fun h => heven h.2.2), row_odd _ _ heven]
  positivity

end
end TFI
