import Conjectures.Cuts.Refute20a9f61063251284452456cd.Bands
import Conjectures.Cuts.Refute20a9f61063251284452456cd.DecodeSpec

noncomputable section
namespace Shift20.Dir
open Finset

def reserve (C : ℝ) (P : ℕ) := Real.exp (overhead C P)

structure Budget (m K X R P H : ℕ) (u C : ℝ) : Prop where
  prime : PrimeData C
  hm : 2 ≤ m
  hk : 100 ≤ K
  hu : 1 ≤ u
  he : u^(m*m) = Real.log K
  size : Sizes m K X R (edge m u (m-1)) H

variable {m K X R P H j : ℕ} {u C s : ℝ}

theorem log_level (_hu : 1 ≤ u) (m j : ℕ) :
    Real.log (level m u j) = (j:ℝ)*m*Real.log u := by
  rw [level,Real.log_pow,Nat.cast_mul]

theorem log_base (he : u^(m*m) = Real.log K) :
    Real.log (Real.log K) = (m:ℝ)*m*Real.log u := by
  rw [← he,Real.log_pow,Nat.cast_mul]

theorem reserve_pos (C : ℝ) (P : ℕ) : 0 < reserve C P := Real.exp_pos _

theorem reserve_ge (hp : PrimeData C) (P : ℕ) : 1 ≤ reserve C P :=
  Real.one_le_exp (overhead_nonneg hp P)

theorem Budget.subset (h : Budget m K X R P H u C) (hj : j < m) :
    low m P u j ∪ high m P u j ⊆ primes K := by
  rw [parts_union h.hu hj]
  exact middle_subset h.size.hzk

theorem Budget.range (h : Budget m K X R P H u C) (hj : j < m) :
    low m P u j ∪ high m P u j ⊆ Icc (P+1) K := by
  rw [parts_union h.hu hj]
  exact middle_range h.size.hzk

theorem Budget.base (h : Budget m K X R P H u C) : 1 ≤ Real.log K :=
  h.he ▸ one_le_pow₀ h.hu

theorem Budget.cost_r (h : Budget m K X R P H u C) (hj : j < m) :
    diagonal K (approx m H R (low m P u j) (high m P u j) *
      rest R (low m P u j ∪ high m P u j)) / u^(5*m) ≤ reserve C P * Real.log K / u := by
  have hu : 0 < u := by linarith [h.hu]
  have hb : 0 < Real.log K := by linarith [h.base]
  rw [div_le_iff₀ (by positivity : 0 < u^(5*m))]
  refine (costR m H R K (by omega) (parts_disjoint m P j u) (h.subset hj)).trans ?_
  rw [parts_union h.hu hj]
  have hC : 0 < reserve C P := reserve_pos _ _
  apply (Real.log_le_log_iff (Real.exp_pos _) (by positivity)).mp
  rw [Real.log_exp, Real.log_mul (by positivity) (by positivity),Real.log_div (by positivity)
      hu.ne',Real.log_mul hC.ne' hb.ne',reserve,Real.log_exp,log_base h.he,Real.log_pow]
  push_cast
  have hk := h.hk
  linarith only [priceR_log h.prime h.hu (by omega : 2 ≤ K) h.he (by omega) P]

theorem Budget.cost_l (h : Budget m K X R P H u C) (hj : j < m) :
    diagonal K (approx m H R (low m P u j) (high m P u j) * piece m H (low m P u j)) /
      u^(2*(j+1)) ≤ reserve C P * Real.log K / u := by
  have hu : 0 < u := by linarith [h.hu]
  have hb : 0 < Real.log K := by linarith [h.base]
  rw [div_le_iff₀ (by positivity : 0 < u^(2*(j+1)))]
  refine (costL m H R K (by omega) (parts_disjoint m P j u)
    (subset_union_left.trans (h.subset hj))).trans ?_
  have hC : 0 < reserve C P := reserve_pos _ _
  apply (Real.log_le_log_iff (Real.exp_pos _) (by positivity)).mp
  rw [Real.log_exp,Real.log_mul (by positivity) (by positivity),Real.log_div (by positivity)
    hu.ne', Real.log_mul hC.ne' hb.ne',reserve,Real.log_exp,log_base h.he,Real.log_pow]
  push_cast
  have hk := h.hk
  linarith only [priceL_log h.prime h.hu (by omega : 2 ≤ K) h.he hj P]

theorem Budget.cost_pair (h : Budget m K X R P H u C) (hs : shell m u j s)
    (ht : |s| ≤ 14) :
    u^(2*j*m+12*m) * diagonal K (pair m H (low m P u j) (high m P u j) s) ≤
    2 * reserve C P * (Real.log K)^2 * u^(12*m) * level m u j := by
  have hu : 0 < u := by linarith [h.hu]
  have hb : 0 < Real.log K := by linarith [h.base]
  have hj := hs.1
  have hl : 1 ≤ level m u j := level_ge h.hu m j
  have hl' : 0 < level m u j := by linarith
  have hC : 0 < reserve C P := reserve_pos _ _
  let T := reserve C P * (Real.log K)^2 / level m u j
  have hc : 0 < T := by unfold T; positivity
  have ht' : 1 ≤ T := by
    have hm : level m u j ≤ Real.log K := by
      rw [← h.he]
      exact level_mono h.hu hj.le
    apply (le_div_iff₀ hl').mpr
    calc
      _ ≤ 1 * (Real.log K)^2 := by nlinarith [h.base]
      _ ≤ _ := mul_le_mul_of_nonneg_right (reserve_ge h.prime _) (sq_nonneg _)
  have hd : diagonal K (pair m H (low m P u j) (high m P u j) s) ≤ T + T := by
    refine (pair_cost m H K (by omega) (parts_disjoint m P j u)
      (h.subset hj) s).trans (add_le_add ?_ (h.size.hextra.trans ht'))
    apply (Real.log_le_log_iff (Real.exp_pos _) hc).mp
    unfold T
    rw [Real.log_exp,Real.log_div (by positivity) hl'.ne', Real.log_mul hC.ne' (by positivity),
      reserve,Real.log_exp,Real.log_pow,log_base h.he, log_level h.hu]
    push_cast
    linarith only [pair_log h.prime h.hu hs ht P]
  refine (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ u^(2*j*m+12*m))).trans ?_
  rw [show 2*j*m+12*m = j*m+j*m+12*m by ring,pow_add,pow_add]
  unfold T level
  exact le_of_eq (by field_simp; ring)

end Shift20.Dir
