import Conjectures.Goldbach.Ogp12SieveShift.SsLocal
import Conjectures.Goldbach.WeakChen17693SmallFactorTail.MertensCore

namespace Conjectures.Goldbach.Ogp12SieveShift_aux

open Finset Filter Topology Ogp12ErdosTotal_aux
noncomputable section

def ssS (c : ℤ) : ℝ := limUnder atTop (fun N : ℕ =>
  ∏ p ∈ (Icc 2 N).filter Nat.Prime, (1 - ssG c p) / (1 - 1 / (p : ℝ)))

def ssPr (z : ℝ) : Finset ℕ := (range ⌈z⌉₊).filter Nat.Prime

def ssV (c : ℤ) (z : ℝ) : ℝ := ∏ p ∈ ssPr z, (1 - ssG c p)

lemma mem_ssPr {p : ℕ} {z : ℝ} : p ∈ ssPr z ↔ p.Prime ∧ (p : ℝ) < z := by
  simp [ssPr, Nat.lt_ceil, and_comm]

lemma ssV_pos (c : ℤ) (z : ℝ) : 0 < ssV c z :=
  prod_pos fun _ h => sub_pos.mpr (ssG_mem c (mem_ssPr.mp h).1).2

def ssRatio (c : ℤ) (p : ℕ) :=
  if p.Prime then (1 - ssG c p) / (1 - 1 / (p : ℝ)) else 1

lemma ssRatio_pos (c : ℤ) (p : ℕ) : 0 < ssRatio c p := by
  by_cases hp : p.Prime
  · have h1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp.one_lt
    rw [ssRatio, ite_eq_left hp]
    exact div_pos (sub_pos.mpr (ssG_mem c hp).2)
      (sub_pos.mpr ((div_lt_iff₀ (by linarith : (0 : ℝ) < p)).2 (by simpa using h1)))
  · simp [ssRatio, hp]

lemma ssRatio_sum {c : ℤ} (hc : c ≠ 0) :
    Summable (fun p => Real.log (ssRatio c p)) := by
  have hs : Summable (fun p => ssRatio c p - 1) := by
    refine ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2 : ℕ))).mul_left 32
      ).of_norm_bounded_eventually_nat ?_
    filter_upwards [eventually_ge_atTop 11, eventually_gt_atTop c.natAbs] with p hp hpc
    rw [Real.norm_eq_abs]
    by_cases hpr : p.Prime
    swap
    · simp only [ssRatio, ite_eq_right hpr, sub_self, abs_zero]
      positivity
    have hx : (11 : ℝ) ≤ p := by exact_mod_cast hp
    have hd : 1/2 ≤ 1 - 1 / (p : ℝ) := by
      have : 1 / (p : ℝ) ≤ 1/2 := by gcongr; linarith
      linarith
    have h0 : (0 : ℝ) < 1 - 1 / (p : ℝ) := by linarith
    rw [ssRatio, ite_eq_left hpr, div_sub_one h0.ne', abs_div, abs_of_pos h0,
      show 1 - ssG c p - (1 - 1 / (p : ℝ)) = -(ssG c p - 1 / (p : ℝ)) by ring,
      abs_neg, div_le_iff₀ h0]
    exact (ssG_est hc hpr hp hpc).trans ((show 16 * (1 / (p : ℝ)^2) =
      32 * (1 / (p : ℝ)^2) * (1/2) by ring).le.trans
        (mul_le_mul_of_nonneg_left hd (by positivity)))
  simpa only [show ∀ x : ℝ, 1 + (x - 1) = x from fun x => by ring] using Real.summable_log_one_add_of_summable hs

lemma ssRatio_lim {c : ℤ} (hc : c ≠ 0) : 0 < ssS c ∧
    Tendsto (fun N => ∏ p ∈ (range N).filter Nat.Prime, (1 - ssG c p) / (1 - 1 / (p : ℝ)))
      atTop (𝓝 (ssS c)) := by
  have ht := (ssRatio_sum hc).tendsto_sum_tsum_nat.rexp
  have hm (N : ℕ) : Real.exp (∑ p ∈ range N, Real.log (ssRatio c p)) =
      ∏ p ∈ (range N).filter Nat.Prime, (1 - ssG c p) / (1 - 1 / (p : ℝ)) := by
    rw [Real.exp_sum, prod_filter]
    exact prod_congr rfl fun p _ => Real.exp_log (ssRatio_pos c p)
  have hu := ht.congr hm
  have hh (N : ℕ) : (range (N + 1)).filter Nat.Prime = (Icc 2 N).filter Nat.Prime := by
    ext p
    simp only [mem_filter, mem_range, mem_Icc]
    exact ⟨fun ⟨h, hp⟩ => ⟨⟨hp.two_le, by omega⟩, hp⟩, fun ⟨⟨_, h⟩, hp⟩ => ⟨by omega, hp⟩⟩
  have hl := hu.comp (tendsto_add_atTop_nat 1)
  simp only [Function.comp_def, hh] at hl
  rw [ssS, hl.limUnder_eq]
  exact ⟨Real.exp_pos _, hu⟩

lemma ssV_lim {c : ℤ} (hc : c ≠ 0) :
    Tendsto (fun z => Real.log z * ssV c z) atTop
      (𝓝 (Real.exp (-Real.eulerMascheroniConstant) * ssS c)) := by
  refine (ChenMertens.mertens_third_asymptotic.mul
    ((ssRatio_lim hc).2.comp (tendsto_nat_ceil_atTop (α := ℝ)))).congr fun z => ?_
  simp only [Function.comp_apply, ssV, ssPr, mul_assoc, ← prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun p hp => ?_
  have h1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr (mem_filter.mp hp).2.one_lt
  have h0 : 0 < 1 - 1 / (p : ℝ) :=
    sub_pos.mpr ((div_lt_iff₀ (by linarith : (0 : ℝ) < p)).2 (by simpa using h1))
  exact mul_div_cancel₀ _ h0.ne'

end
end Conjectures.Goldbach.Ogp12SieveShift_aux
