import Mathlib
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.TypeI.TypeIIc

/-! Block (c) (owner KTc): `T₃cop` is bounded by the number of contributing dyadic boxes times
the bound for one box. -/

namespace KcSec10.TypeI

open Finset
open Classical

theorem t3cop_le_boxes (N k : ℕ) (lam : ℕ → ℝ) (ζ : ℝ) (U V K : ℕ) (V₀ : ℝ)
    (S : Finset ℕ) (J T : ℕ → ℝ × ℝ) (e Pp Bbox : ℝ) (m : ℕ)
    (hS : S ⊆ KcThm114.Aset N k lam) (hT : ∀ a, (T a).1 < (T a).2)
    (hUK : N ≤ U * 2 ^ K) (hVK : N ≤ V * 2 ^ K)
    (hL : 0 < Real.log (N : ℝ)) (hV : 0 < KcThm26.Vmass N k lam)
    (hJ : ∀ a ∈ S, e ≤ (J a).1 ∧ (J a).2 ≤ Pp) (he : 0 < e) (hU : 1 ≤ U) (hV1 : 1 ≤ V)
    (hB0 : 0 ≤ Bbox)
    (hgood : ∀ i < K, ∀ j < K, e ≤ 4 * (((U * 2 ^ i : ℕ) : ℝ) * ((V * 2 ^ j : ℕ) : ℝ)) →
      ((U * 2 ^ i : ℕ) : ℝ) * ((V * 2 ^ j : ℕ) : ℝ) < Pp →
      ‖BilSum N k lam ζ (U * 2 ^ i) (2 * (U * 2 ^ i)) (V * 2 ^ j) (2 * (V * 2 ^ j))
        (betaJ N (Real.exp (Real.log (N : ℝ) ^ ζ)) V₀ (V * 2 ^ j) (V * 2 ^ (j + 1)))
        (cPr N) (Ihat S J T)‖ ≤ Bbox)
    (hm : ∀ i < K, ((range K).filter (fun j => e / 4 ≤ ((U * 2 ^ i : ℕ) : ℝ) * V * 2 ^ j ∧
      ((U * 2 ^ i : ℕ) : ℝ) * V * 2 ^ j ≤ Pp)).card ≤ m) :
    ‖T3cop (Real.exp (Real.log (N : ℝ) ^ ζ)) N U V V₀ (Fcells N S J)‖ ≤
      Real.log (N : ℝ) ^ 2 * KcThm26.Vmass N k lam * (K * m * Bbox) := by
  rw [t3cop_eq N k lam ζ U V K V₀ S J T hS hT hUK hVK hL hV]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  gcongr
  set f : ℕ → ℕ → ℂ := fun i j =>
    BilSum N k lam ζ (U * 2 ^ i) (U * 2 ^ (i + 1)) (V * 2 ^ j) (V * 2 ^ (j + 1))
      (betaJ N (Real.exp (Real.log (N : ℝ) ^ ζ)) V₀ (V * 2 ^ j) (V * 2 ^ (j + 1)))
      (cPr N) (Ihat S J T)
  have hbound : ∀ i ∈ range K, ∀ j ∈ range K, ‖f i j‖ ≤
      if e / 4 ≤ ((U * 2 ^ i : ℕ) : ℝ) * V * 2 ^ j ∧ ((U * 2 ^ i : ℕ) : ℝ) * V * 2 ^ j ≤ Pp
      then Bbox else 0 := by
    intro i hi j hj
    have e1 : U * 2 ^ (i + 1) = 2 * (U * 2 ^ i) := by ring
    have e2 : V * 2 ^ (j + 1) = 2 * (V * 2 ^ j) := by ring
    have hprod : ((U * 2 ^ i : ℕ) : ℝ) * ((V * 2 ^ j : ℕ) : ℝ) = ((U * 2 ^ i : ℕ) : ℝ) * V * 2 ^ j := by
      push_cast; ring
    by_cases hg : e ≤ 4 * (((U * 2 ^ i : ℕ) : ℝ) * ((V * 2 ^ j : ℕ) : ℝ)) ∧
        ((U * 2 ^ i : ℕ) : ℝ) * ((V * 2 ^ j : ℕ) : ℝ) < Pp
    · rw [if_pos ⟨by rw [← hprod]; linarith, by rw [← hprod]; exact hg.2.le⟩]
      have := hgood i (mem_range.mp hi) j (mem_range.mp hj) hg.1 hg.2
      simp only [f]
      rw [e1]
      convert this using 2
      rw [e2]
    · have hfar : Pp ≤ ((U * 2 ^ i : ℕ) : ℝ) * ((V * 2 ^ j : ℕ) : ℝ) ∨
          4 * (((U * 2 ^ i : ℕ) : ℝ) * ((V * 2 ^ j : ℕ) : ℝ)) < e := by
        rcases not_and_or.mp hg with h | h
        · right; push Not at h; exact h
        · left; push Not at h; exact h
      have hz := bilSum_far_zero N k lam ζ (U * 2 ^ i) (V * 2 ^ j)
        (betaJ N (Real.exp (Real.log (N : ℝ) ^ ζ)) V₀ (V * 2 ^ j) (V * 2 ^ (j + 1)))
        (cPr N) S J T e Pp hT hJ hfar
      rw [← e1, ← e2] at hz
      have : f i j = 0 := hz
      rw [this, norm_zero]; split_ifs <;> linarith
  calc ‖∑ i ∈ range K, ∑ j ∈ range K, f i j‖
      ≤ ∑ i ∈ range K, ∑ j ∈ range K, ‖f i j‖ :=
        (norm_sum_le _ _).trans (sum_le_sum fun i _ => norm_sum_le _ _)
    _ ≤ ∑ i ∈ range K, ∑ j ∈ range K, (if e / 4 ≤ ((U * 2 ^ i : ℕ) : ℝ) * V * 2 ^ j ∧
          ((U * 2 ^ i : ℕ) : ℝ) * V * 2 ^ j ≤ Pp then Bbox else 0) :=
        sum_le_sum fun i hi => sum_le_sum fun j hj => hbound i hi j hj
    _ ≤ ∑ i ∈ range K, (m * Bbox) := by
        refine sum_le_sum fun i hi => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        gcongr
        exact_mod_cast hm i (mem_range.mp hi)
    _ = K * m * Bbox := by rw [sum_const, card_range, nsmul_eq_mul]; ring

end KcSec10.TypeI
