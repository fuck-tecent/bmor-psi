import Mathlib
import Conjectures.Goldbach.Ogp03IntervalOne.Natural

open Finset Filter Topology ChowlaPoolTypeI
open scoped Classical
noncomputable section
namespace Ogp

def corr (S : Finset ℕ) (h b : ℤ) (q : ℕ) (f g : ℕ → ℂ) : ℂ :=
  ∑ n ∈ S.filter (fun n : ℕ => (n:ℤ) ≡ b [ZMOD (q:ℤ)] ∧ 0 < (n:ℤ) + h),
    f n * g ((n:ℤ)+h).toNat

lemma corr_plus (S : Finset ℕ) (m q : ℕ) (b : ℤ) (f g : ℕ → ℂ) (hm : 1 ≤ m) :
    corr S (m:ℤ) b q f g =
      ∑ n ∈ S.filter (fun n : ℕ => (n:ℤ) ≡ b [ZMOD (q:ℤ)]), f n * g (n+m) := by
  unfold corr
  refine sum_congr (Finset.ext fun n => ?_) (fun n _ => ?_)
  · simp only [mem_filter,show 0 < (n:ℤ) + m by omega, and_true]
  · rw [← Nat.cast_add, Int.toNat_natCast]

lemma corr_minus (S U : Finset ℕ) (m q : ℕ) (b : ℤ) (f g : ℕ → ℂ)
    (hs : ∀ n : ℕ, n ∈ U ↔ 0 < n ∧ n+m ∈ S) :
    corr S (-(m:ℤ)) b q f g =
      ∑ n ∈ U.filter (fun n : ℕ => (n:ℤ) ≡ b-m [ZMOD (q:ℤ)]), g n * f (n+m) := by
  unfold corr
  symm
  refine sum_nbij' (fun n => n+m) (fun n => n-m) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨hn,hb⟩ := mem_filter.mp hn
    obtain ⟨hn,hs⟩ := (hs n).mp hn
    refine mem_filter.mpr ⟨hs,?_,by dsimp;omega⟩
    simpa only [Nat.cast_add,sub_add_cancel] using hb.add_right (m:ℤ)
  · intro n hn
    obtain ⟨hn,hb,hm⟩ := mem_filter.mp hn
    have he : n-m+m = n := by omega
    refine mem_filter.mpr ⟨(hs _).mpr ⟨by omega,he.symm ▸ hn⟩,?_⟩
    rw [Nat.cast_sub (show m ≤ n by omega)]
    exact hb.sub_right _
  · exact fun n _ => Nat.add_sub_cancel n m
  · intro n hn
    have := (mem_filter.mp hn).2.2
    omega
  · intro n _
    dsimp
    rw [add_neg_cancel_right,Int.toNat_natCast,mul_comm]

lemma pay_final {r ε X R : ℝ} {q T : ℕ} {z : ℂ}
    (hR : 0 < R) (hq : 1 ≤ q) (hT : (T:ℝ) ≤ 2 * R) (hx : 1 ≤ X)
    (hz : ‖z‖ ≤ 5 * ((T:ℝ) / q * (Real.log X)^(-r+ε))) :
    (q:ℝ)/R * ‖z‖ ≤ 10 * (Real.log X)^(-r+ε) := by
  have hq' : 0 < (q:ℝ) := Nat.cast_pos.mpr hq
  have hl := Real.log_nonneg hx
  refine (mul_le_mul_of_nonneg_left hz (by positivity)).trans ?_
  calc
    _ ≤ (q:ℝ)/R * (5 * (2*R/q * (Real.log X)^(-r+ε))) := by gcongr
    _ = _ := by field_simp;ring

lemma sign_split {h : ℤ} (hh : 1 ≤ |h|) :
    1 ≤ h.natAbs ∧ (h = (h.natAbs:ℤ) ∨ h = -(h.natAbs:ℤ)) := by
  rw [← Int.natCast_natAbs] at hh
  omega

end Ogp
end
