import Mathlib
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Defs

/-! Block (d), KTd: elementary facts for cases (2) and (3) of the proof of Theorem 1.14:
monotonicity of `R_a` in the interval, the trivial bound for short intervals, the lower
bound `(10.13)` for `w(T,l)`, and the extension of a subinterval to length `l`. -/

namespace KcSec10.Cases

open Finset

lemma Rsum_nonneg_terms (N a : ℕ) (x y : ℝ) :
    ∀ p ∈ (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ x ≤ (p : ℝ) ∧
      (p : ℝ) ≤ y ∧ a ∣ (N - p) ∧ Nat.Prime ((N - p) / a)),
      0 ≤ Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ) := by
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_Icc] at hp
  have h1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.1.1
  have h2 : (1 : ℝ) ≤ (((N - p) / a : ℕ) : ℝ) := by exact_mod_cast hp.2.2.2.2.2.one_lt.le
  exact mul_nonneg (Real.log_nonneg h1) (Real.log_nonneg h2)

lemma Rsum_nonneg (N a : ℕ) (x y : ℝ) : 0 ≤ KcThm114.Rsum N a x y :=
  Finset.sum_nonneg (Rsum_nonneg_terms N a x y)

/-- `R_a` is monotone in the interval. -/
lemma Rsum_mono (N a : ℕ) (x y x' y' : ℝ) (hx : x' ≤ x) (hy : y ≤ y') :
    KcThm114.Rsum N a x y ≤ KcThm114.Rsum N a x' y' := by
  unfold KcThm114.Rsum
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    simp only [Finset.mem_filter] at hp ⊢
    exact ⟨hp.1, hp.2.1, by linarith [hp.2.2.1], by linarith [hp.2.2.2.1], hp.2.2.2.2⟩
  · intro p hp _
    exact Rsum_nonneg_terms N a x' y' p hp

/-- The trivial bound `R_a([x,y]) ≤ L² (y - x + 1)`. -/
lemma Rsum_le_short (N a : ℕ) (x y : ℝ) (hxy : x ≤ y) :
    KcThm114.Rsum N a x y ≤ Real.log (N : ℝ) ^ 2 * (y - x + 1) := by
  classical
  set P := (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ x ≤ (p : ℝ) ∧
      (p : ℝ) ≤ y ∧ a ∣ (N - p) ∧ Nat.Prime ((N - p) / a))
  have hterm : ∀ p ∈ P, Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ) ≤
      Real.log (N : ℝ) ^ 2 := by
    intro p hp
    simp only [P, Finset.mem_filter, Finset.mem_Icc] at hp
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.1.1
    have hpN : (p : ℝ) ≤ N := by exact_mod_cast hp.1.2
    have hq1 : (1 : ℝ) ≤ (((N - p) / a : ℕ) : ℝ) := by exact_mod_cast hp.2.2.2.2.2.one_lt.le
    have hqN : (((N - p) / a : ℕ) : ℝ) ≤ N := by
      have : (N - p) / a ≤ N := le_trans (Nat.div_le_self _ _) (Nat.sub_le _ _)
      exact_mod_cast this
    have l1 : Real.log (p : ℝ) ≤ Real.log N := Real.log_le_log (by linarith) hpN
    have l2 : Real.log (((N - p) / a : ℕ) : ℝ) ≤ Real.log N := Real.log_le_log (by linarith) hqN
    rw [sq]
    exact mul_le_mul l1 l2 (Real.log_nonneg hq1) (le_trans (Real.log_nonneg hp1) l1)
  have hcard : (P.card : ℝ) ≤ y - x + 1 := by
    rcases lt_or_ge y 0 with hy0 | hy0
    · have : P = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro p hp
        simp only [P, Finset.mem_filter] at hp
        have : (0 : ℝ) ≤ p := Nat.cast_nonneg p
        linarith [hp.2.2.2.1]
      rw [this, Finset.card_empty, Nat.cast_zero]; linarith
    have hsub : P ⊆ Finset.Icc (Nat.ceil x) (Nat.floor y) := by
      intro p hp
      simp only [P, Finset.mem_filter] at hp
      exact Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr hp.2.2.1, Nat.le_floor hp.2.2.2.1⟩
    have h1 := Finset.card_le_card hsub
    rw [Nat.card_Icc] at h1
    have h2 : ((Nat.floor y + 1 - Nat.ceil x : ℕ) : ℝ) ≤ y - x + 1 := by
      have hfl : (Nat.floor y : ℝ) ≤ y := Nat.floor_le hy0
      rcases le_or_gt (Nat.ceil x) (Nat.floor y + 1) with h | h
      · rw [Nat.cast_sub h]
        push_cast
        have hce : x ≤ (Nat.ceil x : ℝ) := Nat.le_ceil x
        linarith
      · rw [Nat.sub_eq_zero_of_le h.le, Nat.cast_zero]; linarith
    calc (P.card : ℝ) ≤ ((Nat.floor y + 1 - Nat.ceil x : ℕ) : ℝ) := by exact_mod_cast h1
      _ ≤ _ := h2
  have hL2 : 0 ≤ Real.log (N : ℝ) ^ 2 := sq_nonneg _
  calc KcThm114.Rsum N a x y ≤ ∑ _p ∈ P, Real.log (N : ℝ) ^ 2 := Finset.sum_le_sum hterm
    _ = (P.card : ℝ) * Real.log (N : ℝ) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (y - x + 1) * Real.log (N : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hcard hL2
    _ = _ := by ring

/-- `|R - M| ≤ R + M` for `R, M ≥ 0`. -/
lemma abs_sub_le_add_of_nonneg {R M : ℝ} (hR : 0 ≤ R) (hM : 0 ≤ M) : |R - M| ≤ R + M := by
  rw [abs_le]; constructor <;> linarith

/-- `(10.13)`: `P⁺ (N - P⁻) ≥ N l / 2`. -/
lemma prod_ge (N : ℕ) (Pm Pp l : ℝ) (hPm : 0 ≤ Pm) (hPp : Pp ≤ (N : ℝ)) (hl : 0 ≤ l)
    (hlP : l ≤ Pp - Pm) : (N : ℝ) * l / 2 ≤ Pp * ((N : ℝ) - Pm) := by
  rcases le_or_gt ((N : ℝ) / 2) Pp with h | h
  · have hB : l ≤ (N : ℝ) - Pm := by linarith
    nlinarith
  · have hB : (N : ℝ) / 2 ≤ (N : ℝ) - Pm := by linarith
    have hA : l ≤ Pp := by linarith
    nlinarith

/-- For `l ≤ N^(4/5)`: `w(T,l) ≥ l N^(1/20) / 2`. -/
lemma wTl_ge_short (N : ℕ) (Pm Pp l : ℝ) (hN : 1 ≤ (N : ℝ)) (hPm : 0 ≤ Pm) (hPp : Pp ≤ (N : ℝ))
    (hl : 0 ≤ l) (hlP : l ≤ Pp - Pm) (hlN : l ≤ (N : ℝ) ^ ((4 : ℝ) / 5)) :
    l * (N : ℝ) ^ ((1 : ℝ) / 20) / 2 ≤ KcThm114.wTl N Pm Pp l := by
  unfold KcThm114.wTl
  have hN0 : (0 : ℝ) ≤ N := by linarith
  set n : ℝ := (N : ℝ) ^ ((1 : ℝ) / 20) with hn
  have hn0 : 0 ≤ n := Real.rpow_nonneg hN0 _
  have hn4 : n ^ 4 = (N : ℝ) ^ ((1 : ℝ) / 5) := by
    rw [hn, ← Real.rpow_natCast, ← Real.rpow_mul hN0]; norm_num
  have hn16 : n ^ 16 = (N : ℝ) ^ ((4 : ℝ) / 5) := by
    rw [hn, ← Real.rpow_natCast, ← Real.rpow_mul hN0]; norm_num
  have hn20 : n ^ 20 = (N : ℝ) := by
    rw [hn, ← Real.rpow_natCast, ← Real.rpow_mul hN0]; norm_num
  set Q := Pp * ((N : ℝ) - Pm) with hQ
  have hQ0 : 0 ≤ Q := by
    have := prod_ge N Pm Pp l hPm hPp hl hlP
    have : 0 ≤ (N : ℝ) * l / 2 := by positivity
    linarith
  set W := Q ^ ((1 : ℝ) / 4) with hW
  have hW0 : 0 ≤ W := Real.rpow_nonneg hQ0 _
  have hW4 : W ^ 4 = Q := by
    rw [hW, ← Real.rpow_natCast, ← Real.rpow_mul hQ0]; norm_num
  set s := Real.sqrt l with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg l
  have hs2 : s ^ 2 = l := Real.sq_sqrt hl
  -- `W ≥ s n / 2`
  have hWge : s * n / 2 ≤ W := by
    have h1 : (s * n / 2) ^ 4 ≤ W ^ 4 := by
      rw [hW4]
      have e : (s * n / 2) ^ 4 = (s ^ 2) ^ 2 * n ^ 4 / 16 := by ring
      rw [e, hs2]
      have hprod := prod_ge N Pm Pp l hPm hPp hl hlP
      have hlN' : l ≤ n ^ 16 := by rw [hn16]; exact hlN
      have hll : l ^ 2 * n ^ 4 ≤ l * n ^ 20 := by
        have : l * n ^ 4 * l ≤ l * n ^ 4 * n ^ 16 :=
          mul_le_mul_of_nonneg_left hlN' (by positivity)
        nlinarith
      rw [hn20] at hll
      nlinarith
    exact le_of_pow_le_pow_left₀ (by norm_num) hW0 h1
  calc l * n / 2 = s * (s * n / 2) := by rw [← hs2]; ring
    _ ≤ s * W := mul_le_mul_of_nonneg_left hWge hs0

/-- Extension of a subinterval of `[0,N]` of length `≤ l` to one of length exactly `l`. -/
lemma extend (N : ℕ) (l u v : ℝ) (hu : 0 ≤ u) (huv : u ≤ v) (hvl : v - u ≤ l)
    (hv : v ≤ (N : ℝ)) (hlN : l ≤ (N : ℝ)) :
    ∃ x' : ℝ, 0 ≤ x' ∧ x' ≤ u ∧ v ≤ x' + l ∧ x' + l ≤ (N : ℝ) := by
  refine ⟨min u ((N : ℝ) - l), le_min hu (by linarith), min_le_left _ _, ?_, ?_⟩
  · rcases le_total u ((N : ℝ) - l) with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  · have := min_le_right u ((N : ℝ) - l)
    linarith

end KcSec10.Cases
