import Mathlib

namespace FixedCluster
open Finset

private theorem extract_class {W : ℕ} {E₀ : Finset ℕ} {T : ℝ} (n : ℕ)
    (heven : ∀ N ∈ E₀, Even N) (hW : 0 < W) (hb : 0 < T)
    (hw : (range W).card • T^n ≤ (E₀.card : ℝ)) :
    ∃ (a : ℕ) (E : Finset ℕ), a ∈ E₀ ∧ Even a ∧ E.Nonempty ∧ E ⊆ E₀ ∧
      T^n ≤ (E.card : ℝ) ∧ ∀ N ∈ E, N % W = a % W := by
  obtain ⟨r, _, hsize⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (s := E₀) (t := range W) (f := fun n => n % W) (b := T^n)
    (fun n _ => mem_range.mpr (Nat.mod_lt n hW)) (nonempty_range_iff.mpr hW.ne') hw
  let E := E₀.filter fun n => n % W = r
  have he : E.Nonempty := by
    apply card_pos.mp
    have hp : (0 : ℝ) < E.card := lt_of_lt_of_le (pow_pos hb n) hsize
    exact Nat.cast_pos.mp hp
  obtain ⟨a,ha⟩ := he
  have hma := (mem_filter.mp ha).1
  refine ⟨a, E, hma, heven a hma, ⟨a,ha⟩, filter_subset _ _, hsize, ?_⟩
  intro n hn
  exact (mem_filter.mp hn).2.trans (mem_filter.mp ha).2.symm

private theorem exceptional_at (k u v : ℕ) (hu : u = k+1) (hv : v = k+2) {X W : ℕ} {E₀ : Finset ℕ} {T : ℝ}
    (heven : ∀ N ∈ E₀, Even N) (hT : 1 ≤ T) (hX : T^v = (X : ℝ))
    (hW : 0 < W) (hWT : (W : ℝ) ≤ T) (hbad : X^u < E₀.card^v) :
    ∃ (a : ℕ) (E : Finset ℕ), a ∈ E₀ ∧ Even a ∧ E.Nonempty ∧ E ⊆ E₀ ∧
      T^k ≤ (E.card : ℝ) ∧ ∀ N ∈ E, N % W = a % W := by
  subst u
  subst v
  have ht : 0 < T := zero_lt_one.trans_le hT
  have hcard : T^(k+1) < (E₀.card : ℝ) := by
    by_contra! h
    have hle := pow_le_pow_left₀ (Nat.cast_nonneg E₀.card) h (k+2)
    rw [← pow_mul, Nat.mul_comm (k+1) (k+2), pow_mul, hX] at hle
    exact hbad.not_ge (by exact_mod_cast hle)
  have hw : (range W).card • T^k ≤ (E₀.card : ℝ) := by
    rw [card_range,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hWT (pow_nonneg ht.le k)).trans
      ((pow_succ' T k).symm.le.trans hcard.le)
  exact extract_class k heven hW ht hw

theorem exceptional {X W : ℕ} {E₀ : Finset ℕ} {T : ℝ}
    (heven : ∀ N ∈ E₀, Even N) (hT : 1 ≤ T) (hX : T^1000 = (X : ℝ))
    (hW : 0 < W) (hWT : (W : ℝ) ≤ T) (hbad : X^999 < E₀.card^1000) :
    ∃ (a : ℕ) (E : Finset ℕ), a ∈ E₀ ∧ Even a ∧ E.Nonempty ∧ E ⊆ E₀ ∧
      T^998 ≤ (E.card : ℝ) ∧ ∀ N ∈ E, N % W = a % W :=
  exceptional_at 998 999 1000 rfl rfl heven hT hX hW hWT hbad

end FixedCluster
