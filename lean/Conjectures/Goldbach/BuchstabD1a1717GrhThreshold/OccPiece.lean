import Conjectures.Goldbach.BuchstabD1a1717GrhThreshold.OccFibrePNT
import Conjectures.Goldbach.BuchstabD1a1717GrhThreshold.OccHarmonic

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, PortWangRefinedOccupationAsymptoticUpperPremise/Piece.lean.
The last cut has moved to one third.
-/

/-! A common positive tolerance in all fixed cells is obtained by continuity
of a finite sum of products. The first coordinates separate exactly because
their reciprocal weights are multiplicative on tuples. -/

open Finset Filter
open scoped Topology Classical
noncomputable section
namespace OC.Grid

variable {d n : ℕ} {g : Fin (d+1) → ℕ} {i : Fin d → ℕ} {a b e : ℝ}

private lemma positive_val {N : ℕ} {q : Fin d → ℕ} (hq : q ∈ inside N n i) :
    0 < val q := by
  exact prod_pos fun j _ => (mem_filter.mp (Fintype.mem_piFinset.mp hq j)).2.1.pos

private lemma factor_recip (N n : ℕ) (i : Fin d → ℕ) :
    (∑ q ∈ inside N n i, 1 / (val q : ℝ)) =
    ∏ j, ∑ p ∈ primes N (left n i j) (right n i j), 1 / (p:ℝ) := by
  rw [prod_univ_sum]
  simp only [inside,val,Nat.cast_prod,one_div,prod_inv_distrib]

private def inflated (n : ℕ) (i : Fin d → ℕ) (δ : ℝ) : ℝ :=
  ∏ j, ((right n i j - left n i j) / left n i j + δ)

private lemma inside_recip (hn : 0 < n) (hi : i ∈ active g n) (he : 0 < e) :
    ∀ᶠ N : ℕ in atTop, (∑ q ∈ inside N n i, 1 / (val q : ℝ)) ≤ inflated n i e := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨hic,hik⟩ := mem_filter.mp hi
  have h : ∀ᶠ N : ℕ in atTop, ∀ j : Fin d,
      (∑ p ∈ primes N (left n i j) (right n i j), 1/(p:ℝ)) ≤
        (right n i j - left n i j) / left n i j + e := by
    refine eventually_all.mpr fun j => harmonic_upper ?_ ?_ ?_ he
    · exact lt_of_lt_of_le (by norm_num) (hik.1 j).1
    · exact div_lt_div_of_pos_right (lt_add_one _) hn'
    · have hj : i j < n := mem_range.mp (Fintype.mem_piFinset.mp hic j)
      exact (div_le_one hn').mpr (by exact_mod_cast hj)
  filter_upwards [h] with N hN
  rw [factor_recip]
  exact prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => by positivity) (fun j _ => hN j)

private lemma choose_error (g : Fin (d+1) → ℕ) (n : ℕ) (a b : ℝ) (he : 0 < e) :
    ∃ δ : ℝ, 0 < δ ∧
      (∑ i ∈ active g n, (b-a+δ) * (inflated n i δ * (1 / remLo n i))) ≤
        (b-a)*total g n + e := by
  let f (δ : ℝ) := ∑ i ∈ active g n, (b-a+δ) * (inflated n i δ * (1 / remLo n i))
  have hf : Continuous f := by unfold f inflated; fun_prop
  have h0 : f 0 = (b-a)*total g n := by simp [f,inflated,total,fee,mul_sum]
  have ht : Tendsto f (𝓝[>] 0) (𝓝 ((b-a)*total g n)) := by
    rw [← h0]
    exact hf.continuousWithinAt
  exact ((show ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ from self_mem_nhdsWithin).and
    (ht.eventually_le_const (lt_add_of_pos_right _ he))).exists

private lemma piece_bound (hn : 0 < n) (hi : i ∈ active g n) (hab : a < b) (he : 0 < e)
    (hf : ∀ᶠ N : ℕ in atTop, ∀ q : Fin d → ℕ, 0 < val q →
      ((fibre N n i a b q).card : ℝ) * Real.log N ≤
        (b-a+e) * N * (1 / remLo n i) * (1 / (val q : ℝ))) :
    ∀ᶠ N : ℕ in atTop, (piece N n i a b : ℝ) * Real.log N ≤
      (b-a+e) * (inflated n i e * (1 / remLo n i)) * N := by
  have hr : 0 < remLo n i := lt_of_lt_of_le (by norm_num) (mem_filter.mp hi).2.2.1
  have hba := sub_pos.mpr hab
  filter_upwards [hf,inside_recip hn hi he] with N hN hq
  rw [piece,Nat.cast_sum,sum_mul]
  refine (sum_le_sum (fun q h => hN q (positive_val h))).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left hq (by positivity :
    0 ≤ (b-a+e) * N * (1 / remLo n i))).trans_eq (by ring)

/-- A uniform estimate for the last prime coordinate suffices for the entire grid. -/
private theorem sum_bound_of_fibres (g : Fin (d+1) → ℕ) (hn : 0 < n)
    (hab : a < b) (he : 0 < e)
    (hf : ∀ (i : Fin d → ℕ), 0.08 ≤ remLo n i → ∀ δ : ℝ, 0 < δ →
      ∀ᶠ N : ℕ in atTop, ∀ q : Fin d → ℕ, 0 < val q →
        ((fibre N n i a b q).card : ℝ) * Real.log N ≤
          (b-a+δ) * N * (1 / remLo n i) * (1 / (val q : ℝ))) :
    ∀ᶠ N : ℕ in atTop, ((∑ i ∈ active g n, piece N n i a b : ℕ) : ℝ) * Real.log N ≤
      ((b-a)*total g n+e)*N := by
  obtain ⟨δ,hδ,hcost⟩ := choose_error g n a b he
  have h : ∀ᶠ N : ℕ in atTop, ∀ i ∈ active g n, (piece N n i a b : ℝ) * Real.log N ≤
      (b-a+δ) * (inflated n i δ * (1 / remLo n i)) * N :=
    (eventually_all_finset _).mpr fun i hi =>
      piece_bound hn hi hab hδ (hf i (mem_filter.mp hi).2.2.1 δ hδ)
  filter_upwards [h] with N hN
  rw [Nat.cast_sum,sum_mul]
  refine (sum_le_sum hN).trans ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right hcost (Nat.cast_nonneg _)

/-- Upper bound for the count over all active cells of a fixed grid. -/
theorem sum_bound {d n : ℕ} (g : Fin (d+1) → ℕ) (hn : 0 < n)
    {a b e : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 2) (he : 0 < e) :
    ∀ᶠ N : ℕ in atTop, ((∑ i ∈ active g n, piece N n i a b : ℕ) : ℝ) * Real.log N ≤
      ((b-a)*total g n+e)*N :=
  sum_bound_of_fibres g hn hab he fun _ hi _ hδ => fibre_upper hi ha hab hb hδ

end OC.Grid
end
