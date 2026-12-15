import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

open scoped BigOperators
open Finset

namespace GiraudCubic

variable {N : ℕ}

def pairs (N : ℕ) : Finset (Finset (Fin N)) := univ.powersetCard 2

def deg (F : Finset (Finset (Fin N))) (p : Finset (Fin N)) : ℕ :=
  ((univ : Finset (Fin N)).filter (fun k => k ∉ p ∧ insert k p ∈ F)).card

def gap (F : Finset (Finset (Fin N))) (p : Finset (Fin N)) : ℕ :=
  ((univ : Finset (Fin N)).filter (fun k => k ∉ p ∧ insert k p ∉ F)).card

theorem degree_fibre (F : Finset (Finset (Fin N))) (hF : ∀ e ∈ F, e.card = 3)
    (p : Finset (Fin N)) (hp : p.card = 2) :
    deg F p = (F.filter (fun e => p ⊆ e)).card := by
  classical
  unfold deg
  refine Finset.card_bij (fun w _ => insert w p) ?_ ?_ ?_
  · intro w hw
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).2.2, Finset.subset_insert _ _⟩
  · intro w₁ _ w₂ hw₂ heq
    have hw : w₁ ∈ insert w₂ p := heq ▸ Finset.mem_insert_self _ _
    exact (Finset.mem_insert.mp hw).resolve_right (by
      intro hw₁
      have hm : w₂ ∈ insert w₁ p := heq.symm ▸ Finset.mem_insert_self _ _
      exact (Finset.mem_filter.mp hw₂).2.1
        ((Finset.mem_insert.mp hm).elim (fun hh => hh.symm ▸ hw₁) id))
  · intro e he
    rcases Finset.mem_filter.mp he with ⟨he, hs⟩
    have hd : (e \ p).card = 1 := by
      rw [Finset.card_sdiff_of_subset hs, hF e he, hp]
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hd
    have hwm : w ∈ e \ p := hw.symm ▸ Finset.mem_singleton_self _
    rcases Finset.mem_sdiff.mp hwm with ⟨hwe, hwp⟩
    refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwp, ?_⟩, ?_⟩
    all_goals
      have hz : insert w p = e := Finset.eq_of_subset_of_card_le
        (Finset.insert_subset hwe hs) (by rw [hF e he, Finset.card_insert_of_notMem hwp, hp])
    · exact hz ▸ he
    · exact hz

theorem sum_codegree (F : Finset (Finset (Fin N))) (hF : ∀ e ∈ F, e.card = 3) :
    (∑ p ∈ pairs N, deg F p) = 3 * F.card := by
  classical
  calc
    _ = ∑ p ∈ pairs N, ∑ e ∈ F, if p ⊆ e then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [degree_fibre F hF p (Finset.mem_powersetCard.mp hp).2,
        Finset.card_eq_sum_ones, Finset.sum_filter]
    _ = ∑ e ∈ F, ∑ p ∈ pairs N, if p ⊆ e then 1 else 0 := Finset.sum_comm
    _ = ∑ _e ∈ F, 3 := by
      apply Finset.sum_congr rfl
      intro e he
      rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
      have hf : (pairs N).filter (fun p => p ⊆ e) = e.powersetCard 2 := by
        ext p
        simp only [pairs, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
        exact and_comm
      rw [hf, Finset.card_powersetCard, hF e he]
      decide
    _ = _ := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]

theorem degree_gap (F : Finset (Finset (Fin N))) (p : Finset (Fin N)) (hp : p.card = 2) :
    deg F p + gap F p = N - 2 := by
  classical
  have he : ((univ : Finset (Fin N)) \ p).card = N - 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hp]
  rw [← he, ← Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin N)) \ p)
    (fun k => insert k p ∈ F)]
  simp only [deg, gap, Finset.filter_filter, Finset.sdiff_eq_filter]

theorem tangent (D m x : ℚ) (hm : D ≤ 2 * m) (hx : 0 ≤ x) :
    (x + 1/2)^2 * (D - x) ≤ (m + 1/2)^2 * (D - m) +
      ((m + 1/2) * (2*D - 3*m - 1/2)) * (x-m) := by
  have hp : (x-m)^2 * (D - 2*m - 1 - x) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith)
  linarith only [hp, (show
    (x + 1/2)^2 * (D - x) - ((m + 1/2)^2 * (D - m) +
      ((m + 1/2) * (2*D - 3*m - 1/2)) * (x-m)) =
    (x-m)^2 * (D - 2*m - 1 - x) by ring)]

theorem sum_tangent {α : Type} (s : Finset α) (d : α → ℚ) (D m : ℚ)
    (hd : ∀ i ∈ s, 0 ≤ d i) (hm : D ≤ 2*m)
    (hmass : ∑ i ∈ s, d i = (s.card : ℚ)*m) :
    (∑ i ∈ s, (d i + 1/2)^2 * (D - d i)) ≤
      (s.card : ℚ) * (D-m) * (m+1/2)^2 := by
  calc
    _ ≤ ∑ i ∈ s, ((m+1/2)^2 * (D-m) +
        ((m+1/2) * (2*D - 3*m - 1/2)) * (d i - m)) :=
      Finset.sum_le_sum fun i hi => tangent D m (d i) hm (hd i hi)
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
        Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hmass, sub_self, mul_zero, add_zero]
      ring

theorem main (N : ℕ) (F : Finset (Finset (Fin N)))
    (hN : 4 ≤ N) (hF : ∀ e ∈ F, e.card = 3)
    (hl : N.choose 3 ≤ 2 * F.card) :
    (∑ p ∈ pairs N, ((deg F p : ℚ) + 1/2)^2 * (gap F p : ℚ)) ≤
      3 * ((N.choose 3 - F.card : ℕ) : ℚ) *
        (3 * (F.card : ℚ) / (N.choose 2 : ℚ) + 1/2)^2 := by
  classical
  let D : ℚ := (N-2 : ℕ)
  let b : ℚ := (N.choose 2 : ℕ)
  let m : ℚ := 3*(F.card : ℚ)/b
  have hbil : (pairs N).card = N.choose 2 := by
    simp [pairs, Finset.card_powersetCard]
  have hb : 0 < b := by
    dsimp [b]
    exact_mod_cast Nat.choose_pos (show 2 ≤ N by omega)
  have hmass : ∑ i ∈ pairs N, (deg F i : ℚ) = ((pairs N).card : ℚ) * m := by
    rw [← Nat.cast_sum, sum_codegree F hF]
    simp only [hbil, Nat.cast_mul, Nat.cast_ofNat]
    dsimp [m, b]
    have hb0 : (N.choose 2 : ℚ) ≠ 0 := ne_of_gt hb
    field_simp [hb0]
  have h3 : (3 : ℚ) * (N.choose 3 : ℚ) = b * D := by
    dsimp [b,D]
    exact_mod_cast (by simpa [mul_comm] using Nat.choose_succ_right_eq N 2 :
      3 * N.choose 3 = N.choose 2 * (N - 2))
  have hmEq : b*m = 3*(F.card : ℚ) := by
    dsimp [m]
    field_simp
  have hlq : (N.choose 3 : ℚ) ≤ 2 * (F.card : ℚ) := by exact_mod_cast hl
  have hm : D ≤ 2*m := by
    apply (mul_le_mul_iff_right₀ hb).mp
    calc
      b * D = 3 * (N.choose 3 : ℚ) := h3.symm
      _ ≤ b * (2 * m) := by linarith only [hlq, hmEq]
  have hFle : F.card ≤ N.choose 3 := by
    have hs : F ⊆ (univ : Finset (Fin N)).powersetCard 3 := by
      intro e he
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hF e he⟩
    simpa [Finset.card_powersetCard] using Finset.card_le_card hs
  have hgap (i : Finset (Fin N)) (hi : i ∈ pairs N) : (gap F i : ℚ) = D - (deg F i : ℚ) := by
    have h := degree_gap F i (Finset.mem_powersetCard.mp hi).2
    have hq : (deg F i : ℚ) + (gap F i : ℚ) = D := by
      change (deg F i : ℚ) + (gap F i : ℚ) = ((N - 2 : ℕ) : ℚ)
      exact_mod_cast h
    linarith only [hq]
  calc
    _ = ∑ i ∈ pairs N, ((deg F i : ℚ)+1/2)^2 * (D-(deg F i : ℚ)) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hgap i hi]
    _ ≤ ((pairs N).card : ℚ) * (D-m) * (m+1/2)^2 :=
      sum_tangent (pairs N) (fun i => (deg F i : ℚ)) D m (fun _ _ => by positivity) hm hmass
    _ = _ := by
      rw [hbil, Nat.cast_sub hFle]
      change b * (D - m) * (m+1/2)^2 = 3*((N.choose 3 : ℚ) - (F.card : ℚ)) * (m+1/2)^2
      rw [mul_sub, ← h3, hmEq]
      ring

end GiraudCubic

theorem Conjectures.TuranHypergraphs.GiraudCubicMomentBound : by
  classical
  exact ∀ (N : ℕ) (F : Finset (Finset (Fin N))),
    4 ≤ N →
    (∀ e ∈ F, e.card = 3) →
    N.choose 3 ≤ 2 * F.card →
    let Pairs : Finset (Finset (Fin N)) := (Finset.univ : Finset (Fin N)).powersetCard 2
    let d : Finset (Fin N) → ℕ := fun p =>
      ((Finset.univ : Finset (Fin N)).filter (fun k => k ∉ p ∧ insert k p ∈ F)).card
    let dbar : Finset (Fin N) → ℕ := fun p =>
      ((Finset.univ : Finset (Fin N)).filter (fun k => k ∉ p ∧ insert k p ∉ F)).card
    let ebar : ℕ := N.choose 3 - F.card
    (∑ p ∈ Pairs, ((d p : ℚ) + (1 : ℚ) / 2) ^ 2 * (dbar p : ℚ)) ≤
      (3 : ℚ) * (ebar : ℚ) * ((3 : ℚ) * (F.card : ℚ) / (N.choose 2 : ℚ) + (1 : ℚ) / 2) ^ 2
  := fun N F hN hF hl => GiraudCubic.main N F hN hF hl

