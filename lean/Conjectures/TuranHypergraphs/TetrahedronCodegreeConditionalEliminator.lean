import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

-- Pair incidence count adapted from wuyichao71, DeCaenCliqueLowerBound (9dc1ae704).
open Finset in
theorem Conjectures.TuranHypergraphs.TetrahedronCodegreeConditionalEliminator : (by
  classical
  let CNCodegree : Prop :=
    ∀ (p q : ℕ), 0 < q → q < 2 * p →
      ∃ N0 : ℕ, ∀ (N : ℕ), N0 ≤ N →
        ∀ F : Finset (Finset (Fin N)),
          (∀ e ∈ F, e.card = 3) →
          (∀ S : Finset (Fin N), S.card = 4 → ¬ S.powersetCard 3 ⊆ F) →
          ∃ u v : Fin N, u ≠ v ∧
            q * ((Finset.univ : Finset (Fin N)).filter (fun w => w ≠ u ∧ w ≠ v ∧ ({u, v, w} : Finset (Fin N)) ∈ F)).card ≤ p * (N - 2)
  exact CNCodegree →
    ∀ (p q : ℕ), 0 < q → q < 2 * p →
      ∃ n0 : ℕ, ∀ (n : ℕ), n0 ≤ n →
        ∀ F : Finset (Finset (Fin (3 * n))),
          (∀ e ∈ F, e.card = 3) →
          (∀ S : Finset (Fin (3 * n)), S.card = 4 → ¬ S.powersetCard 3 ⊆ F) →
          n ^ 2 * (5 * n - 3) < 2 * F.card →
          4 ≤ n ∧
          (∃ u v : Fin (3 * n), u ≠ v ∧
            q * ((Finset.univ : Finset (Fin (3 * n))).filter (fun w => w ≠ u ∧ w ≠ v ∧ ({u, v, w} : Finset (Fin (3 * n))) ∈ F)).card ≤ p * (3 * n - 2)) ∧
          (∃ u v : Fin (3 * n), u ≠ v ∧
            5 * (3 * n - 2) < 9 * ((Finset.univ : Finset (Fin (3 * n))).filter (fun w => w ≠ u ∧ w ≠ v ∧ ({u, v, w} : Finset (Fin (3 * n))) ∈ F)).card)) := by
  classical
  intro CNCodegree cn p q hq hp
  obtain ⟨N₀, h₀⟩ := cn p q hq hp
  refine ⟨max 4 N₀, ?_⟩
  intro n hn F hF ht hbig
  have hn4 : 4 ≤ n := by omega
  refine ⟨hn4, h₀ (3*n) (by omega) F hF ht, ?_⟩
  by_contra hnopair
  let P := (univ : Finset (Fin (3*n))).powersetCard 2
  have hle (a : Finset (Fin (3*n))) (ha : a ∈ P) :
      9 * (F.filter (fun e => a ⊆ e)).card ≤ 5 * (3*n - 2) := by
    have hac := (mem_powersetCard.mp ha).2
    obtain ⟨u,v,huv, rfl⟩ := card_eq_two.mp hac
    let W := (univ : Finset (Fin (3*n))).filter
      (fun w => w ≠ u ∧ w ≠ v ∧ ({u,v,w} : Finset (Fin (3*n))) ∈ F)
    have hub : 9 * W.card ≤ 5 * (3*n - 2) := by
      exact le_of_not_gt (fun h => hnopair ⟨u,v,huv,h⟩)
    have hsub : F.filter (fun e => ({u,v} : Finset (Fin (3*n))) ⊆ e) ⊆
        W.image (fun w => insert w ({u,v} : Finset (Fin (3*n)))) := by
      intro e he
      obtain ⟨heF,hpe⟩ := mem_filter.mp he
      have hc : (e \ {u,v}).card = 1 := by
        rw [card_sdiff_of_subset hpe, hF e heF, hac]
      obtain ⟨w, hw⟩ := card_eq_one.mp hc
      have hne : w ∉ ({u,v} : Finset (Fin (3*n))) :=
        (mem_sdiff.mp (show w ∈ e \ {u,v} by rw [hw]; simp)).2
      have heq : insert w ({u,v} : Finset (Fin (3*n))) = e := by
        calc
          _ = ({w} : Finset (Fin (3*n))) ∪ {u,v} := rfl
          _ = e := by rw [← hw, sdiff_union_of_subset hpe]
      refine mem_image.mpr ⟨w, mem_filter.mpr ⟨mem_univ _, ?_⟩, heq⟩
      simp only [mem_insert, mem_singleton, not_or] at hne
      refine ⟨hne.1, hne.2, ?_⟩
      rw [Finset.pair_comm v w, insert_comm u w, heq]
      exact heF
    exact le_trans (Nat.mul_le_mul_left _ ((card_le_card hsub).trans card_image_le)) hub
  have hsum : (∑ a ∈ P, (F.filter (fun e => a ⊆ e)).card) = 3 * F.card := by
    have hb := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := P) (t := F)
      (fun a e => a ⊆ e)
    simp only [bipartiteAbove, bipartiteBelow] at hb
    rw [hb, mul_comm 3 F.card]
    change _ = F.card • (3 : ℕ)
    rw [← sum_const]
    apply sum_congr rfl
    intro e he
    have heq : P.filter (fun a => a ⊆ e) = e.powersetCard 2 := by
      ext a
      simp [P, mem_powersetCard, and_comm]
    rw [heq, card_powersetCard, hF e he]
    rfl
  have htot := sum_le_sum hle
  rw [← Finset.mul_sum, hsum, sum_const] at htot
  change 9 * (3 * F.card) ≤ P.card * (5 * (3*n - 2)) at htot
  have hpc : 2 * P.card ≤ 3*n * (3*n - 1) := by
    simp only [P, card_powersetCard, card_univ, Fintype.card_fin, Nat.choose_two_right]
    omega
  have hbad : 27 * (n^2 * (5*n - 3)) < 3*n * (3*n - 1) * (5*(3*n - 2)) := by
    have hx := Nat.mul_le_mul_right (5*(3*n - 2)) hpc
    rw [mul_assoc] at hx
    omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn4
  rw [show 5 * (4+m) - 3 = 17 + 5*m by omega,
      show 3 * (4+m) - 1 = 11 + 3*m by omega,
      show 3 * (4+m) - 2 = 10 + 3*m by omega] at hbad
  nlinarith only [hbad, Nat.zero_le m, Nat.zero_le (m^2)]
