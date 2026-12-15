import Mathlib
import Conjectures.TuranHypergraphs.FiveCliqueCodegreeLowerBound

theorem Conjectures.TuranHypergraphs.FiveCliqueCodegreeConditionalEliminator : (by
  classical
  let K5Codegree : Prop :=
    ∀ (p q : ℕ), 0 < q → 2 * q < 3 * p →
      ∃ N0 : ℕ, ∀ (N : ℕ), N0 ≤ N →
        ∀ F : Finset (Finset (Fin N)),
          (∀ e ∈ F, e.card = 3) →
          (∀ S : Finset (Fin N), S.card = 5 → ¬ S.powersetCard 3 ⊆ F) →
          ∃ u v : Fin N, u ≠ v ∧
            q * ((Finset.univ : Finset (Fin N)).filter (fun w => w ≠ u ∧ w ≠ v ∧ ({u, v, w} : Finset (Fin N)) ∈ F)).card ≤ p * (N - 2)
  exact K5Codegree →
    ∀ (p q : ℕ), 0 < q → 2 * q < 3 * p →
      ∃ n0 : ℕ, ∀ (n : ℕ), n0 ≤ n →
        ∀ F : Finset (Finset (Fin (2 * n))),
          (∀ e ∈ F, e.card = 3) →
          (∀ S : Finset (Fin (2 * n)), S.card = 5 → ¬ S.powersetCard 3 ⊆ F) →
          n ^ 2 * (n - 1) < F.card →
          (∃ u v : Fin (2 * n), u ≠ v ∧
            q * ((Finset.univ : Finset (Fin (2 * n))).filter (fun w => w ≠ u ∧ w ≠ v ∧ ({u, v, w} : Finset (Fin (2 * n))) ∈ F)).card ≤ p * (2 * n - 2)) ∧
          (∃ u v : Fin (2 * n), u ≠ v ∧
            3 * (2 * n - 2) < 4 * ((Finset.univ : Finset (Fin (2 * n))).filter (fun w => w ≠ u ∧ w ≠ v ∧ ({u, v, w} : Finset (Fin (2 * n))) ∈ F)).card)) := by
  classical
  dsimp only
  intro hK p q hq hpq
  rcases hK p q hq hpq with ⟨N0, hN0⟩
  refine ⟨max 2 N0, ?_⟩
  intro n hn F hF hK5 hcard
  have hn2 : 2 ≤ n := by omega
  have hNge : N0 ≤ 2 * n := by omega
  constructor
  · rcases hN0 (2 * n) hNge F hF hK5 with ⟨u, v, huv, hcode⟩
    exact ⟨u, v, huv, hcode⟩
  · by_contra hnot
    have hle : ∀ u v : Fin (2 * n), u ≠ v →
        4 * ((Finset.univ : Finset (Fin (2 * n))).filter
          (fun w => w ≠ u ∧ w ≠ v ∧ ({u, v, w} : Finset (Fin (2 * n))) ∈ F)).card ≤
        3 * (2 * n - 2) := by
      intro u v huv
      by_contra hgt
      exact hnot ⟨u, v, huv, by omega⟩
    let Pairs : Finset (Finset (Fin (2 * n))) :=
      (Finset.univ : Finset (Fin (2 * n))).powersetCard 2
    have hterm : ∀ pair ∈ Pairs,
        4 * (TuranCodegreeSupport.link F pair).card ≤ 3 * (2 * n - 2) := by
      intro pair hp
      have hp2 : pair.card = 2 := (Finset.mem_powersetCard.mp hp).2
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hp2
      rw [TuranCodegreeProof.link_insert]
      exact hle u v huv
    have hsum_le : 4 * (∑ pair ∈ Pairs, (TuranCodegreeSupport.link F pair).card) ≤
        Pairs.card * (3 * (2 * n - 2)) := by
      calc
        4 * (∑ pair ∈ Pairs, (TuranCodegreeSupport.link F pair).card)
            = ∑ pair ∈ Pairs, 4 * (TuranCodegreeSupport.link F pair).card := by
          rw [Finset.mul_sum]
        _ ≤ ∑ _pair ∈ Pairs, (3 * (2 * n - 2)) := Finset.sum_le_sum hterm
        _ = Pairs.card * (3 * (2 * n - 2)) := by
          rw [Finset.sum_const, Nat.nsmul_eq_mul]
    have hsum_eq : (∑ pair ∈ Pairs, (TuranCodegreeSupport.link F pair).card) = 3 * F.card := by
      dsimp [Pairs, TuranCodegreeSupport.subsets]
      exact TuranCodegreeProof.codegree_sum (2 * n) F hF
    have hPairs_card : Pairs.card = n * (2 * n - 1) := by
      dsimp [Pairs]
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      rw [Nat.choose_two_right]
      have h1 : (2 * n) * (2 * n - 1) = 2 * (n * (2 * n - 1)) := by ring
      rw [h1, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
    rw [hsum_eq, hPairs_card] at hsum_le
    have hbad : 4 * (3 * F.card) ≤ n * (2 * n - 1) * (3 * (2 * n - 2)) := hsum_le
    have hRHS_lt : n * (2 * n - 1) * (3 * (2 * n - 2)) <
        4 * (3 * (n ^ 2 * (n - 1))) := by
      have h1 : 2 * n - 2 = 2 * (n - 1) := by omega
      have h2 : 2 * n - 1 = 2 * (n - 1) + 1 := by omega
      rw [h1, h2]
      set m := n - 1 with hm_def
      have hm : 1 ≤ m := by omega
      have hn_eq : n = m + 1 := by omega
      rw [hn_eq]
      nlinarith [hm]
    have hLHS_gt : 4 * (3 * (n ^ 2 * (n - 1))) < 4 * (3 * F.card) := by
      have hpos : 0 < 4 * 3 := by norm_num
      have h1 : 4 * (3 * (n ^ 2 * (n - 1))) = 12 * (n ^ 2 * (n - 1)) := by ring
      have h2 : 4 * (3 * F.card) = 12 * F.card := by ring
      rw [h1, h2]
      exact Nat.mul_lt_mul_of_pos_left hcard (by norm_num)
    omega
