import Mathlib

theorem Conjectures.Vizing.HardBlocksAndSingleHeadRelays : (by
  classical
  exact
    ∀ (V Y : Type) [Fintype V] [Fintype Y] (G : SimpleGraph V) (H : SimpleGraph Y)
      (U W : Finset V) (C : Fin 3 → Finset V) (a : Fin 3 → V) (X : Y → Finset V),
    let cov := fun (S : Finset V) (w : V) => ∃ u ∈ S, u = w ∨ G.Adj u w
    let hit := fun (S : Finset V) (i : Fin 3) => ∃ w ∈ S, w ∈ C i
    let ask := fun S : Finset V =>
      Finset.univ.filter fun i : Fin 3 => hit S i ∨ ∀ w ∈ C i, cov S w
    let overloaded := fun S : Finset V => S.card < (ask S).card
    W ⊆ U →
    (∀ S : Finset V, S ⊆ U → S.card ≤ 2 → ∃ w ∈ W, ¬ cov S w) →
    (∀ i, a i ∈ C i ∧ C i ⊆ W) →
    (∀ i j, i ≠ j → Disjoint (C i) (C j)) →
    (∀ u ∈ U, ¬ overloaded {u}) →
    (∀ S : Finset V, S ⊆ U → S.card = 2 → overloaded S →
      (∀ i j, hit S i → hit S j → i = j) ∧ (∀ i, a i ∉ S)) →
    (∀ y, X y ⊆ U) →
    (∀ y, ∀ w ∈ W, cov (X y) w ∨ ∃ z, H.Adj y z ∧ w ∈ X z) →
    ∃ F : Y → Finset (Fin 3),
      (∀ y, overloaded (X y) →
        (X y).card = 2 ∧ F y = ∅ ∧
        (∀ i j, hit (X y) i → hit (X y) j → i = j) ∧
        (∃ z, H.Adj y z ∧ (X z).Nonempty)) ∧
      (∀ y i, a i ∈ X y → ¬ overloaded (X y) ∧ i ∈ F y) ∧
      (∀ y, ¬ overloaded (X y) →
        ask (X y) ⊆ F y ∧ (F y).card ≤ (X y).card ∧
        ((X y).Nonempty → (F y).Nonempty) ∧
        ∀ i, i ∉ F y → ∃ z, H.Adj y z ∧
          (i ∈ F z ∨ (overloaded (X z) ∧ hit (X z) i ∧ (F y).Nonempty)))) := by
  classical
  intro V Y _ _ G H U W C a X cov hit ask overloaded _ hsmall hC _ hone hpair hX hdom
  have hmem (S : Finset V) (i : Fin 3) :
      i ∈ ask S ↔ hit S i ∨ ∀ w ∈ C i, cov S w := by
    simp only [ask, Finset.mem_filter, Finset.mem_univ, true_and]
  have htwo (y : Y) (hy : overloaded (X y)) : (X y).card = 2 := by
    have hb : (ask (X y)).card ≤ 3 := by
      simpa only [Fintype.card_fin] using Finset.card_le_univ (ask (X y))
    have hlt : (X y).card < (ask (X y)).card := hy
    have hn : (X y).Nonempty := by
      obtain ⟨i, hi⟩ := Finset.card_pos.mp (Nat.zero_le _ |>.trans_lt hlt)
      rcases (hmem _ _).mp hi with hh | hc
      · obtain ⟨w, hw, _⟩ := hh
        exact ⟨w, hw⟩
      · obtain ⟨u, hu, _⟩ := hc (a i) (hC i).1
        exact ⟨u, hu⟩
    have hpos := Finset.card_pos.mpr hn
    have hne : (X y).card ≠ 1 := by
      intro he
      obtain ⟨u, hu⟩ := Finset.card_eq_one.mp he
      have hU : u ∈ U := hX y (by rw [hu]; exact Finset.mem_singleton_self u)
      rw [hu] at hy
      exact hone u hU hy
    omega
  let F : Y → Finset (Fin 3) := fun y =>
    if overloaded (X y) then ∅
    else if (X y).Nonempty ∧ ask (X y) = ∅ then {0} else ask (X y)
  have hfix (y : Y) (hy : ¬ overloaded (X y)) :
      ask (X y) ⊆ F y ∧ (F y).card ≤ (X y).card ∧
      ((X y).Nonempty → (F y).Nonempty) := by
    have hle : (ask (X y)).card ≤ (X y).card := le_of_not_gt hy
    unfold F
    split
    · rename_i ho
      exact (hy ho).elim
    · split
      · rename_i hp
        refine ⟨?_, ?_, fun _ => ⟨0, Finset.mem_singleton_self 0⟩⟩
        · rw [hp.2]
          exact Finset.empty_subset _
        · rw [Finset.card_singleton]
          exact Finset.card_pos.mpr hp.1
      · rename_i hp
        exact ⟨fun _ hi => hi, hle, fun hn =>
          Finset.nonempty_iff_ne_empty.mpr fun he => hp ⟨hn, he⟩⟩
  have hmark (y : Y) (i : Fin 3) (hi : a i ∈ X y) :
      ¬ overloaded (X y) ∧ i ∈ F y := by
    have hy : ¬ overloaded (X y) := by
      intro ho
      exact (hpair _ (hX y) (htwo y ho) ho).2 i hi
    exact ⟨hy, (hfix y hy).1 ((hmem _ i).mpr (.inl ⟨a i, hi, (hC i).1⟩))⟩
  refine ⟨F, ?_, hmark, ?_⟩
  · intro y hy
    have ht := htwo y hy
    obtain ⟨w, hw, hn⟩ := hsmall _ (hX y) ht.le
    obtain ⟨z, hz, hwz⟩ := (hdom y w hw).resolve_left hn
    exact ⟨ht, by simp [F, hy], (hpair _ (hX y) ht hy).1, z, hz, w, hwz⟩
  · intro y hy
    obtain ⟨hs, hb, hn⟩ := hfix y hy
    refine ⟨hs, hb, hn, ?_⟩
    intro i hi
    by_cases hx : (X y).Nonempty
    · have hwit : ∃ w ∈ C i, ¬ cov (X y) w := by
        by_contra h
        apply hi
        apply hs
        apply (hmem _ i).mpr
        right
        intro w hw
        by_contra hc
        exact h ⟨w, hw, hc⟩
      obtain ⟨w, hw, hc⟩ := hwit
      obtain ⟨z, hz, hwz⟩ := (hdom y w ((hC i).2 hw)).resolve_left hc
      have hh : hit (X z) i := ⟨w, hwz, hw⟩
      refine ⟨z, hz, ?_⟩
      by_cases ho : overloaded (X z)
      · exact .inr ⟨ho, hh, hn hx⟩
      · exact .inl ((hfix z ho).1 ((hmem _ i).mpr (.inl hh)))
    · have hc : ¬ cov (X y) (a i) := by
        rintro ⟨u, hu, _⟩
        exact hx ⟨u, hu⟩
      obtain ⟨z, hz, hm⟩ := (hdom y (a i) ((hC i).2 (hC i).1)).resolve_left hc
      exact ⟨z, hz, .inl (hmark z i hm).2⟩
