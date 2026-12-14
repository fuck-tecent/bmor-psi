import Mathlib

theorem Conjectures.Vizing.PairShadowBudget : (by
  classical
  exact ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    (∀ S : Finset V, S.card ≤ 3 → ∃ x : V, ∀ y ∈ S, y ≠ x ∧ ¬ G.Adj y x) →
    ∀ a b : V, a ≠ b →
    let U := Finset.univ.erase a |>.erase b
    let C := U.filter fun x => ¬ G.Adj a x ∧ ¬ G.Adj b x
    let R := fun x => U.filter fun z => z ≠ x ∧ ¬ G.Adj z x
    (U.card ≤ ∑ x ∈ C, (R x).card) ∧
    ((U.card = ∑ x ∈ C, (R x).card) ↔
      ∀ z ∈ U, ∃! x : V, x ∈ C ∧ z ∈ R x)) := by
  classical
  intro V _ G hS a b hab
  dsimp only
  set U : Finset V := (Finset.univ.erase a).erase b with hU
  set C : Finset V := U.filter (fun x => ¬ G.Adj a x ∧ ¬ G.Adj b x) with hC
  set R : V → Finset V := fun x => U.filter (fun z => z ≠ x ∧ ¬ G.Adj z x) with hR
  have hmemU : ∀ z, z ∈ U ↔ z ≠ a ∧ z ≠ b := by
    intro z
    rw [hU]
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
  have hmemC : ∀ x, x ∈ C ↔ x ∈ U ∧ ¬ G.Adj a x ∧ ¬ G.Adj b x := by
    intro x
    rw [hC]
    simp only [Finset.mem_filter]
  have hmemR : ∀ x z, z ∈ R x ↔ z ∈ U ∧ z ≠ x ∧ ¬ G.Adj z x := by
    intro x z
    rw [hR]
    simp only [Finset.mem_filter]
  have hex : ∀ z ∈ U, ∃ x ∈ C, z ∈ R x := by
    intro z hz
    obtain ⟨hza, hzb⟩ := (hmemU z).mp hz
    have hcard : ({a, b, z} : Finset V).card ≤ 3 := by
      have h1 : ({a, b, z} : Finset V).card ≤ ({b, z} : Finset V).card + 1 :=
        Finset.card_insert_le a {b, z}
      have h2 : ({b, z} : Finset V).card ≤ ({z} : Finset V).card + 1 :=
        Finset.card_insert_le b {z}
      have h3 : ({z} : Finset V).card = 1 := Finset.card_singleton z
      omega
    obtain ⟨x, hx⟩ := hS {a, b, z} hcard
    have hxa := hx a (by simp)
    have hxb := hx b (by simp)
    have hxz := hx z (by simp)
    have hxU : x ∈ U := (hmemU x).mpr ⟨hxa.1.symm, hxb.1.symm⟩
    have hxC : x ∈ C := (hmemC x).mpr ⟨hxU, hxa.2, hxb.2⟩
    have hxR : z ∈ R x := (hmemR x z).mpr ⟨hz, hxz.1, hxz.2⟩
    exact ⟨x, hxC, hxR⟩
  have hsub : U ⊆ C.biUnion R := by
    intro z hz
    obtain ⟨x, hxC, hxR⟩ := hex z hz
    exact Finset.mem_biUnion.mpr ⟨x, hxC, hxR⟩
  constructor
  · calc U.card ≤ (C.biUnion R).card := Finset.card_le_card hsub
      _ ≤ ∑ x ∈ C, (R x).card := Finset.card_biUnion_le
  · constructor
    · intro heq
      have hfib : ∀ z ∈ U, 1 ≤ (C.filter (fun x => z ∈ R x)).card := by
        intro z hz
        obtain ⟨x, hxC, hxR⟩ := hex z hz
        exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hxC, hxR⟩⟩
      have hdouble : ∑ z ∈ U, (C.filter (fun x => z ∈ R x)).card
          = ∑ x ∈ C, (R x).card := by
        have hleft : ∀ z ∈ U, (C.filter (fun x => z ∈ R x)).card
            = ∑ x ∈ C, (if z ∈ R x then (1 : ℕ) else 0) := by
          intro z _
          rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        have hright : ∀ x ∈ C, (R x).card = ∑ z ∈ U, (if z ∈ R x then (1 : ℕ) else 0) := by
          intro x _
          rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
          congr 1
          apply Finset.Subset.antisymm
          · intro z hz
            exact Finset.mem_filter.mpr ⟨((hmemR x z).mp hz).1, hz⟩
          · intro z hz
            exact (Finset.mem_filter.mp hz).2
        calc ∑ z ∈ U, (C.filter (fun x => z ∈ R x)).card
            = ∑ z ∈ U, ∑ x ∈ C, (if z ∈ R x then (1 : ℕ) else 0) :=
              Finset.sum_congr rfl hleft
          _ = ∑ x ∈ C, ∑ z ∈ U, (if z ∈ R x then (1 : ℕ) else 0) := Finset.sum_comm
          _ = ∑ x ∈ C, (R x).card :=
              Finset.sum_congr rfl (fun x hx => (hright x hx).symm)
      have hsum : ∑ z ∈ U, (C.filter (fun x => z ∈ R x)).card = ∑ z ∈ U, (1 : ℕ) := by
        rw [hdouble, ← heq]
        simp
      have huniqcard : ∀ z ∈ U, (C.filter (fun x => z ∈ R x)).card = 1 := by
        intro z hz
        exact ((Finset.sum_eq_sum_iff_of_le (s := U)
          (f := fun _ => (1 : ℕ))
          (g := fun z => (C.filter (fun x => z ∈ R x)).card)
          (fun z hz => hfib z hz)).mp hsum.symm z hz).symm
      intro z hz
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (huniqcard z hz)
      refine ⟨x, ?_, ?_⟩
      · have hxmem : x ∈ C.filter (fun x => z ∈ R x) := by rw [hx]; simp
        exact ⟨(Finset.mem_filter.mp hxmem).1, (Finset.mem_filter.mp hxmem).2⟩
      · intro y hy
        have hymem : y ∈ C.filter (fun x => z ∈ R x) := Finset.mem_filter.mpr hy
        rw [hx] at hymem
        simpa using hymem
    · intro huniq
      have hdisj : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → Disjoint (R x) (R y) := by
        intro x hxC y hyC hxy
        rw [Finset.disjoint_left]
        intro z hzx hzy
        have hzU : z ∈ U := ((hmemR x z).mp hzx).1
        obtain ⟨w, hw, huniqw⟩ := huniq z hzU
        have hwx : w = x := (huniqw x ⟨hxC, hzx⟩).symm
        have hwy : w = y := (huniqw y ⟨hyC, hzy⟩).symm
        exact hxy (hwx.symm.trans hwy)
      have hcard : ∑ x ∈ C, (R x).card = (C.biUnion R).card :=
        (Finset.card_biUnion hdisj).symm
      have hUeq : C.biUnion R = U := by
        apply Finset.Subset.antisymm
        · intro z hz
          obtain ⟨x, hxC, hzx⟩ := Finset.mem_biUnion.mp hz
          exact ((hmemR x z).mp hzx).1
        · exact hsub
      rw [hUeq] at hcard
      exact hcard.symm
