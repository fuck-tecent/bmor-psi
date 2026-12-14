import Mathlib

theorem Conjectures.Vizing.PackingPairingCompletion : (by
  classical
  exact ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let covers : SimpleGraph V → Finset V → Finset V → Prop :=
      fun F S T => ∀ v ∈ T, ∃ u ∈ S, u = v ∨ F.Adj u v
    let minCover : SimpleGraph V → Finset V → ℕ → Prop :=
      fun F T g => IsLeast {k : ℕ | ∃ S : Finset V, S.card = k ∧ covers F S T} g
    let pack : SimpleGraph V → Finset V → Prop :=
      fun F P => ∀ u ∈ P, ∀ v ∈ P, u ≠ v →
        ¬ ∃ x, (x = u ∨ F.Adj x u) ∧ (x = v ∨ F.Adj x v)
    let maxPack : SimpleGraph V → Finset V → ℕ → Prop :=
      fun F T q => IsGreatest
        {k : ℕ | ∃ S : Finset V, S ⊆ T ∧ S.card = k ∧ pack F S} q
    (∀ (S : Finset V) (g p : ℕ), minCover G S g → maxPack G S p →
      2 * g ≤ S.card + p) ∧
    (∀ (Z B : Finset V) (g p : ℕ), minCover G Finset.univ g →
      maxPack G Finset.univ p →
      (∀ x, (∃ z ∈ Z, z = x ∨ G.Adj z x) ∨ x ∈ B) →
      2 * g ≤ 2 * Z.card + B.card + p)) := by
  classical
  intro V _ G covers minCover pack maxPack
  have hpair : ∀ (n : ℕ) (S : Finset V), S.card = n →
      ∃ C P : Finset V, P ⊆ S ∧ pack G P ∧ covers G C S ∧ 2 * C.card ≤ S.card + P.card := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro S hcard
      by_cases hp : pack G S
      · refine ⟨S, S, Finset.Subset.rfl, hp, fun v hv => ⟨v, hv, Or.inl rfl⟩, by omega⟩
      · have hex : ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ ∃ x, (x = u ∨ G.Adj x u) ∧ (x = v ∨ G.Adj x v) := by
          unfold pack at hp
          push_neg at hp
          exact hp
        rcases hex with ⟨u, huS, v, hvS, huv, x, hxu, hxv⟩
        let S' : Finset V := (S.erase u).erase v
        have hv_er : v ∈ S.erase u := Finset.mem_erase.mpr ⟨huv.symm, hvS⟩
        have hS'_card : S'.card + 2 = S.card := by
          have h1 : S'.card + 1 = (S.erase u).card := Finset.card_erase_add_one hv_er
          have h2 : (S.erase u).card + 1 = S.card := Finset.card_erase_add_one huS
          omega
        have hlt : S'.card < n := by omega
        obtain ⟨C', P', hP'S', hP'pack, hC'cov, hbound⟩ := ih S'.card hlt S' rfl
        have hS'sub : S' ⊆ S := (Finset.erase_subset v (S.erase u)).trans (Finset.erase_subset u S)
        refine ⟨insert x C', P', hP'S'.trans hS'sub, hP'pack, ?_, ?_⟩
        · intro w hwS
          by_cases hwu : w = u
          · subst hwu; exact ⟨x, Finset.mem_insert_self x C', hxu⟩
          · by_cases hwv : w = v
            · subst hwv; exact ⟨x, Finset.mem_insert_self x C', hxv⟩
            · have hwS' : w ∈ S' :=
                Finset.mem_erase.mpr ⟨hwv, Finset.mem_erase.mpr ⟨hwu, hwS⟩⟩
              obtain ⟨c, hcC', hcw⟩ := hC'cov w hwS'
              exact ⟨c, Finset.mem_insert_of_mem hcC', hcw⟩
        · have hCcard : (insert x C').card ≤ C'.card + 1 := Finset.card_insert_le x C'
          omega
  constructor
  · intro S g p hg hp
    obtain ⟨C, P, hPS, hPpack, hCcov, hbound⟩ := hpair S.card S rfl
    have hg_le : g ≤ C.card := hg.2 ⟨C, rfl, hCcov⟩
    have hp_ge : P.card ≤ p := hp.2 ⟨P, hPS, rfl, hPpack⟩
    omega
  · intro Z B g p hg hp hZB
    obtain ⟨C, P, hPB, hPpack, hCcov, hbound⟩ := hpair B.card B rfl
    have hcov_all : covers G (Z ∪ C) Finset.univ := by
      intro x _
      rcases hZB x with ⟨z, hzZ, hzx⟩ | hxB
      · exact ⟨z, Finset.mem_union_left C hzZ, hzx⟩
      · obtain ⟨c, hcC, hcx⟩ := hCcov x hxB
        exact ⟨c, Finset.mem_union_right Z hcC, hcx⟩
    have hg_le : g ≤ (Z ∪ C).card := hg.2 ⟨Z ∪ C, rfl, hcov_all⟩
    have hZC_le : (Z ∪ C).card ≤ Z.card + C.card := Finset.card_union_le Z C
    have hp_ge : P.card ≤ p := hp.2 ⟨P, Finset.subset_univ P, rfl, hPpack⟩
    omega
