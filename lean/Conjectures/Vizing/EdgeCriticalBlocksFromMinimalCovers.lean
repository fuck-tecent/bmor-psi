import Mathlib

set_option maxHeartbeats 4000000 in
theorem Conjectures.Vizing.EdgeCriticalBlocksFromMinimalCovers : (by
  classical
  exact
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    ∀ (p q c d : V) (A B T : Finset V) (e : V → Finset V),
    let S := A ∪ {c,d} ∪ T
    let block := A ∪ {c,d} ∪ B
    let arc (x y : V) := (x = p ∧ y = q) ∨
      (x = q ∧ y ∈ B \ T) ∨ (x ∈ A ∧ (y = c ∨ y = d)) ∨
      (x ∈ A ∧ y ∈ B ∧ x ∉ e y) ∨ (x ∈ B ∧ y ∈ B ∧ x ≠ y)
    let meets (F : Finset V) := ∀ i ∈ A, ∃ b ∈ F, i ∈ e b
    p ≠ q → (∀ x, x = p ∨ x = q ∨ x ∈ block) →
    3 ≤ A.card → Disjoint A B → T ⊆ B →
    c ≠ d → c ∉ A ∪ B → d ∉ A ∪ B → p ∉ block → q ∉ block →
    (∀ b ∈ B, e b ⊆ A ∧ (e b).card = 2) →
    (∀ Z : Finset V, Z ⊆ A → Z.card = 2 → ∃! b, b ∈ B ∧ e b = Z) →
    (∀ x y, G.Adj x y ↔ arc x y ∨ arc y x) →
    let minD (F : SimpleGraph V) (T : Finset V) (n : ℕ) :=
      IsLeast {k : ℕ | ∃ X : Finset V, X.card = k ∧ ∀ v ∈ T, ∃ u ∈ X, u = v ∨ F.Adj u v} n
    let pack (P : Finset V) := ∀ u ∈ P, ∀ v ∈ P, u ≠ v → ∀ x : V,
      (u = x ∨ G.Adj u x) → ¬ (v = x ∨ G.Adj v x)
    let crit := minD G Finset.univ 4 ∧ ∀ x y, x ≠ y → ¬ G.Adj x y →
      minD (G ⊔ SimpleGraph.edge x y) Finset.univ 3
    let minimal := meets T ∧ ∀ b ∈ T, ¬ meets (T.erase b)
    (minD G Finset.univ 4 ↔ meets T) ∧
    (meets T → minD G S 3 ∧ (∀ v, v ∈ block ↔ ∃ u ∈ S, u = v ∨ G.Adj u v)) ∧
    (crit ↔ minimal) ∧
    (minimal ↔ meets T ∧ ∀ b ∈ T, ∃ i ∈ e b, (∀ b' ∈ T, i ∈ e b' → b' = b)) ∧
    (minimal → G.Connected ∧ IsGreatest {k : ℕ | ∃ P, pack P ∧ P.card = k} 2)) := by
  classical
  intro V _ G p q c d A B T e S block arc meets
    hpq hvert hAcard hdisjAB hTB hcd hc_nAB hd_nAB hp_nb hq_nb he hbij hG
    minD pack crit minimal
  have hmem_block : ∀ x, x ∈ block ↔ x ∈ A ∨ x = c ∨ x = d ∨ x ∈ B := by
    intro x
    simp only [block, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hmem_S : ∀ x, x ∈ S ↔ x ∈ A ∨ x = c ∨ x = d ∨ x ∈ T := by
    intro x
    simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hpart : ∀ x, x = p ∨ x = q ∨ x ∈ A ∨ x = c ∨ x = d ∨ x ∈ B := by
    intro x
    rcases hvert x with rfl | rfl | hx
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ((hmem_block x).mp hx))
  have hpA : p ∉ A := fun h => hp_nb ((hmem_block p).mpr (Or.inl h))
  have hpc : p ≠ c := fun h => hp_nb ((hmem_block p).mpr (Or.inr (Or.inl h)))
  have hpd : p ≠ d := fun h => hp_nb ((hmem_block p).mpr (Or.inr (Or.inr (Or.inl h))))
  have hpB : p ∉ B := fun h => hp_nb ((hmem_block p).mpr (Or.inr (Or.inr (Or.inr h))))
  have hqA : q ∉ A := fun h => hq_nb ((hmem_block q).mpr (Or.inl h))
  have hqc : q ≠ c := fun h => hq_nb ((hmem_block q).mpr (Or.inr (Or.inl h)))
  have hqd : q ≠ d := fun h => hq_nb ((hmem_block q).mpr (Or.inr (Or.inr (Or.inl h))))
  have hqB : q ∉ B := fun h => hq_nb ((hmem_block q).mpr (Or.inr (Or.inr (Or.inr h))))
  have hcA : c ∉ A := fun h => hc_nAB (Finset.mem_union_left B h)
  have hcB : c ∉ B := fun h => hc_nAB (Finset.mem_union_right A h)
  have hdA : d ∉ A := fun h => hd_nAB (Finset.mem_union_left B h)
  have hdB : d ∉ B := fun h => hd_nAB (Finset.mem_union_right A h)
  have hAB : ∀ {x}, x ∈ A → x ∉ B := fun hx => Finset.disjoint_left.mp hdisjAB hx
  have hBA : ∀ {x}, x ∈ B → x ∉ A := fun hx => Finset.disjoint_right.mp hdisjAB hx
  have hcard3 : ∀ u1 u2 u3 : V, ({u1, u2, u3} : Finset V).card ≤ 3 := by
    intro u1 u2 u3
    have h1 := Finset.card_insert_le u1 ({u2, u3} : Finset V)
    have h2 := Finset.card_insert_le u2 ({u3} : Finset V)
    have h3 : ({u3} : Finset V).card = 1 := Finset.card_singleton u3
    omega
  have hcard4 : ∀ u1 u2 u3 u4 : V, ({u1, u2, u3, u4} : Finset V).card ≤ 4 := by
    intro u1 u2 u3 u4
    have h1 := Finset.card_insert_le u1 ({u2, u3, u4} : Finset V)
    have h2 := hcard3 u2 u3 u4
    omega
  have hm3_1 : ∀ {x y z : V}, x ∈ ({x, y, z} : Finset V) := fun {_ _ _} =>
    Finset.mem_insert_self _ _
  have hm3_2 : ∀ {x y z : V}, y ∈ ({x, y, z} : Finset V) := fun {_ _ _} =>
    Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hm3_3 : ∀ {x y z : V}, z ∈ ({x, y, z} : Finset V) := fun {_ _ _} =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hm4_1 : ∀ {w x y z : V}, w ∈ ({w, x, y, z} : Finset V) := fun {_ _ _ _} =>
    Finset.mem_insert_self _ _
  have hex_b_pair : ∀ {x y : V}, x ∈ A → y ∈ A → x ≠ y → ∃ b ∈ B, e b = {x, y} := by
    intro x y hx hy hxy
    have hsub : ({x, y} : Finset V) ⊆ A :=
      Finset.insert_subset_iff.mpr ⟨hx, Finset.singleton_subset_iff.mpr hy⟩
    have hc2 : ({x, y} : Finset V).card = 2 := Finset.card_pair hxy
    obtain ⟨b, hb, _⟩ := hbij {x, y} hsub hc2
    exact ⟨b, hb.1, hb.2⟩
  have hex_other_in_A : ∀ {x : V}, x ∈ A → ∃ y ∈ A, y ≠ x := by
    intro x hx
    have hpos : 0 < (A.erase x).card := by
      rw [Finset.card_erase_of_mem hx]
      omega
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
    exact ⟨y, (Finset.mem_erase.mp hy).2, (Finset.mem_erase.mp hy).1⟩
  have hex_two_in_A_erase : ∀ {x : V}, x ∈ A → ∃ b' ∈ B, x ∉ e b' := by
    intro x hx
    have h1 : 0 < (A.erase x).card := by
      rw [Finset.card_erase_of_mem hx]
      omega
    obtain ⟨y, hy⟩ := Finset.card_pos.mp h1
    have hyA : y ∈ A := (Finset.mem_erase.mp hy).2
    have hyx : y ≠ x := (Finset.mem_erase.mp hy).1
    have h2 : 0 < ((A.erase x).erase y).card := by
      rw [Finset.card_erase_of_mem hy, Finset.card_erase_of_mem hx]
      omega
    obtain ⟨z, hz⟩ := Finset.card_pos.mp h2
    have hzy : z ≠ y := (Finset.mem_erase.mp hz).1
    have hzx : z ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
    have hzA : z ∈ A := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).2
    obtain ⟨b', hb'B, heb'⟩ := hex_b_pair hyA hzA hzy.symm
    refine ⟨b', hb'B, ?_⟩
    rw [heb']
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hyx.symm, hzx.symm⟩
  have hex_outside_eb : ∀ {b : V}, b ∈ B → ∃ a ∈ A, a ∉ e b := by
    intro b hb
    have hsd := Finset.card_sdiff_add_card_eq_card (he b hb).1
    have hc2 := (he b hb).2
    have hpos : 0 < (A \ e b).card := by omega
    obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
    exact ⟨a, (Finset.mem_sdiff.mp ha).1, (Finset.mem_sdiff.mp ha).2⟩
  have hex_other_in_eb : ∀ {b : V}, b ∈ B → ∀ x : V, ∃ z ∈ e b, z ≠ x := by
    intro b hb x
    have hc2 := (he b hb).2
    have hpos : 0 < ((e b).erase x).card := by
      by_cases hx : x ∈ e b
      · rw [Finset.card_erase_of_mem hx]; omega
      · rw [Finset.erase_eq_of_notMem hx]; omega
    obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
    exact ⟨z, (Finset.mem_erase.mp hz).2, (Finset.mem_erase.mp hz).1⟩
  obtain ⟨a1, ha1A⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
  obtain ⟨a2, ha2A, ha21⟩ := hex_other_in_A ha1A
  obtain ⟨b_ref, hb_refB, heb_ref⟩ := hex_b_pair ha1A ha2A ha21.symm
  let arcOf (T' : Finset V) (x y : V) : Prop :=
    (x = p ∧ y = q) ∨
    (x = q ∧ y ∈ B \ T') ∨ (x ∈ A ∧ (y = c ∨ y = d)) ∨
    (x ∈ A ∧ y ∈ B ∧ x ∉ e y) ∨ (x ∈ B ∧ y ∈ B ∧ x ≠ y)
  have hadj_p_iff : ∀ (F : SimpleGraph V) (T' : Finset V),
      (∀ x y, F.Adj x y ↔ arcOf T' x y ∨ arcOf T' y x) → ∀ y, F.Adj p y ↔ y = q := by
    intro F T' hF y
    rw [hF]
    constructor
    · rintro (h | h)
      · rcases h with ⟨_, rfl⟩ | ⟨hpq', _⟩ | ⟨hA, _⟩ | ⟨hA, _, _⟩ | ⟨hB, _, _⟩
        · rfl
        · exact False.elim (hpq hpq')
        · exact False.elim (hpA hA)
        · exact False.elim (hpA hA)
        · exact False.elim (hpB hB)
      · rcases h with ⟨_, hpq'⟩ | ⟨_, hpBT⟩ | ⟨_, hpc' | hpd'⟩ | ⟨_, hB, _⟩ | ⟨_, hB, _⟩
        · exact False.elim (hpq hpq')
        · exact False.elim (hpB (Finset.mem_sdiff.mp hpBT).1)
        · exact False.elim (hpc hpc')
        · exact False.elim (hpd hpd')
        · exact False.elim (hpB hB)
        · exact False.elim (hpB hB)
    · rintro rfl
      exact Or.inl (Or.inl ⟨rfl, rfl⟩)
  have hadj_q_iff : ∀ (F : SimpleGraph V) (T' : Finset V),
      (∀ x y, F.Adj x y ↔ arcOf T' x y ∨ arcOf T' y x) →
      ∀ y, F.Adj q y ↔ y = p ∨ y ∈ B \ T' := by
    intro F T' hF y
    rw [hF]
    constructor
    · rintro (h | h)
      · rcases h with ⟨hqp, _⟩ | ⟨_, hyBT⟩ | ⟨hA, _⟩ | ⟨hA, _, _⟩ | ⟨hB, _, _⟩
        · exact False.elim (hpq hqp.symm)
        · exact Or.inr hyBT
        · exact False.elim (hqA hA)
        · exact False.elim (hqA hA)
        · exact False.elim (hqB hB)
      · rcases h with ⟨rfl, _⟩ | ⟨_, hqBT⟩ | ⟨_, hqc' | hqd'⟩ | ⟨_, hB, _⟩ | ⟨_, hB, _⟩
        · exact Or.inl rfl
        · exact False.elim (hqB (Finset.mem_sdiff.mp hqBT).1)
        · exact False.elim (hqc hqc')
        · exact False.elim (hqd hqd')
        · exact False.elim (hqB hB)
        · exact False.elim (hqB hB)
    · rintro (rfl | hyBT)
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inl (Or.inr (Or.inl ⟨rfl, hyBT⟩))
  have hadj_c_iff : ∀ (F : SimpleGraph V) (T' : Finset V),
      (∀ x y, F.Adj x y ↔ arcOf T' x y ∨ arcOf T' y x) → ∀ y, F.Adj c y ↔ y ∈ A := by
    intro F T' hF y
    rw [hF]
    constructor
    · rintro (h | h)
      · rcases h with ⟨hcp, _⟩ | ⟨hcq, _⟩ | ⟨hA, _⟩ | ⟨hA, _, _⟩ | ⟨hB, _, _⟩
        · exact False.elim (hpc hcp.symm)
        · exact False.elim (hqc hcq.symm)
        · exact False.elim (hcA hA)
        · exact False.elim (hcA hA)
        · exact False.elim (hcB hB)
      · rcases h with ⟨_, hcq⟩ | ⟨_, hcBT⟩ | ⟨hyA, _⟩ | ⟨_, hB, _⟩ | ⟨_, hB, _⟩
        · exact False.elim (hqc hcq.symm)
        · exact False.elim (hcB (Finset.mem_sdiff.mp hcBT).1)
        · exact hyA
        · exact False.elim (hcB hB)
        · exact False.elim (hcB hB)
    · intro hyA
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hyA, Or.inl rfl⟩)))
  have hadj_d_iff : ∀ (F : SimpleGraph V) (T' : Finset V),
      (∀ x y, F.Adj x y ↔ arcOf T' x y ∨ arcOf T' y x) → ∀ y, F.Adj d y ↔ y ∈ A := by
    intro F T' hF y
    rw [hF]
    constructor
    · rintro (h | h)
      · rcases h with ⟨hdp, _⟩ | ⟨hdq, _⟩ | ⟨hA, _⟩ | ⟨hA, _, _⟩ | ⟨hB, _, _⟩
        · exact False.elim (hpd hdp.symm)
        · exact False.elim (hqd hdq.symm)
        · exact False.elim (hdA hA)
        · exact False.elim (hdA hA)
        · exact False.elim (hdB hB)
      · rcases h with ⟨_, hdq⟩ | ⟨_, hdBT⟩ | ⟨hyA, _⟩ | ⟨_, hB, _⟩ | ⟨_, hB, _⟩
        · exact False.elim (hqd hdq.symm)
        · exact False.elim (hdB (Finset.mem_sdiff.mp hdBT).1)
        · exact hyA
        · exact False.elim (hdB hB)
        · exact False.elim (hdB hB)
    · intro hyA
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hyA, Or.inr rfl⟩)))
  have hadj_AA : ∀ (F : SimpleGraph V) (T' : Finset V),
      (∀ x y, F.Adj x y ↔ arcOf T' x y ∨ arcOf T' y x) →
      ∀ {x y}, x ∈ A → y ∈ A → ¬ F.Adj x y := by
    intro F T' hF x y hxA hyA hadj
    rw [hF] at hadj
    rcases hadj with h | h
    · rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, rfl | rfl⟩ | ⟨_, hB, _⟩ | ⟨hB, _, _⟩
      · exact hpA hxA
      · exact hqA hxA
      · exact hcA hyA
      · exact hdA hyA
      · exact hAB hyA hB
      · exact hAB hxA hB
    · rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, rfl | rfl⟩ | ⟨_, hB, _⟩ | ⟨hB, _, _⟩
      · exact hpA hyA
      · exact hqA hyA
      · exact hcA hxA
      · exact hdA hxA
      · exact hAB hxA hB
      · exact hAB hyA hB
  have hadj_AB : ∀ (F : SimpleGraph V) (T' : Finset V),
      (∀ x y, F.Adj x y ↔ arcOf T' x y ∨ arcOf T' y x) →
      ∀ {x y}, x ∈ A → y ∈ B → (F.Adj x y ↔ x ∉ e y) := by
    intro F T' hF x y hxA hyB
    rw [hF]
    constructor
    · rintro (h | h)
      · rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, rfl | rfl⟩ | ⟨_, _, hne⟩ | ⟨hB, _, _⟩
        · exact False.elim (hpA hxA)
        · exact False.elim (hqA hxA)
        · exact False.elim (hcB hyB)
        · exact False.elim (hdB hyB)
        · exact hne
        · exact False.elim (hAB hxA hB)
      · rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨hA, _⟩ | ⟨hA, _, _⟩ | ⟨_, hB, _⟩
        · exact False.elim (hpB hyB)
        · exact False.elim (hqB hyB)
        · exact False.elim (hBA hyB hA)
        · exact False.elim (hBA hyB hA)
        · exact False.elim (hAB hxA hB)
    · intro hne
      exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨hxA, hyB, hne⟩))))
  have hadj_BB : ∀ (F : SimpleGraph V) (T' : Finset V),
      (∀ x y, F.Adj x y ↔ arcOf T' x y ∨ arcOf T' y x) →
      ∀ {x y}, x ∈ B → y ∈ B → (F.Adj x y ↔ x ≠ y) := by
    intro F T' hF x y hxB hyB
    constructor
    · intro hadj
      exact F.ne_of_adj hadj
    · intro hne
      rw [hF]
      exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨hxB, hyB, hne⟩))))
  have hdom_S_ge3 : ∀ (F : SimpleGraph V) (T' : Finset V),
      T' ⊆ B → (∀ x y, F.Adj x y ↔ arcOf T' x y ∨ arcOf T' y x) →
      meets T' → ∀ Y : Finset V,
      (∀ v ∈ A ∪ {c, d} ∪ T', ∃ u ∈ Y, u = v ∨ F.Adj u v) → 3 ≤ Y.card := by
    intro F T' hT'B hF hmeets Y hYcov
    by_contra hlt
    have hYle : Y.card ≤ 2 := by omega
    let YA : Finset V := Y ∩ A
    have hYA_sub : YA ⊆ Y := Finset.inter_subset_left
    have hYA_le : YA.card ≤ 2 := (Finset.card_le_card hYA_sub).trans hYle
    have hYA_cases : YA.card = 0 ∨ YA.card = 1 ∨ YA.card = 2 := by omega
    rcases hYA_cases with h0 | h1 | h2
    · have hYA_empty : ∀ u ∈ Y, u ∉ A := by
        intro u huY huA
        have hmem : u ∈ YA := Finset.mem_inter.mpr ⟨huY, huA⟩
        have h0' : YA = ∅ := Finset.card_eq_zero.mp h0
        rw [h0'] at hmem
        exact Finset.notMem_empty u hmem
      have hcY : c ∈ Y := by
        have hcS : c ∈ A ∪ {c, d} ∪ T' := by simp
        obtain ⟨u, huY, huc⟩ := hYcov c hcS
        rcases huc with rfl | hadj
        · exact huY
        · exact False.elim (hYA_empty u huY ((hadj_c_iff F T' hF u).mp (SimpleGraph.Adj.symm hadj)))
      have hdY : d ∈ Y := by
        have hdS : d ∈ A ∪ {c, d} ∪ T' := by simp
        obtain ⟨u, huY, hud⟩ := hYcov d hdS
        rcases hud with rfl | hadj
        · exact huY
        · exact False.elim (hYA_empty u huY ((hadj_d_iff F T' hF u).mp (SimpleGraph.Adj.symm hadj)))
      have hcd_sub : ({c, d} : Finset V) ⊆ Y :=
        Finset.insert_subset_iff.mpr ⟨hcY, Finset.singleton_subset_iff.mpr hdY⟩
      have hY_eq : Y = {c, d} :=
        (Finset.eq_of_subset_of_card_le hcd_sub (by rw [Finset.card_pair hcd]; exact hYle)).symm
      obtain ⟨b, hbT', _⟩ := hmeets a1 ha1A
      have hbS : b ∈ A ∪ {c, d} ∪ T' := Finset.mem_union_right _ hbT'
      obtain ⟨u, huY, hub⟩ := hYcov b hbS
      rw [hY_eq] at huY
      rcases Finset.mem_insert.mp huY with rfl | hu'
      · rcases hub with rfl | hadj
        · exact hcB (hT'B hbT')
        · exact hBA (hT'B hbT') ((hadj_c_iff F T' hF b).mp hadj)
      · rw [Finset.mem_singleton] at hu'
        subst hu'
        rcases hub with rfl | hadj
        · exact hdB (hT'B hbT')
        · exact hBA (hT'B hbT') ((hadj_d_iff F T' hF b).mp hadj)
    · obtain ⟨i, hYA_eq⟩ := Finset.card_eq_one.mp h1
      have hiYA : i ∈ YA := by rw [hYA_eq]; exact Finset.mem_singleton_self i
      have hiY : i ∈ Y := (Finset.mem_inter.mp hiYA).1
      have hiA : i ∈ A := (Finset.mem_inter.mp hiYA).2
      obtain ⟨b, hbT', hib⟩ := hmeets i hiA
      have hbB : b ∈ B := hT'B hbT'
      have hbS : b ∈ A ∪ {c, d} ∪ T' := Finset.mem_union_right _ hbT'
      obtain ⟨y, hyY, hyb⟩ := hYcov b hbS
      have hyi : y ≠ i := by
        intro rfl
        rcases hyb with rfl | hadj
        · exact hAB hiA hbB
        · exact ((hadj_AB F T' hF hiA hbB).mp hadj) hib
      have hiy_sub : ({i, y} : Finset V) ⊆ Y :=
        Finset.insert_subset_iff.mpr ⟨hiY, Finset.singleton_subset_iff.mpr hyY⟩
      have hY_eq : Y = {i, y} :=
        (Finset.eq_of_subset_of_card_le hiy_sub (by rw [Finset.card_pair hyi.symm]; exact hYle)).symm
      have hyB : y ∈ B := by
        rcases hyb with rfl | hadj
        · exact hbB
        · rcases hpart y with rfl | rfl | hyA | rfl | rfl | hyB'
          · exact False.elim (hqB ((hadj_p_iff F T' hF b).mp hadj ▸ hbB))
          · rcases (hadj_q_iff F T' hF b).mp hadj with rfl | hbBT'
            · exact False.elim (hpB hbB)
            · exact False.elim ((Finset.mem_sdiff.mp hbBT').2 hbT')
          · have hyYA : y ∈ YA := Finset.mem_inter.mpr ⟨hyY, hyA⟩
            rw [hYA_eq, Finset.mem_singleton] at hyYA
            exact False.elim (hyi hyYA)
          · exact False.elim (hBA hbB ((hadj_c_iff F T' hF b).mp hadj))
          · exact False.elim (hBA hbB ((hadj_d_iff F T' hF b).mp hadj))
          · exact hyB'
      obtain ⟨j, hjey, hji⟩ := hex_other_in_eb hyB i
      have hjA : j ∈ A := (he y hyB).1 hjey
      have hjS : j ∈ A ∪ {c, d} ∪ T' := Finset.mem_union_left _ (Finset.mem_union_left _ hjA)
      obtain ⟨u, huY, huj⟩ := hYcov j hjS
      rw [hY_eq] at huY
      rcases Finset.mem_insert.mp huY with rfl | hu'
      · rcases huj with rfl | hadj
        · exact hji rfl
        · exact hadj_AA F T' hF hiA hjA hadj
      · rw [Finset.mem_singleton] at hu'
        subst hu'
        rcases huj with rfl | hadj
        · exact hBA hyB hjA
        · exact ((hadj_AB F T' hF hjA hyB).mp (SimpleGraph.Adj.symm hadj)) hjey
    · have hY_eq_YA : Y = YA :=
        (Finset.eq_of_subset_of_card_le hYA_sub (by omega)).symm
      have hYA_subA : Y ⊆ A := by rw [hY_eq_YA]; exact Finset.inter_subset_right
      have hsd := Finset.card_sdiff_add_card_eq_card hYA_subA
      have hpos : 0 < (A \ Y).card := by omega
      obtain ⟨k, hk⟩ := Finset.card_pos.mp hpos
      have hkA : k ∈ A := (Finset.mem_sdiff.mp hk).1
      have hknY : k ∉ Y := (Finset.mem_sdiff.mp hk).2
      have hkS : k ∈ A ∪ {c, d} ∪ T' := Finset.mem_union_left _ (Finset.mem_union_left _ hkA)
      obtain ⟨u, huY, huk⟩ := hYcov k hkS
      rcases huk with rfl | hadj
      · exact hknY huY
      · exact hadj_AA F T' hF (hYA_subA huY) hkA hadj
  have hdom_univ_ge4 : ∀ (F : SimpleGraph V) (T' : Finset V),
      T' ⊆ B → (∀ x y, F.Adj x y ↔ arcOf T' x y ∨ arcOf T' y x) →
      meets T' → ∀ X : Finset V,
      (∀ v ∈ (Finset.univ : Finset V), ∃ u ∈ X, u = v ∨ F.Adj u v) → 4 ≤ X.card := by
    intro F T' hT'B hF hmeets X hXcov
    obtain ⟨u0, hu0X, hu0p⟩ := hXcov p (Finset.mem_univ p)
    have hu0_pq : u0 = p ∨ u0 = q := by
      rcases hu0p with rfl | hadj
      · exact Or.inl rfl
      · exact Or.inr ((hadj_p_iff F T' hF u0).mp (SimpleGraph.Adj.symm hadj))
    have hYcov : ∀ v ∈ A ∪ {c, d} ∪ T', ∃ u ∈ X.erase u0, u = v ∨ F.Adj u v := by
      intro v hvS
      obtain ⟨u, huX, huv⟩ := hXcov v (Finset.mem_univ v)
      have hu_ne : u ≠ u0 := by
        intro rfl
        have hv_blk : v ∈ A ∨ v = c ∨ v = d ∨ v ∈ T' := by
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hvS
          rcases hvS with (hA | hcd') | hT'
          · exact Or.inl hA
          · rcases hcd' with rfl | rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr hT'))
        rcases hu0_pq with rfl | rfl
        · rcases huv with rfl | hadj
          · rcases hv_blk with h | h | h | h
            · exact hpA h
            · exact hpc h
            · exact hpd h
            · exact hpB (hT'B h)
          · have hvq : v = q := (hadj_p_iff F T' hF v).mp hadj
            subst hvq
            rcases hv_blk with h | h | h | h
            · exact hqA h
            · exact hqc h
            · exact hqd h
            · exact hqB (hT'B h)
        · rcases huv with rfl | hadj
          · rcases hv_blk with h | h | h | h
            · exact hqA h
            · exact hqc h
            · exact hqd h
            · exact hqB (hT'B h)
          · rcases (hadj_q_iff F T' hF v).mp hadj with rfl | hvBT'
            · rcases hv_blk with h | h | h | h
              · exact hpA h
              · exact hpc h
              · exact hpd h
              · exact hpB (hT'B h)
            · rcases hv_blk with h | rfl | rfl | h
              · exact hAB h (Finset.mem_sdiff.mp hvBT').1
              · exact hcB (Finset.mem_sdiff.mp hvBT').1
              · exact hdB (Finset.mem_sdiff.mp hvBT').1
              · exact (Finset.mem_sdiff.mp hvBT').2 h
      exact ⟨u, Finset.mem_erase.mpr ⟨hu_ne, huX⟩, huv⟩
    have h3 : 3 ≤ (X.erase u0).card := hdom_S_ge3 F T' hT'B hF hmeets (X.erase u0) hYcov
    have her := Finset.card_erase_add_one hu0X
    omega
  have hcov_block3 : ∀ v ∈ block, ∃ u ∈ ({a1, a2, b_ref} : Finset V), u = v ∨ G.Adj u v := by
    intro v hv
    rcases (hmem_block v).mp hv with hvA | hvc | hvd | hvB
    · by_cases h1 : v = a1
      · exact ⟨a1, hm3_1, Or.inl h1.symm⟩
      · by_cases h2 : v = a2
        · exact ⟨a2, hm3_2, Or.inl h2.symm⟩
        · refine ⟨b_ref, hm3_3, Or.inr (SimpleGraph.Adj.symm ((hadj_AB G T hG hvA hb_refB).mpr ?_))⟩
          rw [heb_ref]
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨h1, h2⟩
    · rw [hvc]; exact ⟨a1, hm3_1, Or.inr (SimpleGraph.Adj.symm ((hadj_c_iff G T hG a1).mpr ha1A))⟩
    · rw [hvd]; exact ⟨a1, hm3_1, Or.inr (SimpleGraph.Adj.symm ((hadj_d_iff G T hG a1).mpr ha1A))⟩
    · by_cases hbr : b_ref = v
      · exact ⟨b_ref, hm3_3, Or.inl hbr⟩
      · exact ⟨b_ref, hm3_3, Or.inr ((hadj_BB G T hG hb_refB hvB).mpr hbr)⟩
  have hcov_univ4 : ∀ v ∈ (Finset.univ : Finset V),
      ∃ u ∈ ({q, a1, a2, b_ref} : Finset V), u = v ∨ G.Adj u v := by
    intro v _
    rcases hvert v with hvp | hvq | hv
    · rw [hvp]; exact ⟨q, hm4_1, Or.inr (SimpleGraph.Adj.symm ((hadj_p_iff G T hG q).mpr rfl))⟩
    · rw [hvq]; exact ⟨q, hm4_1, Or.inl rfl⟩
    · obtain ⟨u, hu, huv⟩ := hcov_block3 v hv
      exact ⟨u, Finset.mem_insert_of_mem hu, huv⟩
  have hconj1 : minD G Finset.univ 4 ↔ meets T := by
    constructor
    · intro hmin4
      by_contra hnotm
      have hex : ∃ i ∈ A, ∀ b ∈ T, i ∉ e b := by
        dsimp only [meets] at hnotm
        push_neg at hnotm
        exact hnotm
      obtain ⟨i, hiA, hi_uncov⟩ := hex
      have hcov3 : ∀ v ∈ (Finset.univ : Finset V),
          ∃ u ∈ ({q, i, c} : Finset V), u = v ∨ G.Adj u v := by
        intro v _
        rcases hpart v with hvp | hvq | hvA | hvc | hvd | hvB
        · rw [hvp]; exact ⟨q, hm3_1, Or.inr (SimpleGraph.Adj.symm ((hadj_p_iff G T hG q).mpr rfl))⟩
        · rw [hvq]; exact ⟨q, hm3_1, Or.inl rfl⟩
        · exact ⟨c, hm3_3, Or.inr ((hadj_c_iff G T hG v).mpr hvA)⟩
        · rw [hvc]; exact ⟨c, hm3_3, Or.inl rfl⟩
        · rw [hvd]; exact ⟨i, hm3_2, Or.inr (SimpleGraph.Adj.symm ((hadj_d_iff G T hG i).mpr hiA))⟩
        · by_cases hvT : v ∈ T
          · exact ⟨i, hm3_2, Or.inr ((hadj_AB G T hG hiA hvB).mpr (hi_uncov v hvT))⟩
          · exact ⟨q, hm3_1, Or.inr ((hadj_q_iff G T hG v).mpr (Or.inr (Finset.mem_sdiff.mpr ⟨hvB, hvT⟩)))⟩
      have h4le : 4 ≤ ({q, i, c} : Finset V).card := hmin4.2 ⟨{q, i, c}, rfl, hcov3⟩
      have hle3 := hcard3 q i c
      omega
    · intro hmeets
      have hge4 : ∀ k, (∃ X : Finset V, X.card = k ∧
          ∀ v ∈ (Finset.univ : Finset V), ∃ u ∈ X, u = v ∨ G.Adj u v) → 4 ≤ k := by
        rintro k ⟨X, rfl, hX⟩
        exact hdom_univ_ge4 G T hTB hG hmeets X hX
      have hcard_eq : ({q, a1, a2, b_ref} : Finset V).card = 4 := by
        have hle := hcard4 q a1 a2 b_ref
        have hge := hdom_univ_ge4 G T hTB hG hmeets {q, a1, a2, b_ref} hcov_univ4
        omega
      exact ⟨⟨{q, a1, a2, b_ref}, hcard_eq, hcov_univ4⟩, hge4⟩
  have hconj2 : meets T → minD G S 3 ∧ (∀ v, v ∈ block ↔ ∃ u ∈ S, u = v ∨ G.Adj u v) := by
    intro hmeets
    constructor
    · have hcovS3 : ∀ v ∈ S, ∃ u ∈ ({a1, a2, b_ref} : Finset V), u = v ∨ G.Adj u v := by
        intro v hvS
        have hv_blk : v ∈ block := by
          rcases (hmem_S v).mp hvS with h | h | h | h
          · exact (hmem_block v).mpr (Or.inl h)
          · exact (hmem_block v).mpr (Or.inr (Or.inl h))
          · exact (hmem_block v).mpr (Or.inr (Or.inr (Or.inl h)))
          · exact (hmem_block v).mpr (Or.inr (Or.inr (Or.inr (hTB h))))
        exact hcov_block3 v hv_blk
      have hge3 : ∀ k, (∃ X : Finset V, X.card = k ∧
          ∀ v ∈ S, ∃ u ∈ X, u = v ∨ G.Adj u v) → 3 ≤ k := by
        rintro k ⟨X, rfl, hX⟩
        exact hdom_S_ge3 G T hTB hG hmeets X hX
      have hcard_eq : ({a1, a2, b_ref} : Finset V).card = 3 := by
        have hle := hcard3 a1 a2 b_ref
        have hge := hdom_S_ge3 G T hTB hG hmeets {a1, a2, b_ref} hcovS3
        omega
      exact ⟨⟨{a1, a2, b_ref}, hcard_eq, hcovS3⟩, hge3⟩
    · intro v
      constructor
      · intro hv
        rcases (hmem_block v).mp hv with hvA | rfl | rfl | hvB
        · exact ⟨v, (hmem_S v).mpr (Or.inl hvA), Or.inl rfl⟩
        · exact ⟨v, (hmem_S v).mpr (Or.inr (Or.inl rfl)), Or.inl rfl⟩
        · exact ⟨v, (hmem_S v).mpr (Or.inr (Or.inr (Or.inl rfl))), Or.inl rfl⟩
        · obtain ⟨a, haA, han⟩ := hex_outside_eb hvB
          exact ⟨a, (hmem_S a).mpr (Or.inl haA), Or.inr ((hadj_AB G T hG haA hvB).mpr han)⟩
      · rintro ⟨u, huS, huv⟩
        rcases hvert v with rfl | rfl | hv
        · rcases huv with rfl | hadj
          · rcases (hmem_S _).mp huS with h | h | h | h
            · exact False.elim (hpA h)
            · exact False.elim (hpc h)
            · exact False.elim (hpd h)
            · exact False.elim (hpB (hTB h))
          · have huq : u = q := (hadj_p_iff G T hG u).mp (SimpleGraph.Adj.symm hadj)
            subst huq
            rcases (hmem_S _).mp huS with h | h | h | h
            · exact False.elim (hqA h)
            · exact False.elim (hqc h)
            · exact False.elim (hqd h)
            · exact False.elim (hqB (hTB h))
        · rcases huv with rfl | hadj
          · rcases (hmem_S _).mp huS with h | h | h | h
            · exact False.elim (hqA h)
            · exact False.elim (hqc h)
            · exact False.elim (hqd h)
            · exact False.elim (hqB (hTB h))
          · rcases (hadj_q_iff G T hG u).mp (SimpleGraph.Adj.symm hadj) with rfl | huBT
            · rcases (hmem_S _).mp huS with h | h | h | h
              · exact False.elim (hpA h)
              · exact False.elim (hpc h)
              · exact False.elim (hpd h)
              · exact False.elim (hpB (hTB h))
            · rcases (hmem_S u).mp huS with h | rfl | rfl | h
              · exact False.elim (hAB h (Finset.mem_sdiff.mp huBT).1)
              · exact False.elim (hcB (Finset.mem_sdiff.mp huBT).1)
              · exact False.elim (hdB (Finset.mem_sdiff.mp huBT).1)
              · exact False.elim ((Finset.mem_sdiff.mp huBT).2 h)
        · exact hv
  have hconj4 : minimal ↔ meets T ∧ ∀ b ∈ T, ∃ i ∈ e b, (∀ b' ∈ T, i ∈ e b' → b' = b) := by
    constructor
    · rintro ⟨hmeets, hrem⟩
      refine ⟨hmeets, fun b hbT => ?_⟩
      have hnot := hrem b hbT
      dsimp only [meets] at hnot
      push_neg at hnot
      obtain ⟨i, hiA, hi_no⟩ := hnot
      obtain ⟨b0, hb0T, hib0⟩ := hmeets i hiA
      have hb0_eq : b0 = b := by
        by_contra hne
        exact hi_no b0 (Finset.mem_erase.mpr ⟨hne, hb0T⟩) hib0
      subst hb0_eq
      refine ⟨i, hib0, fun b' hb'T hib' => ?_⟩
      by_contra hne
      exact hi_no b' (Finset.mem_erase.mpr ⟨hne, hb'T⟩) hib'
    · rintro ⟨hmeets, hpriv⟩
      refine ⟨hmeets, fun b hbT hmer => ?_⟩
      obtain ⟨i, hib, huniq⟩ := hpriv b hbT
      have hiA : i ∈ A := (he b (hTB hbT)).1 hib
      obtain ⟨b', hb'er, hib'⟩ := hmer i hiA
      have hb'ne : b' ≠ b := (Finset.mem_erase.mp hb'er).1
      have hb'T : b' ∈ T := (Finset.mem_erase.mp hb'er).2
      exact hb'ne (huniq b' hb'T hib')
  have hpriv_b0 : minimal → ∀ b ∈ T, ∃ i ∈ e b, (∀ b' ∈ T, i ∈ e b' → b' = b) ∧
      ∃ b0 ∈ B \ T, i ∈ e b0 ∧ (∀ a ∈ A, a ≠ i → a ∉ e b ∨ a ∉ e b0) := by
    intro hmin b hbT
    obtain ⟨_, hpriv⟩ := hconj4.mp hmin
    obtain ⟨i, hib, huniq⟩ := hpriv b hbT
    have hbB : b ∈ B := hTB hbT
    have hiA : i ∈ A := (he b hbB).1 hib
    obtain ⟨k, hkA, hkn⟩ := hex_outside_eb hbB
    have hik : i ≠ k := fun heq => hkn (heq ▸ hib)
    obtain ⟨b0, hb0B, heb0⟩ := hex_b_pair hiA hkA hik
    have hb0nT : b0 ∉ T := by
      intro hb0T
      have hi0 : i ∈ e b0 := by rw [heb0]; exact Finset.mem_insert_self i {k}
      have heqb : b0 = b := huniq b0 hb0T hi0
      have hk0 : k ∈ e b0 := by rw [heb0]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self k)
      rw [heqb] at hk0
      exact hkn hk0
    refine ⟨i, hib, huniq, b0, Finset.mem_sdiff.mpr ⟨hb0B, hb0nT⟩, ?_, ?_⟩
    · rw [heb0]; exact Finset.mem_insert_self i {k}
    · intro a _ hai
      by_cases hab0 : a ∈ e b0
      · rw [heb0] at hab0
        rcases Finset.mem_insert.mp hab0 with rfl | hak
        · exact False.elim (hai rfl)
        · rw [Finset.mem_singleton] at hak
          subst hak
          exact Or.inl hkn
      · exact Or.inr hab0
  have hex_b0_of_min : minimal → ∃ b0 ∈ B \ T, True := by
    intro hmin
    obtain ⟨b, hbT, _⟩ := hmin.1 a1 ha1A
    obtain ⟨_, _, _, b0, hb0, _, _⟩ := hpriv_b0 hmin b hbT
    exact ⟨b0, hb0, trivial⟩
  have hconj3 : crit ↔ minimal := by
    constructor
    · rintro ⟨hmin4, hadd⟩
      have hmeets : meets T := hconj1.mp hmin4
      refine ⟨hmeets, fun b hbT hmer => ?_⟩
      have hqb : q ≠ b := fun heq => hqB (heq ▸ hTB hbT)
      have hnotadj : ¬ G.Adj q b := by
        intro hadj
        rcases (hadj_q_iff G T hG b).mp hadj with hbp | hbBT
        · exact hpB (hbp ▸ hTB hbT)
        · exact (Finset.mem_sdiff.mp hbBT).2 hbT
      have hmin3 := hadd q b hqb hnotadj
      have hG'_arc : ∀ x y, (G ⊔ SimpleGraph.edge q b).Adj x y ↔
          arcOf (T.erase b) x y ∨ arcOf (T.erase b) y x := by
        intro x y
        rw [SimpleGraph.sup_adj, SimpleGraph.edge_adj, hG]
        have hsdiff_iff : ∀ z, z ∈ B \ T.erase b ↔ z ∈ B \ T ∨ z = b := by
          intro z
          simp only [Finset.mem_sdiff, Finset.mem_erase]
          constructor
          · rintro ⟨hzB, hnot⟩
            by_cases hzb : z = b
            · exact Or.inr hzb
            · exact Or.inl ⟨hzB, fun hzT => hnot ⟨hzb, hzT⟩⟩
          · rintro (⟨hzB, hznT⟩ | rfl)
            · exact ⟨hzB, fun h => hznT h.2⟩
            · exact ⟨hTB hbT, fun h => h.1 rfl⟩
        constructor
        · rintro ((h | h) | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩)
          · left
            rcases h with h1 | ⟨rfl, hyBT⟩ | h3 | h4 | h5
            · exact Or.inl h1
            · exact Or.inr (Or.inl ⟨rfl, (hsdiff_iff y).mpr (Or.inl hyBT)⟩)
            · exact Or.inr (Or.inr (Or.inl h3))
            · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))
          · right
            rcases h with h1 | ⟨rfl, hxBT⟩ | h3 | h4 | h5
            · exact Or.inl h1
            · exact Or.inr (Or.inl ⟨rfl, (hsdiff_iff x).mpr (Or.inl hxBT)⟩)
            · exact Or.inr (Or.inr (Or.inl h3))
            · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))
          · exact Or.inl (Or.inr (Or.inl ⟨rfl, (hsdiff_iff _).mpr (Or.inr rfl)⟩))
          · exact Or.inr (Or.inr (Or.inl ⟨rfl, (hsdiff_iff _).mpr (Or.inr rfl)⟩))
        · rintro (h | h)
          · rcases h with h1 | ⟨rfl, hy⟩ | h3 | h4 | h5
            · exact Or.inl (Or.inl (Or.inl h1))
            · rcases (hsdiff_iff y).mp hy with hyBT | rfl
              · exact Or.inl (Or.inl (Or.inr (Or.inl ⟨rfl, hyBT⟩)))
              · exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hqb⟩
            · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inl h3))))
            · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h4)))))
            · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr h5)))))
          · rcases h with h1 | ⟨rfl, hx⟩ | h3 | h4 | h5
            · exact Or.inl (Or.inr (Or.inl h1))
            · rcases (hsdiff_iff x).mp hx with hxBT | rfl
              · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨rfl, hxBT⟩)))
              · exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, hqb.symm⟩
            · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h3))))
            · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4)))))
            · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h5)))))
      obtain ⟨X, hXcard, hXcov⟩ := hmin3.1
      have hge4 := hdom_univ_ge4 (G ⊔ SimpleGraph.edge q b) (T.erase b)
        ((Finset.erase_subset b T).trans hTB) hG'_arc hmer X hXcov
      omega
    · intro hmin
      have hmeets : meets T := hmin.1
      have hmin4 : minD G Finset.univ 4 := hconj1.mpr hmeets
      refine ⟨hmin4, fun x y hxy hnotadj => ?_⟩
      have hge3 : ∀ k, (∃ X : Finset V, X.card = k ∧
          ∀ v ∈ (Finset.univ : Finset V), ∃ u ∈ X, u = v ∨ (G ⊔ SimpleGraph.edge x y).Adj u v) →
          3 ≤ k := by
        rintro k ⟨X, rfl, hXcov⟩
        by_cases hxX : x ∈ X
        · have hcov_ins : ∀ v ∈ (Finset.univ : Finset V),
              ∃ u ∈ insert y X, u = v ∨ G.Adj u v := by
            intro v _
            by_cases hvy : v = y
            · exact ⟨y, Finset.mem_insert_self y X, Or.inl hvy.symm⟩
            · obtain ⟨u, huX, huv⟩ := hXcov v (Finset.mem_univ v)
              rcases huv with rfl | hadj
              · exact ⟨u, Finset.mem_insert_of_mem huX, Or.inl rfl⟩
              · rw [SimpleGraph.sup_adj, SimpleGraph.edge_adj] at hadj
                rcases hadj with hGuv | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩
                · exact ⟨u, Finset.mem_insert_of_mem huX, Or.inr hGuv⟩
                · exact False.elim (hvy rfl)
                · exact ⟨_, Finset.mem_insert_of_mem hxX, Or.inl rfl⟩
          have h4 := hmin4.2 ⟨insert y X, rfl, hcov_ins⟩
          have hins := Finset.card_insert_le y X
          omega
        · by_cases hyX : y ∈ X
          · have hcov_ins : ∀ v ∈ (Finset.univ : Finset V),
                ∃ u ∈ insert x X, u = v ∨ G.Adj u v := by
              intro v _
              by_cases hvx : v = x
              · exact ⟨x, Finset.mem_insert_self x X, Or.inl hvx.symm⟩
              · obtain ⟨u, huX, huv⟩ := hXcov v (Finset.mem_univ v)
                rcases huv with rfl | hadj
                · exact ⟨u, Finset.mem_insert_of_mem huX, Or.inl rfl⟩
                · rw [SimpleGraph.sup_adj, SimpleGraph.edge_adj] at hadj
                  rcases hadj with hGuv | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩
                  · exact ⟨u, Finset.mem_insert_of_mem huX, Or.inr hGuv⟩
                  · exact ⟨_, Finset.mem_insert_of_mem hyX, Or.inl rfl⟩
                  · exact False.elim (hvx rfl)
            have h4 := hmin4.2 ⟨insert x X, rfl, hcov_ins⟩
            have hins := Finset.card_insert_le x X
            omega
          · have hcov_G : ∀ v ∈ (Finset.univ : Finset V), ∃ u ∈ X, u = v ∨ G.Adj u v := by
              intro v _
              obtain ⟨u, huX, huv⟩ := hXcov v (Finset.mem_univ v)
              rcases huv with rfl | hadj
              · exact ⟨u, huX, Or.inl rfl⟩
              · rw [SimpleGraph.sup_adj, SimpleGraph.edge_adj] at hadj
                rcases hadj with hGuv | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩
                · exact ⟨u, huX, Or.inr hGuv⟩
                · exact False.elim (hxX huX)
                · exact False.elim (hyX huX)
            have h4 := hmin4.2 ⟨X, rfl, hcov_G⟩
            omega
      have hdom3_of_triple : ∀ u1 u2 u3 : V,
          (∀ v : V, ∃ u ∈ ({u1, u2, u3} : Finset V),
            u = v ∨ (G ⊔ SimpleGraph.edge x y).Adj u v) →
          minD (G ⊔ SimpleGraph.edge x y) Finset.univ 3 := by
        intro u1 u2 u3 hcov
        have hcov' : ∀ v ∈ (Finset.univ : Finset V),
            ∃ u ∈ ({u1, u2, u3} : Finset V), u = v ∨ (G ⊔ SimpleGraph.edge x y).Adj u v :=
          fun v _ => hcov v
        have hle := hcard3 u1 u2 u3
        have hge := hge3 ({u1, u2, u3} : Finset V).card ⟨{u1, u2, u3}, rfl, hcov'⟩
        have heq : ({u1, u2, u3} : Finset V).card = 3 := by omega
        exact ⟨⟨{u1, u2, u3}, heq, hcov'⟩, hge3⟩
      have hG_sub : ∀ {u v}, G.Adj u v → (G ⊔ SimpleGraph.edge x y).Adj u v :=
        fun h => (SimpleGraph.sup_adj G (SimpleGraph.edge x y) _ _).mpr (Or.inl h)
      have h_xy : (G ⊔ SimpleGraph.edge x y).Adj x y := by
        rw [SimpleGraph.sup_adj, SimpleGraph.edge_adj]
        exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hxy⟩
      have h_yx : (G ⊔ SimpleGraph.edge x y).Adj y x := by
        rw [SimpleGraph.sup_adj, SimpleGraph.edge_adj]
        exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, hxy.symm⟩
      obtain ⟨b0, hb0BT, _⟩ := hex_b0_of_min hmin
      have hb0B : b0 ∈ B := (Finset.mem_sdiff.mp hb0BT).1
      have hcase_p_c : (G ⊔ SimpleGraph.edge x y).Adj c p →
          minD (G ⊔ SimpleGraph.edge x y) Finset.univ 3 := by
        intro hcp
        refine hdom3_of_triple c a1 b0 fun v => ?_
        rcases hpart v with hvp | hvq | hvA | hvc | hvd | hvB
        · rw [hvp]; exact ⟨c, hm3_1, Or.inr hcp⟩
        · rw [hvq]; exact ⟨b0, hm3_3, Or.inr (hG_sub (SimpleGraph.Adj.symm ((hadj_q_iff G T hG b0).mpr (Or.inr hb0BT))))⟩
        · exact ⟨c, hm3_1, Or.inr (hG_sub ((hadj_c_iff G T hG v).mpr hvA))⟩
        · rw [hvc]; exact ⟨c, hm3_1, Or.inl rfl⟩
        · rw [hvd]; exact ⟨a1, hm3_2, Or.inr (hG_sub (SimpleGraph.Adj.symm ((hadj_d_iff G T hG a1).mpr ha1A)))⟩
        · by_cases h : b0 = v
          · exact ⟨b0, hm3_3, Or.inl h⟩
          · exact ⟨b0, hm3_3, Or.inr (hG_sub ((hadj_BB G T hG hb0B hvB).mpr h))⟩
      have hcase_p_d : (G ⊔ SimpleGraph.edge x y).Adj d p →
          minD (G ⊔ SimpleGraph.edge x y) Finset.univ 3 := by
        intro hdp
        refine hdom3_of_triple d a1 b0 fun v => ?_
        rcases hpart v with hvp | hvq | hvA | hvc | hvd | hvB
        · rw [hvp]; exact ⟨d, hm3_1, Or.inr hdp⟩
        · rw [hvq]; exact ⟨b0, hm3_3, Or.inr (hG_sub (SimpleGraph.Adj.symm ((hadj_q_iff G T hG b0).mpr (Or.inr hb0BT))))⟩
        · exact ⟨d, hm3_1, Or.inr (hG_sub ((hadj_d_iff G T hG v).mpr hvA))⟩
        · rw [hvc]; exact ⟨a1, hm3_2, Or.inr (hG_sub (SimpleGraph.Adj.symm ((hadj_c_iff G T hG a1).mpr ha1A)))⟩
        · rw [hvd]; exact ⟨d, hm3_1, Or.inl rfl⟩
        · by_cases h : b0 = v
          · exact ⟨b0, hm3_3, Or.inl h⟩
          · exact ⟨b0, hm3_3, Or.inr (hG_sub ((hadj_BB G T hG hb0B hvB).mpr h))⟩
      have hcase_p_A : ∀ a ∈ A, (G ⊔ SimpleGraph.edge x y).Adj a p →
          minD (G ⊔ SimpleGraph.edge x y) Finset.univ 3 := by
        intro a haA hap
        refine hdom3_of_triple a c b0 fun v => ?_
        rcases hpart v with hvp | hvq | hvA | hvc | hvd | hvB
        · rw [hvp]; exact ⟨a, hm3_1, Or.inr hap⟩
        · rw [hvq]; exact ⟨b0, hm3_3, Or.inr (hG_sub (SimpleGraph.Adj.symm ((hadj_q_iff G T hG b0).mpr (Or.inr hb0BT))))⟩
        · exact ⟨c, hm3_2, Or.inr (hG_sub ((hadj_c_iff G T hG v).mpr hvA))⟩
        · rw [hvc]; exact ⟨c, hm3_2, Or.inl rfl⟩
        · rw [hvd]; exact ⟨a, hm3_1, Or.inr (hG_sub (SimpleGraph.Adj.symm ((hadj_d_iff G T hG a).mpr haA)))⟩
        · by_cases h : b0 = v
          · exact ⟨b0, hm3_3, Or.inl h⟩
          · exact ⟨b0, hm3_3, Or.inr (hG_sub ((hadj_BB G T hG hb0B hvB).mpr h))⟩
      have hcase_p_B : ∀ b ∈ B, (G ⊔ SimpleGraph.edge x y).Adj b p →
          minD (G ⊔ SimpleGraph.edge x y) Finset.univ 3 := by
        intro b hbB hbp
        by_cases hbT : b ∈ T
        · obtain ⟨i, hib, _, b0', hb0'BT, _, hcovA⟩ := hpriv_b0 hmin b hbT
          have hiA : i ∈ A := (he b hbB).1 hib
          have hb0'B : b0' ∈ B := (Finset.mem_sdiff.mp hb0'BT).1
          refine hdom3_of_triple b b0' i fun v => ?_
          rcases hpart v with hvp | hvq | hvA | hvc | hvd | hvB
          · rw [hvp]; exact ⟨b, hm3_1, Or.inr hbp⟩
          · rw [hvq]; exact ⟨b0', hm3_2, Or.inr (hG_sub (SimpleGraph.Adj.symm ((hadj_q_iff G T hG b0').mpr (Or.inr hb0'BT))))⟩
          · by_cases hvi : v = i
            · exact ⟨i, hm3_3, Or.inl hvi.symm⟩
            · rcases hcovA v hvA hvi with hnb | hnb0
              · exact ⟨b, hm3_1, Or.inr (hG_sub (SimpleGraph.Adj.symm ((hadj_AB G T hG hvA hbB).mpr hnb)))⟩
              · exact ⟨b0', hm3_2, Or.inr (hG_sub (SimpleGraph.Adj.symm ((hadj_AB G T hG hvA hb0'B).mpr hnb0)))⟩
          · rw [hvc]; exact ⟨i, hm3_3, Or.inr (hG_sub (SimpleGraph.Adj.symm ((hadj_c_iff G T hG i).mpr hiA)))⟩
          · rw [hvd]; exact ⟨i, hm3_3, Or.inr (hG_sub (SimpleGraph.Adj.symm ((hadj_d_iff G T hG i).mpr hiA)))⟩
          · by_cases h : b = v
            · exact ⟨b, hm3_1, Or.inl h⟩
            · exact ⟨b, hm3_1, Or.inr (hG_sub ((hadj_BB G T hG hbB hvB).mpr h))⟩
        · obtain ⟨e1, e2, _, heb⟩ := Finset.card_eq_two.mp (he b hbB).2
          have he1A : e1 ∈ A := (he b hbB).1 (by rw [heb]; exact Finset.mem_insert_self e1 {e2})
          have hbBT : b ∈ B \ T := Finset.mem_sdiff.mpr ⟨hbB, hbT⟩
          refine hdom3_of_triple b e1 e2 fun v => ?_
          rcases hpart v with hvp | hvq | hvA | hvc | hvd | hvB
          · rw [hvp]; exact ⟨b, hm3_1, Or.inr hbp⟩
          · rw [hvq]; exact ⟨b, hm3_1, Or.inr (hG_sub (SimpleGraph.Adj.symm ((hadj_q_iff G T hG b).mpr (Or.inr hbBT))))⟩
          · by_cases h1 : v = e1
            · exact ⟨e1, hm3_2, Or.inl h1.symm⟩
            · by_cases h2 : v = e2
              · exact ⟨e2, hm3_3, Or.inl h2.symm⟩
              · refine ⟨b, hm3_1, Or.inr (hG_sub (SimpleGraph.Adj.symm ((hadj_AB G T hG hvA hbB).mpr ?_)))⟩
                rw [heb]
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                exact ⟨h1, h2⟩
          · rw [hvc]; exact ⟨e1, hm3_2, Or.inr (hG_sub (SimpleGraph.Adj.symm ((hadj_c_iff G T hG e1).mpr he1A)))⟩
          · rw [hvd]; exact ⟨e1, hm3_2, Or.inr (hG_sub (SimpleGraph.Adj.symm ((hadj_d_iff G T hG e1).mpr he1A)))⟩
          · by_cases h : b = v
            · exact ⟨b, hm3_1, Or.inl h⟩
            · exact ⟨b, hm3_1, Or.inr (hG_sub ((hadj_BB G T hG hbB hvB).mpr h))⟩
      have hcase_q_c : (G ⊔ SimpleGraph.edge x y).Adj q c →
          minD (G ⊔ SimpleGraph.edge x y) Finset.univ 3 := by
        intro hqc'
        refine hdom3_of_triple q d b_ref fun v => ?_
        rcases hpart v with hvp | hvq | hvA | hvc | hvd | hvB
        · rw [hvp]; exact ⟨q, hm3_1, Or.inr (hG_sub (SimpleGraph.Adj.symm ((hadj_p_iff G T hG q).mpr rfl)))⟩
        · rw [hvq]; exact ⟨q, hm3_1, Or.inl rfl⟩
        · exact ⟨d, hm3_2, Or.inr (hG_sub ((hadj_d_iff G T hG v).mpr hvA))⟩
        · rw [hvc]; exact ⟨q, hm3_1, Or.inr hqc'⟩
        · rw [hvd]; exact ⟨d, hm3_2, Or.inl rfl⟩
        · by_cases h : b_ref = v
          · exact ⟨b_ref, hm3_3, Or.inl h⟩
          · exact ⟨b_ref, hm3_3, Or.inr (hG_sub ((hadj_BB G T hG hb_refB hvB).mpr h))⟩
      have hcase_q_d : (G ⊔ SimpleGraph.edge x y).Adj q d →
          minD (G ⊔ SimpleGraph.edge x y) Finset.univ 3 := by
        intro hqd'
        refine hdom3_of_triple q c b_ref fun v => ?_
        rcases hpart v with hvp | hvq | hvA | hvc | hvd | hvB
        · rw [hvp]; exact ⟨q, hm3_1, Or.inr (hG_sub (SimpleGraph.Adj.symm ((hadj_p_iff G T hG q).mpr rfl)))⟩
        · rw [hvq]; exact ⟨q, hm3_1, Or.inl rfl⟩
        · exact ⟨c, hm3_2, Or.inr (hG_sub ((hadj_c_iff G T hG v).mpr hvA))⟩
        · rw [hvc]; exact ⟨c, hm3_2, Or.inl rfl⟩
        · rw [hvd]; exact ⟨q, hm3_1, Or.inr hqd'⟩
        · by_cases h : b_ref = v
          · exact ⟨b_ref, hm3_3, Or.inl h⟩
          · exact ⟨b_ref, hm3_3, Or.inr (hG_sub ((hadj_BB G T hG hb_refB hvB).mpr h))⟩
      have hcase_q_A : ∀ a ∈ A, (G ⊔ SimpleGraph.edge x y).Adj q a →
          minD (G ⊔ SimpleGraph.edge x y) Finset.univ 3 := by
        intro a haA hqa
        obtain ⟨a', ha'A, ha'a⟩ := hex_other_in_A haA
        obtain ⟨b, hbB, heb⟩ := hex_b_pair haA ha'A ha'a.symm
        refine hdom3_of_triple q a' b fun v => ?_
        rcases hpart v with hvp | hvq | hvA | hvc | hvd | hvB
        · rw [hvp]; exact ⟨q, hm3_1, Or.inr (hG_sub (SimpleGraph.Adj.symm ((hadj_p_iff G T hG q).mpr rfl)))⟩
        · rw [hvq]; exact ⟨q, hm3_1, Or.inl rfl⟩
        · by_cases h1 : v = a
          · exact ⟨q, hm3_1, Or.inr (h1 ▸ hqa)⟩
          · by_cases h2 : v = a'
            · exact ⟨a', hm3_2, Or.inl h2.symm⟩
            · refine ⟨b, hm3_3, Or.inr (hG_sub (SimpleGraph.Adj.symm ((hadj_AB G T hG hvA hbB).mpr ?_)))⟩
              rw [heb]
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨h1, h2⟩
        · rw [hvc]; exact ⟨a', hm3_2, Or.inr (hG_sub (SimpleGraph.Adj.symm ((hadj_c_iff G T hG a').mpr ha'A)))⟩
        · rw [hvd]; exact ⟨a', hm3_2, Or.inr (hG_sub (SimpleGraph.Adj.symm ((hadj_d_iff G T hG a').mpr ha'A)))⟩
        · by_cases h : b = v
          · exact ⟨b, hm3_3, Or.inl h⟩
          · exact ⟨b, hm3_3, Or.inr (hG_sub ((hadj_BB G T hG hbB hvB).mpr h))⟩
      have hcase_q_T : ∀ b ∈ T, (G ⊔ SimpleGraph.edge x y).Adj q b →
          minD (G ⊔ SimpleGraph.edge x y) Finset.univ 3 := by
        intro b hbT hqb'
        obtain ⟨_, hpriv⟩ := hconj4.mp hmin
        obtain ⟨i, hib, huniq⟩ := hpriv b hbT
        have hiA : i ∈ A := (he b (hTB hbT)).1 hib
        refine hdom3_of_triple q i c fun v => ?_
        rcases hpart v with hvp | hvq | hvA | hvc | hvd | hvB
        · rw [hvp]; exact ⟨q, hm3_1, Or.inr (hG_sub (SimpleGraph.Adj.symm ((hadj_p_iff G T hG q).mpr rfl)))⟩
        · rw [hvq]; exact ⟨q, hm3_1, Or.inl rfl⟩
        · exact ⟨c, hm3_3, Or.inr (hG_sub ((hadj_c_iff G T hG v).mpr hvA))⟩
        · rw [hvc]; exact ⟨c, hm3_3, Or.inl rfl⟩
        · rw [hvd]; exact ⟨i, hm3_2, Or.inr (hG_sub (SimpleGraph.Adj.symm ((hadj_d_iff G T hG i).mpr hiA)))⟩
        · by_cases hvb : v = b
          · exact ⟨q, hm3_1, Or.inr (hvb ▸ hqb')⟩
          · by_cases hvT : v ∈ T
            · have hin : i ∉ e v := fun hiv => hvb (huniq v hvT hiv)
              exact ⟨i, hm3_2, Or.inr (hG_sub ((hadj_AB G T hG hiA hvB).mpr hin))⟩
            · exact ⟨q, hm3_1, Or.inr (hG_sub ((hadj_q_iff G T hG v).mpr
                (Or.inr (Finset.mem_sdiff.mpr ⟨hvB, hvT⟩))))⟩
      have hcase_c_d : (G ⊔ SimpleGraph.edge x y).Adj c d →
          minD (G ⊔ SimpleGraph.edge x y) Finset.univ 3 := by
        intro hcd'
        refine hdom3_of_triple q c b_ref fun v => ?_
        rcases hpart v with hvp | hvq | hvA | hvc | hvd | hvB
        · rw [hvp]; exact ⟨q, hm3_1, Or.inr (hG_sub (SimpleGraph.Adj.symm ((hadj_p_iff G T hG q).mpr rfl)))⟩
        · rw [hvq]; exact ⟨q, hm3_1, Or.inl rfl⟩
        · exact ⟨c, hm3_2, Or.inr (hG_sub ((hadj_c_iff G T hG v).mpr hvA))⟩
        · rw [hvc]; exact ⟨c, hm3_2, Or.inl rfl⟩
        · rw [hvd]; exact ⟨c, hm3_2, Or.inr hcd'⟩
        · by_cases h : b_ref = v
          · exact ⟨b_ref, hm3_3, Or.inl h⟩
          · exact ⟨b_ref, hm3_3, Or.inr (hG_sub ((hadj_BB G T hG hb_refB hvB).mpr h))⟩
      have hcase_c_B : ∀ b ∈ B, (G ⊔ SimpleGraph.edge x y).Adj b c →
          minD (G ⊔ SimpleGraph.edge x y) Finset.univ 3 := by
        intro b hbB hbc
        refine hdom3_of_triple q d b fun v => ?_
        rcases hpart v with hvp | hvq | hvA | hvc | hvd | hvB
        · rw [hvp]; exact ⟨q, hm3_1, Or.inr (hG_sub (SimpleGraph.Adj.symm ((hadj_p_iff G T hG q).mpr rfl)))⟩
        · rw [hvq]; exact ⟨q, hm3_1, Or.inl rfl⟩
        · exact ⟨d, hm3_2, Or.inr (hG_sub ((hadj_d_iff G T hG v).mpr hvA))⟩
        · rw [hvc]; exact ⟨b, hm3_3, Or.inr hbc⟩
        · rw [hvd]; exact ⟨d, hm3_2, Or.inl rfl⟩
        · by_cases h : b = v
          · exact ⟨b, hm3_3, Or.inl h⟩
          · exact ⟨b, hm3_3, Or.inr (hG_sub ((hadj_BB G T hG hbB hvB).mpr h))⟩
      have hcase_d_B : ∀ b ∈ B, (G ⊔ SimpleGraph.edge x y).Adj b d →
          minD (G ⊔ SimpleGraph.edge x y) Finset.univ 3 := by
        intro b hbB hbd
        refine hdom3_of_triple q c b fun v => ?_
        rcases hpart v with hvp | hvq | hvA | hvc | hvd | hvB
        · rw [hvp]; exact ⟨q, hm3_1, Or.inr (hG_sub (SimpleGraph.Adj.symm ((hadj_p_iff G T hG q).mpr rfl)))⟩
        · rw [hvq]; exact ⟨q, hm3_1, Or.inl rfl⟩
        · exact ⟨c, hm3_2, Or.inr (hG_sub ((hadj_c_iff G T hG v).mpr hvA))⟩
        · rw [hvc]; exact ⟨c, hm3_2, Or.inl rfl⟩
        · rw [hvd]; exact ⟨b, hm3_3, Or.inr hbd⟩
        · by_cases h : b = v
          · exact ⟨b, hm3_3, Or.inl h⟩
          · exact ⟨b, hm3_3, Or.inr (hG_sub ((hadj_BB G T hG hbB hvB).mpr h))⟩
      have hcase_A_A : ∀ u w, u ∈ A → w ∈ A → u ≠ w → (G ⊔ SimpleGraph.edge x y).Adj u w →
          minD (G ⊔ SimpleGraph.edge x y) Finset.univ 3 := by
        intro u w huA hwA huw huw_adj
        obtain ⟨b, hbB, heb⟩ := hex_b_pair huA hwA huw
        refine hdom3_of_triple q u b fun v => ?_
        rcases hpart v with hvp | hvq | hvA | hvc | hvd | hvB
        · rw [hvp]; exact ⟨q, hm3_1, Or.inr (hG_sub (SimpleGraph.Adj.symm ((hadj_p_iff G T hG q).mpr rfl)))⟩
        · rw [hvq]; exact ⟨q, hm3_1, Or.inl rfl⟩
        · by_cases h1 : v = u
          · exact ⟨u, hm3_2, Or.inl h1.symm⟩
          · by_cases h2 : v = w
            · exact ⟨u, hm3_2, Or.inr (h2 ▸ huw_adj)⟩
            · refine ⟨b, hm3_3, Or.inr (hG_sub (SimpleGraph.Adj.symm ((hadj_AB G T hG hvA hbB).mpr ?_)))⟩
              rw [heb]
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨h1, h2⟩
        · rw [hvc]; exact ⟨u, hm3_2, Or.inr (hG_sub (SimpleGraph.Adj.symm ((hadj_c_iff G T hG u).mpr huA)))⟩
        · rw [hvd]; exact ⟨u, hm3_2, Or.inr (hG_sub (SimpleGraph.Adj.symm ((hadj_d_iff G T hG u).mpr huA)))⟩
        · by_cases h : b = v
          · exact ⟨b, hm3_3, Or.inl h⟩
          · exact ⟨b, hm3_3, Or.inr (hG_sub ((hadj_BB G T hG hbB hvB).mpr h))⟩
      have hcase_A_B : ∀ a ∈ A, ∀ b ∈ B, a ∈ e b → (G ⊔ SimpleGraph.edge x y).Adj b a →
          minD (G ⊔ SimpleGraph.edge x y) Finset.univ 3 := by
        intro a haA b hbB hab hba
        obtain ⟨z, hzeb, hza⟩ := hex_other_in_eb hbB a
        have hzA : z ∈ A := (he b hbB).1 hzeb
        have heb_eq : e b = {a, z} :=
          (Finset.eq_of_subset_of_card_le
            (Finset.insert_subset_iff.mpr ⟨hab, Finset.singleton_subset_iff.mpr hzeb⟩)
            (by rw [Finset.card_pair hza.symm, (he b hbB).2])).symm
        refine hdom3_of_triple q z b fun v => ?_
        rcases hpart v with hvp | hvq | hvA | hvc | hvd | hvB
        · rw [hvp]; exact ⟨q, hm3_1, Or.inr (hG_sub (SimpleGraph.Adj.symm ((hadj_p_iff G T hG q).mpr rfl)))⟩
        · rw [hvq]; exact ⟨q, hm3_1, Or.inl rfl⟩
        · by_cases h1 : v = z
          · exact ⟨z, hm3_2, Or.inl h1.symm⟩
          · by_cases h2 : v = a
            · exact ⟨b, hm3_3, Or.inr (h2 ▸ hba)⟩
            · refine ⟨b, hm3_3, Or.inr (hG_sub (SimpleGraph.Adj.symm ((hadj_AB G T hG hvA hbB).mpr ?_)))⟩
              rw [heb_eq]
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨h2, h1⟩
        · rw [hvc]; exact ⟨z, hm3_2, Or.inr (hG_sub (SimpleGraph.Adj.symm ((hadj_c_iff G T hG z).mpr hzA)))⟩
        · rw [hvd]; exact ⟨z, hm3_2, Or.inr (hG_sub (SimpleGraph.Adj.symm ((hadj_d_iff G T hG z).mpr hzA)))⟩
        · by_cases h : b = v
          · exact ⟨b, hm3_3, Or.inl h⟩
          · exact ⟨b, hm3_3, Or.inr (hG_sub ((hadj_BB G T hG hbB hvB).mpr h))⟩
      rcases hpart x with rfl | rfl | hxA | rfl | rfl | hxB <;>
      rcases hpart y with rfl | rfl | hyA | rfl | rfl | hyB
      · exact False.elim (hxy rfl)
      · exact False.elim (hnotadj ((hadj_p_iff G T hG _).mpr rfl))
      · exact hcase_p_A y hyA h_yx
      · exact hcase_p_c h_yx
      · exact hcase_p_d h_yx
      · exact hcase_p_B y hyB h_yx
      · exact False.elim (hnotadj (SimpleGraph.Adj.symm ((hadj_p_iff G T hG _).mpr rfl)))
      · exact False.elim (hxy rfl)
      · exact hcase_q_A y hyA h_xy
      · exact hcase_q_c h_xy
      · exact hcase_q_d h_xy
      · by_cases hyT : y ∈ T
        · exact hcase_q_T y hyT h_xy
        · exact False.elim (hnotadj ((hadj_q_iff G T hG y).mpr (Or.inr (Finset.mem_sdiff.mpr ⟨hyB, hyT⟩))))
      · exact hcase_p_A x hxA h_xy
      · exact hcase_q_A x hxA h_yx
      · exact hcase_A_A x y hxA hyA hxy h_xy
      · exact False.elim (hnotadj (SimpleGraph.Adj.symm ((hadj_c_iff G T hG x).mpr hxA)))
      · exact False.elim (hnotadj (SimpleGraph.Adj.symm ((hadj_d_iff G T hG x).mpr hxA)))
      · have hxy_mem : x ∈ e y := by
          by_contra hnot
          exact hnotadj ((hadj_AB G T hG hxA hyB).mpr hnot)
        exact hcase_A_B x hxA y hyB hxy_mem h_yx
      · exact hcase_p_c h_xy
      · exact hcase_q_c h_yx
      · exact False.elim (hnotadj ((hadj_c_iff G T hG y).mpr hyA))
      · exact False.elim (hxy rfl)
      · exact hcase_c_d h_xy
      · exact hcase_c_B y hyB h_yx
      · exact hcase_p_d h_xy
      · exact hcase_q_d h_yx
      · exact False.elim (hnotadj ((hadj_d_iff G T hG y).mpr hyA))
      · exact hcase_c_d h_yx
      · exact False.elim (hxy rfl)
      · exact hcase_d_B y hyB h_yx
      · exact hcase_p_B x hxB h_xy
      · by_cases hxT : x ∈ T
        · exact hcase_q_T x hxT h_yx
        · exact False.elim (hnotadj (SimpleGraph.Adj.symm ((hadj_q_iff G T hG x).mpr (Or.inr (Finset.mem_sdiff.mpr ⟨hxB, hxT⟩)))))
      · have hyx_mem : y ∈ e x := by
          by_contra hnot
          exact hnotadj (SimpleGraph.Adj.symm ((hadj_AB G T hG hyA hxB).mpr hnot))
        exact hcase_A_B y hyA x hxB hyx_mem h_xy
      · exact hcase_c_B x hxB h_xy
      · exact hcase_d_B x hxB h_xy
      · exact False.elim (hnotadj ((hadj_BB G T hG hxB hyB).mpr hxy))
  have hconj5 : minimal → G.Connected ∧ IsGreatest {k : ℕ | ∃ P, pack P ∧ P.card = k} 2 := by
    intro hmin
    constructor
    · rw [SimpleGraph.connected_iff_exists_forall_reachable]
      obtain ⟨b0, hb0BT, _⟩ := hex_b0_of_min hmin
      have hb0B : b0 ∈ B := (Finset.mem_sdiff.mp hb0BT).1
      have hqb0 : G.Reachable q b0 :=
        ((hadj_q_iff G T hG b0).mpr (Or.inr hb0BT)).reachable
      obtain ⟨a0, ha0A, ha0n⟩ := hex_outside_eb hb0B
      have hb0a0 : G.Reachable b0 a0 :=
        (SimpleGraph.Adj.symm ((hadj_AB G T hG ha0A hb0B).mpr ha0n)).reachable
      have hqa0 : G.Reachable q a0 := hqb0.trans hb0a0
      have hqc_r : G.Reachable q c :=
        hqa0.trans (SimpleGraph.Adj.symm ((hadj_c_iff G T hG a0).mpr ha0A)).reachable
      have hqd_r : G.Reachable q d :=
        hqa0.trans (SimpleGraph.Adj.symm ((hadj_d_iff G T hG a0).mpr ha0A)).reachable
      refine ⟨q, fun w => ?_⟩
      rcases hpart w with rfl | rfl | hwA | rfl | rfl | hwB
      · exact (SimpleGraph.Adj.symm ((hadj_p_iff G T hG q).mpr rfl)).reachable
      · exact SimpleGraph.Reachable.refl _
      · exact hqc_r.trans ((hadj_c_iff G T hG w).mpr hwA).reachable
      · exact hqc_r
      · exact hqd_r
      · by_cases h : b0 = w
        · exact h ▸ hqb0
        · exact hqb0.trans ((hadj_BB G T hG hb0B hwB).mpr h).reachable
    · constructor
      · refine ⟨{p, c}, ?_, Finset.card_pair hpc⟩
        intro u hu v hv huv x hux hvx
        have hu_pc : u = p ∨ u = c := by simpa using hu
        have hv_pc : v = p ∨ v = c := by simpa using hv
        have hp_closed : ∀ z, (p = z ∨ G.Adj p z) → z = p ∨ z = q := by
          intro z hz
          rcases hz with rfl | hadj
          · exact Or.inl rfl
          · exact Or.inr ((hadj_p_iff G T hG z).mp hadj)
        have hc_closed : ∀ z, (c = z ∨ G.Adj c z) → z = c ∨ z ∈ A := by
          intro z hz
          rcases hz with rfl | hadj
          · exact Or.inl rfl
          · exact Or.inr ((hadj_c_iff G T hG z).mp hadj)
        rcases hu_pc with rfl | rfl <;> rcases hv_pc with rfl | rfl
        · exact huv rfl
        · rcases hp_closed x hux with rfl | rfl <;> rcases hc_closed x hvx with h1 | h2
          · exact hpc h1
          · exact hpA h2
          · exact hqc h1
          · exact hqA h2
        · rcases hc_closed x hux with h1 | h2 <;> rcases hp_closed x hvx with rfl | rfl
          · exact hpc h1
          · exact hqc h1
          · exact hpA h2
          · exact hqA h2
        · exact huv rfl
      · rintro k ⟨P, hP, rfl⟩
        have hblock_common : ∀ u ∈ block, ∀ v ∈ block,
            ∃ w, (u = w ∨ G.Adj u w) ∧ (v = w ∨ G.Adj v w) := by
          intro u hu v hv
          rcases (hmem_block u).mp hu with huA | rfl | rfl | huB <;>
          rcases (hmem_block v).mp hv with hvA | rfl | rfl | hvB
          · exact ⟨c, Or.inr (SimpleGraph.Adj.symm ((hadj_c_iff G T hG u).mpr huA)),
              Or.inr (SimpleGraph.Adj.symm ((hadj_c_iff G T hG v).mpr hvA))⟩
          · exact ⟨_, Or.inr (SimpleGraph.Adj.symm ((hadj_c_iff G T hG u).mpr huA)), Or.inl rfl⟩
          · exact ⟨_, Or.inr (SimpleGraph.Adj.symm ((hadj_d_iff G T hG u).mpr huA)), Or.inl rfl⟩
          · obtain ⟨b', hb'B, hun⟩ := hex_two_in_A_erase huA
            refine ⟨b', Or.inr ((hadj_AB G T hG huA hb'B).mpr hun), ?_⟩
            by_cases h : v = b'
            · exact Or.inl h
            · exact Or.inr ((hadj_BB G T hG hvB hb'B).mpr h)
          · exact ⟨_, Or.inl rfl, Or.inr (SimpleGraph.Adj.symm ((hadj_c_iff G T hG v).mpr hvA))⟩
          · exact ⟨_, Or.inl rfl, Or.inl rfl⟩
          · exact ⟨a1, Or.inr ((hadj_c_iff G T hG a1).mpr ha1A),
              Or.inr ((hadj_d_iff G T hG a1).mpr ha1A)⟩
          · obtain ⟨a, haA, han⟩ := hex_outside_eb hvB
            exact ⟨a, Or.inr ((hadj_c_iff G T hG a).mpr haA),
              Or.inr (SimpleGraph.Adj.symm ((hadj_AB G T hG haA hvB).mpr han))⟩
          · exact ⟨_, Or.inl rfl, Or.inr (SimpleGraph.Adj.symm ((hadj_d_iff G T hG v).mpr hvA))⟩
          · exact ⟨a1, Or.inr ((hadj_d_iff G T hG a1).mpr ha1A),
              Or.inr ((hadj_c_iff G T hG a1).mpr ha1A)⟩
          · exact ⟨_, Or.inl rfl, Or.inl rfl⟩
          · obtain ⟨a, haA, han⟩ := hex_outside_eb hvB
            exact ⟨a, Or.inr ((hadj_d_iff G T hG a).mpr haA),
              Or.inr (SimpleGraph.Adj.symm ((hadj_AB G T hG haA hvB).mpr han))⟩
          · obtain ⟨b', hb'B, hvn⟩ := hex_two_in_A_erase hvA
            refine ⟨b', ?_, Or.inr ((hadj_AB G T hG hvA hb'B).mpr hvn)⟩
            by_cases h : u = b'
            · exact Or.inl h
            · exact Or.inr ((hadj_BB G T hG huB hb'B).mpr h)
          · obtain ⟨a, haA, han⟩ := hex_outside_eb huB
            exact ⟨a, Or.inr (SimpleGraph.Adj.symm ((hadj_AB G T hG haA huB).mpr han)),
              Or.inr ((hadj_c_iff G T hG a).mpr haA)⟩
          · obtain ⟨a, haA, han⟩ := hex_outside_eb huB
            exact ⟨a, Or.inr (SimpleGraph.Adj.symm ((hadj_AB G T hG haA huB).mpr han)),
              Or.inr ((hadj_d_iff G T hG a).mpr haA)⟩
          · by_cases h : u = v
            · exact ⟨v, Or.inl h, Or.inl rfl⟩
            · exact ⟨v, Or.inr ((hadj_BB G T hG huB hvB).mpr h), Or.inl rfl⟩
        let P1 : Finset V := P.filter (fun x => x = p ∨ x = q)
        let P2 : Finset V := P.filter (fun x => x ∈ block)
        have hPsub : P ⊆ P1 ∪ P2 := by
          intro x hx
          rcases hvert x with rfl | rfl | hxb
          · exact Finset.mem_union_left P2 (Finset.mem_filter.mpr ⟨hx, Or.inl rfl⟩)
          · exact Finset.mem_union_left P2 (Finset.mem_filter.mpr ⟨hx, Or.inr rfl⟩)
          · exact Finset.mem_union_right P1 (Finset.mem_filter.mpr ⟨hx, hxb⟩)
        have hP1 : P1.card ≤ 1 := by
          refine Finset.card_le_one.mpr ?_
          intro u hu v hv
          by_contra huv
          have huP : u ∈ P := (Finset.mem_filter.mp hu).1
          have hvP : v ∈ P := (Finset.mem_filter.mp hv).1
          have hup : u = q ∨ G.Adj u q := by
            rcases (Finset.mem_filter.mp hu).2 with rfl | rfl
            · exact Or.inr ((hadj_p_iff G T hG q).mpr rfl)
            · exact Or.inl rfl
          have hvp : v = q ∨ G.Adj v q := by
            rcases (Finset.mem_filter.mp hv).2 with rfl | rfl
            · exact Or.inr ((hadj_p_iff G T hG q).mpr rfl)
            · exact Or.inl rfl
          exact hP u huP v hvP huv q hup hvp
        have hP2 : P2.card ≤ 1 := by
          refine Finset.card_le_one.mpr ?_
          intro u hu v hv
          by_contra huv
          have huP : u ∈ P := (Finset.mem_filter.mp hu).1
          have hvP : v ∈ P := (Finset.mem_filter.mp hv).1
          obtain ⟨w, huw, hvw⟩ := hblock_common u (Finset.mem_filter.mp hu).2 v (Finset.mem_filter.mp hv).2
          exact hP u huP v hvP huv w huw hvw
        have hle1 : P.card ≤ (P1 ∪ P2).card := Finset.card_le_card hPsub
        have hle2 : (P1 ∪ P2).card ≤ P1.card + P2.card := Finset.card_union_le P1 P2
        omega
  exact ⟨hconj1, hconj2, hconj3, hconj4, hconj5⟩
