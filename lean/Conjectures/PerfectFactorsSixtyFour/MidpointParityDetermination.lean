import Mathlib

theorem Conjectures.PerfectFactorsSixtyFour.MidpointParityDetermination : (by
    classical
    exact ∀ (I V : Type) [Fintype I] [Fintype V] (E : I → Bool → Finset V),
      let U := fun i : I => E i false ∪ E i true
      let d := fun (x : I → Bool) (v : V) =>
        (Finset.univ.filter (fun i : I => v ∈ E i (x i))).card
      Fintype.card I = 58 → Fintype.card V = 59 →
      (∀ (i : I) (b : Bool), (E i b).card = 2) →
      (∀ i : I, Disjoint (E i false) (E i true)) →
      (∀ W : Finset V, W.Nonempty → (∃ v : V, v ∉ W) →
        ∃ i : I, (∃ v ∈ U i, v ∈ W) ∧ (∃ v ∈ U i, v ∉ W)) →
        ∃ T : Finset I, T.card ≤ 38 ∧
          ∀ x y : I → Bool,
            (∀ v : V, d x v % 2 = d y v % 2) →
            (∀ i ∈ T, x i = y i) → x = y) := by
  classical
  intro I V _ _ E U d hI hV hcard hdisj hconn
  have hstep : ∀ k : ℕ, k ≤ 20 →
      ∃ (W : Finset V) (S : Finset I),
        W.Nonempty ∧ W.card ≤ 1 + 3 * k ∧ S.card = k ∧
        (∀ j ∈ S, U j ⊆ W) ∧
        (∀ x y : I → Bool, (∀ v : V, d x v % 2 = d y v % 2) →
          (∀ j : I, j ∉ S → x j = y j) → x = y) := by
    intro k
    induction k with
    | zero =>
      intro _
      have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
      obtain ⟨v₀⟩ := hne
      refine ⟨{v₀}, ∅, Finset.singleton_nonempty v₀, by simp, by simp, by simp, ?_⟩
      intro x y _ hxy
      funext j
      exact hxy j (by simp)
    | succ k ih =>
      intro hk
      obtain ⟨W, S, hWne, hWcard, hScard, hSW, huniq⟩ := ih (by omega)
      have hWlt : W.card < Fintype.card V := by omega
      have hex : ∃ v : V, v ∉ W := by
        by_contra hall
        push_neg at hall
        have : W = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
        rw [this, Finset.card_univ] at hWlt
        omega
      obtain ⟨i, ⟨u, huU, huW⟩, ⟨w, hwU, hwW⟩⟩ := hconn W hWne hex
      have hiS : i ∉ S := by
        intro hi
        exact hwW (hSW i hi hwU)
      refine ⟨W ∪ U i, insert i S, hWne.mono Finset.subset_union_left, ?_, ?_, ?_, ?_⟩
      · have hUcard : (U i).card = 4 := by
          dsimp [U]
          rw [Finset.card_union_of_disjoint (hdisj i), hcard i false, hcard i true]
        have hsub : U i \ W ⊆ (U i).erase u := by
          intro v hv
          rw [Finset.mem_sdiff] at hv
          rw [Finset.mem_erase]
          exact ⟨fun h => hv.2 (h ▸ huW), hv.1⟩
        have hsdiff : (U i \ W).card ≤ 3 := by
          have h1 := Finset.card_le_card hsub
          have h2 : ((U i).erase u).card = 3 := by
            rw [Finset.card_erase_of_mem huU, hUcard]
          omega
        have hunion : (W ∪ U i).card = W.card + (U i \ W).card := by
          rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff,
            Finset.union_sdiff_self_eq_union]
        omega
      · rw [Finset.card_insert_of_notMem hiS, hScard]
      · intro j hj
        rw [Finset.mem_insert] at hj
        rcases hj with rfl | hj
        · exact Finset.subset_union_right
        · exact (hSW j hj).trans Finset.subset_union_left
      · intro x y hdeg hxy
        apply huniq x y hdeg
        intro j hjS
        by_cases hji : j = i
        · subst hji
          by_contra hne
          have hother : ∀ a : I, a ≠ j → (w ∈ E a (x a) ↔ w ∈ E a (y a)) := by
            intro a haj
            by_cases haS : a ∈ S
            · have hwUa : w ∉ U a := fun hw => hwW (hSW a haS hw)
              have h1 : w ∉ E a (x a) := by
                cases x a <;> intro hmem <;> exact hwUa (by dsimp [U]; simp [hmem])
              have h2 : w ∉ E a (y a) := by
                cases y a <;> intro hmem <;> exact hwUa (by dsimp [U]; simp [hmem])
              exact ⟨fun h => (h1 h).elim, fun h => (h2 h).elim⟩
            · have ha_not : a ∉ insert j S := by
                rw [Finset.mem_insert]
                push_neg
                exact ⟨haj, haS⟩
              rw [hxy a ha_not]
          have hfx_ne : ¬ (w ∈ E j (x j) ↔ w ∈ E j (y j)) := by
            have hmem : w ∈ E j false ∨ w ∈ E j true := Finset.mem_union.mp hwU
            have hnd : ¬ (w ∈ E j false ∧ w ∈ E j true) := by
              rintro ⟨hf, ht⟩
              exact Finset.disjoint_left.mp (hdisj j) hf ht
            cases hx : x j <;> cases hy : y j
            · exact (hne (by rw [hx, hy])).elim
            · intro hiff; rcases hmem with hf | ht
              · exact hnd ⟨hf, hiff.mp hf⟩
              · exact hnd ⟨hiff.mpr ht, ht⟩
            · intro hiff; rcases hmem with hf | ht
              · exact hnd ⟨hf, hiff.mpr hf⟩
              · exact hnd ⟨hiff.mp ht, ht⟩
            · exact (hne (by rw [hx, hy])).elim
          let Ax := Finset.univ.filter (fun a : I => w ∈ E a (x a))
          let Ay := Finset.univ.filter (fun a : I => w ∈ E a (y a))
          have herase : Ax.erase j = Ay.erase j := by
            ext a
            simp only [Ax, Ay, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨haj, h⟩; exact ⟨haj, (hother a haj).mp h⟩
            · rintro ⟨haj, h⟩; exact ⟨haj, (hother a haj).mpr h⟩
          have hcard_x : Ax.card = (Ax.erase j).card + if w ∈ E j (x j) then 1 else 0 := by
            by_cases h : w ∈ E j (x j)
            · have hjA : j ∈ Ax := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
              rw [if_pos h, Finset.card_erase_add_one hjA]
            · have hjA : j ∉ Ax := by simp [Ax, h]
              rw [if_neg h, Finset.erase_eq_of_notMem hjA, add_zero]
          have hcard_y : Ay.card = (Ay.erase j).card + if w ∈ E j (y j) then 1 else 0 := by
            by_cases h : w ∈ E j (y j)
            · have hjA : j ∈ Ay := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
              rw [if_pos h, Finset.card_erase_add_one hjA]
            · have hjA : j ∉ Ay := by simp [Ay, h]
              rw [if_neg h, Finset.erase_eq_of_notMem hjA, add_zero]
          have hdw := hdeg w
          change Ax.card % 2 = Ay.card % 2 at hdw
          rw [hcard_x, hcard_y, herase] at hdw
          by_cases hx : w ∈ E j (x j) <;> by_cases hy : w ∈ E j (y j)
          · exact hfx_ne ⟨fun _ => hy, fun _ => hx⟩
          · rw [if_pos hx, if_neg hy] at hdw; omega
          · rw [if_neg hx, if_pos hy] at hdw; omega
          · exact hfx_ne ⟨fun h => (hx h).elim, fun h => (hy h).elim⟩
        · exact hxy j (by rw [Finset.mem_insert]; push_neg; exact ⟨hji, hjS⟩)
  obtain ⟨W, S, _, _, hScard, _, huniq⟩ := hstep 20 (le_refl 20)
  refine ⟨Finset.univ \ S, ?_, ?_⟩
  · rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, hI, hScard]
  · intro x y hdeg hxy
    apply huniq x y hdeg
    intro j hjS
    exact hxy j (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjS⟩)
