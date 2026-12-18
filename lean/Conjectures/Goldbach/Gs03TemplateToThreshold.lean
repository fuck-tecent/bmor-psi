import Mathlib

theorem Conjectures.Goldbach.Gs03TemplateToThreshold : (by
  classical
  exact
    ∀ n : ℕ, 262144 ≤ n → Even n →
      let k := Nat.log 2 n
      let d := k/2
      let C := (Finset.range (n/2)).filter (fun p => Nat.Prime p ∧ Nat.Prime (n-p))
      let I := Finset.range d
      let J := fun A B : Finset ℕ => ∃ i ∈ I, ∃ s ∈ ({1,d-1} : Finset ℕ),
        let j := (i+s) % d
        let z := (j+s) % d
        i ∈ A ∧ j ∈ A ∧ z ∉ A ∧ B = insert z ((A.erase i).erase j)
      let R := fun a : ℕ => fun i : ℕ => (i+a) % d
      let U : Finset ℕ := {0,if d=9 ∨ Even d then 4 else 2}
      let V : Finset ℕ := if Even d then {0,4,6,8} else {0,2,5,7}
      let S := I.image (fun a => I \ U.image (R a)) ∪ I.image (fun a => I \ V.image (R a))
      let A := fun p : ℕ => I.filter (fun i => Nat.testBit (p/2) i)
      let F := fun A : Finset ℕ => I.filter (fun i => Relation.ReflTransGen J A ({i} : Finset ℕ))
      let G := C.filter (fun p => A p ∈ S ∧ d ≤ 2*(A p).card ∧ 3 ≤ (F (A p)).card)
      3 ≤ (F (I \ U)).card → 3 ≤ (F (I \ V)).card →
      k ≤ (C.filter (fun p => A p ∈ S)).card → k ≤ G.card) := by
  classical
  intro n hn _ k d C I J R U V S A F G hu hv hc
  have hk : 18 ≤ k := Nat.le_log_of_pow_le (by norm_num : 1 < 2) (by norm_num; exact hn)
  have hd : 9 ≤ d := by unfold d; omega
  have hp : 0 < d := by omega
  have rot (T : Finset ℕ) (ht : T ⊆ I) (hs : T.card ≤ 4)
      (hf : 3 ≤ (F (I \ T)).card) (a : ℕ) :
      d ≤ 2 * (I \ T.image (R a)).card ∧ 3 ≤ (F (I \ T.image (R a))).card := by
    constructor
    · have h : I.card ≤ (I \ T.image (R a)).card + (T.image (R a)).card :=
        Finset.card_le_card_sdiff_add_card
      have h' : (T.image (R a)).card ≤ T.card := Finset.card_image_le
      rw [show I.card = d from Finset.card_range d] at h
      omega
    let f := fun x : ℕ => if x < d then (x+a) % d else x
    have low {x : ℕ} (hx : x < d) : f x = (x+a) % d := if_pos hx
    have maps {x : ℕ} (hx : x < d) : f x < d := by
      rw [low hx]
      exact Nat.mod_lt _ hp
    have inj : Function.Injective f := by
      intro x y h
      by_cases hx : x < d
      · by_cases hy : y < d
        · rw [low hx, low hy] at h
          have e : x % d = y % d := Nat.ModEq.add_right_cancel' a h
          rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at e
        · have := maps hx
          rw [h, show f y = y from if_neg hy] at this
          contradiction
      · rw [show f x = x from if_neg hx] at h
        by_cases hy : y < d
        · exact (hx (h ▸ maps hy)).elim
        · rwa [show f y = y from if_neg hy] at h
    have step (i s : ℕ) (hi : i < d) : f ((i+s) % d) = (f i+s) % d := by
      rw [low (Nat.mod_lt _ hp), low hi, Nat.mod_add_mod, Nat.mod_add_mod,
        Nat.add_right_comm i s a]
    have move : ∀ X Y, J X Y → J (X.image f) (Y.image f) := by
      rintro X Y ⟨i, hi, s, hs', hiX, hjX, hzX, rfl⟩
      have hlt := Finset.mem_range.mp hi
      refine ⟨f i, Finset.mem_range.mpr (maps hlt), s, hs', ?_⟩
      dsimp only
      rw [← step i s hlt, ← step _ s (Nat.mod_lt _ hp)]
      refine ⟨Finset.mem_image_of_mem _ hiX, Finset.mem_image_of_mem _ hjX, ?_, ?_⟩
      · intro he
        obtain ⟨b,hb,eb⟩ := Finset.mem_image.mp he
        exact hzX (inj eb ▸ hb)
      · rw [Finset.image_insert, Finset.image_erase inj, Finset.image_erase inj]
    have eqI : I.image f = I := by
      apply Finset.eq_of_subset_of_card_le
      · intro b hb
        obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hb
        exact Finset.mem_range.mpr (maps (Finset.mem_range.mp hi))
      · exact (Finset.card_image_of_injective I inj).ge
    have eqT : T.image f = T.image (R a) :=
      Finset.image_congr fun _ hx => low (Finset.mem_range.mp (ht hx))
    refine hf.trans ?_
    rw [← Finset.card_image_of_injective (F (I \ T)) inj]
    apply Finset.card_le_card
    intro b hb
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨hi,hr⟩ := Finset.mem_filter.mp hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (maps (Finset.mem_range.mp hi)), ?_⟩
    have hh : Relation.ReflTransGen J ((I \ T).image f) (({i} : Finset ℕ).image f) :=
      Relation.ReflTransGen.lift (r := J) (p := J) (fun X => X.image f) move _ _ hr
    rwa [Finset.image_sdiff _ _ inj, eqI, eqT, Finset.image_singleton] at hh
  refine hc.trans (Finset.card_le_card ?_)
  intro p h
  obtain ⟨hpC,hS⟩ := Finset.mem_filter.mp h
  refine Finset.mem_filter.mpr ⟨hpC,hS,?_⟩
  rcases Finset.mem_union.mp hS with h | h
  · obtain ⟨a,_,ha⟩ := Finset.mem_image.mp h
    rw [← ha]
    apply rot U _ _ hu
    · intro x hx
      simp [U] at hx
      apply Finset.mem_range.mpr
      split_ifs at hx <;> omega
    · exact Finset.card_le_two.trans (by norm_num)
  · obtain ⟨a,_,ha⟩ := Finset.mem_image.mp h
    rw [← ha]
    apply rot V _ _ hv
    · intro x hx
      apply Finset.mem_range.mpr
      unfold V at hx
      split at hx <;> simp at hx <;> omega
    · unfold V
      split <;> exact Finset.card_le_four
