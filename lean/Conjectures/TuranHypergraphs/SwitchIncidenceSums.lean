import Mathlib


theorem Conjectures.TuranHypergraphs.SwitchIncidenceSums : (
by
  classical
  exact ∀ (n : ℕ),
    let V : Type := Fin (2*n)
    let Block : Type := Finset V
    let Fam : Type := Finset Block
    let All : Fam := (Finset.univ : Block).powersetCard 3
    let Part : Block → Block → Prop := fun A B => Disjoint A B ∧ A ∪ B = Finset.univ ∧ A.card = n ∧ B.card = n
    let Base : Block → Block → Fam := fun A B => A.powersetCard 3 ∪ B.powersetCard 3
    let Split : Block → Block → Fam → Fam → Prop := fun A B H X => Part A B ∧ H ⊆ Base A B ∧ X ⊆ All \ Base A B
    let Degree : Fam → V → ℕ := fun H a => (H.filter (fun h => a ∈ h)).card
    let Enter : Block → Fam → V → V → Fam := fun A X a b => X.filter (fun x => b ∈ x ∧ x.erase b ⊆ A.erase a)
    (2 ≤ n → ∀ A B H X, Split A B H X → (∑ a ∈ A, ∑ b ∈ B, (Degree H a + Degree H b)) = 3*n*H.card ∧ (∑ a ∈ A, ∑ b ∈ B, ((Enter A X a b).card + (Enter B X b a).card)) = (n-2)*X.card)
  ) := by
  classical
  intro n V Block Fam All Part Base Split Degree Enter _ A B H X hs
  obtain ⟨⟨hd, hu, hA, hB⟩, hH, hX⟩ := hs
  have cf : ∀ (s : Fam) (p : Block → Prop) [DecidablePred p],
      (s.filter p).card = ∑ j ∈ s, if p j then 1 else 0 := by
    intro s p _
    simp
  constructor
  · have ht : ∑ i : V, Degree H i = 3 * H.card := by
      simp only [Degree, cf]
      rw [Finset.sum_comm]
      calc
        _ = ∑ _ ∈ H, 3 := by
          refine Finset.sum_congr rfl ?_
          intro x hx
          rw [Finset.sum_boole, Nat.cast_id]
          have he : (Finset.univ.filter fun i : V => i ∈ x) = x := by ext i; simp
          rw [he]
          rcases Finset.mem_union.mp (hH hx) with ha | hb
          · exact (Finset.mem_powersetCard.mp ha).2
          · exact (Finset.mem_powersetCard.mp hb).2
        _ = 3 * H.card := by simp [Nat.mul_comm]
    rw [← hu, Finset.sum_union hd] at ht
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hA, hB,
      ← Finset.mul_sum, ← Nat.mul_add, ht]
    ring
  · have hx3 : ∀ x ∈ X, x.card = 3 := by
      intro x hx
      exact (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp (hX hx)).1).2
    have calcOne : ∀ U T : Block, Disjoint U T → U ∪ T = Finset.univ → U.card = n →
        (∑ b ∈ T, ∑ a ∈ U, (Enter U X a b).card) =
          ∑ x ∈ X, if (x ∩ T).card = 1 then n-2 else 0 := by
      intro U T hd' hu' hU
      have inner : ∀ b ∈ T, (∑ a ∈ U, (Enter U X a b).card) =
          ∑ x ∈ X, if x ∩ T = {b} then n-2 else 0 := by
        intro b hb
        simp only [Enter, cf]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl ?_
        intro x hx
        rw [Finset.sum_boole, Nat.cast_id]
        by_cases he : x ∩ T = {b}
        · have hbx : b ∈ x :=
            (Finset.mem_inter.mp (show b ∈ x ∩ T by rw [he]; exact Finset.mem_singleton_self _)).1
          have hsub : x.erase b ⊆ U := by
            intro i hi
            obtain ⟨hne, hix⟩ := Finset.mem_erase.mp hi
            have hiu : i ∈ U ∪ T := hu'.symm ▸ Finset.mem_univ i
            rcases Finset.mem_union.mp hiu with hiU | hiT
            · exact hiU
            · exact (hne (Finset.mem_singleton.mp (he ▸ Finset.mem_inter.mpr ⟨hix, hiT⟩))).elim
          have hset : (U.filter fun a => b ∈ x ∧ x.erase b ⊆ U.erase a) = U \ x.erase b := by
            ext i
            rw [Finset.mem_filter, Finset.mem_sdiff]
            constructor
            · rintro ⟨hi, _, hh⟩
              exact ⟨hi, fun him => (Finset.mem_erase.mp (hh him)).1 rfl⟩
            · rintro ⟨hi, hni⟩
              refine ⟨hi, hbx, ?_⟩
              intro j hj
              exact Finset.mem_erase.mpr ⟨fun h => hni (h ▸ hj), hsub hj⟩
          rw [hset, Finset.card_sdiff_of_subset hsub, Finset.card_erase_of_mem hbx, hU, hx3 x hx]
          simp [he]
        · have hempty : (U.filter fun a => b ∈ x ∧ x.erase b ⊆ U.erase a) = ∅ := by
            apply Finset.eq_empty_iff_forall_notMem.mpr
            intro a ha
            obtain ⟨_, hbx, hsub⟩ := Finset.mem_filter.mp ha
            apply he
            ext i
            rw [Finset.mem_inter, Finset.mem_singleton]
            constructor
            · rintro ⟨hix, hiT⟩
              by_contra hne
              exact Finset.disjoint_left.mp hd'
                (Finset.mem_erase.mp (hsub (Finset.mem_erase.mpr ⟨hne, hix⟩))).2 hiT
            · rintro rfl
              exact ⟨hbx, hb⟩
          simp [hempty, he]
      rw [Finset.sum_congr rfl inner, Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro x _
      by_cases hc : (x ∩ T).card = 1
      · obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hc
        have hbT : b ∈ T :=
          (Finset.mem_inter.mp (show b ∈ x ∩ T by rw [hb]; exact Finset.mem_singleton_self _)).2
        rw [Finset.sum_eq_single_of_mem b hbT]
        · simp [hb]
        · intro c _ hn
          have hne : x ∩ T ≠ {c} := by
            intro he
            exact hn (Finset.mem_singleton.mp (show c ∈ ({b} : Block) by
              rw [← hb, he]; exact Finset.mem_singleton_self _))
          simp [hne]
      · simp only [hc, ↓reduceIte]
        apply Finset.sum_eq_zero
        intro c _
        have hne : x ∩ T ≠ {c} := fun e => hc (Finset.card_eq_one.mpr ⟨c, e⟩)
        simp [hne]
    simp only [Finset.sum_add_distrib]
    rw [Finset.sum_comm (s := A) (t := B) (f := fun a b => (Enter A X a b).card),
      calcOne A B hd hu hA, calcOne B A hd.symm (by rw [Finset.union_comm, hu]) hB,
      ← Finset.sum_add_distrib]
    calc
      _ = ∑ _ ∈ X, (n-2) := by
        refine Finset.sum_congr rfl ?_
        intro x hx
        have hnot := (Finset.mem_sdiff.mp (hX hx)).2
        have hsum : (x ∩ A).card + (x ∩ B).card = 3 := by
          rw [← Finset.card_union_of_disjoint
            (show Disjoint (x ∩ A) (x ∩ B) from hd.mono
              Finset.inter_subset_right Finset.inter_subset_right),
            ← Finset.inter_union_distrib_left, hu, Finset.inter_univ, hx3 x hx]
        have hna : (x ∩ A).card ≠ 3 := by
          intro h
          have he := Finset.eq_of_subset_of_card_le
            (show x ∩ A ⊆ x from Finset.inter_subset_left) (by rw [hx3 x hx, h])
          exact hnot (Finset.mem_union_left _ (Finset.mem_powersetCard.mpr
            ⟨Finset.inter_eq_left.mp he, hx3 x hx⟩))
        have hnb : (x ∩ B).card ≠ 3 := by
          intro h
          have he := Finset.eq_of_subset_of_card_le
            (show x ∩ B ⊆ x from Finset.inter_subset_left) (by rw [hx3 x hx, h])
          exact hnot (Finset.mem_union_right _ (Finset.mem_powersetCard.mpr
            ⟨Finset.inter_eq_left.mp he, hx3 x hx⟩))
        split_ifs <;> omega
      _ = _ := by simp [Nat.mul_comm]
