import Mathlib

theorem Conjectures.ListEdgeColouring.PairIncidenceCap : (by
  classical
  exact ∀ (V E : Type) [Fintype E] (ends : E → Sym2 V),
    let SetE : Type := Finset E
    let Lists : Type := E → Finset ℕ
    let Adj : E → E → Prop := fun e f => e ≠ f ∧ ∃ v, v ∈ ends e ∧ v ∈ ends f
    let Exact : SetE → ℕ → Lists → Prop := fun S k L => ∀ e ∈ S, (L e).card = k
    let Pot : SetE → Lists → Finset ℕ := fun S L => S.biUnion L
    let Supp : SetE → Lists → ℕ → SetE := fun S L a => S.filter (fun e => a ∈ L e)
    let Cmp : SetE → Lists → ℕ → ℕ → Prop := fun S L a b => ¬ Supp S L a ⊆ Supp S L b ∧ ¬ Supp S L b ⊆ Supp S L a
    let Shared : SetE → Lists → ℕ → ℕ → SetE := fun S L a b => Supp S L a ∩ Supp S L b
    let Only : SetE → Lists → ℕ → ℕ → SetE := fun S L a b => Supp S L a \ Supp S L b
    let Bridge : SetE → Lists → ℕ → ℕ → Prop := fun S L a b => ∃ m : ℕ, 2 ≤ m ∧ Even m ∧ ∃ f : ℕ → E, Set.InjOn f (Set.Iic m) ∧ f 0 ∈ Only S L a b ∧ f m ∈ Only S L b a ∧ (∀ i, 0 < i → i < m → f i ∈ Shared S L a b) ∧ (∀ i < m, Adj (f i) (f (i+1))) ∧ (∀ i ≤ m, ∀ j ≤ m, i ≠ j → i % 2 = j % 2 → ¬ Adj (f i) (f j))
    let Joint : SetE → Lists → Prop := fun S L => ∀ a ∈ Pot S L, ∀ b ∈ Pot S L, (Shared S L a b).Nonempty
    let BridgeAll : SetE → Lists → Prop := fun S L => ∀ a b, Cmp S L a b → Bridge S L a b
    let ShortLink : SetE → Lists → Prop := fun S L => ∃ a b e g f, e ∈ Only S L a b ∧ f ∈ Only S L b a ∧ g ∈ Shared S L a b ∧ Adj e g ∧ Adj g f ∧ ¬ Adj e f
    let Cross : SetE → Lists → Finset (ℕ × ℕ) := fun S L => ((Pot S L) ×ˢ (Pot S L)).filter (fun z => Cmp S L z.1 z.2)
    let Count : SetE → ℕ → Lists → Prop := fun S k L => (Pot S L).card * ((Pot S L).card-1) + 2*(Cross S L).card ≤ S.card*k*(k-1)
    (∀ S k L, Exact S k L → Joint S L → BridgeAll S L → ¬ ShortLink S L → Count S k L)) := by
  classical
  intro V E _ ends SetE Lists Adj Exact Pot Supp Cmp Shared Only Bridge Joint BridgeAll ShortLink Cross Count
    S k L hExact hJoint hBridge hNoShort
  have hCross_sub : Cross S L ⊆ (Pot S L).offDiag := by
    intro z hz
    obtain ⟨hzP, hzC⟩ := Finset.mem_filter.mp hz
    obtain ⟨hz1, hz2⟩ := Finset.mem_product.mp hzP
    refine Finset.mem_offDiag.mpr ⟨hz1, hz2, ?_⟩
    intro heq
    exact hzC.1 (by rw [heq])
  have hCmp_three : ∀ a b, Cmp S L a b → 3 ≤ (Shared S L a b).card := by
    intro a b hCmp
    obtain ⟨m, hm2, hmEven, f, hInj, hf0, hfm, hfInt, hfAdj, hfPar⟩ := hBridge a b hCmp
    have hm4 : 4 ≤ m := by
      obtain ⟨r, hr⟩ := hmEven
      by_contra hlt
      have hmEq2 : m = 2 := by omega
      subst hmEq2
      exact hNoShort ⟨a, b, f 0, f 1, f 2, hf0, hfm, hfInt 1 (by omega) (by omega),
        hfAdj 0 (by omega), hfAdj 1 (by omega), hfPar 0 (by omega) 2 (by omega) (by omega) (by omega)⟩
    have hsub : ({f 1, f 2, f 3} : Finset E) ⊆ Shared S L a b := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hfInt 1 (by omega) (by omega)
      · exact hfInt 2 (by omega) (by omega)
      · exact hfInt 3 (by omega) (by omega)
    have h12 : f 1 ≠ f 2 := fun h => by
      have := hInj (Set.mem_Iic.mpr (by omega : 1 ≤ m)) (Set.mem_Iic.mpr (by omega : 2 ≤ m)) h
      omega
    have h13 : f 1 ≠ f 3 := fun h => by
      have := hInj (Set.mem_Iic.mpr (by omega : 1 ≤ m)) (Set.mem_Iic.mpr (by omega : 3 ≤ m)) h
      omega
    have h23 : f 2 ≠ f 3 := fun h => by
      have := hInj (Set.mem_Iic.mpr (by omega : 2 ≤ m)) (Set.mem_Iic.mpr (by omega : 3 ≤ m)) h
      omega
    have hcard3 : ({f 1, f 2, f 3} : Finset E).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [h23]
      · simp [h12, h13]
    exact hcard3 ▸ Finset.card_le_card hsub
  have hLower : (Pot S L).card * ((Pot S L).card - 1) + 2 * (Cross S L).card ≤
      ∑ z ∈ (Pot S L).offDiag, (Shared S L z.1 z.2).card := by
    have hterm : ∀ z ∈ (Pot S L).offDiag,
        (1 + if z ∈ Cross S L then 2 else 0) ≤ (Shared S L z.1 z.2).card := by
      intro z hz
      obtain ⟨hz1, hz2, _⟩ := Finset.mem_offDiag.mp hz
      by_cases hC : z ∈ Cross S L
      · rw [if_pos hC]
        exact hCmp_three z.1 z.2 (Finset.mem_filter.mp hC).2
      · rw [if_neg hC, add_zero]
        exact Finset.card_pos.mpr (hJoint z.1 hz1 z.2 hz2)
    calc
      (Pot S L).card * ((Pot S L).card - 1) + 2 * (Cross S L).card
        = (Pot S L).offDiag.card + ∑ z ∈ (Pot S L).offDiag, (if z ∈ Cross S L then 2 else 0) := by
            rw [Finset.offDiag_card, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero,
              smul_eq_mul, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hCross_sub,
              Nat.mul_sub_left_distrib, Nat.mul_one, mul_comm 2]
      _ = ∑ z ∈ (Pot S L).offDiag, (1 + if z ∈ Cross S L then 2 else 0) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
      _ ≤ ∑ z ∈ (Pot S L).offDiag, (Shared S L z.1 z.2).card := Finset.sum_le_sum hterm
  have hDouble : ∑ z ∈ (Pot S L).offDiag, (Shared S L z.1 z.2).card = S.card * k * (k - 1) := by
    have hSh_eq : ∀ z : ℕ × ℕ, Shared S L z.1 z.2 = S.filter (fun e => z.1 ∈ L e ∧ z.2 ∈ L e) := by
      intro z
      dsimp only [Shared, Supp, SetE]
      ext e
      simp only [Finset.mem_inter, Finset.mem_filter]
      tauto
    calc
      ∑ z ∈ (Pot S L).offDiag, (Shared S L z.1 z.2).card
        = ∑ z ∈ (Pot S L).offDiag, ∑ e ∈ S, if z.1 ∈ L e ∧ z.2 ∈ L e then 1 else 0 := by
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [hSh_eq z, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      _ = ∑ e ∈ S, ∑ z ∈ (Pot S L).offDiag, if z.1 ∈ L e ∧ z.2 ∈ L e then 1 else 0 := Finset.sum_comm
      _ = ∑ e ∈ S, ((L e).offDiag).card := by
            refine Finset.sum_congr rfl fun e he => ?_
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
            congr 1
            ext z
            dsimp only [Pot]
            simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_biUnion]
            constructor
            · rintro ⟨⟨_, _, hne⟩, hz1, hz2⟩
              exact ⟨hz1, hz2, hne⟩
            · rintro ⟨hz1, hz2, hne⟩
              exact ⟨⟨⟨e, he, hz1⟩, ⟨e, he, hz2⟩, hne⟩, hz1, hz2⟩
      _ = ∑ e ∈ S, (k * (k - 1)) := by
            refine Finset.sum_congr rfl fun e he => ?_
            rw [Finset.offDiag_card, hExact e he, Nat.mul_sub_left_distrib, Nat.mul_one]
      _ = S.card * k * (k - 1) := by
            rw [Finset.sum_const, smul_eq_mul, mul_assoc]
  dsimp only [Count]
  omega
