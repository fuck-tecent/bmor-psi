import Mathlib

private def ITE_Cyc {V : Type} (A : V → V → Prop) (m : ℕ) : Prop :=
  ∃ f : Fin m → V, Function.Injective f ∧
    ∀ i : Fin m, A (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)

private theorem ITE_cyc2 {V : Type} (A : V → V → Prop) (hno2 : ∀ a b, A a b → ¬ A b a)
    (a b : V) (h1 : A a b) (h2 : A b a) : ITE_Cyc A 2 :=
  absurd h2 (hno2 a b h1)

private theorem ITE_cyc2' {V : Type} (A : V → V → Prop) (hloop : ∀ a, ¬ A a a)
    (a b : V) (h1 : A a b) (h2 : A b a) : ITE_Cyc A 2 := by
  have hab : a ≠ b := by rintro rfl; exact hloop _ h1
  refine ⟨![a, b], ?_, ?_⟩
  · rw [← List.nodup_ofFn]
    simp [hab]
  · intro i
    fin_cases i
    · exact h1
    · exact h2

private theorem ITE_cyc3 {V : Type} (A : V → V → Prop) (hno2 : ∀ a b, A a b → ¬ A b a)
    (a b c : V) (h1 : A a b) (h2 : A b c) (h3 : A c a) : ITE_Cyc A 3 := by
  have hl : ∀ a, ¬ A a a := fun a h => hno2 a a h h
  have hab : a ≠ b := by rintro rfl; exact hl _ h1
  have hbc : b ≠ c := by rintro rfl; exact hl _ h2
  have hac : a ≠ c := by rintro rfl; exact hl _ h3
  refine ⟨![a, b, c], ?_, ?_⟩
  · rw [← List.nodup_ofFn]
    simp [hab, hbc, hac]
  · intro i
    fin_cases i
    · exact h1
    · exact h2
    · exact h3

private theorem ITE_cyc4 {V : Type} (A : V → V → Prop) (hno2 : ∀ a b, A a b → ¬ A b a)
    (a b c d : V) (h1 : A a b) (h2 : A b c) (h3 : A c d) (h4 : A d a) : ITE_Cyc A 4 := by
  have hl : ∀ a, ¬ A a a := fun a h => hno2 a a h h
  have hab : a ≠ b := by rintro rfl; exact hl _ h1
  have hbc : b ≠ c := by rintro rfl; exact hl _ h2
  have hcd : c ≠ d := by rintro rfl; exact hl _ h3
  have had : a ≠ d := by rintro rfl; exact hl _ h4
  have hac : a ≠ c := by rintro rfl; exact hno2 _ _ h1 h2
  have hbd : b ≠ d := by rintro rfl; exact hno2 _ _ h2 h3
  refine ⟨![a, b, c, d], ?_, ?_⟩
  · rw [← List.nodup_ofFn]
    simp [hab, hbc, hcd, had, hac, hbd]
  · intro i
    fin_cases i
    · exact h1
    · exact h2
    · exact h3
    · exact h4

private theorem ITE_cyc5 {V : Type} (A : V → V → Prop) (hno2 : ∀ a b, A a b → ¬ A b a)
    (a b c d e : V) (h1 : A a b) (h2 : A b c) (h3 : A c d) (h4 : A d e) (h5 : A e a) :
    ITE_Cyc A 5 := by
  have hl : ∀ a, ¬ A a a := fun a h => hno2 a a h h
  have hab : a ≠ b := by rintro rfl; exact hl _ h1
  have hbc : b ≠ c := by rintro rfl; exact hl _ h2
  have hcd : c ≠ d := by rintro rfl; exact hl _ h3
  have hde : d ≠ e := by rintro rfl; exact hl _ h4
  have hae : a ≠ e := by rintro rfl; exact hl _ h5
  have hac : a ≠ c := by rintro rfl; exact hno2 _ _ h1 h2
  have hbd : b ≠ d := by rintro rfl; exact hno2 _ _ h2 h3
  have hce : c ≠ e := by rintro rfl; exact hno2 _ _ h3 h4
  have had : a ≠ d := by rintro rfl; exact hno2 _ _ h4 h5
  have hbe : b ≠ e := by rintro rfl; exact hno2 _ _ h5 h1
  refine ⟨![a, b, c, d, e], ?_, ?_⟩
  · rw [← List.nodup_ofFn]
    simp [hab, hbc, hcd, hde, hae, hac, hbd, hce, had, hbe]
  · intro i
    fin_cases i
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5

private theorem ITE_sink {V : Type} (A : V → V → Prop) (hno2 : ∀ a b, A a b → ¬ A b a)
    (hno3 : ∀ a b c, A a b → A b c → ¬ A c a) (S : Finset V) (hS : S.Nonempty)
    (htour : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → A x y ∨ A y x) :
    ∃ w ∈ S, ∀ y ∈ S, ¬ A w y := by
  classical
  obtain ⟨w, hw, hmax⟩ :=
    Finset.exists_max_image S (fun x => (S.filter (fun u => A u x)).card) hS
  refine ⟨w, hw, fun y hy hwy => ?_⟩
  have hlt : (S.filter (fun u => A u w)).card < (S.filter (fun u => A u y)).card := by
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨w, by simp [hw, hwy], by
        simp only [Finset.mem_filter, not_and]
        exact fun _ h => hno2 w w h h⟩
    · intro u hu
      simp only [Finset.mem_filter] at hu ⊢
      refine ⟨hu.1, ?_⟩
      have huy : u ≠ y := by rintro rfl; exact hno2 _ _ hwy hu.2
      rcases htour u hu.1 y hy huy with h | h
      · exact h
      · exact absurd h (hno3 u w y hu.2 hwy)
  exact absurd (hmax y hy) (not_le.mpr hlt)

private theorem ITE_count {V : Type} [Fintype V] [Nonempty V] (A : V → V → Prop)
    (hno2 : ∀ a b, A a b → ¬ A b a) (r : ℕ)
    (hout : ∀ i, ∃ S : Finset V, r ≤ S.card ∧ ∀ x ∈ S, A i x) :
    2 * r + 1 ≤ Fintype.card V := by
  classical
  have hN : ∀ x, r ≤ (Finset.univ.filter (A x)).card := by
    intro x
    obtain ⟨S, hS, hS'⟩ := hout x
    refine le_trans hS (Finset.card_le_card ?_)
    intro y hy; simp [hS' y hy]
  have hsum : ∑ x : V, (Finset.univ.filter (A x)).card
      = ∑ x : V, (Finset.univ.filter (fun u => A u x)).card :=
    Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := Finset.univ)
      (t := Finset.univ) A
  have hx : ∀ x : V, (Finset.univ.filter (A x)).card
      + (Finset.univ.filter (fun u => A u x)).card + 1 ≤ Fintype.card V := by
    intro x
    have hd : Disjoint (Finset.univ.filter (A x)) (Finset.univ.filter (fun u => A u x)) :=
      Finset.disjoint_left.mpr (fun y hy hy' => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy hy'
        exact hno2 _ _ hy hy')
    have hx' : x ∉ Finset.univ.filter (A x) ∪ Finset.univ.filter (fun u => A u x) := by
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, or_self]
      exact fun h => hno2 x x h h
    have h1 := Finset.card_le_univ (insert x
      (Finset.univ.filter (A x) ∪ Finset.univ.filter (fun u => A u x)))
    rw [Finset.card_insert_of_notMem hx', Finset.card_union_of_disjoint hd] at h1
    omega
  have h1 : ∑ x : V, ((Finset.univ.filter (A x)).card
      + (Finset.univ.filter (fun u => A u x)).card + 1) ≤ ∑ _x : V, Fintype.card V :=
    Finset.sum_le_sum (fun x _ => hx x)
  have h2 : ∑ _x : V, r ≤ ∑ x : V, (Finset.univ.filter (A x)).card :=
    Finset.sum_le_sum (fun x _ => hN x)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← hsum] at h1
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at h1 h2
  have hn : 0 < Fintype.card V := Fintype.card_pos
  have h3 : Fintype.card V * (2 * r + 1) ≤ Fintype.card V * Fintype.card V := by nlinarith
  exact Nat.le_of_mul_le_mul_left h3 hn

private theorem ITE_main {V : Type} [Fintype V] (A : V → V → Prop)
    (hno2 : ∀ a b, A a b → ¬ A b a) (hno3 : ∀ a b c, A a b → A b c → ¬ A c a)
    (hind : ∀ x y z : V, x ≠ y → y ≠ z → x ≠ z →
      A x y ∨ A y x ∨ A y z ∨ A z y ∨ A x z ∨ A z x)
    (d : ℕ) (hd : 0 < d) (v : V)
    (hv : ∀ S : Finset V, (∀ x ∈ S, A v x) → S.card ≤ d)
    (hout : ∀ i, ∃ S : Finset V, d ≤ S.card ∧ ∀ x ∈ S, A i x) :
    (ITE_Cyc A 4 ∧ 3 * d < Fintype.card V) ∨ (ITE_Cyc A 5 ∧ 4 * d < Fintype.card V) := by
  classical
  have hloop : ∀ a, ¬ A a a := fun a h => hno2 a a h h
  have hN : ∀ x, ∃ S : Finset V, d ≤ S.card ∧ ∀ y, y ∈ S ↔ A x y := by
    intro x
    obtain ⟨S, hS, hS'⟩ := hout x
    refine ⟨Finset.univ.filter (A x), le_trans hS (Finset.card_le_card ?_), by simp⟩
    intro y hy; simp [hS' y hy]
  have htri : ∀ u x y : V, x ≠ y → u ≠ x → u ≠ y → ¬ A u x → ¬ A x u → ¬ A u y → ¬ A y u →
      A x y ∨ A y x := by
    intro u x y hxy hux huy h1 h2 h3 h4
    rcases hind u x y hux hxy huy with h | h | h | h | h | h
    · exact absurd h h1
    · exact absurd h h2
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h h3
    · exact absurd h h4
  obtain ⟨Av, hAvc, hAv⟩ := hN v
  have hAvd : Av.card = d := le_antisymm (hv Av (fun x hx => (hAv x).1 hx)) hAvc
  obtain ⟨B, hB⟩ : ∃ B : Finset V, ∀ x, x ∈ B ↔ A x v :=
    ⟨Finset.univ.filter (fun x => A x v), by simp⟩
  obtain ⟨T, hT⟩ : ∃ T : Finset V, ∀ x, x ∈ T ↔ (x ≠ v ∧ ¬ A v x ∧ ¬ A x v) :=
    ⟨Finset.univ.filter (fun x => x ≠ v ∧ ¬ A v x ∧ ¬ A x v), by simp⟩
  have hpart : 1 + d + B.card + T.card ≤ Fintype.card V := by
    have h1 : Disjoint Av B := Finset.disjoint_left.mpr
      (fun x hx hx' => hno2 v x ((hAv x).1 hx) ((hB x).1 hx'))
    have h2 : Disjoint (Av ∪ B) T := Finset.disjoint_left.mpr (fun x hx hx' => by
      rw [hT] at hx'; rw [Finset.mem_union, hAv, hB] at hx; tauto)
    have h3 : v ∉ (Av ∪ B) ∪ T := by
      simp only [Finset.mem_union, hAv, hB, hT]
      intro h
      rcases h with (h | h) | h
      · exact hloop v h
      · exact hloop v h
      · exact h.1 rfl
    have h4 := Finset.card_le_univ (insert v ((Av ∪ B) ∪ T))
    rw [Finset.card_insert_of_notMem h3, Finset.card_union_of_disjoint h2,
      Finset.card_union_of_disjoint h1, hAvd] at h4
    omega
  have hcls : ∀ y, y ≠ v → A v y ∨ A y v ∨ y ∈ T := by
    intro y hy
    by_cases h1 : A v y
    · exact Or.inl h1
    by_cases h2 : A y v
    · exact Or.inr (Or.inl h2)
    exact Or.inr (Or.inr ((hT y).2 ⟨hy, h1, h2⟩))
  have hTne : T.Nonempty := by
    by_contra hTe
    rw [Finset.not_nonempty_iff_eq_empty] at hTe
    obtain ⟨x0, hx0⟩ : Av.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨S, hSc, hS⟩ := hN x0
    have hvx := (hAv x0).1 hx0
    have hsub : S ⊆ Av.erase x0 := by
      intro y hy
      have hxy := (hS y).1 hy
      rw [Finset.mem_erase, hAv]
      refine ⟨by rintro rfl; exact hloop _ hxy, ?_⟩
      have hyv : y ≠ v := by rintro rfl; exact hno2 _ _ hvx hxy
      rcases hcls y hyv with h | h | h
      · exact h
      · exact absurd h (hno3 v x0 y hvx hxy)
      · rw [hTe] at h; simp at h
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hx0] at this
    omega
  have hTt : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → A x y ∨ A y x := by
    intro x hx y hy hxy
    rw [hT] at hx hy
    exact htri v x y hxy (Ne.symm hx.1) (Ne.symm hy.1) hx.2.1 hx.2.2 hy.2.1 hy.2.2
  obtain ⟨w, hwT, hws⟩ := ITE_sink A hno2 hno3 T hTne hTt
  have hwT' := (hT w).1 hwT
  have htw : ∀ t ∈ T, t ≠ w → A t w :=
    fun t ht htw => (hTt t ht w hwT htw).resolve_right (hws t ht)
  obtain ⟨W, hWc, hW⟩ := hN w
  have hWB : ∀ z, A w z → A z v := by
    intro z hwz
    have hzv : z ≠ v := by rintro rfl; exact hwT'.2.2 hwz
    rcases hcls z hzv with h | h | h
    · exfalso
      obtain ⟨S, hSc, hS⟩ := hN z
      have hsub : S ⊆ Av.erase z := by
        intro y hy
        have hzy := (hS y).1 hy
        rw [Finset.mem_erase, hAv]
        refine ⟨by rintro rfl; exact hloop _ hzy, ?_⟩
        have hyv : y ≠ v := by rintro rfl; exact hno2 _ _ h hzy
        rcases hcls y hyv with h' | h' | h'
        · exact h'
        · exact absurd h' (hno3 v z y h hzy)
        · exfalso
          by_cases hyw : y = w
          · subst hyw; exact hno2 _ _ hwz hzy
          · exact hno3 y w z (htw y h' hyw) hwz hzy
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem ((hAv z).2 h)] at this
      omega
    · exact h
    · exact absurd hwz (hws z h)
  have hWsubB : W ⊆ B := fun z hz => (hB z).2 (hWB z ((hW z).1 hz))
  have hBW : W.card ≤ B.card := Finset.card_le_card hWsubB
  obtain ⟨b0, hb0⟩ : W.Nonempty := Finset.card_pos.mp (by omega)
  have hwb0 := (hW b0).1 hb0
  have hb0v := hWB b0 hwb0
  obtain ⟨P, Q, hPQ, hP, hQ⟩ : ∃ P Q : Finset V, P.card + Q.card = d ∧
      (∀ y, y ∈ P ↔ A v y ∧ A y w) ∧ (∀ y, y ∈ Q ↔ A v y ∧ ¬ A y w) :=
    ⟨Av.filter (fun y => A y w), Av.filter (fun y => ¬ A y w),
      by rw [Finset.card_filter_add_card_filter_not, hAvd],
      by simp [hAv], by simp [hAv]⟩
  have hQt : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → A x y ∨ A y x := by
    intro x hx y hy hxy
    rw [hQ] at hx hy
    have h1 : w ≠ x := by rintro rfl; exact hwT'.2.1 hx.1
    have h2 : w ≠ y := by rintro rfl; exact hwT'.2.1 hy.1
    exact htri w x y hxy h1 h2 (fun h => hno2 v x hx.1 (hWB x h)) hx.2
      (fun h => hno2 v y hy.1 (hWB y h)) hy.2
  -- sink of Q
  have hQs : Q.Nonempty → ∃ s, A v s ∧ ¬ A s w ∧ (∀ y ∈ Q, ¬ A s y) ∧
      ∃ S : Finset V, d ≤ S.card ∧ (∀ y, y ∈ S ↔ A s y) ∧ S ⊆ P ∪ T.erase w := by
    intro hQne
    obtain ⟨s, hsQ, hss⟩ := ITE_sink A hno2 hno3 Q hQne hQt
    have hsQ' := (hQ s).1 hsQ
    obtain ⟨S, hSc, hS⟩ := hN s
    refine ⟨s, hsQ'.1, hsQ'.2, hss, S, hSc, hS, ?_⟩
    intro y hy
    have hsy := (hS y).1 hy
    rw [Finset.mem_union, Finset.mem_erase, hP]
    have hyv : y ≠ v := by rintro rfl; exact hno2 _ _ hsQ'.1 hsy
    rcases hcls y hyv with h | h | h
    · left
      refine ⟨h, ?_⟩
      by_contra hyw
      exact hss y ((hQ y).2 ⟨h, hyw⟩) hsy
    · exact absurd h (hno3 v s y hsQ'.1 hsy)
    · right
      exact ⟨by rintro rfl; exact hsQ'.2 hsy, h⟩
  by_cases hPex : ∃ x, A v x ∧ A x w
  · obtain ⟨x, hvx, hxw⟩ := hPex
    refine Or.inl ⟨ITE_cyc4 A hno2 v x w b0 hvx hxw hwb0 hb0v, ?_⟩
    have hPW : ∀ p b, A v p → A p w → A w b → ¬ A p b ∧ ¬ A b p := fun p b hvp hpw hwb =>
      ⟨fun h => hno3 v p b hvp h (hWB b hwb), fun h => hno3 p w b hpw hwb h⟩
    have hWt : ∀ b ∈ W, ∀ b' ∈ W, b ≠ b' → A b b' ∨ A b' b := by
      intro b hb b' hb' hbb'
      rw [hW] at hb hb'
      have hxb : x ≠ b := by rintro rfl; exact hno2 _ _ hvx (hWB _ hb)
      have hxb' : x ≠ b' := by rintro rfl; exact hno2 _ _ hvx (hWB _ hb')
      exact htri x b b' hbb' hxb hxb' (hPW x b hvx hxw hb).1 (hPW x b hvx hxw hb).2
        (hPW x b' hvx hxw hb').1 (hPW x b' hvx hxw hb').2
    obtain ⟨bs, hbsW, hbss⟩ := ITE_sink A hno2 hno3 W ⟨b0, hb0⟩ hWt
    have hwbs := (hW bs).1 hbsW
    obtain ⟨S, hSc, hS⟩ := hN bs
    have hsub : S ⊆ insert v (Q ∪ (B \ W)) := by
      intro y hy
      have hby := (hS y).1 hy
      rw [Finset.mem_insert, Finset.mem_union, Finset.mem_sdiff, hQ, hB]
      by_cases hyv : y = v
      · exact Or.inl hyv
      right
      have hyW : y ∉ W := fun h => hbss y h hby
      rcases hcls y hyv with h | h | h
      · left; exact ⟨h, fun hyw => (hPW y bs h hyw hwbs).2 hby⟩
      · right; exact ⟨h, hyW⟩
      · exfalso
        by_cases hyw : y = w
        · subst hyw; exact hno2 _ _ hwbs hby
        · exact hno3 y w bs (htw y h hyw) hwbs hby
    have h1 : d ≤ 1 + Q.card + (B.card - W.card) := by
      have h0 := Finset.card_le_card hsub
      have h2 := Finset.card_insert_le v (Q ∪ (B \ W))
      have h3 := Finset.card_union_le Q (B \ W)
      have h4 := Finset.card_sdiff_of_subset hWsubB
      omega
    have h2 : Q.card + 1 ≤ T.card := by
      rcases Finset.eq_empty_or_nonempty Q with hQe | hQne
      · rw [hQe]; simpa using hTne.card_pos
      · obtain ⟨s, -, -, -, S, hSc, -, hSsub⟩ := hQs hQne
        have h0 := Finset.card_le_card hSsub
        have h3 := Finset.card_union_le P (T.erase w)
        rw [Finset.card_erase_of_mem hwT] at h3
        have := hTne.card_pos
        omega
    omega
  · have hPno : ∀ x, A v x → ¬ A x w := fun x hvx hxw => hPex ⟨x, hvx, hxw⟩
    have hPe : P = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro y hy
      rw [hP] at hy
      exact hPno y hy.1 hy.2
    have hQne : Q.Nonempty := Finset.card_pos.mp (by rw [hPe] at hPQ; simp at hPQ; omega)
    obtain ⟨s, hvs, hsw, hss, T1, hT1c, hT1, hT1sub⟩ := hQs hQne
    rw [hPe, Finset.empty_union] at hT1sub
    have hT1T : T1 ⊆ T := fun y hy => Finset.mem_of_mem_erase (hT1sub hy)
    have hT1t : ∀ x ∈ T1, ∀ y ∈ T1, x ≠ y → A x y ∨ A y x :=
      fun x hx y hy hxy => hTt x (hT1T hx) y (hT1T hy) hxy
    obtain ⟨y, hyT1, hys⟩ := ITE_sink A hno2 hno3 T1 (Finset.card_pos.mp (by omega)) hT1t
    have hsy := (hT1 y).1 hyT1
    have hyT := hT1T hyT1
    have hyw : y ≠ w := Finset.ne_of_mem_erase (hT1sub hyT1)
    have hyw' := htw y hyT hyw
    have hT1card : T1.card + 1 ≤ T.card := by
      have h0 := Finset.card_le_card hT1sub
      rw [Finset.card_erase_of_mem hwT] at h0
      have := hTne.card_pos
      omega
    by_cases hyB : ∃ b, A y b ∧ A b v
    · obtain ⟨b, hyb, hbv⟩ := hyB
      exact Or.inl ⟨ITE_cyc4 A hno2 v s y b hvs hsy hyb hbv, by omega⟩
    · refine Or.inr ⟨ITE_cyc5 A hno2 v s y w b0 hvs hsy hyw' hwb0 hb0v, ?_⟩
      obtain ⟨S, hSc, hS⟩ := hN y
      have hsub : S ⊆ T \ T1 := by
        intro z hz
        have hyz := (hS z).1 hz
        rw [Finset.mem_sdiff]
        refine ⟨?_, fun h => hys z h hyz⟩
        have hzv : z ≠ v := by rintro rfl; exact ((hT y).1 hyT).2.2 hyz
        rcases hcls z hzv with h | h | h
        · exfalso
          by_cases hzs : z = s
          · subst hzs; exact hno2 _ _ hsy hyz
          · have hzQ : z ∈ Q := (hQ z).2 ⟨h, hPno z h⟩
            have hsQ : s ∈ Q := (hQ s).2 ⟨hvs, hsw⟩
            have hzs' : A z s := (hQt z hzQ s hsQ hzs).resolve_right (hss z hzQ)
            exact hno3 z s y hzs' hsy hyz
        · exact absurd ⟨z, hyz, h⟩ hyB
        · exact h
      have h0 := Finset.card_le_card hsub
      have h4 := Finset.card_sdiff_of_subset hT1T
      omega

private theorem ITE_all {V : Type} [Fintype V] [Nonempty V] (A : V → V → Prop) (r : ℕ)
    (hr : 0 < r) (hloop : ∀ a, ¬ A a a)
    (hout : ∀ i, ∃ S : Finset V, r ≤ S.card ∧ ∀ x ∈ S, A i x)
    (hind : ∀ x y z : V, x ≠ y → y ≠ z → x ≠ z →
      A x y ∨ A y x ∨ A y z ∨ A z y ∨ A x z ∨ A z x) :
    ∃ m, 2 ≤ m ∧ m * r ≤ Fintype.card V + r - 1 ∧ ITE_Cyc A m := by
  classical
  by_cases h2 : ∃ a b, A a b ∧ A b a
  · obtain ⟨a, b, hab, hba⟩ := h2
    refine ⟨2, le_refl _, ?_, ITE_cyc2' A hloop a b hab hba⟩
    obtain ⟨S, hSc, hS⟩ := hout a
    have haS : a ∉ S := fun h => hloop a (hS a h)
    have h1 := Finset.card_le_univ (insert a S)
    rw [Finset.card_insert_of_notMem haS] at h1
    omega
  have hno2 : ∀ a b, A a b → ¬ A b a := fun a b hab hba => h2 ⟨a, b, hab, hba⟩
  have hcnt := ITE_count A hno2 r hout
  by_cases h3 : ∃ a b c, A a b ∧ A b c ∧ A c a
  · obtain ⟨a, b, c, hab, hbc, hca⟩ := h3
    exact ⟨3, by norm_num, by omega, ITE_cyc3 A hno2 a b c hab hbc hca⟩
  have hno3 : ∀ a b c, A a b → A b c → ¬ A c a :=
    fun a b c hab hbc hca => h3 ⟨a, b, c, hab, hbc, hca⟩
  obtain ⟨v, -, hvmin⟩ := Finset.exists_min_image Finset.univ
    (fun x : V => (Finset.univ.filter (A x)).card) Finset.univ_nonempty
  have hrd : r ≤ (Finset.univ.filter (A v)).card := by
    obtain ⟨S, hS, hS'⟩ := hout v
    refine le_trans hS (Finset.card_le_card ?_)
    intro y hy; simp [hS' y hy]
  have hmain := ITE_main A hno2 hno3 hind (Finset.univ.filter (A v)).card (by omega) v
    (fun S hS => Finset.card_le_card (fun y hy => by simp [hS y hy]))
    (fun i => ⟨Finset.univ.filter (A i), hvmin i (Finset.mem_univ i), by simp⟩)
  rcases hmain with ⟨hc, hlt⟩ | ⟨hc, hlt⟩
  · exact ⟨4, by norm_num, by omega, hc⟩
  · exact ⟨5, by norm_num, by omega, hc⟩

theorem Conjectures.CaccettaHaggkvist.IndependenceTwoElimination : (by
  classical
  exact ∀ (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
    let Cycle : Rel → ℕ → Prop := fun A m => ∃ f : Fin m → V, Function.Injective f ∧ ∀ i, A (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
    let Prem : Rel → ℕ → Prop := fun A r => 0 < r ∧ (∀ i, ¬ A i i) ∧ ∀ i, r ≤ (Out A i).card
    let Target : Rel → ℕ → Prop := fun A r => ∃ m, 2 ≤ m ∧ m ≤ (Fintype.card V + r - 1) / r ∧ Cycle A m
    let IndepTwo : Rel → Prop := fun A =>
      ∀ x y z : V, x ≠ y → y ≠ z → x ≠ z → A x y ∨ A y x ∨ A y z ∨ A z y ∨ A x z ∨ A z x
    (∀ A r, Prem A r → IndepTwo A → Target A r)) := by
  classical
  intro V _ _ Rel Out Cycle Prem Target IndepTwo A r hprem hind
  obtain ⟨hr, hloop, hout⟩ := hprem
  obtain ⟨m, hm2, hm, hc⟩ := ITE_all A r hr hloop
    (fun i => ⟨Out A i, hout i, fun x hx => by simpa [Out] using hx⟩) hind
  exact ⟨m, hm2, (Nat.le_div_iff_mul_le hr).2 hm, hc⟩
