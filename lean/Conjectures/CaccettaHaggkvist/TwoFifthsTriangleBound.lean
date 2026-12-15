import Mathlib

theorem Conjectures.CaccettaHaggkvist.TwoFifthsTriangleBound : (by
  classical
  exact ∀ (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
    let Cycle : Rel → ℕ → Prop := fun A m => ∃ f : Fin m → V, Function.Injective f ∧ ∀ i, A (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
    let Prem : Rel → ℕ → Prop := fun A r => 0 < r ∧ (∀ i, ¬ A i i) ∧ ∀ i, r ≤ (Out A i).card
    (∀ A r, Prem A r → 2 * Fintype.card V ≤ 5 * r → Cycle A 2 ∨ Cycle A 3)) := by
  classical
  intro V _ _ Rel Out Cycle Prem A r ⟨hr, hloop, hOut⟩ hcard
  by_contra hnocyc
  have h2 : ¬ Cycle A 2 := fun h => hnocyc (Or.inl h)
  have h3 : ¬ Cycle A 3 := fun h => hnocyc (Or.inr h)
  have hno2 : ∀ u v : V, A u v → ¬ A v u := by
    intro u v huv hvu
    have hne : u ≠ v := fun heq => hloop u (heq ▸ huv)
    apply h2
    refine ⟨fun i => if i.val = 0 then u else v, ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    · intro i
      fin_cases i
      · simpa using huv
      · simpa using hvu
  let InS : V → Finset V := fun v => Finset.univ.filter (fun u => A u v)
  have hsumEq : (∑ v : V, (InS v).card) = ∑ u : V, (Out A u).card := by
    simp only [InS, Out, Finset.card_filter]
    exact Finset.sum_comm
  have hsumLower : Fintype.card V * r ≤ ∑ v : V, (InS v).card := by
    rw [hsumEq]
    calc
      Fintype.card V * r = ∑ _u : V, r := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ ≤ ∑ u : V, (Out A u).card := Finset.sum_le_sum (fun u _ => hOut u)
  have hv0 : ∃ v₀ : V, r ≤ (InS v₀).card := by
    by_contra hlt
    push Not at hlt
    have hsumLt : (∑ v : V, (InS v).card) < ∑ _v : V, r :=
      Finset.sum_lt_sum (fun v _ => (hlt v).le)
        ⟨Classical.arbitrary V, Finset.mem_univ _, hlt (Classical.arbitrary V)⟩
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsumLt
    omega
  obtain ⟨v₀, hv0In⟩ := hv0
  let O : Finset V := Out A v₀
  let I : Finset V := InS v₀
  let R : Finset V := Finset.univ \ insert v₀ (O ∪ I)
  have hv0NotO : v₀ ∉ O := fun h => hloop v₀ (Finset.mem_filter.mp h).2
  have hv0NotI : v₀ ∉ I := fun h => hloop v₀ (Finset.mem_filter.mp h).2
  have hOI : Disjoint O I := by
    rw [Finset.disjoint_left]
    intro u huO huI
    exact hno2 v₀ u (Finset.mem_filter.mp huO).2 (Finset.mem_filter.mp huI).2
  have hv0NotOI : v₀ ∉ O ∪ I := by
    simp [Finset.mem_union, hv0NotO, hv0NotI]
  have hnoOtoI : ∀ u ∈ O, ∀ w ∈ I, ¬ A u w := by
    intro u huO w huI huw
    have hvu : A v₀ u := (Finset.mem_filter.mp huO).2
    have hwv : A w v₀ := (Finset.mem_filter.mp huI).2
    have hne1 : v₀ ≠ u := fun h => hv0NotO (h ▸ huO)
    have hne2 : v₀ ≠ w := fun h => hv0NotI (h ▸ huI)
    have hne3 : u ≠ w := fun h => Finset.disjoint_left.mp hOI huO (h ▸ huI)
    apply h3
    refine ⟨fun i => if i.val = 0 then v₀ else if i.val = 1 then u else w, ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    · intro i
      fin_cases i
      · simpa using hvu
      · simpa using huw
      · simpa using hwv
  have hdisjSub : 1 + O.card + I.card + R.card ≤ Fintype.card V := by
    have h1 : (insert v₀ (O ∪ I) ∪ R).card ≤ Fintype.card V := by
      rw [← Finset.card_univ]
      exact Finset.card_le_card (Finset.subset_univ _)
    have h2d : Disjoint (insert v₀ (O ∪ I)) R :=
      Finset.disjoint_left.mpr (fun _ h1 h2 => (Finset.mem_sdiff.mp h2).2 h1)
    rw [Finset.card_union_of_disjoint h2d, Finset.card_insert_of_notMem hv0NotOI,
      Finset.card_union_of_disjoint hOI] at h1
    omega
  have hDouble : 2 * (∑ u ∈ O, (Out A u ∩ O).card) ≤ O.card * O.card - O.card := by
    have h1 : ∑ u ∈ O, (Out A u ∩ O).card =
        ∑ u ∈ O, ∑ w ∈ O, if A u w then (1 : ℕ) else 0 := by
      refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext w
      simp [O, Out, and_comm]
    have h2s : ∑ u ∈ O, (Out A u ∩ O).card =
        ∑ u ∈ O, ∑ w ∈ O, if A w u then (1 : ℕ) else 0 := by
      rw [h1, Finset.sum_comm]
    have hcomb : 2 * (∑ u ∈ O, (Out A u ∩ O).card) =
        ∑ u ∈ O, ∑ w ∈ O, ((if A u w then (1 : ℕ) else 0) + (if A w u then 1 else 0)) := by
      rw [two_mul]
      conv_lhs => rhs; rw [h2s]
      conv_lhs => lhs; rw [h1]
      simp only [← Finset.sum_add_distrib]
    rw [hcomb]
    have hle : ∑ u ∈ O, ∑ w ∈ O, ((if A u w then (1 : ℕ) else 0) + (if A w u then 1 else 0)) ≤
        ∑ u ∈ O, ∑ w ∈ O, if u = w then (0 : ℕ) else 1 := by
      refine Finset.sum_le_sum (fun u _ => Finset.sum_le_sum (fun w _ => ?_))
      by_cases heq : u = w
      · subst heq; simp [hloop u]
      · simp only [heq, ↓reduceIte]
        by_cases huv : A u w
        · simp [huv, hno2 u w huv]
        · by_cases hvu : A w u <;> simp [huv, hvu]
    have hdiag : (∑ u ∈ O, ∑ w ∈ O, if u = w then (0 : ℕ) else (1 : ℕ)) = O.card * O.card - O.card := by
      have hsplit : ∀ u ∈ O, (∑ w ∈ O, if u = w then (0 : ℕ) else 1) = O.card - 1 := by
        intro u hu
        have h1eq := Finset.sum_ite_eq O u (fun _ => (1 : ℕ))
        have hconst : (∑ _w ∈ O, (1 : ℕ)) = O.card := by simp
        have hcompl : (∑ w ∈ O, if u = w then (1 : ℕ) else 0) +
            (∑ w ∈ O, if u = w then (0 : ℕ) else 1) = ∑ _w ∈ O, (1 : ℕ) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun w _ => by by_cases h : u = w <;> simp [h])
        rw [h1eq, if_pos hu, hconst] at hcompl
        omega
      rw [Finset.sum_congr rfl hsplit, Finset.sum_const, smul_eq_mul]
      rw [Nat.mul_sub_left_distrib, mul_one]
    exact hle.trans hdiag.le
  have hOne : ∃ u₀ ∈ O, 2 * (Out A u₀ ∩ O).card ≤ O.card - 1 := by
    by_contra hall
    push Not at hall
    have hOpos : 0 < O.card := lt_of_lt_of_le hr (hOut v₀)
    have hge : ∑ u ∈ O, O.card ≤ ∑ u ∈ O, 2 * (Out A u ∩ O).card :=
      Finset.sum_le_sum (fun u hu => by have := hall u hu; omega)
    rw [Finset.sum_const, smul_eq_mul, ← Finset.mul_sum] at hge
    have hlt1 : O.card * O.card - O.card < O.card * O.card :=
      Nat.sub_lt (Nat.mul_pos hOpos hOpos) hOpos
    omega
  obtain ⟨u₀, hu₀O, hu₀Deg⟩ := hOne
  have hu₀Out : Out A u₀ ⊆ (Out A u₀ ∩ O) ∪ R := by
    intro w hw
    have huw : A u₀ w := (Finset.mem_filter.mp hw).2
    by_cases hwO : w ∈ O
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hw, hwO⟩)
    · refine Finset.mem_union_right _ ?_
      rw [Finset.mem_sdiff]
      refine ⟨Finset.mem_univ w, ?_⟩
      intro hbad
      rcases Finset.mem_insert.mp hbad with hwv0 | hmem
      · exact hno2 v₀ u₀ (Finset.mem_filter.mp hu₀O).2 (hwv0 ▸ huw)
      · rcases Finset.mem_union.mp hmem with hO | hI
        · exact hwO hO
        · exact hnoOtoI u₀ hu₀O w hI huw
  have hOutCard : r ≤ (Out A u₀ ∩ O).card + R.card := by
    have h1 := Finset.card_le_card hu₀Out
    have h2c : ((Out A u₀ ∩ O) ∪ R).card ≤ (Out A u₀ ∩ O).card + R.card := Finset.card_union_le _ _
    exact (hOut u₀).trans (h1.trans h2c)
  have hOge : r ≤ O.card := hOut v₀
  have hOpos : 0 < O.card := lt_of_lt_of_le hr hOge
  have hIge : r ≤ I.card := hv0In
  omega