import Mathlib

theorem Conjectures.CaccettaHaggkvist.TransitiveTripleSecondMoment : (by
  classical
  exact ∀ (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
    let Rev : Rel → Rel := fun A v w => A w v
    let Cycle : Rel → ℕ → Prop := fun A m => ∃ f : Fin m → V, Function.Injective f ∧ ∀ i, A (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
    let Arcs : Rel → Finset (V × V) := fun A => Finset.univ.filter (fun p : V × V => A p.1 p.2)
    let Pset : Rel → V → V → Finset V := fun A u v => Out A v \ Out A u
    let Qset : Rel → V → V → Finset V := fun A u v => Out (Rev A) u \ Out (Rev A) v
    let Tset : Rel → V → V → Finset V := fun A u v => Out A u ∩ Out A v
    (∀ A r, (∀ i, ¬ A i i) → (∀ i, (Out A i).card = r) → ¬ Cycle A 2 → ¬ Cycle A 3 →
      (∑ p ∈ Arcs A, (Qset A p.1 p.2).card) = (∑ p ∈ Arcs A, (Pset A p.1 p.2).card) ∧
      Fintype.card V * r * r ≤ ∑ p ∈ Arcs A, (Out (Rev A) p.2).card ∧
      2 * (∑ p ∈ Arcs A, (Tset A p.1 p.2).card) ≤ Fintype.card V * r * (r - 1) ∧
      ∀ p ∈ Arcs A,
        Disjoint (Out A p.2) (Out (Rev A) p.2) ∧
        Disjoint (Out A p.2) (Qset A p.1 p.2) ∧
        Disjoint (Out (Rev A) p.2) (Qset A p.1 p.2) ∧
        p.2 ∉ Out A p.2 ∪ Out (Rev A) p.2 ∪ Qset A p.1 p.2 ∧
        ∀ w ∈ Tset A p.1 p.2, Disjoint (Out A w) (insert p.2 (Out (Rev A) p.2 ∪ Qset A p.1 p.2)))) := by
  classical
  intro V _ _ Rel Out Rev Cycle Arcs Pset Qset Tset A r hloop hOut h2 h3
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
  have hno3 : ∀ u v w : V, A u v → A v w → ¬ A w u := by
    intro u v w huv hvw hwu
    have hne1 : u ≠ v := fun h => hloop u (h ▸ huv)
    have hne2 : v ≠ w := fun h => hloop v (h ▸ hvw)
    have hne3 : w ≠ u := fun h => hloop w (h ▸ hwu)
    apply h3
    refine ⟨fun i => if i.val = 0 then u else if i.val = 1 then v else w, ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    · intro i
      fin_cases i
      · simpa using huv
      · simpa using hvw
      · simpa using hwu
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hQ : ∑ p ∈ Arcs A, (Qset A p.1 p.2).card =
        ∑ u : V, ∑ v : V, ∑ w : V, if A u v ∧ A w u ∧ ¬ A w v then (1 : ℕ) else 0 := by
      dsimp only [Arcs]
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => ?_))
      by_cases huv : A u v
      · simp only [huv, ↓reduceIte, true_and]
        rw [Finset.card_eq_sum_ones]
        have hflt : (Qset A u v) = Finset.univ.filter (fun w : V => A w u ∧ ¬ A w v) := by
          ext w
          simp [Qset, Out, Rev]
        rw [hflt, Finset.sum_filter]
      · simp [huv]
    have hP : ∑ p ∈ Arcs A, (Pset A p.1 p.2).card =
        ∑ u : V, ∑ v : V, ∑ w : V, if A u v ∧ A v w ∧ ¬ A u w then (1 : ℕ) else 0 := by
      dsimp only [Arcs]
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => ?_))
      by_cases huv : A u v
      · simp only [huv, ↓reduceIte, true_and]
        rw [Finset.card_eq_sum_ones]
        have hflt : (Pset A u v) = Finset.univ.filter (fun w : V => A v w ∧ ¬ A u w) := by
          ext w
          simp [Pset, Out]
        rw [hflt, Finset.sum_filter]
      · simp [huv]
    rw [hQ, hP]
    conv_lhs =>
      arg 2
      ext u
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun w _ => Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => ?_)))
    simp only [and_comm, and_left_comm]
  · let dIn : V → ℕ := fun v => (Out (Rev A) v).card
    have hSumArcs : ∑ p ∈ Arcs A, (Out (Rev A) p.2).card = ∑ v : V, dIn v * dIn v := by
      dsimp only [Arcs, dIn]
      rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      have h1 : (∑ u : V, if A u v then (Out (Rev A) v).card else 0) =
          (∑ u : V, if Rev A v u then (1 : ℕ) else 0) * (Out (Rev A) v).card := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun u _ => ?_)
        dsimp only [Rev]
        by_cases huv : A u v <;> simp [huv]
      rw [h1]
      simp only [Out, Finset.card_filter, mul_comm]
    have hSumIn : ∑ v : V, dIn v = Fintype.card V * r := by
      have h1 : (∑ v : V, dIn v) = ∑ u : V, (Out A u).card := by
        simp only [dIn, Out, Rev, Finset.card_filter]
        exact Finset.sum_comm
      rw [h1]
      calc
        ∑ u : V, (Out A u).card = ∑ _u : V, r := Finset.sum_congr rfl (fun u _ => hOut u)
        _ = Fintype.card V * r := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have hCSNat : (∑ v : V, dIn v) * (∑ v : V, dIn v) ≤ Fintype.card V * (∑ v : V, dIn v * dIn v) := by
      have hZ := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset V)) (f := fun v => (dIn v : ℤ))
      rw [Finset.card_univ] at hZ
      have hNat : ((∑ v : V, dIn v : ℕ) : ℤ) ^ 2 ≤
          ((Fintype.card V : ℕ) : ℤ) * ((∑ v : V, dIn v * dIn v : ℕ) : ℤ) := by
        push_cast
        simpa [sq] using hZ
      have hNat' : (∑ v : V, dIn v) ^ 2 ≤ Fintype.card V * ∑ v : V, dIn v * dIn v := by
        exact_mod_cast hNat
      simpa [sq] using hNat'
    rw [hSumArcs]
    rw [hSumIn] at hCSNat
    have hPos : 0 < Fintype.card V := Fintype.card_pos
    have hMul : Fintype.card V * (Fintype.card V * r * r) ≤ Fintype.card V * ∑ v : V, dIn v * dIn v := by
      calc
        Fintype.card V * (Fintype.card V * r * r) = (Fintype.card V * r) * (Fintype.card V * r) := by ring
        _ ≤ Fintype.card V * ∑ v : V, dIn v * dIn v := hCSNat
    exact Nat.le_of_mul_le_mul_left hMul hPos
  · have hSplit : ∑ p ∈ Arcs A, (Tset A p.1 p.2).card =
        ∑ u : V, ∑ v ∈ Out A u, (Out A u ∩ Out A v).card := by
      dsimp only [Arcs]
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [← Finset.sum_filter]
    rw [hSplit, Finset.mul_sum]
    have hEach : ∀ u : V, 2 * (∑ v ∈ Out A u, (Out A u ∩ Out A v).card) ≤ r * (r - 1) := by
      intro u
      let O := Out A u
      have hOcard : O.card = r := hOut u
      have h1 : ∑ v ∈ O, (O ∩ Out A v).card =
          ∑ v ∈ O, ∑ w ∈ O, if A v w then (1 : ℕ) else 0 := by
        refine Finset.sum_congr rfl (fun v _ => ?_)
        rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext w
        simp [Out, and_comm]
      have h2s : ∑ v ∈ O, (O ∩ Out A v).card =
          ∑ v ∈ O, ∑ w ∈ O, if A w v then (1 : ℕ) else 0 := by
        rw [h1, Finset.sum_comm]
      have hcomb : 2 * (∑ v ∈ O, (O ∩ Out A v).card) =
          ∑ v ∈ O, ∑ w ∈ O, ((if A v w then (1 : ℕ) else 0) + (if A w v then 1 else 0)) := by
        rw [two_mul]
        conv_lhs => rhs; rw [h2s]
        conv_lhs => lhs; rw [h1]
        simp only [← Finset.sum_add_distrib]
      rw [hcomb]
      have hle : ∑ v ∈ O, ∑ w ∈ O, ((if A v w then (1 : ℕ) else 0) + (if A w v then 1 else 0)) ≤
          ∑ v ∈ O, ∑ w ∈ O, if v = w then (0 : ℕ) else 1 := by
        refine Finset.sum_le_sum (fun v _ => Finset.sum_le_sum (fun w _ => ?_))
        by_cases heq : v = w
        · subst heq; simp [hloop v]
        · simp only [heq, ↓reduceIte]
          by_cases hvw : A v w
          · simp [hvw, hno2 v w hvw]
          · by_cases hwv : A w v <;> simp [hvw, hwv]
      have hdiag : (∑ v ∈ O, ∑ w ∈ O, if v = w then (0 : ℕ) else (1 : ℕ)) = r * (r - 1) := by
        have hsp : ∀ v ∈ O, (∑ w ∈ O, if v = w then (0 : ℕ) else 1) = r - 1 := by
          intro v hv
          have h1eq := Finset.sum_ite_eq O v (fun _ => (1 : ℕ))
          have hconst : (∑ _w ∈ O, (1 : ℕ)) = O.card := by simp
          have hcompl : (∑ w ∈ O, if v = w then (1 : ℕ) else 0) +
              (∑ w ∈ O, if v = w then (0 : ℕ) else 1) = ∑ _w ∈ O, (1 : ℕ) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl (fun w _ => by by_cases h : v = w <;> simp [h])
          rw [h1eq] at hcompl
          simp only [hv, ↓reduceIte, hconst, hOcard] at hcompl
          omega
        rw [Finset.sum_congr rfl hsp, Finset.sum_const, smul_eq_mul, hOcard]
      exact hle.trans hdiag.le
    calc
      ∑ u : V, 2 * ∑ v ∈ Out A u, (Out A u ∩ Out A v).card
        ≤ ∑ _u : V, r * (r - 1) := Finset.sum_le_sum (fun u _ => hEach u)
      _ = Fintype.card V * r * (r - 1) := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_assoc]
  · intro p hp
    rcases p with ⟨u, v⟩
    have huv : A u v := (Finset.mem_filter.mp hp).2
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact hno2 v x (Finset.mem_filter.mp hx1).2 (Finset.mem_filter.mp hx2).2
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      have hvx : A v x := (Finset.mem_filter.mp hx1).2
      have hxu : A x u := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx2).1).2
      exact hno3 u v x huv hvx hxu
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_sdiff.mp hx2).2 hx1
    · simp only [Finset.mem_union, not_or]
      refine ⟨⟨fun h => hloop v (Finset.mem_filter.mp h).2,
        fun h => hloop v (Finset.mem_filter.mp h).2⟩, ?_⟩
      intro h
      exact hno2 u v huv (Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).2
    · intro w hw
      have huw : A u w := (Finset.mem_filter.mp (Finset.mem_inter.mp hw).1).2
      have hvw : A v w := (Finset.mem_filter.mp (Finset.mem_inter.mp hw).2).2
      rw [Finset.disjoint_left]
      intro z hzw hz
      have hwz : A w z := (Finset.mem_filter.mp hzw).2
      rcases Finset.mem_insert.mp hz with hzv | hmem
      · rw [hzv] at hwz
        exact hno2 v w hvw hwz
      · rcases Finset.mem_union.mp hmem with hIn | hQ
        · exact hno3 v w z hvw hwz (Finset.mem_filter.mp hIn).2
        · exact hno3 u w z huw hwz (Finset.mem_filter.mp (Finset.mem_sdiff.mp hQ).1).2