import Mathlib

theorem Conjectures.Goldbach.Gs06SparseAnchor : (by
  classical
  exact
    let A := fun i : ℕ => (Nat.rec (motive := fun _ => ℕ × ℕ) (1,1) (fun _ z => (z.2,2*z.2+z.1)) i).1
    let V := fun S : Finset ℕ => ∑ i ∈ S, A i
    let H := fun k n : ℕ => ((Finset.Icc 1 k).powersetCard 5).filter (fun S =>
      5≤V S ∧ V S<2^k/2 ∧ Nat.Prime (V S) ∧ Nat.Prime (n-V S))
    ∀ k n : ℕ,
      let F := H k n
      let d := fun i : ℕ => (F.filter (fun S => i∈S)).card
      (∃ S∈F, (∑ i∈S,d i)<F.card+4) → ∃ S∈F, ∃ T∈F, Disjoint S T ∧ V S≠V T) := by
  classical
  intro A V H k n F d h
  obtain ⟨S,hS,hs⟩ := h
  have info : ∀ U ∈ F, U ⊆ Finset.Icc 1 k ∧ U.card = 5 :=
    fun U hu => Finset.mem_powersetCard.mp (Finset.mem_filter.mp hu).1
  have ex : ∃ T ∈ F, Disjoint S T := by
    by_contra! bad
    have eq : (∑ i ∈ S, d i) = ∑ T ∈ F, (S.filter fun i => i ∈ T).card := by
      simp only [d, Finset.card_filter]
      rw [Finset.sum_comm]
    rw [eq, ← Finset.add_sum_erase F _ hS] at hs
    have self : (S.filter fun i => i ∈ S) = S := by ext; simp
    rw [self, (info S hS).2] at hs
    have lb : ∑ T ∈ F.erase S, 1 ≤ ∑ T ∈ F.erase S, (S.filter fun i => i ∈ T).card := by
      apply Finset.sum_le_sum
      intro T ht
      obtain ⟨i,hi,hj⟩ := Finset.not_disjoint_iff.mp (bad T (Finset.mem_of_mem_erase ht))
      exact Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,hj⟩⟩
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hS] at lb
    omega
  obtain ⟨T,hT,hd⟩ := ex
  refine ⟨S,hS,T,hT,hd,?_⟩
  have recu (i : ℕ) : A (i+2) = 2 * A (i+1) + A i := by rfl
  have bound (m : ℕ) : (∑ i ∈ Finset.range m, A i) ≤ A m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      cases m with
      | zero => change 0 + 1 ≤ 1; omega
      | succ j => rw [recu]; omega
  have ns : S.Nonempty := Finset.card_pos.mp (by rw [(info S hS).2]; decide)
  have nt : T.Nonempty := Finset.card_pos.mp (by rw [(info T hT).2]; decide)
  have cmp (U W : Finset ℕ) (hu : U ∈ F) (u : U.Nonempty) (v : W.Nonempty)
      (lt : U.max' u < W.max' v) : V U < V W := by
    have sub : insert 0 U ⊆ Finset.range (W.max' v) := by
      intro i hi
      apply Finset.mem_range.mpr
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact lt_of_le_of_lt (Nat.zero_le _) lt
      · exact lt_of_le_of_lt (Finset.le_max' U i hi) lt
    have nz : 0 ∉ U := fun h0 => by
      have := (Finset.mem_Icc.mp ((info U hu).1 h0)).1
      omega
    have le := Finset.sum_le_sum_of_subset sub (f := A)
    rw [Finset.sum_insert nz] at le
    have last : A (W.max' v) ≤ ∑ i ∈ W, A i :=
      Finset.single_le_sum (f := A) (fun _ _ => Nat.zero_le _) (Finset.max'_mem W v)
    have a0 : A 0 = 1 := rfl
    unfold V
    have := bound (W.max' v)
    omega
  rcases lt_trichotomy (S.max' ns) (T.max' nt) with l | e | r
  · exact (cmp S T hS ns nt l).ne
  · exact (Finset.disjoint_left.mp hd (Finset.max'_mem S ns) (e.symm ▸ Finset.max'_mem T nt)).elim
  · exact (cmp T S hT nt ns r).ne'
