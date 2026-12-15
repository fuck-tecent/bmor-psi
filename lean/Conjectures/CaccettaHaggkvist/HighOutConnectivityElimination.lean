import Mathlib
import Conjectures.CaccettaHaggkvist.CeilingCounterexample

-- Apply the proved ceiling counterexample theorem, then expand the out-balls
-- up to the last radius avoiding all incoming neighbors of the center.

theorem Conjectures.CaccettaHaggkvist.HighOutConnectivityElimination : (by
  classical
  exact ∀ (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
    let Frontier : Rel → Finset V → Finset V := fun A X => Finset.univ.filter (fun y => y ∉ X ∧ ∃ x ∈ X, A x y)
    let Cycle : Rel → ℕ → Prop := fun A m => ∃ f : Fin m → V, Function.Injective f ∧ ∀ i, A (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
    let Prem : Rel → ℕ → Prop := fun A r => 0 < r ∧ (∀ i, ¬ A i i) ∧ ∀ i, r ≤ (Out A i).card
    let Target : Rel → ℕ → Prop := fun A r => ∃ m, 2 ≤ m ∧ m ≤ (Fintype.card V + r - 1) / r ∧ Cycle A m
    (∀ A r, Prem A r →
      (∀ X : Finset V, X.Nonempty → X ∪ Frontier A X ≠ Finset.univ → r ≤ (Frontier A X).card) →
      Target A r)) := by
  classical
  intro V _ _ Rel Out Frontier Cycle Prem Target A r p expand
  by_contra fail
  let k := (Fintype.card V + r - 1) / r
  obtain ⟨hk, hn, avoid, _⟩ :=
    Conjectures.CaccettaHaggkvist.CeilingCounterexample k V A r p rfl fail
  let In := fun x : V => Finset.univ.filter (fun y => A y x)
  obtain ⟨v,hv⟩ : ∃ v, r ≤ (In v).card := by
    by_contra! h
    have dup : ∑ v, (In v).card = ∑ v, (Out A v).card := by
      simp only [In, Out, Finset.card_filter]
      exact Finset.sum_comm
    exact (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ =>
      (h i).trans_le (p.2.2 i))).ne dup
  let W := fun (m : ℕ) (x y : V) =>
    ∃ f : ℕ → V, f 0 = x ∧ f m = y ∧ ∀ i < m, A (f i) (f (i + 1))
  have refl (x : V) : W 0 x x := ⟨fun _ => x, rfl, rfl, by simp⟩
  have step {x y z : V} {m : ℕ} (w : W m x y) (a : A y z) : W (m+1) x z := by
    obtain ⟨f, h0, hm, ht⟩ := w
    refine ⟨fun i => if i ≤ m then f i else z, by simp [h0], by simp, ?_⟩
    intro i hi
    by_cases l : i < m
    · simp only [ite_eq_left l.le, ite_eq_left (Nat.succ_le_iff.mpr l)]
      exact ht i l
    · obtain rfl : i = m := by omega
      simp [hm, a]
  let B := fun n : ℕ => Finset.univ.filter (fun y => ∃ m ≤ n, W m v y)
  have inside (n : ℕ) : v ∈ B n := Finset.mem_filter.mpr ⟨Finset.mem_univ _,0,Nat.zero_le _,refl v⟩
  have sep (n : ℕ) (l : n < k) : Disjoint (B n) (In v) := by
    refine Finset.disjoint_left.mpr ?_
    intro u hu h
    obtain ⟨m,hm,w⟩ := (Finset.mem_filter.mp hu).2
    exact avoid v (m+1) (by omega) (by omega) (step w (Finset.mem_filter.mp h).2)
  have grow (n : ℕ) (l : n < k) : 1 + n*r ≤ (B n).card := by
    induction n with
    | zero => simpa using Finset.card_pos.mpr (show (B 0).Nonempty from ⟨_,inside 0⟩)
    | succ n ih =>
      have sub : B n ∪ Frontier A (B n) ⊆ B (n+1) := by
        intro u hu
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
        rcases Finset.mem_union.mp hu with hu | hu
        · obtain ⟨m,hm,w⟩ := (Finset.mem_filter.mp hu).2
          exact ⟨m, by omega, w⟩
        · obtain ⟨x,hx,ax⟩ := (Finset.mem_filter.mp hu).2.2
          obtain ⟨m,hm,w⟩ := (Finset.mem_filter.mp hx).2
          exact ⟨m+1,by omega,step w ax⟩
      have more := expand (B n) ⟨_,inside n⟩ (by
        intro all
        obtain ⟨u,hu⟩ := Finset.card_pos.mp (lt_of_lt_of_le p.1 hv)
        exact Finset.disjoint_left.mp (sep _ l) (sub (all.symm ▸ Finset.mem_univ u)) hu)
      have dis : Disjoint (B n) (Frontier A (B n)) :=
        Finset.disjoint_left.mpr fun u hu hu' => (Finset.mem_filter.mp hu').2.1 hu
      have total := Finset.card_le_card sub
      rw [Finset.card_union_of_disjoint dis] at total
      specialize ih (by omega)
      rw [Nat.succ_mul]
      omega
  have last := grow (k-1) (by omega)
  have cap := Finset.card_le_univ (B (k-1) ∪ In v)
  rw [Finset.card_union_of_disjoint (sep _ (by omega))] at cap
  rw [show k = k-1+1 by omega, Nat.succ_mul] at hn
  omega
