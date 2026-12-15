import Mathlib
import Conjectures.CaccettaHaggkvist.FeedbackArcLowerBound
import Conjectures.CaccettaHaggkvist.CycleExtraction

-- Use the community feedback-set lower bound. Count the ordered pairs
-- by their missing, occurring, reversed, and diagonal cases.

theorem Conjectures.CaccettaHaggkvist.CssThresholdConditionalEliminator : (by
  classical
  let CssHalf : Prop :=
    ∀ (V : Type) [Fintype V] [Nonempty V],
      let Rel : Type := V → V → Prop
      let Walk : Rel → ℕ → V → V → Prop := fun A m u v => ∃ f : ℕ → V, f 0 = u ∧ f m = v ∧ ∀ i < m, A (f i) (f (i + 1))
      let Cycle : Rel → ℕ → Prop := fun A m => ∃ f : Fin m → V, Function.Injective f ∧ ∀ i, A (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
      let Arcs : Rel → Finset (V × V) := fun A => Finset.univ.filter (fun p : V × V => A p.1 p.2)
      let NonEdges : Rel → ℕ := fun A => (Finset.univ.filter (fun p : V × V => p.1 ≠ p.2 ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1)).card
      let Acyclic : Rel → Prop := fun B => ∀ v m, 0 < m → ¬ Walk B m v v
      let FeedbackSet : Rel → Finset (V × V) → Prop := fun A F => F ⊆ Arcs A ∧ Acyclic (fun u v => A u v ∧ (u, v) ∉ F)
      ∀ A, (∀ i, ¬ A i i) → ¬ Cycle A 2 → ¬ Cycle A 3 →
        ∃ F : Finset (V × V), FeedbackSet A F ∧ 4 * F.card ≤ NonEdges A
  exact CssHalf →
    ∀ (V : Type) [Fintype V] [Nonempty V],
      let Rel : Type := V → V → Prop
      let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
      let Cycle : Rel → ℕ → Prop := fun A m => ∃ f : Fin m → V, Function.Injective f ∧ ∀ i, A (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
      let Prem : Rel → ℕ → Prop := fun A r => 0 < r ∧ (∀ i, ¬ A i i) ∧ ∀ i, r ≤ (Out A i).card
      ∀ A r, Prem A r → Fintype.card V * Fintype.card V < 2 * r * r + 2 * r * Fintype.card V + 2 * r + Fintype.card V →
        Cycle A 2 ∨ Cycle A 3) := by
  classical
  intro CssHalf css V instV neV Rel Out Cycle Prem A r prem threshold
  by_contra h
  obtain ⟨F, hF, hi⟩ := css V A prem.2.1 (fun e => h (Or.inl e)) (fun e => h (Or.inr e))
  have lo := Conjectures.CaccettaHaggkvist.FeedbackArcLowerBound V A r F prem hF
  let edge := fun x y : V => if A x y then (1:ℕ) else 0
  let gap := fun x y : V => if x ≠ y ∧ ¬ A x y ∧ ¬ A y x then (1:ℕ) else 0
  have many : Fintype.card V * r ≤ ∑ x, ∑ y, edge x y := by
    calc
      _ = ∑ _x : V, r := by simp
      _ ≤ _ := Finset.sum_le_sum fun x _ => by simpa [edge, Out] using prem.2.2 x
  have gaps : 4 * F.card ≤ ∑ x, ∑ y, gap x y := by
    change 4 * F.card ≤ (Finset.univ.filter
      (fun p : V × V => p.1 ≠ p.2 ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1)).card at hi
    rw [Finset.card_filter, Fintype.sum_prod_type] at hi
    exact hi
  have total : (∑ x, ∑ y, (gap x y + edge x y + edge y x + if x = y then 1 else 0))
      = Fintype.card V * Fintype.card V := by
    have single (x y : V) : gap x y + edge x y + edge y x + (if x = y then 1 else 0) = 1 := by
      by_cases he : x = y
      · subst y
        simp [edge, gap, prem.2.1 x]
      have two : ¬ (A x y ∧ A y x) := by
        rintro ⟨e, f⟩
        obtain ⟨m,hm,hm',_,c⟩ :=
          (Conjectures.CaccettaHaggkvist.CycleExtraction 2 V A prem.2.1).2 x y 1 e
            ⟨fun i => if i = 0 then y else x, rfl, rfl,
              fun i hi => by obtain rfl : i = 0 := by omega
                             exact f⟩
        obtain rfl : m = 2 := by omega
        exact h (Or.inl c)
      by_cases a : A x y <;> by_cases b : A y x <;> simp_all [gap, edge]
    simp [single]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at total
  rw [show (∑ x, ∑ y, edge y x) = ∑ x, ∑ y, edge x y from Finset.sum_comm] at total
  nlinarith
