import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Logic.Relation

namespace Conjectures.FiveFlow.SignPathDescentAux


private inductive SWalk {V E : Type} (t h : E → V) (p q : E → Prop) : V → V → List V → Prop
  | nil (x : V) : SWalk t h p q x x [x]
  | cons {x z y : V} {l : List V} (e : E)
      (he : (p e ∧ t e = x ∧ h e = z) ∨ (q e ∧ h e = x ∧ t e = z))
      (hw : SWalk t h p q z y l) : SWalk t h p q x y (x :: l)

private lemma swalk_of_rgen {V E : Type} {t h : E → V} {p q : E → Prop} {x y : V}
    (hr : Relation.ReflTransGen (fun u v => ∃ e, (p e ∧ t e = u ∧ h e = v) ∨ (q e ∧ h e = u ∧ t e = v)) x y) :
    ∃ l, SWalk t h p q x y l := by
  induction hr using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[y], SWalk.nil y⟩
  | @head a b hab _ ih =>
    rcases hab with ⟨e, he⟩
    rcases ih with ⟨l, hl⟩
    exact ⟨a :: l, SWalk.cons e he hl⟩

private lemma swalk_suffix {V E : Type} {t h : E → V} {p q : E → Prop}
    {x y z : V} {l : List V} (hw : SWalk t h p q x y l) (hz : z ∈ l) :
    ∃ l', SWalk t h p q z y l' ∧ l'.length ≤ l.length := by
  induction hw with
  | nil u =>
    simp only [List.mem_singleton] at hz
    subst hz
    exact ⟨[z], SWalk.nil z, le_rfl⟩
  | @cons a b y' l' e he hrest ih =>
    simp only [List.mem_cons] at hz
    rcases hz with rfl | hmem
    · exact ⟨z :: l', SWalk.cons e he hrest, le_rfl⟩
    · rcases ih hmem with ⟨l2, hw2, hlen⟩
      exact ⟨l2, hw2, hlen.trans (Nat.le_succ _)⟩

private lemma swalk_nodup {V E : Type} {t h : E → V} {p q : E → Prop} {x y : V}
    (hex : ∃ l, SWalk t h p q x y l) :
    ∃ l, SWalk t h p q x y l ∧ l.Nodup := by
  suffices ∀ n : ℕ, ∀ x y l, l.length = n → SWalk t h p q x y l →
      ∃ l', SWalk t h p q x y l' ∧ l'.Nodup ∧ l'.length ≤ l.length by
    rcases hex with ⟨l, hl⟩
    rcases this l.length x y l rfl hl with ⟨l', hw', hnd', _⟩
    exact ⟨l', hw', hnd'⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x y l hlen hw
    cases hw with
    | nil => exact ⟨[x], SWalk.nil x, by simp, le_rfl⟩
    | @cons _ b _ l' e he hrest =>
      simp only [List.length_cons] at hlen
      rcases ih l'.length (by omega) b y l' rfl hrest with ⟨l2, hw2, hnd2, hle2⟩
      by_cases hx2 : x ∈ l2
      · rcases swalk_suffix hw2 hx2 with ⟨l3, hw3, hle3⟩
        rcases ih l3.length (by omega) x y l3 rfl hw3 with ⟨l4, hw4, hnd4, hle4⟩
        exact ⟨l4, hw4, hnd4, by simp; omega⟩
      · exact ⟨x :: l2, SWalk.cons e he hw2, List.nodup_cons.mpr ⟨hx2, hnd2⟩, by simp; omega⟩

private lemma swalk_to_path {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {t h : E → V} {p q : E → Prop} {x y : V} {l : List V}
    (hw : SWalk t h p q x y l) (hnd : l.Nodup) :
    ∃ w : E → ℤ,
      (∀ e, w e = 0 ∨ (w e = 1 ∧ p e) ∨ (w e = -1 ∧ q e)) ∧
      (∀ v, (∑ e : E, ((if t e = v then w e else 0) - (if h e = v then w e else 0))) =
        (if x = v then 1 else 0) - (if y = v then 1 else 0)) ∧
      (∀ e, w e ≠ 0 → t e ∈ l ∧ h e ∈ l) := by
  induction hw with
  | nil u =>
    refine ⟨fun _ => 0, fun _ => Or.inl rfl, fun v => by simp, fun e he => (he rfl).elim⟩
  | @cons a b y' l' e he hrest ih =>
    have hnd_pair := List.nodup_cons.mp hnd
    have ha_not : a ∉ l' := hnd_pair.1
    rcases ih hnd_pair.2 with ⟨w', hw'_val, hw'_zi, hw'_supp⟩
    have hw'e0 : w' e = 0 := by
      by_contra hne
      have ⟨ht_in, hh_in⟩ := hw'_supp e hne
      rcases he with ⟨_, hte, _⟩ | ⟨_, hhe, _⟩
      · exact ha_not (hte ▸ ht_in)
      · exact ha_not (hhe ▸ hh_in)
    have hb_in : b ∈ l' := by
      cases hrest <;> simp
    rcases he with ⟨hpe, hte, hhe⟩ | ⟨hqe, hhe, hte⟩
    · let w : E → ℤ := fun e' => w' e' + if e' = e then 1 else 0
      refine ⟨w, ?_, ?_, ?_⟩
      · intro e'
        by_cases heq : e' = e
        · rw [heq]; right; left; exact ⟨by simp [w, hw'e0], hpe⟩
        · simpa [w, heq] using hw'_val e'
      · intro v
        have hsplit : (∑ e' : E, ((if t e' = v then w e' else 0) - (if h e' = v then w e' else 0))) =
            (∑ e' : E, ((if t e' = v then w' e' else 0) - (if h e' = v then w' e' else 0))) +
            (∑ e' : E, ((if t e' = v then (if e' = e then (1 : ℤ) else 0) else 0) -
                        (if h e' = v then (if e' = e then (1 : ℤ) else 0) else 0))) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun e' _ => ?_)
          simp only [w]
          split_ifs <;> omega
        have hdelta : (∑ e' : E, ((if t e' = v then (if e' = e then (1 : ℤ) else 0) else 0) -
                                  (if h e' = v then (if e' = e then (1 : ℤ) else 0) else 0))) =
            (if a = v then (1 : ℤ) else 0) - (if b = v then 1 else 0) := by
          rw [Finset.sum_eq_single e]
          · simp [hte, hhe]
          · intro e' _ hne; simp [hne]
          · intro hn; exact (hn (Finset.mem_univ e)).elim
        rw [hsplit, hw'_zi v, hdelta]
        omega
      · intro e' he'
        by_cases heq : e' = e
        · rw [heq, hte, hhe]
          exact ⟨List.mem_cons_self, List.mem_cons_of_mem a hb_in⟩
        · have hw'ne : w' e' ≠ 0 := by simpa [w, heq] using he'
          have ⟨ht', hh'⟩ := hw'_supp e' hw'ne
          exact ⟨List.mem_cons_of_mem a ht', List.mem_cons_of_mem a hh'⟩
    · let w : E → ℤ := fun e' => w' e' - if e' = e then 1 else 0
      refine ⟨w, ?_, ?_, ?_⟩
      · intro e'
        by_cases heq : e' = e
        · rw [heq]; right; right; exact ⟨by simp [w, hw'e0], hqe⟩
        · simpa [w, heq] using hw'_val e'
      · intro v
        have hsplit : (∑ e' : E, ((if t e' = v then w e' else 0) - (if h e' = v then w e' else 0))) =
            (∑ e' : E, ((if t e' = v then w' e' else 0) - (if h e' = v then w' e' else 0))) -
            (∑ e' : E, ((if t e' = v then (if e' = e then (1 : ℤ) else 0) else 0) -
                        (if h e' = v then (if e' = e then (1 : ℤ) else 0) else 0))) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl (fun e' _ => ?_)
          simp only [w]
          split_ifs <;> omega
        have hdelta : (∑ e' : E, ((if t e' = v then (if e' = e then (1 : ℤ) else 0) else 0) -
                                  (if h e' = v then (if e' = e then (1 : ℤ) else 0) else 0))) =
            (if b = v then (1 : ℤ) else 0) - (if a = v then 1 else 0) := by
          rw [Finset.sum_eq_single e]
          · simp [hte, hhe]
          · intro e' _ hne; simp [hne]
          · intro hn; exact (hn (Finset.mem_univ e)).elim
        rw [hsplit, hw'_zi v, hdelta]
        omega
      · intro e' he'
        by_cases heq : e' = e
        · rw [heq, hte, hhe]
          exact ⟨List.mem_cons_of_mem a hb_in, List.mem_cons_self⟩
        · have hw'ne : w' e' ≠ 0 := by simpa [w, heq] using he'
          have ⟨ht', hh'⟩ := hw'_supp e' hw'ne
          exact ⟨List.mem_cons_of_mem a ht', List.mem_cons_of_mem a hh'⟩

private lemma reach_to_path {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {t h : E → V} {p q : E → Prop} {x y : V}
    (hr : Relation.ReflTransGen (fun u v => ∃ e, (p e ∧ t e = u ∧ h e = v) ∨ (q e ∧ h e = u ∧ t e = v)) x y) :
    ∃ w : E → ℤ,
      (∀ e, w e = 0 ∨ (w e = 1 ∧ p e) ∨ (w e = -1 ∧ q e)) ∧
      (∀ v, (∑ e : E, ((if t e = v then w e else 0) - (if h e = v then w e else 0))) =
        (if x = v then 1 else 0) - (if y = v then 1 else 0)) := by
  rcases swalk_nodup (swalk_of_rgen hr) with ⟨l, hw, hnd⟩
  rcases swalk_to_path hw hnd with ⟨w, h1, h2, _⟩
  exact ⟨w, h1, h2⟩


theorem main :
    ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
      let ZI : (E → V) → (E → V) → (E → ℤ) → V → ℤ := fun t h f x => ∑ e, ((if t e = x then f e else 0) - (if h e = x then f e else 0))
      let Path : (E → Prop) → (E → Prop) → V → V → (E → ℤ) → Prop := fun p q x y w => (∀ e, w e = 0 ∨ (w e = 1 ∧ p e) ∨ (w e = -1 ∧ q e)) ∧ ∀ v, ZI t h w v = (if x = v then 1 else 0) - (if y = v then 1 else 0)
      (∀ r x, 0 < ZI t h r x → ∃ y w, ZI t h r y < 0 ∧ Path (fun e => 0 < r e) (fun e => r e < 0) x y w) := by
  classical
  intro V E _ _ _ _ t h ZI Path r x hxpos
  let p : E → Prop := fun e => 0 < r e
  let q : E → Prop := fun e => r e < 0
  let Arc : V → V → Prop := fun u v => ∃ e, (p e ∧ t e = u ∧ h e = v) ∨ (q e ∧ h e = u ∧ t e = v)
  let Reach : V → V → Prop := Relation.ReflTransGen Arc
  let S : Finset V := Finset.univ.filter (fun v => Reach x v)
  have hxS : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ x, Relation.ReflTransGen.refl⟩
  have hsum_le : (∑ v ∈ S, ZI t h r v) ≤ 0 := by
    dsimp only [ZI]
    rw [Finset.sum_comm]
    have hterm : ∀ e : E, (∑ v ∈ S, ((if t e = v then r e else 0) - (if h e = v then r e else 0))) ≤ 0 := by
      intro e
      rw [Finset.sum_sub_distrib]
      have ht : (∑ v ∈ S, if t e = v then r e else 0) = if t e ∈ S then r e else 0 := by
        by_cases hm : t e ∈ S
        · simp only [hm, ite_true]
          rw [Finset.sum_eq_single (t e)]
          · simp
          · intro v _ hne; simp [Ne.symm hne]
          · intro hn; exact (hn hm).elim
        · simp only [hm, ite_false]
          refine Finset.sum_eq_zero (fun v hv => ?_)
          have hne : t e ≠ v := fun heq => hm (heq ▸ hv)
          simp [hne]
      have hh : (∑ v ∈ S, if h e = v then r e else 0) = if h e ∈ S then r e else 0 := by
        by_cases hm : h e ∈ S
        · simp only [hm, ite_true]
          rw [Finset.sum_eq_single (h e)]
          · simp
          · intro v _ hne; simp [Ne.symm hne]
          · intro hn; exact (hn hm).elim
        · simp only [hm, ite_false]
          refine Finset.sum_eq_zero (fun v hv => ?_)
          have hne : h e ≠ v := fun heq => hm (heq ▸ hv)
          simp [hne]
      rw [ht, hh]
      by_cases h1 : t e ∈ S <;> by_cases h2 : h e ∈ S
      · simp [h1, h2]
      · simp only [h1, h2, ite_true, ite_false, sub_zero]
        by_contra hgt
        have hpos : 0 < r e := by omega
        have hr1 : Reach x (t e) := (Finset.mem_filter.mp h1).2
        have hr2 : Reach x (h e) := Relation.ReflTransGen.tail hr1 ⟨e, Or.inl ⟨hpos, rfl, rfl⟩⟩
        exact h2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr2⟩)
      · simp only [h1, h2, ite_true, ite_false, zero_sub]
        by_contra hgt
        have hneg : r e < 0 := by omega
        have hr2 : Reach x (h e) := (Finset.mem_filter.mp h2).2
        have hr1 : Reach x (t e) := Relation.ReflTransGen.tail hr2 ⟨e, Or.inr ⟨hneg, rfl, rfl⟩⟩
        exact h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr1⟩)
      · simp [h1, h2]
    have hle : (∑ e : E, ∑ v ∈ S, ((if t e = v then r e else 0) - (if h e = v then r e else 0))) ≤
        ∑ _e : E, (0 : ℤ) := Finset.sum_le_sum (fun e _ => hterm e)
    simpa using hle
  have hy_ex : ∃ y ∈ S, ZI t h r y < 0 := by
    by_contra hno
    simp only [not_exists, not_and, not_lt] at hno
    have hgt : (0 : ℤ) < ∑ v ∈ S, ZI t h r v := by
      have h1 : (∑ _v ∈ S, (0 : ℤ)) < ∑ v ∈ S, ZI t h r v :=
        Finset.sum_lt_sum (fun v hv => hno v hv) ⟨x, hxS, hxpos⟩
      simpa using h1
    omega
  rcases hy_ex with ⟨y, hyS, hyneg⟩
  have hxy : Reach x y := (Finset.mem_filter.mp hyS).2
  rcases reach_to_path hxy with ⟨w, hw1, hw2⟩
  exact ⟨y, w, hyneg, hw1, hw2⟩

end Conjectures.FiveFlow.SignPathDescentAux

theorem Conjectures.FiveFlow.SignPathDescent : (by
  classical
  exact ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
    let ZI : (E → V) → (E → V) → (E → ℤ) → V → ℤ := fun t h f x => ∑ e, ((if t e = x then f e else 0) - (if h e = x then f e else 0))
    let Path : (E → Prop) → (E → Prop) → V → V → (E → ℤ) → Prop := fun p q x y w => (∀ e, w e = 0 ∨ (w e = 1 ∧ p e) ∨ (w e = -1 ∧ q e)) ∧ ∀ v, ZI t h w v = (if x = v then 1 else 0) - (if y = v then 1 else 0)
    (∀ r x, 0 < ZI t h r x → ∃ y w, ZI t h r y < 0 ∧ Path (fun e => 0 < r e) (fun e => r e < 0) x y w)) := by
  classical
  exact Conjectures.FiveFlow.SignPathDescentAux.main
