import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Logic.Relation
import Mathlib.Tactic.Ring

namespace Conjectures.FiveFlow.SafePathRepairAux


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
      let K : Type := ZMod 5
      let BI : (E → V) → (E → V) → (E → K) → V → K := fun t h f x => ∑ e, ((if t e = x then f e else 0) - (if h e = x then f e else 0))
      let Circ : (E → V) → (E → V) → (E → K) → Prop := fun t h f => ∀ v, BI t h f v = 0
      let Full : (E → V) → (E → V) → Prop := fun t h => ∃ f, Circ t h f ∧ ∀ e, f e ≠ 0
      let Arc : (E → Prop) → (E → Prop) → V → V → Prop := fun p q x y => ∃ e, (p e ∧ t e = x ∧ h e = y) ∨ (q e ∧ h e = x ∧ t e = y)
      let Reach : (E → Prop) → (E → Prop) → V → V → Prop := fun p q => Relation.ReflTransGen (Arc p q)
      let Private : E → (E → K) → Prop := fun d f => Circ t h f ∧ ∀ e, (f e = 0 ↔ e = d)
      let Safe : E → (E → K) → K → E → Prop := fun d f a e => e ≠ d ∧ f e + a ≠ 0
      let Free : E → (E → K) → K → V → V → Prop := fun d f a => Reach (Safe d f a) (Safe d f (-a))
      (∀ d f a, Private d f → a ≠ 0 → Free d f a (h d) (t d) → Full t h) := by
  intro V E _ _ _ _ t h K BI Circ Full Arc Reach Private Safe Free d f a ⟨hCirc, hPriv⟩ ha0 hFree
  rcases reach_to_path hFree with ⟨w, hw_val, hw_zi⟩
  have hwd0 : w d = 0 := by
    rcases hw_val d with h0 | ⟨_, hne, _⟩ | ⟨_, hne, _⟩
    · exact h0
    · exact (hne rfl).elim
    · exact (hne rfl).elim
  let c : E → ℤ := fun e => w e + if e = d then 1 else 0
  have hc_zi : ∀ v : V, (∑ e : E, ((if t e = v then c e else 0) - (if h e = v then c e else 0))) = 0 := by
    intro v
    have hsplit : (∑ e : E, ((if t e = v then c e else 0) - (if h e = v then c e else 0))) =
        (∑ e : E, ((if t e = v then w e else 0) - (if h e = v then w e else 0))) +
        (∑ e : E, ((if t e = v then (if e = d then (1 : ℤ) else 0) else 0) -
                   (if h e = v then (if e = d then (1 : ℤ) else 0) else 0))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun e _ => ?_)
      simp only [c]
      split_ifs <;> omega
    have hdelta : (∑ e : E, ((if t e = v then (if e = d then (1 : ℤ) else 0) else 0) -
                             (if h e = v then (if e = d then (1 : ℤ) else 0) else 0))) =
        (if t d = v then (1 : ℤ) else 0) - (if h d = v then 1 else 0) := by
      rw [Finset.sum_eq_single d]
      · simp
      · intro e _ hne; simp [hne]
      · intro hn; exact (hn (Finset.mem_univ d)).elim
    rw [hsplit, hw_zi v, hdelta]
    omega
  have hcK : ∀ v : V, BI t h (fun e => (c e : K)) v = 0 := by
    intro v
    have h0 := congrArg (Int.cast (R := K)) (hc_zi v)
    simpa [BI, Int.cast_sum, Int.cast_sub, apply_ite (Int.cast (R := K))] using h0
  let g : E → K := fun e => f e + a * (c e : K)
  refine ⟨g, ?_, ?_⟩
  · intro v
    have hsplit : BI t h g v = BI t h f v + a * BI t h (fun e => (c e : K)) v := by
      simp only [BI, g, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun e _ => ?_)
      split_ifs <;> ring
    rw [hsplit, hCirc v, hcK v, mul_zero, add_zero]
  · intro e
    by_cases hed : e = d
    · rw [hed]
      have hfd0 : f d = 0 := (hPriv d).mpr rfl
      have hcd : c d = 1 := by simp [c, hwd0]
      simp [g, hfd0, hcd, ha0]
    · have hce : c e = w e := by simp [c, hed]
      rcases hw_val e with h0 | ⟨h1, _, hsafe⟩ | ⟨hm1, _, hsafe⟩
      · have hge : g e = f e := by simp [g, hce, h0]
        rw [hge]
        exact mt (hPriv e).mp hed
      · have hge : g e = f e + a := by simp [g, hce, h1]
        rw [hge]
        exact hsafe
      · have hge : g e = f e + (-a) := by simp [g, hce, hm1]
        rw [hge]
        exact hsafe

end Conjectures.FiveFlow.SafePathRepairAux

theorem Conjectures.FiveFlow.SafePathRepair : (by
  classical
  exact ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
    let K : Type := ZMod 5
    let BI : (E → V) → (E → V) → (E → K) → V → K := fun t h f x => ∑ e, ((if t e = x then f e else 0) - (if h e = x then f e else 0))
    let Circ : (E → V) → (E → V) → (E → K) → Prop := fun t h f => ∀ v, BI t h f v = 0
    let Full : (E → V) → (E → V) → Prop := fun t h => ∃ f, Circ t h f ∧ ∀ e, f e ≠ 0
    let Arc : (E → Prop) → (E → Prop) → V → V → Prop := fun p q x y => ∃ e, (p e ∧ t e = x ∧ h e = y) ∨ (q e ∧ h e = x ∧ t e = y)
    let Reach : (E → Prop) → (E → Prop) → V → V → Prop := fun p q => Relation.ReflTransGen (Arc p q)
    let Private : E → (E → K) → Prop := fun d f => Circ t h f ∧ ∀ e, (f e = 0 ↔ e = d)
    let Safe : E → (E → K) → K → E → Prop := fun d f a e => e ≠ d ∧ f e + a ≠ 0
    let Free : E → (E → K) → K → V → V → Prop := fun d f a => Reach (Safe d f a) (Safe d f (-a))
    (∀ d f a, Private d f → a ≠ 0 → Free d f a (h d) (t d) → Full t h)) := by
  classical
  exact Conjectures.FiveFlow.SafePathRepairAux.main
