import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Logic.Relation
import Mathlib.Algebra.Order.Group.Abs

namespace Conjectures.FiveFlow.IndependentPivotsAux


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
      (∀ e, w e = 0 ∨ (w e = 1 ∧ p e ∧ t e ≠ h e) ∨ (w e = -1 ∧ q e ∧ t e ≠ h e)) ∧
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
    have hab_ne : a ≠ b := fun h => ha_not (h ▸ hb_in)
    rcases he with ⟨hpe, hte, hhe⟩ | ⟨hqe, hhe, hte⟩
    · have hloop : t e ≠ h e := by rw [hte, hhe]; exact hab_ne
      let w : E → ℤ := fun e' => w' e' + if e' = e then 1 else 0
      refine ⟨w, ?_, ?_, ?_⟩
      · intro e'
        by_cases heq : e' = e
        · rw [heq]; right; left; exact ⟨by simp [w, hw'e0], hpe, hloop⟩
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
    · have hloop : t e ≠ h e := by rw [hte, hhe]; exact hab_ne.symm
      let w : E → ℤ := fun e' => w' e' - if e' = e then 1 else 0
      refine ⟨w, ?_, ?_, ?_⟩
      · intro e'
        by_cases heq : e' = e
        · rw [heq]; right; right; exact ⟨by simp [w, hw'e0], hqe, hloop⟩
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


theorem main :
    ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
      let ZI : (E → V) → (E → V) → (E → ℤ) → V → ℤ := fun t h f x => ∑ e, ((if t e = x then f e else 0) - (if h e = x then f e else 0))
      let Cut : (E → V) → (E → V) → Finset V → Finset E := fun t h S => Finset.univ.filter (fun e => ¬(t e ∈ S ↔ h e ∈ S))
      let Closed : (E → V) → (E → V) → Prop := fun t h => ∀ S, (Cut t h S).card ≠ 1
      let Cycle : E → (E → ℤ) → Prop := fun d u => u d = 1 ∧ (∀ e, |u e| ≤ 1 ∧ (t e = h e → u e = 0)) ∧ ∀ x, ZI t h u x = 0
      (Closed t h → (∀ S, (Cut t h S).card ≠ 2) → ∀ d b, d ≠ b → t d ≠ h d → ∃ u, Cycle d u ∧ u b = 0) := by
  classical
  intro V E _ _ _ _ t h ZI Cut Closed Cycle hClosed hNo2 d b hdb hloopd
  let p : E → Prop := fun e => e ≠ d ∧ e ≠ b ∧ t e ≠ h e
  let Arc : V → V → Prop := fun u v => ∃ e, (p e ∧ t e = u ∧ h e = v) ∨ (p e ∧ h e = u ∧ t e = v)
  let Reach : V → V → Prop := Relation.ReflTransGen Arc
  let S : Finset V := Finset.univ.filter (fun v => Reach (h d) v)
  have hhdS : h d ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
  have htdS : t d ∈ S := by
    by_contra htd_not
    have hd_cut : d ∈ Cut t h S := by
      simp only [Cut, Finset.mem_filter, Finset.mem_univ, true_and]
      intro hiff
      exact htd_not (hiff.mpr hhdS)
    have hsub : Cut t h S ⊆ {d, b} := by
      intro e he
      by_contra hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have hcut_e : ¬ (t e ∈ S ↔ h e ∈ S) := (Finset.mem_filter.mp he).2
      have hne_end : t e ≠ h e := fun heq => hcut_e (by rw [heq])
      have hpe : p e := ⟨hnot.1, hnot.2, hne_end⟩
      by_cases ht_in : t e ∈ S
      · have hh_not : h e ∉ S := fun hh_in => hcut_e ⟨fun _ => hh_in, fun _ => ht_in⟩
        have hr1 : Reach (h d) (t e) := (Finset.mem_filter.mp ht_in).2
        have hr2 : Reach (h d) (h e) := Relation.ReflTransGen.tail hr1 ⟨e, Or.inl ⟨hpe, rfl, rfl⟩⟩
        exact hh_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr2⟩)
      · have hh_in : h e ∈ S := by
          by_contra hh_not
          exact hcut_e ⟨fun h => (ht_in h).elim, fun h => (hh_not h).elim⟩
        have hr1 : Reach (h d) (h e) := (Finset.mem_filter.mp hh_in).2
        have hr2 : Reach (h d) (t e) := Relation.ReflTransGen.tail hr1 ⟨e, Or.inr ⟨hpe, rfl, rfl⟩⟩
        exact ht_in (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr2⟩)
    have hle2 : (Cut t h S).card ≤ 2 := (Finset.card_le_card hsub).trans (Finset.card_le_two)
    have hge1 : 1 ≤ (Cut t h S).card := Finset.card_pos.mpr ⟨d, hd_cut⟩
    have hne1 := hClosed S
    have hne2 := hNo2 S
    omega
  have hreach : Reach (h d) (t d) := (Finset.mem_filter.mp htdS).2
  rcases swalk_nodup (swalk_of_rgen hreach) with ⟨l, hw, hnd⟩
  rcases swalk_to_path hw hnd with ⟨w, hw_val, hw_zi, _⟩
  have hwd0 : w d = 0 := by
    rcases hw_val d with h0 | ⟨_, ⟨hne, _, _⟩, _⟩ | ⟨_, ⟨hne, _, _⟩, _⟩
    · exact h0
    · exact (hne rfl).elim
    · exact (hne rfl).elim
  have hwb0 : w b = 0 := by
    rcases hw_val b with h0 | ⟨_, ⟨_, hne, _⟩, _⟩ | ⟨_, ⟨_, hne, _⟩, _⟩
    · exact h0
    · exact (hne rfl).elim
    · exact (hne rfl).elim
  let u : E → ℤ := fun e => w e + if e = d then 1 else 0
  refine ⟨u, ⟨by simp [u, hwd0], ?_, ?_⟩, by simp [u, hwb0, hdb.symm]⟩
  · intro e
    by_cases hed : e = d
    · rw [hed]
      have hud : u d = 1 := by simp [u, hwd0]
      refine ⟨by rw [hud]; decide, fun hlp => (hloopd hlp).elim⟩
    · have hue : u e = w e := by simp [u, hed]
      rw [hue]
      rcases hw_val e with h0 | ⟨h1, _, hne⟩ | ⟨hm1, _, hne⟩
      · exact ⟨by rw [h0]; decide, fun _ => h0⟩
      · exact ⟨by rw [h1]; decide, fun hlp => (hne hlp).elim⟩
      · exact ⟨by rw [hm1]; decide, fun hlp => (hne hlp).elim⟩
  · intro x
    have hsplit : ZI t h u x =
        (∑ e : E, ((if t e = x then w e else 0) - (if h e = x then w e else 0))) +
        (∑ e : E, ((if t e = x then (if e = d then (1 : ℤ) else 0) else 0) -
                   (if h e = x then (if e = d then (1 : ℤ) else 0) else 0))) := by
      dsimp only [ZI, u]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun e _ => ?_)
      split_ifs <;> omega
    have hdelta : (∑ e : E, ((if t e = x then (if e = d then (1 : ℤ) else 0) else 0) -
                             (if h e = x then (if e = d then (1 : ℤ) else 0) else 0))) =
        (if t d = x then (1 : ℤ) else 0) - (if h d = x then 1 else 0) := by
      rw [Finset.sum_eq_single d]
      · simp
      · intro e _ hed; simp [hed]
      · intro hn; exact (hn (Finset.mem_univ d)).elim
    rw [hsplit, hw_zi x, hdelta]
    omega

end Conjectures.FiveFlow.IndependentPivotsAux

theorem Conjectures.FiveFlow.IndependentPivots : (by
  classical
  exact ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
    let ZI : (E → V) → (E → V) → (E → ℤ) → V → ℤ := fun t h f x => ∑ e, ((if t e = x then f e else 0) - (if h e = x then f e else 0))
    let Cut : (E → V) → (E → V) → Finset V → Finset E := fun t h S => Finset.univ.filter (fun e => ¬(t e ∈ S ↔ h e ∈ S))
    let Closed : (E → V) → (E → V) → Prop := fun t h => ∀ S, (Cut t h S).card ≠ 1
    let Cycle : E → (E → ℤ) → Prop := fun d u => u d = 1 ∧ (∀ e, |u e| ≤ 1 ∧ (t e = h e → u e = 0)) ∧ ∀ x, ZI t h u x = 0
    (Closed t h → (∀ S, (Cut t h S).card ≠ 2) → ∀ d b, d ≠ b → t d ≠ h d → ∃ u, Cycle d u ∧ u b = 0)) := by
  classical
  exact Conjectures.FiveFlow.IndependentPivotsAux.main
