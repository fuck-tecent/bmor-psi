import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Logic.Relation
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Int

namespace Conjectures.FiveFlow.OneExceptionTransferAux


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


private lemma swalk_to_rgen {V E : Type} {t h : E → V} {p q p' q' : E → Prop} {x y : V} {l : List V}
    (hw : SWalk t h p q x y l)
    (hp : ∀ {u v} (e : E), (p e ∧ t e = u ∧ h e = v) → (p' e ∧ t e = u ∧ h e = v))
    (hq : ∀ {u v} (e : E), (q e ∧ h e = u ∧ t e = v) → (q' e ∧ h e = u ∧ t e = v)) :
    Relation.ReflTransGen (fun u v => ∃ e, (p' e ∧ t e = u ∧ h e = v) ∨ (q' e ∧ h e = u ∧ t e = v)) x y := by
  induction hw with
  | nil u => exact Relation.ReflTransGen.refl
  | @cons a b y' l' e he hrest ih =>
    refine Relation.ReflTransGen.head ?_ ih
    rcases he with h1 | h2
    · exact ⟨e, Or.inl (hp e h1)⟩
    · exact ⟨e, Or.inr (hq e h2)⟩

private lemma rgen_of_path {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {t h : E → V} {p q : E → Prop} {x y : V} {w : E → ℤ}
    (hw_val : ∀ e, w e = 0 ∨ (w e = 1 ∧ p e) ∨ (w e = -1 ∧ q e))
    (hw_zi : ∀ v, (∑ e : E, ((if t e = v then w e else 0) - (if h e = v then w e else 0))) =
      (if x = v then 1 else 0) - (if y = v then 1 else 0)) :
    Relation.ReflTransGen (fun u v => ∃ e, (p e ∧ t e = u ∧ h e = v) ∨ (q e ∧ h e = u ∧ t e = v)) x y := by
  classical
  let Arc : V → V → Prop := fun u v => ∃ e, (p e ∧ t e = u ∧ h e = v) ∨ (q e ∧ h e = u ∧ t e = v)
  let Reach : V → V → Prop := Relation.ReflTransGen Arc
  let S : Finset V := Finset.univ.filter (fun v => Reach x v)
  have hxS : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ x, Relation.ReflTransGen.refl⟩
  by_contra hy_not
  have hyS : y ∉ S := fun hm => hy_not (Finset.mem_filter.mp hm).2
  have hsum1 : (∑ v ∈ S, ((if x = v then (1 : ℤ) else 0) - (if y = v then 1 else 0))) = 1 := by
    rw [Finset.sum_sub_distrib]
    have hxs : (∑ v ∈ S, if x = v then (1 : ℤ) else 0) = 1 := by
      rw [Finset.sum_eq_single x]
      · simp
      · intro v _ hne; simp [Ne.symm hne]
      · intro hn; exact (hn hxS).elim
    have hys : (∑ v ∈ S, if y = v then (1 : ℤ) else 0) = 0 := by
      refine Finset.sum_eq_zero (fun v hv => ?_)
      have hne : y ≠ v := fun heq => hyS (heq ▸ hv)
      simp [hne]
    rw [hxs, hys, sub_zero]
  have hsum_eq : (∑ v ∈ S, ∑ e : E, ((if t e = v then w e else 0) - (if h e = v then w e else 0))) = 1 := by
    rw [← hsum1]
    exact Finset.sum_congr rfl (fun v _ => hw_zi v)
  rw [Finset.sum_comm] at hsum_eq
  have hle0 : ∀ e : E, (∑ v ∈ S, ((if t e = v then w e else 0) - (if h e = v then w e else 0))) ≤ 0 := by
    intro e
    rw [Finset.sum_sub_distrib]
    have ht : (∑ v ∈ S, if t e = v then w e else 0) = if t e ∈ S then w e else 0 := by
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
    have hh : (∑ v ∈ S, if h e = v then w e else 0) = if h e ∈ S then w e else 0 := by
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
      rcases hw_val e with h0 | ⟨_, hpe⟩ | ⟨hm1, _⟩
      · omega
      · exfalso
        have hr1 : Reach x (t e) := (Finset.mem_filter.mp h1).2
        have hr2 : Reach x (h e) := Relation.ReflTransGen.tail hr1 ⟨e, Or.inl ⟨hpe, rfl, rfl⟩⟩
        exact h2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr2⟩)
      · omega
    · simp only [h1, h2, ite_true, ite_false, zero_sub]
      rcases hw_val e with h0 | ⟨h1v, _⟩ | ⟨_, hqe⟩
      · omega
      · omega
      · exfalso
        have hr2 : Reach x (h e) := (Finset.mem_filter.mp h2).2
        have hr1 : Reach x (t e) := Relation.ReflTransGen.tail hr2 ⟨e, Or.inr ⟨hqe, rfl, rfl⟩⟩
        exact h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr1⟩)
    · simp [h1, h2]
  have htot : (∑ e : E, ∑ v ∈ S, ((if t e = v then w e else 0) - (if h e = v then w e else 0))) ≤ 0 := by
    have h1 : _ ≤ ∑ _e : E, (0 : ℤ) := Finset.sum_le_sum (fun e _ => hle0 e)
    simpa using h1
  omega

theorem main :
    ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
      let K : Type := ZMod 5
      let ZI : (E → V) → (E → V) → (E → ℤ) → V → ℤ := fun t h f x => ∑ e, ((if t e = x then f e else 0) - (if h e = x then f e else 0))
      let BI : (E → V) → (E → V) → (E → K) → V → K := fun t h f x => ∑ e, ((if t e = x then f e else 0) - (if h e = x then f e else 0))
      let Circ : (E → V) → (E → V) → (E → K) → Prop := fun t h f => ∀ v, BI t h f v = 0
      let Arc : (E → Prop) → (E → Prop) → V → V → Prop := fun p q x y => ∃ e, (p e ∧ t e = x ∧ h e = y) ∨ (q e ∧ h e = x ∧ t e = y)
      let Reach : (E → Prop) → (E → Prop) → V → V → Prop := fun p q => Relation.ReflTransGen (Arc p q)
      let Path : (E → Prop) → (E → Prop) → V → V → (E → ℤ) → Prop := fun p q x y w => (∀ e, w e = 0 ∨ (w e = 1 ∧ p e) ∨ (w e = -1 ∧ q e)) ∧ ∀ v, ZI t h w v = (if x = v then 1 else 0) - (if y = v then 1 else 0)
      let Private : E → (E → K) → Prop := fun d f => Circ t h f ∧ ∀ e, (f e = 0 ↔ e = d)
      let Safe : E → (E → K) → K → E → Prop := fun d f a e => e ≠ d ∧ f e + a ≠ 0
      let Free : E → (E → K) → K → V → V → Prop := fun d f a => Reach (Safe d f a) (Safe d f (-a))
      let Single : E → (E → K) → K → E → V → V → Prop := fun d f a b => Reach (fun e => Safe d f a e ∨ (e=b ∧ b≠d)) (fun e => Safe d f (-a) e ∨ (e=b ∧ b≠d))
      let Flip : E → (E → ℤ) → (E → K) := fun d w e => (w e : K) + if e = d then 1 else 0
      let Lift : E → (E → K) → K → (E → ℤ) → (E → K) := fun d f a w e => f e + a * Flip d w e
      let ChargeTransfer : E → E → (E → K) → (E → K) → Prop := fun d b f g => ∃ a : K, a ≠ 0 ∧ ∃ w, Path (fun e => e ≠ d) (fun e => e ≠ d) (h d) (t d) w ∧ Lift d f a w = g ∧ w b ≠ 0
      (∀ d f a b, Private d f → a ≠ 0 → ¬ Free d f a (h d) (t d) → Single d f a b (h d) (t d) → ∃ g, Private b g ∧ ChargeTransfer d b f g ∧ b ≠ d ∧ t b ≠ h b) := by
  intro V E _ _ _ _ t h K ZI BI Circ Arc Reach Path Private Safe Free Single Flip Lift ChargeTransfer
    d f a b ⟨hCirc, hPriv⟩ ha0 hNoFree hSingle
  rcases swalk_nodup (swalk_of_rgen hSingle) with ⟨l, hw, hnd⟩
  rcases swalk_to_path hw hnd with ⟨w, hw_val, hw_zi, _⟩
  have hwd0 : w d = 0 := by
    rcases hw_val d with h0 | ⟨_, h1, _⟩ | ⟨_, h2, _⟩
    · exact h0
    · rcases h1 with ⟨hne, _⟩ | ⟨heq, hne⟩
      · exact (hne rfl).elim
      · exact (hne heq.symm).elim
    · rcases h2 with ⟨hne, _⟩ | ⟨heq, hne⟩
      · exact (hne rfl).elim
      · exact (hne heq.symm).elim
  have hwb_bad : (w b = 1 ∧ b ≠ d ∧ t b ≠ h b ∧ f b + a = 0) ∨
                 (w b = -1 ∧ b ≠ d ∧ t b ≠ h b ∧ f b + (-a) = 0) := by
    by_contra hsafe_b
    apply hNoFree
    refine rgen_of_path (w := w) ?_ hw_zi
    intro e
    rcases hw_val e with h0 | ⟨h1, hp, hlp⟩ | ⟨hm1, hq, hlp⟩
    · exact Or.inl h0
    · rcases hp with hs | ⟨heq, hbd⟩
      · exact Or.inr (Or.inl ⟨h1, hs⟩)
      · rw [heq] at h1 hlp ⊢
        by_cases hfa : f b + a = 0
        · exact (hsafe_b (Or.inl ⟨h1, hbd, hlp, hfa⟩)).elim
        · exact Or.inr (Or.inl ⟨h1, hbd, hfa⟩)
    · rcases hq with hs | ⟨heq, hbd⟩
      · exact Or.inr (Or.inr ⟨hm1, hs⟩)
      · rw [heq] at hm1 hlp ⊢
        by_cases hfa : f b + (-a) = 0
        · exact (hsafe_b (Or.inr ⟨hm1, hbd, hlp, hfa⟩)).elim
        · exact Or.inr (Or.inr ⟨hm1, hbd, hfa⟩)
  have hbd : b ≠ d := by rcases hwb_bad with ⟨_, h1, _, _⟩ | ⟨_, h1, _, _⟩ <;> exact h1
  have hloopb : t b ≠ h b := by rcases hwb_bad with ⟨_, _, h1, _⟩ | ⟨_, _, h1, _⟩ <;> exact h1
  have hwb0 : w b ≠ 0 := by rcases hwb_bad with ⟨h1, _, _, _⟩ | ⟨h1, _, _, _⟩ <;> rw [h1] <;> decide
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
  let g : E → K := Lift d f a w
  have hg_eq : ∀ e, g e = f e + a * (c e : K) := by
    intro e
    simp only [g, Lift, Flip, c]
    push_cast
    split_ifs <;> ring
  refine ⟨g, ⟨?_, ?_⟩, ⟨a, ha0, w, ⟨?_, hw_zi⟩, rfl, hwb0⟩, hbd, hloopb⟩
  · intro v
    have hsplit : BI t h g v = BI t h f v + a * BI t h (fun e => (c e : K)) v := by
      simp only [BI, hg_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun e _ => ?_)
      split_ifs <;> ring
    rw [hsplit, hCirc v, hcK v, mul_zero, add_zero]
  · intro e
    constructor
    · intro hge0
      by_contra heb
      by_cases hed : e = d
      · rw [hed, hg_eq] at hge0
        have hfd0 : f d = 0 := (hPriv d).mpr rfl
        have hcd : c d = 1 := by simp [c, hwd0]
        simp [hfd0, hcd] at hge0
        exact ha0 hge0
      · have hce : c e = w e := by simp [c, hed]
        rw [hg_eq, hce] at hge0
        rcases hw_val e with h0 | ⟨h1, hp, _⟩ | ⟨hm1, hq, _⟩
        · simp [h0] at hge0
          exact hed ((hPriv e).mp hge0)
        · rcases hp with ⟨_, hsafe⟩ | ⟨heq, _⟩
          · simp [h1] at hge0; exact hsafe hge0
          · exact heb heq
        · rcases hq with ⟨_, hsafe⟩ | ⟨heq, _⟩
          · have : f e + -a = 0 := by
              rw [hm1] at hge0
              simpa [sub_eq_add_neg] using hge0
            exact hsafe this
          · exact heb heq
    · intro heb
      rw [heb, hg_eq]
      have hcb : c b = w b := by simp [c, hbd]
      rw [hcb]
      rcases hwb_bad with ⟨h1, _, _, hfa⟩ | ⟨hm1, _, _, hfa⟩
      · simpa [h1] using hfa
      · simpa [hm1] using hfa
  · intro e
    rcases hw_val e with h0 | ⟨h1, hp, _⟩ | ⟨hm1, hq, _⟩
    · exact Or.inl h0
    · rcases hp with ⟨hne, _⟩ | ⟨heq, hne⟩
      · exact Or.inr (Or.inl ⟨h1, hne⟩)
      · exact Or.inr (Or.inl ⟨h1, heq ▸ hne⟩)
    · rcases hq with ⟨hne, _⟩ | ⟨heq, hne⟩
      · exact Or.inr (Or.inr ⟨hm1, hne⟩)
      · exact Or.inr (Or.inr ⟨hm1, heq ▸ hne⟩)

end Conjectures.FiveFlow.OneExceptionTransferAux

theorem Conjectures.FiveFlow.OneExceptionTransfer : (by
  classical
  exact ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
    let K : Type := ZMod 5
    let ZI : (E → V) → (E → V) → (E → ℤ) → V → ℤ := fun t h f x => ∑ e, ((if t e = x then f e else 0) - (if h e = x then f e else 0))
    let BI : (E → V) → (E → V) → (E → K) → V → K := fun t h f x => ∑ e, ((if t e = x then f e else 0) - (if h e = x then f e else 0))
    let Circ : (E → V) → (E → V) → (E → K) → Prop := fun t h f => ∀ v, BI t h f v = 0
    let Arc : (E → Prop) → (E → Prop) → V → V → Prop := fun p q x y => ∃ e, (p e ∧ t e = x ∧ h e = y) ∨ (q e ∧ h e = x ∧ t e = y)
    let Reach : (E → Prop) → (E → Prop) → V → V → Prop := fun p q => Relation.ReflTransGen (Arc p q)
    let Path : (E → Prop) → (E → Prop) → V → V → (E → ℤ) → Prop := fun p q x y w => (∀ e, w e = 0 ∨ (w e = 1 ∧ p e) ∨ (w e = -1 ∧ q e)) ∧ ∀ v, ZI t h w v = (if x = v then 1 else 0) - (if y = v then 1 else 0)
    let Private : E → (E → K) → Prop := fun d f => Circ t h f ∧ ∀ e, (f e = 0 ↔ e = d)
    let Safe : E → (E → K) → K → E → Prop := fun d f a e => e ≠ d ∧ f e + a ≠ 0
    let Free : E → (E → K) → K → V → V → Prop := fun d f a => Reach (Safe d f a) (Safe d f (-a))
    let Single : E → (E → K) → K → E → V → V → Prop := fun d f a b => Reach (fun e => Safe d f a e ∨ (e=b ∧ b≠d)) (fun e => Safe d f (-a) e ∨ (e=b ∧ b≠d))
    let Flip : E → (E → ℤ) → (E → K) := fun d w e => (w e : K) + if e = d then 1 else 0
    let Lift : E → (E → K) → K → (E → ℤ) → (E → K) := fun d f a w e => f e + a * Flip d w e
    let ChargeTransfer : E → E → (E → K) → (E → K) → Prop := fun d b f g => ∃ a : K, a ≠ 0 ∧ ∃ w, Path (fun e => e ≠ d) (fun e => e ≠ d) (h d) (t d) w ∧ Lift d f a w = g ∧ w b ≠ 0
    (∀ d f a b, Private d f → a ≠ 0 → ¬ Free d f a (h d) (t d) → Single d f a b (h d) (t d) → ∃ g, Private b g ∧ ChargeTransfer d b f g ∧ b ≠ d ∧ t b ≠ h b)) := by
  classical
  exact Conjectures.FiveFlow.OneExceptionTransferAux.main
