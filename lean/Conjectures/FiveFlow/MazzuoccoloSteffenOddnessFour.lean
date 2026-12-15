import Mathlib
import Conjectures.FiveFlow.JaegerBalancedValuation
import Conjectures.FiveFlow.CanonicalFlowPartitionSwitching
import Conjectures.FiveFlow.OddnessFourBadSixCut

namespace Conjectures.FiveFlow.MazzuoccoloSteffenOddnessFourAux

open Finset

section Helpers

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (t h : E → V)

def Cut (S : Finset V) : Finset E :=
  (Finset.univ : Finset E).filter (fun e : E => ¬ (t e ∈ S ↔ h e ∈ S))

def Ein (S : Finset V) : Finset E :=
  (Finset.univ : Finset E).filter (fun e : E => t e ∈ S ∧ h e ∈ S)

def DegP (P : E → Prop) [DecidablePred P] (v : V) : ℕ :=
  ((Finset.univ : Finset E).filter (fun e : E => P e ∧ t e = v)).card +
  ((Finset.univ : Finset E).filter (fun e : E => P e ∧ h e = v)).card

def Circ2 (g : E → ZMod 2) : Prop :=
  ∀ v : V, (∑ e : E, ((if t e = v then g e else (0 : ZMod 2)) +
    (if h e = v then g e else (0 : ZMod 2)))) = (0 : ZMod 2)

def HasCycle (S : Finset V) : Prop :=
  ∃ g : E → ZMod 2, (∃ e : E, g e ≠ (0 : ZMod 2)) ∧
    (∀ e : E, g e ≠ (0 : ZMod 2) → t e ∈ S ∧ h e ∈ S) ∧ Circ2 t h g

lemma hasCycle_mono {S T : Finset V} (hST : S ⊆ T) (hS : HasCycle t h S) : HasCycle t h T := by
  obtain ⟨g, hne, hsupp, hcirc⟩ := hS
  exact ⟨g, hne, fun e he => ⟨hST (hsupp e he).1, hST (hsupp e he).2⟩, hcirc⟩

lemma cut_compl (S : Finset V) : Cut t h ((Finset.univ : Finset V) \ S) = Cut t h S := by
  ext e
  simp only [Cut, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
  tauto

lemma sum_degP_eq (P : E → Prop) [DecidablePred P] (S : Finset V) :
    ∑ v ∈ S, DegP t h P v =
      2 * ((Finset.univ : Finset E).filter (fun e => P e ∧ t e ∈ S ∧ h e ∈ S)).card +
      ((Cut t h S).filter P).card := by
  have hL : ∑ v ∈ S, DegP t h P v =
      ∑ e ∈ (Finset.univ : Finset E).filter P,
        ((if t e ∈ S then (1 : ℕ) else 0) + (if h e ∈ S then 1 else 0)) := by
    simp only [DegP, Finset.sum_add_distrib, Finset.card_eq_sum_ones]
    congr 1
    · rw [Finset.sum_filter]
      trans ∑ v ∈ S, ∑ e : E, if P e ∧ t e = v then (1 : ℕ) else 0
      · refine Finset.sum_congr rfl fun v _ => by rw [Finset.sum_filter]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => ?_
        by_cases hP : P e <;> simp [hP]
    · rw [Finset.sum_filter]
      trans ∑ v ∈ S, ∑ e : E, if P e ∧ h e = v then (1 : ℕ) else 0
      · refine Finset.sum_congr rfl fun v _ => by rw [Finset.sum_filter]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => ?_
        by_cases hP : P e <;> simp [hP]
  rw [hL]
  have hR1 : ((Finset.univ : Finset E).filter (fun e => P e ∧ t e ∈ S ∧ h e ∈ S)).card =
      ∑ e ∈ (Finset.univ : Finset E).filter P, if t e ∈ S ∧ h e ∈ S then (1 : ℕ) else 0 := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases hP : P e <;> simp [hP]
  have hR2 : ((Cut t h S).filter P).card =
      ∑ e ∈ (Finset.univ : Finset E).filter P, if ¬ (t e ∈ S ↔ h e ∈ S) then (1 : ℕ) else 0 := by
    rw [Finset.card_eq_sum_ones, Cut, Finset.filter_filter, Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases hP : P e <;> simp [hP]
  rw [hR1, hR2, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases ht : t e ∈ S <;> by_cases hh : h e ∈ S <;> simp [ht, hh]

-- Forest edge bound: if Q is nonempty and has no ZMod 2 cycle, then (Ein Q).card + 1 ≤ Q.card
def AdjFin (F : Finset E) (x y : V) : Prop :=
  ∃ e ∈ F, (t e = x ∧ h e = y) ∨ (h e = x ∧ t e = y)

lemma adjFin_symm (F : Finset E) {x y : V} (hxy : AdjFin t h F x y) : AdjFin t h F y x := by
  obtain ⟨e, he, hor⟩ := hxy
  exact ⟨e, he, hor.elim (fun ⟨a, b⟩ => Or.inr ⟨b, a⟩) (fun ⟨a, b⟩ => Or.inl ⟨b, a⟩)⟩

lemma reflTransGen_adjFin_symm (F : Finset E) {x y : V}
    (hxy : Relation.ReflTransGen (AdjFin t h F) x y) :
    Relation.ReflTransGen (AdjFin t h F) y x := by
  induction hxy with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih => exact Relation.ReflTransGen.head (adjFin_symm t h F hab) ih

lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

lemma zmod2_walk (F : Finset E) {x y : V}
    (hxy : Relation.ReflTransGen (AdjFin t h F) x y) :
    ∃ g : E → ZMod 2, (∀ e : E, g e ≠ 0 → e ∈ F) ∧
      ∀ v : V, (∑ e : E, ((if t e = v then g e else (0 : ZMod 2)) +
        (if h e = v then g e else (0 : ZMod 2)))) =
        (if x = v then (1 : ZMod 2) else 0) + (if y = v then 1 else 0) := by
  induction hxy with
  | refl =>
    refine ⟨fun _ => 0, fun _ h0 => (h0 rfl).elim, fun v => ?_⟩
    simp [zmod2_add_self]
  | @tail b c _ hbc ih =>
    obtain ⟨g, hsupp, hdiv⟩ := ih
    obtain ⟨e₀, he₀, hor⟩ := hbc
    let g' : E → ZMod 2 := fun e => g e + (if e = e₀ then (1 : ZMod 2) else 0)
    refine ⟨g', ?_, ?_⟩
    · intro e he
      by_cases hee : e = e₀
      · rwa [hee]
      · simp only [g', if_neg hee, add_zero] at he
        exact hsupp e he
    · intro v
      have hsplit : ∀ e : E,
          ((if t e = v then g' e else (0 : ZMod 2)) + (if h e = v then g' e else 0)) =
          ((if t e = v then g e else (0 : ZMod 2)) + (if h e = v then g e else 0)) +
          ((if t e = v then (if e = e₀ then (1 : ZMod 2) else 0) else 0) +
           (if h e = v then (if e = e₀ then (1 : ZMod 2) else 0) else 0)) := by
        intro e; dsimp only [g']
        by_cases ht : t e = v <;> by_cases hh : h e = v <;> simp [ht, hh] <;> ring
      simp_rw [hsplit]
      rw [Finset.sum_add_distrib, hdiv v]
      have h1 : (∑ e : E, ((if t e = v then (if e = e₀ then (1 : ZMod 2) else 0) else 0) +
          (if h e = v then (if e = e₀ then (1 : ZMod 2) else 0) else 0))) =
          (if t e₀ = v then (1 : ZMod 2) else 0) + (if h e₀ = v then 1 else 0) := by
        rw [Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_eq_single e₀]
          · simp
          · intro e _ hne; simp [hne]
          · intro hnot; exact (hnot (Finset.mem_univ _)).elim
        · rw [Finset.sum_eq_single e₀]
          · simp
          · intro e _ hne; simp [hne]
          · intro hnot; exact (hnot (Finset.mem_univ _)).elim
      rw [h1]
      rcases hor with ⟨ht0, hh0⟩ | ⟨hh0, ht0⟩
      · rw [ht0, hh0]
        calc (if x = v then (1 : ZMod 2) else 0) + (if b = v then 1 else 0) +
              ((if b = v then 1 else 0) + (if c = v then 1 else 0))
            = (if x = v then (1 : ZMod 2) else 0) +
              ((if b = v then (1 : ZMod 2) else 0) + (if b = v then 1 else 0)) +
              (if c = v then 1 else 0) := by ring
          _ = (if x = v then (1 : ZMod 2) else 0) + 0 + (if c = v then 1 else 0) := by
              rw [zmod2_add_self]
          _ = (if x = v then (1 : ZMod 2) else 0) + (if c = v then 1 else 0) := by ring
      · rw [ht0, hh0]
        calc (if x = v then (1 : ZMod 2) else 0) + (if b = v then 1 else 0) +
              ((if c = v then 1 else 0) + (if b = v then 1 else 0))
            = (if x = v then (1 : ZMod 2) else 0) +
              ((if b = v then (1 : ZMod 2) else 0) + (if b = v then 1 else 0)) +
              (if c = v then 1 else 0) := by ring
          _ = (if x = v then (1 : ZMod 2) else 0) + 0 + (if c = v then 1 else 0) := by
              rw [zmod2_add_self]
          _ = (if x = v then (1 : ZMod 2) else 0) + (if c = v then 1 else 0) := by ring

noncomputable def compSet (S : Finset V) (F : Finset E) (v : V) : Finset V :=
  by classical exact S.filter (fun u => Relation.ReflTransGen (AdjFin t h F) v u)

lemma compSet_eq_iff (S : Finset V) (F : Finset E) {u v : V} (hu : u ∈ S) (hv : v ∈ S) :
    compSet t h S F u = compSet t h S F v ↔ Relation.ReflTransGen (AdjFin t h F) u v := by
  classical
  constructor
  · intro heq
    have hmem : v ∈ compSet t h S F v := Finset.mem_filter.mpr ⟨hv, Relation.ReflTransGen.refl⟩
    rw [← heq] at hmem
    exact (Finset.mem_filter.mp hmem).2
  · intro huv
    ext w
    simp only [compSet, Finset.mem_filter, and_congr_right_iff]
    intro _
    exact ⟨fun huw => (reflTransGen_adjFin_symm t h F huv).trans huw,
           fun hvw => huv.trans hvw⟩

lemma forest_card_add_comps (S : Finset V) (F : Finset E)
    (hend : ∀ e ∈ F, t e ∈ S ∧ h e ∈ S)
    (hacyc : ∀ g : E → ZMod 2, (∃ e : E, g e ≠ 0) → (∀ e : E, g e ≠ 0 → e ∈ F) → ¬ Circ2 t h g) :
    F.card + (S.image (compSet t h S F)).card = S.card := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    simp only [Finset.card_empty, zero_add]
    have hinj : Set.InjOn (compSet t h S ∅) (S : Set V) := by
      intro u hu v hv heq
      have hreach := (compSet_eq_iff t h S ∅ hu hv).mp heq
      cases hreach with
      | refl => rfl
      | tail _ hstep =>
        obtain ⟨e, he, _⟩ := hstep
        simp at he
    exact Finset.card_image_of_injOn hinj
  | @insert e₀ F' he₀ ih =>
    have hend' : ∀ e ∈ F', t e ∈ S ∧ h e ∈ S :=
      fun e he => hend e (Finset.mem_insert_of_mem he)
    have hacyc' : ∀ g : E → ZMod 2, (∃ e : E, g e ≠ 0) →
        (∀ e : E, g e ≠ 0 → e ∈ F') → ¬ Circ2 t h g :=
      fun g hne hsupp => hacyc g hne (fun e he => Finset.mem_insert_of_mem (hsupp e he))
    have hIH := ih hend' hacyc'
    have htS : t e₀ ∈ S := (hend e₀ (Finset.mem_insert_self _ _)).1
    have hhS : h e₀ ∈ S := (hend e₀ (Finset.mem_insert_self _ _)).2
    have hnot_reach : ¬ Relation.ReflTransGen (AdjFin t h F') (t e₀) (h e₀) := by
      intro hreach
      obtain ⟨g, hsupp, hdiv⟩ := zmod2_walk t h F' hreach
      let g' : E → ZMod 2 := fun e => g e + (if e = e₀ then (1 : ZMod 2) else 0)
      have hne0 : g' e₀ ≠ 0 := by
        have hg0 : g e₀ = 0 := by
          by_contra hne
          exact he₀ (hsupp e₀ hne)
        simp [g', hg0]
      have hsupp' : ∀ e : E, g' e ≠ 0 → e ∈ insert e₀ F' := by
        intro e he
        by_cases hee : e = e₀
        · rw [hee]; exact Finset.mem_insert_self _ _
        · simp only [g', if_neg hee, add_zero] at he
          exact Finset.mem_insert_of_mem (hsupp e he)
      have hcirc : Circ2 t h g' := by
        intro v
        have hsplit : ∀ e : E,
            ((if t e = v then g' e else (0 : ZMod 2)) + (if h e = v then g' e else 0)) =
            ((if t e = v then g e else (0 : ZMod 2)) + (if h e = v then g e else 0)) +
            ((if t e = v then (if e = e₀ then (1 : ZMod 2) else 0) else 0) +
             (if h e = v then (if e = e₀ then (1 : ZMod 2) else 0) else 0)) := by
          intro e; dsimp only [g']
          by_cases ht : t e = v <;> by_cases hh : h e = v <;> simp [ht, hh] <;> ring
        simp_rw [hsplit]
        rw [Finset.sum_add_distrib, hdiv v]
        have h1 : (∑ e : E, ((if t e = v then (if e = e₀ then (1 : ZMod 2) else 0) else 0) +
            (if h e = v then (if e = e₀ then (1 : ZMod 2) else 0) else 0))) =
            (if t e₀ = v then (1 : ZMod 2) else 0) + (if h e₀ = v then 1 else 0) := by
          rw [Finset.sum_add_distrib]
          congr 1
          · rw [Finset.sum_eq_single e₀]
            · simp
            · intro e _ hne; simp [hne]
            · intro hnot; exact (hnot (Finset.mem_univ _)).elim
          · rw [Finset.sum_eq_single e₀]
            · simp
            · intro e _ hne; simp [hne]
            · intro hnot; exact (hnot (Finset.mem_univ _)).elim
        rw [h1]
        exact zmod2_add_self _
      exact hacyc g' ⟨e₀, hne0⟩ hsupp' hcirc
    let C1 := compSet t h S F' (t e₀)
    let C2 := compSet t h S F' (h e₀)
    have hC1_ne_C2 : C1 ≠ C2 := by
      intro heq
      exact hnot_reach ((compSet_eq_iff t h S F' htS hhS).mp heq)
    have hreach_ins : ∀ u v : V,
        Relation.ReflTransGen (AdjFin t h (insert e₀ F')) u v ↔
          Relation.ReflTransGen (AdjFin t h F') u v ∨
          (Relation.ReflTransGen (AdjFin t h F') u (t e₀) ∧
            Relation.ReflTransGen (AdjFin t h F') (h e₀) v) ∨
          (Relation.ReflTransGen (AdjFin t h F') u (h e₀) ∧
            Relation.ReflTransGen (AdjFin t h F') (t e₀) v) := by
      intro u v
      constructor
      · intro hrv
        induction hrv with
        | refl => exact Or.inl Relation.ReflTransGen.refl
        | @tail b d _ hbd ih =>
          obtain ⟨e, he, hor⟩ := hbd
          rcases Finset.mem_insert.mp he with rfl | heF
          · rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rcases ih with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
              · exact Or.inr (Or.inl ⟨h1, Relation.ReflTransGen.refl⟩)
              · exact Or.inr (Or.inl ⟨h1, Relation.ReflTransGen.refl⟩)
              · exact Or.inl h1
            · rcases ih with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
              · exact Or.inr (Or.inr ⟨h1, Relation.ReflTransGen.refl⟩)
              · exact Or.inl h1
              · exact Or.inr (Or.inr ⟨h1, Relation.ReflTransGen.refl⟩)
          · have hstep : AdjFin t h F' b d := ⟨e, heF, hor⟩
            rcases ih with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl (Relation.ReflTransGen.tail h1 hstep)
            · exact Or.inr (Or.inl ⟨h1, Relation.ReflTransGen.tail h2 hstep⟩)
            · exact Or.inr (Or.inr ⟨h1, Relation.ReflTransGen.tail h2 hstep⟩)
      · intro hor
        have hmono : ∀ a b, Relation.ReflTransGen (AdjFin t h F') a b →
            Relation.ReflTransGen (AdjFin t h (insert e₀ F')) a b := fun a b hab =>
          Relation.ReflTransGen.mono (fun _ _ ⟨e, he, h'⟩ =>
            ⟨e, Finset.mem_insert_of_mem he, h'⟩) a b hab
        have hth : AdjFin t h (insert e₀ F') (t e₀) (h e₀) :=
          ⟨e₀, Finset.mem_insert_self _ _, Or.inl ⟨rfl, rfl⟩⟩
        have hht : AdjFin t h (insert e₀ F') (h e₀) (t e₀) :=
          ⟨e₀, Finset.mem_insert_self _ _, Or.inr ⟨rfl, rfl⟩⟩
        rcases hor with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hmono _ _ h1
        · exact (hmono _ _ h1).trans (Relation.ReflTransGen.head hth (hmono _ _ h2))
        · exact (hmono _ _ h1).trans (Relation.ReflTransGen.head hht (hmono _ _ h2))
    let merge : Finset V → Finset V := fun C => if C = C1 ∨ C = C2 then C1 ∪ C2 else C
    have hcomp_eq : ∀ u ∈ S, compSet t h S (insert e₀ F') u = merge (compSet t h S F' u) := by
      intro u hu
      dsimp only [merge]
      split_ifs with h12
      · ext w
        simp only [C1, C2, compSet, Finset.mem_union, Finset.mem_filter, hreach_ins]
        rcases h12 with hC1 | hC2
        · have hu1 : Relation.ReflTransGen (AdjFin t h F') u (t e₀) :=
            (compSet_eq_iff t h S F' hu htS).mp hC1
          have h1u : Relation.ReflTransGen (AdjFin t h F') (t e₀) u :=
            reflTransGen_adjFin_symm t h F' hu1
          constructor
          · rintro ⟨hwS, h1 | ⟨_, h2⟩ | ⟨h2, _⟩⟩
            · exact Or.inl ⟨hwS, h1u.trans h1⟩
            · exact Or.inr ⟨hwS, h2⟩
            · exact (hnot_reach (h1u.trans h2)).elim
          · rintro (⟨hwS, h1⟩ | ⟨hwS, h2⟩)
            · exact ⟨hwS, Or.inl (hu1.trans h1)⟩
            · exact ⟨hwS, Or.inr (Or.inl ⟨hu1, h2⟩)⟩
        · have hu2 : Relation.ReflTransGen (AdjFin t h F') u (h e₀) :=
            (compSet_eq_iff t h S F' hu hhS).mp hC2
          have h2u : Relation.ReflTransGen (AdjFin t h F') (h e₀) u :=
            reflTransGen_adjFin_symm t h F' hu2
          constructor
          · rintro ⟨hwS, h1 | ⟨h2, _⟩ | ⟨_, h2⟩⟩
            · exact Or.inr ⟨hwS, h2u.trans h1⟩
            · exact (hnot_reach (reflTransGen_adjFin_symm t h F' (h2u.trans h2))).elim
            · exact Or.inl ⟨hwS, h2⟩
          · rintro (⟨hwS, h1⟩ | ⟨hwS, h2⟩)
            · exact ⟨hwS, Or.inr (Or.inr ⟨hu2, h1⟩)⟩
            · exact ⟨hwS, Or.inl (hu2.trans h2)⟩
      · push Not at h12
        have hnu1 : ¬ Relation.ReflTransGen (AdjFin t h F') u (t e₀) :=
          fun hr => h12.1 ((compSet_eq_iff t h S F' hu htS).mpr hr)
        have hnu2 : ¬ Relation.ReflTransGen (AdjFin t h F') u (h e₀) :=
          fun hr => h12.2 ((compSet_eq_iff t h S F' hu hhS).mpr hr)
        ext w
        simp only [compSet, Finset.mem_filter, hreach_ins]
        tauto
    have himg : S.image (compSet t h S (insert e₀ F')) =
        (S.image (compSet t h S F')).image merge := by
      rw [Finset.image_image]
      exact Finset.image_congr hcomp_eq
    have hC1_mem : C1 ∈ S.image (compSet t h S F') := Finset.mem_image_of_mem _ htS
    have hC2_mem : C2 ∈ S.image (compSet t h S F') := Finset.mem_image_of_mem _ hhS
    let rest := (S.image (compSet t h S F')).erase C1 |>.erase C2
    have hcard_old : (S.image (compSet t h S F')).card = rest.card + 2 := by
      have h1 : C2 ∈ (S.image (compSet t h S F')).erase C1 :=
        Finset.mem_erase.mpr ⟨hC1_ne_C2.symm, hC2_mem⟩
      have hc2 := Finset.card_erase_add_one h1
      have hc1 := Finset.card_erase_add_one hC1_mem
      dsimp only [rest]; omega
    have himg_eq : (S.image (compSet t h S F')).image merge = insert (C1 ∪ C2) rest := by
      ext X
      rw [Finset.mem_image, Finset.mem_insert]
      simp only [rest, Finset.mem_erase]
      constructor
      · rintro ⟨C, hC, rfl⟩
        dsimp only [merge]
        split_ifs with h12
        · exact Or.inl rfl
        · push Not at h12
          exact Or.inr ⟨h12.2, h12.1, hC⟩
      · rintro (rfl | ⟨hne2, hne1, hX⟩)
        · exact ⟨C1, hC1_mem, by dsimp only [merge]; simp⟩
        · exact ⟨X, hX, by dsimp only [merge]; simp [hne1, hne2]⟩
    have hnot_mem_rest : C1 ∪ C2 ∉ rest := by
      intro hmem
      simp only [rest, Finset.mem_erase, Finset.mem_image] at hmem
      obtain ⟨_, _, u, hu, heq⟩ := hmem
      have ht_in : t e₀ ∈ C1 ∪ C2 :=
        Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨htS, Relation.ReflTransGen.refl⟩)
      rw [← heq] at ht_in
      have hu1 := (Finset.mem_filter.mp ht_in).2
      have hC1eq : compSet t h S F' u = C1 := (compSet_eq_iff t h S F' hu htS).mpr hu1
      have hh_in : h e₀ ∈ C1 ∪ C2 :=
        Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hhS, Relation.ReflTransGen.refl⟩)
      rw [← heq, hC1eq] at hh_in
      exact hnot_reach (Finset.mem_filter.mp hh_in).2
    have hcard_new : (S.image (compSet t h S (insert e₀ F'))).card = rest.card + 1 := by
      rw [himg, himg_eq, Finset.card_insert_of_notMem hnot_mem_rest]
    rw [Finset.card_insert_of_notMem he₀, hcard_new]
    omega

lemma ein_card_lt_of_no_cycle (Q : Finset V) (hQ : Q.Nonempty) (hno : ¬ HasCycle t h Q) :
    (Ein t h Q).card + 1 ≤ Q.card := by
  classical
  have hend : ∀ e ∈ Ein t h Q, t e ∈ Q ∧ h e ∈ Q := fun e he => (Finset.mem_filter.mp he).2
  have hacyc : ∀ g : E → ZMod 2, (∃ e : E, g e ≠ 0) →
      (∀ e : E, g e ≠ 0 → e ∈ Ein t h Q) → ¬ Circ2 t h g :=
    fun g hne hsupp hcirc => hno ⟨g, hne, fun e he => hend e (hsupp e he), hcirc⟩
  have hfor := forest_card_add_comps t h Q (Ein t h Q) hend hacyc
  have hcomp : 1 ≤ (Q.image (compSet t h Q (Ein t h Q))).card :=
    Finset.card_pos.mpr (hQ.image _)
  omega

-- No loops and no parallel edges under GirthGe6
lemma no_loop_of_girth (hgirth : ∀ g : E → ZMod 2, Circ2 t h g → (∃ e : E, g e ≠ 0) →
    6 ≤ ((Finset.univ : Finset E).filter (fun e => g e ≠ 0)).card) (e₀ : E) : t e₀ ≠ h e₀ := by
  intro heq
  let g : E → ZMod 2 := fun e => if e = e₀ then 1 else 0
  have hcirc : Circ2 t h g := by
    intro v
    have h1 : (∑ e : E, ((if t e = v then g e else (0 : ZMod 2)) +
        (if h e = v then g e else 0))) =
        (if t e₀ = v then (1 : ZMod 2) else 0) + (if h e₀ = v then 1 else 0) := by
      rw [Finset.sum_eq_single e₀]
      · simp [g]
      · intro e _ hne; simp [g, hne]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    rw [h1, heq]
    exact zmod2_add_self _
  have hcard := hgirth g hcirc ⟨e₀, by simp [g]⟩
  have hsub : (Finset.univ : Finset E).filter (fun e => g e ≠ 0) ⊆ {e₀} := by
    intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, g] at he
    by_contra hne
    rw [Finset.mem_singleton] at hne
    simp [hne] at he
  have hle : ((Finset.univ : Finset E).filter (fun e => g e ≠ 0)).card ≤ 1 :=
    (Finset.card_le_card hsub).trans (by simp)
  omega

lemma no_parallel_of_girth (hgirth : ∀ g : E → ZMod 2, Circ2 t h g → (∃ e : E, g e ≠ 0) →
    6 ≤ ((Finset.univ : Finset E).filter (fun e => g e ≠ 0)).card)
    {e₁ e₂ : E} (hne : e₁ ≠ e₂)
    (hsame : (t e₁ = t e₂ ∧ h e₁ = h e₂) ∨ (t e₁ = h e₂ ∧ h e₁ = t e₂)) : False := by
  let g : E → ZMod 2 := fun e => if e = e₁ ∨ e = e₂ then 1 else 0
  have hcirc : Circ2 t h g := by
    intro v
    have h2 : ∑ e ∈ ({e₁, e₂} : Finset E),
        ((if t e = v then g e else (0 : ZMod 2)) + (if h e = v then g e else 0)) =
        ((if t e₁ = v then (1 : ZMod 2) else 0) + (if h e₁ = v then 1 else 0)) +
        ((if t e₂ = v then (1 : ZMod 2) else 0) + (if h e₂ = v then 1 else 0)) := by
      rw [Finset.sum_pair hne]
      simp [g]
    have h3 : (∑ e : E, ((if t e = v then g e else (0 : ZMod 2)) +
        (if h e = v then g e else 0))) =
        ((if t e₁ = v then (1 : ZMod 2) else 0) + (if h e₁ = v then 1 else 0)) +
        ((if t e₂ = v then (1 : ZMod 2) else 0) + (if h e₂ = v then 1 else 0)) := by
      rw [← h2]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro e _ hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      simp [g, hnot.1, hnot.2]
    rw [h3]
    rcases hsame with ⟨ht, hh⟩ | ⟨ht, hh⟩
    · rw [ht, hh]; exact zmod2_add_self _
    · rw [ht, hh]
      rw [add_comm (if h e₂ = v then (1 : ZMod 2) else 0) (if t e₂ = v then 1 else 0)]
      exact zmod2_add_self _
  have hcard := hgirth g hcirc ⟨e₁, by simp [g]⟩
  have hsub : (Finset.univ : Finset E).filter (fun e => g e ≠ 0) ⊆ {e₁, e₂} := by
    intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, g] at he
    by_contra hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    simp [hnot.1, hnot.2] at he
  have hle : ((Finset.univ : Finset E).filter (fun e => g e ≠ 0)).card ≤ 2 :=
    (Finset.card_le_card hsub).trans Finset.card_le_two
  omega

-- Opposite quadrant cut sum ≤ |Cut S₁| + |Cut S₂|
lemma opp_quadrant_cut_le (S₁ S₂ : Finset V) :
    (Cut t h (S₁ ∩ S₂)).card + (Cut t h (((Finset.univ : Finset V) \ S₁) \ S₂)).card ≤
      (Cut t h S₁).card + (Cut t h S₂).card := by
  simp only [Cut, Finset.card_eq_sum_ones, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e _ => ?_
  by_cases ht1 : t e ∈ S₁ <;> by_cases hh1 : h e ∈ S₁ <;>
    by_cases ht2 : t e ∈ S₂ <;> by_cases hh2 : h e ∈ S₂ <;>
    simp [ht1, hh1, ht2, hh2]

-- Disjoint union cut identity for any edge predicate P
lemma cut_disjoint_union_add (P : E → Prop) [DecidablePred P] {Q₁ Q₂ : Finset V}
    (hdisj : Disjoint Q₁ Q₂) :
    ((Cut t h Q₁).filter P).card + ((Cut t h Q₂).filter P).card =
      ((Cut t h (Q₁ ∪ Q₂)).filter P).card +
      2 * ((Finset.univ : Finset E).filter (fun e => P e ∧
        ((t e ∈ Q₁ ∧ h e ∈ Q₂) ∨ (t e ∈ Q₂ ∧ h e ∈ Q₁)))).card := by
  simp only [Cut, Finset.filter_filter, Finset.card_eq_sum_ones, Finset.sum_filter,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hd : ∀ v : V, v ∈ Q₁ → v ∈ Q₂ → False := fun v h1 h2 =>
    Finset.disjoint_left.mp hdisj h1 h2
  by_cases hP : P e
  · by_cases ht1 : t e ∈ Q₁ <;> by_cases ht2 : t e ∈ Q₂ <;>
      by_cases hh1 : h e ∈ Q₁ <;> by_cases hh2 : h e ∈ Q₂
    all_goals
      first
      | exact (hd (t e) ht1 ht2).elim
      | exact (hd (h e) hh1 hh2).elim
      | simp [hP, ht1, ht2, hh1, hh2]
  · simp [hP]

-- Quadrant cut analysis: odd, ≥ 5, and exact structure when = 5
lemma quadrant_structure (c : E → Fin 4) (Z Q : Finset V)
    (hclosed : ∀ U : Finset V, (Cut t h U).card ≠ 1)
    (hdeg : ∀ v : V, DegP t h (fun _ => True) v = 3)
    (hcyc6 : ∀ S : Finset V, HasCycle t h S → HasCycle t h ((Finset.univ : Finset V) \ S) →
      6 ≤ (Cut t h S).card)
    (hgirth : ∀ g : E → ZMod 2, Circ2 t h g → (∃ e : E, g e ≠ 0) →
      6 ≤ ((Finset.univ : Finset E).filter (fun e => g e ≠ 0)).card)
    (hC1 : ∀ v : V, DegP t h (fun e => c e = 1) v = 1)
    (hC2_out : ∀ v : V, v ∉ Z → DegP t h (fun e => c e = 2) v = 1)
    (hC2_in : ∀ z ∈ Z, DegP t h (fun e => c e = 2) z = 0 ∧
      DegP t h (fun e => c e = 0) z = 1 ∧ DegP t h (fun e => c e = 3) z = 1)
    (hQZ : (Q ∩ Z).card = 1)
    (hcut12 : ∀ e ∈ Cut t h Q, c e = 1 ∨ c e = 2)
    (hcyc_compl : HasCycle t h ((Finset.univ : Finset V) \ Q)) :
    (Cut t h Q).card % 2 = 1 ∧ 5 ≤ (Cut t h Q).card ∧
    ((Cut t h Q).card = 5 →
      Q.card = 3 ∧ (Ein t h Q).card = 2 ∧
      ((Cut t h Q).filter (fun e => c e = 1)).card = 3 ∧
      ((Cut t h Q).filter (fun e => c e = 2)).card = 2 ∧
      ∃ z u w : V, z ∈ Q ∧ u ∈ Q ∧ w ∈ Q ∧ u ≠ w ∧ z ≠ u ∧ z ≠ w ∧
        ∀ v ∈ Q, v = z ∨ v = u ∨ v = w ∧
        ((Ein t h Q).filter (fun e => t e = u)).card +
          ((Ein t h Q).filter (fun e => h e = u)).card = 1 ∧
        ((Ein t h Q).filter (fun e => t e = w)).card +
          ((Ein t h Q).filter (fun e => h e = w)).card = 1) := by
  -- Extract unique z ∈ Q ∩ Z
  obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hQZ
  have hzQZ : z ∈ Q ∩ Z := by rw [hz_eq]; simp
  have hzQ : z ∈ Q := (Finset.mem_inter.mp hzQZ).1
  have hzZ : z ∈ Z := (Finset.mem_inter.mp hzQZ).2
  -- Extract color-0 edge e₀ and color-3 edge e₃ incident to z
  have hex_inc : ∀ col : Fin 4, DegP t h (fun e => c e = col) z = 1 →
      ∃ e : E, c e = col ∧ (t e = z ∨ h e = z) := by
    intro col h1
    dsimp only [DegP] at h1
    by_cases htpos : 0 < ((Finset.univ : Finset E).filter (fun e => c e = col ∧ t e = z)).card
    · obtain ⟨e, he⟩ := Finset.card_pos.mp htpos
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
      exact ⟨e, he.1, Or.inl he.2⟩
    · have hhpos : 0 < ((Finset.univ : Finset E).filter (fun e => c e = col ∧ h e = z)).card := by
        omega
      obtain ⟨e, he⟩ := Finset.card_pos.mp hhpos
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
      exact ⟨e, he.1, Or.inr he.2⟩
  obtain ⟨e₀, he₀c, he₀z⟩ := hex_inc 0 (hC2_in z hzZ).2.1
  obtain ⟨e₃, he₃c, he₃z⟩ := hex_inc 3 (hC2_in z hzZ).2.2
  have he₀_in : e₀ ∈ Ein t h Q := by
    have hnot : e₀ ∉ Cut t h Q := by
      intro hc
      rcases hcut12 e₀ hc with h1 | h2
      · rw [he₀c] at h1; exact absurd h1 (by decide)
      · rw [he₀c] at h2; exact absurd h2 (by decide)
    simp only [Cut, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
    simp only [Ein, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases he₀z with rfl | rfl
    · exact ⟨hzQ, hnot.mp hzQ⟩
    · exact ⟨hnot.mpr hzQ, hzQ⟩
  have he₃_in : e₃ ∈ Ein t h Q := by
    have hnot : e₃ ∉ Cut t h Q := by
      intro hc
      rcases hcut12 e₃ hc with h1 | h2
      · rw [he₃c] at h1; exact absurd h1 (by decide)
      · rw [he₃c] at h2; exact absurd h2 (by decide)
    simp only [Cut, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
    simp only [Ein, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases he₃z with rfl | rfl
    · exact ⟨hzQ, hnot.mp hzQ⟩
    · exact ⟨hnot.mpr hzQ, hzQ⟩
  have he₀_ne_e₃ : e₀ ≠ e₃ := fun heq => by rw [heq, he₃c] at he₀c; contradiction
  let u : V := if t e₀ = z then h e₀ else t e₀
  let w : V := if t e₃ = z then h e₃ else t e₃
  have huQ : u ∈ Q := by
    have hmem := (Finset.mem_filter.mp he₀_in).2
    dsimp only [u]; split_ifs <;> tauto
  have hwQ : w ∈ Q := by
    have hmem := (Finset.mem_filter.mp he₃_in).2
    dsimp only [w]; split_ifs <;> tauto
  have hzu : z ≠ u := by
    have hnl := no_loop_of_girth t h hgirth e₀
    dsimp only [u]
    rcases he₀z with ht | hh
    · simp only [if_pos ht]; rw [← ht]; exact hnl
    · by_cases ht : t e₀ = z
      · exact (hnl (ht.trans hh.symm)).elim
      · simp only [if_neg ht]; rw [← hh]; exact hnl.symm
  have hzw : z ≠ w := by
    have hnl := no_loop_of_girth t h hgirth e₃
    dsimp only [w]
    rcases he₃z with ht | hh
    · simp only [if_pos ht]; rw [← ht]; exact hnl
    · by_cases ht : t e₃ = z
      · exact (hnl (ht.trans hh.symm)).elim
      · simp only [if_neg ht]; rw [← hh]; exact hnl.symm
  have huw : u ≠ w := by
    intro heq
    have hsame : (t e₀ = t e₃ ∧ h e₀ = h e₃) ∨ (t e₀ = h e₃ ∧ h e₀ = t e₃) := by
      dsimp only [u, w] at heq
      rcases he₀z with ht0 | hh0 <;> rcases he₃z with ht3 | hh3
      · simp only [if_pos ht0, if_pos ht3] at heq
        exact Or.inl ⟨ht0.trans ht3.symm, heq⟩
      · have hnt3 : t e₃ ≠ z := fun h' => no_loop_of_girth t h hgirth e₃ (h'.trans hh3.symm)
        simp only [if_pos ht0, if_neg hnt3] at heq
        exact Or.inr ⟨ht0.trans hh3.symm, heq⟩
      · have hnt0 : t e₀ ≠ z := fun h' => no_loop_of_girth t h hgirth e₀ (h'.trans hh0.symm)
        simp only [if_neg hnt0, if_pos ht3] at heq
        exact Or.inr ⟨heq, hh0.trans ht3.symm⟩
      · have hnt0 : t e₀ ≠ z := fun h' => no_loop_of_girth t h hgirth e₀ (h'.trans hh0.symm)
        have hnt3 : t e₃ ≠ z := fun h' => no_loop_of_girth t h hgirth e₃ (h'.trans hh3.symm)
        simp only [if_neg hnt0, if_neg hnt3] at heq
        exact Or.inl ⟨heq, hh0.trans hh3.symm⟩
    exact no_parallel_of_girth t h hgirth he₀_ne_e₃ hsame
  have hQ_ge3 : 3 ≤ Q.card := by
    have hsub : ({z, u, w} : Finset V) ⊆ Q := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hc : ({z, u, w} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [huw]
      · simp [hzu, hzw]
    calc 3 = ({z, u, w} : Finset V).card := hc.symm
      _ ≤ Q.card := Finset.card_le_card hsub
  -- Cut Q splits into color 1 and color 2
  have hcut_split : (Cut t h Q).card =
      ((Cut t h Q).filter (fun e => c e = 1)).card +
      ((Cut t h Q).filter (fun e => c e = 2)).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext e
      simp only [Finset.mem_union, Finset.mem_filter]
      exact ⟨fun he => (hcut12 e he).elim (fun h1 => Or.inl ⟨he, h1⟩) (fun h2 => Or.inr ⟨he, h2⟩),
             fun hor => hor.elim (fun h1 => h1.1) (fun h2 => h2.1)⟩
    · rw [Finset.disjoint_left]
      intro e h1 h2
      simp only [Finset.mem_filter] at h1 h2
      rw [h1.2] at h2; exact absurd h2.2 (by decide)
  -- Handshaking for color 1 and color 2 on Q
  have hh1 := sum_degP_eq t h (fun e => c e = 1) Q
  have hh1' : Q.card = 2 * ((Finset.univ : Finset E).filter (fun e => c e = 1 ∧ t e ∈ Q ∧ h e ∈ Q)).card +
      ((Cut t h Q).filter (fun e => c e = 1)).card := by
    simpa [hC1] using hh1
  have hh2 := sum_degP_eq t h (fun e => c e = 2) Q
  have hsum2 : ∑ v ∈ Q, DegP t h (fun e => c e = 2) v = Q.card - 1 := by
    have hval : ∀ v ∈ Q, DegP t h (fun e => c e = 2) v = if v = z then 0 else 1 := by
      intro v hv
      by_cases hvz : v = z
      · subst hvz; simp [(hC2_in v hzZ).1]
      · have hvZ : v ∉ Z := by
          intro hZ
          have : v ∈ Q ∩ Z := Finset.mem_inter.mpr ⟨hv, hZ⟩
          rw [hz_eq, Finset.mem_singleton] at this
          exact hvz this
        simp [hvz, hC2_out v hvZ]
    rw [Finset.sum_congr rfl hval]
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul, mul_one]
    have heq : Q.filter (fun v => ¬ v = z) = Q.erase z := by
      ext v; simp [Finset.mem_erase, and_comm]
    rw [heq, Finset.card_erase_of_mem hzQ]
  rw [hsum2] at hh2
  have hodd : (Cut t h Q).card % 2 = 1 := by omega
  -- Total handshaking on Q
  have hhT := sum_degP_eq t h (fun _ => True) Q
  have hhT' : 3 * Q.card = 2 * (Ein t h Q).card + (Cut t h Q).card := by
    have h1 : (Finset.univ : Finset E).filter (fun e => True ∧ t e ∈ Q ∧ h e ∈ Q) = Ein t h Q := by
      ext e; simp [Ein]
    have h2 : (Cut t h Q).filter (fun _ => True) = Cut t h Q := by ext e; simp
    rw [h1, h2] at hhT
    simp only [hdeg, Finset.sum_const, smul_eq_mul] at hhT
    omega
  -- Prove 5 ≤ (Cut t h Q).card
  have hge5 : 5 ≤ (Cut t h Q).card := by
    by_contra hlt
    have hc1 := hclosed Q
    have hc3 : (Cut t h Q).card = 3 := by omega
    have hcycQ : HasCycle t h Q := by
      by_contra hno
      have hfor := ein_card_lt_of_no_cycle t h Q ⟨z, hzQ⟩ hno
      omega
    have := hcyc6 Q hcycQ hcyc_compl
    omega
  refine ⟨hodd, hge5, ?_⟩
  intro h5
  have hnoCyc : ¬ HasCycle t h Q := by
    intro hcycQ
    have := hcyc6 Q hcycQ hcyc_compl
    omega
  have hfor := ein_card_lt_of_no_cycle t h Q ⟨z, hzQ⟩ hnoCyc
  have hQ3 : Q.card = 3 := by omega
  have hE2 : (Ein t h Q).card = 2 := by omega
  have hEin_eq : Ein t h Q = {e₀, e₃} := by
    symm
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;> assumption
    · rw [hE2, Finset.card_pair he₀_ne_e₃]
  have hno1 : ((Finset.univ : Finset E).filter (fun e => c e = 1 ∧ t e ∈ Q ∧ h e ∈ Q)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro e _ ⟨hc1, htQ, hhQ⟩
    have : e ∈ Ein t h Q := by simp [Ein, htQ, hhQ]
    rw [hEin_eq, Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl
    · rw [he₀c] at hc1; contradiction
    · rw [he₃c] at hc1; contradiction
  have hno2 : ((Finset.univ : Finset E).filter (fun e => c e = 2 ∧ t e ∈ Q ∧ h e ∈ Q)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro e _ ⟨hc2, htQ, hhQ⟩
    have : e ∈ Ein t h Q := by simp [Ein, htQ, hhQ]
    rw [hEin_eq, Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl
    · rw [he₀c] at hc2; contradiction
    · rw [he₃c] at hc2; contradiction
  have hc1_3 : ((Cut t h Q).filter (fun e => c e = 1)).card = 3 := by omega
  have hc2_2 : ((Cut t h Q).filter (fun e => c e = 2)).card = 2 := by omega
  have hQ_eq : Q = {z, u, w} := by
    symm
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    · rw [hQ3, Finset.card_insert_of_notMem (by simp [hzu, hzw]),
        Finset.card_insert_of_notMem (by simp [huw]), Finset.card_singleton]
  have he₀_ends : (t e₀ = z ∧ h e₀ = u) ∨ (h e₀ = z ∧ t e₀ = u) := by
    dsimp only [u]
    rcases he₀z with ht | hh
    · exact Or.inl ⟨ht, by simp [ht]⟩
    · have hnt : t e₀ ≠ z := fun h' => no_loop_of_girth t h hgirth e₀ (h'.trans hh.symm)
      exact Or.inr ⟨hh, by simp [hnt]⟩
  have he₃_ends : (t e₃ = z ∧ h e₃ = w) ∨ (h e₃ = z ∧ t e₃ = w) := by
    dsimp only [w]
    rcases he₃z with ht | hh
    · exact Or.inl ⟨ht, by simp [ht]⟩
    · have hnt : t e₃ ≠ z := fun h' => no_loop_of_girth t h hgirth e₃ (h'.trans hh.symm)
      exact Or.inr ⟨hh, by simp [hnt]⟩
  have hdeg_u : ((Ein t h Q).filter (fun e => t e = u)).card +
      ((Ein t h Q).filter (fun e => h e = u)).card = 1 := by
    rw [hEin_eq]
    have hcard_pair : ∀ (P : E → Prop) [DecidablePred P],
        (({e₀, e₃} : Finset E).filter P).card =
        (if P e₀ then 1 else 0) + (if P e₃ then 1 else 0) := by
      intro P _; rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_pair he₀_ne_e₃]
    rw [hcard_pair, hcard_pair]
    rcases he₀_ends with ⟨ht0, hh0⟩ | ⟨hh0, ht0⟩ <;> rcases he₃_ends with ⟨ht3, hh3⟩ | ⟨hh3, ht3⟩ <;>
      simp [ht0, hh0, ht3, hh3, hzu, huw.symm]
  have hdeg_w : ((Ein t h Q).filter (fun e => t e = w)).card +
      ((Ein t h Q).filter (fun e => h e = w)).card = 1 := by
    rw [hEin_eq]
    have hcard_pair : ∀ (P : E → Prop) [DecidablePred P],
        (({e₀, e₃} : Finset E).filter P).card =
        (if P e₀ then 1 else 0) + (if P e₃ then 1 else 0) := by
      intro P _; rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_pair he₀_ne_e₃]
    rw [hcard_pair, hcard_pair]
    rcases he₀_ends with ⟨ht0, hh0⟩ | ⟨hh0, ht0⟩ <;> rcases he₃_ends with ⟨ht3, hh3⟩ | ⟨hh3, ht3⟩ <;>
      simp [ht0, hh0, ht3, hh3, hzw, huw]
  refine ⟨hQ3, hE2, hc1_3, hc2_2, z, u, w, hzQ, huQ, hwQ, huw, hzu, hzw, fun v hv => ?_⟩
  rw [hQ_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr ⟨rfl, hdeg_u, hdeg_w⟩)

-- Impossibility of two adjacent quadrants on the same side of a bad 6-cut both having cut size 5
lemma no_two_adjacent_five (c : E → Fin 4) (A S Q₁ Q₂ : Finset V)
    (hdisj : Disjoint Q₁ Q₂) (hunion : Q₁ ∪ Q₂ = S)
    (hflow : ∀ e : E, (c e = 1 ∨ c e = 2) → ¬ (t e ∈ A ↔ h e ∈ A))
    (hgirth : ∀ g : E → ZMod 2, Circ2 t h g → (∃ e : E, g e ≠ 0) →
      6 ≤ ((Finset.univ : Finset E).filter (fun e => g e ≠ 0)).card)
    (hcycS : HasCycle t h S)
    (hcutS : (Cut t h S).card = 6)
    (hc1S : ((Cut t h S).filter (fun e => c e = 1)).card = 4)
    (hc2S : ((Cut t h S).filter (fun e => c e = 2)).card = 2)
    (hbadS : (3 : ℤ) * ((Cut t h S).card : ℤ) <
      (5 : ℤ) * |((S ∩ A).card : ℤ) - ((S \ A).card : ℤ)|)
    (hQ₁_card : Q₁.card = 3) (hQ₁_E : (Ein t h Q₁).card = 2)
    (hQ₁_cut : (Cut t h Q₁).card = 5)
    (hQ₁_c1 : ((Cut t h Q₁).filter (fun e => c e = 1)).card = 3)
    (hQ₁_c2 : ((Cut t h Q₁).filter (fun e => c e = 2)).card = 2)
    (u₁ w₁ : V) (hu₁ : u₁ ∈ Q₁) (hw₁ : w₁ ∈ Q₁) (huw₁ : u₁ ≠ w₁)
    (hdu₁ : ((Ein t h Q₁).filter (fun e => t e = u₁)).card +
      ((Ein t h Q₁).filter (fun e => h e = u₁)).card = 1)
    (hdw₁ : ((Ein t h Q₁).filter (fun e => t e = w₁)).card +
      ((Ein t h Q₁).filter (fun e => h e = w₁)).card = 1)
    (hQ₂_card : Q₂.card = 3) (hQ₂_E : (Ein t h Q₂).card = 2)
    (hQ₂_cut : (Cut t h Q₂).card = 5)
    (hQ₂_c1 : ((Cut t h Q₂).filter (fun e => c e = 1)).card = 3)
    (hQ₂_c2 : ((Cut t h Q₂).filter (fun e => c e = 2)).card = 2)
    (u₂ w₂ : V) (hu₂ : u₂ ∈ Q₂) (hw₂ : w₂ ∈ Q₂) (huw₂ : u₂ ≠ w₂)
    (hdu₂ : ((Ein t h Q₂).filter (fun e => t e = u₂)).card +
      ((Ein t h Q₂).filter (fun e => h e = u₂)).card = 1)
    (hdw₂ : ((Ein t h Q₂).filter (fun e => t e = w₂)).card +
      ((Ein t h Q₂).filter (fun e => h e = w₂)).card = 1) : False := by
  let B : Finset E := (Finset.univ : Finset E).filter (fun e =>
    (t e ∈ Q₁ ∧ h e ∈ Q₂) ∨ (t e ∈ Q₂ ∧ h e ∈ Q₁))
  have hB_card : B.card = 2 := by
    have hc := cut_disjoint_union_add t h (fun _ => True) hdisj
    have h1 : ∀ U, ((Cut t h U).filter (fun _ => True)).card = (Cut t h U).card := by
      intro U; simp
    have h2 : ((Finset.univ : Finset E).filter (fun e => True ∧
        ((t e ∈ Q₁ ∧ h e ∈ Q₂) ∨ (t e ∈ Q₂ ∧ h e ∈ Q₁)))).card = B.card := by
      simp [B]
    rw [h1, h1, h1, h2, hunion] at hc
    omega
  have hB1_card : (B.filter (fun e => c e = 1)).card = 1 := by
    have hc := cut_disjoint_union_add t h (fun e => c e = 1) hdisj
    have h2 : ((Finset.univ : Finset E).filter (fun e => c e = 1 ∧
        ((t e ∈ Q₁ ∧ h e ∈ Q₂) ∨ (t e ∈ Q₂ ∧ h e ∈ Q₁)))).card =
        (B.filter (fun e => c e = 1)).card := by
      congr 1; ext e; simp [B, and_comm]
    rw [h2, hunion] at hc
    omega
  have hB2_card : (B.filter (fun e => c e = 2)).card = 1 := by
    have hc := cut_disjoint_union_add t h (fun e => c e = 2) hdisj
    have h2 : ((Finset.univ : Finset E).filter (fun e => c e = 2 ∧
        ((t e ∈ Q₁ ∧ h e ∈ Q₂) ∨ (t e ∈ Q₂ ∧ h e ∈ Q₁)))).card =
        (B.filter (fun e => c e = 2)).card := by
      congr 1; ext e; simp [B, and_comm]
    rw [h2, hunion] at hc
    omega
  obtain ⟨e₁, he₁_eq⟩ := Finset.card_eq_one.mp hB1_card
  obtain ⟨e₂, he₂_eq⟩ := Finset.card_eq_one.mp hB2_card
  have he₁_mem : e₁ ∈ B.filter (fun e => c e = 1) := by rw [he₁_eq]; simp
  have he₂_mem : e₂ ∈ B.filter (fun e => c e = 2) := by rw [he₂_eq]; simp
  have he₁B : e₁ ∈ B := (Finset.mem_filter.mp he₁_mem).1
  have he₁c : c e₁ = 1 := (Finset.mem_filter.mp he₁_mem).2
  have he₂B : e₂ ∈ B := (Finset.mem_filter.mp he₂_mem).1
  have he₂c : c e₂ = 2 := (Finset.mem_filter.mp he₂_mem).2
  have he₁_ne_e₂ : e₁ ≠ e₂ := fun heq => by rw [heq, he₂c] at he₁c; contradiction
  have hB_eq : B = {e₁, e₂} := by
    symm
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;> assumption
    · rw [hB_card, Finset.card_pair he₁_ne_e₂]
  -- Ein S = Ein Q₁ ∪ Ein Q₂ ∪ B (pairwise disjoint)
  have hEinS_eq : Ein t h S = Ein t h Q₁ ∪ Ein t h Q₂ ∪ B := by
    ext e
    simp only [Ein, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, ← hunion]
    tauto
  have hd12 : Disjoint (Ein t h Q₁) (Ein t h Q₂) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    exact Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1
  have hd12B : Disjoint (Ein t h Q₁ ∪ Ein t h Q₂) B := by
    rw [Finset.disjoint_left]
    intro e h12 hB
    have hB' := (Finset.mem_filter.mp hB).2
    rcases Finset.mem_union.mp h12 with h1 | h2
    · have h1' := (Finset.mem_filter.mp h1).2
      rcases hB' with ⟨_, hh2⟩ | ⟨ht2, _⟩
      · exact Finset.disjoint_left.mp hdisj h1'.2 hh2
      · exact Finset.disjoint_left.mp hdisj h1'.1 ht2
    · have h2' := (Finset.mem_filter.mp h2).2
      rcases hB' with ⟨ht1, _⟩ | ⟨_, hh1⟩
      · exact Finset.disjoint_left.mp hdisj ht1 h2'.1
      · exact Finset.disjoint_left.mp hdisj hh1 h2'.2
  have hEinS_card : (Ein t h S).card = 6 := by
    rw [hEinS_eq, Finset.card_union_of_disjoint hd12B, Finset.card_union_of_disjoint hd12,
      hQ₁_E, hQ₂_E, hB_card]
  -- Extract cycle g in S; by GirthGe6, support of g = Ein S!
  obtain ⟨g, hgne, hgsupp, hgcirc⟩ := hcycS
  let supp := (Finset.univ : Finset E).filter (fun e => g e ≠ 0)
  have hsupp_sub : supp ⊆ Ein t h S := by
    intro e he
    simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at he
    simp only [Ein, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hgsupp e he
  have hsupp_eq : supp = Ein t h S :=
    Finset.eq_of_subset_of_card_le hsupp_sub (by rw [hEinS_card]; exact hgirth g hgcirc hgne)
  -- Every vertex v has even degree in Ein S!
  have heven_deg : ∀ v : V,
      (((Ein t h S).filter (fun e => t e = v)).card +
       ((Ein t h S).filter (fun e => h e = v)).card) % 2 = 0 := by
    intro v
    have hsum := hgcirc v
    have hg1 : ∀ e : E, g e = if e ∈ Ein t h S then (1 : ZMod 2) else 0 := by
      intro e
      by_cases he : e ∈ Ein t h S
      · rw [if_pos he]
        have hmem : e ∈ supp := by rwa [hsupp_eq]
        have hne : g e ≠ 0 := (Finset.mem_filter.mp hmem).2
        generalize g e = a at hne ⊢
        fin_cases a
        · exact (hne rfl).elim
        · rfl
      · rw [if_neg he]
        by_contra hne
        have hmem : e ∈ supp := by simp [supp, hne]
        rw [hsupp_eq] at hmem
        exact he hmem
    simp_rw [hg1] at hsum
    have hcast : (∑ e : E, ((if t e = v then (if e ∈ Ein t h S then (1 : ZMod 2) else 0) else 0) +
        (if h e = v then (if e ∈ Ein t h S then (1 : ZMod 2) else 0) else 0))) =
        ((((Ein t h S).filter (fun e => t e = v)).card +
          ((Ein t h S).filter (fun e => h e = v)).card : ℕ) : ZMod 2) := by
      rw [Nat.cast_add, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
        have hfl : ∑ e ∈ Ein t h S, (if t e = v then (1 : ZMod 2) else 0) =
            ∑ e : E, if e ∈ Ein t h S then (if t e = v then (1 : ZMod 2) else 0) else 0 := by
          symm
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        rw [hfl]
        refine Finset.sum_congr rfl fun e _ => ?_
        by_cases ht : t e = v <;> by_cases he : e ∈ Ein t h S <;> simp [ht, he]
      · rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
        have hfl : ∑ e ∈ Ein t h S, (if h e = v then (1 : ZMod 2) else 0) =
            ∑ e : E, if e ∈ Ein t h S then (if h e = v then (1 : ZMod 2) else 0) else 0 := by
          symm
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        rw [hfl]
        refine Finset.sum_congr rfl fun e _ => ?_
        by_cases hh : h e = v <;> by_cases he : e ∈ Ein t h S <;> simp [hh, he]
    rw [hcast] at hsum
    have hdvd : (2 : ℕ) ∣ ((Ein t h S).filter (fun e => t e = v)).card +
        ((Ein t h S).filter (fun e => h e = v)).card :=
      (ZMod.natCast_eq_zero_iff _ 2).mp hsum
    omega
  -- Split Ein S degree of v ∈ Q₁ into Ein Q₁ degree + B degree
  have hdeg_B_pos1 : ∀ v ∈ Q₁,
      (((Ein t h Q₁).filter (fun e => t e = v)).card +
       ((Ein t h Q₁).filter (fun e => h e = v)).card) = 1 →
      ∃ e ∈ B, t e = v ∨ h e = v := by
    intro v hv hd1
    have hnoQ2t : ((Ein t h Q₂).filter (fun e => t e = v)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro e he ht
      exact Finset.disjoint_left.mp hdisj hv (ht ▸ (Finset.mem_filter.mp he).2.1)
    have hnoQ2h : ((Ein t h Q₂).filter (fun e => h e = v)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro e he hh
      exact Finset.disjoint_left.mp hdisj hv (hh ▸ (Finset.mem_filter.mp he).2.2)
    have hst : ((Ein t h S).filter (fun e => t e = v)).card =
        ((Ein t h Q₁).filter (fun e => t e = v)).card + (B.filter (fun e => t e = v)).card := by
      have hdA : Disjoint ((Ein t h Q₁ ∪ Ein t h Q₂).filter (fun e => t e = v))
          (B.filter (fun e => t e = v)) :=
        Finset.disjoint_left.mpr fun e h1 h2 =>
          Finset.disjoint_left.mp hd12B (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1
      have hdB : Disjoint ((Ein t h Q₁).filter (fun e => t e = v))
          ((Ein t h Q₂).filter (fun e => t e = v)) :=
        Finset.disjoint_left.mpr fun e h1 h2 =>
          Finset.disjoint_left.mp hd12 (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1
      rw [hEinS_eq, Finset.filter_union, Finset.card_union_of_disjoint hdA,
        Finset.filter_union, Finset.card_union_of_disjoint hdB, hnoQ2t, add_zero]
    have hsh : ((Ein t h S).filter (fun e => h e = v)).card =
        ((Ein t h Q₁).filter (fun e => h e = v)).card + (B.filter (fun e => h e = v)).card := by
      have hdA : Disjoint ((Ein t h Q₁ ∪ Ein t h Q₂).filter (fun e => h e = v))
          (B.filter (fun e => h e = v)) :=
        Finset.disjoint_left.mpr fun e h1 h2 =>
          Finset.disjoint_left.mp hd12B (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1
      have hdB : Disjoint ((Ein t h Q₁).filter (fun e => h e = v))
          ((Ein t h Q₂).filter (fun e => h e = v)) :=
        Finset.disjoint_left.mpr fun e h1 h2 =>
          Finset.disjoint_left.mp hd12 (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1
      rw [hEinS_eq, Finset.filter_union, Finset.card_union_of_disjoint hdA,
        Finset.filter_union, Finset.card_union_of_disjoint hdB, hnoQ2h, add_zero]
    have hev := heven_deg v
    rw [hst, hsh] at hev
    have hpos : 0 < (B.filter (fun e => t e = v)).card + (B.filter (fun e => h e = v)).card := by
      omega
    by_cases ht : 0 < (B.filter (fun e => t e = v)).card
    · obtain ⟨e, he⟩ := Finset.card_pos.mp ht
      exact ⟨e, (Finset.mem_filter.mp he).1, Or.inl (Finset.mem_filter.mp he).2⟩
    · have hh : 0 < (B.filter (fun e => h e = v)).card := by omega
      obtain ⟨e, he⟩ := Finset.card_pos.mp hh
      exact ⟨e, (Finset.mem_filter.mp he).1, Or.inr (Finset.mem_filter.mp he).2⟩
  have hdeg_B_pos2 : ∀ v ∈ Q₂,
      (((Ein t h Q₂).filter (fun e => t e = v)).card +
       ((Ein t h Q₂).filter (fun e => h e = v)).card) = 1 →
      ∃ e ∈ B, t e = v ∨ h e = v := by
    intro v hv hd1
    have hnoQ1t : ((Ein t h Q₁).filter (fun e => t e = v)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro e he ht
      exact Finset.disjoint_left.mp hdisj (ht ▸ (Finset.mem_filter.mp he).2.1) hv
    have hnoQ1h : ((Ein t h Q₁).filter (fun e => h e = v)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro e he hh
      exact Finset.disjoint_left.mp hdisj (hh ▸ (Finset.mem_filter.mp he).2.2) hv
    have hst : ((Ein t h S).filter (fun e => t e = v)).card =
        ((Ein t h Q₂).filter (fun e => t e = v)).card + (B.filter (fun e => t e = v)).card := by
      have hdA : Disjoint ((Ein t h Q₁ ∪ Ein t h Q₂).filter (fun e => t e = v))
          (B.filter (fun e => t e = v)) :=
        Finset.disjoint_left.mpr fun e h1 h2 =>
          Finset.disjoint_left.mp hd12B (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1
      have hdB : Disjoint ((Ein t h Q₁).filter (fun e => t e = v))
          ((Ein t h Q₂).filter (fun e => t e = v)) :=
        Finset.disjoint_left.mpr fun e h1 h2 =>
          Finset.disjoint_left.mp hd12 (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1
      rw [hEinS_eq, Finset.filter_union, Finset.card_union_of_disjoint hdA,
        Finset.filter_union, Finset.card_union_of_disjoint hdB, hnoQ1t, zero_add]
    have hsh : ((Ein t h S).filter (fun e => h e = v)).card =
        ((Ein t h Q₂).filter (fun e => h e = v)).card + (B.filter (fun e => h e = v)).card := by
      have hdA : Disjoint ((Ein t h Q₁ ∪ Ein t h Q₂).filter (fun e => h e = v))
          (B.filter (fun e => h e = v)) :=
        Finset.disjoint_left.mpr fun e h1 h2 =>
          Finset.disjoint_left.mp hd12B (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1
      have hdB : Disjoint ((Ein t h Q₁).filter (fun e => h e = v))
          ((Ein t h Q₂).filter (fun e => h e = v)) :=
        Finset.disjoint_left.mpr fun e h1 h2 =>
          Finset.disjoint_left.mp hd12 (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1
      rw [hEinS_eq, Finset.filter_union, Finset.card_union_of_disjoint hdA,
        Finset.filter_union, Finset.card_union_of_disjoint hdB, hnoQ1h, zero_add]
    have hev := heven_deg v
    rw [hst, hsh] at hev
    have hpos : 0 < (B.filter (fun e => t e = v)).card + (B.filter (fun e => h e = v)).card := by
      omega
    by_cases ht : 0 < (B.filter (fun e => t e = v)).card
    · obtain ⟨e, he⟩ := Finset.card_pos.mp ht
      exact ⟨e, (Finset.mem_filter.mp he).1, Or.inl (Finset.mem_filter.mp he).2⟩
    · have hh : 0 < (B.filter (fun e => h e = v)).card := by omega
      obtain ⟨e, he⟩ := Finset.card_pos.mp hh
      exact ⟨e, (Finset.mem_filter.mp he).1, Or.inr (Finset.mem_filter.mp he).2⟩
  -- Deduce that the 4 endpoints of e₁ and e₂ are pairwise distinct in S!
  let endQ₁ (e : E) : V := if t e ∈ Q₁ then t e else h e
  let endQ₂ (e : E) : V := if t e ∈ Q₂ then t e else h e
  have hendB : ∀ e ∈ B, endQ₁ e ∈ Q₁ ∧ endQ₂ e ∈ Q₂ ∧
      ((t e = endQ₁ e ∧ h e = endQ₂ e) ∨ (h e = endQ₁ e ∧ t e = endQ₂ e)) := by
    intro e he
    have hmem := (Finset.mem_filter.mp he).2
    rcases hmem with ⟨ht1, hh2⟩ | ⟨ht2, hh1⟩
    · have hnt2 : t e ∉ Q₂ := fun h' => Finset.disjoint_left.mp hdisj ht1 h'
      refine ⟨by simp [endQ₁, ht1], by simp [endQ₂, hnt2, hh2], Or.inl ⟨by simp [endQ₁, ht1], by simp [endQ₂, hnt2]⟩⟩
    · have hnt1 : t e ∉ Q₁ := fun h' => Finset.disjoint_left.mp hdisj h' ht2
      refine ⟨by simp [endQ₁, hnt1, hh1], by simp [endQ₂, ht2], Or.inr ⟨by simp [endQ₁, hnt1], by simp [endQ₂, ht2]⟩⟩
  have hQ₁_end_ne : endQ₁ e₁ ≠ endQ₁ e₂ := by
    intro heq
    obtain ⟨ea, heaB, hea⟩ := hdeg_B_pos1 u₁ hu₁ hdu₁
    obtain ⟨eb, hebB, heb⟩ := hdeg_B_pos1 w₁ hw₁ hdw₁
    have hpick : ∀ e ∈ B, ∀ v ∈ Q₁, (t e = v ∨ h e = v) → endQ₁ e = v := by
      intro e he v hv hor
      obtain ⟨h1, h2, hor'⟩ := hendB e he
      rcases hor' with ⟨ht, hh⟩ | ⟨hh, ht⟩ <;> rcases hor with h' | h'
      · exact ht.symm.trans h'
      · exact (Finset.disjoint_left.mp hdisj hv ((hh.symm.trans h') ▸ h2)).elim
      · exact (Finset.disjoint_left.mp hdisj hv ((ht.symm.trans h') ▸ h2)).elim
      · exact hh.symm.trans h'
    have h1 := hpick ea heaB u₁ hu₁ hea
    have h2 := hpick eb hebB w₁ hw₁ heb
    rw [hB_eq, Finset.mem_insert, Finset.mem_singleton] at heaB hebB
    rcases heaB with rfl | rfl <;> rcases hebB with rfl | rfl
    · exact huw₁ (h1.symm.trans h2)
    · exact huw₁ (h1.symm.trans (heq.trans h2))
    · exact huw₁ (h1.symm.trans (heq.symm.trans h2))
    · exact huw₁ (h1.symm.trans h2)
  have hQ₂_end_ne : endQ₂ e₁ ≠ endQ₂ e₂ := by
    intro heq
    obtain ⟨ea, heaB, hea⟩ := hdeg_B_pos2 u₂ hu₂ hdu₂
    obtain ⟨eb, hebB, heb⟩ := hdeg_B_pos2 w₂ hw₂ hdw₂
    have hpick : ∀ e ∈ B, ∀ v ∈ Q₂, (t e = v ∨ h e = v) → endQ₂ e = v := by
      intro e he v hv hor
      obtain ⟨h1, h2, hor'⟩ := hendB e he
      rcases hor' with ⟨ht, hh⟩ | ⟨hh, ht⟩ <;> rcases hor with h' | h'
      · exact (Finset.disjoint_left.mp hdisj ((ht.symm.trans h') ▸ h1) hv).elim
      · exact hh.symm.trans h'
      · exact ht.symm.trans h'
      · exact (Finset.disjoint_left.mp hdisj ((hh.symm.trans h') ▸ h1) hv).elim
    have h1 := hpick ea heaB u₂ hu₂ hea
    have h2 := hpick eb hebB w₂ hw₂ heb
    rw [hB_eq, Finset.mem_insert, Finset.mem_singleton] at heaB hebB
    rcases heaB with rfl | rfl <;> rcases hebB with rfl | rfl
    · exact huw₂ (h1.symm.trans h2)
    · exact huw₂ (h1.symm.trans (heq.trans h2))
    · exact huw₂ (h1.symm.trans (heq.symm.trans h2))
    · exact huw₂ (h1.symm.trans h2)
  -- Each of e₁, e₂ puts one endpoint in S ∩ A and one in S \ A; and all 4 endpoints are distinct!
  obtain ⟨h11, h12, h1or⟩ := hendB e₁ he₁B
  obtain ⟨h21, h22, h2or⟩ := hendB e₂ he₂B
  have hf1 : ¬ (endQ₁ e₁ ∈ A ↔ endQ₂ e₁ ∈ A) := by
    have := hflow e₁ (Or.inl he₁c)
    rcases h1or with ⟨ht, hh⟩ | ⟨hh, ht⟩ <;> rw [ht, hh] at this <;> tauto
  have hf2 : ¬ (endQ₁ e₂ ∈ A ↔ endQ₂ e₂ ∈ A) := by
    have := hflow e₂ (Or.inr he₂c)
    rcases h2or with ⟨ht, hh⟩ | ⟨hh, ht⟩ <;> rw [ht, hh] at this <;> tauto
  let a₁ := if endQ₁ e₁ ∈ A then endQ₁ e₁ else endQ₂ e₁
  let b₁ := if endQ₁ e₁ ∈ A then endQ₂ e₁ else endQ₁ e₁
  let a₂ := if endQ₁ e₂ ∈ A then endQ₁ e₂ else endQ₂ e₂
  let b₂ := if endQ₁ e₂ ∈ A then endQ₂ e₂ else endQ₁ e₂
  have ha₁ : a₁ ∈ S ∩ A := by
    dsimp only [a₁]; split_ifs with hA
    · exact Finset.mem_inter.mpr ⟨hunion ▸ Finset.mem_union_left _ h11, hA⟩
    · have hA2 : endQ₂ e₁ ∈ A := by by_contra h'; exact hf1 (iff_of_false hA h')
      exact Finset.mem_inter.mpr ⟨hunion ▸ Finset.mem_union_right _ h12, hA2⟩
  have hb₁ : b₁ ∈ S \ A := by
    dsimp only [b₁]; split_ifs with hA
    · have hA2 : endQ₂ e₁ ∉ A := fun h' => hf1 (iff_of_true hA h')
      exact Finset.mem_sdiff.mpr ⟨hunion ▸ Finset.mem_union_right _ h12, hA2⟩
    · exact Finset.mem_sdiff.mpr ⟨hunion ▸ Finset.mem_union_left _ h11, hA⟩
  have ha₂ : a₂ ∈ S ∩ A := by
    dsimp only [a₂]; split_ifs with hA
    · exact Finset.mem_inter.mpr ⟨hunion ▸ Finset.mem_union_left _ h21, hA⟩
    · have hA2 : endQ₂ e₂ ∈ A := by by_contra h'; exact hf2 (iff_of_false hA h')
      exact Finset.mem_inter.mpr ⟨hunion ▸ Finset.mem_union_right _ h22, hA2⟩
  have hb₂ : b₂ ∈ S \ A := by
    dsimp only [b₂]; split_ifs with hA
    · have hA2 : endQ₂ e₂ ∉ A := fun h' => hf2 (iff_of_true hA h')
      exact Finset.mem_sdiff.mpr ⟨hunion ▸ Finset.mem_union_right _ h22, hA2⟩
    · exact Finset.mem_sdiff.mpr ⟨hunion ▸ Finset.mem_union_left _ h21, hA⟩
  have ha_ne : a₁ ≠ a₂ := by
    dsimp only [a₁, a₂]; split_ifs
    · exact hQ₁_end_ne
    · intro h'; exact Finset.disjoint_left.mp hdisj h11 (h' ▸ h22)
    · intro h'; exact Finset.disjoint_left.mp hdisj h21 (h' ▸ h12)
    · exact hQ₂_end_ne
  have hb_ne : b₁ ≠ b₂ := by
    dsimp only [b₁, b₂]; split_ifs
    · exact hQ₂_end_ne
    · intro h'; exact Finset.disjoint_left.mp hdisj h21 (h' ▸ h12)
    · intro h'; exact Finset.disjoint_left.mp hdisj h11 (h' ▸ h22)
    · exact hQ₁_end_ne
  have hSA_ge2 : 2 ≤ (S ∩ A).card := by
    calc 2 = ({a₁, a₂} : Finset V).card := (Finset.card_pair ha_ne).symm
      _ ≤ (S ∩ A).card := Finset.card_le_card (by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption)
  have hSB_ge2 : 2 ≤ (S \ A).card := by
    calc 2 = ({b₁, b₂} : Finset V).card := (Finset.card_pair hb_ne).symm
      _ ≤ (S \ A).card := Finset.card_le_card (by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption)
  have hS_card : S.card = 6 := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj, hQ₁_card, hQ₂_card]
  have hS_split : (S ∩ A).card + (S \ A).card = 6 := by
    rw [Finset.card_inter_add_card_sdiff, hS_card]
  rw [hcutS] at hbadS
  rcases abs_cases (((S ∩ A).card : ℤ) - ((S \ A).card : ℤ)) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega

lemma compl_bad_cut (A S : Finset V) (hbal : A.card = ((Finset.univ : Finset V) \ A).card)
    (hlt : (3 : ℤ) * ((Cut t h S).card : ℤ) < (5 : ℤ) * |((S ∩ A).card : ℤ) - ((S \ A).card : ℤ)|) :
    (3 : ℤ) * ((Cut t h ((Finset.univ : Finset V) \ S)).card : ℤ) <
      (5 : ℤ) * |((((Finset.univ : Finset V) \ S) ∩ A).card : ℤ) -
        ((((Finset.univ : Finset V) \ S) \ A).card : ℤ)| := by
  rw [cut_compl]
  have h1 : (((Finset.univ : Finset V) \ S) ∩ A).card + (S ∩ A).card = A.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext v; simp; tauto
    · rw [Finset.disjoint_left]; intro v ha hb; simp at ha hb; exact ha.1 hb.1
  have h2 : (((Finset.univ : Finset V) \ S) \ A).card + (S \ A).card =
      ((Finset.univ : Finset V) \ A).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext v; simp; tauto
    · rw [Finset.disjoint_left]; intro v ha hb; simp at ha hb; exact ha.1 hb.1
  have hneg : ((((Finset.univ : Finset V) \ S) ∩ A).card : ℤ) -
      ((((Finset.univ : Finset V) \ S) \ A).card : ℤ) =
      -(((S ∩ A).card : ℤ) - ((S \ A).card : ℤ)) := by omega
  rw [hneg, abs_neg]
  exact hlt

end Helpers

end Conjectures.FiveFlow.MazzuoccoloSteffenOddnessFourAux

theorem Conjectures.FiveFlow.MazzuoccoloSteffenOddnessFour : (by
  classical
  exact ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
    let K : Type := ZMod 5
    let BI : (E → K) → V → K := fun f x =>
      ∑ e : E, ((if t e = x then f e else (0 : K)) - (if h e = x then f e else (0 : K)))
    let Full : Prop := ∃ f : E → K, (∀ v : V, BI f v = (0 : K)) ∧ ∀ e : E, f e ≠ (0 : K)
    let Cut : Finset V → Finset E := fun S =>
      (Finset.univ : Finset E).filter (fun e : E => ¬ (t e ∈ S ↔ h e ∈ S))
    let Closed : Prop := ∀ S : Finset V, (Cut S).card ≠ 1
    let Deg : V → ℕ := fun v =>
      ((Finset.univ : Finset E).filter (fun e : E => t e = v)).card +
      ((Finset.univ : Finset E).filter (fun e : E => h e = v)).card
    let Circ2 : (E → ZMod 2) → Prop := fun g =>
      ∀ v : V, (∑ e : E, ((if t e = v then g e else (0 : ZMod 2)) +
        (if h e = v then g e else (0 : ZMod 2)))) = (0 : ZMod 2)
    let HasCycle : Finset V → Prop := fun S =>
      ∃ g : E → ZMod 2, (∃ e : E, g e ≠ (0 : ZMod 2)) ∧
        (∀ e : E, g e ≠ (0 : ZMod 2) → t e ∈ S ∧ h e ∈ S) ∧ Circ2 g
    let CycConn6 : Prop := ∀ S : Finset V, HasCycle S →
      HasCycle ((Finset.univ : Finset V) \ S) → 6 ≤ (Cut S).card
    let GirthGe6 : Prop := ∀ g : E → ZMod 2, Circ2 g → (∃ e : E, g e ≠ (0 : ZMod 2)) →
      6 ≤ ((Finset.univ : Finset E).filter (fun e : E => g e ≠ (0 : ZMod 2))).card
    let DegC : (E → Fin 4) → Fin 4 → V → ℕ := fun c col v =>
      ((Finset.univ : Finset E).filter (fun e : E => c e = col ∧ t e = v)).card +
      ((Finset.univ : Finset E).filter (fun e : E => c e = col ∧ h e = v)).card
    let AdjF2 : (E → Fin 4) → V → V → Prop := fun c x y =>
      ∃ e : E, c e ≠ (1 : Fin 4) ∧ ((t e = x ∧ h e = y) ∨ (h e = x ∧ t e = y))
    let CanonColor : (E → Fin 4) → Finset V → Prop := fun c Z =>
      (∀ v : V, DegC c (1 : Fin 4) v = 1) ∧
      (∀ v : V, v ∉ Z → DegC c (2 : Fin 4) v = 1 ∧ DegC c (0 : Fin 4) v + DegC c (3 : Fin 4) v = 1) ∧
      (∀ z ∈ Z, DegC c (2 : Fin 4) z = 0 ∧ DegC c (0 : Fin 4) z = 1 ∧ DegC c (3 : Fin 4) z = 1) ∧
      (∀ e : E, c e = (0 : Fin 4) → ¬ (t e ∈ Z ↔ h e ∈ Z)) ∧
      (∀ z₁ ∈ Z, ∀ z₂ ∈ Z, Relation.ReflTransGen (AdjF2 c) z₁ z₂ → z₁ = z₂)
    Closed → (∀ v : V, Deg v = 3) → CycConn6 → GirthGe6 →
    (∃ (c : E → Fin 4) (Z : Finset V), CanonColor c Z ∧ Z.card ≤ 4) → Full) := by
  classical
  open Conjectures.FiveFlow.MazzuoccoloSteffenOddnessFourAux in
  intro V E _ _ _ _ t h
  dsimp only
  intro hclosed hdeg hcyc6 hgirth ⟨c, Z, hcanon, hZle4⟩
  -- Invoke CanonicalFlowPartitionSwitching
  have hcfps := Conjectures.FiveFlow.CanonicalFlowPartitionSwitching V E t h c Z hdeg hcanon
  obtain ⟨⟨A₁, hFlow1⟩, hProp⟩ := hcfps
  obtain ⟨hA1_bal, hPair1, hSwitch1, hCutProp1⟩ := hProp A₁ hFlow1
  -- Show (Z ∩ A₁).card = (Z \ A₁).card and hence Z.card is even
  have hZ_bal : (Z ∩ A₁).card = (Z \ A₁).card := by
    let partner (z : V) : V :=
      if hz : z ∈ Z then Classical.choose (hPair1 z hz) else z
    have hps : ∀ z (hz : z ∈ Z),
        partner z ∈ Z ∧ partner z ≠ z ∧
        Relation.ReflTransGen (fun x y => ∃ e : E, (c e = 1 ∨ c e = 2) ∧
          ((t e = x ∧ h e = y) ∨ (h e = x ∧ t e = y))) z (partner z) ∧
        ¬ (z ∈ A₁ ↔ partner z ∈ A₁) ∧
        ∀ u ∈ Z, Relation.ReflTransGen (fun x y => ∃ e : E, (c e = 1 ∨ c e = 2) ∧
          ((t e = x ∧ h e = y) ∨ (h e = x ∧ t e = y))) z u → u = z ∨ u = partner z := by
      intro z hz; simp only [partner, dif_pos hz]; exact Classical.choose_spec (hPair1 z hz)
    have hsymm : ∀ x y : V,
        Relation.ReflTransGen (fun x y => ∃ e : E, (c e = 1 ∨ c e = 2) ∧
          ((t e = x ∧ h e = y) ∨ (h e = x ∧ t e = y))) x y →
        Relation.ReflTransGen (fun x y => ∃ e : E, (c e = 1 ∨ c e = 2) ∧
          ((t e = x ∧ h e = y) ∨ (h e = x ∧ t e = y))) y x := by
      intro x y hr
      induction hr with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih =>
        obtain ⟨e, he, hor⟩ := hstep
        exact Relation.ReflTransGen.head ⟨e, he,
          hor.elim (fun ⟨a, b⟩ => Or.inr ⟨b, a⟩) (fun ⟨a, b⟩ => Or.inl ⟨b, a⟩)⟩ ih
    have hinv : ∀ z ∈ Z, partner (partner z) = z := by
      intro z hz
      obtain ⟨hpZ, hpne, hpr, _, _⟩ := hps z hz
      obtain ⟨_, _, _, _, huniq⟩ := hps (partner z) hpZ
      rcases huniq z hz (hsymm _ _ hpr) with h1 | h2
      · exact (hpne h1.symm).elim
      · exact h2.symm
    refine Finset.card_bij (fun z _ => partner z) ?_ ?_ ?_
    · intro z hz
      have hzZ : z ∈ Z := (Finset.mem_inter.mp hz).1
      have hzA : z ∈ A₁ := (Finset.mem_inter.mp hz).2
      obtain ⟨hpZ, _, _, hnot, _⟩ := hps z hzZ
      exact Finset.mem_sdiff.mpr ⟨hpZ, fun hA => hnot (iff_of_true hzA hA)⟩
    · intro z₁ hz₁ z₂ hz₂ heq
      have h1 := hinv z₁ (Finset.mem_inter.mp hz₁).1
      have h2 := hinv z₂ (Finset.mem_inter.mp hz₂).1
      rw [heq] at h1; exact h1.symm.trans h2
    · intro w hw
      have hwZ : w ∈ Z := (Finset.mem_sdiff.mp hw).1
      have hwA : w ∉ A₁ := (Finset.mem_sdiff.mp hw).2
      obtain ⟨hpZ, _, _, hnot, _⟩ := hps w hwZ
      have hpA : partner w ∈ A₁ := by by_contra h'; exact hnot (iff_of_false hwA h')
      exact ⟨partner w, Finset.mem_inter.mpr ⟨hpZ, hpA⟩, hinv w hwZ⟩
  have hZ_even : Even Z.card := by
    have hsp := (Finset.card_inter_add_card_sdiff Z A₁).symm
    exact ⟨(Z ∩ A₁).card, by omega⟩
  -- If Z.card ≤ 2, prove Full directly via JaegerBalancedValuation + CanonicalFlowPartitionSwitching
  by_cases hZ2 : Z.card ≤ 2
  · have hjbv0 := Conjectures.FiveFlow.JaegerBalancedValuation V E t h hdeg
    refine hjbv0.mpr ⟨A₁, fun S => ?_⟩
    obtain ⟨hdk, hkc1, _, hkc2q, _, _⟩ := hCutProp1 S
    have hq_le1 : |(((S ∩ Z) ∩ A₁).card : ℤ) - (((S ∩ Z) \ A₁).card : ℤ)| ≤ 1 := by
      have hsp := (Finset.card_inter_add_card_sdiff Z A₁).symm
      have hZA_le1 : (Z ∩ A₁).card ≤ 1 := by omega
      have hZB_le1 : (Z \ A₁).card ≤ 1 := by omega
      have h1 : ((S ∩ Z) ∩ A₁).card ≤ (Z ∩ A₁).card :=
        Finset.card_le_card (Finset.inter_subset_inter_right Finset.inter_subset_right)
      have h2 : ((S ∩ Z) \ A₁).card ≤ (Z \ A₁).card :=
        Finset.card_le_card (Finset.sdiff_subset_sdiff Finset.inter_subset_right (Finset.Subset.refl _))
      rcases abs_cases ((((S ∩ Z) ∩ A₁).card : ℤ) - (((S ∩ Z) \ A₁).card : ℤ)) with ⟨ha, _⟩ | ⟨ha, _⟩ <;> omega
    have hc12_le_d : (((Cut t h S).filter (fun e : E => c e = (1 : Fin 4))).card : ℤ) +
        (((Cut t h S).filter (fun e : E => c e = (2 : Fin 4))).card : ℤ) ≤ ((Cut t h S).card : ℤ) := by
      have hdisj12 : Disjoint ((Cut t h S).filter (fun e : E => c e = (1 : Fin 4)))
          ((Cut t h S).filter (fun e : E => c e = (2 : Fin 4))) := by
        rw [Finset.disjoint_left]
        intro e he1 he2
        have h1 := (Finset.mem_filter.mp he1).2
        have h2 := (Finset.mem_filter.mp he2).2
        rw [h1] at h2; exact absurd h2 (by decide)
      have hsub : (Cut t h S).filter (fun e : E => c e = (1 : Fin 4)) ∪
          (Cut t h S).filter (fun e : E => c e = (2 : Fin 4)) ⊆ Cut t h S :=
        Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hle := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj12] at hle
      exact_mod_cast hle
    dsimp only [Cut] at hc12_le_d ⊢
    dsimp only at hdk hkc1 hkc2q ⊢
    have hne1 : ((Finset.univ : Finset E).filter (fun e : E => ¬ (t e ∈ S ↔ h e ∈ S))).card ≠ 1 := hclosed S
    have hk_nn : (0 : ℤ) ≤ |((S ∩ A₁).card : ℤ) - ((S \ A₁).card : ℤ)| := abs_nonneg _
    omega
  have hZ4 : Z.card = 4 := by obtain ⟨m, hm⟩ := hZ_even; omega
  -- Decompose Z into two ReachH pairs {z₁, z₁'} and {z₂, z₂'} with z₁, z₂ ∈ A₁ and z₁', z₂' ∉ A₁
  let ReachH : V → V → Prop := Relation.ReflTransGen (fun x y => ∃ e : E, (c e = 1 ∨ c e = 2) ∧
    ((t e = x ∧ h e = y) ∨ (h e = x ∧ t e = y)))
  have hReachH_symm : ∀ x y, ReachH x y → ReachH y x := by
    intro x y hr
    induction hr with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      obtain ⟨e, he, hor⟩ := hstep
      exact Relation.ReflTransGen.head ⟨e, he,
        hor.elim (fun ⟨a, b⟩ => Or.inr ⟨b, a⟩) (fun ⟨a, b⟩ => Or.inl ⟨b, a⟩)⟩ ih
  obtain ⟨a0, ha0Z⟩ := Finset.card_pos.mp (by omega : 0 < Z.card)
  obtain ⟨a0', ha0'Z, ha0'ne, ha0r, ha0flip, ha0uniq⟩ := hPair1 a0 ha0Z
  -- Pick z₁ ∈ {a0, a0'} with z₁ ∈ A₁ and z₁' ∉ A₁
  have hex1 : ∃ z₁ z₁' : V, z₁ ∈ Z ∧ z₁' ∈ Z ∧ z₁ ∈ A₁ ∧ z₁' ∉ A₁ ∧
      ReachH z₁ z₁' ∧ ∀ u ∈ Z, ReachH z₁ u → u = z₁ ∨ u = z₁' := by
    by_cases hA : a0 ∈ A₁
    · exact ⟨a0, a0', ha0Z, ha0'Z, hA, fun h' => ha0flip (iff_of_true hA h'), ha0r, ha0uniq⟩
    · have hA' : a0' ∈ A₁ := by tauto
      refine ⟨a0', a0, ha0'Z, ha0Z, hA', hA, hReachH_symm _ _ ha0r, fun u hu hru => ?_⟩
      rcases ha0uniq u hu (ha0r.trans hru) with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl rfl
  obtain ⟨z₁, z₁', hz₁Z, hz₁'Z, hz₁A1, hz₁'A1, hz₁r, hz₁uniq⟩ := hex1
  have hz₁_ne : z₁ ≠ z₁' := fun heq => hz₁'A1 (heq ▸ hz₁A1)
  have hrem_pos : 0 < (Z \ {z₁, z₁'}).card := by
    have hsub : ({z₁, z₁'} : Finset V) ⊆ Z := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_pair hz₁_ne, hZ4]; omega
  obtain ⟨b0, hb0⟩ := Finset.card_pos.mp hrem_pos
  have hb0Z : b0 ∈ Z := (Finset.mem_sdiff.mp hb0).1
  have hb0not : b0 ≠ z₁ ∧ b0 ≠ z₁' := by
    have := (Finset.mem_sdiff.mp hb0).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at this
    exact this
  obtain ⟨b0', hb0'Z, hb0'ne, hb0r, hb0flip, hb0uniq⟩ := hPair1 b0 hb0Z
  have hex2 : ∃ z₂ z₂' : V, z₂ ∈ Z ∧ z₂' ∈ Z ∧ z₂ ∈ A₁ ∧ z₂' ∉ A₁ ∧
      ReachH z₂ z₂' ∧ (∀ u ∈ Z, ReachH z₂ u → u = z₂ ∨ u = z₂') ∧
      z₂ ∉ ({z₁, z₁'} : Finset V) ∧ z₂' ∉ ({z₁, z₁'} : Finset V) := by
    have hb0'_not : b0' ≠ z₁ ∧ b0' ≠ z₁' := by
      constructor <;> intro heq
      · subst heq
        rcases hz₁uniq b0 hb0Z (hReachH_symm _ _ hb0r) with h1 | h2
        · exact hb0not.1 h1
        · exact hb0not.2 h2
      · subst heq
        rcases hz₁uniq b0 hb0Z (hz₁r.trans (hReachH_symm _ _ hb0r)) with h1 | h2
        · exact hb0not.1 h1
        · exact hb0not.2 h2
    by_cases hA : b0 ∈ A₁
    · exact ⟨b0, b0', hb0Z, hb0'Z, hA, fun h' => hb0flip (iff_of_true hA h'), hb0r, hb0uniq,
        by simp [hb0not], by simp [hb0'_not]⟩
    · have hA' : b0' ∈ A₁ := by tauto
      refine ⟨b0', b0, hb0'Z, hb0Z, hA', hA, hReachH_symm _ _ hb0r, fun u hu hru => ?_,
        by simp [hb0'_not], by simp [hb0not]⟩
      rcases hb0uniq u hu (hb0r.trans hru) with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl rfl
  obtain ⟨z₂, z₂', hz₂Z, hz₂'Z, hz₂A1, hz₂'A1, hz₂r, hz₂uniq, hz₂not, hz₂'not⟩ := hex2
  have hz₂_ne : z₂ ≠ z₂' := fun heq => hz₂'A1 (heq ▸ hz₂A1)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz₂not hz₂'not
  have hZ_eq : Z = {z₁, z₁', z₂, z₂'} := by
    symm
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    · rw [hZ4,
        Finset.card_insert_of_notMem (by simp [hz₁_ne, Ne.symm hz₂not.1, Ne.symm hz₂'not.1]),
        Finset.card_insert_of_notMem (by simp [Ne.symm hz₂not.2, Ne.symm hz₂'not.2]),
        Finset.card_pair hz₂_ne]
  -- Switch A₁ along ReachH z₂ to obtain A₂
  let A₂ : Finset V := (Finset.univ : Finset V).filter (fun v : V => if ReachH z₂ v then v ∉ A₁ else v ∈ A₁)
  have hFlow2 : ∀ e : E, (c e = 1 ∨ c e = 2) → ¬ (t e ∈ A₂ ↔ h e ∈ A₂) := hSwitch1 z₂ hz₂Z
  obtain ⟨hA2_bal, _, _, hCutProp2⟩ := hProp A₂ hFlow2
  have hnr21 : ¬ ReachH z₂ z₁ := by
    intro hr
    rcases hz₂uniq z₁ hz₁Z hr with h1 | h2
    · exact hz₂not.1 h1.symm
    · exact hz₂'not.1 h2.symm
  have hnr21' : ¬ ReachH z₂ z₁' := by
    intro hr
    rcases hz₂uniq z₁' hz₁'Z hr with h1 | h2
    · exact hz₂not.2 h1.symm
    · exact hz₂'not.2 h2.symm
  have hz₁A2 : z₁ ∈ A₂ := by simp [A₂, hnr21, hz₁A1]
  have hz₁'A2 : z₁' ∉ A₂ := by simp [A₂, hnr21', hz₁'A1]
  have hz₂A2 : z₂ ∉ A₂ := by
    have hr : ReachH z₂ z₂ := Relation.ReflTransGen.refl
    simp [A₂, hr, hz₂A1]
  have hz₂'A2 : z₂' ∈ A₂ := by simp [A₂, hz₂r, hz₂'A1]
  -- Now prove Full by contradiction!
  by_contra hnotFull
  have hjbv := Conjectures.FiveFlow.JaegerBalancedValuation V E t h hdeg
  have hnoBal : ∀ A : Finset V, ∃ S : Finset V,
      (3 : ℤ) * ((Cut t h S).card : ℤ) <
      (5 : ℤ) * |((S ∩ A).card : ℤ) - ((S \ A).card : ℤ)| := by
    intro A
    by_contra hall
    push_neg at hall
    exact hnotFull (hjbv.mpr ⟨A, hall⟩)
  obtain ⟨S₁₀, hbad1₀⟩ := hnoBal A₁
  obtain ⟨S₂₀, hbad2₀⟩ := hnoBal A₂
  -- Symmetry helper for replacing S with univ \ S
  have hcompl_bad := compl_bad_cut t h
  -- Orient S₁ so S₁ ∩ Z = {z₁, z₂}
  have horient1 : ∃ S₁ : Finset V,
      (3 : ℤ) * ((Cut t h S₁).card : ℤ) < (5 : ℤ) * |((S₁ ∩ A₁).card : ℤ) - ((S₁ \ A₁).card : ℤ)| ∧
      S₁ ∩ Z = {z₁, z₂} := by
    have hb6 := Conjectures.FiveFlow.OddnessFourBadSixCut V E t h c Z A₁ S₁₀
      hclosed hdeg hcyc6 hgirth hcanon hZ4 hFlow1 hbad1₀
    have hcard2 := hb6.2.2.2.2.1
    have hq2 := hb6.2.2.2.2.2.1
    have hsp := (Finset.card_inter_add_card_sdiff (S₁₀ ∩ Z) A₁).symm
    have hZA1 : Z ∩ A₁ = {z₁, z₂} := by
      ext x; simp only [hZ_eq, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, hA⟩
        · exact Or.inl rfl
        · exact (hz₁'A1 hA).elim
        · exact Or.inr rfl
        · exact (hz₂'A1 hA).elim
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, hz₁A1⟩
        · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hz₂A1⟩
    have hZB1 : Z \ A₁ = {z₁', z₂'} := by
      ext x; simp only [hZ_eq, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, hA⟩
        · exact (hA hz₁A1).elim
        · exact Or.inl rfl
        · exact (hA hz₂A1).elim
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨Or.inr (Or.inl rfl), hz₁'A1⟩
        · exact ⟨Or.inr (Or.inr (Or.inr rfl)), hz₂'A1⟩
    by_cases hcase : ((S₁₀ ∩ Z) ∩ A₁).card = 2
    · refine ⟨S₁₀, hbad1₀, ?_⟩
      have hsub : (S₁₀ ∩ Z) ∩ A₁ ⊆ Z ∩ A₁ := fun x hx => by
        simp only [Finset.mem_inter] at hx ⊢; exact ⟨hx.1.2, hx.2⟩
      have heq1 : (S₁₀ ∩ Z) ∩ A₁ = Z ∩ A₁ :=
        Finset.eq_of_subset_of_card_le hsub (by rw [hZA1, Finset.card_pair (Ne.symm hz₂not.1), hcase])
      have heq2 : S₁₀ ∩ Z = (S₁₀ ∩ Z) ∩ A₁ :=
        (Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)).symm
      rw [heq2, heq1, hZA1]
    · have hcase2 : ((S₁₀ ∩ Z) \ A₁).card = 2 := by
        rcases abs_cases ((((S₁₀ ∩ Z) ∩ A₁).card : ℤ) - (((S₁₀ ∩ Z) \ A₁).card : ℤ)) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
      refine ⟨(Finset.univ : Finset V) \ S₁₀, hcompl_bad A₁ S₁₀ hA1_bal hbad1₀, ?_⟩
      have hsub : (S₁₀ ∩ Z) \ A₁ ⊆ Z \ A₁ := fun x hx => by
        simp only [Finset.mem_sdiff, Finset.mem_inter] at hx ⊢; exact ⟨hx.1.2, hx.2⟩
      have heq1 : (S₁₀ ∩ Z) \ A₁ = Z \ A₁ :=
        Finset.eq_of_subset_of_card_le hsub (by rw [hZB1, Finset.card_pair (Ne.symm hz₂'not.2), hcase2])
      have heq2 : S₁₀ ∩ Z = (S₁₀ ∩ Z) \ A₁ :=
        (Finset.eq_of_subset_of_card_le Finset.sdiff_subset (by omega)).symm
      have hSZ : S₁₀ ∩ Z = {z₁', z₂'} := by rw [heq2, heq1, hZB1]
      ext x
      simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hxS, hxZ⟩
        have hnot : x ∉ S₁₀ ∩ Z := fun hm => hxS (Finset.mem_inter.mp hm).1
        rw [hSZ, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        rw [hZ_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hxZ
        rcases hxZ with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact (hnot.1 rfl).elim
        · exact Or.inr rfl
        · exact (hnot.2 rfl).elim
      · rintro (hx | hx)
        · rw [hx]
          refine ⟨fun hS => ?_, hz₁Z⟩
          have : z₁ ∈ S₁₀ ∩ Z := Finset.mem_inter.mpr ⟨hS, hz₁Z⟩
          rw [hSZ, Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with h' | h'
          · exact hz₁_ne h'
          · exact hz₂'not.1 h'.symm
        · rw [hx]
          refine ⟨fun hS => ?_, hz₂Z⟩
          have : z₂ ∈ S₁₀ ∩ Z := Finset.mem_inter.mpr ⟨hS, hz₂Z⟩
          rw [hSZ, Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with h' | h'
          · exact hz₂not.2 h'
          · exact hz₂_ne h'
  -- Orient S₂ so S₂ ∩ Z = {z₁, z₂'}
  have horient2 : ∃ S₂ : Finset V,
      (3 : ℤ) * ((Cut t h S₂).card : ℤ) < (5 : ℤ) * |((S₂ ∩ A₂).card : ℤ) - ((S₂ \ A₂).card : ℤ)| ∧
      S₂ ∩ Z = {z₁, z₂'} := by
    have hb6 := Conjectures.FiveFlow.OddnessFourBadSixCut V E t h c Z A₂ S₂₀
      hclosed hdeg hcyc6 hgirth hcanon hZ4 hFlow2 hbad2₀
    have hcard2 := hb6.2.2.2.2.1
    have hq2 := hb6.2.2.2.2.2.1
    have hsp := (Finset.card_inter_add_card_sdiff (S₂₀ ∩ Z) A₂).symm
    have hZA2 : Z ∩ A₂ = {z₁, z₂'} := by
      ext x; simp only [hZ_eq, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, hA⟩
        · exact Or.inl rfl
        · exact (hz₁'A2 hA).elim
        · exact (hz₂A2 hA).elim
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, hz₁A2⟩
        · exact ⟨Or.inr (Or.inr (Or.inr rfl)), hz₂'A2⟩
    have hZB2 : Z \ A₂ = {z₁', z₂} := by
      ext x; simp only [hZ_eq, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, hA⟩
        · exact (hA hz₁A2).elim
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact (hA hz₂'A2).elim
      · rintro (rfl | rfl)
        · exact ⟨Or.inr (Or.inl rfl), hz₁'A2⟩
        · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hz₂A2⟩
    by_cases hcase : ((S₂₀ ∩ Z) ∩ A₂).card = 2
    · refine ⟨S₂₀, hbad2₀, ?_⟩
      have hsub : (S₂₀ ∩ Z) ∩ A₂ ⊆ Z ∩ A₂ := fun x hx => by
        simp only [Finset.mem_inter] at hx ⊢; exact ⟨hx.1.2, hx.2⟩
      have heq1 : (S₂₀ ∩ Z) ∩ A₂ = Z ∩ A₂ :=
        Finset.eq_of_subset_of_card_le hsub (by rw [hZA2, Finset.card_pair (Ne.symm hz₂'not.1), hcase])
      have heq2 : S₂₀ ∩ Z = (S₂₀ ∩ Z) ∩ A₂ :=
        (Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)).symm
      rw [heq2, heq1, hZA2]
    · have hcase2 : ((S₂₀ ∩ Z) \ A₂).card = 2 := by
        rcases abs_cases ((((S₂₀ ∩ Z) ∩ A₂).card : ℤ) - (((S₂₀ ∩ Z) \ A₂).card : ℤ)) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
      refine ⟨(Finset.univ : Finset V) \ S₂₀, hcompl_bad A₂ S₂₀ hA2_bal hbad2₀, ?_⟩
      have hsub : (S₂₀ ∩ Z) \ A₂ ⊆ Z \ A₂ := fun x hx => by
        simp only [Finset.mem_sdiff, Finset.mem_inter] at hx ⊢; exact ⟨hx.1.2, hx.2⟩
      have heq1 : (S₂₀ ∩ Z) \ A₂ = Z \ A₂ :=
        Finset.eq_of_subset_of_card_le hsub (by rw [hZB2, Finset.card_pair (Ne.symm hz₂not.2), hcase2])
      have heq2 : S₂₀ ∩ Z = (S₂₀ ∩ Z) \ A₂ :=
        (Finset.eq_of_subset_of_card_le Finset.sdiff_subset (by omega)).symm
      have hSZ : S₂₀ ∩ Z = {z₁', z₂} := by rw [heq2, heq1, hZB2]
      ext x
      simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hxS, hxZ⟩
        have hnot : x ∉ S₂₀ ∩ Z := fun hm => hxS (Finset.mem_inter.mp hm).1
        rw [hSZ, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        rw [hZ_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hxZ
        rcases hxZ with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact (hnot.1 rfl).elim
        · exact (hnot.2 rfl).elim
        · exact Or.inr rfl
      · rintro (hx | hx)
        · rw [hx]
          refine ⟨fun hS => ?_, hz₁Z⟩
          have : z₁ ∈ S₂₀ ∩ Z := Finset.mem_inter.mpr ⟨hS, hz₁Z⟩
          rw [hSZ, Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with h' | h'
          · exact hz₁_ne h'
          · exact hz₂not.1 h'.symm
        · rw [hx]
          refine ⟨fun hS => ?_, hz₂'Z⟩
          have : z₂' ∈ S₂₀ ∩ Z := Finset.mem_inter.mpr ⟨hS, hz₂'Z⟩
          rw [hSZ, Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with h' | h'
          · exact hz₂'not.2 h'
          · exact hz₂_ne h'.symm
  obtain ⟨S₁, hbad1, hS1Z⟩ := horient1
  obtain ⟨S₂, hbad2, hS2Z⟩ := horient2
  -- Extract BadSixCut and HasCycle properties for S₁, S₂, and their complements
  have hb6_1 := Conjectures.FiveFlow.OddnessFourBadSixCut V E t h c Z A₁ S₁
    hclosed hdeg hcyc6 hgirth hcanon hZ4 hFlow1 hbad1
  have hb6_2 := Conjectures.FiveFlow.OddnessFourBadSixCut V E t h c Z A₂ S₂
    hclosed hdeg hcyc6 hgirth hcanon hZ4 hFlow2 hbad2
  have hS1c_bad := hcompl_bad A₁ S₁ hA1_bal hbad1
  have hS2c_bad := hcompl_bad A₂ S₂ hA2_bal hbad2
  have hb6_1c := Conjectures.FiveFlow.OddnessFourBadSixCut V E t h c Z A₁ ((Finset.univ : Finset V) \ S₁)
    hclosed hdeg hcyc6 hgirth hcanon hZ4 hFlow1 hS1c_bad
  have hb6_2c := Conjectures.FiveFlow.OddnessFourBadSixCut V E t h c Z A₂ ((Finset.univ : Finset V) \ S₂)
    hclosed hdeg hcyc6 hgirth hcanon hZ4 hFlow2 hS2c_bad
  have hcycS1 : HasCycle t h S₁ ∧ HasCycle t h ((Finset.univ : Finset V) \ S₁) :=
    (hCutProp1 S₁).2.2.2.2.2 hbad1
  have hcycS2 : HasCycle t h S₂ ∧ HasCycle t h ((Finset.univ : Finset V) \ S₂) :=
    (hCutProp2 S₂).2.2.2.2.2 hbad2
  -- Define the four quadrants
  let Q₁₁ := S₁ ∩ S₂
  let Q₁₀ := S₁ \ S₂
  let Q₀₁ := S₂ \ S₁
  let Q₀₀ := ((Finset.univ : Finset V) \ S₁) \ S₂
  -- Every quadrant contains exactly 1 element of Z
  have hQ₁₁Z : (Q₁₁ ∩ Z).card = 1 := by
    have heq : Q₁₁ ∩ Z = {z₁} := by
      ext x
      have h1 : x ∈ Q₁₁ ∩ Z ↔ x ∈ S₁ ∩ Z ∧ x ∈ S₂ ∩ Z := by
        simp only [Q₁₁, Finset.mem_inter]
        exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨⟨a, c⟩, ⟨b, c⟩⟩, fun ⟨⟨a, c⟩, ⟨b, _⟩⟩ => ⟨⟨a, b⟩, c⟩⟩
      rw [h1, hS1Z, hS2Z]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hx | hx, h2 | h2⟩
        · exact hx
        · exact hx
        · exact (hz₂not.1 (hx.symm.trans h2)).elim
        · exact (hz₂_ne (hx.symm.trans h2)).elim
      · intro hx; rw [hx]; exact ⟨Or.inl rfl, Or.inl rfl⟩
    rw [heq, Finset.card_singleton]
  have hQ₁₀Z : (Q₁₀ ∩ Z).card = 1 := by
    have heq : Q₁₀ ∩ Z = {z₂} := by
      ext x
      have h1 : x ∈ Q₁₀ ∩ Z ↔ x ∈ S₁ ∩ Z ∧ x ∉ S₂ ∩ Z := by
        simp only [Q₁₀, Finset.mem_inter, Finset.mem_sdiff]
        exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨⟨a, c⟩, fun ⟨h2, _⟩ => b h2⟩,
               fun ⟨⟨a, c⟩, nb⟩ => ⟨⟨a, fun h2 => nb ⟨h2, c⟩⟩, c⟩⟩
      rw [h1, hS1Z, hS2Z]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      constructor
      · rintro ⟨hx | hx, h2a, _⟩
        · exact (h2a hx).elim
        · exact hx
      · intro hx; rw [hx]; exact ⟨Or.inr rfl, hz₂not.1, hz₂_ne⟩
    rw [heq, Finset.card_singleton]
  have hQ₀₁Z : (Q₀₁ ∩ Z).card = 1 := by
    have heq : Q₀₁ ∩ Z = {z₂'} := by
      ext x
      have h1 : x ∈ Q₀₁ ∩ Z ↔ x ∈ S₂ ∩ Z ∧ x ∉ S₁ ∩ Z := by
        simp only [Q₀₁, Finset.mem_inter, Finset.mem_sdiff]
        exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨⟨a, c⟩, fun ⟨h2, _⟩ => b h2⟩,
               fun ⟨⟨a, c⟩, nb⟩ => ⟨⟨a, fun h2 => nb ⟨h2, c⟩⟩, c⟩⟩
      rw [h1, hS1Z, hS2Z]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      constructor
      · rintro ⟨hx | hx, h2a, _⟩
        · exact (h2a hx).elim
        · exact hx
      · intro hx; rw [hx]; exact ⟨Or.inr rfl, hz₂'not.1, Ne.symm hz₂_ne⟩
    rw [heq, Finset.card_singleton]
  have hQ₀₀Z : (Q₀₀ ∩ Z).card = 1 := by
    have heq : Q₀₀ ∩ Z = {z₁'} := by
      ext x
      have h1 : x ∈ Q₀₀ ∩ Z ↔ x ∈ Z ∧ x ∉ S₁ ∩ Z ∧ x ∉ S₂ ∩ Z := by
        simp only [Q₀₀, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and]
        exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨c, fun ⟨h1, _⟩ => a h1, fun ⟨h2, _⟩ => b h2⟩,
               fun ⟨c, na, nb⟩ => ⟨⟨fun h1 => na ⟨h1, c⟩, fun h2 => nb ⟨h2, c⟩⟩, c⟩⟩
      rw [h1, hS1Z, hS2Z, hZ_eq]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      constructor
      · rintro ⟨hx | hx | hx | hx, ⟨ha, hb⟩, ⟨hc, hd⟩⟩
        · exact (ha hx).elim
        · exact hx
        · exact (hb hx).elim
        · exact (hd hx).elim
      · intro hx; rw [hx]
        exact ⟨Or.inr (Or.inl rfl), ⟨Ne.symm hz₁_ne, Ne.symm hz₂not.2⟩,
               ⟨Ne.symm hz₁_ne, Ne.symm hz₂'not.2⟩⟩
    rw [heq, Finset.card_singleton]
  -- Every quadrant cut edge lies in Cut S₁ ∪ Cut S₂, hence has color 1 or 2
  have hcut12_1 : ∀ e ∈ Cut t h S₁, c e = 1 ∨ c e = 2 := hb6_1.2.2.2.1
  have hcut12_2 : ∀ e ∈ Cut t h S₂, c e = 1 ∨ c e = 2 := hb6_2.2.2.2.1
  have hcut12_Q : ∀ Q ∈ ({Q₁₁, Q₁₀, Q₀₁, Q₀₀} : Finset (Finset V)),
      ∀ e ∈ Cut t h Q, c e = 1 ∨ c e = 2 := by
    intro Q hQ e he
    simp only [Cut, Finset.mem_filter, Finset.mem_univ, true_and] at he
    have hor : e ∈ Cut t h S₁ ∨ e ∈ Cut t h S₂ := by
      simp only [Cut, Finset.mem_filter, Finset.mem_univ, true_and]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hQ
      by_cases h1 : t e ∈ S₁ ↔ h e ∈ S₁
      · right
        intro h2
        apply he
        rcases hQ with rfl | rfl | rfl | rfl
        · simp only [Q₁₁, Finset.mem_inter]; exact and_congr h1 h2
        · simp only [Q₁₀, Finset.mem_sdiff]; exact and_congr h1 (not_congr h2)
        · simp only [Q₀₁, Finset.mem_sdiff]; exact and_congr h2 (not_congr h1)
        · simp only [Q₀₀, Finset.mem_sdiff, Finset.mem_univ, true_and]
          exact and_congr (not_congr h1) (not_congr h2)
      · exact Or.inl h1
    exact hor.elim (hcut12_1 e) (hcut12_2 e)
  -- Apply quadrant_structure to all 4 quadrants
  have hdeg' : ∀ v : V, DegP t h (fun _ => True) v = 3 := fun v => by simpa [DegP] using hdeg v
  have hC1' : ∀ v : V, DegP t h (fun e => c e = 1) v = 1 := hcanon.1
  have hC2_out' : ∀ v : V, v ∉ Z → DegP t h (fun e => c e = 2) v = 1 := fun v hv => (hcanon.2.1 v hv).1
  have hC2_in' : ∀ z ∈ Z, DegP t h (fun e => c e = 2) z = 0 ∧
      DegP t h (fun e => c e = 0) z = 1 ∧ DegP t h (fun e => c e = 3) z = 1 := hcanon.2.2.1
  have hS11 := quadrant_structure t h c Z Q₁₁ hclosed hdeg' hcyc6 hgirth hC1' hC2_out' hC2_in'
    hQ₁₁Z (hcut12_Q Q₁₁ (by simp))
    (hasCycle_mono t h (fun v hv => by
      simp only [Q₁₁, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_inter] at hv ⊢
      exact fun h' => hv h'.1) hcycS1.2)
  have hS10 := quadrant_structure t h c Z Q₁₀ hclosed hdeg' hcyc6 hgirth hC1' hC2_out' hC2_in'
    hQ₁₀Z (hcut12_Q Q₁₀ (by simp))
    (hasCycle_mono t h (fun v hv => by
      simp only [Q₁₀, Finset.mem_sdiff, Finset.mem_univ, true_and] at hv ⊢
      exact fun h' => hv h'.1) hcycS1.2)
  have hS01 := quadrant_structure t h c Z Q₀₁ hclosed hdeg' hcyc6 hgirth hC1' hC2_out' hC2_in'
    hQ₀₁Z (hcut12_Q Q₀₁ (by simp))
    (hasCycle_mono t h (fun v hv => by
      simp only [Q₀₁, Finset.mem_sdiff, Finset.mem_univ, true_and] at hv ⊢
      exact fun h' => h'.2 hv) hcycS1.1)
  have hS00 := quadrant_structure t h c Z Q₀₀ hclosed hdeg' hcyc6 hgirth hC1' hC2_out' hC2_in'
    hQ₀₀Z (hcut12_Q Q₀₀ (by simp))
    (hasCycle_mono t h (fun v hv => by
      simp only [Q₀₀, Finset.mem_sdiff, Finset.mem_univ, true_and] at hv ⊢
      exact fun h' => h'.1 hv) hcycS1.1)
  -- Opposite pair cut sums ≤ 12
  have hopp1 : (Cut t h Q₁₁).card + (Cut t h Q₀₀).card ≤ 12 := by
    have hle := opp_quadrant_cut_le t h S₁ S₂
    have h61 : (Cut t h S₁).card = 6 := hb6_1.1
    have h62 : (Cut t h S₂).card = 6 := hb6_2.1
    dsimp only [Q₁₁, Q₀₀]; omega
  have hopp2 : (Cut t h Q₁₀).card + (Cut t h Q₀₁).card ≤ 12 := by
    have hle := opp_quadrant_cut_le t h S₁ ((Finset.univ : Finset V) \ S₂)
    have heq1 : S₁ ∩ ((Finset.univ : Finset V) \ S₂) = Q₁₀ := by
      ext v; simp [Q₁₀]
    have heq2 : ((Finset.univ : Finset V) \ S₁) \ ((Finset.univ : Finset V) \ S₂) = Q₀₁ := by
      ext v
      simp only [Q₀₁, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not, and_comm]
    rw [heq1, heq2, cut_compl] at hle
    have h61 : (Cut t h S₁).card = 6 := hb6_1.1
    have h62 : (Cut t h S₂).card = 6 := hb6_2.1
    omega
  -- Hence at least one of {Q₁₁, Q₀₀} has cut size 5, and at least one of {Q₁₀, Q₀₁} has cut size 5
  have h5_diag1 : (Cut t h Q₁₁).card = 5 ∨ (Cut t h Q₀₀).card = 5 := by omega
  have h5_diag2 : (Cut t h Q₁₀).card = 5 ∨ (Cut t h Q₀₁).card = 5 := by omega
  -- Helper to extract the no_two_adjacent_five contradiction cleanly
  rcases h5_diag1 with h11 | h00 <;> rcases h5_diag2 with h10 | h01
  · -- Q₁₁ and Q₁₀ on S₁
    obtain ⟨c11, e11, c1_11, c2_11, _, u₁, w₁, _, hu₁, hw₁, huw₁, _, hzw₁, hall1⟩ := hS11.2.2 h11
    obtain ⟨c10, e10, c1_10, c2_10, _, u₂, w₂, _, hu₂, hw₂, huw₂, _, hzw₂, hall2⟩ := hS10.2.2 h10
    have hdw1 := ((hall1 w₁ hw₁).resolve_left (Ne.symm hzw₁)).resolve_left huw₁.symm
    have hdw2 := ((hall2 w₂ hw₂).resolve_left (Ne.symm hzw₂)).resolve_left huw₂.symm
    exact no_two_adjacent_five t h c A₁ S₁ Q₁₁ Q₁₀
      (Finset.disjoint_left.mpr fun v h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2)
      (by ext v; simp only [Q₁₁, Q₁₀, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff];
          by_cases h2 : v ∈ S₂ <;> simp [h2])
      hFlow1 hgirth hcycS1.1 hb6_1.1 hb6_1.2.1 hb6_1.2.2.1 hbad1
      c11 e11 h11 c1_11 c2_11 u₁ w₁ hu₁ hw₁ huw₁ hdw1.2.1 hdw1.2.2
      c10 e10 h10 c1_10 c2_10 u₂ w₂ hu₂ hw₂ huw₂ hdw2.2.1 hdw2.2.2
  · -- Q₁₁ and Q₀₁ on S₂
    obtain ⟨c11, e11, c1_11, c2_11, _, u₁, w₁, _, hu₁, hw₁, huw₁, _, hzw₁, hall1⟩ := hS11.2.2 h11
    obtain ⟨c01, e01, c1_01, c2_01, _, u₂, w₂, _, hu₂, hw₂, huw₂, _, hzw₂, hall2⟩ := hS01.2.2 h01
    have hdw1 := ((hall1 w₁ hw₁).resolve_left (Ne.symm hzw₁)).resolve_left huw₁.symm
    have hdw2 := ((hall2 w₂ hw₂).resolve_left (Ne.symm hzw₂)).resolve_left huw₂.symm
    exact no_two_adjacent_five t h c A₂ S₂ Q₁₁ Q₀₁
      (Finset.disjoint_left.mpr fun v h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1)
      (by ext v; simp only [Q₁₁, Q₀₁, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff];
          by_cases h1 : v ∈ S₁ <;> simp [h1])
      hFlow2 hgirth hcycS2.1 hb6_2.1 hb6_2.2.1 hb6_2.2.2.1 hbad2
      c11 e11 h11 c1_11 c2_11 u₁ w₁ hu₁ hw₁ huw₁ hdw1.2.1 hdw1.2.2
      c01 e01 h01 c1_01 c2_01 u₂ w₂ hu₂ hw₂ huw₂ hdw2.2.1 hdw2.2.2
  · -- Q₀₀ and Q₁₀ on univ \ S₂
    obtain ⟨c00, e00, c1_00, c2_00, _, u₁, w₁, _, hu₁, hw₁, huw₁, _, hzw₁, hall1⟩ := hS00.2.2 h00
    obtain ⟨c10, e10, c1_10, c2_10, _, u₂, w₂, _, hu₂, hw₂, huw₂, _, hzw₂, hall2⟩ := hS10.2.2 h10
    have hdw1 := ((hall1 w₁ hw₁).resolve_left (Ne.symm hzw₁)).resolve_left huw₁.symm
    have hdw2 := ((hall2 w₂ hw₂).resolve_left (Ne.symm hzw₂)).resolve_left huw₂.symm
    exact no_two_adjacent_five t h c A₂ ((Finset.univ : Finset V) \ S₂) Q₀₀ Q₁₀
      (Finset.disjoint_left.mpr fun v h1 h2 => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h1).1).2
        (Finset.mem_sdiff.mp h2).1)
      (by ext v; simp only [Q₀₀, Q₁₀, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and];
          by_cases h1 : v ∈ S₁ <;> simp [h1])
      hFlow2 hgirth hcycS2.2 hb6_2c.1 hb6_2c.2.1 hb6_2c.2.2.1 hS2c_bad
      c00 e00 h00 c1_00 c2_00 u₁ w₁ hu₁ hw₁ huw₁ hdw1.2.1 hdw1.2.2
      c10 e10 h10 c1_10 c2_10 u₂ w₂ hu₂ hw₂ huw₂ hdw2.2.1 hdw2.2.2
  · -- Q₀₀ and Q₀₁ on univ \ S₁
    obtain ⟨c00, e00, c1_00, c2_00, _, u₁, w₁, _, hu₁, hw₁, huw₁, _, hzw₁, hall1⟩ := hS00.2.2 h00
    obtain ⟨c01, e01, c1_01, c2_01, _, u₂, w₂, _, hu₂, hw₂, huw₂, _, hzw₂, hall2⟩ := hS01.2.2 h01
    have hdw1 := ((hall1 w₁ hw₁).resolve_left (Ne.symm hzw₁)).resolve_left huw₁.symm
    have hdw2 := ((hall2 w₂ hw₂).resolve_left (Ne.symm hzw₂)).resolve_left huw₂.symm
    exact no_two_adjacent_five t h c A₁ ((Finset.univ : Finset V) \ S₁) Q₀₀ Q₀₁
      (Finset.disjoint_left.mpr fun v h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1)
      (by ext v; simp only [Q₀₀, Q₀₁, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and];
          by_cases h2 : v ∈ S₂ <;> simp [h2])
      hFlow1 hgirth hcycS1.2 hb6_1c.1 hb6_1c.2.1 hb6_1c.2.2.1 hS1c_bad
      c00 e00 h00 c1_00 c2_00 u₁ w₁ hu₁ hw₁ huw₁ hdw1.2.1 hdw1.2.2
      c01 e01 h01 c1_01 c2_01 u₂ w₂ hu₂ hw₂ huw₂ hdw2.2.1 hdw2.2.2
