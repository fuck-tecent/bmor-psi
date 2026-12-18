import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Computability.MyhillNerode
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Tauto

namespace VisibleRegular

variable {A Q B : Type}

abbrev Step (A Q B : Type) := (Q × List B) → A → (Q × List B) → Prop

def run (R : Step A Q B) (w : List A) (x y : Q × List B) : Prop :=
  w.foldr (fun a r u => ∃ z, R u a z ∧ r z) (fun u => u = y) x

def acc (R : Step A Q B) (F : Set Q) (x : Q × List B) (w : List A) : Prop :=
  ∃ y : Q × List B, y.1 ∈ F ∧ run R w x y

def visible (k : A → Fin 3) (push : Q → A → Set (Q × B)) (mid : Q → A → Set Q)
    (pop : Q → A → Option B → Set Q) : Step A Q B := fun x a y =>
  if k a = 0 then ∃ b, (y.1, b) ∈ push x.1 a ∧ y.2 = b :: x.2
  else if k a = 1 then y.1 ∈ mid x.1 a ∧ y.2 = x.2
  else y.1 ∈ pop x.1 a x.2.head? ∧ y.2 = x.2.tail

def reach (R : Step A Q B) (I : Set Q) (u : List A) (z : Q × List B) : Prop :=
  ∃ q ∈ I, run R u (q, []) z

def footprint (R : Step A Q B) (I : Set Q) (u : List A) : Set Q :=
  {q | ∃ s, reach R I u (q,s)}

theorem run_nil (R : Step A Q B) (x y : Q × List B) : run R [] x y ↔ x = y := Iff.rfl

theorem run_cons (R : Step A Q B) (a : A) (w : List A) (x y : Q × List B) :
    run R (a :: w) x y ↔ ∃ z, R x a z ∧ run R w z y := Iff.rfl

theorem run_append (R : Step A Q B) (u v : List A) (x y : Q × List B) :
    run R (u ++ v) x y ↔ ∃ z, run R u x z ∧ run R v z y := by
  induction u generalizing x with
  | nil => simp [run_nil]
  | cons a u ih =>
    simp only [List.cons_append, run_cons, ih]
    exact ⟨fun ⟨z, h, w, h₁, h₂⟩ => ⟨w, ⟨z, h, h₁⟩, h₂⟩,
      fun ⟨w, ⟨z, h, h₁⟩, h₂⟩ => ⟨z, h, w, h₁, h₂⟩⟩

theorem acc_cons (R : Step A Q B) (F : Set Q) (a : A) (w : List A) (x : Q × List B) :
    acc R F x (a :: w) ↔ ∃ z, R x a z ∧ acc R F z w :=
  ⟨fun ⟨y,hy,z,hz,h⟩ => ⟨z,hz,y,hy,h⟩, fun ⟨z,hz,y,hy,h⟩ => ⟨y,hy,z,hz,h⟩⟩

theorem mem_append (R : Step A Q B) (I F : Set Q) (L : Language A)
    (hL : ∀ w : List A, w ∈ L ↔ ∃ q ∈ I, acc R F (q,[]) w) (u v : List A) :
    u ++ v ∈ L ↔ ∃ z, reach R I u z ∧ acc R F z v := by
  rw [hL]
  constructor
  · rintro ⟨q,hq,y,hy,h⟩
    obtain ⟨z,h₁,h₂⟩ := (run_append _ _ _ _ _).mp h
    exact ⟨z,⟨q,hq,h₁⟩,y,hy,h₂⟩
  · rintro ⟨z,⟨q,hq,h₁⟩,y,hy,h₂⟩
    exact ⟨q,hq,y,hy,(run_append _ _ _ _ _).mpr ⟨z,h₁,h₂⟩⟩

def flat (R : Step A Q B) (I : Set Q) (u : List A) : Prop :=
  ∀ z, reach R I u z → z.2 = []

theorem flat_nil (R : Step A Q B) (I : Set Q) : flat R I [] := by
  rintro z ⟨q, _, h⟩
  rw [run_nil] at h
  rw [← h]

theorem flat_step (k : A → Fin 3) (P : Q → A → Set (Q × B)) (M : Q → A → Set Q)
    (O : Q → A → Option B → Set Q) (I : Set Q) (u : List A) (a : A)
    (h : flat (visible k P M O) I u) (ha : k a ≠ 0) :
    flat (visible k P M O) I (u ++ [a]) := by
  rintro z ⟨q, hq, hr⟩
  obtain ⟨x,h₁,h₂⟩ := (run_append _ _ _ _ _).mp hr
  have hx := h x ⟨q,hq,h₁⟩
  obtain ⟨y,hy,hz⟩ := (run_cons _ _ _ _ _).mp h₂
  rw [run_nil] at hz
  subst y
  simp only [visible, ha, ↓reduceIte, hx, List.tail_nil] at hy
  split at hy <;> exact hy.2

theorem flat_finite [Fintype Q] (R : Step A Q B) (I F : Set Q) (L : Language A)
    (hL : ∀ w : List A, w ∈ L ↔ ∃ q ∈ I, acc R F (q,[]) w) :
    (L.leftQuotient '' {u | flat R I u}).Finite := by
  classical
  let K : Set Q → Language A := fun T => {v | ∃ q ∈ T, acc R F (q,[]) v}
  apply (Set.finite_range K).subset
  rintro _ ⟨u, hu, rfl⟩
  refine ⟨footprint R I u, ?_⟩
  ext v
  change (∃ q ∈ footprint R I u, acc R F (q,[]) v) ↔ u ++ v ∈ L
  rw [mem_append R I F L hL]
  change flat R I u at hu
  constructor
  · rintro ⟨q, ⟨s,hq⟩, ha⟩
    have hs : s = [] := hu (q,s) hq
    subst s
    exact ⟨_,hq,ha⟩
  · rintro ⟨⟨q,s⟩,hq,ha⟩
    have hs : s = [] := hu (q,s) hq
    subst s
    exact ⟨q,⟨[],hq⟩,ha⟩


theorem flat_regular [Fintype Q] (k : A → Fin 3) (P : Q → A → Set (Q × B)) (M : Q → A → Set Q)
    (O : Q → A → Option B → Set Q) (I F : Set Q) (L : Language A)
    (hL : ∀ w : List A, w ∈ L ↔ ∃ q ∈ I, acc (visible k P M O) F (q,[]) w)
    (hpair : ∀ a, k a = 0 → ∃ b, k b ≠ 0 ∧
      ∀ u : List A, L.leftQuotient (u ++ [b,a]) = L.leftQuotient u) :
    L.IsRegular := by
  let T := L.leftQuotient '' {u | flat (visible k P M O) I u}
  have hT : T.Finite := flat_finite _ _ _ _ hL
  have hstep (b : A) (hb : k b ≠ 0) (D : Language A) (hD : D ∈ T) :
      D.leftQuotient [b] ∈ T := by
    obtain ⟨u, hu, rfl⟩ := hD
    exact ⟨u ++ [b], flat_step k P M O I u b hu hb, Language.leftQuotient_append _ _ _⟩
  have hall (a : A) (D : Language A) (hD : D ∈ T) : D.leftQuotient [a] ∈ T := by
    by_cases ha : k a = 0
    · obtain ⟨b,hb,hba⟩ := hpair a ha
      have hinv (E : Language A) (hE : E ∈ T) :
          (E.leftQuotient [b]).leftQuotient [a] = E := by
        obtain ⟨u, _, rfl⟩ := hE
        rw [← Language.leftQuotient_append, ← Language.leftQuotient_append]
        exact hba u
      let f : T → T := fun E => ⟨E.val.leftQuotient [b], hstep b hb _ E.property⟩
      have hinj : Function.Injective f := by
        intro E H he
        have he' : E.val.leftQuotient [b] = H.val.leftQuotient [b] :=
          congrArg Subtype.val he
        apply Subtype.ext
        exact (hinv E.val E.property).symm.trans
          ((congrArg (fun U : Language A => U.leftQuotient [a]) he').trans (hinv H.val H.property))
      let _ : Finite T := hT.to_subtype
      obtain ⟨E,hE⟩ := Finite.surjective_of_injective hinj ⟨D,hD⟩
      have hEq : E.val.leftQuotient [b] = D := congrArg Subtype.val hE
      rw [← hEq, hinv E.val E.property]
      exact E.property
    · exact hstep a ha D hD
  apply Language.IsRegular.of_finite_range_leftQuotient
  apply hT.subset
  rintro _ ⟨u,rfl⟩
  induction u using List.reverseRecOn with
  | nil => exact ⟨[],flat_nil _ _,rfl⟩
  | append_singleton u a ih =>
    rw [Language.leftQuotient_append]
    exact hall _ _ ih


def pad (a b : A) : ℕ → List A
  | 0 => []
  | n+1 => a :: b :: pad a b n

theorem swap_suffix (k : A → Fin 3) (P : Q → A → Set (Q × B)) (M : Q → A → Set Q)
    (O : Q → A → Option B → Set Q) (F : Set Q) (v : List A) (q : Q)
    (l s t : List B) (hl : v.length ≤ l.length) :
    acc (visible k P M O) F (q,l ++ s) v → acc (visible k P M O) F (q,l ++ t) v := by
  induction v generalizing q l with
  | nil =>
    rintro ⟨y,hy,he⟩
    rw [run_nil] at he
    subst y
    exact ⟨(q,l ++ t),hy,rfl⟩
  | cons a v ih =>
    rw [acc_cons, acc_cons]
    simp only [List.length_cons] at hl
    rintro ⟨⟨q',st⟩,ht,hacc⟩
    simp only [visible] at ht
    by_cases ha : k a = 0
    · rw [ite_eq_left ha] at ht
      obtain ⟨b,hb,rfl⟩ := ht
      refine ⟨(q',b :: l ++ t),?_,ih q' (b :: l) (by simp; omega) hacc⟩
      simp only [visible,ha,↓reduceIte]
      exact ⟨b,hb,rfl⟩
    · rw [ite_eq_right ha] at ht
      by_cases hb : k a = 1
      · rw [ite_eq_left hb] at ht
        obtain ⟨hh,rfl⟩ := ht
        refine ⟨(q',l ++ t),?_,ih q' l (by omega) hacc⟩
        simp only [visible,hb,↓reduceIte]
        exact ⟨hh,trivial⟩
      · rw [ite_eq_right hb] at ht
        cases l with
        | nil => simp at hl
        | cons d l =>
          obtain ⟨hh,rfl⟩ := ht
          refine ⟨(q',l ++ t),?_,ih q' l (by simpa using hl) hacc⟩
          simp only [visible,ha,hb,↓reduceIte]
          exact ⟨hh,rfl⟩

theorem pad_transfer (k : A → Fin 3) (P : Q → A → Set (Q × B)) (M : Q → A → Set Q)
    (O : Q → A → Option B → Set Q) (F : Set Q) (a b : A) (ha : k a = 0) (hb : k b = 0)
    (v : List A) (n : ℕ) (q : Q) (l s t : List B) (hl : v.length ≤ l.length + n) :
    acc (visible k P M O) F (q,l ++ s) (pad a b n ++ v) →
    acc (visible k P M O) F (q,l ++ t) (pad a b n ++ v) := by
  induction n generalizing q l with
  | zero => exact swap_suffix k P M O F v q l s t hl
  | succ n ih =>
    simp only [pad, List.cons_append, acc_cons]
    rintro ⟨⟨q₁,s₁⟩,h₁,⟨q₂,s₂⟩,h₂,h⟩
    simp only [visible,ha,hb,↓reduceIte] at h₁ h₂
    obtain ⟨d,hd,rfl⟩ := h₁
    obtain ⟨e,he,rfl⟩ := h₂
    refine ⟨(q₁,d :: (l ++ t)), ?_, (q₂,e :: d :: (l ++ t)), ?_,
      ih q₂ (e :: d :: l) (by simp; omega) h⟩
    · simp only [visible,ha,↓reduceIte]
      exact ⟨d,hd,rfl⟩
    · simp only [visible,hb,↓reduceIte]
      exact ⟨e,he,rfl⟩

theorem padded_regular [Fintype Q] (k : A → Fin 3) (P : Q → A → Set (Q × B)) (M : Q → A → Set Q)
    (O : Q → A → Option B → Set Q) (I F : Set Q) (L : Language A)
    (hL : ∀ w : List A, w ∈ L ↔ ∃ q ∈ I, acc (visible k P M O) F (q,[]) w)
    (a b : A) (ha : k a = 0) (hb : k b = 0)
    (he : ∀ u v : List A, u ++ v ∈ L ↔ u ++ (pad a b v.length ++ v) ∈ L) :
    L.IsRegular := by
  classical
  let R := visible k P M O
  let K : Set Q → Language A := fun T => {v | ∃ q ∈ T, acc R F (q,[]) (pad a b v.length ++ v)}
  apply Language.IsRegular.of_finite_range_leftQuotient
  apply (Set.finite_range K).subset
  rintro _ ⟨u,rfl⟩
  refine ⟨footprint R I u, ?_⟩
  ext v
  change (∃ q ∈ footprint R I u, acc R F (q,[]) (pad a b v.length ++ v)) ↔ u ++ v ∈ L
  rw [he u v, mem_append R I F L hL]
  constructor
  · rintro ⟨q,⟨s,hq⟩,h⟩
    exact ⟨_,hq,pad_transfer k P M O F a b ha hb v v.length q [] [] s (by simp) h⟩
  · rintro ⟨⟨q,s⟩,hq,h⟩
    exact ⟨q,⟨s,hq⟩,pad_transfer k P M O F a b ha hb v v.length q [] s [] (by simp) h⟩


end VisibleRegular
open VisibleRegular
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem Conjectures.ArxivProblems.VisiblyRegular : (by
  classical
  exact
    ∀ (G : Type) [Group G] (X : Set G), X.Finite → Subgroup.closure X = ⊤ → ∀ S : Set G, let A := X × Bool
    let L : Language A := {w | (w.map (fun a => if a.2 then a.1.val else a.1.val⁻¹)).prod ∈ S}
    (∃ (Q B : Type) (_ : Fintype Q) (_ : Fintype B) (k : A → Fin 3) (I F : Set Q) (push : Q → A → Set (Q × B)) (mid : Q → A → Set Q) (pop : Q → A → Option B → Set Q),
    let V := Q × List B
    let R := fun x : V => fun a : A => fun y : V => if k a=0 then (∃ b, (y.1,b) ∈ push x.1 a ∧ y.2=b::x.2) else if k a=1 then (y.1 ∈ mid x.1 a ∧ y.2=x.2) else (y.1 ∈ pop x.1 a x.2.head? ∧ y.2=x.2.tail)
    ∀ w : List A, w ∈ L ↔ ∃ q ∈ I, ∃ y : V, y.1 ∈ F ∧ w.foldr (fun a r x => ∃ z, R x a z ∧ r z) (fun x => x=y) (q,[])) → L.IsRegular) := by
  classical
  intro G groupG X _ _ S A L h
  obtain ⟨Q, B, fq, _, k, I, F, P, M, O, hL⟩ := h
  let _ : Fintype Q := fq
  let read : A → G := fun a => if a.2 then a.1.val else a.1.val⁻¹
  let rev : A → A := fun a => (a.1, !a.2)
  have inv (a : A) : read (rev a) = (read a)⁻¹ := by
    rcases a with ⟨x,b⟩
    cases b <;> simp [read, rev]
  by_cases hcase : ∃ a : A, k a = 0 ∧ k (rev a) = 0
  · obtain ⟨a,ha,hb⟩ := hcase
    refine padded_regular k P M O I F L hL a (rev a) ha hb ?_
    intro u v
    have hpad (n : ℕ) : ((pad a (rev a) n).map read).prod = 1 := by
      induction n with
      | zero => rfl
      | succ n ih => simp [pad, inv, ih]
    change ((u ++ v).map read).prod ∈ S ↔
      ((u ++ (pad a (rev a) v.length ++ v)).map read).prod ∈ S
    rw [List.map_append, List.map_append, List.map_append, List.prod_append, List.prod_append,
      List.prod_append, hpad, one_mul]
  · refine flat_regular k P M O I F L hL ?_
    intro a ha
    refine ⟨rev a,fun hb => hcase ⟨a,ha,hb⟩,?_⟩
    intro u
    ext v
    change (((u ++ [rev a,a]) ++ v).map read).prod ∈ S ↔ ((u ++ v).map read).prod ∈ S
    simp [inv]
