import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases

namespace MatchedFour
open Finset
open scoped Classical
variable {V : Type} [Fintype V] {A : V → V → Prop} {a b c d x y z : V}

def Miss (A : V → V → Prop) (a b : V) : Prop := a ≠ b ∧ ¬ A a b ∧ ¬ A b a

omit [Fintype V] in
lemma Miss.symm (h : Miss A a b) : Miss A b a := ⟨h.1.symm,h.2.2,h.2.1⟩

structure Nice (A : V → V → Prop) : Prop where
  loop : ∀ x, ¬ A x x
  asym : ∀ {x y}, A x y → ¬ A y x
  tri : ∀ {x y z}, A x y → A y z → ¬ A z x
  single : ∀ u : V, (univ.filter (fun v => v ≠ u ∧ ¬ A u v ∧ ¬ A v u)).card ≤ 1

lemma Nice.ne (g : Nice A) (h : A a b) : a ≠ b := by
  rintro rfl; exact g.loop a h

lemma Nice.unique (g : Nice A) (h : Miss A a b) (k : Miss A a c) : b = c :=
  card_le_one.mp (g.single a) b (mem_filter.mpr ⟨mem_univ _,h.1.symm,h.2⟩)
    c (mem_filter.mpr ⟨mem_univ _,k.1.symm,k.2⟩)

noncomputable def out (A : V → V → Prop) (a : V) : Finset V := univ.filter (A a)
noncomputable def deg (A : V → V → Prop) (a : V) := (out A a).card

lemma Nice.drop (g : Nice A) (h : A a b) : (out A a \ out A b).card ≤ deg A a + 1 - deg A b := by
  have sub : out A b \ out A a ⊆ univ.filter (fun v => v ≠ a ∧ ¬ A a v ∧ ¬ A v a) := by
    intro t ht
    simp only [out,mem_sdiff,mem_filter,mem_univ,true_and] at ht
    obtain ⟨l,r⟩ := ht
    exact mem_filter.mpr ⟨mem_univ _,fun e => g.asym h (e ▸ l), r, g.tri h l⟩
  have small := (card_le_card sub).trans (g.single a)
  have i := card_sdiff_add_card_inter (out A a) (out A b)
  have j := card_sdiff_add_card_inter (out A b) (out A a)
  rw [inter_comm] at j
  unfold deg
  have pos : 0 < (out A a \ out A b).card :=
    card_pos.mpr ⟨b,by simp [out,h,g.loop]⟩
  omega

lemma Nice.mono (g : Nice A) (h : A a b) : deg A b ≤ deg A a := by
  have pos : 0 < (out A a \ out A b).card :=
    card_pos.mpr ⟨b,by simp [out,h,g.loop]⟩
  have := g.drop h
  omega

lemma Nice.opposite (g : Nice A) (u : A a b) (v : A b c) (e : deg A a ≤ deg A c) : Miss A a c := by
  refine ⟨fun he => g.asym u (he.symm ▸ v),?_,g.tri u v⟩
  intro ac
  have := g.drop ac
  have small : (out A a \ out A c).card ≤ 1 := by omega
  exact g.ne v (card_le_one.mp small b (by simp [out,u,g.asym v]) c (by simp [out,ac,g.loop]))

structure Quad (A : V → V → Prop) (a b c d : V) : Prop where
  ab : A a b
  bc : A b c
  cd : A c d
  da : A d a

omit [Fintype V] in
lemma Quad.rot (q : Quad A a b c d) : Quad A b c d a := ⟨q.bc,q.cd,q.da,q.ab⟩

lemma Nice.miss (g : Nice A) (q : Quad A a b c d) : Miss A a c :=
  g.opposite q.ab q.bc ((g.mono q.da).trans (g.mono q.cd))

lemma Nice.equal (g : Nice A) (u : Quad A a b c d) (v : Quad A a x y z) :
    b=x ∧ c=y ∧ d=z := by
  have h := g.unique (g.miss u) (g.miss v)
  subst y
  have hx : Miss A d x := by
    have dx : d ≠ x := by rintro rfl; exact g.asym u.cd v.bc
    exact ⟨dx, g.tri v.bc u.cd, g.tri u.da v.ab⟩
  have hb := g.unique (g.miss u.rot).symm hx
  subst x
  exact ⟨rfl,rfl,g.unique (g.miss u.rot) (g.miss v.rot)⟩

def Near (A : V → V → Prop) (a x : V) : Prop :=
  ∃ b c d, Quad A a b c d ∧ x ∈ ({a,b,c,d} : Finset V)

lemma Nice.members (g : Nice A) (q : Quad A a b c d) (h : Near A a x) :
    x ∈ ({a,b,c,d} : Finset V) := by
  obtain ⟨u,v,w,q',m⟩ := h
  obtain ⟨rfl,rfl,rfl⟩ := g.equal q q'
  exact m

omit [Fintype V] in
lemma Quad.near (q : Quad A a b c d) (hx : x ∈ ({a,b,c,d} : Finset V))
    (hy : y ∈ ({a,b,c,d} : Finset V)) : Near A x y := by
  simp only [mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact ⟨_,_,_,q,hy⟩
  · refine ⟨_,_,_,q.rot,?_⟩
    simpa only [mem_insert,mem_singleton,or_comm,or_left_comm,or_assoc] using hy
  · refine ⟨_,_,_,q.rot.rot,?_⟩
    simpa only [mem_insert,mem_singleton,or_comm,or_left_comm,or_assoc] using hy
  · refine ⟨_,_,_,q.rot.rot.rot,?_⟩
    simpa only [mem_insert,mem_singleton,or_comm,or_left_comm,or_assoc] using hy

omit [Fintype V] in
lemma Near.symm (h : Near A a x) : Near A x a := by
  obtain ⟨b,c,d,q,m⟩ := h
  exact q.near m (by simp)

lemma Nice.joint (g : Nice A) (h : Near A a x) (k : Near A b x) : Near A a b := by
  obtain ⟨u,v,w,q,m⟩ := h.symm
  exact q.near m (g.members q k.symm)

noncomputable def idx (a : V) := (Fintype.equivFin V a).val

def First (A : V → V → Prop) (a : V) := ∀ y, Near A a y → idx a ≤ idx y
noncomputable def cuts (A : V → V → Prop) : Finset (V × V) :=
  univ.filter fun e => (∃ c d, Quad A e.1 e.2 c d) ∧ First A e.1

lemma Nice.hit (g : Nice A) (q : Quad A a b c d) :
    (a,b) ∈ cuts A ∨ (b,c) ∈ cuts A ∨ (c,d) ∈ cuts A ∨ (d,a) ∈ cuts A := by
  let S : Finset V := {a,b,c,d}
  obtain ⟨m,hm,minim⟩ := exists_min_image S idx ⟨a,by simp [S]⟩
  have fm : First A m := fun y h => minim y (g.members q (g.joint
    (q.near (show a ∈ S by simp [S]) hm) h.symm))
  simp only [S,mem_insert,mem_singleton] at hm
  rcases hm with rfl|rfl|rfl|rfl
  · exact Or.inl (mem_filter.mpr ⟨mem_univ _,⟨_,_,q⟩,fm⟩)
  · exact Or.inr (Or.inl (mem_filter.mpr ⟨mem_univ _,⟨_,_,q.rot⟩,fm⟩))
  · exact Or.inr (Or.inr (Or.inl (mem_filter.mpr ⟨mem_univ _,⟨_,_,q.rot.rot⟩,fm⟩)))
  · exact Or.inr (Or.inr (Or.inr (mem_filter.mpr ⟨mem_univ _,⟨_,_,q.rot.rot.rot⟩,fm⟩)))

noncomputable def holes (A : V → V → Prop) : Finset (V × V) :=
  univ.filter fun t => Miss A t.1 t.2

noncomputable def marks (A : V → V → Prop) (e : V × V) : Finset (V × V) :=
  (holes A).filter fun t => Near A e.1 t.1

lemma Nice.four (g : Nice A) (e : V × V) (he : e ∈ cuts A) : 4 ≤ (marks A e).card := by
  obtain ⟨c,d,q⟩ := (mem_filter.mp he).2.1
  have a := g.miss q
  have b := g.miss q.rot
  let P : Finset (V × V) := {(e.1,c),(e.2,d),(c,e.1),(d,e.2)}
  have base : P.card = 4 := by
    have h1 := g.ne q.ab
    have h2 := g.ne q.bc
    have h3 := g.ne q.cd
    have h4 := (g.ne q.da).symm
    simp [P,h1,h2,h3,h4,a.1,b.1]
  have sub : P ⊆ marks A e := by
    intro v hv
    have inside : e.1 ∈ ({e.1,e.2,c,d} : Finset V) := by simp
    simp only [P,mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl|rfl|rfl
    · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,a⟩,q.near inside (by simp)⟩
    · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,b⟩,q.near inside (by simp)⟩
    · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,a.symm⟩,q.near inside (by simp)⟩
    · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,b.symm⟩,q.near inside (by simp)⟩
  exact base ▸ card_le_card sub

lemma Nice.count (g : Nice A) : 4 * (cuts A).card ≤ (holes A).card := by
  have ds : (↑(cuts A) : Set (V × V)).PairwiseDisjoint (marks A) := by
    rintro ⟨a,b⟩ he ⟨x,y⟩ hf hne
    apply disjoint_left.mpr
    intro t ht kt
    obtain ⟨⟨c,d,u⟩,fa⟩ := (mem_filter.mp he).2
    obtain ⟨⟨r,s,v⟩,fx⟩ := (mem_filter.mp hf).2
    have ax : Near A a x := g.joint (mem_filter.mp ht).2 (mem_filter.mp kt).2
    have eq : a = x := (Fintype.equivFin V).injective
      (Fin.ext (le_antisymm (fa x ax) (fx a ax.symm)))
    subst x
    exact hne (Prod.ext rfl (g.equal u v).1)
  calc
    _ = ∑ _e ∈ cuts A, 4 := by simp [mul_comm]
    _ ≤ ∑ e ∈ cuts A, (marks A e).card := sum_le_sum g.four
    _ = ((cuts A).biUnion (marks A)).card := (card_biUnion ds).symm
    _ ≤ _ := card_le_card (biUnion_subset.mpr (fun e _ => filter_subset ..))

lemma Nice.free (g : Nice A) :
    ∀ v m, 0 < m → ¬ ∃ f : ℕ → V, f 0=v ∧ f m=v ∧
      ∀ i < m, A (f i) (f (i+1)) ∧ (f i,f (i+1)) ∉ cuts A := by
  rintro v m hm ⟨f,rfl,fin,h⟩
  have high : 4 ≤ m := by
    have a := (h 0 hm).1
    by_cases p : m = 1
    · subst m
      exact (g.ne a fin.symm).elim
    have b := (h 1 (by omega)).1
    by_cases q : m = 2
    · subst m
      rw [show 1+1=2 from rfl,fin] at b
      exact (g.asym a b).elim
    have c := (h 2 (by omega)).1
    by_cases r : m = 3
    · subst m
      rw [show 2+1=3 from rfl,fin] at c
      exact (g.tri a b c).elim
    omega
  have weak (k : ℕ) (l : ℕ) (hkl : k ≤ l) (hlm : l ≤ m) :
      deg A (f l) ≤ deg A (f k) := by
    induction l, hkl using Nat.le_induction with
    | base => exact le_rfl
    | succ l _ ih => exact (g.mono (h l (by omega)).1).trans (ih (by omega))
  have cycle (k : ℕ) (hkm : k+2 ≤ m) : Miss A (f k) (f (k+2)) := by
    have bound := weak (k+2) m hkm le_rfl
    rw [fin] at bound
    exact g.opposite (h k (by omega)).1 (h (k+1) (by omega)).1
      ((weak 0 k (by omega) (by omega)).trans bound)
  have f4 : f 4 = f 0 := g.unique (cycle 2 high) (cycle 0 (by omega)).symm
  obtain ⟨p,u⟩ := h 0 (by omega)
  obtain ⟨q,v⟩ := h 1 (by omega)
  obtain ⟨r,w⟩ := h 2 (by omega)
  obtain ⟨s,t⟩ := h 3 (by omega)
  rw [show 3+1=4 from rfl,f4] at s t
  exact (g.hit ⟨p,q,r,s⟩).elim u fun z => z.elim v fun y => y.elim w t

end MatchedFour

open MatchedFour
theorem Conjectures.CaccettaHaggkvist.CssMatchingComplementHalfBound : by
  classical
  exact ∀ (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Walk : Rel → ℕ → V → V → Prop := fun A m u v =>
      ∃ f : ℕ → V, f 0 = u ∧ f m = v ∧ ∀ i < m, A (f i) (f (i + 1))
    let Cycle : Rel → ℕ → Prop := fun A m =>
      ∃ f : Fin m → V, Function.Injective f ∧
        ∀ i, A (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
    let Arcs : Rel → Finset (V × V) := fun A => Finset.univ.filter (fun p : V × V => A p.1 p.2)
    let NonEdges : Rel → ℕ := fun A =>
      (Finset.univ.filter (fun p : V × V => p.1 ≠ p.2 ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1)).card
    let Acyclic : Rel → Prop := fun B => ∀ v m, 0 < m → ¬ Walk B m v v
    let FeedbackSet : Rel → Finset (V × V) → Prop := fun A F =>
      F ⊆ Arcs A ∧ Acyclic (fun u v => A u v ∧ (u, v) ∉ F)
    let MatchingComp : Rel → Prop := fun A =>
      ∀ u : V, (Finset.univ.filter (fun v => v ≠ u ∧ ¬ A u v ∧ ¬ A v u)).card ≤ 1
    ∀ A, (∀ i, ¬ A i i) → ¬ Cycle A 2 → ¬ Cycle A 3 → MatchingComp A →
      ∃ F : Finset (V × V), FeedbackSet A F ∧ 4 * F.card ≤ NonEdges A := by
  classical
  intro V inst non
  dsimp only
  intro A loop two three one
  have ne {x y : V} (h : A x y) : x ≠ y := by
    rintro rfl
    exact loop _ h
  have g : Nice A := by
    refine ⟨loop,?_,?_,one⟩
    · intro x y a b
      apply two
      let f : Fin 2 → V := fun i => if i.val=0 then x else y
      refine ⟨f,?_,?_⟩
      · intro i j
        fin_cases i <;> fin_cases j <;> simp [f,ne a,ne b]
      · intro i
        fin_cases i
        · exact a
        · exact b
    · intro x y z a b c
      apply three
      let f : Fin 3 → V := fun i => if i.val=0 then x else if i.val=1 then y else z
      refine ⟨f,?_,?_⟩
      · intro i j
        fin_cases i <;> fin_cases j <;>
          simp [f,ne a,ne b,ne c,(ne a).symm,(ne b).symm,(ne c).symm]
      · intro i
        fin_cases i
        · exact a
        · exact b
        · exact c
  refine ⟨cuts A,⟨?_,g.free⟩,g.count.trans (Finset.card_le_card ?_)⟩
  · intro e he
    obtain ⟨c,d,q⟩ := (Finset.mem_filter.mp he).2.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,q.ab⟩
  · intro e he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp he).2⟩
