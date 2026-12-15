import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

namespace FSS
open Finset
open scoped Classical

variable {V U : Type} {S X : Finset V} {R : V → Finset V} {L k p q d i j : ℕ} {x y z : V}

def Walk (R : V → Finset V) (d : ℕ) (x y : V) : Prop :=
  ∃ f : ℕ → V, f 0 = x ∧ f d = y ∧ ∀ i < d, f (i+1) ∈ R (f i)

def Near (R : V → Finset V) (d : ℕ) (x y : V) : Prop :=
  ∃ m ≤ d, Walk R m x y

def Nice (S : Finset V) (R : V → Finset V) (L : ℕ) : Prop :=
  S.Nonempty ∧ (∀ x ∈ S, (R x).Nonempty) ∧ (∀ x ∈ S, R x ⊆ S) ∧
  ∀ x ∈ S, ∀ d, 0 < d → d ≤ L → ¬ Walk R d x x

lemma zero (x : V) : Walk R 0 x x := ⟨fun _ => x,rfl,rfl,by simp⟩

lemma zeroEq (h : Walk R 0 x y) : x = y := by
  obtain ⟨_,hx,hy,_⟩ := h
  exact hx.symm.trans hy

lemma edge (h : y ∈ R x) : Walk R 1 x y := by
  refine ⟨fun a => if a = 0 then x else y,by simp,by simp,?_⟩
  intro a ha
  have : a = 0 := by omega
  simpa [this] using h

lemma Walk.join (h : Walk R p x y) (t : Walk R q y z) : Walk R (p+q) x z := by
  obtain ⟨f,f0,fp,fh⟩ := h
  obtain ⟨g,g0,gq,gh⟩ := t
  let u := fun i : ℕ => if i < p then f i else g (i-p)
  have lo : ∀ i ≤ p, u i = f i := by
    intro i h
    by_cases a : i < p
    · exact ite_eq_left a
    · have : i = p := by omega
      simp [u,this,g0,fp]
  have hi : ∀ i, p ≤ i → u i = g (i-p) := fun _ h => ite_eq_right (by omega)
  refine ⟨u,(lo 0 (by omega)).trans f0,by rw [hi _ (by omega),Nat.add_sub_cancel_left,gq],?_⟩
  intro i h
  by_cases a : i < p
  · rw [lo _ (by omega),lo _ (by omega)]
    exact fh _ a
  · rw [hi _ (by omega),hi _ (by omega),show i+1-p=i-p+1 by omega]
    exact gh _ (by omega)

lemma Walk.map {T : U → Finset U} (h : Walk R p x y) (f : V → U)
    (hf : ∀ a b, b ∈ R a → f b ∈ T (f a)) : Walk T p (f x) (f y) := by
  obtain ⟨g,g0,gp,gh⟩ := h
  exact ⟨fun i => f (g i),congrArg f g0,congrArg f gp,fun i hi => hf _ _ (gh i hi)⟩

lemma Walk.last (h : Walk R (d+1) x y) : ∃ z, Walk R d x z ∧ y ∈ R z := by
  obtain ⟨f,h0,hf,hw⟩ := h
  exact ⟨f d,⟨f,h0,rfl,fun i hi => hw i (by omega)⟩,hf ▸ hw d (by omega)⟩

lemma Near.inc (h : Near R i x y) (hi : i ≤ j) : Near R j x y := by
  obtain ⟨a,ha,w⟩ := h
  exact ⟨a,ha.trans hi,w⟩

lemma Near.step (h : Near R i x y) (e : z ∈ R y) : Near R (i+1) x z := by
  obtain ⟨a,ha,w⟩ := h
  exact ⟨a+1,by omega,w.join (edge e)⟩

lemma Near.self (R : V → Finset V) (i : ℕ) (x : V) : Near R i x x :=
  ⟨0,by omega,zero x⟩

lemma Nice.lt (h : Nice S R L) (hx : x ∈ S) (a : Near R p x y)
    (b : Near R q y x) (hl : p+q ≤ L) : x = y := by
  obtain ⟨i,hi,ai⟩ := a
  obtain ⟨j,hj,bj⟩ := b
  by_cases u : i = 0
  · subst i; exact zeroEq ai
  · exact False.elim (h.2.2.2 x hx (i+j) (by omega) (by omega) (ai.join bj))

lemma Nice.path (h : Nice S R L) (hx : x ∈ S) (d : ℕ) :
    ∃ y ∈ S, Walk R d x y := by
  induction d with
  | zero => exact ⟨x,hx,zero x⟩
  | succ d ih =>
    obtain ⟨y,hy,hw⟩ := ih
    obtain ⟨z,hz⟩ := h.2.1 _ hy
    exact ⟨z,h.2.2.1 _ hy hz,hw.join (edge hz)⟩

lemma Nice.loc (h : Nice S R L) (hx : x ∈ S) (hw : Walk R d x y) : y ∈ S := by
  induction d generalizing y with
  | zero => rwa [← zeroEq hw]
  | succ d ih =>
    obtain ⟨a,ha,ay⟩ := hw.last
    exact h.2.2.1 a (ih ha) ay

lemma Nice.growth (h : Nice S R L) : L+1 ≤ S.card := by
  obtain ⟨x,hx⟩ := h.1
  obtain ⟨y,_,f,hf,_,hw⟩ := h.path hx L
  have ins : ∀ i ≤ L, f i ∈ S := by
    intro i hi
    exact h.loc hx (show Walk R i x (f i) from ⟨f,hf,rfl,fun j hj => hw j (by omega)⟩)
  have lt : ∀ i j : ℕ, i < j → j ≤ L → f i ≠ f j := by
    intro i j a b eq
    apply h.2.2.2 _ (ins i (by omega)) (j-i) (by omega) (by omega)
    exact ⟨fun t => f (i+t),by simp,by change f (i+(j-i)) = f i; rw [show i+(j-i) = j by omega,eq],
      fun t ht => by change f (i+(t+1)) ∈ R (f (i+t)); rw [← Nat.add_assoc];exact hw _ (by omega)⟩
  have sub : (range (L+1)).image f ⊆ S := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    exact ins i (Nat.le_of_lt_succ (mem_range.mp hi))
  have le := card_le_card sub
  rw [card_image_of_injOn,card_range] at le
  · exact le
  · intro i hi j hj he
    simp only [mem_coe,mem_range] at hi hj
    rcases lt_trichotomy i j with a|a|a
    · exact False.elim (lt i j a (by omega) he)
    · exact a
    · exact False.elim (lt j i a (by omega) he.symm)

lemma Nice.subset (h : Nice S R L) (sb : X ⊆ S) (ne : X.Nonempty)
    (pos : ∀ x ∈ X, (R x ∩ X).Nonempty) :
    Nice X (fun v => R v ∩ X) L := by
  refine ⟨ne,pos,fun _ _ => inter_subset_right,?_⟩
  intro x hx d hd hl hw
  exact h.2.2.2 x (sb hx) d hd hl
    (hw.map id (fun _ _ hh => (mem_inter.mp hh).1))

lemma shorten (R : V → Finset V) (h : ∃ d, 0 < d ∧ d ≤ L ∧ ∃ x, Walk R d x x)
    (free : ∀ x, x ∉ R x) :
    ∃ m, 2 ≤ m ∧ m ≤ L ∧ ∃ f : Fin m → V, Function.Injective f ∧
      ∀ i, f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ ∈ R (f i) := by
  let m := Nat.find h
  obtain ⟨hm,ml,x,f,hf,fx,hw⟩ := Nat.find_spec h
  change 0 < m at hm
  change m ≤ L at ml
  change f m = x at fx
  change ∀ i < m, f (i+1) ∈ R (f i) at hw
  have two : 2 ≤ m := by
    by_contra no
    have a := hw 0 hm
    rw [show 0+1=m by omega,fx,hf] at a
    exact free x a
  have different : ∀ i j : ℕ, i < j → j < m → f i ≠ f j := by
    intro i j a b eq
    have short : Walk R (j-i) (f i) (f i) := by
      refine ⟨fun t => f (i+t),by simp,?_,?_⟩
      · change f (i+(j-i)) = f i
        rw [show i+(j-i)=j by omega,eq]
      intro t ht
      change f (i+(t+1)) ∈ R (f (i+t))
      rw [← Nat.add_assoc]
      exact hw _ (by omega)
    have le : m ≤ j-i := Nat.find_min' h ⟨by omega,by omega,f i,short⟩
    omega
  refine ⟨m,two,ml,fun i => f i.val,?_,?_⟩
  · intro i j eq
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with a|a|a
    · exact False.elim (different _ _ a j.isLt eq)
    · exact a
    · exact False.elim (different _ _ a i.isLt eq.symm)
  intro i
  change f ((i.val+1) % m) ∈ R (f i.val)
  have a := hw _ i.isLt
  by_cases b : i.val+1 < m
  · rw [Nat.mod_eq_of_lt b]
    exact a
  have e : i.val+1 = m := by omega
  rw [e,fx] at a
  rw [e,Nat.mod_self,hf]
  exact a

end FSS
open FSS Finset

theorem Conjectures.CaccettaHaggkvist.FourFreeSymmetricSphereBound : (by
  classical
  exact ∀ (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
    let OutTwo : Rel → V → Finset V := fun A v =>
      Finset.univ.filter (fun w => w ≠ v ∧ ¬ A v w ∧ ∃ u, A v u ∧ A u w)
    let Cycle : Rel → ℕ → Prop := fun A m =>
      ∃ f : Fin m → V, Function.Injective f ∧
        ∀ i, A (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
    let Prem : Rel → ℕ → Prop := fun A r =>
      0 < r ∧ (∀ i, ¬ A i i) ∧ ∀ i, r ≤ (Out A i).card
    let FourFree : Rel → Prop := fun A =>
      (∀ i, ¬ A i i) ∧ ¬ Cycle A 2 ∧ ¬ Cycle A 3 ∧ ¬ Cycle A 4
    ∀ A, FourFree A →
      (Fintype.card V + 2 * (∑ v : V, (Out A v).card) + 2 * (∑ v : V, (OutTwo A v).card) ≤
          Fintype.card V * Fintype.card V) ∧
      (∀ r, r ≤ 4 → Prem A r → 4 * r + 1 ≤ Fintype.card V)) := by
  classical
  intro V inst ne
  dsimp only
  intro A free
  let R := fun v => univ.filter (A v)
  let T := fun v => univ.filter (fun w => w ≠ v ∧ ¬ A v w ∧ ∃ u, A v u ∧ A u w)
  let B := fun v => R v ∪ T v
  let I := fun v => univ.filter (fun w => v ∈ B w)
  have nl : ∀ v, v ∉ R v := fun v h => free.1 v (mem_filter.mp h).2
  have closed : ∀ v, ∀ d, 0 < d → d ≤ 4 → ¬ Walk R d v v := by
    intro v d hd hu hw
    obtain ⟨m,hm,ml,f,hf,fw⟩ := shorten R (L:=4) ⟨d,hd,hu,v,hw⟩ nl
    have steps := fun i => (mem_filter.mp (fw i)).2
    rcases show m = 2 ∨ m = 3 ∨ m = 4 by omega with e|e|e
    · subst m; exact free.2.1 ⟨f,hf,steps⟩
    · subst m; exact free.2.2.1 ⟨f,hf,steps⟩
    · subst m; exact free.2.2.2 ⟨f,hf,steps⟩
  have near : ∀ v, ∀ w ∈ B v, ∃ d, 0 < d ∧ d ≤ 2 ∧ Walk R d v w := by
    intro v w hw
    rcases mem_union.mp hw with a|a
    · exact ⟨1,by decide,by decide,edge a⟩
    obtain ⟨_,_,_,u,vu,uw⟩ := mem_filter.mp a
    have a1 : u ∈ R v := mem_filter.mpr ⟨mem_univ _,vu⟩
    have a2 : w ∈ R u := mem_filter.mpr ⟨mem_univ _,uw⟩
    exact ⟨2,by decide,by decide,(edge a1).join (edge a2)⟩
  have locals : ∀ v, 1 + (B v).card + (I v).card ≤ Fintype.card V := by
    intro v
    have nb : v ∉ B v := by
      intro h
      obtain ⟨d,hp,hu,w⟩ := near _ _ h
      exact closed v d hp (by omega) w
    have dis : Disjoint (B v) (I v) := by
      apply disjoint_left.mpr
      intro w bw iw
      obtain ⟨d,hp,hu,f⟩ := near _ _ bw
      obtain ⟨e,ep,eu,g⟩ := near _ _ (mem_filter.mp iw).2
      exact closed v (d+e) (by omega) (by omega) (f.join g)
    have n : v ∉ B v ∪ I v := fun h => (mem_union.mp h).elim nb (fun i => nb (mem_filter.mp i).2)
    have u := card_le_univ (insert v (B v ∪ I v))
    rw [card_insert_of_notMem n,card_union_of_disjoint dis] at u
    omega
  have eq : ∑ v, (I v).card = ∑ v, (B v).card := by
    calc
      _ = ∑ v : V, ∑ w : V, if v ∈ B w then 1 else 0 := by
        apply sum_congr rfl
        intro v _
        rw [← sum_filter,sum_const];simp [I]
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro v _
        rw [← sum_filter,sum_const];simp
  have t := sum_le_sum (s:=univ) (fun v _ => locals v)
  rw [sum_add_distrib,sum_add_distrib,eq,sum_const,sum_const,card_univ,
    Nat.nsmul_eq_mul, Nat.nsmul_eq_mul,Nat.mul_one] at t
  constructor
  · have q : ∀ v, (B v).card = (R v).card + (T v).card := by
      intro v
      exact card_union_of_disjoint (disjoint_left.mpr (fun w l r =>
        (mem_filter.mp r).2.2.1 (mem_filter.mp l).2))
    simp_rw [q] at t
    rw [sum_add_distrib] at t
    change Fintype.card V + 2 * (∑ v, (R v).card) + 2 * (∑ v, (T v).card) ≤ _
    omega
  intro r hr prem
  have low : ∀ v, 2 * r ≤ (B v).card := by
    intro v
    obtain ⟨S,hs,sz⟩ := exists_subset_card_eq (show r ≤ (R v).card from prem.2.2 v)
    have ex : ∃ x ∈ S, Disjoint S (R x) := by
      by_contra h
      have good : Nice S (fun x => R x ∩ S) 4 := by
        refine ⟨card_pos.mp (by rw [sz]; exact prem.1), ?_, fun _ _ => inter_subset_right, ?_⟩
        · intro x hx
          by_contra e
          apply h
          exact ⟨x,hx,disjoint_left.mpr (fun y ys yr => e ⟨y,mem_inter.mpr ⟨yr,ys⟩⟩)⟩
        · intro x _ d hp hu hw
          exact closed x d hp hu (hw.map id (fun _ _ hh => (mem_inter.mp hh).1))
      have := good.growth
      omega
    obtain ⟨x,xs,dis⟩ := ex
    have vx := hs xs
    have sub : S ∪ R x ⊆ B v := by
      refine union_subset (hs.trans subset_union_left) ?_
      intro w hw
      by_cases vw : A v w
      · exact mem_union.mpr (.inl (mem_filter.mpr ⟨mem_univ _,vw⟩))
      have wv : w ≠ v := by
        rintro rfl
        exact closed w 2 (by decide) (by decide) ((edge vx).join (edge hw))
      exact mem_union.mpr (.inr (mem_filter.mpr ⟨mem_univ _,wv,vw,x,
        (mem_filter.mp vx).2,(mem_filter.mp hw).2⟩))
    have b := card_le_card sub
    rw [card_union_of_disjoint dis,sz] at b
    have h : r ≤ (R x).card := prem.2.2 x
    omega
  have u := sum_le_sum (s:=univ) (fun v _ => low v)
  rw [sum_const,card_univ,Nat.nsmul_eq_mul] at u
  apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α:=V))
  rw [Nat.mul_add,Nat.mul_one, show 4 * r = 2 * r + 2 * r by omega, Nat.mul_add]
  omega

