import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/- The common-in-neighbourhood argument of Hamburger, Haxell and Kostochka.
   We bound arcs outside the feedback set by peeling sources up to a
   residual r-set. All non-edges used as summation indices are ordered. -/

namespace ZeroHHKcap
open Finset
open scoped Classical

variable {V : Type} [Fintype V] {r : ℕ} {A : V → V → Prop}

def Cyc (A : V → V → Prop) (m : ℕ) := ∃ f : Fin m → V, Function.Injective f ∧
    ∀ i, A (f i) (f ⟨(i.val+1) % m,Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)

def Free (A : V → V → Prop) :=
  ∀ v m, 0 < m → ¬ ∃ f : ℕ → V, f 0=v ∧ f m=v ∧ ∀ i < m, A (f i) (f (i+1))

noncomputable def arcs (A : V → V → Prop) :=
  univ.filter (fun p : V × V => A p.1 p.2)

noncomputable def gaps (A : V → V → Prop) :=
  univ.filter (fun p : V × V => p.1 ≠ p.2 ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1)

noncomputable def inside (A : V → V → Prop) (S : Finset V) :=
  (arcs A).filter (fun p => p.1 ∈ S ∧ p.2 ∈ S)

lemma cap (nl : ∀ i, ¬ A i i) (n2 : ¬ Cyc A 2) (S : Finset V) :
    2 * (inside A S).card + ((gaps A).filter (fun p => p.1 ∈ S ∧ p.2 ∈ S)).card ≤ S.card * S.card := by
  let E := inside A S
  let D := (gaps A).filter (fun p => p.1 ∈ S ∧ p.2 ∈ S)
  have no : ∀ x y, A x y → ¬ A y x := by
    intro x y h k
    have ne : x ≠ y := by rintro rfl; exact nl _ h
    apply n2
    refine ⟨fun i => if i.val=0 then x else y,?_,?_⟩
    · intro i j e
      apply Fin.ext
      dsimp only at e
      split at e <;> split at e
      · omega
      · exact (ne e).elim
      · exact (ne e.symm).elim
      · omega
    intro i
    rcases show i=0 ∨ i=1 by omega with rfl|rfl
    · exact h
    · exact k
  have p : ∀ z ∈ E, A z.1 z.2 ∧ z.1 ∈ S ∧ z.2 ∈ S := by
    intro z h
    exact ⟨(mem_filter.mp (mem_filter.mp h).1).2,(mem_filter.mp h).2⟩
  have d : Disjoint E (E.image Prod.swap) := by
    apply disjoint_left.mpr
    intro z he hw
    obtain ⟨w,ww,rfl⟩ := mem_image.mp hw
    exact no _ _ (p w ww).1 (p _ he).1
  have e : Disjoint (E ∪ E.image Prod.swap) D := by
    apply disjoint_left.mpr
    intro z he hz
    have g := (mem_filter.mp (mem_filter.mp hz).1).2
    rcases mem_union.mp he with h|h
    · exact g.2.1 (p _ h).1
    obtain ⟨w,ww,rfl⟩ := mem_image.mp h
    exact g.2.2 (p _ ww).1
  have sub : E ∪ E.image Prod.swap ∪ D ⊆ S ×ˢ S := by
    intro z h
    apply mem_product.mpr
    rcases mem_union.mp h with a|a
    · rcases mem_union.mp a with b|b
      · exact (p z b).2
      obtain ⟨w,ww,rfl⟩ := mem_image.mp b
      exact (p w ww).2.symm
    exact (mem_filter.mp a).2
  have h := card_le_card sub
  rw [card_union_of_disjoint e,card_union_of_disjoint d,
    card_image_of_injective E Prod.swap_injective,card_product] at h
  rw [two_mul]
  exact h

lemma source (ac : Free A) (S : Finset V) (ne : S.Nonempty) :
    ∃ v ∈ S, ∀ w ∈ S, ¬ A w v := by
  by_contra! bad
  have h : ∀ v : S, ∃ w : S, A w v := by
    intro v
    obtain ⟨w,m,b⟩ := bad v v.property
    exact ⟨⟨w,m⟩,b⟩
  let g := fun v : S => (h v).choose
  obtain ⟨u,mu⟩ := ne
  let f : ℕ → S := Nat.rec ⟨u,mu⟩ (fun _ x => g x)
  have step : ∀ i : ℕ, A (f (i+1)).val (f i).val := by
    intro i
    change A (g (f i)).val (f i).val
    exact (h (f i)).choose_spec
  obtain ⟨x,y,n,e⟩ := Finite.exists_ne_map_eq_of_infinite f
  obtain ⟨i,j,ij,eq⟩ : ∃ i j : ℕ, i < j ∧ f i = f j := by
    rcases n.lt_or_gt with a|a
    · exact ⟨_,_,a,e⟩
    · exact ⟨_,_,a,e.symm⟩
  apply ac (f j).val (j-i) (by omega)
  refine ⟨fun t => (f (j-t)).val,by simp,?_,?_⟩
  · simp [show j-(j-i) = i by omega,eq]
  intro t ht
  change A (f (j-t)).val (f (j-(t+1))).val
  rw [show j-t = j-(t+1)+1 by omega]
  exact step _

lemma peel (ac : Free A) (nl : ∀ i, ¬ A i i) (n2 : ¬ Cyc A 2)
    (od : ∀ v, (univ.filter (A v)).card ≤ r) (S : Finset V) (ge : r ≤ S.card) :
    2*(inside A S).card + r*r ≤ 2*r*S.card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases ge.eq_or_lt with eq|lt
    · have q := cap nl n2 S
      rw [← eq] at q ⊢
      rw [Nat.mul_assoc]
      omega
    obtain ⟨v,vm,ns⟩ := source ac S (card_pos.mp (by omega))
    let U := S.erase v
    let X := (univ.filter (A v)).image (fun w => (v,w))
    have su : inside A S ⊆ inside A U ∪ X := by
      rintro ⟨x,y⟩ he
      obtain ⟨a,xm,ym⟩ := mem_filter.mp he
      have xy : A x y := (mem_filter.mp a).2
      by_cases b : x=v
      · subst x
        exact mem_union.mpr (.inr (mem_image.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,xy⟩,rfl⟩))
      have c : y ≠ v := by rintro rfl; exact ns x xm xy
      exact mem_union.mpr (.inl (mem_filter.mpr ⟨a,mem_erase.mpr ⟨b,xm⟩,mem_erase.mpr ⟨c,ym⟩⟩))
    have q := (card_le_card su).trans (card_union_le _ _)
    have l : X.card ≤ r := card_image_le.trans (od v)
    have hu : U.card+1 = S.card := card_erase_add_one vm
    have p := ih U (erase_ssubset vm) (by omega)
    rw [← hu,Nat.mul_add,Nat.mul_one]
    omega

lemma numeric {c a b m e f u r : ℚ}
    (hc : 0 < c) (ha : 0 < a)
    (eq : b = (c*a*a+2*a-1)/(2*a*(1+c))) (hb : 1/2 < b)
    (hm : 0 ≤ m) (hr : 0 ≤ r) (hu : 0 ≤ u)
    (h1 : 2*e+u ≤ m*m) (h2 : 2*f ≤ c*u) (h3 : m ≤ a*r)
    (hp : r ≤ m → 2*e + r*r ≤ 2*r*m + 2*f) :
    e ≤ b*r*m := by
  rcases le_total m r with l|l
  · nlinarith only [hu,h1,mul_le_mul_of_nonneg_right l hm,
      mul_le_mul_of_nonneg_right hb.le (mul_nonneg hr hm)]
  have le : 2*(1+c)*e ≤ c*m*m+2*r*m-r*r := by
    linarith only [hp l,h2,mul_le_mul_of_nonneg_left h1 hc.le]
  have rat := (eq_div_iff (show 2*a*(1+c) ≠ 0 by positivity)).mp eq
  apply le_of_mul_le_mul_left _ (show 0 < 2*a*(1+c) by positivity)
  linarith only [mul_le_mul_of_nonneg_left le ha.le,
    congrArg (fun x => x*r*m) rat,
    mul_nonneg (sub_nonneg.mpr h3) (show 0 ≤ c*a*m+r by positivity)]

def Hyp (c : ℚ) := ∀ (W : Type) [Fintype W] [Nonempty W] (B : W → W → Prop),
  (∀ i, ¬ B i i) → ¬ Cyc B 2 → ¬ Cyc B 3 →
    ∃ F : Finset (W × W), F ⊆ arcs B ∧
      Free (fun u w => B u w ∧ (u,w) ∉ F) ∧
      2 * (F.card : ℚ) ≤ c * ((gaps B).card : ℚ)

def remRel (A : V → V → Prop) (F : Finset (V × V)) (u w : V) := A u w ∧ (u,w) ∉ F

lemma size {c a b : ℚ} (hc : 0 < c) (ha : 0 < a)
    (eq : b = (c*a*a+2*a-1)/(2*a*(1+c))) (hb : 1/2 < b)
    (hyp : Hyp c) [Nonempty V]
    (nl : ∀ i, ¬ A i i) (n2 : ¬ Cyc A 2) (n3 : ¬ Cyc A 3)
    (od : ∀ v, (univ.filter (A v)).card ≤ r)
    (le : (Fintype.card V : ℚ) ≤ a*r) :
    ((arcs A).card : ℚ) ≤ b*r*Fintype.card V := by
  obtain ⟨F,hF,hac,cf⟩ := hyp V A nl n2 n3
  have cap' := cap nl n2 univ
  simp only [inside,mem_univ,and_self,filter_true,card_univ] at cap'
  apply numeric hc ha eq hb (by positivity) (by positivity)
    (show (0:ℚ) ≤ (gaps A).card by positivity) _ cf le
  · intro lr
    have hl : r ≤ (univ : Finset V).card := by rw [card_univ];exact_mod_cast lr
    let B := remRel A F
    have n2' : ¬ Cyc B 2 := by
      rintro ⟨f,hf,fw⟩
      exact n2 ⟨f,hf,fun i => (fw i).1⟩
    have od' : ∀ v, (@Finset.filter V (B v) (fun w => Classical.propDecidable (B v w)) univ).card ≤ r := by
      intro v
      refine le_trans (card_le_card ?_) (od v)
      intro w h
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.1⟩
    have h := peel (A:=B) hac (fun i t => nl i t.1) n2' od' univ hl
    rw [card_univ] at h
    have su : arcs A ⊆ inside B univ ∪ F := by
      intro p hp
      by_cases e : p ∈ F
      · exact mem_union.mpr (.inr e)
      exact mem_union.mpr (.inl (mem_filter.mpr ⟨mem_filter.mpr
         ⟨mem_univ _,(mem_filter.mp hp).2,e⟩,mem_univ _,mem_univ _⟩))
    have q := (card_le_card su).trans (card_union_le _ _)
    exact_mod_cast (show 2*(arcs A).card + r*r ≤ 2*r*Fintype.card V + 2*F.card by omega)
  · exact_mod_cast cap'

omit [Fintype V] in
lemma mapCycle {S : Finset V} {m : ℕ}
    (h : Cyc (fun x y : S => A x y) m) : Cyc A m := by
  obtain ⟨f,hf,w⟩ := h
  exact ⟨fun i => (f i).val,Subtype.val_injective.comp hf,w⟩

lemma localCap {c a b : ℚ} (hc : 0 < c) (ha : 0 < a)
    (eq : b = (c*a*a+2*a-1)/(2*a*(1+c))) (hb : 1/2 < b)
    (hyp : Hyp c)
    (nl : ∀ i, ¬ A i i) (n2 : ¬ Cyc A 2) (n3 : ¬ Cyc A 3)
    (od : ∀ v, (univ.filter (A v)).card ≤ r)
    (S : Finset V) (le : (S.card : ℚ) ≤ a*r) :
    ((inside A S).card : ℚ) ≤ b*r*S.card := by
  by_cases en : S.Nonempty
  · let B := fun x y : S => A x y
    have : Nonempty S := ⟨⟨en.choose,en.choose_spec⟩⟩
    have od' : ∀ v, (univ.filter (B v)).card ≤ r := by
      intro v
      refine le_trans ?_ (od v)
      refine card_le_card_of_injOn (fun w : S => w.val) ?_ Subtype.val_injective.injOn
      intro w h
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
    have h := size (A:=B) hc ha eq hb hyp (fun i => nl i)
        (fun t => n2 (mapCycle t)) (fun t => n3 (mapCycle t)) od' (by simpa using le)
    have k : (inside A S).card ≤ (arcs B).card := by
      let f := fun p : S × S => (p.1.val,p.2.val)
      have su : inside A S ⊆ (arcs B).image f := by
        intro p hp
        obtain ⟨e,l,t⟩ := mem_filter.mp hp
        exact mem_image.mpr ⟨(⟨p.1,l⟩,⟨p.2,t⟩),mem_filter.mpr ⟨mem_univ _,(mem_filter.mp e).2⟩,rfl⟩
      exact (card_le_card su).trans card_image_le
    simp only [Fintype.card_coe] at h
    exact le_trans (by exact_mod_cast k) h
  · simp [not_nonempty_iff_eq_empty.mp en,inside]

lemma census {X Y : Type} (D : Finset X) (E : Finset Y)
    (u : X → Finset Y) (v : Y → Finset X)
    (hu : ∀ x ∈ D, u x ⊆ E)
    (hv : ∀ y ∈ E, v y ⊆ D)
    (iff' : ∀ x ∈ D, ∀ y ∈ E, y ∈ u x ↔ x ∈ v y) :
    (∑ x ∈ D, ((u x).card : ℚ)) = ∑ y ∈ E, ((v y).card : ℚ) := by
  calc
    _ = ∑ x ∈ D, ∑ y ∈ E, if y ∈ u x then (1:ℚ) else 0 := by
      apply sum_congr rfl
      intro x hx
      have eq : E.filter (fun y => y ∈ u x) = u x := by
        ext y
        exact mem_filter.trans ⟨And.right,fun h => ⟨hu x hx h,h⟩⟩
      rw [← sum_filter,eq]
      simp
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro y hy
      have eq : D.filter (fun x => y ∈ u x) = v y := by
        ext x
        rw [mem_filter]
        exact ⟨fun h => (iff' x h.1 y hy).mp h.2,fun h => ⟨hv y hy h,(iff' x (hv y hy h) y hy).mpr h⟩⟩
      rw [← sum_filter,eq]
      simp

end ZeroHHKcap
open ZeroHHKcap Finset

theorem ZHHZeroLocalCap : (by
  classical
  exact ∀ (c3 a3 : ℚ), 0 < c3 → 0 < a3 →
    let b3 : ℚ := (c3 * a3 * a3 + 2 * a3 - 1) / (2 * a3 * (1 + c3))
    1 / 2 < b3 →
    (∀ (W : Type) [Fintype W] [Nonempty W] (B : W → W → Prop),
      let WalkW : (W → W → Prop) → ℕ → W → W → Prop := fun R m u v =>
        ∃ f : ℕ → W, f 0 = u ∧ f m = v ∧ ∀ i < m, R (f i) (f (i + 1))
      let CycleW : (W → W → Prop) → ℕ → Prop := fun R m =>
        ∃ f : Fin m → W, Function.Injective f ∧
          ∀ i, R (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
      let ArcsW : Finset (W × W) := Finset.univ.filter (fun p : W × W => B p.1 p.2)
      let NonEdgesW : ℕ :=
        (Finset.univ.filter (fun p : W × W => p.1 ≠ p.2 ∧ ¬ B p.1 p.2 ∧ ¬ B p.2 p.1)).card
      (∀ i, ¬ B i i) → ¬ CycleW B 2 → ¬ CycleW B 3 →
        ∃ F : Finset (W × W), F ⊆ ArcsW ∧
          (∀ v m, 0 < m → ¬ WalkW (fun u w => B u w ∧ (u, w) ∉ F) m v v) ∧
          2 * (F.card : ℚ) ≤ c3 * (NonEdgesW : ℚ)) →
    ∀ (V : Type) [Fintype V] [Nonempty V],
      let Rel : Type := V → V → Prop
      let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
      let Rev : Rel → Rel := fun A v w => A w v
      let Cycle : Rel → ℕ → Prop := fun A m =>
        ∃ f : Fin m → V, Function.Injective f ∧
          ∀ i, A (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
      let Arcs : Rel → Finset (V × V) := fun A => Finset.univ.filter (fun p : V × V => A p.1 p.2)
      let NonAdj : Rel → V → V → Prop := fun A u v => u ≠ v ∧ ¬ A u v ∧ ¬ A v u
      let Fv : Rel → V → ℕ := fun A v =>
        ((Out A v ×ˢ Out A v).filter (fun p => NonAdj A p.1 p.2)).card
      let Fe : Rel → V → V → ℕ := fun A u v =>
        (((Out A u ∩ Out A v) ×ˢ (Out A u ∩ Out A v)).filter (fun p => NonAdj A p.1 p.2)).card
      ∀ A r, 0 < r → (∀ i, ¬ A i i) → (∀ i, (Out A i).card = r) →
        ¬ Cycle A 2 → ¬ Cycle A 3 →
        (∀ v, ((Out (Rev A) v).card : ℚ) ≤ a3 * (r : ℚ)) →
        (∑ p ∈ Arcs A, (Fe A p.1 p.2 : ℚ)) ≤ b3 * (r : ℚ) * (∑ v : V, (Fv A v : ℚ))) := by
  classical
  intro c a hc ha
  dsimp only
  intro hb hyp V inst ne
  intro A r hr nl od n2 n3 hd
  let b := (c*a*a+2*a-1)/(2*a*(1+c))
  let N := fun v => univ.filter (A v)
  let K := fun p : V × V => univ.filter (fun v => A v p.1 ∧ A v p.2)
  let D := fun S : Finset V => (S ×ˢ S).filter
    (fun p => p.1 ≠ p.2 ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1)
  let E := fun p : V × V => D (N p.1 ∩ N p.2)
  have hs : ∀ S, D S ⊆ gaps A := fun S p h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
  have eq1 : (∑ e ∈ arcs A, ((E e).card : ℚ)) =
      ∑ p ∈ gaps A, ((inside A (K p)).card : ℚ) := by
    apply census _ _ _ _ (fun _ _ => hs _) (fun _ _ => filter_subset _ _)
    intro e he p hp
    have h := (mem_filter.mp hp).2
    simp only [D,N,K,mem_filter,mem_univ,true_and,mem_product,mem_inter,he]
    exact ⟨fun q => ⟨⟨q.1.1.1,q.1.2.1⟩,⟨q.1.1.2,q.1.2.2⟩⟩,
      fun q => ⟨⟨⟨q.1.1,q.2.1⟩,⟨q.1.2,q.2.2⟩⟩,h⟩⟩
  have eq2 : (∑ v : V, ((D (N v)).card : ℚ)) = ∑ p ∈ gaps A, ((K p).card : ℚ) := by
    apply census _ _ _ _ (fun _ _ => hs _) (fun _ _ => subset_univ _)
    intro v _ p hp
    have h := (mem_filter.mp hp).2
    simp only [D,N,K,mem_filter,mem_univ,true_and,mem_product]
    exact ⟨And.left,fun q => ⟨q,h⟩⟩
  change (∑ e ∈ arcs A, ((E e).card : ℚ)) ≤ b*r*(∑ v : V, ((D (N v)).card : ℚ))
  rw [eq1,eq2,mul_sum]
  apply sum_le_sum
  intro p _
  apply localCap hc ha rfl hb hyp nl n2 n3 (fun v => (od v).le)
  refine le_trans ?_ (hd p.1)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro v hv
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2.1⟩

/- A rational form of the feedback and local counting argument in Hamburger,
   Haxell and Kostochka, On Directed Triangles in Digraphs. -/
namespace ZHH
open ZeroHHKcap Finset
open scoped Classical

variable {V : Type} [Fintype V] {r : ℕ} {A : V → V → Prop} {c α : ℚ}

noncomputable def N (A : V → V → Prop) (x : V) := univ.filter (A x)
noncomputable def B (A : V → V → Prop) (y : V) := univ.filter (fun x => A x y)
noncomputable def D (A : V → V → Prop) (S : Finset V) :=
  (S ×ˢ S).filter (fun p => p.1 ≠ p.2 ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1)

lemma mn {x y : V} : y ∈ N A x ↔ A x y := by simp [N]
lemma mb {x y : V} : x ∈ B A y ↔ A x y := by simp [B]

structure Clean (A : V → V → Prop) : Prop where
  nl : ∀ x, ¬ A x x
  n2 : ¬ Cyc A 2
  n3 : ¬ Cyc A 3

omit [Fintype V] in
lemma Clean.two (h : Clean A) {x y : V} (xy : A x y) (yx : A y x) : False := by
  have ne : x ≠ y := by rintro rfl; exact h.nl _ xy
  apply h.n2
  refine ⟨fun i => if i.val=0 then x else y,?_,?_⟩
  · intro i j e
    apply Fin.ext
    dsimp only at e
    split at e <;> split at e
    · omega
    · exact (ne e).elim
    · exact (ne e.symm).elim
    · omega
  intro i
  rcases show i=0 ∨ i=1 by omega with rfl|rfl
  · exact xy
  · exact yx

omit [Fintype V] in
lemma Clean.three (h : Clean A) {x y z : V} (xy : A x y) (yz : A y z) (zx : A z x) : False := by
  have a : x ≠ y := by rintro rfl;exact h.nl _ xy
  have b : y ≠ z := by rintro rfl;exact h.nl _ yz
  have d : z ≠ x := by rintro rfl;exact h.nl _ zx
  apply h.n3
  refine ⟨fun i => if i.val=0 then x else if i.val=1 then y else z,?_,?_⟩
  · intro i j e
    apply Fin.ext
    dsimp only at e
    split_ifs at e <;> first | omega | contradiction | exact (a e.symm).elim |
       exact (b e.symm).elim | exact (d e.symm).elim
  intro i
  rcases show i=0 ∨ i=1 ∨ i=2 by omega with rfl|rfl|rfl
  · exact xy
  · exact yz
  · exact zx

omit [Fintype V] in
lemma Clean.restrict (h : Clean A) (S : Finset V) : Clean (fun x y : S => A x y) :=
  ⟨fun x => h.nl x,fun t => h.n2 (mapCycle t),fun t => h.n3 (mapCycle t)⟩

lemma sink (ac : Free A) (S : Finset V) (ne : S.Nonempty) :
    ∃ v ∈ S, ∀ w ∈ S, ¬ A v w := by
  by_contra! bad
  have h : ∀ v : S, ∃ w : S, A v w := by
    intro v
    obtain ⟨w,m,b⟩ := bad v v.property
    exact ⟨⟨w,m⟩,b⟩
  let g := fun v : S => (h v).choose
  obtain ⟨u,mu⟩ := ne
  let f : ℕ → S := Nat.rec ⟨u,mu⟩ (fun _ x => g x)
  have step : ∀ i : ℕ, A (f i).val (f (i+1)).val := by
    intro i
    change A (f i).val (g (f i)).val
    exact (h (f i)).choose_spec
  obtain ⟨x,y,n,e⟩ := Finite.exists_ne_map_eq_of_infinite f
  obtain ⟨i,j,ij,eq⟩ : ∃ i j : ℕ, i < j ∧ f i = f j := by
    rcases n.lt_or_gt with a|a
    · exact ⟨_,_,a,e⟩
    · exact ⟨_,_,a,e.symm⟩
  apply ac (f i).val (j-i) (by omega)
  refine ⟨fun t => (f (i+t)).val,by simp,?_,?_⟩
  · simp [show i+(j-i)=j by omega,eq]
  intro t ht
  change A (f (i+t)).val (f (i+(t+1))).val
  rw [← Nat.add_assoc]
  exact step _

lemma feedback {F : Finset (V × V)} (nl : ∀ x, ¬ A x x) (ac : Free (remRel A F))
    (k : ℕ) (S : Finset V) (ne : S.Nonempty)
    (mi : ∀ x ∈ S, k ≤ (N A x ∩ S).card) :
    k * k ≤ 2*(F.filter (fun p => p.1 ∈ S)).card := by
  induction k generalizing S with
  | zero => simp
  | succ k ih =>
    obtain ⟨x,xm,w⟩ := sink ac S ne
    let U := S.erase x
    have su : N A x ∩ S ⊆ U := by
      intro y hy
      obtain ⟨ym,ys⟩ := mem_inter.mp hy
      exact mem_erase.mpr ⟨by rintro rfl; exact nl _ (mn.mp ym),ys⟩
    have lu := mi x xm
    have neu := (card_pos.mp (show 0 < (N A x ∩ S).card by omega)).mono su
    have mu : ∀ y ∈ U, k ≤ (N A y ∩ U).card := by
      intro y hy
      have l := mi y (mem_erase.mp hy).2
      have sub : N A y ∩ S ⊆ insert x (N A y ∩ U) := by
        intro z hz
        rcases eq_or_ne z x with rfl|n
        · exact mem_insert_self _ _
        obtain ⟨e,t⟩ := mem_inter.mp hz
        exact mem_insert_of_mem (mem_inter.mpr ⟨e,mem_erase.mpr ⟨n,t⟩⟩)
      have := (card_le_card sub).trans (card_insert_le _ _)
      omega
    have last := ih U neu mu
    let T := F.filter (fun p => p.1 ∈ U)
    let L := (N A x ∩ S).image (fun y => (x,y))
    have dis : Disjoint T L := by
      apply disjoint_left.mpr
      intro p hp lp
      obtain ⟨y,_,rfl⟩ := mem_image.mp lp
      exact (mem_erase.mp (mem_filter.mp hp).2).1 rfl
    have sub : T ∪ L ⊆ F.filter (fun p => p.1 ∈ S) := by
      intro p hp
      rcases mem_union.mp hp with t|t
      · obtain ⟨u,v⟩ := mem_filter.mp t
        exact mem_filter.mpr ⟨u,(mem_erase.mp v).2⟩
      obtain ⟨y,hy,rfl⟩ := mem_image.mp t
      obtain ⟨e,v⟩ := mem_inter.mp hy
      exact mem_filter.mpr ⟨by by_contra b;exact w y v ⟨mn.mp e,b⟩,xm⟩
    have f := card_le_card sub
    rw [card_union_of_disjoint dis,show L.card=(N A x ∩ S).card from
      card_image_of_injective _ (by intro i j e;exact (Prod.mk.inj e).2)] at f
    change k*k ≤ 2*T.card at last
    rw [Nat.succ_mul,Nat.mul_succ]
    omega

lemma subdeg {S : Finset V} (x : S) :
    (N A x ∩ S).card ≤ (N (fun u v : S => A u v) x).card := by
  have sub : N A x ∩ S ⊆ (N (fun u v : S => A u v) x).image (fun u => u.val) := by
    intro y hy
    obtain ⟨e,m⟩ := mem_inter.mp hy
    exact mem_image.mpr ⟨⟨y,m⟩,mn.mpr (mn.mp e),rfl⟩
  exact (card_le_card sub).trans card_image_le

lemma fbAll [Nonempty V] {F : Finset (V × V)} (nl : ∀ x, ¬ A x x) (ac : Free (remRel A F))
    (k : ℕ) (mi : ∀ x, k ≤ (N A x).card) : k*k ≤ 2*F.card := by
  have l := feedback (A:=A) (F:=F) nl ac k univ univ_nonempty (by
    intro x _
    rw [inter_univ]
    exact mi x)
  simpa only [mem_univ,filter_true] using l

lemma gapNe {p : V × V} (h : p ∈ gaps A) : p.1 ≠ p.2 ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1 :=
  (mem_filter.mp h).2

lemma sqBound (hyp : Hyp c) (hc : 0 < c) (h : Clean A) (S : Finset V) (ne : S.Nonempty)
    (k : ℕ) (mi : ∀ x ∈ S, k ≤ (N A x ∩ S).card) :
    (k:ℚ)*k ≤ c*(D A S).card := by
  let G := fun x y : S => A x y
  have : Nonempty S := ⟨⟨ne.choose,ne.choose_spec⟩⟩
  have h' := h.restrict S
  obtain ⟨F,_,ac,cf⟩ := hyp S G h'.nl h'.n2 h'.n3
  have l := fbAll (A:=G) (F:=F) h'.nl ac k (fun x => (mi _ x.property).trans (subdeg (A:=A) x))
  have gap : (gaps G).card ≤ (D A S).card := by
    apply card_le_card_of_injOn (fun p : S × S => (p.1.val,p.2.val))
    · intro p hp
      obtain ⟨n,a,b⟩ := gapNe hp
      exact mem_filter.mpr ⟨mem_product.mpr ⟨p.1.property,p.2.property⟩,
        fun e => n (Subtype.ext e),a,b⟩
    intro p _ q _ eq
    exact Prod.ext (Subtype.ext (Prod.mk.inj eq).1) (Subtype.ext (Prod.mk.inj eq).2)
  exact le_trans (by exact_mod_cast l) (cf.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast gap) hc.le))

end ZHH

namespace ZHH
open ZeroHHKcap Finset
open scoped Classical

variable {V : Type} [Fintype V] {r : ℕ} {A : V → V → Prop} {c α : ℚ}

def Sparse (A : V → V → Prop) (α : ℚ) :=
  ∀ S : Finset V, S.Nonempty → S.card < Fintype.card V →
    ∃ w ∈ S, ((N A w ∩ S).card : ℚ) < α*S.card ∧
      ∀ z ∈ S, (N A w ∩ S).card ≤ (N A z ∩ S).card

lemma proper (h : Clean A) (x : V) : (N A x).card < Fintype.card V := by
  apply card_lt_univ_of_notMem (x:=x)
  exact fun t => h.nl _ (mn.mp t)

lemma inBound (h : Clean A) (sp : Sparse A α) (od : ∀ x, (N A x).card = r)
    (hr : 0 < r) (ha : 0 < α) (den : α*Fintype.card V ≤ (r:ℚ)) (x : V) :
    ((B A x).card : ℚ) ≤ ((1-α)*(1-α)/α)*r := by
  obtain ⟨y,ym,lt,_⟩ := sp (N A x) (card_pos.mp (by rwa [od])) (proper h x)
  have xy := mn.mp ym
  have dis : Disjoint (N A y ∪ N A x) (B A x) := by
    apply disjoint_left.mpr
    intro z hz b
    rcases mem_union.mp hz with e|e
    · exact h.three xy (mn.mp e) (mb.mp b)
    exact h.two (mn.mp e) (mb.mp b)
  have le := card_le_univ ((N A y ∪ N A x) ∪ B A x)
  rw [card_union_of_disjoint dis] at le
  have q := card_union_add_card_inter (N A y) (N A x)
  rw [od,od] at q
  rw [od] at lt
  have z : r+r+(B A x).card ≤ Fintype.card V + (N A y ∩ N A x).card := by omega
  have u : (r:ℚ)+r+(B A x).card ≤ Fintype.card V + ((N A y ∩ N A x).card:ℚ) := by
    exact_mod_cast z
  rw [div_mul_eq_mul_div,le_div_iff₀ ha]
  linarith only [den, mul_le_mul_of_nonneg_left (u.trans (add_le_add_right lt.le _)) ha.le]

noncomputable def O (A : V → V → Prop) (p : V × V) := N A p.1 ∩ N A p.2
noncomputable def I (A : V → V → Prop) (p : V × V) := B A p.1 ∩ B A p.2

lemma edgeCount (h : Clean A) (sp : Sparse A α) (od : ∀ x, (N A x).card = r)
    (hyp : Hyp c) (hc : 0 < c) (p : V × V) (hp : p ∈ arcs A) :
    ∃ d : ℚ, d ≤ α*(O A p).card ∧ d*d ≤ c*(D A (O A p)).card ∧
      (r:ℚ)+(B A p.1).card+(B A p.2).card+(O A p).card <
      (Fintype.card V : ℚ)+(I A p).card+d := by
  obtain ⟨x,y⟩ := p
  let S := N A x ∩ N A y
  let U := B A x ∪ B A y
  have xy : A x y := (mem_filter.mp hp).2
  have dy : y ∉ N A y := fun a => h.nl _ (mn.mp a)
  have by' : y ∉ U := by
    intro a
    rcases mem_union.mp a with t|t
    · exact h.two xy (mb.mp t)
    exact h.nl _ (mb.mp t)
  have db : Disjoint (N A y) U := by
    apply disjoint_left.mpr
    intro z zy zb
    rcases mem_union.mp zb with t|t
    · exact h.three xy (mn.mp zy) (mb.mp t)
    exact h.two (mn.mp zy) (mb.mp t)
  have mix : U.card + (B A x ∩ B A y).card = (B A x).card + (B A y).card :=
    card_union_add_card_inter _ _
  have count : ∀ W : Finset V, y ∉ W → Disjoint W U →
      (N A y ∪ W).card + U.card + 1 ≤ Fintype.card V := by
    intro W yw wb
    have t := card_le_univ (insert y ((N A y ∪ W) ∪ U))
    have no : y ∉ (N A y ∪ W) ∪ U := by simp [dy,yw,by']
    rw [card_insert_of_notMem no,card_union_of_disjoint (disjoint_union_left.mpr ⟨db,wb⟩)] at t
    exact t
  by_cases ne : S.Nonempty
  · have sm : S.card < Fintype.card V := lt_of_le_of_lt (card_le_card inter_subset_left) (proper h x)
    obtain ⟨w,wm,lt,mi⟩ := sp S ne sm
    have sq := sqBound hyp hc h S ne _ mi
    refine ⟨_,lt.le,sq,?_⟩
    obtain ⟨xw,yw⟩ := mem_inter.mp wm
    have wb : Disjoint (N A w) U := by
      apply disjoint_left.mpr
      intro z zw zb
      rcases mem_union.mp zb with t|t
      · exact h.three (mn.mp xw) (mn.mp zw) (mb.mp t)
      exact h.three (mn.mp yw) (mn.mp zw) (mb.mp t)
    have yn : y ∉ N A w := fun a => h.two (mn.mp yw) (mn.mp a)
    have b := count _ yn wb
    have sub : N A w ∪ S ⊆ N A y ∪ N A w := union_subset subset_union_right
      (inter_subset_right.trans subset_union_left)
    have l := card_le_card sub
    have g := card_union_add_card_inter (N A w) S
    rw [od] at g
    have q : r+(B A x).card+(B A y).card+S.card <
        Fintype.card V + (B A x ∩ B A y).card + (N A w ∩ S).card := by omega
    exact_mod_cast q
  have b := count _ dy db
  rw [union_idempotent,od] at b
  have e : S.card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp ne)
  refine ⟨0,?_,?_,?_⟩
  · change (0:ℚ) ≤ α*S.card
    simp [e]
  · rw [zero_mul];positivity
  rw [add_zero]
  have q : r+(B A x).card+(B A y).card+S.card < Fintype.card V + (B A x ∩ B A y).card := by omega
  exact_mod_cast q

end ZHH

namespace ZHH
open ZeroHHKcap Finset
open scoped Classical

variable {V : Type} [Fintype V] {r : ℕ} {A : V → V → Prop} {c α : ℚ}

lemma outSum (A : V → V → Prop) (f : V × V → ℚ) :
    (∑ e ∈ arcs A, f e) = ∑ x, ∑ y ∈ N A x, f (x,y) := by
  simp only [arcs,N,sum_filter,← univ_product_univ,sum_product]

lemma inSum (A : V → V → Prop) (f : V × V → ℚ) :
    (∑ e ∈ arcs A, f e) = ∑ y, ∑ x ∈ B A y, f (x,y) := by
  simp only [arcs,B,sum_filter,← univ_product_univ,sum_product]
  rw [sum_comm]

lemma volume (od : ∀ x, (N A x).card = r) :
    ((arcs A).card:ℚ) = (Fintype.card V:ℚ)*r := by
  simpa only [sum_const,nsmul_eq_mul,mul_one,od,card_univ] using outSum A (fun _ => 1)

lemma moment (od : ∀ x, (N A x).card = r) :
    2*((arcs A).card:ℚ)*r ≤
      (∑ p ∈ arcs A, ((B A p.1).card:ℚ)) + ∑ p ∈ arcs A, ((B A p.2).card:ℚ) := by
  have eq : ((arcs A).card:ℚ) = ∑ x, ((B A x).card:ℚ) := by
    simpa only [sum_const,nsmul_eq_mul,mul_one] using inSum A (fun _ => 1)
  have sq := sum_le_sum (s:=(univ : Finset V)) (fun x _ =>
    show 2*(r:ℚ)*(B A x).card ≤ (r:ℚ)*r+(B A x).card*((B A x).card:ℚ) by
      nlinarith only [sq_nonneg ((r:ℚ)-(B A x).card)])
  rw [← mul_sum,← eq,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ] at sq
  rw [outSum A (fun p => ((B A p.1).card:ℚ)),inSum A (fun p => ((B A p.2).card:ℚ))]
  simp only [sum_const,nsmul_eq_mul,od]
  rw [← mul_sum,← eq,volume od]
  rw [volume od] at sq
  linarith only [sq]

lemma triangles (A : V → V → Prop) :
    (∑ p ∈ arcs A, ((O A p).card:ℚ)) = ∑ p ∈ arcs A, ((I A p).card:ℚ) := by
  rw [inSum A (fun p => ((O A p).card:ℚ)), outSum A (fun p => ((I A p).card:ℚ))]
  apply sum_congr rfl
  intro y _
  refine census (B A y) (N A y) (fun x => N A x ∩ N A y)
    (fun z => B A y ∩ B A z) (fun _ _ => inter_subset_right)
    (fun _ _ => inter_subset_left) ?_
  intro x hx z hz
  rw [mem_inter,mem_inter,and_iff_left hz,and_iff_right hx,mn,mb]

lemma localTriangles (A : V → V → Prop) :
    (∑ p ∈ arcs A, ((I A p).card:ℚ)) = ∑ x, ((inside A (N A x)).card:ℚ) := by
  apply census _ _ _ _ (fun _ _ => subset_univ _) (fun _ _ => filter_subset _ _)
  intro p hp x _
  simp only [I,mem_filter,hp,mem_inter,true_and,mb,mn]

lemma twin (h : Clean A) (od : ∀ x, (N A x).card = r) :
    2*(∑ p ∈ arcs A, ((O A p).card:ℚ)) + ∑ x, ((D A (N A x)).card:ℚ) ≤
      ((arcs A).card:ℚ)*r := by
  have t : ∀ S : Finset V, 2*((inside A S).card:ℚ)+(D A S).card ≤ (S.card:ℚ)*S.card := by
    intro S
    have e : D A S = (gaps A).filter (fun p => p.1 ∈ S ∧ p.2 ∈ S) := by
      ext p
      simp only [D,gaps,mem_filter,mem_product,mem_univ,true_and]
      exact and_comm
    rw [e]
    exact_mod_cast cap h.nl h.n2 S
  rw [triangles,localTriangles,mul_sum,← sum_add_distrib,volume od,mul_assoc]
  have q := sum_le_sum (s:=(univ : Finset V)) (fun x _ => t (N A x))
  simpa only [od,sum_const,nsmul_eq_mul,card_univ] using q

end ZHH

namespace ZHH
open ZeroHHKcap Finset
open scoped Classical

variable {V : Type} [Fintype V] {r : ℕ} {A : V → V → Prop} {c α : ℚ}

lemma poly {c b α s τ n m r d t u f : ℚ}
    (hc : 0 < c) (hb : 1/2 < b) (ha : 1/3 < α)
    (es : s = 3-1/α) (et : τ = (3*α-1)/(α*α))
    (test : 1/2 ≤ τ ∨ c*b*(1-2*τ) ≤ s*s)
    (hr : 0 < r) (hm : 0 < m) (hu : 0 ≤ u) (den : α*n ≤ r)
    (h1 : m*r+2*m*r < m*n+d) (h2 : d ≤ α*t)
    (h3 : 2*t+u ≤ m*r) (h4 : f ≤ b*r*u)
    (h5 : ∀ x : ℚ, 2*x*d ≤ c*f+m*(x*x)) : False := by
  have pa : 0 < α := by linarith
  have pb : 0 < b := by linarith
  have eq : s*α = 3*α-1 := by
    rw [es,sub_mul,div_mul_cancel₀ _ pa.ne']
  have eqt : α*τ = s := by
    apply mul_right_cancel₀ pa.ne'
    have ht := (eq_div_iff (by positivity : α*α ≠ 0)).mp et
    linarith only [ht,eq]
  have ps : 0 < s := pos_of_mul_pos_left (by linarith only [ha,eq] : 0 < s*α) pa.le
  have lo : s*m*r < d := by
    apply lt_of_mul_lt_mul_left _ pa.le
    linarith only [mul_lt_mul_of_pos_left h1 pa,
      mul_le_mul_of_nonneg_left den hm.le,congrArg (fun z => z*m*r) eq]
  have hi : τ*m*r < t := by
    apply lt_of_mul_lt_mul_left _ pa.le
    rw [← mul_assoc,← mul_assoc,eqt]
    exact lo.trans_le h2
  have ug : u < (1-2*τ)*m*r := by linarith only [hi,h3]
  rcases test with l|l
  · linarith only [hu,ug,mul_le_mul_of_nonneg_right l (mul_nonneg hm.le hr.le)]
  have top : c*f ≤ s*s*m*r*r := by
    linarith only [mul_le_mul_of_nonneg_left h4 hc.le,
      mul_le_mul_of_nonneg_left ug.le (show 0 ≤ c*b*r by positivity),
      mul_le_mul_of_nonneg_right l (show 0 ≤ m*r*r by positivity)]
  linarith only [top,h5 (s*r),mul_lt_mul_of_pos_left lo (show 0 < 2*s*r by positivity)]

set_option maxHeartbeats 300000 in
lemma engine [Nonempty V] (h : Clean A) (sp : Sparse A α) (od : ∀ x, (N A x).card = r)
    (hr : 0 < r) (den : α*Fintype.card V ≤ (r:ℚ))
    (hyp : Hyp c) (hc : 0 < c) (ha : 1/3 < α) (hu : α < 1/2)
    {a b : ℚ} (ea : a = (1-α)*(1-α)/α)
    (eb : b = (c*a*a+2*a-1)/(2*a*(1+c))) (hb : 1/2 < b)
    (test : 1/2 ≤ (3*α-1)/(α*α) ∨ c*b*(1-2*((3*α-1)/(α*α))) ≤ (3-1/α)*(3-1/α)) :
    False := by
  have pa : 0 < α := by linarith
  have a0 : 0 < a := by rw [ea];exact div_pos (mul_pos (by linarith) (by linarith)) pa
  let E := arcs A
  let m := (E.card:ℚ)
  let t := fun p => ((O A p).card : ℚ)
  let u := fun x => ((D A (N A x)).card : ℚ)
  let f := fun p => ((D A (O A p)).card : ℚ)
  let d := fun e : V × V => if hp : e ∈ E then (edgeCount h sp od hyp hc e hp).choose else (0:ℚ)
  have spec : ∀ e ∈ E, d e ≤ α*t e ∧ d e*d e ≤ c*f e ∧
      (r:ℚ)+(B A e.1).card+(B A e.2).card+t e < (Fintype.card V:ℚ)+(I A e).card+d e := by
    intro e he
    dsimp only [d]
    rw [dite_eq_left he]
    exact (edgeCount h sp od hyp hc e he).choose_spec
  have mpos : 0 < m := by
    change (0:ℚ) < (arcs A).card
    rw [volume od]
    have := Fintype.card_pos (α:=V)
    positivity
  have bound : (∑ p ∈ E, f p) ≤ b*r*∑ x, u x := by
    rw [eb]
    apply ZHHZeroLocalCap c a hc a0
      (by rw [← eb];exact hb) hyp V A r hr h.nl od h.n2 h.n3
    intro x
    rw [ea]
    exact inBound h sp od hr pa den x
  refine poly hc hb ha rfl rfl test (by exact_mod_cast hr : 0 < (r:ℚ))
    mpos (by apply sum_nonneg;intro x _;unfold u;exact Nat.cast_nonneg _ : (0:ℚ) ≤ ∑ x, u x) den (d:=∑ e ∈ E, d e)
    (t:=∑ e ∈ E, t e) ?_ ?_ (twin h od) bound ?_
  · have ne : E.Nonempty := card_pos.mp (by unfold m at mpos;exact_mod_cast mpos)
    have q := sum_lt_sum_of_nonempty ne (fun e he => (spec e he).2.2)
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul] at q
    have mo := moment od
    have tt := triangles A
    change (∑ p ∈ E, t p) = ∑ p ∈ E, ((I A p).card:ℚ) at tt
    rw [← tt] at q
    unfold m; unfold E at q ⊢
    linarith only [mo,q]
  · rw [mul_sum]; exact sum_le_sum (fun e he => (spec e he).1)
  intro x
  have qq := sum_le_sum (s:=E) (fun e he =>
    show 2*x*d e ≤ c*f e+x*x by
      nlinarith only [(spec e he).2.1,sq_nonneg (d e-x)])
  rw [← mul_sum,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at qq
  exact qq

end ZHH

namespace ZHH
open ZeroHHKcap Finset
open scoped Classical

variable {V : Type} [Fintype V] {r : ℕ} {A : V → V → Prop} {c α : ℚ}

lemma regularize (h : Clean A) (lo : ∀ x, r ≤ (N A x).card) :
    ∃ R : V → V → Prop, Clean R ∧ ∀ x, (N R x).card = r := by
  have ex := fun x => exists_subset_card_eq (lo x)
  let M := fun x => (ex x).choose
  let R := fun x y => y ∈ M x
  have e : ∀ x y, R x y → A x y := fun x _ hy => mn.mp ((ex x).choose_spec.1 hy)
  have incl : ∀ j, Cyc R j → Cyc A j := by
    rintro j ⟨f,hf,p⟩
    exact ⟨f,hf,fun i => e _ _ (p i)⟩
  refine ⟨R,⟨fun x t => h.nl _ (e x x t),fun t => h.n2 (incl _ t),fun t => h.n3 (incl _ t)⟩,?_⟩
  intro x
  have E : N R x = M x := by ext y; exact mn
  rw [E]
  exact (ex x).choose_spec.2

def NoBad (α : ℚ) (n : ℕ) := ∀ (W : Type) [Fintype W] [Nonempty W], Fintype.card W = n →
  ∀ (G : W → W → Prop) (k : ℕ), Clean G → 0 < k → (∀ x, k ≤ (N G x).card) →
    α * (Fintype.card W : ℚ) ≤ k → False

lemma exclude (hyp : Hyp c) (hc : 0 < c) (ha : 1/3 < α) (hu : α < 1/2)
    {a b : ℚ} (ea : a = (1-α)*(1-α)/α)
    (eb : b = (c*a*a+2*a-1)/(2*a*(1+c))) (hb : 1/2 < b)
    (test : 1/2 ≤ (3*α-1)/(α*α) ∨ c*b*(1-2*((3*α-1)/(α*α))) ≤ (3-1/α)*(3-1/α))
    (n : ℕ) : NoBad α n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W inst ne nw G r h hr lo den
    obtain ⟨R,clean,od⟩ := regularize h lo
    apply engine clean _ od hr den hyp hc ha hu ea eb hb test
    intro S sn lt
    obtain ⟨w,wm,mi⟩ := exists_min_image S (fun z => (N R z ∩ S).card) sn
    refine ⟨w,wm,?_,mi⟩
    let k := (N R w ∩ S).card
    by_contra! hd
    have : Nonempty S := ⟨⟨w,wm⟩⟩
    have pa : 0 < α := by linarith
    have pk : 0 < (k:ℚ) := lt_of_lt_of_le (mul_pos pa (by exact_mod_cast card_pos.mpr sn : (0:ℚ) < S.card)) hd
    apply ih S.card (lt.trans_eq nw) S (Fintype.card_coe S) _ k (clean.restrict S)
      (by exact_mod_cast pk) (fun z => (mi _ z.property).trans (subdeg (A:=R) z))
    rw [Fintype.card_coe]
    exact hd

end ZHH

open ZHH ZeroHHKcap

theorem Conjectures.CaccettaHaggkvist.ZeroSqrtFeedbackTriangleEngine : (by
  classical
  exact ∀ (c3 al : ℚ), 0 < c3 → 1 / 3 < al → al < 1 / 2 →
    let a3 : ℚ := (1 - al) * (1 - al) / al
    let b3 : ℚ := (c3 * a3 * a3 + 2 * a3 - 1) / (2 * a3 * (1 + c3))
    let tau0 : ℚ := (3 * al - 1) / (al * al)
    1 / 2 < b3 →
    (1 / 2 ≤ tau0 ∨ c3 * b3 * (1 - 2 * tau0) ≤ (3 - 1 / al) * (3 - 1 / al)) →
    (∀ (W : Type) [Fintype W] [Nonempty W] (B : W → W → Prop),
      let WalkW : (W → W → Prop) → ℕ → W → W → Prop := fun R m u v =>
        ∃ f : ℕ → W, f 0 = u ∧ f m = v ∧ ∀ i < m, R (f i) (f (i + 1))
      let CycleW : (W → W → Prop) → ℕ → Prop := fun R m =>
        ∃ f : Fin m → W, Function.Injective f ∧
          ∀ i, R (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
      let ArcsW : Finset (W × W) := Finset.univ.filter (fun p : W × W => B p.1 p.2)
      let NonEdgesW : ℕ :=
        (Finset.univ.filter (fun p : W × W => p.1 ≠ p.2 ∧ ¬ B p.1 p.2 ∧ ¬ B p.2 p.1)).card
      (∀ i, ¬ B i i) → ¬ CycleW B 2 → ¬ CycleW B 3 →
        ∃ F : Finset (W × W), F ⊆ ArcsW ∧
          (∀ v m, 0 < m → ¬ WalkW (fun u w => B u w ∧ (u, w) ∉ F) m v v) ∧
          2 * (F.card : ℚ) ≤ c3 * (NonEdgesW : ℚ)) →
    ∀ (V : Type) [Fintype V] [Nonempty V],
      let Rel : Type := V → V → Prop
      let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
      let Cycle : Rel → ℕ → Prop := fun A m =>
        ∃ f : Fin m → V, Function.Injective f ∧
          ∀ i, A (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
      let Prem : Rel → ℕ → Prop := fun A r =>
        0 < r ∧ (∀ i, ¬ A i i) ∧ ∀ i, r ≤ (Out A i).card
      ∀ A r, Prem A r → al * (Fintype.card V : ℚ) ≤ (r : ℚ) → Cycle A 2 ∨ Cycle A 3) := by
  classical
  intro c α hc ha hu
  dsimp only
  intro hb test hyp V inst ne A r hp den
  change Cyc A 2 ∨ Cyc A 3
  by_contra bad
  rw [not_or] at bad
  exact exclude (c:=c) (α:=α) hyp hc ha hu rfl rfl hb test (Fintype.card V) V rfl
    A r ⟨hp.2.1,bad.1,bad.2⟩ hp.1 hp.2.2 den
