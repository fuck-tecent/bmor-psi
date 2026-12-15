import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- The common-in-neighbourhood argument of Hamburger, Haxell and Kostochka.
   We bound arcs outside the feedback set by peeling sources up to a
   residual r-set. All non-edges used as summation indices are ordered. -/

namespace HHKcap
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

end HHKcap
open HHKcap Finset

theorem Conjectures.CaccettaHaggkvist.CommonInneighborMissingEdgeCap : (by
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
    simp only [E,D,N,K,inside,mem_filter,mem_univ,true_and,mem_product,mem_inter,he]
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

