import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

namespace HalfGirth
open Finset
open scoped Classical

variable {V U : Type} {S X : Finset V} {R : V → Finset V} {L k p q d i j : ℕ} {x y z : V}

def Walk (R : V → Finset V) (d : ℕ) (x y : V) : Prop :=
  ∃ f : ℕ → V, f 0 = x ∧ f d = y ∧ ∀ i < d, f (i+1) ∈ R (f i)

def Nice (S : Finset V) (R : V → Finset V) (L : ℕ) : Prop :=
  S.Nonempty ∧ (∀ x ∈ S, (R x).Nonempty) ∧ (∀ x ∈ S, R x ⊆ S) ∧
  ∀ x ∈ S, ∀ d, 0 < d → d ≤ L → ¬ Walk R d x x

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

/- Only walks of positive length count. This removes the center
   and makes every ball a proper induced subgraph. -/
def Reach (R : V → Finset V) (i : ℕ) (x y : V) :=
  ∃ d, 0 < d ∧ d ≤ i ∧ Walk R d x y

noncomputable def ball (S : Finset V) (R : V → Finset V) (x : V) (i : ℕ) :=
  S.filter (Reach R i x)

lemma up (S : Finset V) (R : V → Finset V) (x : V) (h : i ≤ j) :
    ball S R x i ⊆ ball S R x j := by
  intro y hy
  obtain ⟨a,d,b,c,w⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨a,d,b,c.trans h,w⟩

lemma count (h : Nice S R (2*k)) :
    ∃ x ∈ S, 2 * (ball S R x k).card ≤ S.card := by
  let rev := fun x => S.filter (fun y => Reach R k y x)
  have localBound : ∀ x ∈ S, (ball S R x k).card + (rev x).card ≤ S.card := by
    intro x hx
    have sep : Disjoint (ball S R x k) (rev x) := by
      apply disjoint_left.mpr
      intro y a b
      obtain ⟨_,m,hm,ml,p⟩ := mem_filter.mp a
      obtain ⟨_,n,hn,nl,q⟩ := mem_filter.mp b
      exact h.2.2.2 x hx (m+n) (by omega) (by omega) (p.join q)
    rw [← card_union_of_disjoint sep]
    exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  have eq : ∑ x ∈ S, (rev x).card = ∑ x ∈ S, (ball S R x k).card := by
    simp only [rev, ball, card_filter]
    rw [sum_comm]
  have tot := sum_le_sum localBound
  rw [sum_add_distrib,eq] at tot
  by_contra no
  have bad : ∀ x ∈ S, S.card < (ball S R x k).card + (ball S R x k).card := by
    intro x hx
    by_contra le
    exact no ⟨x,hx,by omega⟩
  have contra := sum_lt_sum_of_nonempty h.1 bad
  rw [sum_add_distrib] at contra
  exact not_lt_of_ge tot contra

variable {r : ℕ}

lemma spread (hk : 0 < k) (h : Nice S R (2*k)) (hx : x ∈ S)
    (hr : ∀ y ∈ S, r ≤ (R y).card)
    (ih : ∀ (X : Finset V) (T : V → Finset V) (a : ℕ), X ⊂ S →
      Nice X T (2*k) → (∀ y ∈ X, a ≤ (T y).card) → (k+1)*a ≤ X.card)
    (hi : i < k) :
    (k+1)*r ≤ (ball S R x i).card +
      (k+1) * (ball S R x (i+1) \ ball S R x i).card := by
  let B := ball S R x i
  let C := ball S R x (i+1)
  let t := (C \ B).card
  change (k+1)*r ≤ B.card + (k+1)*t
  by_cases ok : r ≤ t
  · exact (Nat.mul_le_mul_left (k+1) ok).trans (Nat.le_add_left _ _)
  have ne : B.Nonempty := by
    by_contra no
    have sub : R x ⊆ C \ B := by
      intro y hy
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨h.2.2.1 x hx hy,1,by omega,by omega,edge hy⟩,
        fun a => no ⟨y,a⟩⟩
    exact ok ((hr _ hx).trans (card_le_card sub))
  have sb : B ⊆ S := filter_subset _ _
  have lt : B ⊂ S := by
    refine ⟨sb,fun sub => ?_⟩
    obtain ⟨_,d,hd,dl,w⟩ := mem_filter.mp (sub hx)
    exact h.2.2.2 x hx d hd (by omega) w
  have deg : ∀ y ∈ B, r - t ≤ (R y ∩ B).card := by
    intro y hy
    have sub : R y \ B ⊆ C \ B := by
      intro z hz
      obtain ⟨a,b⟩ := mem_sdiff.mp hz
      obtain ⟨sy,d,hd,dl,w⟩ := mem_filter.mp hy
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨h.2.2.1 y sy a,d+1,by omega,by omega,
        w.join (edge a)⟩,b⟩
    have u : (R y \ B).card ≤ t := card_le_card sub
    have v := card_sdiff_add_card_inter (R y) B
    have z := hr y (sb hy)
    omega
  have nh := h.subset sb ne (fun y hy => card_pos.mp ((Nat.sub_pos_of_lt
    (Nat.lt_of_not_ge ok)).trans_le (deg y hy)))
  have b := ih B _ (r-t) lt nh deg
  calc
    _ = (k+1)*(r-t) + (k+1)*t := by rw [← Nat.mul_add,Nat.sub_add_cancel (by omega)]
    _ ≤ _ := Nat.add_le_add_right b _

lemma density (hk : 0 < k) (h : Nice S R (2*k)) (hr : ∀ y ∈ S, r ≤ (R y).card) :
    (k+1)*r ≤ S.card := by
  induction S using Finset.strongInductionOn generalizing R r with
  | _ S ih =>
    obtain ⟨x,hx,small⟩ := count h
    have recB : ∀ i < k, (k+1)*r + k * (ball S R x i).card ≤
        (ball S R x k).card + k * (ball S R x (i+1)).card := by
      intro i hi
      have a := spread hk h hx hr (fun X T a lt nh hd =>
        ih X lt nh hd) hi
      have eq := card_sdiff_add_card_eq_card (up S R x (show i ≤ i+1 by omega))
      have u := card_le_card (up S R x (show i+1 ≤ k by omega))
      rw [Nat.succ_mul k (ball S R x (i+1) \ ball S R x i).card] at a
      rw [← eq, Nat.mul_add]
      omega
    have bound : ∀ j ≤ k, j*((k+1)*r) ≤ j*(ball S R x k).card + k*(ball S R x j).card := by
      intro j hj
      induction j with
      | zero => simp
      | succ i prev =>
        have a := recB i hj
        have b := prev (by omega)
        rw [Nat.succ_mul i,Nat.succ_mul i]
        omega
    have u := bound k le_rfl
    rw [← Nat.mul_add] at u
    have w := Nat.le_of_mul_le_mul_left u hk
    omega

end HalfGirth

open HalfGirth Finset

theorem Conjectures.CaccettaHaggkvist.ChvatalSzemerediGlobalGirth : (by
  classical
  exact ∀ (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
    let Cycle : Rel → ℕ → Prop := fun A m =>
      ∃ f : Fin m → V, Function.Injective f ∧
        ∀ i, A (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
    let Prem : Rel → ℕ → Prop := fun A r =>
      0 < r ∧ (∀ i, ¬ A i i) ∧ ∀ i, r ≤ (Out A i).card
    ∀ A r, Prem A r → ∃ m, 2 ≤ m ∧ m ≤ 2 * Fintype.card V / r ∧ Cycle A m) := by
  classical
  intro V inst ne
  dsimp only
  intro A r prem
  obtain ⟨hr,nl,deg⟩ := prem
  let R := fun v => univ.filter (A v)
  let S := (univ : Finset V)
  let k := Fintype.card V / r
  have d : ∀ x ∈ S, r ≤ (R x).card := fun x _ => deg x
  have rk : r ≤ Fintype.card V := (deg (Classical.arbitrary V)).trans (card_le_univ _)
  have hk : 0 < k := Nat.div_pos rk hr
  have short : ∃ l, 0 < l ∧ l ≤ 2*k ∧ ∃ x, Walk R l x x := by
    by_contra no
    have good : Nice S R (2*k) := by
      refine ⟨univ_nonempty,fun x hx => card_pos.mp (hr.trans_le (d x hx)),
        fun _ _ => subset_univ _,?_⟩
      exact fun x _ l hl hu w => no ⟨l,hl,hu,x,w⟩
    have count := density hk good d
    have le : k+1 ≤ Fintype.card V / r :=
      (Nat.le_div_iff_mul_le hr).mpr (count.trans_eq card_univ)
    exact (Nat.not_succ_le_self k) le
  obtain ⟨m,hm,ml,f,hf,hw⟩ := shorten R short (fun x hx => nl x (mem_filter.mp hx).2)
  have lim : 2*k ≤ 2 * Fintype.card V / r := by
    rw [Nat.le_div_iff_mul_le hr,Nat.mul_assoc]
    exact Nat.mul_le_mul_left 2 (Nat.div_mul_le_self _ _)
  exact ⟨m,hm,ml.trans lim,f,hf,fun i => (mem_filter.mp (hw i)).2⟩
