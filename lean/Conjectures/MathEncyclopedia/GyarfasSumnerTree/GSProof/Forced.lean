import Conjectures.MathEncyclopedia.GyarfasSumnerTree.GSProof.Reject
import Conjectures.MathEncyclopedia.GyarfasSumnerTree.GSProof.Tricolor

-- Adapted from RaphaelSteiner21/gyarfas-sumner at 403d60e417e1c7c0c7c25b18bb2e7962ab4c2104.
-- Proof authors: Jedrzej Hodor, Freddie Illingworth, Piotr Micek and Raphael Steiner.
-- SPDX-License-Identifier: Apache-2.0
-- Changes: module paths and headers, comment normalization and policy compatibility.

namespace GS.Batch
open SimpleGraph Limit

variable {c : Ctx} {m h : ℕ} {A : ℕ → Rows c} {b : ℕ → ℕ} {X Y Z : Rows c}

 

structure Chain (c : Ctx) (m h : ℕ) (A : ℕ → Rows c) (Y : Rows c) where
  i : ℕ → ℕ
  P : ℕ → List ℕ
  out : ∀ l, h < l → i l = 0 ∧ P l = []
  mono : ∀ l, l < h → i l < i (l+1)
  fit : ∀ l, l ≤ h → Fits (i l :: P l) m
  path : ∀ n, ∀ x ∈ Y n, ∀ l r, l < r → r ≤ h →
    (c.R n (eval c A n (i r :: P r) x) (eval c A n (i l :: P l) x) ↔ r = l+1)

namespace Chain
variable (p : Chain c m h A Y)

instance finite : Finite (Chain c m h A Y) := by
  let q := fun (p : Chain c m h A Y) (l : Fin (h+1)) =>
    (⟨p.i l :: p.P l,p.fit l (Nat.le_of_lt_succ l.isLt)⟩ : Word m)
  apply Finite.of_injective q
  intro p r e
  have same (l : ℕ) : p.i l = r.i l ∧ p.P l = r.P l := by
    by_cases le : l ≤ h
    · exact List.cons.inj (congrArg Subtype.val (congrFun e ⟨l,Nat.lt_succ_of_le le⟩))
    · rw [(p.out l (by omega)).1,(r.out l (by omega)).1,(p.out l (by omega)).2,
        (r.out l (by omega)).2]
      exact ⟨rfl,rfl⟩
  have ii : p.i = r.i := funext fun l => (same l).1
  have pp : p.P = r.P := funext fun l => (same l).2
  cases p
  cases r
  congr

theorem lt {i j} (ij : i < j) (jh : j ≤ h) : p.i i < p.i j := by
  induction j,ij using Nat.le_induction with
  | base => exact p.mono _ jh
  | succ j _ ih => exact (ih (by omega)).trans (p.mono j jh)

theorem small {i} (ih : i ≤ h) : p.i i < m := (p.fit i ih).2 _ List.mem_cons_self

noncomputable abbrev val (n l : ℕ) (x : (c.g n).V) := eval c A n (p.i l :: p.P l) x
def S (n l : ℕ) := A (p.i l) n
def R (n : ℕ) (u v : (c.g n).V) :=
  ∃ l, l < h ∧ ∃ x ∈ Y n, u = p.val n l x ∧ v = p.val n (l+1) x

variable (valid : Valid c m A b Y) (uniq : Unique c m A Y)
include valid

theorem mem (n : ℕ) (x : (c.g n).V) (hx : x ∈ Y n) (l : ℕ) (hl : l ≤ h) :
    p.val n l x ∈ p.S n l := (lands valid (p.fit _ hl) hx).1

theorem apart (n i j : ℕ) (ij : i < j) (jh : j ≤ h) :
    Disjoint (p.S n i) (p.S n j) := by
  refine Set.disjoint_left.mpr fun x hx hy => ?_
  exact (valid _ (p.small (ij.le.trans jh)) n x
    (Or.inr ⟨p.i j,p.lt ij jh,p.small jh,hy⟩)).1 hx

theorem same (n i j : ℕ) (ih : i ≤ h) (jh : j ≤ h) (x : (c.g n).V)
    (hx : x ∈ p.S n i) (hy : x ∈ p.S n j) : i = j := by
  rcases lt_trichotomy i j with lt|eq|gt
  · exact (Set.disjoint_left.mp (p.apart valid n _ _ lt jh) hx hy).elim
  · exact eq
  · exact (Set.disjoint_left.mp (p.apart valid n _ _ gt ih) hy hx).elim

include uniq

theorem parent (n : ℕ) (u v z : (c.g n).V) (uz : p.R n u z) (vz : p.R n v z) : u = v := by
  obtain ⟨l,hl,x,hx,rfl,rfl⟩ := uz
  obtain ⟨r,hr,y,hy,rfl,eq⟩ := vz
  have le := p.mem valid n x hx (l+1) hl
  have re := p.mem valid n y hy (r+1) hr
  have el := p.same valid n _ _ hl hr _ le (eq.symm ▸ re)
  obtain rfl := Nat.succ.inj el
  exact uniq _ _ _ _ (p.mono _ hl) (p.fit _ hl.le) (p.fit _ hl) n x hx y hy
    ((p.path n x hx _ _ (Nat.lt_succ_self _) hl).mpr rfl)
    ((p.path n y hy _ _ (Nat.lt_succ_self _) hl).mpr rfl) eq

 

theorem forest (n : ℕ) :
    Forest (p.R n) (c.R n) (p.S n) ((Finset.range m).sup b) h := by
  have next (l : ℕ) (hl : l < h) (u : (c.g n).V) (hu : u ∈ p.S n l) (v : (c.g n).V)
      (e : p.R n u v) : v ∈ p.S n (l+1) := by
    obtain ⟨j,hj,x,hx,rfl,rfl⟩ := e
    obtain rfl := p.same valid n _ _ hl.le hj.le _ hu (p.mem valid n x hx _ hj.le)
    exact p.mem valid n x hx _ hj
  refine ⟨p.apart valid n,next,p.parent valid uniq n,?_,?_,?_⟩
  · rintro _ _ ⟨l,hl,x,hx,rfl,rfl⟩
    exact (p.path n x hx l _ (Nat.lt_succ_self l) hl).mpr rfl
  · intro i j lt jh y hy
    exact (valid _ (p.small (lt.le.trans jh)) n _ (Or.inr ⟨p.i j,p.lt lt jh,
      p.small jh,hy⟩)).2.2.trans (Finset.le_sup (f := b)
        (Finset.mem_range.mpr (p.small (lt.le.trans jh))))
  · intro f start step i j ij jh adj
    have memf (k : ℕ) (hk : k ≤ h) : f k ∈ p.S n k := by
      induction k with
      | zero => exact start
      | succ k ih => exact next k hk _ (ih (by omega)) _ (step k hk)
    have jj : j-1+1 = j := by omega
    obtain ⟨r,hr,x,hx,_,eq⟩ := step (j-1) (by omega)
    rw [jj] at eq
    have rg : j = r+1 := p.same valid n j _ jh hr _ (memf j jh)
      (eq.symm ▸ p.mem valid n x hx _ hr)
    rw [← rg] at eq
    have back (k : ℕ) (hk : k ≤ j) : f k = p.val n k x := by
      induction hk using Nat.decreasingInduction with
      | self => exact eq
      | of_succ k hk ih =>
        apply p.parent valid uniq n _ _ _ (step k (by omega))
        exact ⟨k,by omega,x,hx,rfl,ih⟩
    rw [back i ij.le,eq] at adj
    exact ((p.path _ _ hx i j ij jh).mp adj).symm

end Chain

theorem richPoint (rich : Rich c X) : ∃ n, ∃ x, x ∈ X n := by
  obtain ⟨n,h⟩ := rich 0
  refine ⟨n,Set.nonempty_iff_ne_empty.mpr ?_⟩
  intro eq
  rw [eq,chi_zero] at h
  exact (Nat.lt_irrefl _) h

namespace Chain
variable (p : Chain c m h A Y)

 

theorem decode (valid : Valid c m A b Y) (uniq : Unique c m A Y) (reject : Reject c h)
    (sub : X ≤ Y) (rich : Rich c X) :
    ∃ Z ≤ X, Rich c Z ∧ ∃ l, l < h ∧ ∃ F : ∀ n, (c.g n).V → (c.g n).V,
      ∀ n, ∀ x ∈ Z n, p.val n (l+1) x = F n (p.val n l x) := by
  classical
  obtain ⟨M,bad⟩ := reject ((Finset.range m).sup b)
  choose f hf using fun n => o18Mark (p.R n) M h
  have code (n : ℕ) (x : (c.g n).V) (hx : x ∈ X n) :
      ∃ q : Fin h × Fin M, p.val n (q.1.val+1) x = f n q.1 q.2 (p.val n q.1.val x) := by
    have hy := sub n hx
    obtain ⟨l,j,eq⟩ := hf n (fun i => p.val n i x) (fun i hi => ⟨i,hi,x,hy,rfl,rfl⟩)
      (bad n _ _ (p.forest valid uniq n) _ (p.mem valid _ _ hy _ (Nat.zero_le _)))
    exact ⟨(l,j),eq⟩
  let col := fun n (x : (c.g n).V) =>
    if hx : x ∈ X n then some (code n x hx).choose else none
  obtain ⟨q,r⟩ := o18Thin rich col
  let Z : Rows c := fun n => {x | x ∈ X n ∧ col n x = q}
  have same (n : ℕ) (x : (c.g n).V) (hx : x ∈ Z n) :
      some (code n x hx.1).choose = q := by simpa only [col,dite_eq_left hx.1] using hx.2
  obtain ⟨n,x,hx⟩ := richPoint (c := c) (X := Z) r
  let t := (code n x hx.1).choose
  refine ⟨Z,fun _ _ h => h.1,r,t.1.val,t.1.isLt,fun n => f n t.1 t.2,?_⟩
  intro k y hy
  have eq : (code k y hy.1).choose = t := Option.some.inj ((same _ _ hy).trans (same _ _ hx).symm)
  have spec := (code k y hy.1).choose_spec
  rw [eq] at spec
  exact spec

def Resolved (Z : Rows c) : Prop :=
  ∃ l, l < h ∧ ∀ j, p.i l < j → j < p.i (l+1) → ∀ W, Fits (j::W) m →
    ∀ n, ∀ x ∈ Z n, ∀ y ∈ Z n,
      c.R n (eval c A n (j::W) x) (p.val n l x) →
      eval c A n (j :: p.i (l+1) :: p.P (l+1)) x = eval c A n (j::W) y →
      eval c A n (j::W) x = eval c A n (j::W) y

theorem restrict (sol : p.Resolved X) (sub : Z ≤ X) : p.Resolved Z := by
  obtain ⟨l,hl,good⟩ := sol
  exact ⟨l,hl,fun j ij jk W fit n x hx y hy =>
    good j ij jk W fit n x (sub n hx) y (sub n hy)⟩

 



theorem partialMap (uniq : Unique c m A Y) (sub : X ≤ Y) {l : ℕ} (hl : l < h)
    (F : ∀ n, (c.g n).V → (c.g n).V)
    (dec : ∀ n, ∀ x ∈ X n, p.val n (l+1) x = F n (p.val n l x))
    (n : ℕ) (w : Word m) :
    ∃ f : (c.g n).V → (c.g n).V,
      ∀ j W, w.val = j::W → p.i l < j → ∀ x ∈ X n,
        c.R n (eval c A n (j::W) x) (p.val n l x) →
        f (eval c A n (j::W) x) = eval c A n (j :: p.i (l+1) :: p.P (l+1)) x := by
  classical
  let U := fun z => ∃ y ∈ X n, c.R n (eval c A n w.val y) (p.val n l y) ∧
    eval c A n w.val y = z
  let f := fun z => if hy : U z then pick c (A (w.val.headD 0)) n
      (F n (p.val n l hy.choose)) else z
  refine ⟨f,?_⟩
  intro j W ew lt x hx r
  have present : U (eval c A n (j::W) x) := ⟨x,hx,by rwa [ew],by rw [ew]⟩
  let y := present.choose
  obtain ⟨hy,ry,ey⟩ : y ∈ X n ∧ c.R n (eval c A n w.val y) (p.val n l y) ∧
      eval c A n w.val y = eval c A n (j::W) x := present.choose_spec
  rw [ew] at ry ey
  have fit : Fits (j::W) m := ew ▸ w.property
  have parent : p.val n l y = p.val n l x := uniq _ _ _ _ lt (p.fit l hl.le) fit n _ (sub n hy) _ (sub n hx) ry r ey
  unfold f
  rw [dite_eq_left present,parent,← dec n x hx,ew]
  rfl

 


theorem resolve (valid : Valid c m A b Y) (uniq : Unique c m A Y) (reject : Reject c h)
    (sub : X ≤ Y) (rich : Rich c X) :
    ∃ Z ≤ X, Rich c Z ∧ p.Resolved Z := by
  classical
  obtain ⟨U,ux,ru,l,hl,F,dec⟩ := p.decode valid uniq reject sub rich
  choose f hf using p.partialMap uniq (ux.trans sub) hl F dec
  choose col separate using fun n w => tricolor (f n w)
  let := Fintype.ofFinite (Word m)
  let colors := fun n (x : (c.g n).V) (w : Word m) => col n w (eval c A n w.val x)
  obtain ⟨tag,rz⟩ := o18Thin ru colors
  let Z : Rows c := fun n => {x | x ∈ U n ∧ colors n x = tag}
  refine ⟨Z,fun n _ hz => ux n hz.1,rz,l,hl,?_⟩
  intro j lt _ W fit n x hx y hy r eq
  let w : Word m := ⟨j::W,fit⟩
  have move := (hf n w j W rfl lt x hx.1 r).trans eq
  have same : col n w (eval c A n (j::W) x) = col n w (eval c A n (j::W) y) :=
    congrFun (hx.2.trans hy.2.symm) w
  rw [← move] at same ⊢
  exact by_contra fun ne => separate n w _ ne same
end Chain

 

theorem partition (reject : Reject c h) : Partition c h := by
  classical
  intro m A b Y valid rich uniq stable
  let := Fintype.ofFinite (Chain c m h A Y)
  have solve (S : Finset (Chain c m h A Y)) :
      ∃ Z ≤ Y, Rich c Z ∧ ∀ p ∈ S, p.Resolved Z := by
    induction S using Finset.induction_on with
    | empty => exact ⟨Y,le_rfl,rich,by simp⟩
    | @insert p S _ ih =>
      obtain ⟨U,uy,ru,all⟩ := ih
      obtain ⟨Z,zu,rz,good⟩ := p.resolve valid uniq reject uy ru
      refine ⟨Z,zu.trans uy,rz,?_⟩
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl|mem
      · exact good
      · exact q.restrict (all q mem) zu
  obtain ⟨Z,zy,rz,done⟩ := solve Finset.univ
  refine ⟨Z,zy,rz,?_⟩
  intro i P mono fit path
  obtain ⟨k,z,hz⟩ := richPoint (c := c) (X := Z) rz
  have orig (n : ℕ) (x : (c.g n).V) (hx : x ∈ Y n) (l r : ℕ) (lt : l < r) (rh : r ≤ h) :
      c.R n (eval c A n (i r :: P r) x) (eval c A n (i l :: P l) x) ↔ r = l+1 :=
    (stable _ _ (fit _ rh) (fit _ (lt.le.trans rh)) n x hx k z (zy _ hz)).trans
      (path k z hz _ _ lt rh)
  let p : Chain c m h A Y :=
    ⟨fun l => if l ≤ h then i l else 0,fun l => if l ≤ h then P l else [],
      fun l hl => by simp [not_le.mpr hl],
      fun l hl => by simpa only [ite_eq_left hl.le,ite_eq_left (show l+1 ≤ h from hl)] using mono l hl,
      fun l hl => by simpa only [ite_eq_left hl] using fit l hl,
      fun n x hx l r lt rh => by
        simpa only [ite_eq_left rh,ite_eq_left (lt.le.trans rh)] using orig n x hx l r lt rh⟩
  obtain ⟨l,hl,good⟩ := done p (Finset.mem_univ p)
  refine ⟨l,hl,?_⟩
  simpa only [p,Chain.val,ite_eq_left hl.le,ite_eq_left (show l+1 ≤ h from hl)] using good

end GS.Batch
