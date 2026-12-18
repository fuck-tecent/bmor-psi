import Conjectures.MathEncyclopedia.GyarfasSumnerTree.GSProof.Stages

-- Adapted from RaphaelSteiner21/gyarfas-sumner at 403d60e417e1c7c0c7c25b18bb2e7962ab4c2104.
-- Proof authors: Jedrzej Hodor, Freddie Illingworth, Piotr Micek and Raphael Steiner.
-- SPDX-License-Identifier: Apache-2.0
-- Changes: module paths and headers, comment normalization and policy compatibility.

namespace GS.Batch
open SimpleGraph Limit
variable {c : Ctx} {m n h : ℕ} {A : ℕ → Rows c} {Y : Rows c} {b : ℕ → ℕ}

theorem code {V : Type} [Finite V] (S : Set V) (b : ℕ) :
    ∃ f : V → Fin (b+1), S.ncard ≤ b → Set.InjOn f S := by
  classical
  by_cases sz : S.ncard ≤ b
  · let := Fintype.ofFinite S
    have card : Fintype.card S ≤ Fintype.card (Fin (b+1)) := by
      rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,Fintype.card_fin]
      omega
    obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le card
    refine ⟨fun x => if hx : x ∈ S then g ⟨x,hx⟩ else 0,?_⟩
    intro _ x hx y hy e
    simp only [dite_eq_left hx,dite_eq_left hy] at e
    exact congrArg Subtype.val (g.injective e)
  · exact ⟨fun _ => 0,fun h => (sz h).elim⟩

abbrev Colors (m : ℕ) (b : ℕ → ℕ) :=
  Word m → Word m → Prop × Prop × ((i : Fin m) → Fin (b i+1))

theorem thin (valid : Valid c m A b Y) (rich : Rich c Y) :
    ∃ Z ≤ Y, Rich c Z ∧ Unique c m A Z ∧ Stable c m A Z ∧ Ordered c m A Z := by
  classical
  let := Fintype.ofFinite (Colors m b)
  choose γ inj using fun (i : Fin m) (n : ℕ) (x : (c.g n).V) =>
    code {y | y ∈ A i n ∧ c.R n x y} (b i)
  let color (n : ℕ) (x : (c.g n).V) : Colors m b := fun P Q =>
    let u := eval c A n P.val x
    let v := eval c A n Q.val x
    (c.R n u v,rank c n u < rank c n v,fun i => γ i n u v)
  obtain ⟨α,large⟩ := o18Thin (g := c.g) rich color
  let Z := fun n => {x | x ∈ Y n ∧ color n x = α}
  have eq (n) (x) (hx : x ∈ Z n) (r) (y) (hy : y ∈ Z r) (P Q : Word m) :
      color n x P Q = color r y P Q := by rw [hx.2,hy.2]
  refine ⟨Z,fun _ _ hx => hx.1,large,?_,?_,?_⟩
  · intro i j P Q ij ip jq n x hx y hy rx ry e
    let I : Fin m := ⟨i,ip.2 i List.mem_cons_self⟩
    have cap := (valid i I.isLt n _ (Or.inr
      ⟨j,ij,jq.2 _ List.mem_cons_self,(lands valid jq hx.1).1⟩)).2.2
    have hue := congrFun (congrArg (fun x => x.2.2) (eq n x hx n y hy
      ⟨j::Q,jq⟩ ⟨i::P,ip⟩)) I
    dsimp only [color] at hue
    rw [← e] at hue ry
    exact inj I n _ cap ⟨(lands valid ip hx.1).1,rx⟩ ⟨(lands valid ip hy.1).1,ry⟩ hue
  · intro P Q hp hq n x hx r y hy
    exact iff_of_eq (congrArg Prod.fst (eq n x hx r y hy ⟨P,hp⟩ ⟨Q,hq⟩))
  · intro P Q hp hq n x hx r y hy
    exact iff_of_eq (congrArg (fun x => x.2.1) (eq n x hx r y hy ⟨P,hp⟩ ⟨Q,hq⟩))

def Good (c : Ctx) (h m : ℕ) (A : ℕ → Rows c) (Y : Rows c) :=
  Stable c m A Y ∧ Ordered c m A Y ∧ Force c h m A Y

theorem stage (hp : Partition c h) (m : ℕ) (A : ℕ → Rows c) (b : ℕ → ℕ)
    (Y : Rows c) (rich : Rich c Y) :
    ∃ Z ≤ Y, Rich c Z ∧ (Valid c m A b Z → Good c h m A Z) := by
  by_cases yes : Valid c m A b Y
  · obtain ⟨U,su,ru,uniq,st,ord⟩ := thin yes rich
    have vu : Valid c m A b U :=
      fun i hi n x hx => yes i hi n x (hx.imp_left (fun h => su n h))
    obtain ⟨Z,sz,rz,force⟩ := hp m A b U vu ru uniq st
    exact ⟨Z,sz.trans su,rz,fun _ =>
      ⟨fun _ _ a b n x hx r y hy => st _ _ a b n x (sz n hx) r y (sz r hy),
        fun _ _ a b n x hx r y hy => ord _ _ a b n x (sz n hx) r y (sz r hy),force⟩⟩
  · exact ⟨Y,le_rfl,rich,fun h => (yes h).elim⟩

theorem eval_congr {B : ℕ → Rows c} (eq : ∀ i, i < m → A i = B i)
    {P : List ℕ} (hp : Fits P m) (n) (x : (c.g n).V) :
    eval c A n P x = eval c B n P x := by
  induction P with
  | nil => rfl
  | cons i P ih => rw [eval,eval,eq i (hp.2 i List.mem_cons_self),ih hp.tail]


theorem Good.replace {B : ℕ → Rows c} (g : Good c h m A Y)
    (eq : ∀ i, i < m → B i = A i) : Good c h m B Y := by
  refine ⟨?_,?_,?_⟩
  · intro P Q hp hq n x hx r y hy
    simp only [eval_congr eq hp,eval_congr eq hq]
    exact g.1 _ _ hp hq _ _ hx _ _ hy
  · intro P Q hp hq n x hx r y hy
    simp only [eval_congr eq hp,eval_congr eq hq]
    exact g.2.1 _ _ hp hq _ _ hx _ _ hy
  · intro i P inc fit path
    obtain ⟨l,hl,force⟩ := g.2.2 i P inc fit (by
      intro n x hx j r jr rh
      simpa only [eval_congr eq (fit r rh),eval_congr eq (fit j (jr.le.trans rh))] using
        path n x hx j r jr rh)
    refine ⟨l,hl,?_⟩
    intro j lo hi W hw n x hx y hy
    have pj : Fits (j :: i (l+1) :: P (l+1)) m :=
      ⟨o18Prepend hi (fit (l+1) hl).1,fun t ht => (List.mem_cons.mp ht).elim
        (fun e => e ▸ hw.2 _ List.mem_cons_self) ((fit (l+1) hl).2 _)⟩
    simp only [eval_congr eq hw,eval_congr eq (fit l hl.le),eval_congr eq pj]
    exact force j lo hi W hw n x hx y hy

abbrev History (c : Ctx) := List (Rows c × ℕ)

def Rule (c : Ctx) (h : ℕ) (L : History c) (Y : Rows c) : Prop :=
  ∀ A b, (∀ i, i < L.length → L.reverse[i]? = some (A i,b i)) →
    Valid c L.length A b Y → Good c h L.length A Y

theorem ruleThin (hp : Partition c h) (L : History c) (Y : Rows c) (rich : Rich c Y) :
    ∃ Z ≤ Y, Rich c Z ∧ Rule c h L Z := by
  let data := fun i : ℕ => L.reverse[i]?.getD (Y,0)
  let A := fun i => (data i).1
  let b := fun i => (data i).2
  obtain ⟨Z,sz,rz,g⟩ := stage hp L.length A b Y rich
  refine ⟨Z,sz,rz,?_⟩
  intro B d record valid
  have e1 (i) (hi : i < L.length) : B i = A i := by simp [A,data,record i hi]
  have e2 (i) (hi : i < L.length) : d i = b i := by simp [b,data,record i hi]
  have v : Valid c L.length A b Z := by
    intro i hi n x hx
    rw [← e1 i hi,← e2 i hi]
    apply valid i hi n x
    rcases hx with z|⟨j,ij,hj,a⟩
    · exact Or.inl z
    · exact Or.inr ⟨j,ij,hj,by rw [e1 j hj]; exact a⟩
  exact (g v).replace e1

def Play (c : Ctx) (h : ℕ) :=
  ∃ (X A : ℕ → Rows c) (b : ℕ → ℕ) (L : ℕ → History c),
    (∀ i, Rich c (X i)) ∧ Antitone X ∧ (∀ i, A i ≤ X i) ∧
    (∀ i n, ∀ x ∈ X (i+1) n, x ∉ A i n ∧ 1 ≤ {y | y ∈ A i n ∧ c.R n x y}.ncard ∧
      {y | y ∈ A i n ∧ c.R n x y}.ncard ≤ b i) ∧
    L 0 = [] ∧ ∀ i, L (i+1) = (A i,b i) :: L i ∧ Rule c h (L (i+1)) (X (i+1))

theorem play (p : Play c h) : ∃ t : Tower c h, t.Sorted := by
  obtain ⟨X,A,b,L,rich,nest,sub,layer,start,step⟩ := p
  have valid (m) : Valid c m A b (X m) := by
    intro i hi n x hx
    apply layer
    rcases hx with hx|⟨j,ij,_,hx⟩
    · exact nest hi n hx
    · exact nest ij n (sub j n hx)
  have recd (m) : (L m).length = m ∧ ∀ i, i < m → (L m).reverse[i]? = some (A i,b i) := by
    induction m with
    | zero => simp [start]
    | succ m ih =>
      rw [(step m).1,List.length_cons,ih.1,List.reverse_cons]
      refine ⟨rfl,?_⟩
      intro i hi
      rcases Nat.lt_succ_iff.mp hi |>.eq_or_lt with e|lt
      · subst i
        rw [List.getElem?_append_right (by simp [ih.1])]
        simp [ih.1]
      · rw [List.getElem?_append_left (by simp [ih.1,lt])]
        exact ih.2 i lt
  have good (m) : Good c h m A (X m) := by
    cases m with
    | zero =>
      have empty (P : List ℕ) (hp : Fits P 0) : P = [] := by
        cases P with
        | nil => rfl
        | cons i P => exact (Nat.not_lt_zero _ (hp.2 i List.mem_cons_self)).elim
      refine ⟨?_,?_,?_⟩
      · intro P Q hp hq n x _ r y _
        rw [empty P hp,empty Q hq]
        exact iff_of_false (fun e => (c.sub _ _ _ e).ne rfl) (fun e => (c.sub _ _ _ e).ne rfl)
      · intro P Q hp hq n x _ r y _
        rw [empty P hp,empty Q hq]
        simp
      · intro i P _ fit
        exact (List.cons_ne_nil _ _ (empty _ (fit 0 (Nat.zero_le h)))).elim
    | succ m =>
      have hh := (step m).2 A b
      rw [(recd (m+1)).1] at hh
      exact hh (recd _).2 (valid _)
  have one (m : ℕ) : ∃ n, (X m n).Nonempty := by
    obtain ⟨n,hn⟩ := rich m 0
    exact ⟨n,Set.nonempty_iff_ne_empty.mpr fun eq => by simp [eq,chi_zero] at hn⟩
  choose r x hx using one
  exact ⟨⟨X,A,b,nest,sub,valid,fun m => (good m).1,fun m => (good m).2.2,r,x,hx⟩,
    fun m => (good m).2.1⟩

theorem ordPlay (g : ℕ → Graph) (p : O18Play g) (hp : Partition (ordinary g) h) :
    ∃ t : Tower (ordinary g) h, t.Sorted := by
  obtain ⟨t,L,s,step⟩ := p _ (ruleThin hp)
  exact play ⟨t.X,t.A,t.b,L,t.rich,t.nesting,t.inside,t.layer,s,step⟩

theorem arrPlay {W : Type} {T : SimpleGraph W} {k : ℕ} (e : Bool) (f : ℕ → Frame T k)
    (X : A18Rows f) (p : A18Play (f := f) e X) (hp : Partition (arrow e f) h) :
    ∃ t : Tower (arrow e f) h, t.Sorted := by
  obtain ⟨t,L,s,step⟩ := p _ (ruleThin hp)
  exact play ⟨t.Y,t.A,t.b,L,t.rich,t.nesting,t.inside,t.layer,s,step⟩

end GS.Batch
