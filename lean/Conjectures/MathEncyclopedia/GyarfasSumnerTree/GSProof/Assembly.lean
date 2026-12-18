import Conjectures.MathEncyclopedia.GyarfasSumnerTree.GSProof.Book
import Conjectures.MathEncyclopedia.GyarfasSumnerTree.GSProof.Vertex
import Mathlib.Data.Finset.Sort

-- Adapted from RaphaelSteiner21/gyarfas-sumner at 403d60e417e1c7c0c7c25b18bb2e7962ab4c2104.
-- Proof authors: Jedrzej Hodor, Freddie Illingworth, Piotr Micek and Raphael Steiner.
-- SPDX-License-Identifier: Apache-2.0
-- Changes: module paths and headers, comment normalization and policy compatibility.

namespace GS.Designation
open SimpleGraph Positions
noncomputable section
variable {g : Graph} {r d h n K c u v m q t a : ℕ} {p : Blocks g r}
  {L : Finset (Fin r)} {W : Set p.B} {U : Set g.V}
  {B : Book p L h n K c u v m W U}

 
theorem selectRounds (D : Finset (Fin m)) (size : q ≤ D.card) :
    ∃ f : Fin q → Fin m, StrictMono f ∧ ∀ i, f i ∈ D := by
  obtain ⟨S,sub,eq⟩ := Finset.exists_subset_card_eq size
  exact ⟨S.orderEmbOfFin eq,(S.orderEmbOfFin eq).strictMono,
    fun i => sub (S.orderEmbOfFin_mem eq i)⟩

structure Plan (B : Book p L h n K c u v m W U) (q t a : ℕ) where
  block : p.B
  label : Fin r × Bool
  round : Fin q → Fin m
  inc : StrictMono round
  owner : Fin q → Fin a
  mono : Monotone owner
  default : Fin a
  old : Fin t → g.V
  oldMem : ∀ j, old j ∈ U
  top : Finset p.B
  inside : (top : Set p.B) ⊆ W
  pool : Fin a → Finset p.B
  active : ∀ i, (pool i : Set p.B) ⊆ W
  spread : ∀ i, Separated B.J (pool i)
  same : ∀ i, ∀ b ∈ pool i, ∀ j, B.label b (round j) = label
  count : q+t ≤ n
  room : ∀ i, top.card*v + a*v + (q+t)*(q+t)*u < (pool i).card

namespace Plan
variable (s : Plan B q t a)

def own : Fin (q+t) → Fin a :=
  Fin.addCases (motive := fun _ => Fin a) s.owner (fun _ => s.default)

def val : Fin (q+t) → p.B → g.V :=
  Fin.addCases (motive := fun _ => p.B → g.V) (fun i => B.value (s.round i))
    (fun j _ => s.old j)

def stamp : Fin (q+t) → p.B → Finset B.A :=
  Fin.addCases (motive := fun _ => p.B → Finset B.A) (fun i => B.tag (s.round i))
    (fun _ _ => ∅)

def avoid : Fin (q+t) → g.V → Finset B.A :=
  Fin.addCases (motive := fun _ => g.V → Finset B.A) (fun i => B.H (s.round i))
    (fun _ _ => ∅)

theorem left (i : Fin q) : (Fin.castAdd t i).val < q := i.isLt
theorem right (j : Fin t) : ¬ (Fin.natAdd q j).val < q := by simp

theorem indexed (i : Fin (q+t)) (hi : i.val < q) :
    ∃ j : Fin q, i = Fin.castAdd t j := ⟨⟨i.val,hi⟩,rfl⟩

theorem previous (i : Fin (q+t)) (hi : ¬ i.val < q) :
    ∃ j : Fin t, i = Fin.natAdd q j :=
  ⟨⟨i.val-q,by omega⟩,Fin.ext (by simp;omega)⟩

def data : RoundData p (q+t) a K where
  block := s.block
  position := s.label.1
  leaf i := i.val < q
  owner := s.own
  top := s.top
  pool := s.pool
  value := s.val
  A := B.A
  J := B.J
  tag := s.stamp
  exceptions := s.avoid
  nonempty := B.names
  spread := s.spread
  v := v
  u := u
  width := B.width
  room := s.room
  ordered := by
    intro i j lt hj
    have hi : i.val < q := Nat.lt_trans lt hj
    refine ⟨hi,?_⟩
    obtain ⟨i,rfl⟩ := indexed _ hi
    obtain ⟨j,rfl⟩ := indexed _ hj
    simpa only [own,Fin.addCases_left] using s.mono (show i ≤ j from le_of_lt lt)
  fixed := by
    intro i hi b b'
    obtain ⟨i,rfl⟩ := previous _ hi
    simp only [val,Fin.addCases_right]
  rows := by
    intro i b hb
    by_cases hi : i.val < q
    · obtain ⟨i,rfl⟩ := indexed _ hi
      simp only [val,Fin.addCases_left]
      exact B.rows _ _ (s.active _ hb)
    · obtain ⟨i,rfl⟩ := previous _ hi
      simp only [val,Fin.addCases_right]
      exact B.sub (s.oldMem i)
  touch := by
    intro i hi b hb
    obtain ⟨i,rfl⟩ := indexed _ hi
    have e := B.touch (s.round i) b (s.active _ hb)
    rw [s.same _ _ hb i] at e
    simpa only [val,Fin.addCases_left] using e
  tagSub := by
    intro i hi b hb
    obtain ⟨i,rfl⟩ := indexed _ hi
    simp only [stamp,Fin.addCases_left]
    exact B.tagSub _ b (s.active _ hb)
  record := by
    intro i hi b hb b' hb'
    obtain ⟨i,rfl⟩ := indexed _ hi
    simp only [val,stamp,Fin.addCases_left]
    apply B.record _ b (s.active _ hb)
    rcases hb' with hu|⟨a,ha⟩
    · exact s.inside hu
    · exact s.active a ha
  narrow := by
    intro i y
    by_cases hi : i.val < q
    · obtain ⟨i,rfl⟩ := indexed _ hi
      simpa only [avoid,Fin.addCases_left] using B.narrow (s.round i) y
    · obtain ⟨j,rfl⟩ := previous _ hi
      simp [avoid]

@[simp] theorem newVal (i : Fin q) (b) :
    s.data.value (Fin.castAdd t i) b = B.value (s.round i) b := by simp [data,val]
@[simp] theorem oldVal (j : Fin t) (b) :
    s.data.value (Fin.natAdd q j) b = s.old j := by simp [data,val]
@[simp] theorem newOwn (i : Fin q) :
    s.data.owner (Fin.castAdd t i) = s.owner i := by simp [data,own]
@[simp] theorem newTag (i : Fin q) (b) :
    s.data.tag (Fin.castAdd t i) b = B.tag (s.round i) b := by simp [data,stamp]
@[simp] theorem newExc (i : Fin q) (x) :
    s.data.exceptions (Fin.castAdd t i) x = B.H (s.round i) x := by simp [data,avoid]

theorem later (i : Fin q) (j : Fin (q+t)) (lt : Fin.castAdd t i < j)
    (b) (hb : b ∈ s.data.pool (s.data.owner j)) :
    s.data.value j b ∈ U ∨ ∃ l > s.round i, ∃ x ∈ W, s.data.value j b = B.value l x := by
  by_cases hj : j.val < q
  · obtain ⟨j,rfl⟩ := indexed _ hj
    exact Or.inr ⟨s.round j,s.inc (show i < j from lt),b,s.active _ hb,s.newVal _ _⟩
  · obtain ⟨j,rfl⟩ := previous _ hj
    rw [s.oldVal]
    exact Or.inl (s.oldMem _)

theorem kinds : s.data.Kinds := by
  cases kind : s.label.2 with
  | true =>
    refine Or.inl ⟨B.q,c,?_,?_,?_⟩
    · intro i hi b hb
      obtain ⟨i,rfl⟩ := indexed i hi
      rw [s.newVal]
      exact lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right _ s.count) _)
        (B.mass _ _ (s.active _ hb))
    · intro i j lt hi b hb b' hb'
      obtain ⟨i,rfl⟩ := indexed i hi
      rw [s.newVal,s.newTag,s.newExc]
      exact B.overlap _ _ (s.active _ hb) _ (s.later _ _ lt _ hb')
    · intro i j lt hi hj _ b hb
      obtain ⟨i,rfl⟩ := indexed i hi
      obtain ⟨j,rfl⟩ := indexed j hj
      rw [s.newTag,s.newExc,s.newVal]
      exact B.same _ _ (s.inc (show i < j from lt)) b (s.active _ hb)
        (by rw [s.same _ _ hb j,kind])
  | false =>
    right
    intro f good i hi
    obtain ⟨i,rfl⟩ := indexed i hi
    let b := f (s.data.owner (Fin.castAdd t i))
    have hb : b ∈ s.data.pool (s.data.owner (Fin.castAdd t i)) := good _
    refine B.second (s.round i) b (s.active _ hb) (by rw [s.same _ _ hb i,kind])
      _ s.count _ _ (s.newVal i b) ?_ ?_
    · intro j lt
      obtain ⟨j,rfl⟩ := indexed j (Nat.lt_trans lt i.isLt)
      exact ⟨s.round j,s.inc (show j < i from lt),_,s.active _ (good _),s.newVal _ _⟩
    · intro j lt
      exact s.later _ _ lt _ (good _)

theorem deletion (high : 2 ≤ h) (i j) (hi : s.data.leaf i)
    (x) (hx : x ∈ s.data.pool (s.data.owner i)) (y) (hy : y ∈ s.data.pool (s.data.owner j)) :
    ¬ g.G.Adj (s.data.value i x) (s.data.value j y) := by
  obtain ⟨i,rfl⟩ := indexed _ hi
  rw [s.newVal]
  by_cases hj : j.val < q
  · obtain ⟨j,rfl⟩ := indexed _ hj
    rw [s.newVal]
    exact B.anti high _ _ _ (s.active _ hx) _ (s.active _ hy)
  · obtain ⟨j,rfl⟩ := previous _ hj
    rw [s.oldVal]
    exact B.avoids high _ _ (s.active _ hx) _ (s.oldMem j)

end Plan

variable {F : Graph → Prop} {σ k : ℕ} {w : ℕ → ℕ}

 


theorem star {s : FailedC F (d+1) 1 r σ K w}
    (prod : Books s L t ((k+d).choose k) c u (r*2*((k+d).choose k))) :
    Nonempty (StarSurvivors s k) := by
  let n := (k+d).choose k
  let m := r*2*n
  obtain ⟨v,more⟩ := prod
  let M := v+n*n*u
  obtain ⟨j,W,U,_,large,⟨B⟩⟩ := more (Fintype.card (ChoiceLabel r m)*(M*v*v))
  refine ⟨⟨j,m,le_rfl,W,U,B.A,B.J,B.label,v,v,M,B.width,fun b _ => B.names b,
    B.traces,large,?_⟩⟩
  intro P sub big sep z D size flat
  obtain ⟨f,inc,mem⟩ := selectRounds D size
  obtain ⟨x,_⟩ := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) big)
  let a : Plan B n 0 1 := {
    block := x
    label := z
    round := f
    inc := inc
    owner := fun _ => 0
    mono := monotone_const
    default := 0
    old := Fin.elim0
    oldMem := fun i => Fin.elim0 i
    top := ∅
    inside := by simp
    pool := fun _ => P
    active := fun _ => sub
    spread := fun _ => sep
    same := fun _ b hb i => flat b hb _ (mem i)
    count := le_rfl
    room := fun _ => by simpa [M] using big }
  exact ⟨a.data,rfl,fun _ => rfl,fun i => i.isLt,a.kinds⟩

open Layer
namespace Shape
variable (a : RoundData p n m K)

 

def graph : SimpleGraph a.Slot where
  Adj := a.edge
  symm := by
    constructor
    rintro (i|b) (j|b') e
    · exact ⟨e.2.1,e.1,e.2.2.symm⟩
    · exact e
    · exact e
    · exact e
  loopless := by
    constructor
    rintro (i|b) e
    · exact e.2.2.ne rfl
    · exact e

 
inductive Old : g.V → a.Slot → Prop
  | row (i : Fin n) (hi : ¬ a.leaf i) : Old (a.value i a.block) (.inl i)
  | block (b : ↥a.top) : Old (p.pos (b.val,a.position)) (.inr (.inl b))

variable {a}

theorem actual {x : g.V} {i : a.Slot} (hi : Old a x i) :
    a.realize (fun _ => a.block) i = x := by cases hi <;> rfl

theorem oldEdge {x y : g.V} {i j : a.Slot} (hi : Old a x i) (hj : Old a y j) :
    (graph a).Adj i j ↔ g.G.Adj x y := by
  cases hi <;> cases hj
  case row.row i hi j hj => exact ⟨fun e => e.2.2,fun e => ⟨hi,hj,e⟩⟩
  case row.block i hi b => exact ⟨fun e => e.2,fun e => ⟨hi,e⟩⟩
  case block.row b i hi => exact ⟨fun e => e.2.symm,fun e => ⟨hi,e.symm⟩⟩
  case block.block b c => exact iff_of_false id (p.independent _ _ _)

theorem disjoint {x : g.V} {i : a.Slot} (hi : Old a x i)
    {j : Fin n} (hj : a.leaf j) :
    i ≠ .inl j ∧ ¬ (graph a).Adj i (.inl j) := by
  cases hi with
  | row u hu =>
    exact ⟨fun h => hu ((Sum.inl.inj h).symm ▸ hj),fun e => e.2.1 hj⟩
  | block b => exact ⟨by simp,fun e => e.1 hj⟩

def tip (x : EndPt d h × Fin d) : EndPt d (h+1) := ⟨child x,child_depth x⟩

def childEquiv (d h) : EndPt d h × Fin d ≃ EndPt d (h+1) :=
  Equiv.ofBijective tip ⟨fun _ _ eq => child_inj (congrArg Subtype.val eq),by
    intro x
    obtain ⟨z,hz⟩ := exact_depth x
    exact ⟨z,Subtype.ext hz.symm⟩⟩

theorem size (d h) : Nat.card (EndPt d h) = d^h := by
  induction h with
  | zero =>
    let u : EndPt d 0 := ⟨⟨[],by simp⟩,rfl⟩
    have e : EndPt d 0 ≃ Unit := {
      toFun := fun _ => ()
      invFun := fun _ => u
      left_inv := fun x => Subtype.ext (Subtype.ext (List.length_eq_zero_iff.mp x.property).symm)
      right_inv := fun _ => rfl }
    rw [Nat.card_congr e]
    simp
  | succ h ih =>
    rw [← Nat.card_congr (childEquiv d h), Nat.card_prod,ih,Nat.card_fin,pow_succ]

 

structure Layout (a : RoundData p n m K) (d h : ℕ) where
  tree : Full d h ↪g g.G
  cover : ∀ x, ∃ i, Old a (tree x) i
  distinct : ∀ i j, ¬ a.leaf i → ¬ a.leaf j → a.value i a.block = a.value j a.block → i = j
  parent : EndPt d h × Fin d ≃ Fin m
  rows : ∀ z : EndPt d h, tree z.val ∈ p.X
  attach : ∀ i, ¬ a.leaf i → ∀ z, ∀ b ∈ a.pool (parent z),
    g.G.Adj (a.value i a.block) (p.pos (b,a.position)) ↔ a.value i a.block = tree z.1.val
  number : EndPt d (h+1) × Fin d ↪ Fin n
  newRow : ∀ z, a.leaf (number z)
  group : ∀ z, a.owner (number z) = parent ((childEquiv d h).symm z.1)

variable (H : Layout a d h)

theorem attachOld (x : Addr d h) (i : a.Slot) (hi : Old a (H.tree x) i)
    (z : EndPt d h × Fin d) :
    (graph a).Adj i (.inr (.inr (H.parent z))) ↔ x = z.1.val := by
  rw [← H.tree.injective.eq_iff]
  generalize he : H.tree x = y at hi ⊢
  cases hi with
  | row j hj =>
    obtain ⟨b,hb⟩ := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) (a.room (H.parent z)))
    constructor
    · rintro (⟨bad,_⟩|⟨_,all⟩)
      · exact (hj bad).elim
      · exact (H.attach j hj z b hb).mp (all b hb)
    · intro e
      exact Or.inr ⟨hj,fun b' hb' => (H.attach j hj z b' hb').mpr e⟩
  | block b =>
    apply iff_of_false id
    intro e
    exact p.outside _ (e.symm ▸ H.rows z.1)

theorem template (H : Layout a d h) : Nonempty (a.Template d (h+2)) := by
  choose slot old using H.cover
  have inj : Function.Injective slot := by
    intro x y e
    apply H.tree.injective
    rw [← actual (old x),← actual (old y),e]
  let t : Full d h ↪g graph a := ⟨⟨slot,inj⟩,fun {x y} =>
    (oldEdge (old x) (old y)).trans H.tree.map_rel_iff⟩
  let pr := fun z => (Sum.inr (Sum.inr (H.parent z)) : a.Slot)
  have diff (x z) : t x ≠ pr z := by
    change slot x ≠ _
    generalize eq : slot x = i
    have hi := eq ▸ old x
    generalize H.tree x = y at hi
    cases hi <;> simp [pr]
  obtain ⟨s,prev,next⟩ := graft t pr
    (fun _ _ e => H.parent.injective (Sum.inr.inj (Sum.inr.inj e))) diff
    (fun x z => attachOld H x _ (old x) z) (fun _ _ => id)
  let row := fun z => (Sum.inl (H.number z) : a.Slot)
  have dif (x z) : s x ≠ row z := by
    rcases Layer.split x with ⟨y,rfl⟩|⟨y,rfl⟩
    · rw [prev]
      exact (disjoint (old y) (H.newRow z)).1
    · rw [next]
      simp [pr,row]
  have attach (x z) : (graph a).Adj (s x) (row z) ↔ x = z.1.val := by
    rcases Layer.split x with ⟨y,rfl⟩|⟨y,rfl⟩
    · rw [prev]
      apply iff_of_false (disjoint (old y) (H.newRow z)).2
      intro he
      have len := congrArg (fun v : Addr d (h+1) => v.val.length) he
      change y.val.length = z.1.val.val.length at len
      rw [z.1.property] at len
      have := y.property
      omega
    · rw [next]
      change (a.leaf (H.number z) ∧ a.owner (H.number z) = H.parent y ∨
        (¬ a.leaf (H.number z) ∧ _)) ↔ _
      simp only [H.newRow,true_and,not_true_eq_false,false_and,or_false,H.group,
        H.parent.injective.eq_iff]
      rw [Equiv.symm_apply_eq]
      exact ⟨fun e => (congrArg Subtype.val e).symm,
        fun e => Subtype.ext e.symm⟩
  obtain ⟨g',_,leaves⟩ := graft s row (fun _ _ he => H.number.injective (Sum.inl.inj he))
    dif attach (fun z _ adj => adj.1 (H.newRow z))
  refine ⟨⟨g'.toEmbedding,fun _ _ => g'.map_rel_iff,?_,H.distinct,?_⟩⟩
  · intro x hx
    obtain ⟨z,hz⟩ := exact_depth (⟨x,hx⟩ : EndPt d (h+2))
    change x = child z at hz
    subst x
    exact ⟨H.number z,H.newRow z,leaves z⟩
  · intro i hi b
    obtain ⟨z,rfl⟩ := H.parent.surjective b
    exact fun x hx h y hy => (H.attach i hi z y hy).mpr ((H.attach i hi z x hx).mp h)

end Shape
namespace Shape
 
def slot (x : Fin a) (i : Fin d) : Fin (a*d) :=
  ⟨i.val + d*x.val,by
    have b := Nat.mul_le_mul_left d (show x.val + 1 ≤ a from x.isLt)
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm d a] at b
    omega⟩

theorem owner (x : Fin a) (i : Fin d) : (slot x i).divNat = x := by
  apply Fin.ext
  change (i.val + d*x.val)/d = x.val
  rw [Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt i.isLt),Nat.div_eq_of_lt i.isLt,Nat.zero_add]

theorem unique {x y : Fin a} {i j : Fin d} (eq : slot x i = slot y j) :
    x = y ∧ i = j := by
  refine ⟨by rw [← owner x i,eq,owner],?_⟩
  have e := congrArg (fun j : Fin (a*d) => j.val % d) eq
  simpa only [slot,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt i.isLt,
    Nat.mod_eq_of_lt j.isLt,Fin.ext_iff] using e

def numbers (parent : EndPt d h × Fin d ≃ Fin a) (t : ℕ) :
    EndPt d (h+1) × Fin d ↪ Fin (a*d+t) where
  toFun z := Fin.castAdd t (slot (parent ((childEquiv d h).symm z.1)) z.2)
  inj' := by
    intro z w he
    obtain ⟨eq,l⟩ := unique (Fin.castAdd_inj.mp he)
    exact Prod.ext ((childEquiv d h).symm.injective (parent.injective eq)) l

end Shape

def room (d h u v : ℕ) : ℕ :=
  Nat.card (Addr d h)*v + d^(h+1)*v +
    (d^(h+2) + Nat.card (Addr d h))*(d^(h+2) + Nat.card (Addr d h))*u

 

theorem buildHigh (hd : 2 ≤ d)
    (B : Book p L (h+2) (d^(h+2) + Nat.card (Addr d h)) K c u v m W U)
    (W' : Set p.B) (sw : W' ⊆ W) (Y : Set g.V) (sy : Y ⊆ U)
    (z : Fin r × Bool) (D : Finset (Fin m)) (size : d^(h+2) ≤ D.card)
    (flat : Homogeneous p B.label W' z D)
    (T : TopPools p Y W' z.1 B.J d h (room d h u v)) :
    ∃ j l, ∃ a : RoundData p j l K, a.position = z.1 ∧ a.top = T.top ∧
      a.Kinds ∧ Nonempty (a.Template d (h+2)) ∧
      ∀ i i', a.leaf i → ∀ b ∈ a.pool (a.owner i), ∀ b' ∈ a.pool (a.owner i'),
        ¬ g.G.Adj (a.value i b) (a.value i' b') := by
  classical
  let a := d^(h+1)
  let q := a*d
  let R := {x : Addr d h // T.tree x ∈ Y}
  let t := Nat.card R
  have total : q = d^(h+2) := (pow_succ _ _).symm
  have oldCount : t ≤ Nat.card (Addr d h) :=
    Nat.card_le_card_of_injective (fun x : R => x.val) Subtype.val_injective
  have sum : q+t ≤ d^(h+2)+Nat.card (Addr d h) := by omega
  let := Fintype.ofFinite R
  let := Fintype.ofFinite (EndPt d h × Fin d)
  let row : R ≃ Fin t := Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm)
  let parent : EndPt d h × Fin d ≃ Fin a := Fintype.equivFinOfCardEq (by
    rw [← Nat.card_eq_fintype_card,Nat.card_prod,Shape.size,Nat.card_fin,← pow_succ])
  obtain ⟨round,inc,mem⟩ := selectRounds D (total.le.trans size)
  have choosePool (i : Fin a) := T.choices (parent.symm i).1.val (parent.symm i).1.property
  choose pool large sep hit using choosePool
  let base : Fin a := ⟨0,pow_pos (by omega) _⟩
  obtain ⟨x,_⟩ := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) (large base))
  let s : Plan B q t a := {
    block := x
    label := z
    round := round
    inc := inc
    owner := Fin.divNat
    mono := fun _ _ le => Nat.div_le_div_right (Fin.val_le_of_le le)
    default := base
    old := fun i => T.tree (row.symm i).val
    oldMem := fun i => sy (row.symm i).property
    top := T.top
    inside := T.inside.trans sw
    pool := pool
    active := fun i b hb => sw (hit i b hb).1
    spread := sep
    same := fun i b hb j => flat b (hit i b hb).1 _ (mem j)
    count := sum
    room := fun i => lt_of_le_of_lt
      (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right v T.small) le_rfl)
        (Nat.mul_le_mul_right u (Nat.mul_le_mul sum sum))) (large i) }
  refine ⟨q+t,a,s.data,rfl,rfl,s.kinds,?_,s.deletion (by omega)⟩
  apply Shape.template
  refine {
    tree := T.tree
    cover := ?_
    distinct := ?_
    parent := parent
    rows := fun y => B.sub (sy (T.leaves y.val y.property))
    attach := ?_
    number := Shape.numbers parent t
    newRow := fun y => (Shape.slot _ y.2).isLt
    group := ?_ }
  · intro y
    rcases T.layout y with hy|⟨b,hb,eq⟩
    · let i := row ⟨y,hy⟩
      have ni : ¬ s.data.leaf (Fin.natAdd q i) := Plan.right i
      have old := Shape.Old.row (a := s.data) _ ni
      rw [s.oldVal] at old
      have eq : s.old i = T.tree y := by
        change T.tree (row.symm (row (⟨y,hy⟩ : R))).val = _
        rw [row.symm_apply_apply]
      rw [eq] at old
      exact ⟨_,old⟩
    · rw [eq]
      exact ⟨_,Shape.Old.block (a := s.data) ⟨b,hb⟩⟩
  · intro i j hi hj eq
    obtain ⟨i,rfl⟩ := Plan.previous i hi
    obtain ⟨j,rfl⟩ := Plan.previous j hj
    rw [s.oldVal,s.oldVal] at eq
    exact congrArg (Fin.natAdd q) (row.symm.injective (Subtype.ext (T.tree.injective eq)))
  · intro i hi j b hb
    obtain ⟨i,rfl⟩ := Plan.previous i hi
    rw [s.oldVal]
    have hrow : s.old i ∈ Set.range T.tree ∩ Y :=
      ⟨⟨(row.symm i).val,rfl⟩,(row.symm i).property⟩
    have eq := (hit _ b hb).2.2 _ hrow
    rw [parent.symm_apply_apply] at eq
    exact eq
  · intro y
    change s.data.owner (Fin.castAdd t (Shape.slot (parent ((Shape.childEquiv d h).symm y.1)) y.2)) = _
    rw [s.newOwn]
    exact Shape.owner _ _

 

theorem high {s : FailedC F d (h+2) r σ K w} (hd : 2 ≤ d)
    (prod : Books s L t (d^(h+2)+Nat.card (Addr d h)) c u (r*2*d^(h+2))) :
    ∃ M, ∀ n, ∃ v, ∀ b, Nonempty (PendingHigh s L t M n v b) := by
  obtain ⟨v,more⟩ := prod
  let m := r*2*d^(h+2)
  refine ⟨room d h u v,fun n => ⟨v,fun b => ?_⟩⟩
  obtain ⟨i,W,U,stage,large,⟨B⟩⟩ := more (Fintype.card (ChoiceLabel r m)*(n+b))
  exact ⟨⟨i,m,le_rfl,W,U,B.sub,stage,B.A,B.J,B.label,B.uses,B.width,fun b _ => B.names b,
    B.traces,large,buildHigh hd B⟩⟩

 

def Book.reduce {n' : ℕ} (B : Book p L h n K c u v m W U) (le : n' ≤ n) :
    Book p L h n' K c u v m W U :=
  { B with
    big := fun _ hx => lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right c le) K)
      (B.big _ hx)
    mass := fun i b hb => lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right c le) K)
      (B.mass i b hb)
    second := fun i b hb label j hj => B.second i b hb label j (hj.trans le) }

theorem Books.reduce {s : FailedC F d h r σ K w} {n' : ℕ}
    (books : Books s L t n c u m) (le : n' ≤ n) : Books s L t n' c u m := by
  obtain ⟨v,more⟩ := books
  refine ⟨v,fun b => ?_⟩
  obtain ⟨i,W,U,tw,gt,⟨B⟩⟩ := more b
  exact ⟨i,W,U,tw,gt,⟨B.reduce le⟩⟩

end
end GS.Designation
