import Conjectures.MathEncyclopedia.GyarfasSumnerTree.GSProof.GS

-- Adapted from RaphaelSteiner21/gyarfas-sumner at 403d60e417e1c7c0c7c25b18bb2e7962ab4c2104.
-- Proof authors: Jedrzej Hodor, Freddie Illingworth, Piotr Micek and Raphael Steiner.
-- SPDX-License-Identifier: Apache-2.0
-- Changes: module paths and headers, comment normalization and policy compatibility.

namespace GS
open SimpleGraph

theorem reversePools {B A : Type} [Nonempty B] {m : ℕ} (P : Fin m → Finset B)
    (J : B → Finset A)
    (H : Fin m → (Fin m → B) → Finset A)
    (dis : ∀ i, ∀ b ∈ P i, ∀ c ∈ P i, b ≠ c → Disjoint (J b) (J c))
    (room : ∀ i f, (∀ j, i < j → f j ∈ P j) → (H i f).card < (P i).card)
    (later : ∀ i f f', (∀ j, i < j → f j = f' j) → H i f = H i f') :
    ∃ f, ∀ i, f i ∈ P i ∧ Disjoint (J (f i)) (H i f) := by
  classical
  let b := Classical.choice (inferInstance : Nonempty B)
  have aux (k : ℕ) : ∃ f : Fin m → B,
      ∀ i, m ≤ i.val + k → f i ∈ P i ∧ Disjoint (J (f i)) (H i f) := by
    induction k with
    | zero => exact ⟨fun _ => b,fun i hi => by omega⟩
    | succ k ih =>
      obtain ⟨f,hf⟩ := ih
      by_cases hm : m ≤ k
      · exact ⟨f,fun i _ => hf i (by omega)⟩
      let i : Fin m := ⟨m-(k+1), by omega⟩
      have hi : i.val + k + 1 = m := by simp only [i]; omega
      have avail := room i f fun j hj => (hf j (by change i.val < j.val at hj; omega)).1
      obtain ⟨x,hx,dx⟩ : ∃ x ∈ P i, Disjoint (J x) (H i f) := by
        by_contra! bad
        exact avail.not_ge (countHits J _ _ (dis i) bad)
      let f' := Function.update f i x
      have same (j : Fin m) (hj : i ≤ j) : H j f' = H j f :=
        later j f' f fun z hz => Function.update_of_ne (ne_of_gt (lt_of_le_of_lt hj hz)) _ _
      refine ⟨f',fun j hj => ?_⟩
      have ij : i ≤ j := by change i.val ≤ j.val; omega
      rw [same j ij]
      rcases eq_or_lt_of_le ij with rfl | lt
      · simpa only [f', Function.update_self] using And.intro hx dx
      · rw [show f' j = f j from Function.update_of_ne (ne_of_gt lt) _ _]
        exact hf j (by change i.val < j.val at lt; omega)
  obtain ⟨f,hf⟩ := aux m
  exact ⟨f,fun i => hf i (by omega)⟩

 
structure Proxy {g : Graph} {r : ℕ} (p : Blocks g r) where
  ν : Set p.B → ℕ
  mono : Monotone ν
  add : ∀ S T, ν (S ∪ T) ≤ ν S + ν T
  dom : ∀ S, ν S ≤ p.ρ S

variable {g : Graph} {r : ℕ} {p : Blocks g r} {n m K : ℕ}

theorem rhoProxy (p : Blocks g r) : Nonempty (Proxy p) :=
  ⟨⟨p.ρ,p.mono,p.subadd,fun _ => le_rfl⟩⟩

 

theorem privateMass (q : Proxy p) (Y : Fin n → g.V) (i : Fin n)
    (D : Set p.B) (c : ℕ) (sub : D ⊆ p.support (Y i))
    (large : K + n*c < q.ν D)
    (overlap : ∀ j, i ≠ j → q.ν (D ∩ p.support (Y j)) ≤ c) :
    K < p.ρ (p.kept (Set.range Y) (Y i)) ∧ ∀ j, i ≠ j → Y i ≠ Y j := by
  classical
  have distinct (j) (ne : i ≠ j) : Y i ≠ Y j := by
    intro eq
    have bound := overlap j ne
    rw [← eq,Set.inter_eq_self_of_subset_left sub] at bound
    have : c ≤ n*c := Nat.le_mul_of_pos_left c (by omega)
    omega
  refine ⟨?_,distinct⟩
  let bad (J : Finset (Fin n)) := {b | b ∈ D ∧ ∃ j ∈ J, b ∈ p.support (Y j)}
  have loss (J : Finset (Fin n)) (hi : i ∉ J) : q.ν (bad J) ≤ J.card*c := by
    induction J using Finset.induction_on with
    | empty =>
      have he : bad ∅ = ∅ := by ext; simp [bad]
      rw [he]
      exact (q.dom _).trans ((p.card _).trans (by simp))
    | @insert j J hj ih =>
      have ne : i ≠ j := fun e => hi (Finset.mem_insert.mpr (Or.inl e))
      have sub' : bad (insert j J) ⊆ bad J ∪ (D ∩ p.support (Y j)) := by
        rintro b ⟨hb,l,hl,hy⟩
        rcases Finset.mem_insert.mp hl with rfl|hl
        · exact Or.inr ⟨hb,hy⟩
        · exact Or.inl ⟨hb,l,hl,hy⟩
      rw [Finset.card_insert_of_notMem hj,Nat.succ_mul]
      exact (q.mono sub').trans ((q.add _ _).trans (Nat.add_le_add
        (ih fun h => hi (Finset.mem_insert_of_mem h)) (overlap _ ne)))
  let J := Finset.univ.erase i
  have low : q.ν (bad J) ≤ n*c :=
    (loss J (Finset.notMem_erase _ _)).trans
      (Nat.mul_le_mul_right _ (by simpa using Finset.card_le_univ J))
  have inc : D ⊆ p.kept (Set.range Y) (Y i) ∪ bad J := by
    intro b hb
    refine or_iff_not_imp_right.mpr fun hn => ⟨sub hb,?_⟩
    rintro _ ⟨j,rfl⟩ ne hy
    exact hn ⟨hb,j,Finset.mem_erase.mpr ⟨fun e => ne (congrArg Y e),Finset.mem_univ _⟩,hy⟩
  exact lt_of_not_ge fun h => large.not_ge ((q.mono inc).trans
    ((q.add _ _).trans (Nat.add_le_add ((q.dom _).trans h) low)))

 


structure SecondRecord (p : Blocks g r) (Y : Fin n → g.V) (i : Fin n) (K : ℕ) where
  A : Type
  J : p.B → Finset A
  hits : Fin n → Finset A
  avoid : Finset A
  active : Set p.B
  reserve : Set p.B
  penalty : ℕ
  u : ℕ
  l : ℕ
  rounds : ℕ
  earlier : i.val ≤ rounds
  avoidBound : avoid.card ≤ rounds*u
  hitsBound : ∀ j, j < i → (hits j).card ≤ l
  support : active ⊆ p.support (Y i)
  inReserve : ∀ b ∈ active, Disjoint (J b) avoid → b ∈ reserve
  record : ∀ j, j < i → ∀ b ∈ active, b ∈ p.support (Y j) → ¬ Disjoint (J b) (hits j)
  deletion : ∀ j, i < j → p.ρ (reserve ∩ p.support (Y j)) ≤ penalty
  many : ∀ D : Finset A, D.card ≤ rounds*(u+l) →
    K + n*penalty < p.ρ {b | b ∈ active ∧ Disjoint (J b) D}

theorem secondPrivate {Y : Fin n → g.V} {i : Fin n}
    (a : SecondRecord p Y i K) :
    K < p.ρ (p.kept (Set.range Y) (Y i)) ∧ ∀ j, i ≠ j → Y i ≠ Y j := by
  classical
  let E := Finset.univ.filter (fun j => j < i)
  have count : E.card ≤ a.rounds := by
    apply le_trans _ a.earlier
    rw [← Finset.card_range i.val]
    apply Finset.card_le_card_of_injOn Fin.val
    · exact fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
    · exact fun _ _ _ _ e => Fin.ext e
  let D := a.avoid ∪ E.biUnion a.hits
  have bound : D.card ≤ a.rounds*(a.u+a.l) := by
    rw [Nat.mul_add]
    apply (Finset.card_union_le _ _).trans
    refine Nat.add_le_add a.avoidBound (Finset.card_biUnion_le.trans ?_)
    apply (Finset.sum_le_card_nsmul _ _ _ (fun j hj =>
      a.hitsBound j (Finset.mem_filter.mp hj).2)).trans
    exact Nat.mul_le_mul_right _ count
  let S := {b | b ∈ a.active ∧ Disjoint (a.J b) D}
  let q : Proxy p := ⟨p.ρ,p.mono,p.subadd,fun _ => le_rfl⟩
  refine privateMass q Y i S a.penalty (fun _ h => a.support h.1) (a.many D bound) ?_
  intro j ne
  rcases lt_or_gt_of_ne ne with lt | gt
  · apply le_trans _ (a.deletion j lt)
    exact p.mono (fun b h => ⟨a.inReserve b h.1.1
      (h.1.2.mono_right Finset.subset_union_left),h.2⟩)
  · have empty : S ∩ p.support (Y j) = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro b ⟨⟨hb,hd⟩,hy⟩
      apply a.record j gt b hb hy
      exact hd.mono_right ((Finset.subset_biUnion_of_mem a.hits
        (show j ∈ E from Finset.mem_filter.mpr ⟨Finset.mem_univ _,gt⟩)).trans
          Finset.subset_union_right)
    rw [empty]
    exact (p.card ∅).trans (by simp)

 



structure RoundData (p : Blocks g r) (n m K : ℕ) where
  block : p.B
  position : Fin r
  leaf : Fin n → Prop
  owner : Fin n → Fin m
  ordered : ∀ i j, i < j → leaf j → leaf i ∧ owner i ≤ owner j
  top : Finset p.B
  pool : Fin m → Finset p.B
  value : Fin n → p.B → g.V
  fixed : ∀ i, ¬ leaf i → ∀ b b', value i b = value i b'
  rows : ∀ i b, b ∈ pool (owner i) → value i b ∈ p.X
  touch : ∀ i, leaf i → ∀ b ∈ pool (owner i), g.G.Adj (value i b) (p.pos (b,position))
  A : Type
  J : p.B → Finset A
  tag : Fin n → p.B → Finset A
  exceptions : Fin n → g.V → Finset A
  nonempty : ∀ b, (J b).Nonempty
  spread : ∀ a, ∀ b ∈ pool a, ∀ c ∈ pool a, b ≠ c → Disjoint (J b) (J c)
  tagSub : ∀ i, leaf i → ∀ b ∈ pool (owner i), tag i b ⊆ J b
  record : ∀ i, leaf i → ∀ b ∈ pool (owner i), ∀ c, (c ∈ top ∨ ∃ a, c ∈ pool a) →
    c ∈ p.support (value i b) → ¬ Disjoint (tag i b) (J c)
  v : ℕ
  u : ℕ
  width : ∀ b, (J b).card ≤ v
  narrow : ∀ i y, (exceptions i y).card ≤ u
  room : ∀ a, top.card*v + m*v + n*n*u < (pool a).card

namespace RoundData
variable (a : RoundData p n m K)

def chosen (f : Fin m → p.B) (i : Fin n) := a.value i (f (a.owner i))

 


def Kinds : Prop :=
  (∃ (q : Proxy p) (c : ℕ),
    (∀ i, a.leaf i → ∀ b ∈ a.pool (a.owner i),
      K + n*c < q.ν (p.support (a.value i b))) ∧
    (∀ i j, i < j → a.leaf i → ∀ b ∈ a.pool (a.owner i), ∀ b' ∈ a.pool (a.owner j),
      Disjoint (a.tag i b) (a.exceptions i (a.value j b')) →
      q.ν (p.support (a.value i b) ∩ p.support (a.value j b')) ≤ c) ∧
    (∀ i j, i < j → a.leaf i → a.leaf j → a.owner i = a.owner j →
      ∀ b ∈ a.pool (a.owner i), Disjoint (a.tag i b) (a.exceptions i (a.value j b)))) ∨
  (∀ f, (∀ b, f b ∈ a.pool b) → ∀ i, a.leaf i →
      Nonempty (SecondRecord p (a.chosen f) i K))

structure Good (f : Fin m → p.B) : Prop where
  member : ∀ b, f b ∈ a.pool b
  separate : ∀ b c, b ≠ c → Disjoint (a.J (f b)) (a.J (f c))
  top : ∀ b c, c ∈ a.top → Disjoint (a.J (f b)) (a.J c)
  test : ∀ i j, i < j → a.leaf i → (a.leaf j → a.owner i ≠ a.owner j) →
    Disjoint (a.tag i (f (a.owner i))) (a.exceptions i (a.chosen f j))

open scoped Classical in
noncomputable def blocked (b : Fin m) (f : Fin m → p.B) : Finset a.A :=
  a.top.biUnion a.J ∪
    (Finset.univ.filter fun c => b < c).biUnion (fun c => a.J (f c)) ∪
    (Finset.univ.filter fun ij : Fin n × Fin n =>
      ¬ a.leaf ij.2 ∨ b < a.owner ij.2).biUnion
        (fun ij => a.exceptions ij.1 (a.chosen f ij.2))

theorem sizeUnion {A I : Type} (D : Finset I) (L : I → Finset A) [DecidableEq A]
    (b : ℕ) (width : ∀ x, (L x).card ≤ b) :
    (D.biUnion L).card ≤ D.card*b :=
  Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _ _ (fun i _ => width i)).trans
    (by simp))

theorem blockedSmall (b : Fin m) (f : Fin m → p.B) :
    (a.blocked b f).card < (a.pool b).card := by
  classical
  unfold blocked
  apply lt_of_le_of_lt _ (a.room b)
  apply (Finset.card_union_le _ _).trans
  refine Nat.add_le_add ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (sizeUnion _ _ _ a.width) ?_)) ?_
  · apply (sizeUnion _ _ a.v (fun c => a.width (f c))).trans
    exact Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans (by simp))
  · apply (sizeUnion _ _ a.u (fun ij => a.narrow _ _)).trans
    exact Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans (by simp))

theorem suffix (b : Fin m) (f f' : Fin m → p.B) (h : ∀ j, b < j → f j = f' j) :
    a.blocked b f = a.blocked b f' := by
  classical
  unfold blocked
  congr 1
  · congr 1
    apply Finset.biUnion_congr rfl
    intro c hc
    rw [h c (Finset.mem_filter.mp hc).2]
  · apply Finset.biUnion_congr rfl
    intro ij hij
    unfold chosen
    rcases (Finset.mem_filter.mp hij).2 with hn | lt
    · rw [a.fixed ij.2 hn (f (a.owner ij.2)) (f' (a.owner ij.2))]
    · rw [h _ lt]

theorem select : ∃ f, a.Good f := by
  classical
  let : Nonempty p.B := ⟨a.block⟩
  obtain ⟨f,h⟩ := reversePools a.pool a.J a.blocked a.spread
    (fun b f _ => a.blockedSmall b f) a.suffix
  have dis (b c : Fin m) (lt : b < c) : Disjoint (a.J (f b)) (a.J (f c)) := by
    apply (h b).2.mono_right
    unfold blocked
    exact (Finset.subset_biUnion_of_mem (fun c => a.J (f c))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ c,lt⟩)).trans
        (Finset.subset_union_right.trans Finset.subset_union_left)
  refine ⟨f,fun b => (h b).1,?_,?_,?_⟩
  · intro b c ne
    exact (lt_or_gt_of_ne ne).elim (dis b c) (fun lt => (dis c b lt).symm)
  · intro b c hc
    apply (h b).2.mono_right
    unfold blocked
    exact (Finset.subset_biUnion_of_mem a.J hc).trans
      (Finset.subset_union_left.trans Finset.subset_union_left)
  · intro i j lt hi ne
    have keep : ¬ a.leaf j ∨ a.owner i < a.owner j :=
      or_iff_not_imp_left.mpr fun nn => lt_of_le_of_ne (a.ordered i j lt (not_not.mp nn)).2
        (ne (not_not.mp nn))
    apply Disjoint.mono (a.tagSub i hi _ (h _).1) _ (h (a.owner i)).2
    unfold blocked
    apply Finset.Subset.trans _ Finset.subset_union_right
    exact Finset.subset_biUnion_of_mem (fun ij => a.exceptions ij.1 (a.chosen f ij.2))
      (show (i,j) ∈ (Finset.univ.filter fun ij : Fin n × Fin n =>
        ¬ a.leaf ij.2 ∨ a.owner i < a.owner ij.2) from
       Finset.mem_filter.mpr ⟨Finset.mem_univ (i,j),keep⟩)

theorem protects (kind : a.Kinds) {f} (good : a.Good f) (i) (hi : a.leaf i) :
    K < p.ρ (p.kept (Set.range (a.chosen f)) (a.chosen f i)) ∧
      ∀ j, i ≠ j → a.chosen f i ≠ a.chosen f j := by
  rcases kind with ⟨q,c,large,small,siblings⟩ | second
  · have bound (j l : Fin n) (lt : j < l) (hj : a.leaf j) :
        q.ν (p.support (a.chosen f j) ∩ p.support (a.chosen f l)) ≤ c := by
      apply small j l lt hj _ (good.member _) _ (good.member _)
      by_cases sib : a.leaf l ∧ a.owner j = a.owner l
      · rw [← sib.2]
        exact siblings j l lt hj sib.1 sib.2 _ (good.member _)
      · exact good.test j l lt hj fun hl same => sib ⟨hl,same⟩
    apply privateMass q _ _ _ c (Set.Subset.refl _) (large i hi _ (good.member _))
    intro j ne
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact bound i j lt hi
    · rw [Set.inter_comm]
      exact bound j i gt (a.ordered j i gt hi).1
  · obtain ⟨b⟩ := second f good.member i hi
    exact secondPrivate b

theorem exclusive {f} (good : a.Good f) (i) (hi : a.leaf i) (b) :
    g.G.Adj (a.chosen f i) (p.pos (f b,a.position)) ↔ a.owner i = b := by
  constructor
  · intro h
    by_contra ne
    exact a.record i hi _ (good.member _) _ (Or.inr ⟨b,good.member b⟩)
      ⟨a.position,h⟩ ((good.separate _ _ ne).mono_left (a.tagSub i hi _ (good.member _)))
  · rintro rfl
    exact a.touch i hi _ (good.member _)

theorem missesTop {f} (good : a.Good f) (i) (hi : a.leaf i) (b) (hb : b ∈ a.top) :
    b ∉ p.support (a.chosen f i) := fun h =>
  a.record i hi _ (good.member _) b (Or.inl hb) h
    ((good.top _ b hb).mono_left (a.tagSub i hi _ (good.member _)))

theorem injective {f} (good : a.Good f) : Function.Injective f := by
  intro i j eq
  by_contra ne
  obtain ⟨x,hx⟩ := a.nonempty (f i)
  exact Finset.disjoint_left.mp (good.separate i j ne) hx (by rw [← eq]; exact hx)

theorem outsideTop {f} (good : a.Good f) (b) : f b ∉ a.top := by
  intro hb
  obtain ⟨x,hx⟩ := a.nonempty (f b)
  exact Finset.disjoint_left.mp (good.top _ _ hb) hx hx

 

abbrev Slot := Fin n ⊕ (↥a.top ⊕ Fin m)

def edgeBlock (i : Fin n) : (↥a.top ⊕ Fin m) → Prop
  | .inl b => ¬ a.leaf i ∧ g.G.Adj (a.value i a.block) (p.pos (b.val,a.position))
  | .inr b => (a.leaf i ∧ a.owner i = b) ∨ (¬ a.leaf i ∧
      ∀ z ∈ a.pool b, g.G.Adj (a.value i a.block) (p.pos (z,a.position)))

def edge : a.Slot → a.Slot → Prop
  | .inl i, .inl j => ¬ a.leaf i ∧ ¬ a.leaf j ∧ g.G.Adj (a.value i a.block) (a.value j a.block)
  | .inl i, .inr b => a.edgeBlock i b
  | .inr b, .inl i => a.edgeBlock i b
  | .inr _, .inr _ => False

def placed (f : Fin m → p.B) : (↥a.top ⊕ Fin m) → p.B
  | .inl b => b.val
  | .inr b => f b

def realize (f : Fin m → p.B) : a.Slot → g.V
  | .inl i => a.chosen f i
  | .inr b => p.pos (a.placed f b,a.position)

 

structure Template (d h : ℕ) where
  code : Addr d h ↪ a.Slot
  shape : ∀ x y, a.edge (code x) (code y) ↔ (Full d h).Adj x y
  leaves : ∀ x : Addr d h, x.val.length = h → ∃ i, a.leaf i ∧ code x = .inl i
  oldDistinct : ∀ i j, ¬ a.leaf i → ¬ a.leaf j → a.value i a.block = a.value j a.block → i = j
  oldContacts : ∀ i, ¬ a.leaf i → ∀ b z, z ∈ a.pool b →
    g.G.Adj (a.value i a.block) (p.pos (z,a.position)) →
    ∀ z' ∈ a.pool b, g.G.Adj (a.value i a.block) (p.pos (z',a.position))

theorem realizeInj {d h} (t : a.Template d h) (kind : a.Kinds) {f} (good : a.Good f) :
    Function.Injective (a.realize f) := by
  have pinj : Function.Injective (a.placed f) := by
    rintro (b|b) (c|c) e
    · exact congrArg Sum.inl (Subtype.ext e)
    · exact (a.outsideTop good c ((show b.val = f c from e) ▸ b.property)).elim
    · exact (a.outsideTop good b ((show f b = c.val from e).symm ▸ c.property)).elim
    · exact congrArg Sum.inr (a.injective good e)
  have row (i) : a.chosen f i ∈ p.X := a.rows i _ (good.member _)
  rintro (i|b) (j|c) e
  · apply congrArg Sum.inl
    change a.chosen f i = a.chosen f j at e
    by_cases hi : a.leaf i
    · exact by_contra fun ne => (a.protects kind good i hi).2 j ne e
    by_cases hj : a.leaf j
    · exact by_contra fun ne => (a.protects kind good j hj).2 i (Ne.symm ne) e.symm
    apply t.oldDistinct i j hi hj
    exact (a.fixed i hi _ _).trans (e.trans (a.fixed j hj _ _))
  · have hr : a.realize f (.inr c) ∈ p.X := by rw [← e]; exact row i
    exact (p.outside _ hr).elim
  · have hr : a.realize f (.inr b) ∈ p.X := by rw [e]; exact row j
    exact (p.outside _ hr).elim
  · exact congrArg Sum.inr (pinj (congrArg Prod.fst (p.pos.injective e)))

theorem contacts {d h} (t : a.Template d h) {f} (good : a.Good f) (i b) :
    g.G.Adj (a.chosen f i) (p.pos (a.placed f b,a.position)) ↔ a.edgeBlock i b := by
  cases b with
  | inl b =>
    by_cases hi : a.leaf i
    · exact iff_of_false (fun e => a.missesTop good i hi b b.property ⟨a.position,e⟩)
        (fun h => h.1 hi)
    · simp only [edgeBlock,placed,chosen,hi,not_false_eq_true,true_and,
        a.fixed i hi (f (a.owner i)) a.block]
  | inr b =>
    by_cases hi : a.leaf i
    · simpa only [edgeBlock,placed,hi,true_and,not_true_eq_false,false_and,or_false]
        using a.exclusive good i hi b
    · simp only [edgeBlock,placed,chosen,hi,not_false_eq_true,true_and,false_and,false_or,
        a.fixed i hi (f (a.owner i)) a.block]
      exact ⟨t.oldContacts i hi _ _ (good.member _),fun hp => hp _ (good.member _)⟩

theorem build {d h} (t : a.Template d h) (kind : a.Kinds) {f} (good : a.Good f)
    (deletion : ∀ i j, Sum.inl i ∈ Set.range t.code → Sum.inl j ∈ Set.range t.code →
      a.leaf i → ¬ g.G.Adj (a.chosen f i) (a.chosen f j)) : p.Result d h K := by
  let z := a.realize f ∘ t.code
  have edgeOk (x y : a.Slot) (hx : x ∈ Set.range t.code) (hy : y ∈ Set.range t.code) :
      g.G.Adj (a.realize f x) (a.realize f y) ↔ a.edge x y := by
    cases x <;> cases y
    case inl.inl i j =>
      by_cases hi : a.leaf i
      · exact iff_of_false (deletion i j hx hy hi) (fun he => he.1 hi)
      by_cases hj : a.leaf j
      · exact iff_of_false (fun he => deletion j i hy hx hj he.symm) (fun he => he.2.1 hj)
      simp only [edge,realize,chosen,hi,hj,not_false_eq_true,true_and,
        a.fixed i hi (f (a.owner i)) a.block,a.fixed j hj (f (a.owner j)) a.block]
    case inl.inr i b => exact a.contacts t good i b
    case inr.inl b i => exact ⟨fun e => (a.contacts t good i b).mp e.symm,fun e => ((a.contacts t good i b).mpr e).symm⟩
    case inr.inr b c => exact iff_of_false (p.independent _ _ _) id
  let e : Full d h ↪g g.G := ⟨⟨z,(a.realizeInj t kind good).comp t.code.injective⟩,
    fun {x y} => (edgeOk _ _ ⟨x,rfl⟩ ⟨y,rfl⟩).trans (t.shape x y)⟩
  have inc : Set.range e ∩ p.X ⊆ Set.range (a.chosen f) := by
    rintro _ ⟨⟨x,rfl⟩,hx⟩
    change a.realize f (t.code x) ∈ p.X at hx
    change a.realize f (t.code x) ∈ _
    cases hcode : t.code x with
    | inl i => exact ⟨i,rfl⟩
    | inr b =>
      rw [hcode] at hx
      exact (p.outside _ hx).elim
  refine ⟨a.position,e,?_,?_⟩
  · intro x
    change a.realize f (t.code x) ∈ p.X ∨ ∃ b, a.realize f (t.code x) = _
    cases t.code x with
    | inl i => exact Or.inl (a.rows i _ (good.member _))
    | inr b => exact Or.inr ⟨a.placed f b,rfl⟩
  · intro x hx
    obtain ⟨i,hi,he⟩ := t.leaves x hx
    have eq : e x = a.chosen f i := congrArg (a.realize f) he
    rw [eq]
    exact ⟨a.rows i _ (good.member _),lt_of_lt_of_le (a.protects kind good i hi).1
      (p.mono fun _ hb => ⟨hb.1,fun y hy => hb.2 y (inc hy)⟩)⟩

 

def starShape {d : ℕ} (one : m = 1) (all : ∀ i, a.leaf i) (e : Fin d ↪ Fin n) :
    a.Template d 1 := by
  let b : Fin m := ⟨0,by omega⟩
  let code : Addr d 1 → a.Slot := fun x =>
    x.val.head?.elim (.inr (.inr b)) (fun j => .inl (e j))
  have unique (i : Fin n) : a.owner i = b := Fin.ext (by omega)
  have inj : Function.Injective code := by
    intro x y h
    rcases heightOneCases x with rfl|⟨i,rfl⟩ <;> rcases heightOneCases y with rfl|⟨j,rfl⟩
    · rfl
    · simp [code,root,tip] at h
    · simp [code,root,tip] at h
    · exact congrArg tip (e.injective (Sum.inl.inj h))
  refine ⟨⟨code,inj⟩,?_,?_,fun i _ hn => (hn (all i)).elim,fun i hn => (hn (all i)).elim⟩
  · intro x y
    change a.edge (code x) (code y) ↔ _
    rcases heightOneCases x with rfl|⟨i,rfl⟩ <;> rcases heightOneCases y with rfl|⟨j,rfl⟩
    · exact iff_of_false id ((Full d 1).loopless.irrefl _)
    · exact iff_of_true (Or.inl ⟨all _,unique _⟩) (Or.inr ⟨j,rfl⟩)
    · exact iff_of_true (Or.inl ⟨all _,unique _⟩) (Or.inl ⟨i,rfl⟩)
    · exact iff_of_false (fun h => h.1 (all _)) (by simp [tip,Full])
  · intro x hx
    rcases heightOneCases x with rfl|⟨i,rfl⟩
    · simp [root] at hx
    · exact ⟨e i,all _,rfl⟩

theorem heightOne {d k : ℕ} (one : m = 1) (all : ∀ i, a.leaf i)
    (clique : g.G.cliqueNum ≤ k) (big : (k+d).choose k ≤ n)
    (kind : a.Kinds) : p.Result (d+1) 1 K := by
  classical
  obtain ⟨f,good⟩ := a.select
  have inj : Function.Injective (a.chosen f) := by
    intro i j e
    exact by_contra fun ne => (a.protects kind good i (all i)).2 j ne e
  let S := Finset.univ.image (a.chosen f)
  have size : S.card = n := by simp [S,Finset.card_image_of_injective _ inj]
  rcases ramsey g.G S k d (by rw [size]; exact big) with ⟨A,_,hc⟩|⟨A,hA,hc,ind⟩
  · exact False.elim <| ((clique_iff _ _).mp clique) A hc
  have pick (x : A) : ∃ j, a.chosen f j = x.val := by
    obtain ⟨j,_,e⟩ := Finset.mem_image.mp (hA x.property)
    exact ⟨j,e⟩
  choose row hrow using pick
  have ri : Function.Injective row := fun x y e =>
    Subtype.ext ((hrow x).symm.trans ((congrArg (a.chosen f) e).trans (hrow y)))
  let u : A ≃ Fin (d+1) := Fintype.equivFinOfCardEq (by simpa using hc)
  let e := u.symm.toEmbedding.trans (⟨row,ri⟩ : A ↪ Fin n)
  let t := a.starShape one all e
  have used (i) (hi : Sum.inl i ∈ Set.range t.code) : a.chosen f i ∈ A := by
    obtain ⟨x,hx⟩ := hi
    rcases heightOneCases x with rfl|⟨j,rfl⟩
    · change Sum.inr _ = Sum.inl i at hx
      contradiction
    · have he : row (u.symm j) = i := Sum.inl.inj hx
      rw [← he,hrow]
      exact (u.symm j).property
  apply a.build t kind good
  intro i j hi hj _ adj
  exact (g.G.isIndepSet_iff.mp ind) (used i hi) (used j hj) adj.ne adj

theorem higher {d h : ℕ} (t : a.Template d (h+2)) (kind : a.Kinds)
    (deletion : ∀ i j, a.leaf i → ∀ b ∈ a.pool (a.owner i), ∀ c ∈ a.pool (a.owner j),
      ¬ g.G.Adj (a.value i b) (a.value j c)) : p.Result d (h+2) K := by
  obtain ⟨f,good⟩ := a.select
  exact a.build t kind good fun i j _ _ hi => deletion i j hi _ (good.member _) _ (good.member _)
end RoundData

 

structure FailedC (F : Graph → Prop) (d h r σ K : ℕ) (w : ℕ → ℕ) where
  g : ℕ → Graph
  member : ∀ i, F (g i)
  p : ∀ i, Blocks (g i) r
  reg : ∀ i, (p i).Regular σ w
  large : ∀ i, i < χ (g i).G (p i).X
  support : ∀ i, ∀ x ∈ (p i).X, i < (p i).ρ ((p i).support x)
  fails : ∀ i, ¬ (p i).Result d h K

namespace FailedC
variable {F : Graph → Prop} {d h σ : ℕ} {w : ℕ → ℕ}
    (s : FailedC F d h r σ K w)

 

def Escape : Prop :=
  ∀ a t e E : ℕ, ∃ n, ∀ i (W : Set (s.p i).B) (U : Set (s.g i).V), U ⊆ (s.p i).X →
    (∀ x ∈ U, n < (s.p i).ρ (W ∩ (s.p i).support x)) →
    ∀ {A : Type} (J : (s.p i).B → Finset A), (∀ b, (J b).card ≤ a) →
    (∀ z, (s.p i).κ {b | b ∈ W ∧ z ∈ J b} U ≤ e) →
    χ (s.g i).G {x | x ∈ U ∧ ∃ D : Finset A, D.card ≤ t ∧
      (s.p i).ρ {b | b ∈ W ∩ (s.p i).support x ∧ Disjoint (J b) D} ≤ E} ≤ n

theorem escape (her : ∀ g, F g → ∀ S, F (g.sub S))
    (v : Vertex F h) (hd : 2 ≤ d) (hr : 0 < r) : s.Escape := by
  intro a t e E
  obtain ⟨n,hn⟩ := avoidance her v hd r a t e E σ K hr w
  exact ⟨n,fun i => hn _ (s.member i) _ (s.reg i) (s.fails i)⟩
end FailedC

 



structure ExtractRounds (F : Graph → Prop) (k : ℕ) : Prop where
  star : ∀ d : ℕ, 2 ≤ d+1 → ∀ r : ℕ, 0 < r → ∀ σ K w,
    ∀ s : FailedC F (d+1) 1 r σ K w, s.Escape → Vertex F 1 → Cover F 0 →
      ∃ i n, (k+d).choose k ≤ n ∧
        ∃ a : RoundData (s.p i) n 1 K, (∀ j, a.leaf j) ∧ a.Kinds
  higher : ∀ h d : ℕ, 2 ≤ d → ∀ r : ℕ, 0 < r → ∀ σ K w,
    ∀ s : FailedC F d (h+2) r σ K w, s.Escape →
      Vertex F (h+2) → Vertex F h → Cover F (h+1) → Cover F h →
      ∃ i n m, ∃ a : RoundData (s.p i) n m K, a.Kinds ∧
        Nonempty (a.Template d (h+2)) ∧
        ∀ j l, a.leaf j → ∀ b ∈ a.pool (a.owner j), ∀ c ∈ a.pool (a.owner l),
          ¬ (s.g i).G.Adj (a.value j b) (a.value l c)

theorem coverSequence {F : Graph → Prop} {h : ℕ}
    (her : ∀ g, F g → ∀ S, F (g.sub S)) (v : Vertex F h)
    (stop : ∀ d : ℕ, 2 ≤ d → ∀ r : ℕ, 0 < r → ∀ σ K w,
      ∀ s : FailedC F d h r σ K w, s.Escape → False) : Cover F h := by
  classical
  intro d hd r hr σ K w
  by_contra! bad
  choose g member p reg large support fails using bad
  let s : FailedC F d h r σ K w := ⟨g,member,p,reg,large,support,fails⟩
  exact stop d hd r hr σ K w s (s.escape her v hd hr)

theorem coverFirst {F : Graph → Prop} {k : ℕ}
    (her : ∀ g, F g → ∀ S, F (g.sub S))
    (clique : ∀ g, F g → g.G.cliqueNum ≤ k)
    (ex : ExtractRounds F k) (v : Vertex F 1) (c : Cover F 0) : Cover F 1 := by
  apply coverSequence her v
  intro d hd r hr σ K w s esc
  cases d with
  | zero => omega
  | succ d =>
    obtain ⟨i,n,big,a,all,kind⟩ := ex.star d hd r hr σ K w s esc v c
    exact s.fails i (a.heightOne rfl all (clique _ (s.member i)) big kind)

theorem coverHigher {F : Graph → Prop} {k : ℕ}
    (her : ∀ g, F g → ∀ S, F (g.sub S)) (ex : ExtractRounds F k)
    (h : ℕ) (v : Vertex F (h+2)) (v' : Vertex F h)
    (c : Cover F (h+1)) (c' : Cover F h) : Cover F (h+2) := by
  apply coverSequence her v
  intro d hd r hr σ K w s esc
  obtain ⟨i,n,m,a,kind,⟨t⟩,del⟩ := ex.higher h d hd r hr σ K w s esc v v' c c'
  exact s.fails i (a.higher t kind del)

theorem stepsFromRounds {W : Type} {T : SimpleGraph W} {k F β}
    (a : Normal T k F β) (ex : ExtractRounds F k)
    (vertex : ∀ h, Cover F (h+1) → Vertex F (h+2)) : Steps F :=
  ⟨vertex,coverFirst a.hereditary a.clique ex,coverHigher a.hereditary ex⟩
end GS
