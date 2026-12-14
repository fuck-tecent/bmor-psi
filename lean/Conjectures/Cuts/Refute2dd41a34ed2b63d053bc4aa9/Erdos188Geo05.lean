import Conjectures.Cuts.Refute2dd41a34ed2b63d053bc4aa9.Erdos188Geo04




/-! Local clopen cuts in the unit-direction chart, and exclusion of
    isolated mixed charge. Only spatial predicates inside one chart are
    used; different sheets of the angular lift are never identified. -/
namespace Erdos188.Mixed.Coordinates




variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {p q z : State R} {s u : Nat → State R} {S U V : State R → Prop}
variable {x y a b : R}

def Within (r x y : R) := x-r < y ∧ y < x+r

def Close (r : R) (p q : State R) : Prop :=
  Within r p.1.1 q.1.1 ∧ Within r p.1.2 q.1.2 ∧
  Within r p.2.1 q.2.1 ∧ Within r p.2.2 q.2.2

def ClosedSet (S : State R → Prop) :=
  ∀ s p, StateLim s p → (∀ n, S (s n)) → S p

def CompactSet (S : State R → Prop) :=
  ∀ s : Nat → State R, (∀ n, S (s n)) →
    ∃ σ, Later σ ∧ ∃ p, S p ∧ StateLim (fun n => s (σ n)) p

def RelativeOpen (S H : State R → Prop) :=
  ∀ s p, StateLim s p → (∀ n, S (s n)) → H p → Tail (fun n => H (s n))

structure CompactOpenIn (S H : State R → Prop) : Prop where
  inside : ∀ p, H p → S p
  compact : CompactSet H
  rel : RelativeOpen S H

theorem Within.symm (h : Within a x y) : Within a y x := by unfold Within at *; grind

theorem Within.step {w : R} (h : Within a x y) (k : Within b y w) :
    Within (a+b) x w := by unfold Within at *; grind

theorem Within.widen (h : Within a x y) (k : a ≤ b) : Within b x y := by
  unfold Within at *; grind

theorem Close.self (p : State R) (r : 0 < a) : Close a p p := by
  unfold Close Within; grind

theorem Close.symm (h : Close a p q) : Close a q p :=
  ⟨h.1.symm,h.2.1.symm,h.2.2.1.symm,h.2.2.2.symm⟩

theorem Close.step (h : Close a p q) (k : Close b q z) : Close (a+b) p z :=
  ⟨h.1.step k.1,h.2.1.step k.2.1,h.2.2.1.step k.2.2.1,h.2.2.2.step k.2.2.2⟩

theorem Close.widen (h : Close a p q) (k : a ≤ b) : Close b p q :=
  ⟨h.1.widen k,h.2.1.widen k,h.2.2.1.widen k,h.2.2.2.widen k⟩

omit [IsStrictOrderedRing R] in
theorem StateLim.near (h : StateLim s p) (r : R) (rp : 0 < r) :
    Tail (fun i => Close r p (s i)) :=
  (h.x r rp).both ((h.y r rp).both ((h.v r rp).both (h.w r rp)))

omit [IsStrictOrderedRing R] in
theorem of_near (h : ∀ r : R, 0 < r → Tail (fun i => Close r p (s i))) : StateLim s p :=
  ⟨fun _ r => (h _ r).map (fun _ z => z.1),fun _ r => (h _ r).map (fun _ z => z.2.1),
   fun _ r => (h _ r).map (fun _ z => z.2.2.1),fun _ r => (h _ r).map (fun _ z => z.2.2.2)⟩

omit [IsStrictOrderedRing R] in
theorem StateLim.subseq {σ : Nat → Nat} (h : StateLim s p) (w : Later σ) :
    StateLim (fun i => s (σ i)) p :=
  ⟨h.x.subseq w,h.y.subseq w,h.v.subseq w,h.w.subseq w⟩

theorem StateLim.unique (h : StateLim s p) (k : StateLim s q) : p = q :=
  Prod.ext (Prod.ext (h.x.unique k.x) (h.y.unique k.y)) (Prod.ext (h.v.unique k.v) (h.w.unique k.w))

theorem StateLim.transfer (h : StateLim s p) {r : Nat → R} (zero : Lim r 0)
    (bound : ∀ i, Close (r i) (s i) (u i)) : StateLim u p := by
  apply of_near
  intro ε e
  have half : 0 < ε/2 := by grind
  apply ((h.near _ half).both (zero.below _ half)).map
  intro i a
  exact (a.1.step (bound i)).widen (by grind)

theorem state_const (p : State R) : StateLim (fun _ => p) p :=
  ⟨Lim.const _,Lim.const _,Lim.const _,Lim.const _⟩

theorem StateOpen.ball (complete : Complete R) (h : StateOpen U) (hp : U p) :
    ∃ r : R, 0 < r ∧ ∀ q, Close r p q → U q := by
  apply Classical.byContradiction
  intro bad
  let t := basicScale complete
  have choose (n) : ∃ q, Close (t.val n) p q ∧ ¬U q := by
    apply Classical.byContradiction
    intro no
    exact bad ⟨_,t.pos n,fun q hq => Classical.byContradiction (fun x => no ⟨q,hq,x⟩)⟩
  let Q := fun n => Classical.choose (choose n)
  have prop (n) : Close (t.val n) p (Q n) ∧ ¬ U (Q n) := Classical.choose_spec (choose n)
  have a := (state_const p).transfer (u:=Q) t.null (fun i => (prop i).1)
  obtain ⟨n,q⟩ := (h _ hp _ a).pick
  exact (prop n).2 q

theorem tail_of_no_subseq {A : Nat → Prop}
    (h : ∀ σ, Later σ → (∀ n, ¬A (σ n)) → False) : Tail A := by
  apply Classical.byContradiction
  intro bad
  have choose (n) : ∃ k, n ≤ k ∧ ¬A k := by
    apply Classical.byContradiction
    intro no
    exact bad ⟨n,fun k a => Classical.byContradiction (fun b => no ⟨k,a,b⟩)⟩
  exact h (fun n => Classical.choose (choose n))
    (fun i => (Classical.choose_spec (choose i)).1) (fun i => (Classical.choose_spec (choose i)).2)

omit [IsStrictOrderedRing R] in
theorem ClosedSet.event (h : ClosedSet S) (a : StateLim s p) (k : Tail fun i => S (s i)) :
    S p := by
  obtain ⟨n,hk⟩ := k
  exact h _ p (a.subseq (σ:=fun i => i+n) (fun i => Nat.le_add_right i n)) (fun i => hk (i+n) (Nat.le_add_left _ _))

theorem CompactSet.closed (h : CompactSet S) : ClosedSet S := by
  intro s p l k
  obtain ⟨_,e,q,m,c⟩ := h s k
  exact (c.unique (l.subseq e)) ▸ m

omit [IsStrictOrderedRing R] in
theorem CompactSet.subset (h : CompactSet S) (k : ClosedSet U) (m : ∀ p, U p → S p) :
    CompactSet U := by
  intro s l
  obtain ⟨σ,e,p,_,c⟩ := h s (fun i => m _ (l i))
  exact ⟨σ,e,p,k _ _ c (fun i => l _),c⟩


theorem bounded_subsequence (complete : Complete R) (f : Nat → R)
    (r : R) (rp : 0 < r) (a : R) (h : ∀ i, Within r a (f i)) :
    ∃ σ : Nat → Nat, Later σ ∧ ∃ x, Lim (fun n => f (σ n)) x := by
  have b (i) : -1 ≤ (f i-a)*r⁻¹ ∧ (f i-a)*r⁻¹ ≤ 1 := by
    have hi := h i
    unfold Within at hi
    have l := (Erdos188.OrderFacts.rule_lt_mul_inv_iff_mul_lt (-1) (f i-a) rp).mpr (by grind)
    have u := (Erdos188.OrderFacts.rule_mul_inv_lt_iff_lt_mul (f i-a) 1 rp).mpr (by grind)
    grind
  obtain ⟨σ,w,x,k⟩ := subsequence complete _ b
  refine ⟨σ,w,x*r+a,?_⟩
  apply ((k.mul (Lim.const r)).add (Lim.const a)).same
  intro n
  grind

theorem compact_of_bounded (complete : Complete R)
    (h : ClosedSet S) (p : State R) (r : R) (rp : 0 < r)
    (b : ∀ q, S q → Close r p q) : CompactSet S := by
  intro f hf
  have z n := b _ (hf n)
  obtain ⟨s,hs,a,A⟩ := bounded_subsequence complete (fun n => (f n).1.1)
    r rp p.1.1 (fun n => (z n).1)
  obtain ⟨t,ht,b,B⟩ := bounded_subsequence complete (fun n => (f (s n)).1.2)
    r rp p.1.2 (fun n => (z _).2.1)
  obtain ⟨u,hu,c,C⟩ := bounded_subsequence complete (fun n => (f (s (t n))).2.1)
    r rp p.2.1 (fun n => (z _).2.2.1)
  obtain ⟨v,hv,d,D⟩ := bounded_subsequence complete (fun n => (f (s (t (u n)))).2.2)
    r rp p.2.2 (fun n => (z _).2.2.2)
  have l : StateLim (fun n => f (s (t (u (v n))))) ((a,b),(c,d)) :=
    ⟨A.subseq (ht.comp (hu.comp hv)),B.subseq (hu.comp hv),C.subseq hv,D⟩
  exact ⟨_,hs.comp (ht.comp (hu.comp hv)),_,h _ _ l (fun n => hf _),l⟩

theorem compact_gap (complete : Complete R)
    (left : CompactSet U) (right : ClosedSet V)
    (apart : ∀ z, U z → V z → False) :
    ∃ r, 0 < r ∧ ∀ p q, U p → V q → ¬ Close r p q := by
  apply Classical.byContradiction
  intro bad
  let t := basicScale complete
  have pick n : ∃ z : State R × State R, U z.1 ∧ V z.2 ∧ Close (t.val n) z.1 z.2 := by
    apply Classical.byContradiction
    intro no
    exact bad ⟨_,t.pos n,fun p q u v d => no ⟨(p,q),u,v,d⟩⟩
  let A := fun n => (Classical.choose (pick n)).1
  let B := fun n => (Classical.choose (pick n)).2
  have h n : U (A n) ∧ V (B n) ∧ Close (t.val n) (A n) (B n) := Classical.choose_spec (pick n)
  obtain ⟨σ,e,z,l,k⟩ := left A (fun n => (h n).1)
  have m := k.transfer (u:=fun n => B (σ n)) (t.null.subseq e) (fun i => (h _).2.2)
  exact apart _ l (right _ _ m (fun _ => (h _).2.1))


/-- Finite chains of hops of size strictly less than a. -/
inductive Reach (S : State R → Prop) (p : State R) (a : R) : State R → Prop
  | here (h : S p) : Reach S p a p
  | hop {x y : State R} (path : Reach S p a x) (next : S y) (step : Close a x y) : Reach S p a y

def ClassAt (S : State R → Prop) (p : State R) (q : State R) :=
  ∀ a, 0 < a → Reach S p a q

omit [IsStrictOrderedRing R] in
theorem Reach.mem (h : Reach S p a q) : S q := by
  cases h with
  | here h => exact h
  | hop _ h _ => exact h

theorem Reach.widen (h : Reach S p a q) (lt : a ≤ b) : Reach S p b q := by
  induction h with
  | here h => exact .here h
  | hop _ m d ih => exact ih.hop m (d.widen lt)

omit [IsStrictOrderedRing R] in
theorem Reach.open_in (r : 0 < a) : RelativeOpen S (Reach S p a) := by
  intro s q c m h
  exact (c.near _ r).map fun i d => h.hop (m i) d

theorem Reach.closed (cl : ClosedSet S) (r : 0 < a) : ClosedSet (Reach S p a) := by
  intro s q c m
  obtain ⟨i,d⟩ := (c.near _ r).pick
  exact (m i).hop (cl _ _ c (fun n => (m n).mem)) d.symm

theorem Reach.compact (co : CompactSet S) (r : 0 < a) : CompactSet (Reach S p a) :=
  co.subset (Reach.closed co.closed r) (fun _ h => h.mem)

omit [IsStrictOrderedRing R] in
theorem Reach.cross (h : Reach S p a q) (u : U p) (v : ¬U q) :
    ∃ x y, Reach S p a x ∧ U x ∧ Close a x y ∧ ¬U y := by
  induction h with
  | here _ => exact False.elim (v u)
  | @hop x y path _ step ih =>
    by_cases hx : U x
    · exact ⟨x,y,path,hx,step,v⟩
    · exact ih hx

theorem ClassAt.mem (h : ClassAt S p q) : S q :=
  (h 1 (by grind)).mem

theorem ClassAt.closed (cl : ClosedSet S) : ClosedSet (ClassAt S p) := by
  intro s q c m r rp
  exact Reach.closed cl rp _ _ c (fun n => m n _ rp)

theorem ClassAt.compact (co : CompactSet S) : CompactSet (ClassAt S p) :=
  co.subset (ClassAt.closed co.closed) (fun _ h => h.mem)

theorem reach_limit {r : Nat → R} (cl : ClosedSet S) (zero : Lim r 0)
    (h : ∀ i, Reach S p (r i) (s i)) (k : StateLim s q) :
    ClassAt S p q := by
  intro a e
  apply (Reach.closed cl e).event k
  apply (zero.below _ e).map
  intro i d
  exact (h i).widen (by grind)

omit [IsStrictOrderedRing R] in
theorem partition_closed (cl : ClosedSet S) (other : StateOpen V)
    (all : ∀ z, S z → U z ∨ V z)
    (apart : ∀ z, S z → U z → V z → False) :
    ClosedSet (fun q => S q ∧ U q) := by
  intro s q c m
  have h := cl _ _ c (fun n => (m n).1)
  refine ⟨h,(all _ h).resolve_right ?_⟩
  intro v
  obtain ⟨i,vi⟩ := (other _ v _ c).pick
  exact apart _ (m i).1 (m i).2 vi


/-- The chain class is connected. In a separation, the two compact
    pieces have a gap r. Cross the r/2-neighborhood of the first piece
    by finer and finer chains. The first crossing edge has both endpoints
    tending along a subsequence to one point of the class. -/
theorem ClassAt.no_split (complete : Complete R) (co : CompactSet S)
    (hU : StateOpen U) (hV : StateOpen V)
    (all : ∀ z, ClassAt S p z → U z ∨ V z)
    (apart : ∀ z, ClassAt S p z → U z → V z → False)
    (up : U p) (hq : ClassAt S p q) (vq : V q) : False := by
  let A := fun z => ClassAt S p z ∧ U z
  let B := fun z => ClassAt S p z ∧ V z
  have ac : CompactSet A :=
    (ClassAt.compact co).subset (partition_closed (ClassAt.closed co.closed) hV all apart)
      (fun _ h => h.1)
  have bc : ClosedSet B :=
    partition_closed (ClassAt.closed co.closed) hU (fun _ h => (all _ h).symm)
      (fun _ h v u => apart _ h u v)
  obtain ⟨r,rp,gap⟩ := compact_gap complete ac bc (fun _ a b => apart _ a.1 a.2 b.2)
  let W := fun z => ∃ a, A a ∧ Close (r/2) a z
  have half : 0 < r/2 := by grind
  have noB (z) (hz : B z) (x) (wx : W x) (d : Close (r/2) x z) : False := by
    obtain ⟨a,h,c⟩ := wx
    exact gap a z h hz ((c.step d).widen (by grind))
  have sp : S p := by
    have hp := hq _ rp
    clear hq vq
    induction hp with
    | here h => exact h
    | hop _ _ _ ih => exact ih
  have wp : W p := ⟨p,⟨fun _ _ => .here sp,up⟩,Close.self p half⟩
  have nq : ¬ W q := fun w => noB q ⟨hq,vq⟩ q w (Close.self _ half)
  let t := basicScale complete
  have pick n : ∃ z : State R × State R, Reach S p (t.val n) z.1 ∧ W z.1 ∧
      Close (t.val n) z.1 z.2 ∧ ¬W z.2 := by
    obtain ⟨x,y,h⟩ := (hq _ (t.pos n)).cross wp nq
    exact ⟨(x,y),h⟩
  let X := fun n => (Classical.choose (pick n)).1
  let Y := fun n => (Classical.choose (pick n)).2
  have b n : Reach S p (t.val n) (X n) ∧ W (X n) ∧
      Close (t.val n) (X n) (Y n) ∧ ¬W (Y n) := Classical.choose_spec (pick n)
  obtain ⟨σ,l,z,_,seq⟩ := co X (fun n => (b n).1.mem)
  have member := reach_limit co.closed (t.null.subseq l) (fun i => (b _).1) seq
  rcases all z member with h | h
  · have other := seq.transfer (u:=fun i => Y (σ i)) (t.null.subseq l)
      (fun i => (b _).2.2.1)
    obtain ⟨i,d⟩ := (other.near _ half).pick
    exact (b _).2.2.2 ⟨z,⟨member,h⟩,d⟩
  · obtain ⟨i,d⟩ := (seq.near _ half).pick
    exact noB z ⟨member,h⟩ _ (b _).2.1 d.symm

theorem ClassAt.connected (complete : Complete R) (co : CompactSet S)
    (sp : S p) : Joined (ClassAt S p) := by
  intro U V u v all apart a b ha hb au bv
  rcases all p (fun _ _ => .here sp) with x | x
  · exact no_split complete co u v all apart x hb bv
  · exact no_split complete co v u (fun z h => (all z h).symm)
      (fun z h i j => apart z h j i) x ha au


def Band (r x y : R) := x-r ≤ y ∧ y ≤ x+r

def InBox (r : R) (p q : State R) :=
  Band r p.1.1 q.1.1 ∧ Band r p.1.2 q.1.2 ∧
  Band r p.2.1 q.2.1 ∧ Band r p.2.2 q.2.2

def slice (S : State R → Prop) (p : State R) (r : R) (q : State R) :=
  S q ∧ InBox r p q

theorem close_open (p : State R) (r : R) : StateOpen (Close r p) := by
  intro q c s h
  have e {x y : R} {f : Nat → R} (l : Lim f y) (d : Within r x y) :
      Tail (fun i => Within r x (f i)) := (l.above _ d.1).both (l.below _ d.2)
  exact (e h.x c.1).both ((e h.y c.2.1).both ((e h.v c.2.2.1).both (e h.w c.2.2.2)))

theorem box_closed (p : State R) (r : R) : ClosedSet (InBox r p) := by
  intro s q c h
  have e (x y : R) (f : Nat → R) (l : Lim f y) (d : ∀ i, Band r x (f i)) : Band r x y := by
    constructor
    · by_cases t : y < x-r
      · obtain ⟨n,h⟩ := (l.below _ t).pick
        have := (d n).1
        grind
      · grind
    · by_cases t : x+r < y
      · obtain ⟨n,h⟩ := (l.above _ t).pick
        have := (d n).2
        grind
      · grind
  exact ⟨e _ _ _ c.x (fun i => (h i).1),e _ _ _ c.y (fun i => (h i).2.1),
    e _ _ _ c.v (fun i => (h i).2.2.1),e _ _ _ c.w (fun i => (h i).2.2.2)⟩

theorem Close.box (h : Close a p q) : InBox a p q := by
  unfold Close Within at h
  unfold InBox Band
  grind

theorem slice_compact (complete : Complete R) (cl : ClosedSet S) (p : State R)
    (a : R) (r : 0 < a) : CompactSet (slice S p a) := by
  apply compact_of_bounded complete _ p (a+1) (by grind)
  · intro q h
    have z := h.2
    unfold InBox Band at z
    unfold Close Within
    grind
  · exact fun _ _ c h =>
      ⟨cl _ _ c (fun i => (h i).1),box_closed _ _ _ _ c (fun i => (h i).2)⟩

theorem reach_inside (complete : Complete R) (co : CompactSet S)
    (op : StateOpen U) (sub : ∀ q, ClassAt S p q → U q) :
    ∃ r, 0 < r ∧ ∀ q, Reach S p r q → U q := by
  apply Classical.byContradiction
  intro bad
  let t := basicScale complete
  have pick n : ∃ q, Reach S p (t.val n) q ∧ ¬U q := by
    apply Classical.byContradiction
    intro no
    exact bad ⟨_,t.pos n,fun q m => Classical.byContradiction (fun b => no ⟨q,m,b⟩)⟩
  let f := fun n => Classical.choose (pick n)
  have h n : Reach S p (t.val n) (f n) ∧ ¬ U (f n) := Classical.choose_spec (pick n)
  obtain ⟨σ,e,z,_,l⟩ := co f (fun n => (h n).1.mem)
  have hq := sub _ (reach_limit co.closed (t.null.subseq e) (fun n => (h _).1) l)
  obtain ⟨i,d⟩ := (op z hq _ l).pick
  exact (h _).2 d

/-- A point isolated in its connected component admits arbitrarily small
    compact-open neighborhoods in the carrier. No compactness of the
    full carrier (or discreteness of the point) is required. -/
theorem tiny_cut (complete : Complete R) (cl : ClosedSet S) (sp : S p)
    (trivial : ∀ B, Joined B → B p → (∀ q, B q → S q) → ∀ q, B q → q=p)
    (op : StateOpen U) (up : U p) :
    ∃ H, CompactOpenIn S H ∧ H p ∧ ∀ q, H q → U q := by
  obtain ⟨r,rp,small⟩ := op.ball complete up
  let D := slice S p r
  have co : CompactSet D := slice_compact complete cl p _ rp
  have dp : D p := ⟨sp,(Close.self p rp).box⟩
  have eq := trivial _ (ClassAt.connected complete co dp) (fun _ _ => .here dp)
    (fun _ h => h.mem.1)
  have sub (q) (m : ClassAt D p q) : Close r p q := (eq q m).symm ▸ Close.self p rp
  obtain ⟨a,ap,inner⟩ := reach_inside complete co (close_open _ _) sub
  refine ⟨Reach D p a,⟨fun q h => h.mem.1,Reach.compact co ap,?_⟩,.here dp,
    fun q m => small q (inner _ m)⟩
  intro s q l e h
  apply ((close_open p r q (inner q h) s l).both (l.near _ ap)).map
  intro i k
  exact h.hop ⟨e i,k.1.box⟩ k.2


omit [IsStrictOrderedRing R] in
theorem Reach.join (l : Reach S p a q) (r : Reach S q a z) : Reach S p a z := by
  induction r with
  | here _ => exact l
  | hop _ next step ih => exact ih.hop next step

def Linked (S : State R → Prop) (p q : State R) :=
  ∃ B, Joined B ∧ (∀ z, B z → S z) ∧ B p ∧ B q

def FromSet (S A : State R → Prop) (r : R) (p : State R) :=
  ∃ q, A q ∧ Reach S q r p

theorem chain_cut (co : CompactSet S) (U : State R → Prop) (r : 0 < a) :
    CompactOpenIn S (FromSet S U a) := by
  have sub : ∀ p, FromSet S U a p → S p := by
    rintro p ⟨_,_,h⟩
    exact h.mem
  refine ⟨sub,co.subset ?_ sub,?_⟩
  · intro s p h m
    obtain ⟨n,d⟩ := (h.near _ r).pick
    obtain ⟨q,u,k⟩ := m n
    exact ⟨q,u,k.hop (co.closed _ _ h (fun i => sub _ (m i))) d.symm⟩
  · rintro s p h m ⟨q,u,k⟩
    exact (h.near _ r).map fun n d => ⟨q,u,k.hop (m n) d⟩

theorem chain_link (complete : Complete R) (co : CompactSet S)
    (a : CompactSet U) (b : CompactSet V)
    (u : ∀ p, U p → S p) (v : ∀ p, V p → S p)
    (cross : ∀ r, 0 < r → ∃ p q, U p ∧ V q ∧ Reach S p r q) :
    ∃ p q, U p ∧ V q ∧ Linked S p q := by
  let t := basicScale complete
  have pick n : ∃ z : State R × State R, U z.1 ∧ V z.2 ∧ Reach S z.1 (t.val n) z.2 := by
    obtain ⟨x,y,h⟩ := cross _ (t.pos n)
    exact ⟨(x,y),h⟩
  let A := fun n => (Classical.choose (pick n)).1
  let B := fun n => (Classical.choose (pick n)).2
  have h n : U (A n) ∧ V (B n) ∧ Reach S (A n) (t.val n) (B n) :=
    Classical.choose_spec (pick n)
  obtain ⟨σ,e,x,hx,l⟩ := a A (fun n => (h n).1)
  obtain ⟨τ,f,y,hy,k⟩ := b (fun n => B (σ n)) (fun n => (h _).2.1)
  have sx := u _ hx
  refine ⟨x,y,hx,hy,_,ClassAt.connected complete co sx,fun _ h => h.mem,fun _ _ => .here sx,?_⟩
  intro r rp
  obtain ⟨i,⟨d₁,d₂⟩,lt⟩ := ((((l.subseq f).near _ rp).both (k.near _ rp)).both
    ((t.null.subseq (e.comp f)).below _ rp)).pick
  have rel := h (σ (τ i))
  have one : Reach S x r (A (σ (τ i))) := (Reach.here sx).hop (u _ rel.1) d₁
  have wid : t.val (σ (τ i)) ≤ r := by exact Std.le_of_lt lt
  exact (one.join (rel.2.2.widen wid)).hop (v _ hy) d₂.symm

theorem compact_separation (complete : Complete R) (co : CompactSet S)
    (a : CompactSet U) (b : CompactSet V)
    (u : ∀ p, U p → S p) (v : ∀ p, V p → S p)
    (unlinked : ∀ p q, U p → V q → Linked S p q → False) :
    ∃ H, CompactOpenIn S H ∧ (∀ p, U p → H p) ∧ (∀ p, V p → ¬H p) := by
  apply Classical.byContradiction
  intro bad
  have cross (r) (rp : 0 < r) : ∃ p q, U p ∧ V q ∧ Reach S p r q := by
    apply Classical.byContradiction
    intro no
    apply bad
    refine ⟨_,chain_cut co U rp,fun p m => ⟨_,m,.here (u p m)⟩,?_⟩
    rintro q n ⟨p,m,d⟩
    exact no ⟨p,q,m,n,d⟩
  obtain ⟨p,q,m,n,k⟩ := chain_link complete co a b u v cross
  exact unlinked p q m n k


variable {D Z H B : State R → Prop} {μ : (State R → Prop) → Bool}

theorem RelativeOpen.ball (complete : Complete R) (h : RelativeOpen S H) (hp : H p) :
    ∃ r : R, 0 < r ∧ ∀ q, S q → Close r p q → H q := by
  apply Classical.byContradiction
  intro bad
  let t := basicScale complete
  have pick n : ∃ q, S q ∧ Close (t.val n) p q ∧ ¬H q := by
    apply Classical.byContradiction
    intro no
    exact bad ⟨_,t.pos n,fun q sq d => Classical.byContradiction (fun x => no ⟨q,sq,d,x⟩)⟩
  let Q := fun n => Classical.choose (pick n)
  have prop n : S (Q n) ∧ Close (t.val n) p (Q n) ∧ ¬H (Q n) :=
    Classical.choose_spec (pick n)
  have a := (state_const p).transfer (u:=Q) t.null (fun i => (prop i).2.1)
  obtain ⟨n,q⟩ := (h _ p a (fun n => (prop n).1) hp).pick
  exact (prop n).2.2 q

omit [IsStrictOrderedRing R] in
theorem CompactOpenIn.trans (h : CompactOpenIn S H) (k : CompactOpenIn H B) :
    CompactOpenIn S B := by
  refine ⟨fun z hz => h.inside _ (k.inside z hz),k.compact,?_⟩
  intro s q seq m hq
  obtain ⟨N,after⟩ := h.rel s q seq m (k.inside _ hq)
  have tail := k.rel _ q (seq.subseq (σ:=fun i => i+N) (fun i => Nat.le_add_right i N))
    (fun n => after _ (Nat.le_add_left _ _)) hq
  obtain ⟨M,later⟩ := tail
  refine ⟨M+N,?_⟩
  intro i hi
  have goal := later (i-N) (by omega)
  change B (s (i-N+N)) at goal
  rwa [Nat.sub_add_cancel (by omega : N ≤ i)] at goal

def ClosedIn (D Z : State R → Prop) :=
  ∀ s p, D p → StateLim s p → (∀ n, Z (s n)) → Z p

/-- Only the value of μ on compact-open tests of Z is used.
    No finiteness of its variation and no countable additivity. -/
def SupportAt (Z : State R → Prop) (μ : (State R → Prop) → Bool) (p : State R) :=
  Z p ∧ ∀ U, StateOpen U → U p → ∃ B, CompactOpenIn Z B ∧ (∀ q, B q → U q) ∧ μ B = true

/-- Local chart D ensures projections of distinct sheets of the
    angular lift are not mixed when interpreting a charge. -/
def KillsCuts (D Z S : State R → Prop) (μ : (State R → Prop) → Bool) :=
  ∀ H, CompactOpenIn S H → (∀ q, H q → D q) → μ (fun q => Z q ∧ H q) = false

theorem linked_across_test (complete : Complete R) (cl : ClosedIn D Z)
    (kills : KillsCuts D Z S μ) (h : CompactOpenIn S H) (sub : ∀ q, H q → D q)
    (b : CompactOpenIn Z B) (inside : ∀ q, B q → H q) (odd : μ B = true) :
    ∃ p q, Z p ∧ Z q ∧ H p ∧ H q ∧ B p ∧ ¬B q ∧ p ≠ q ∧ Linked H p q := by
  let V := fun q => Z q ∧ H q ∧ ¬B q
  have co : CompactSet V := by
    apply h.compact.subset _ (fun q m => m.2.1)
    intro s q c m
    have hq := h.compact.closed _ _ c (fun n => (m n).2.1)
    refine ⟨cl _ _ (sub _ hq) c (fun n => (m n).1),hq,?_⟩
    intro bq
    obtain ⟨i,bi⟩ := (b.rel _ _ c (fun n => (m n).1) bq).pick
    exact (m i).2.2 bi
  apply Classical.byContradiction
  intro bad
  have no (x y) (m : B x) (n : V y) (j : Linked H x y) : False :=
    bad ⟨x,y,b.inside _ m,n.1,inside _ m,n.2.1,m,n.2.2,
      fun e => n.2.2 (e ▸ m),j⟩
  obtain ⟨K,k,l,r⟩ := compact_separation complete h.compact b.compact co inside
    (fun _ v => v.2.1) no
  have eq : (fun z => Z z ∧ K z) = B := by
    funext z
    apply propext
    exact ⟨fun x => Classical.byContradiction
      (fun e => r _ ⟨x.1,k.inside _ x.2,e⟩ x.2),
      fun x => ⟨b.inside z x,l z x⟩⟩
  have zero := kills _ (h.trans k) (fun z x => sub z (k.inside _ x))
  rw [eq,odd] at zero
  contradiction


/-- §4.4, with the link realized by a connected subset of the
    prescribed neighborhood, not just by agreement on tests. -/
theorem linked_in_every_patch (complete : Complete R) (cl : ClosedIn D Z)
    (sc : ClosedSet S) (on : ∀ q, Z q → S q)
    (kills : KillsCuts D Z S μ) (sup : SupportAt Z μ p)
    (trivial : ∀ B, Joined B → B p → (∀ q, B q → S q) → ∀ q, B q → q=p)
    (op : StateOpen U) (up : U p) (chart : ∀ q, U q → D q) :
    ∃ x y, Z x ∧ Z y ∧ x ≠ y ∧ Linked (fun z => U z ∧ S z) x y := by
  obtain ⟨H,h,hp,sub⟩ := tiny_cut complete sc (on _ sup.1) trivial op up
  obtain ⟨r,rp,t⟩ := h.rel.ball complete hp
  obtain ⟨B,b,mass,odd⟩ := sup.2 _ (close_open _ _) (Close.self _ rp)
  have bH (z) (mem : B z) := t z (on _ (b.inside _ mem)) (mass z mem)
  obtain ⟨x,y,zx,zy,_,_,_,_,ne,K,joined,k,l,r⟩ :=
    linked_across_test complete cl kills h (fun z u => chart z (sub z u)) b bH odd
  exact ⟨x,y,zx,zy,ne,K,joined,fun z u => ⟨sub _ (k z u),h.inside _ (k z u)⟩,l,r⟩

def PointClosed (C : Pt R → Prop) :=
  ∀ z : Nat → Pt R, ∀ x : Pt R, Lim (fun i => (z i).1) x.1 →
    Lim (fun i => (z i).2) x.2 → (∀ i, C (z i)) → C x

def Carrier (C : Pt R → Prop) (T : List Nat) (p : State R) :=
  norm2 p.2 = 1 ∧ ∀ j ∈ T, C (markAt p j)

variable {C O : Pt R → Prop} {T : List Nat}

theorem carrier_closed (cc : PointClosed C) (T : List Nat) : ClosedSet (Carrier C T) := by
  intro s p l h
  refine ⟨?_,?_⟩
  · have q := l.v.square.add l.w.square
    exact q.unique ((Lim.const 1).same fun i => (h i).1)
  · intro j hj
    exact cc (fun i => markAt (s i) j) _
      (l.x.add ((Lim.const (j:R)).mul l.v)) (l.y.add ((Lim.const (j:R)).mul l.w))
      (fun i => (h i).2 j hj)

theorem arm_of_isolated (complete : Complete R) (cc : PointClosed C)
    (cl : ClosedIn D Z) (on : ∀ q, Z q → Carrier C T q)
    (kills : KillsCuts D Z (Carrier C T) μ) (sup : SupportAt Z μ p)
    (op : StateOpen U) (up : U p) (chart : ∀ q, U q → D q)
    (isolated : ∀ q, Z q → U q → q=p) : ∃ B, UnitArm C p T B := by
  apply Classical.byContradiction
  intro no
  have tr (B) (j : Joined B) (bp : B p) (k : ∀ q, B q → Carrier C T q) (q) (b : B q) :
      q=p := by
    apply Classical.byContradiction
    intro e
    exact no ⟨B,j,bp,⟨q,b,e⟩,fun z m => (k z m).1,fun z m => (k z m).2⟩
  obtain ⟨x,y,zx,zy,ne,B,_,k,bx,byy⟩ :=
    linked_in_every_patch complete cl (carrier_closed cc T) on kills sup tr op up chart
  exact ne ((isolated x zx (k x bx).1).trans (isolated y zy (k y byy).1).symm)

/-- An isolated point of the mixed support would give all eight
    geometric arms simultaneously. No signed-measure assumption. -/
theorem no_isolated_mixed (complete : Complete R) (env : UnitEnvelope C O)
    (cc : PointClosed C) (cl : ClosedIn D Z)
    (on : ∀ T ∈ marks, ∀ q, Z q → Carrier C T q)
    (kills : ∀ T ∈ marks, KillsCuts D Z (Carrier C T) μ)
    (sup : SupportAt Z μ p) (op : StateOpen U) (up : U p)
    (chart : ∀ q, U q → D q) : ∃ q, Z q ∧ U q ∧ q ≠ p := by
  apply Classical.byContradiction
  intro no
  exact no_unit_mixed_arms (P:=p) complete env
    (fun T h => arm_of_isolated complete cc cl (on T h) (kills T h) sup op up chart
      (fun q z u => Classical.byContradiction (fun n => no ⟨q,z,u,n⟩)))




end Erdos188.Mixed.Coordinates



/-! The common mixed scalar selected by the affine mesh. This file
    separates the global test universe from a single chart; a support
    point has no isolated local representative. -/

namespace Erdos188.Mixed.Link

open Erdos188.Mixed.Coordinates Erdos188.Charge Erdos188.Incidence


variable {U X : Type} {s : Scheme U X} {μ : U → Bool} {x : X}


def Essential (s : Scheme U X) (μ : U → Bool) (x : X) :=
  (∃ t, s.mem t x) ∧
  ∀ t, s.mem t x → ∃ b, μ b = true ∧ ∀ y, s.mem b y → s.mem t y

structure TestSpace (s : Scheme U X) (code : Nat → U) : Prop where
  onto : ∀ t, ∃ n, code n=t
  compact : s.CompactNest
  diff : s.Differences
  union : ∀ a b, ∃ u, ∀ x, s.mem u x ↔ s.mem a x ∨ s.mem b x

variable {code : Nat → U}

theorem split_charged (h : s.Differences) (m : s.Additive μ) (t u : U) (odd : μ u = true) :
    ∃ b, μ b = true ∧ (∀ x, s.mem b x → s.mem u x) ∧
      ((∀ x, s.mem b x → s.mem t x) ∨ (∀ x, s.mem b x → ¬s.mem t x)) := by
  obtain ⟨a,ha⟩ := s.intersection h u t
  obtain ⟨b,hb⟩ := h u t
  have k : s.Join a b u := by
    constructor
    · intro x
      rw [ha,hb]
      by_cases q : s.mem t x <;> simp [q]
    · intro x i j
      exact ((hb x).mp j).2 ((ha x).mp i).2
  cases e : μ a
  · have q := m _ _ _ k
    rw [e,Bool.false_xor] at q
    exact ⟨b,q.symm.trans odd,fun x i => ((hb x).mp i).1,.inr fun x i => ((hb x).mp i).2⟩
  · exact ⟨a,e,fun x i => ((ha x).mp i).1,.inl fun x i => ((ha x).mp i).2⟩

/-- Every odd compact-open test meets the support, using nested
    compactness and countable tests, not a countably additive measure. -/
theorem carried (sys : TestSpace s code) (m : s.Additive μ) :
    s.Carried μ (Essential s μ) := by
  intro u odd
  let W := {t : U // μ t = true}
  have pick (n : Nat) (w : W) := split_charged sys.diff m (code n) w.val w.property
  let step (n : Nat) (w : W) : W :=
    ⟨Classical.choose (pick n w),(Classical.choose_spec (pick n w)).1⟩
  let seq := Nat.rec (motive:=fun _ => W) ⟨u,odd⟩ step
  have nest (n) : ∀ x, s.mem (seq (n+1)).val x → s.mem (seq n).val x :=
    (Classical.choose_spec (pick n (seq n))).2.1
  obtain ⟨x,h⟩ := sys.compact (fun n => (seq n).val) nest
    (fun n => s.inhabited m (seq n).property)
  refine ⟨x,h 0,⟨u,h 0⟩,?_⟩
  intro t tx
  obtain ⟨n,rfl⟩ := sys.onto t
  refine ⟨_,(seq (n+1)).property,?_⟩
  exact (Classical.choose_spec (pick n (seq n))).2.2.resolve_right (fun no => no x (h (n+1)) tx)

/-- A zero label in a temporal face requires both physical endpoints. -/
def physical (t : Tag) := t.word ++ (if 0 ∈ t.word then [8] else [])

theorem all_mixed : (Bridge.tags.filter (fun t => t.kind == .mixed)).map physical = marks := by
  decide

theorem from_tag {T : List Nat} (h : T ∈ marks) :
    ∃ t : Tag, t.kind = .mixed ∧ physical t = T := by
  rw [←all_mixed] at h
  obtain ⟨t,ht,e⟩ := List.mem_map.mp h
  exact ⟨t,eq_of_beq (List.mem_filter.mp ht).2,e⟩


variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- The local inverse of projection to unit-vector coordinates, used
    only on the chart domain D. X is the ambient space on the lift;
    membership in the high locus is witnessed by a test. -/
structure Chart (s : Scheme U X) (R : Type) [Field R] [LinearOrder R] where
  D : State R → Prop
  toLift : State R → X
  dom : StateOpen D
  inj : ∀ p q, D p → D q → (∃ t, s.mem t (toLift q)) → toLift p = toLift q → p=q
  closed : ClosedIn D (fun p => D p ∧ ∃ u, s.mem u (toLift p))
  testOpen : ∀ t, RelativeOpen (fun p => D p ∧ ∃ u, s.mem u (toLift p))
    (fun p => D p ∧ s.mem t (toLift p))
  testCompact : ∀ t, (∀ x, s.mem t x → ∃ p, D p ∧ toLift p=x) →
    CompactSet (fun p => D p ∧ s.mem t (toLift p))
  basis : ∀ p, D p → (∃ u, s.mem u (toLift p)) → ∀ V, StateOpen V → V p →
    ∃ t, s.mem t (toLift p) ∧ ∀ x, s.mem t x → ∃ q, D q ∧ V q ∧ toLift q=x

namespace Chart

variable (c : Chart s R) {p q : State R} {V H : State R → Prop}

def here (t : U) := ∀ x, s.mem t x → ∃ p, c.D p ∧ c.toLift p=x
def high (p : State R) := c.D p ∧ ∃ t, s.mem t (c.toLift p)
def sectionAt (t : U) (p : State R) := c.D p ∧ s.mem t (c.toLift p)
def Z (μ : U → Bool) (p : State R) := c.D p ∧ Essential s μ (c.toLift p)

def represents (μ : U → Bool) (t : U) (H : State R → Prop) :=
  ∀ x, Essential s μ x → (s.mem t x ↔ ∃ p, H p ∧ c.toLift p=x)

/-- No arbitrary value of a code for a non-clopen set is needed. -/
noncomputable def charge (μ : U → Bool) (H : State R → Prop) : Bool := by
  classical
  exact decide (∃ t, c.represents μ t H ∧ μ t=true)

omit [IsStrictOrderedRing R] in
theorem charge_spec : c.charge μ H = true ↔ ∃ t, c.represents μ t H ∧ μ t=true := by
  classical
  unfold charge
  exact decide_eq_true_iff

omit [IsStrictOrderedRing R] in
theorem charge_read (sys : TestSpace s code) (add : s.Additive μ) {t : U}
    (rep : c.represents μ t H) : c.charge μ H = μ t := by
  cases h : μ t
  · cases e : c.charge μ H
    · rfl
    · obtain ⟨u,hu,w⟩ := c.charge_spec.mp e
      have eq := s.agree sys.diff add (carried sys add)
        (fun x hx => (hu x hx).trans (rep x hx).symm)
      rw [w,h] at eq; contradiction
  · exact c.charge_spec.mpr ⟨t,rep,h⟩

omit [IsStrictOrderedRing R] in
theorem closed_support (μ : U → Bool) : ClosedIn c.D (c.Z μ) := by
  intro f p d l h
  have z (n) : c.high (f n) := ⟨(h n).1,(h n).2.1⟩
  have hp := c.closed _ _ d l z
  refine ⟨d,hp.2,?_⟩
  intro t m
  obtain ⟨i,_,y⟩ := (c.testOpen t f p l z ⟨d,m⟩).pick
  exact (h i).2.2 t y

theorem support {p : State R} (m : c.Z μ p) :
    SupportAt (c.Z μ) (c.charge μ) p := by
  refine ⟨m,?_⟩
  intro V op v
  obtain ⟨a,y,w⟩ := c.basis p m.1 m.2.1 V op v
  obtain ⟨t,odd,sub⟩ := m.2.2 a y
  have localT : c.here t := by
    intro x hx
    obtain ⟨q,d,_,e⟩ := w _ (sub x hx)
    exact ⟨q,d,e⟩
  let B := fun q => c.Z μ q ∧ s.mem t (c.toLift q)
  have co : CompactSet B := by
    apply (c.testCompact t localT).subset _ (fun x h => ⟨h.1.1,h.2⟩)
    intro f p l j
    have k := (c.testCompact t localT).closed _ _ l (fun i => ⟨(j i).1.1,(j i).2⟩)
    exact ⟨c.closed_support μ _ _ k.1 l (fun i => (j i).1),k.2⟩
  have rel : RelativeOpen (c.Z μ) B := by
    intro f p l h k
    apply (c.testOpen t f p l (fun i => ⟨(h i).1,(h i).2.1⟩) ⟨k.1.1,k.2⟩).map
    exact fun i hi => ⟨h i,hi.2⟩
  refine ⟨B,⟨fun _ h => h.1,co,rel⟩,?_,c.charge_spec.mpr ⟨t,?_,odd⟩⟩
  · intro q h
    obtain ⟨z,d,k,e⟩ := w _ (sub _ h.2)
    exact (c.inj z q d h.1.1 ⟨t,h.2⟩ e) ▸ k
  · intro x e
    constructor
    · intro y
      obtain ⟨q,d,rfl⟩ := localT _ y
      exact ⟨q,⟨⟨d,e⟩,y⟩,rfl⟩
    · rintro ⟨q,h,rfl⟩
      exact h.2


/-- A test local to this sheet that avoids S outside H. -/
def Good (S H : State R → Prop) (t : U) : Prop :=
  c.here t ∧ ∀ p, c.D p → S p → s.mem t (c.toLift p) → H p

def Extends (S : State R → Prop) (t : U) : Prop :=
  ∃ H, CompactOpenIn S H ∧ (∀ p, H p → c.D p) ∧ c.Good S H t ∧
    ∀ p, H p → c.high p → s.mem t (c.toLift p)

variable {S : State R → Prop}

omit [IsStrictOrderedRing R] in
theorem finite_prefix (sys : TestSpace s code) (S H : State R → Prop)
    (n : Nat) : ∃ u, c.Good S H u ∧
    ∀ i < n, c.Good S H (code i) → ∀ x, s.mem (code i) x → s.mem u x := by
  induction n with
  | zero =>
    obtain ⟨u,e⟩ := sys.diff (code 0) (code 0)
    have no (x) (h : s.mem u x) : False := ((e x).mp h).2 ((e x).mp h).1
    exact ⟨u,⟨fun x h => False.elim (no x h),fun _ _ _ h => False.elim (no _ h)⟩,
      fun i lt => False.elim (Nat.not_lt_zero i lt)⟩
  | succ n ih =>
    obtain ⟨u,hu,w⟩ := ih
    by_cases gn : c.Good S H (code n)
    · obtain ⟨v,e⟩ := sys.union u (code n)
      refine ⟨v,⟨fun x h => ((e x).mp h).elim (hu.1 x) (gn.1 x),?_⟩,?_⟩
      · intro p d m h
        exact ((e _).mp h).elim (hu.2 p d m) (gn.2 p d m)
      · intro i lt g x h
        apply (e x).mpr
        by_cases a : i=n
        · subst i; exact .inr h
        · exact .inl (w i (by omega) g x h)
    · refine ⟨u,hu,?_⟩
      intro i lt g
      have ne : i ≠ n := fun e => gn (e ▸ g)
      exact w i (by omega) g

/-- Compact-open extension from a carrier to tests of the high space.
    Compactness of H ∩ high, not of the whole carrier, suffices. -/
theorem extension (complete : Complete R) (sys : TestSpace s code)
    (h : CompactOpenIn S H) (sub : ∀ p, H p → c.D p) :
    ∃ u, c.Good S H u ∧ ∀ p, H p → c.high p → s.mem u (c.toLift p) := by
  have cover (p) (m : H p) (k : c.high p) : ∃ t, c.Good S H t ∧ s.mem t (c.toLift p) := by
    obtain ⟨r,rp,b⟩ := h.rel.ball complete m
    obtain ⟨t,tx,j⟩ := c.basis p k.1 k.2 _ (close_open _ _) (Close.self p rp)
    refine ⟨t,⟨?_,?_⟩,tx⟩
    · intro x y
      obtain ⟨q,d,_,e⟩ := j x y
      exact ⟨q,d,e⟩
    · intro x d z y
      obtain ⟨q,a,v,e⟩ := j _ y
      have eq := c.inj q x a d ⟨t,y⟩ e
      exact b x z (eq ▸ v)
  apply Classical.byContradiction
  intro bad
  have pick n : ∃ p, H p ∧ c.high p ∧
      ∀ i < n, c.Good S H (code i) → ¬ s.mem (code i) (c.toLift p) := by
    obtain ⟨u,g,w⟩ := c.finite_prefix sys S H n
    apply Classical.byContradiction
    intro no
    exact bad ⟨u,g,fun p m k => Classical.byContradiction
      (fun y => no ⟨p,m,k,fun i a b z => y (w i a b _ z)⟩)⟩
  let A := fun n => Classical.choose (pick n)
  have m n : H (A n) ∧ c.high (A n) ∧
      ∀ i < n, c.Good S H (code i) → ¬s.mem (code i) (c.toLift (A n)) :=
    Classical.choose_spec (pick n)
  obtain ⟨σ,l,p,hp,seq⟩ := h.compact A (fun i => (m i).1)
  have k := c.closed _ _ (sub p hp) seq (fun i => (m _).2.1)
  obtain ⟨t,g,x⟩ := cover p hp k
  obtain ⟨i,rfl⟩ := sys.onto t
  obtain ⟨N,tail⟩ := c.testOpen _ _ _ seq (fun n => (m _).2.1) ⟨k.1,x⟩
  have later : i < σ (N+i+1) := by have := l (N+i+1); omega
  exact (m _).2.2 i later g (tail (N+i+1) (by omega)).2


omit [IsStrictOrderedRing R] in
theorem support_on (closed : ClosedSet S) (kill : ∀ u, c.Extends S u → μ u = false)
    (p : State R) (m : c.Z μ p) : S p := by
  apply Classical.byContradiction
  intro no
  have outside : StateOpen (fun x => ¬S x) := by
    intro q nq f l
    apply tail_of_no_subseq
    intro σ e k
    exact nq (closed _ _ (l.subseq e) (fun i => Classical.byContradiction (k i)))
  obtain ⟨t,y,w⟩ := c.basis p m.1 m.2.1 _ outside no
  obtain ⟨b,h,k⟩ := m.2.2 t y
  have empty : CompactOpenIn S (fun _ => False) :=
    ⟨fun _ e => False.elim e,fun _ a => False.elim (a 0),fun _ _ _ _ e => False.elim e⟩
  have zero : μ b = false := by
    apply kill b
    refine ⟨_,empty,fun _ e => False.elim e,⟨?_,?_⟩,fun _ e => False.elim e⟩
    · intro x z
      obtain ⟨q,d,_,a⟩ := w x (k x z)
      exact ⟨q,d,a⟩
    · intro q d v z
      obtain ⟨r,i,e,a⟩ := w _ (k _ z)
      exact e ((c.inj r q i d ⟨b,z⟩ a).symm ▸ v)
  rw [h] at zero; contradiction

theorem local_kill (complete : Complete R) (sys : TestSpace s code) (add : s.Additive μ)
    (closed : ClosedSet S) (kill : ∀ u, c.Extends S u → μ u = false) :
    KillsCuts c.D (c.Z μ) S (c.charge μ) := by
  intro H h sub
  obtain ⟨u,g,t⟩ := c.extension complete sys h sub
  have rep : c.represents μ u (fun p => c.Z μ p ∧ H p) := by
    intro x hx
    constructor
    · intro m
      obtain ⟨q,d,rfl⟩ := g.1 _ m
      exact ⟨q,⟨⟨d,hx⟩,g.2 q d (c.support_on closed kill q ⟨d,hx⟩) m⟩,rfl⟩
    · rintro ⟨q,⟨z,m⟩,rfl⟩
      exact t q m ⟨z.1,z.2.1⟩
  rw [c.charge_read sys add rep]
  exact kill u ⟨H,h,sub,g,t⟩

variable {C O : Pt R → Prop} {cut : Tag → U → Prop}

/-- Chart-level meaning of a legal carrier cut supplied to the mesh.
    It talks about test sets only and is independent of μ. -/
def Recognizes (C : Pt R → Prop) (cut : Tag → U → Prop) :=
  ∀ t : Tag, t.kind = .mixed → ∀ u, c.Extends (Carrier C (physical t)) u → cut t u

omit [IsStrictOrderedRing R] in
theorem cuts_from_scalar (recognize : c.Recognizes C cut)
    (scalar : Bridge.Scalar s.Join cut .mixed μ) (T) (h : T ∈ marks) :
    ∀ u, c.Extends (Carrier C T) u → μ u = false := by
  obtain ⟨t,m,rfl⟩ := from_tag h
  exact fun u e => scalar.2.2 t m u (recognize t m u e)

theorem mixed_profiles (complete : Complete R) (sys : TestSpace s code) (closed : PointClosed C)
    (recognize : c.Recognizes C cut) (scalar : Bridge.Scalar s.Join cut .mixed μ) :
    (∀ T ∈ marks, ∀ q, c.Z μ q → Carrier C T q) ∧
    (∀ T ∈ marks, KillsCuts c.D (c.Z μ) (Carrier C T) (c.charge μ)) :=
  ⟨fun T h => c.support_on (carrier_closed closed _) (c.cuts_from_scalar recognize scalar T h),
    fun T h => c.local_kill complete sys scalar.2.1 (carrier_closed closed _)
      (c.cuts_from_scalar recognize scalar T h)⟩

theorem no_isolated (complete : Complete R) (sys : TestSpace s code)
    (env : UnitEnvelope C O) (closed : PointClosed C)
    (recognize : c.Recognizes C cut) (scalar : Bridge.Scalar s.Join cut .mixed μ)
    (mem : c.Z μ p) (op : StateOpen V) (vp : V p) :
    ∃ q, c.Z μ q ∧ V q ∧ q ≠ p := by
  obtain ⟨on,kills⟩ := c.mixed_profiles complete sys closed recognize scalar
  have k : StateOpen (fun q => c.D q ∧ V q) := fun _ m _ h =>
    (c.dom _ m.1 _ h).both (op _ m.2 _ h)
  obtain ⟨q,h,⟨_,v⟩,n⟩ := no_isolated_mixed complete env closed (c.closed_support μ)
    on kills (c.support mem) k ⟨mem.1,vp⟩ (fun _ h => h.1)
  exact ⟨q,h,v,n⟩
end Chart


variable {C O : Pt R → Prop} {cut : Tag → U → Prop}

/-- Each point in the high space has one chosen local angular lift.
    Neither μ nor its support occur in this chart input. -/
def Atlas (s : Scheme U X) (C : Pt R → Prop) (cut : Tag → U → Prop) :=
  ∀ x, (∃ t, s.mem t x) → ∃ c : Chart s R, c.Recognizes C cut ∧
    ∃ p, c.D p ∧ c.toLift p=x

def PerfectMixedPatch (s : Scheme U X) (C : Pt R → Prop)
    (cut : Tag → U → Prop) (μ : U → Bool) :=
  ∃ c : Chart s R, c.Recognizes C cut ∧ (∃ p, c.Z μ p) ∧
    ClosedIn c.D (c.Z μ) ∧
    (∀ T ∈ marks, ∀ q, c.Z μ q → Carrier C T q) ∧
    (∀ T ∈ marks, KillsCuts c.D (c.Z μ) (Carrier C T) (c.charge μ)) ∧
    (∀ p, c.Z μ p → SupportAt (c.Z μ) (c.charge μ) p) ∧
    (∀ p, c.Z μ p → ∀ V, StateOpen V → V p → ∃ q, c.Z μ q ∧ V q ∧ q ≠ p)

theorem mixed_patch (complete : Complete R) (sys : TestSpace s code)
    (env : UnitEnvelope C O) (closed : PointClosed C)
    (atlas : Atlas s C cut) (scalar : Bridge.Scalar s.Join cut .mixed μ) :
    PerfectMixedPatch s C cut μ := by
  obtain ⟨u,k⟩ := scalar.1
  obtain ⟨x,_,h⟩ := carried sys scalar.2.1 u k
  obtain ⟨c,m,p,d,rfl⟩ := atlas x h.1
  obtain ⟨on,kills⟩ := c.mixed_profiles complete sys closed m scalar
  exact ⟨c,m,⟨p,d,h⟩,c.closed_support μ,on,kills,fun _ => c.support,
    fun _ a _ => c.no_isolated complete sys env closed m scalar a⟩

/-- Joint interface to the mesh argument. The two pure branches
    and the non-isolated mixed case are deliberately left visible. -/
theorem mesh_branches {V : Type} (complete : Complete R) (sys : TestSpace s code)
    (env : UnitEnvelope C O) (closed : PointClosed C) (atlas : Atlas s C cut)
    (M : Nat → Bridge.Mesh V U) (windows : List U)
    (valid : Eventually (fun n => (M n).Admissible))
    (top : Eventually (fun n => (M n).TopData windows))
    (partition : ∀ a b c, s.Join a b c → Eventually (fun n => (M n).AddOn a b c))
    (separated : ∀ t u, cut t u → Eventually (fun n => (M n).CutData u t)) :
    (∃ μ, Bridge.Scalar s.Join cut .even μ) ∨
    (∃ μ, Bridge.Scalar s.Join cut .odd μ) ∨
    (∃ μ, Bridge.Scalar s.Join cut .mixed μ ∧ PerfectMixedPatch s C cut μ) := by
  obtain ⟨k,μ,h⟩ := Bridge.mesh_to_charge code sys.onto M windows s.Join cut
    valid top partition separated
  cases k with
  | even => exact .inl ⟨μ,h⟩
  | odd => exact .inr (.inl ⟨μ,h⟩)
  | mixed => exact .inr (.inr ⟨μ,h,mixed_patch complete sys env closed atlas h⟩)




end Erdos188.Mixed.Link



/-! Simultaneous exclusion of isolated support atoms for the two pure
    coefficients and the mixed coefficient.  The physical carrier of
    any face containing logical zero retains BOTH slots 0 and 8.
    We weaken the carrier only after extracting a genuine arm. -/
namespace Erdos188.Mixed.Link

open Erdos188.Mixed.Coordinates Erdos188.Pure.Coordinates
open Erdos188.Charge Erdos188.Incidence



variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {C O : Pt R → Prop} {p : State R}

theorem closed_radius (complete : Complete R) (cc : PointClosed C) : ClosedEnvelope C := by
  intro z n
  apply Classical.byContradiction
  intro no
  let t := basicScale complete
  have pick (i) : ∃ w, C w ∧ sqd w z < (t.val i)^2 := by
    apply Classical.byContradiction
    intro fail
    have p := Erdos188.OrderFacts.rule_sq_pos (show t.val i ≠ 0 by have := t.pos i; grind)
    exact no ⟨_,p,fun y h c => fail ⟨y,c,h⟩⟩
  let f i := Classical.choose (pick i)
  have spec i : C (f i) ∧ sqd (f i) z < (t.val i)^2 := Classical.choose_spec (pick i)
  have small {x y d : R} (p : 0 < d) (h : (x-y)^2 < d^2) : y-d < x ∧ x < y+d := by
    constructor
    · by_cases q : y-d < x
      · exact q
      · have mul := Erdos188.OrderFacts.rule_mul_nonneg (show 0 ≤ y-x-d by grind) (show 0 ≤ y-x+d by grind)
        grind
    · by_cases q : x < y+d
      · exact q
      · have mul := Erdos188.OrderFacts.rule_mul_nonneg (show 0 ≤ x-y-d by grind) (show 0 ≤ x-y+d by grind)
        grind
  apply n
  refine cc f z ?_ ?_ (fun i => (spec i).1)
  · intro ε ep
    apply (t.null.below _ ep).map
    intro i h
    have u := (spec i).2
    have v := Erdos188.OrderFacts.rule_sq_nonneg (a:=(f i).2-z.2)
    unfold sqd at u
    have := small (x:=(f i).1) (y:=z.1) (t.pos i) (by grind)
    grind
  · intro ε ep
    apply (t.null.below _ ep).map
    intro i h
    have u := (spec i).2
    have v := Erdos188.OrderFacts.rule_sq_nonneg (a:=(f i).1-z.1)
    unfold sqd at u
    have := small (x:=(f i).2) (y:=z.2) (t.pos i) (by grind)
    grind

def parity (k : Kind) := if k = .odd then 1 else 0

def pureTag (k : Kind) (d : Nat) : Tag :=
  if k = .odd then
    match d with
    | 0 => .o357 | 1 => .o157 | 2 => .o137 | _ => .o135
  else
    match d with
    | 0 => .e246 | 1 => .e046 | 2 => .e026 | _ => .e024

theorem pureTag_spec (k : Kind) (hk : k ≠ .mixed) {d : Nat} (hd : d<4) :
    (pureTag k d).kind = k ∧
    ∀ j ∈ physicalMarks (parity k) d, j ∈ physical (pureTag k d) := by
  cases k
  · rcases (show d=0 ∨ d=1 ∨ d=2 ∨ d=3 by omega) with rfl|rfl|rfl|rfl <;> decide
  · rcases (show d=0 ∨ d=1 ∨ d=2 ∨ d=3 by omega) with rfl|rfl|rfl|rfl <;> decide
  · contradiction

theorem no_common_arms (complete : Complete R) (env : UnitEnvelope C O)
    (cc : PointClosed C) (inside : ∀ z, O z → C z)
    (k : Kind) (arms : ∀ t : Tag, t.kind=k → ∃ S, UnitArm C p (physical t) S) : False := by
  by_cases mix : k = .mixed
  · subst k
    apply no_unit_mixed_arms (P:=p) complete env
    intro T hT
    obtain ⟨t,hm,rfl⟩ := from_tag hT
    exact arms t hm
  apply no_unit_pure_arms (P:=p) complete env (closed_radius complete cc) inside (parity k)
  intro d hd
  obtain ⟨kind,sub⟩ := pureTag_spec k mix hd
  obtain ⟨S,q⟩ := arms _ kind
  exact ⟨S,q.connected,q.through,q.nontrivial,q.unit,
    fun z h j u => q.kept z h j (sub j u)⟩

variable {U X : Type} {s : Scheme U X} {μ : U → Bool}
  {code : Nat → U} {cut : Tag → U → Prop} {k : Kind}
  {V : State R → Prop}

namespace Chart
variable (c : Chart s R)

/-- Recognition only for the kinds a given chart is used for. -/
def ReadsKind (C : Pt R → Prop) (cut : Tag → U → Prop) (k : Kind) :=
  ∀ t : Tag, t.kind=k → ∀ u, c.Extends (Carrier C (physical t)) u → cut t u

omit [IsStrictOrderedRing R] in
theorem kind_zero (recognize : c.ReadsKind C cut k) (scalar : Bridge.Scalar s.Join cut k μ)
    (t : Tag) (h : t.kind=k) : ∀ u, c.Extends (Carrier C (physical t)) u → μ u = false :=
  fun u p => scalar.2.2 t h u (recognize t h u p)

theorem kind_profiles (complete : Complete R) (sys : TestSpace s code) (cc : PointClosed C)
    (recognize : c.ReadsKind C cut k) (scalar : Bridge.Scalar s.Join cut k μ) :
    (∀ t : Tag, t.kind=k → ∀ q, c.Z μ q → Carrier C (physical t) q) ∧
    (∀ t : Tag, t.kind=k → KillsCuts c.D (c.Z μ) (Carrier C (physical t)) (c.charge μ)) :=
  ⟨fun t h => c.support_on (carrier_closed cc _) (c.kind_zero recognize scalar t h),
    fun t h => c.local_kill complete sys scalar.2.1 (carrier_closed cc _)
      (c.kind_zero recognize scalar t h)⟩

theorem no_isolated_kind (complete : Complete R) (sys : TestSpace s code)
    (env : UnitEnvelope C O) (cc : PointClosed C) (inside : ∀ z, O z → C z)
    (recognize : c.ReadsKind C cut k) (scalar : Bridge.Scalar s.Join cut k μ)
    (mem : c.Z μ p) (op : StateOpen V) (vp : V p) :
    ∃ q, c.Z μ q ∧ V q ∧ q ≠ p := by
  obtain ⟨on,kills⟩ := c.kind_profiles complete sys cc recognize scalar
  have chart : StateOpen (fun q => c.D q ∧ V q) := fun _ m _ h =>
    (c.dom _ m.1 _ h).both (op _ m.2 _ h)
  apply Classical.byContradiction
  intro bad
  apply no_common_arms (p:=p) complete env cc inside k
  intro t ht
  exact arm_of_isolated complete cc (c.closed_support μ) (on t ht) (kills t ht)
    (c.support mem) chart ⟨mem.1,vp⟩ (fun _ h => h.1)
    (fun q z m => Classical.byContradiction (fun n => bad ⟨q,z,m.2,n⟩))

end Chart

def FullAtlas (s : Scheme U X) (C : Pt R → Prop) (cut : Tag → U → Prop) :=
  ∀ x, (∃ t, s.mem t x) → ∀ k : Kind, ∃ c : Chart s R, c.ReadsKind C cut k ∧
    ∃ p, c.D p ∧ c.toLift p=x

def PerfectPatch (s : Scheme U X) (C : Pt R → Prop)
    (cut : Tag → U → Prop) (k : Kind) (μ : U → Bool) :=
  ∃ c : Chart s R, c.ReadsKind C cut k ∧ (∃ p, c.Z μ p) ∧
    ClosedIn c.D (c.Z μ) ∧
    (∀ t : Tag, t.kind=k → ∀ q, c.Z μ q → Carrier C (physical t) q) ∧
    (∀ t : Tag, t.kind=k → KillsCuts c.D (c.Z μ) (Carrier C (physical t)) (c.charge μ)) ∧
    (∀ p, c.Z μ p → SupportAt (c.Z μ) (c.charge μ) p) ∧
    (∀ p, c.Z μ p → ∀ V, StateOpen V → V p → ∃ q, c.Z μ q ∧ V q ∧ q ≠ p)

theorem perfect_patch (complete : Complete R) (sys : TestSpace s code)
    (env : UnitEnvelope C O) (cc : PointClosed C) (inside : ∀ z, O z → C z)
    (atlas : FullAtlas s C cut) (scalar : Bridge.Scalar s.Join cut k μ) :
    PerfectPatch s C cut k μ := by
  obtain ⟨u,a⟩ := scalar.1
  obtain ⟨x,_,h⟩ := carried sys scalar.2.1 u a
  obtain ⟨c,r,p,d,rfl⟩ := atlas x h.1 k
  obtain ⟨on,kills⟩ := c.kind_profiles complete sys cc r scalar
  exact ⟨c,r,⟨p,d,h⟩,c.closed_support μ,on,kills,fun _ => c.support,
    fun _ b _ => c.no_isolated_kind complete sys env cc inside r scalar b⟩

/-- End-to-end finite-chain obstruction to an isolated support.
    The remaining inputs (including the small-scale admissible mesh)
    and the non-isolated possibilities are intentionally visible. -/
theorem mesh_perfect {W : Type} (complete : Complete R) (sys : TestSpace s code)
    (env : UnitEnvelope C O) (cc : PointClosed C) (inside : ∀ z, O z → C z)
    (atlas : FullAtlas s C cut) (M : Nat → Bridge.Mesh W U) (windows : List U)
    (valid : Eventually (fun n => (M n).Admissible))
    (top : Eventually (fun n => (M n).TopData windows))
    (partition : ∀ a b c, s.Join a b c → Eventually (fun n => (M n).AddOn a b c))
    (separated : ∀ t u, cut t u → Eventually (fun n => (M n).CutData u t)) :
    ∃ k μ, Bridge.Scalar s.Join cut k μ ∧ PerfectPatch s C cut k μ := by
  obtain ⟨k,μ,h⟩ := Bridge.mesh_to_charge code sys.onto M windows s.Join cut
    valid top partition separated
  exact ⟨k,μ,h,perfect_patch complete sys env cc inside atlas h⟩






end Erdos188.Mixed.Link




/-! The two-cut part of §8. One charged interval is chosen inside an
    ordered patch. Instead of an explicit five-to-two pigeonhole count,
    test a slot missed by each of the two putative boundary pairs. -/
namespace Erdos188.Mixed.Pivot
open Coordinates Link



variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {p q : State R} {Z K B U V : State R → Prop} {μ : (State R → Prop) → Bool}
variable {f : State R → R}

def LocalAdd (Z : State R → Prop) (μ : (State R → Prop) → Bool) : Prop :=
  ∀ A B E, CompactOpenIn Z A → CompactOpenIn Z B → CompactOpenIn Z E →
    (∀ x, E x ↔ A x ∨ B x) → (∀ x, A x → B x → False) →
    μ E = (μ A ^^ μ B)

section LocalAdd
open Erdos188.Charge
variable {W X : Type} {s : Scheme W X} {code : Nat → W} {ν : W → Bool}

theorem test_for (c : Chart s R) (complete : Complete R) (sys : TestSpace s code)
    (b : CompactOpenIn (c.Z ν) B) : ∃ u, c.represents ν u B := by
  obtain ⟨u,h,k⟩ := c.extension complete sys b (fun z m => (b.inside z m).1)
  refine ⟨u,?_⟩
  intro x e
  constructor
  · intro m
    obtain ⟨z,d,rfl⟩ := h.1 x m
    exact ⟨z,h.2 z d ⟨d,e⟩ m,rfl⟩
  · rintro ⟨z,m,rfl⟩
    have g := b.inside _ m
    exact k z m ⟨g.1,g.2.1⟩

theorem chart_add (c : Chart s R) (complete : Complete R) (sys : TestSpace s code)
    (add : s.Additive ν) : LocalAdd (c.Z ν) (c.charge ν) := by
  intro A B E ha hb he eq dis
  obtain ⟨a,ar⟩ := test_for c complete sys ha
  obtain ⟨b,br⟩ := test_for c complete sys hb
  obtain ⟨d,dr⟩ := sys.diff b a
  obtain ⟨u,ur⟩ := sys.union a d
  have rd : c.represents ν d B := by
    intro x hx
    rw [dr,ar x hx,br x hx]
    refine ⟨And.left,fun k => ⟨k,?_⟩⟩
    rintro ⟨p,hp,rfl⟩
    obtain ⟨q,hq,link⟩ := k
    have t := c.inj q p (hb.inside _ hq).1 (ha.inside _ hp).1 hx.1 link
    exact dis p hp (t ▸ hq)
  have ru : c.represents ν u E := by
    intro x hx
    rw [ur,ar x hx,rd x hx]
    constructor
    · rintro (⟨z,h,rfl⟩ | ⟨z,h,rfl⟩)
      · exact ⟨z,(eq z).mpr (.inl h),rfl⟩
      · exact ⟨z,(eq z).mpr (.inr h),rfl⟩
    · rintro ⟨z,h,rfl⟩
      exact ((eq z).mp h).elim (fun v => .inl ⟨z,v,rfl⟩) (fun v => .inr ⟨z,v,rfl⟩)
  rw [c.charge_read sys add ar,c.charge_read sys add rd,c.charge_read sys add ru]
  exact add _ _ _ ⟨ur,fun x h k => ((dr x).mp k).2 h⟩
end LocalAdd

def ScalarCont (f : State R → R) :=
  ∀ s p, StateLim s p → Lim (fun i => f (s i)) (f p)

def StrictOrder (K : State R → Prop) (f : State R → R) :=
  ∀ x y, K x → K y → f x = f y → x=y

def OrderConvex (f : State R → R) (K B : State R → Prop) :=
  ∀ x y z, B x → K y → B z → f x < f y → f y < f z → B y

theorem bounded_range (complete : Complete R) (co : CompactSet K)
    (cont : ScalarCont f) :
    ∃ l r, ∀ x, K x → l < f x ∧ f x < r := by
  apply Classical.byContradiction
  intro bad
  have pick (n : Nat) : ∃ x, K x ∧ ¬(-(n:R)<f x ∧ f x<(n:R)) := by
    apply Classical.byContradiction
    intro no
    exact bad ⟨_,_,fun x m => Classical.byContradiction (fun a => no ⟨x,m,a⟩)⟩
  let g := fun n => Classical.choose (pick n)
  have spec (n) : K (g n) ∧ ¬(-((n:Nat):R) < f (g n) ∧ f (g n)<(n:R)) :=
    Classical.choose_spec (pick n)
  obtain ⟨σ,late,z,_,seq⟩ := co g (fun n => (spec n).1)
  obtain ⟨M,_,⟨N,h⟩⟩ := (cont _ _ seq).bound
  obtain ⟨k,hn⟩ := arch complete M
  have hi : k ≤ σ (N+k) := Nat.le_trans (Nat.le_add_left _ _) (late _)
  have a := Erdos188.OrderFacts.rule_natCast_le_natCast_of_le (R:=R) _ _ hi
  have b := h (N+k) (Nat.le_add_right _ _)
  exact (spec (σ (N+k))).2 (by grind)


theorem separated_values (complete : Complete R)
    (cont : ScalarCont f) (inj : StrictOrder K f) (co : CompactSet K)
    (sub : ∀ x, K x → Z x) (h : CompactOpenIn Z B) (bk : ∀ x, B x → K x) :
    ∃ δ, 0 < δ ∧ ∀ x y, B x → K y → ¬ B y → ¬ Within δ (f x) (f y) := by
  apply Classical.byContradiction
  intro bad
  let t := basicScale complete
  have pick n : ∃ z : State R × State R, B z.1 ∧ K z.2 ∧ ¬ B z.2 ∧
      Within (t.val n) (f z.1) (f z.2) := by
    apply Classical.byContradiction
    intro no
    exact bad ⟨_,t.pos n,fun x y b k u d => no ⟨(x,y),b,k,u,d⟩⟩
  let A := fun n => (Classical.choose (pick n)).1
  let D := fun n => (Classical.choose (pick n)).2
  have w n : B (A n) ∧ K (D n) ∧ ¬B (D n) ∧ Within (t.val n) (f (A n)) (f (D n)) :=
    Classical.choose_spec (pick n)
  obtain ⟨σ,l,x,m,s⟩ := h.compact A (fun i => (w i).1)
  obtain ⟨τ,r,y,k,u⟩ := co (fun i => D (σ i)) (fun i => (w _).2.1)
  have l' (i) := (w (σ (τ i))).2.2.2
  have eq : Lim (fun i => f (D (σ (τ i)))) (f x) := by
    intro ε e
    have a : 0 < ε/2 := by grind
    apply (((cont _ _ (s.subseq r)) _ a).both ((t.null.subseq (l.comp r)).below _ a)).map
    intro i b
    have v := l' i
    unfold Within at v
    grind
  have xy := inj x y (bk x m) k (eq.unique (cont _ _ u))
  subst y
  obtain ⟨i,d⟩ := (h.rel _ _ u (fun i => sub _ (w _).2.1) m).pick
  exact (w _).2.2.1 d

theorem order_split (cont : ScalarCont f) (b : CompactOpenIn Z B)
    (a : R) (miss : ∀ p, B p → f p ≠ a) :
    CompactOpenIn Z (fun p => B p ∧ f p < a) ∧
    CompactOpenIn Z (fun p => B p ∧ a < f p) := by
  have split {p} (m : B p) : f p < a ∨ a < f p := by
    have := miss _ m
    grind
  constructor
  · refine ⟨fun _ m => b.inside _ m.1,b.compact.subset ?_ (fun _ m => m.1),?_⟩
    · intro s p l h
      have m := b.compact.closed s p l (fun i => (h i).1)
      refine ⟨m,(split m).resolve_right ?_⟩
      intro t
      obtain ⟨n,k⟩ := ((cont _ _ l).above _ t).pick
      exact Std.lt_irrefl (Std.lt_trans (h n).2 k)
    · exact fun s p l h m => (b.rel _ _ l h m.1).both ((cont _ _ l).below _ m.2)
  · refine ⟨fun _ m => b.inside _ m.1,b.compact.subset ?_ (fun _ m => m.1),?_⟩
    · intro s p l h
      have m := b.compact.closed s p l (fun i => (h i).1)
      refine ⟨m,(split m).resolve_left ?_⟩
      intro t
      obtain ⟨n,k⟩ := ((cont _ _ l).below _ t).pick
      exact Std.lt_irrefl (Std.lt_trans (h n).2 k)
    · exact fun s p l h m => (b.rel _ _ l h m.1).both ((cont _ _ l).above _ m.2)

theorem positive_span (complete : Complete R) {a b : R} (h : 0 < b) :
    ∃ n : Nat, a < (n:R)*b := by
  obtain ⟨n,w⟩ := arch complete (a*b⁻¹)
  exact ⟨n,(Erdos188.OrderFacts.rule_mul_inv_lt_iff_lt_mul _ _ h).mp w⟩


/-- A charged interval exists even for an unbounded-variation charge.
    Start with any charged clopen B. Every cut through a complementary
    point discards at least the fixed gap δ in order-coordinate span. -/
theorem odd_interval (complete : Complete R) (add : LocalAdd Z μ)
    (cont : ScalarCont f) (inj : StrictOrder K f) (co : CompactSet K)
    (sub : ∀ x, K x → Z x) (h : CompactOpenIn Z B) (bk : ∀ x, B x → K x)
    (odd : μ B = true) :
    ∃ I, CompactOpenIn Z I ∧ (∀ x, I x → B x) ∧ μ I=true ∧ OrderConvex f K I := by
  obtain ⟨δ,pos,gap⟩ := separated_values complete cont inj co sub h bk
  obtain ⟨L,R',bounds⟩ := bounded_range complete co cont
  obtain ⟨N,hN⟩ := positive_span complete (a:=R'-L) pos
  suffices aux : ∀ n : Nat, ∀ A, CompactOpenIn Z A → (∀ x, A x → B x) →
      μ A = true → OrderConvex f B A → ∀ l r : R, r-l < (n:R)*δ →
      (∀ x, A x → l ≤ f x ∧ f x ≤ r) →
      ∃ I, CompactOpenIn Z I ∧ (∀ x, I x → B x) ∧ μ I=true ∧ OrderConvex f K I by
    exact aux N B h (fun _ m => m) odd (fun _ _ _ _ m _ _ _ => m) L R' hN
      (fun x m => by have := bounds x (bk _ m); grind)
  intro n
  induction n with
  | zero =>
    intro A ca ab unit cv l r span b
    rw [Erdos188.OrderFacts.rule_natCast_zero] at span
    have no (x) (m : A x) : False := by have := b _ m; grind
    exact ⟨A,ca,ab,unit,fun _ _ _ m => False.elim (no _ m)⟩
  | succ n ih =>
    intro A ca ab unit cv l r span b
    by_cases endNow : OrderConvex f K A
    · exact ⟨A,ca,ab,unit,endNow⟩
    unfold OrderConvex at endNow
    obtain ⟨x,t⟩ := Classical.not_forall.mp endNow
    obtain ⟨y,t⟩ := Classical.not_forall.mp t
    obtain ⟨z,t⟩ := Classical.not_forall.mp t
    have get : A x ∧ K y ∧ A z ∧ f x < f y ∧ f y < f z ∧ ¬A y := by
      grind
    obtain ⟨ax,ky,az,xy,yz,ny⟩ := get
    have by' : ¬ B y := fun m => ny (cv x y z ax m az xy yz)
    have miss (w) (m : A w) : f w ≠ f y :=
      fun e => ny ((inj w y (bk _ (ab _ m)) ky e) ▸ m)
    obtain ⟨left,right⟩ := order_split cont ca _ miss
    have sum := add _ _ _ left right ca
      (fun x => by by_cases m : A x
                   · have := miss _ m; grind
                   · grind)
      (fun _ a b => Std.lt_irrefl (Std.lt_trans a.2 b.2))
    rw [unit] at sum
    rw [Erdos188.OrderFacts.rule_natCast_succ] at span
    have bx := b x ax
    have bz := b z az
    cases e : μ (fun p => A p ∧ f p < f y)
    · rw [e,Bool.false_xor] at sum
      refine ih _ right (fun _ m => ab _ m.1) sum.symm ?_ (f y + δ) r (by grind) ?_
      · intro a w z p q d aw wz
        exact ⟨cv _ _ _ p.1 q d.1 aw wz,Std.lt_trans p.2 aw⟩
      · rintro w ⟨m,v⟩
        have far := gap _ _ (ab w m) ky by'
        unfold Within at far
        have := b _ m
        grind
    · refine ih _ left (fun _ m => ab _ m.1) e ?_ l (f y-δ) (by grind) ?_
      · intro a w z p q d aw wz
        exact ⟨cv _ _ _ p.1 q d.1 aw wz,Std.lt_trans wz d.2⟩
      · rintro w ⟨m,v⟩
        have far := gap _ _ (ab w m) ky by'
        unfold Within at far
        have := b _ m
        grind


/-- A crossing of the upper end of an interval, with no intermediate
    point of the ordered compact patch. -/
def Crossing (K : State R → Prop) (f : State R → R) (I : State R → Prop)
    (p q : State R) :=
  I p ∧ K q ∧ ¬I q ∧ f p < f q ∧
    ∀ z, K z → f p < f z → f z < f q → False

theorem crossing_unique (inj : StrictOrder K f) (cv : OrderConvex f K B)
    (sub : ∀ z, B z → K z) {p q u v : State R}
    (h : Crossing K f B p q) (k : Crossing K f B u v) : p=u ∧ q=v := by
  have outside {p q : State R} (c : Crossing K f B p q) (x) (m : B x) :
      ¬f p < f x := by
    intro lt
    rcases Std.lt_trichotomy (f x) (f q) with a | e | b
    · exact c.2.2.2.2 _ (sub _ m) lt a
    · exact c.2.2.1 ((inj x q (sub _ m) c.2.1 e) ▸ m)
    · exact c.2.2.1 (cv p q x c.1 c.2.1 m c.2.2.2.1 b)
  have same : p=u := by
    have a := outside h u k.1
    have b := outside k p h.1
    exact inj p u (sub _ h.1) (sub _ k.1) (by grind)
  subst u
  refine ⟨rfl,?_⟩
  rcases Std.lt_trichotomy (f q) (f v) with a | e | b
  · exact False.elim (k.2.2.2.2 _ h.2.1 h.2.2.2.1 a)
  · exact inj _ _ h.2.1 k.2.1 e
  · exact False.elim (h.2.2.2.2 _ k.2.1 k.2.2.2.1 b)

def Touch (T : List Nat) (j : Nat) := j ∈ T ∨ j+1 ∈ T

theorem touches_two (i : Nat) (hi : i < 9) (j k : Nat) (hj : j < 8) (hk : k < 8) :
    ∃ T ∈ marks, i ∉ T ∧ Touch T j ∧ Touch T k := by
  have e : (List.range 9).all (fun i => (List.range 8).all (fun j =>
      (List.range 8).all (fun k => marks.any fun t => !t.contains i &&
        (t.contains j || t.contains (j+1)) && (t.contains k || t.contains (k+1))))) = true := by
    decide
  have b := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp e i
    (List.mem_range.mpr hi)) j (List.mem_range.mpr hj)) k (List.mem_range.mpr hk)
  simpa [List.any_eq_true,Touch,and_assoc] using b

variable {i : Nat} {C : Pt R → Prop}

/-- Pairs that share all eight incident channels are prohibited by
    one intermediate window. The quantified slot can depend on p,q. -/
def Missing (K : State R → Prop) (C : Pt R → Prop) (i : Nat) :=
  ∀ p q, K p → K q → p ≠ q → ∃ j < 8, ∀ T ∈ marks,
    i ∉ T → Linked (Carrier C T) p q → ¬ Touch T j

def NoMiddle (K : State R → Prop) (C : Pt R → Prop) (i : Nat) (f : State R → R) :=
  ∀ T ∈ marks, i ∉ T → ∀ x y z, K x → K y → K z →
    Linked (Carrier C T) x z → f x < f y → f y < f z → False

theorem one_cut_misses (inj : StrictOrder K f) (cv : OrderConvex f K B)
    (sub : ∀ z, B z → K z) (miss : Missing K C i) :
    ∃ j < 8, ∀ T ∈ marks, i ∉ T → ∀ x y,
      Crossing K f B x y → Linked (Carrier C T) x y → ¬ Touch T j := by
  by_cases h : ∃ p q, Crossing K f B p q
  · obtain ⟨p,q,k⟩ := h
    obtain ⟨j,hj,e⟩ := miss p q (sub _ k.1) k.2.1
      (fun m => Std.lt_irrefl (show f p < f p by simpa [←m] using k.2.2.2.1))
    refine ⟨j,hj,?_⟩
    intro T ht ne x y a
    obtain ⟨rfl,rfl⟩ := crossing_unique inj cv sub k a
    exact e T ht ne
  · exact ⟨0,by decide,fun _ _ _ x y c => False.elim (h ⟨x,y,c⟩)⟩

theorem two_cuts (hi : i < 9) (inj : StrictOrder K f) (cv : OrderConvex f K B)
    (sub : ∀ z, B z → K z) (miss : Missing K C i) (mid : NoMiddle K C i f)
    (cross : ∀ T ∈ marks, i ∉ T → ∃ x y, B x ∧ K y ∧ ¬B y ∧ Linked (Carrier C T) x y) :
    False := by
  let g := fun z => -f z
  have ri : StrictOrder K g := fun p q a b e => inj p q a b (by dsimp [g] at e; grind)
  have rc : OrderConvex g K B := by
    intro x y z a b c l r
    dsimp [g] at l r
    exact cv z y x c b a (by grind) (by grind)
  obtain ⟨j,hj,le⟩ := one_cut_misses inj cv sub miss
  obtain ⟨k,hk,ge⟩ := one_cut_misses ri rc sub miss
  obtain ⟨T,ht,ne,tj,tk⟩ := touches_two i hi j k hj hk
  obtain ⟨x,y,b,z,n,L⟩ := cross T ht ne
  rcases Std.lt_trichotomy (f x) (f y) with lt | eq | gt
  · exact le T ht ne x y ⟨b,z,n,lt,fun w p =>
      mid T ht ne x w y (sub _ b) p z L⟩ L tj
  · exact n ((inj x y (sub _ b) z eq) ▸ b)
  · have rev : Linked (Carrier C T) y x := by
      obtain ⟨H,h,k,l,r⟩ := L
      exact ⟨H,h,k,r,l⟩
    apply ge T ht ne x y _ L tk
    refine ⟨b,z,n,by dsimp [g]; grind,?_⟩
    intro w p u v
    dsimp [g] at u v
    exact mid T ht ne y w x z p (sub _ b) rev (by grind) (by grind)


variable {D : State R → Prop}

theorem list_tail {A : Type} {P : A → Nat → Prop} (l : List A)
    (h : ∀ a ∈ l, Tail (P a)) : Tail (fun n => ∀ a ∈ l, P a n) := by
  induction l with
  | nil => exact ⟨0,fun _ _ _ x => False.elim (List.not_mem_nil x)⟩
  | cons a l ih =>
    apply ((h a (.head _)).both (ih (fun u m => h u (.tail _ m)))).map
    intro n k u x
    rcases List.mem_cons.mp x with e | e
    · subst u; exact k.1
    · exact k.2 _ e

def Stationary (S : State R → Prop) (p : State R) :=
  ∀ B, Joined B → B p → (∀ q, B q → S q) → ∀ q, B q → q=p

theorem inside_ordered_patch (complete : Complete R) (hi : i < 9)
    (p : State R) (cl : ClosedIn D Z) (cc : PointClosed C)
    (sup : SupportAt Z μ p) (add : LocalAdd Z μ)
    (on : ∀ T ∈ marks, ∀ z, Z z → Carrier C T z)
    (kills : ∀ T ∈ marks, KillsCuts D Z (Carrier C T) μ)
    (stationary : ∀ T ∈ marks, i ∉ T → Stationary (Carrier C T) p)
    (co : CompactSet K) (sub : ∀ z, K z → Z z)
    (op : StateOpen V) (vp : V p) (chart : ∀ z, V z → D z)
    (near : ∀ z, V z → Z z → K z)
    (cont : ScalarCont f) (inj : StrictOrder K f)
    (miss : Missing K C i) (mid : NoMiddle K C i f) : False := by
  let t := basicScale complete
  have pick (n) :
      ∃ I, CompactOpenIn Z I ∧ (∀ z, I z → K z) ∧ μ I=true ∧
        OrderConvex f K I ∧ (∀ z, I z → Close (t.val n) p z) := by
    let W := fun z => V z ∧ Close (t.val n) p z
    have openW : StateOpen W := fun _ h _ l =>
      (op _ h.1 _ l).both (close_open p _ _ h.2 _ l)
    obtain ⟨B,b,small,odd⟩ := sup.2 W openW ⟨vp,Close.self _ (t.pos n)⟩
    have bk (z) (m : B z) := near _ (small z m).1 (b.inside z m)
    obtain ⟨I,k,r,g,l⟩ := odd_interval complete add cont inj co sub b bk odd
    exact ⟨I,k,fun _ m => bk _ (r _ m),g,l,fun _ m => (small _ (r _ m)).2⟩
  let I := fun n => Classical.choose (pick n)
  have e (n) : CompactOpenIn Z (I n) ∧ (∀ z, I n z → K z) ∧ μ (I n)=true ∧
      OrderConvex f K (I n) ∧ (∀ z, I n z → Close (t.val n) p z) :=
    Classical.choose_spec (pick n)
  let Cross := fun (T : List Nat) (n : Nat) =>
    i ∉ T → ∃ x y, I n x ∧ K y ∧ ¬I n y ∧ Linked (Carrier C T) x y
  have success (T) (ht : T ∈ marks) : Tail (Cross T) := by
    by_cases it : i ∈ T
    · exact ⟨0,fun _ _ ne => False.elim (ne it)⟩
    obtain ⟨H,h,hp,hv⟩ := tiny_cut complete (carrier_closed cc T)
      (on T ht _ sup.1) (stationary T ht it) op vp
    obtain ⟨r,rp,small⟩ := h.rel.ball complete hp
    apply (t.null.below _ rp).map
    intro n lt _
    have a := e n
    have ih (z) (m : I n z) :=
      small _ (on T ht _ (a.1.inside _ m)) ((a.2.2.2.2 _ m).widen (by grind))
    obtain ⟨x,y,_,zy,_,hy,b,nb,_,S,j,k,l,w⟩ :=
      linked_across_test complete cl (kills T ht) h (fun z m => chart _ (hv z m))
        a.1 ih a.2.2.1
    exact ⟨x,y,b,near y (hv _ hy) zy,nb,S,j,fun z m => h.inside _ (k z m),l,w⟩
  obtain ⟨n,nice⟩ := (list_tail (P:=Cross) marks success).pick
  exact two_cuts hi inj (e n).2.2.2.1 (e n).2.1 miss mid nice

theorem pivot_exclusion (complete : Complete R) (hi : i < 9)
    (cl : ClosedIn D Z) (cc : PointClosed C)
    (sup : SupportAt Z μ p) (add : LocalAdd Z μ)
    (on : ∀ T ∈ marks, ∀ z, Z z → Carrier C T z)
    (kills : ∀ T ∈ marks, KillsCuts D Z (Carrier C T) μ)
    (stationary : ∀ T ∈ marks, i ∉ T → Stationary (Carrier C T) p)
    (op : StateOpen U) (up : U p) (chart : ∀ z, U z → D z)
    (cont : ScalarCont f) (inj : StrictOrder (fun z => Z z ∧ U z) f)
    (miss : Missing (fun z => Z z ∧ U z) C i)
    (mid : NoMiddle (fun z => Z z ∧ U z) C i f) : False := by
  obtain ⟨r,rp,small⟩ := op.ball complete up
  have half : 0 < r/2 := by grind
  let K := slice Z p (r/2)
  have ku (z) (m : K z) : Z z ∧ U z := by
    refine ⟨m.1,small z ?_⟩
    have b := m.2
    unfold InBox Band at b
    unfold Close Within
    grind
  have co : CompactSet K := by
    refine (slice_compact complete (S:=fun _ => True) (fun _ _ _ _ => trivial)
      p _ half).subset ?_ (fun z h => ⟨trivial,h.2⟩)
    intro s q l m
    have b := box_closed p (r/2) s q l (fun n => (m n).2)
    have a : Close r p q := by unfold InBox Band at b; unfold Close Within; grind
    exact ⟨cl _ _ (chart _ (small _ a)) l (fun n => (m n).1),b⟩
  exact inside_ordered_patch complete hi p cl cc sup add on kills stationary co
    (fun z m => m.1) (close_open p _) (Close.self p half)
    (fun z m => chart z (small _ (m.widen (by grind)))) (fun _ m h => ⟨h,m.box⟩)
    cont (fun a b h k => inj a b (ku _ h) (ku _ k))
    (fun a b h k => miss a b (ku _ h) (ku _ k))
    (fun T h n a b c u v w => mid T h n a b c (ku _ u) (ku _ v) (ku _ w))


/-- Opposite sides of a unit circle, in either order. -/
def Straddled (z a b : Pt R) :=
  (sqd a z < 1 ∧ 1 < sqd b z) ∨ (1 < sqd a z ∧ sqd b z < 1)

variable {O : Pt R → Prop}

theorem side_fixed (env : UnitEnvelope C O) {T : List Nat}
    (link : Linked (Carrier C T) p q) {j : Nat} (hj : j ∈ T) {o : Pt R} (ho : O o)
    (a : sqd (markAt p j) o < 1) (b : 1 < sqd (markAt q j) o) : False := by
  obtain ⟨S,h,k,l,r⟩ := link
  let A := fun u => sqd (markAt u j) o < 1
  let B := fun u => 1 < sqd (markAt u j) o
  have fa : StateOpen A := fun _ d _ seq => (moving_distance j o seq).below _ d
  have fb : StateOpen B := fun _ d _ seq => (moving_distance j o seq).above _ d
  have all (u) (m : S u) : A u ∨ B u := by
    have ne := env.excludes _ _ ((k u m).2 _ hj) ho
    unfold A B; grind
  exact h A B fa fb all (fun _ _ i j => Std.lt_irrefl (Std.lt_trans i j)) p q l r a b

theorem no_straddle_unit (complete : Complete R) (env : UnitEnvelope C O) {T : List Nat}
    (link : Linked (Carrier C T) p q) {j : Nat} (hj : j ∈ T) {z : Pt R} (cz : C z)
    (w : Straddled z (markAt p j) (markAt q j)) : False := by
  obtain ⟨Y,y,c⟩ := open_approx (basicScale complete) (env.dense _ cz)
  have A := (c.dist (markAt p j)).lim
  have B := (c.dist (markAt q j)).lim
  rcases w with ⟨a,b⟩ | ⟨a,b⟩
  · rw [sqd_symm] at a b
    obtain ⟨k,u,v⟩ := ((A.below _ a).both (B.above _ b)).pick
    rw [sqd_symm] at u v
    exact side_fixed env link hj (y _) u v
  · rw [sqd_symm] at a b
    obtain ⟨k,u,v⟩ := ((A.above _ a).both (B.below _ b)).pick
    rw [sqd_symm] at u v
    obtain ⟨S,h,j',l,r⟩ := link
    exact side_fixed env ⟨S,h,j',r,l⟩ hj (y _) v u

/-- Geometric sufficient conditions on a patch. These require actual
    pairs of strict distance comparisons and actual unit windows,
    and are independent of the charge and of carriers' components. -/
structure PivotTests (K : State R → Prop) (C : Pt R → Prop) (i : Nat) (f : State R → R) : Prop where
  inj : StrictOrder K f
  middle : ∀ T ∈ marks, i ∉ T → ∀ x y z, K x → K y → K z →
    f x < f y → f y < f z → ∃ j ∈ T, ∃ a, C a ∧ Straddled a (markAt x j) (markAt z j)
  gap : ∀ x y, K x → K y → x ≠ y → ∃ a v, norm2 v = 1 ∧
    ∀ j < 8, ∀ k, k = j ∨ k = j+1 → k ≠ i →
      Straddled (window a v j) (markAt x k) (markAt y k)

theorem PivotTests.missing (h : PivotTests K C i f) (complete : Complete R)
    (env : UnitEnvelope C O) : Missing K C i := by
  intro x y a b ne
  obtain ⟨z,v,u,t⟩ := h.gap x y a b ne
  obtain ⟨j,hj,w⟩ := env.cover _ _ u
  refine ⟨j,hj,?_⟩
  intro T _ it k hit
  rcases hit with h | h
  · exact no_straddle_unit complete env k h w
      (t _ hj _ (.inl rfl) (fun e => it (e ▸ h)))
  · exact no_straddle_unit complete env k h w
      (t _ hj _ (.inr rfl) (fun e => it (e ▸ h)))

theorem PivotTests.middle_free (h : PivotTests K C i f) (complete : Complete R)
    (env : UnitEnvelope C O) : NoMiddle K C i f := by
  intro T ht it x y z a b c l u v
  obtain ⟨j,hj,o,co,s⟩ := h.middle T ht it x y z a b c u v
  exact no_straddle_unit complete env l hj co s

/-- In a pivot patch with the geometric comparisons established,
    some nonpivot mixed carrier has a genuine arm at each point of
    the charge support. This is the contrapositive needed in §8.2. -/
theorem ordered_patch_arm (complete : Complete R) (hi : i < 9)
    (cl : ClosedIn D Z) (cc : PointClosed C) (env : UnitEnvelope C O)
    (sup : SupportAt Z μ p) (add : LocalAdd Z μ)
    (on : ∀ T ∈ marks, ∀ z, Z z → Carrier C T z)
    (kills : ∀ T ∈ marks, KillsCuts D Z (Carrier C T) μ)
    (op : StateOpen U) (up : U p) (chart : ∀ z, U z → D z)
    (cont : ScalarCont f) (tests : PivotTests (fun z => Z z ∧ U z) C i f) :
    ∃ T ∈ marks, i ∉ T ∧ ∃ S, UnitArm C p T S := by
  apply Classical.byContradiction
  intro no
  apply pivot_exclusion complete hi cl cc sup add on kills _ op up chart cont tests.inj
    (tests.missing complete env) (tests.middle_free complete env)
  intro T ht it S j m k z v
  apply Classical.byContradiction
  intro ne
  exact no ⟨T,ht,it,S,j,m,⟨z,v,ne⟩,fun q n => (k _ n).1,fun q n => (k _ n).2⟩


/-- Direct version on the chart of a mixed scalar extracted from
    the mesh. No interval or paired-link data are taken as inputs. -/
theorem mixed_ordered_arm {W X : Type} {s : Charge.Scheme W X}
    {code : Nat → W} {ν : W → Bool} {cut : Incidence.Tag → W → Prop}
    (c : Chart s R) (complete : Complete R) (sys : TestSpace s code)
    (env : UnitEnvelope C O) (cc : PointClosed C)
    (recognize : c.Recognizes C cut) (scalar : Bridge.Scalar s.Join cut .mixed ν)
    (hi : i < 9) (mem : c.Z ν p) (op : StateOpen U) (up : U p)
    (chart : ∀ z, U z → c.D z) (cont : ScalarCont f)
    (tests : PivotTests (fun z => c.Z ν z ∧ U z) C i f) :
    ∃ T ∈ marks, i ∉ T ∧ ∃ S, UnitArm C p T S := by
  obtain ⟨on,kills⟩ := c.mixed_profiles complete sys cc recognize scalar
  exact ordered_patch_arm complete hi (c.closed_support ν) cc env (c.support mem)
    (chart_add c complete sys scalar.2.1) on kills op up chart cont tests




end Erdos188.Mixed.Pivot

/-! Persistent witnesses imply an ordered support patch via two-point
    secant normalization in the ambient four Cartesian coordinates. -/
namespace Erdos188.Mixed.Secants
open Coordinates Pivot Link


variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {p q : State R} {P Q : Nat → State R} {t : Scale R}

def minus (a b : Pt R) : Pt R := (a.1-b.1,a.2-b.2)
def plus (a b : Pt R) : Pt R := (a.1+b.1,a.2+b.2)
def dot (a b : Pt R) : R := a.1*b.1+a.2*b.2
def wedge (a b : Pt R) : R := a.1*b.2-a.2*b.1
def spin (v N : Pt R) : Pt R := (N.1*v.1-N.2*v.2,N.1*v.2+N.2*v.1)
def site (p : State R) (j : Nat) (N : Pt R) := plus (markAt p j) (spin p.2 N)
def height (v : Pt R) (p : State R) := wedge v p.2

def apart (p q : State R) := sqd q.1 p.1 + sqd q.2 p.2

theorem apart_pos (ne : p ≠ q) : 0 < apart p q := by
  have a := Erdos188.OrderFacts.rule_sq_nonneg (a:=q.1.1-p.1.1)
  have b := Erdos188.OrderFacts.rule_sq_nonneg (a:=q.1.2-p.1.2)
  have c := Erdos188.OrderFacts.rule_sq_nonneg (a:=q.2.1-p.2.1)
  have d := Erdos188.OrderFacts.rule_sq_nonneg (a:=q.2.2-p.2.2)
  unfold apart
  by_cases h : q.1 = p.1
  · have t := sqd_nonzero (show q.2 ≠ p.2 from fun e => ne (Prod.ext h e).symm)
    unfold sqd at *
    grind
  · have t := sqd_nonzero h
    unfold sqd at *
    grind

theorem apart_lim (l : StateLim P p) (r : StateLim Q p) :
    Lim (fun n => apart (P n) (Q n)) 0 := by
  have h := (((r.x.sub l.x).square).add (r.y.sub l.y).square).add
            (((r.v.sub l.v).square).add (r.w.sub l.w).square)
  rw [show (p.1.1-p.1.1)^2 + (p.1.2-p.1.2)^2 + ((p.2.1-p.2.1)^2 + (p.2.2-p.2.2)^2) = 0 by grind] at h
  exact h

theorem root_zero {f : Nat → R} (h : Lim f 0) (p : ∀ n, 0 < f n) (s : Root R) :
    Lim (fun n => s.root (f n)) 0 := by
  intro ε e
  apply (h.below _ (Erdos188.OrderFacts.rule_sq_pos (show ε ≠ 0 by grind))).map
  intro n hn
  have sq := s.square _ (p n)
  have pos := s.positive _ (p n)
  have lt : s.root (f n) < ε := by
    by_cases g : s.root (f n) < ε
    · exact g
    · have h₁ := Erdos188.OrderFacts.rule_mul_nonneg (show 0 ≤ s.root (f n)-ε by grind)
          (show 0 ≤ s.root (f n)+ε by grind)
      grind
  grind

structure PairJet (t : Scale R) (P Q : Nat → State R) (p : State R) (a b : Pt R) : Prop where
  left : StateLim P p
  right : StateLim Q p
  base : PointJet t (fun n => minus (Q n).1 (P n).1) (0,0) a
  step : PointJet t (fun n => minus (Q n).2 (P n).2) (0,0) b
  unit : sphere a.1 a.2 b.1 b.2

theorem normalize_pair (complete : Complete R) (l : StateLim P p) (r : StateLim Q p)
    (ne : ∀ n, P n ≠ Q n) :
    ∃ σ, Later σ ∧ ∃ t a b, PairJet t (fun n => P (σ n)) (fun n => Q (σ n)) p a b := by
  obtain ⟨s⟩ := root_exists complete
  let d := fun n => s.root (apart (P n) (Q n))
  have pos n : 0 < d n := s.positive _ (apart_pos (ne n))
  have lim : Lim d 0 := root_zero (apart_lim l r) (fun n => apart_pos (ne n)) s
  have sn (n) : sphere (((Q n).1.1-(P n).1.1-0)*(d n)⁻¹)
      (((Q n).1.2-(P n).1.2-0)*(d n)⁻¹)
      (((Q n).2.1-(P n).2.1-0)*(d n)⁻¹)
      (((Q n).2.2-(P n).2.2-0)*(d n)⁻¹) := by
    apply sphere_normalize _ (pos n)
    have h : (d n)^2 = apart (P n) (Q n) := s.square _ (apart_pos (ne n))
    unfold apart sqd at h
    grind
  obtain ⟨σ,hσ,a,b,c,e,A,B,C,E,unit⟩ := sphere_subsequence complete sn
  let scale : Scale R := ⟨fun n => d (σ n),fun n => pos _,lim.subseq hσ⟩
  refine ⟨σ,hσ,scale,(a,b),(c,e),l.subseq hσ,r.subseq hσ,?_,?_,unit⟩
  · exact ⟨jet_normalize scale _ A,jet_normalize scale _ B⟩
  · exact ⟨jet_normalize scale _ C,jet_normalize scale _ E⟩

variable {a b v N : Pt R} {X Y : Nat → Pt R}

omit [IsStrictOrderedRing R] in
theorem jet_same {f g : Nat → R} {x u : R} (h : Jet t f x u) (e : ∀ n, f n = g n) :
    Jet t g x u := by
  have k := funext e
  exact k ▸ h

theorem jet_vanish {f g : Nat → R} {y u : R} (h : Jet t f 0 u) (k : Lim g y) :
    Jet t (fun n => f n * g n) 0 (u*y) := by
  have l := h.lim.mul k
  rw [show (0:R)*y=0 by grind] at l
  refine ⟨l,?_⟩
  apply (h.rate.mul k).same
  intro n
  grind

theorem moving_unit (h : PointJet t X (0,0) a)
    (l : Lim (fun n => (Y n).1) v.1) (r : Lim (fun n => (Y n).2) v.2)
    (u : ∀ n, norm2 (Y n) = 1) :
    Jet t (fun n => sqd (X n) (Y n)) 1 (-2*dot a v) := by
  have q := (h.fst.square.add h.snd.square).add (Jet.const t 1)
  have m := (jet_vanish h.fst l).add (jet_vanish h.snd r)
  apply jet_same ((q.sub ((Jet.const t 2).mul m)).cast (by grind) (by unfold dot; grind))
  intro n
  have eq := u n
  unfold sqd norm2 at *
  grind

theorem jet_const_rate {x u : R} {f : Nat → R} (h : Jet t f x u) (eq : ∀ n, f n = x) :
    u = 0 := by
  rcases Std.lt_trichotomy u 0 with l|k|r
  · obtain ⟨n,z⟩ := (h.neg l).pick
    exact False.elim (Std.lt_irrefl ((eq n) ▸ z))
  · exact k
  · obtain ⟨n,z⟩ := (h.pos r).pick
    exact False.elim (Std.lt_irrefl ((eq n) ▸ z))

theorem PairJet.normal (h : PairJet t P Q p a b) (l : ∀ n, norm2 (P n).2 = 1)
    (r : ∀ n, norm2 (Q n).2 = 1) : dot b p.2 = 0 := by
  let v := fun n => (0-(P n).2.1,0-(P n).2.2)
  have z := moving_unit (Y:=v) (v:=(0-p.2.1,0-p.2.2)) h.step
    (by exact ((Lim.const 0).sub h.left.v))
    (by exact ((Lim.const 0).sub h.left.w))
    (by intro n; have e := l n; unfold norm2 at *; dsimp [v]; grind)
  have e := jet_const_rate z (by
    intro n
    have e := r n
    dsimp [minus,sqd,v,norm2] at *
    grind)
  dsimp [dot] at *
  grind

theorem PairJet.mark (h : PairJet t P Q p a b) (j : Nat) :
    PointJet t (fun n => minus (markAt (Q n) j) (markAt (P n) j)) (0,0) (window a b j) := by
  constructor
  · apply jet_same ((h.base.fst.add ((Jet.const t (j:R)).mul h.step.fst)).cast
        (by grind) (by dsimp [window]; grind))
    intro n
    dsimp [minus,markAt,window]; grind
  · apply jet_same ((h.base.snd.add ((Jet.const t (j:R)).mul h.step.snd)).cast
        (by grind) (by dsimp [window]; grind))
    intro n
    dsimp [minus,markAt,window]; grind

theorem spin_norm (u : norm2 v = 1) (w : norm2 N = 1) : norm2 (spin v N) = 1 := by
  have eq : norm2 (spin v N) = norm2 v * norm2 N := by dsimp [norm2,spin]; grind
  grind

theorem PairJet.contact (h : PairJet t P Q p a b) (j : Nat)
    (l : ∀ n, norm2 (P n).2 = 1) (w : norm2 N = 1) :
    Jet t (fun n => sqd (markAt (Q n) j) (site (P n) j N))
      1 (-2 * dot (window a b j) (spin p.2 N)) := by
  have m := moving_unit (Y:=fun n => spin (P n).2 N) (v:=spin p.2 N) (h.mark j)
    (((Lim.const N.1).mul h.left.v).sub ((Lim.const N.2).mul h.left.w))
    (((Lim.const N.1).mul h.left.w).add ((Lim.const N.2).mul h.left.v))
    (fun n => spin_norm (l n) w)
  apply jet_same m
  intro n
  dsimp [minus,site,plus,sqd]
  grind

theorem PairJet.flip (h : PairJet t P Q p a b) :
    PairJet t Q P p (-a.1,-a.2) (-b.1,-b.2) := by
  have neg {f g : Nat → R} {x : R} (l : Jet t f 0 x) (k : ∀ n, g n = -f n) :
      Jet t g 0 (-x) := by
    apply jet_same (((Jet.const t 0).sub l).cast (by grind) (by grind))
    intro n; have := k n; grind
  refine ⟨h.right,h.left,⟨neg h.base.fst ?_,neg h.base.snd ?_⟩,
    ⟨neg h.step.fst ?_,neg h.step.snd ?_⟩,?_⟩
  · intro n; dsimp [minus]; grind
  · intro n; dsimp [minus]; grind
  · intro n; dsimp [minus]; grind
  · intro n; dsimp [minus]; grind
  · have z := h.unit
    dsimp [sphere] at *
    grind

def Paired (p q : State R) (j : Nat) (N : Pt R) :=
  let x := sqd (markAt q j) (site p j N)
  let y := sqd (markAt p j) (site q j N)
  (1 ≤ x ∧ 1 ≤ y) ∨ (x ≤ 1 ∧ y ≤ 1)

theorem PairJet.annihilate (h : PairJet t P Q p a b) (j : Nat)
    (l : ∀ n, norm2 (P n).2 = 1) (r : ∀ n, norm2 (Q n).2 = 1) (w : norm2 N = 1)
    (same : ∀ n, Paired (P n) (Q n) j N) :
    dot (window a b j) (spin p.2 N) = 0 := by
  let z := dot (window a b j) (spin p.2 N)
  have c := h.contact j l w
  have d := h.flip.contact j r w
  have e : dot (window (-a.1,-a.2) (-b.1,-b.2) j) (spin p.2 N) = -z := by
    dsimp [z,dot,window]; grind
  rw [e] at d
  change z = 0
  rcases Std.lt_trichotomy z 0 with k|k|k
  · obtain ⟨n,u,v⟩ := ((c.pos (by change 0 < -2*z; grind)).both (d.neg (by grind))).pick
    have hn := same n
    dsimp [Paired] at hn
    grind
  · exact k
  · obtain ⟨n,u,v⟩ := ((c.neg (by change -2*z < 0; grind)).both (d.pos (by grind))).pick
    have hn := same n
    dsimp [Paired] at hn
    grind

theorem PairJet.order (h : PairJet t P Q p a b) :
    Jet t (fun n => height p.2 (Q n) - height p.2 (P n)) 0 (wedge p.2 b) := by
  apply jet_same ((((Jet.const t p.2.1).mul h.step.snd).sub
     ((Jet.const t p.2.2).mul h.step.fst)).cast (by grind) (by dsimp [wedge]; grind))
  intro n
  dsimp [height,wedge,minus]
  grind

variable {H M : Pt R} {i k : Nat}

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem projection (a b v N : Pt R) (j : Nat) :
    dot (window a b j) (spin v N) =
      N.1 * (dot a v + (j:R)*dot b v) + N.2 * (wedge v a + (j:R)*wedge v b) := by
  dsimp [dot,spin,window,wedge]
  grind

theorem dot_wedge (a v : Pt R) (u : norm2 v = 1)
    (x : dot a v = 0) (y : wedge v a = 0) : norm2 a = 0 := by
  have e : norm2 a * norm2 v = (dot a v)^2 + (wedge v a)^2 := by
    dsimp [norm2,dot,wedge]; grind
  grind

structure Pinned (v a b : Pt R) (i : Nat) : Prop where
  rotating : wedge v b ≠ 0
  law : ∀ (j : Nat) (N : Pt R), dot (window a b j) (spin v N) = N.2*((j:R)-(i:R))*wedge v b

theorem pinned_of_zeros (on : sphere a.1 a.2 b.1 b.2) (u : norm2 v = 1)
    (h₁ : H.1 ≠ 0) (h₂ : H.2 = 0) (m : M.2 ≠ 0)
    (normal : dot b v = 0) (horizontal : dot (window a b k) (spin v H) = 0)
    (transverse : dot (window a b i) (spin v M) = 0) :
    Pinned v a b i := by
  rw [projection] at horizontal transverse
  have z₁ : H.1 * dot a v = 0 := by grind
  have z₂ := (Erdos188.OrderFacts.rule_of_mul_eq_zero z₁).resolve_left h₁
  have z₃ : M.2 * (wedge v a + (i:R)*wedge v b) = 0 := by grind
  have z₄ := (Erdos188.OrderFacts.rule_of_mul_eq_zero z₃).resolve_left m
  constructor
  · intro zero
    have x := dot_wedge a v u z₂ (by grind)
    have y := dot_wedge b v u normal zero
    unfold norm2 at x y
    unfold sphere at on
    grind
  · intro j N
    rw [projection]
    grind

structure PinData (K : State R → Prop) (k i : Nat) (H M : Pt R) : Prop where
  units : ∀ p, K p → norm2 p.2 = 1
  hor : norm2 H = 1
  axial : H.2 = 0
  mir : norm2 M = 1
  cross : M.2 ≠ 0
  same : ∀ p q, K p → K q → Paired p q k H ∧ Paired p q i M

variable {K : State R → Prop}

theorem PairJet.pin (h : PairJet t P Q p a b) (d : PinData K k i H M) (x : K p)
    (l : ∀ n, K (P n)) (r : ∀ n, K (Q n)) :
    Pinned p.2 a b i := by
  have L n := d.units _ (l n)
  have R' n := d.units _ (r n)
  have C n := d.same _ _ (l n) (r n)
  have hh : H.1 ≠ 0 := by
    have h₀ := d.hor
    have h₁ := d.axial
    unfold norm2 at h₀; grind
  exact pinned_of_zeros h.unit (d.units _ x) hh d.axial d.cross
    (h.normal L R') (h.annihilate k L R' d.hor (fun n => (C n).1))
    (h.annihilate i L R' d.mir (fun n => (C n).2))

theorem height_cont (u : Pt R) : ScalarCont (height u) :=
  fun _ _ h => ((Lim.const u.1).mul h.w).sub ((Lim.const u.2).mul h.v)

theorem offset_ne {j : Nat} (m : N.2 ≠ 0) (ne : j ≠ i) :
    N.2*((j:R)-(i:R)) ≠ 0 := by
  intro e
  have z := (Erdos188.OrderFacts.rule_of_mul_eq_zero e).resolve_left m
  rcases Nat.lt_or_gt_of_ne ne with lt|lt
  · have := Erdos188.OrderFacts.rule_natCast_lt_natCast_of_lt (R:=R) j i lt
    grind
  · have := Erdos188.OrderFacts.rule_natCast_lt_natCast_of_lt (R:=R) i j lt
    grind

def Signed (x y s : R) :=
  (0 < s ∧ x < 1 ∧ 1 < y) ∨ (s < 0 ∧ 1 < x ∧ y < 1)

def Oriented (p q : State R) (i j : Nat) (N : Pt R) :=
  Signed (sqd (markAt q j) (site p j N)) (sqd (markAt p j) (site q j N))
    (N.2*((j:R)-(i:R)))

theorem slope_positive (h : PairJet t P Q p a b) (pin : Pinned p.2 a b i)
    (le : ∀ n, height p.2 (P n) ≤ height p.2 (Q n)) : 0 < wedge p.2 b := by
  rcases Std.lt_trichotomy 0 (wedge p.2 b) with l|e|r
  · exact l
  · exact False.elim (pin.rotating e.symm)
  · obtain ⟨n,k⟩ := (h.order.neg r).pick
    have := le n
    grind

theorem signed_tail {x y : Nat → R} {s c : R} (pos : 0 < c) (ne : s ≠ 0)
    (l : Jet t x 1 (-2*(s*c))) (r : Jet t y 1 (-2*(-(s*c)))) :
    Tail (fun n => Signed (x n) (y n) s) := by
  rcases Std.lt_trichotomy s 0 with k|k|k
  · have neg := Erdos188.OrderFacts.rule_mul_neg_of_neg_of_pos k pos
    exact ((l.pos (by grind)).both (r.neg (by grind))).map fun _ h => .inr ⟨k,h⟩
  · exact False.elim (ne k)
  · have pos := Erdos188.OrderFacts.rule_mul_pos k pos
    exact ((l.neg (by grind)).both (r.pos (by grind))).map fun _ h => .inl ⟨k,h⟩

theorem PairJet.orient (h : PairJet t P Q p a b) (pin : Pinned p.2 a b i)
    (l : ∀ n, norm2 (P n).2 = 1) (r : ∀ n, norm2 (Q n).2 = 1)
    (pos : 0 < wedge p.2 b) (j : Nat) (ne : j ≠ i) (u : norm2 N = 1) (m : N.2 ≠ 0) :
    Tail (fun n => Oriented (P n) (Q n) i j N) := by
  have d₁ := h.contact j l u
  have d₂ := h.flip.contact j r u
  have e : dot (window (-a.1,-a.2) (-b.1,-b.2) j) (spin p.2 N) =
      -dot (window a b j) (spin p.2 N) := by dsimp [window,dot]; grind
  rw [e,pin.law] at d₂
  rw [pin.law] at d₁
  exact signed_tail pos (offset_ne m ne) d₁ d₂

/-- Offset of the upper and lower witnesses from either incident mark. -/
def normal (r : R) (right high : Bool) : Pt R :=
  (if right then -(2:R)⁻¹ else (2:R)⁻¹, if high then r*2⁻¹ else -(r*2⁻¹))

theorem normal_data {r : R} (sq : r^2 = 3) (right high : Bool) :
    norm2 (normal r right high) = 1 ∧ (normal r right high).2 ≠ 0 := by
  cases right <;> cases high <;> dsimp [norm2,normal] <;> grind

def Controls (v : Pt R) (p q : State R) (i : Nat) (r : R) :=
  height v p < height v q ∧ ∀ j < 9, j ≠ i → ∀ right high, Oriented p q i j (normal r right high)

theorem bool_tail {A : Bool → Nat → Prop} (h : ∀ b, Tail (A b)) :
    Tail (fun n => ∀ b, A b n) :=
  ((h false).both (h true)).map (fun _ k b => by cases b; exact k.1; exact k.2)

theorem controls_tail {r : R} (h : PairJet t P Q p a b) (d : PinData K k i H M) (x : K p)
    (l : ∀ n, K (P n)) (u : ∀ n, K (Q n))
    (le : ∀ n, height p.2 (P n) ≤ height p.2 (Q n)) (sq : r^2 = 3) :
    Tail (fun n => Controls p.2 (P n) (Q n) i r) := by
  have m := h.pin d x l u
  have pos := slope_positive h m le
  have hi : Tail (fun n => ∀ j < 9, j ≠ i → ∀ right high,
      Oriented (P n) (Q n) i j (normal r right high)) := by
    apply tail_all
    intro j _
    by_cases eq : j = i
    · exact ⟨0,fun _ _ ne => False.elim (ne eq)⟩
    · have z : Tail (fun n => ∀ right high, Oriented (P n) (Q n) i j (normal r right high)) := by
        apply bool_tail
        intro right
        apply bool_tail
        intro high
        have N := normal_data sq right high
        exact h.orient m (fun n => d.units _ (l n)) (fun n => d.units _ (u n))
          pos j eq N.1 N.2
      exact z.map fun _ k _ => k
  apply ((h.order.pos pos).both hi).map
  intro n k
  exact ⟨by have := k.1; grind,k.2⟩

structure Directed (K : State R → Prop) (v : Pt R) (i : Nat) (r : R) : Prop where
  units : ∀ p, K p → norm2 p.2 = 1
  cmp : ∀ p q, K p → K q → p ≠ q → height v p ≤ height v q → Controls v p q i r

theorem support_secants (complete : Complete R) {r : R} (sq : r^2 = 3) (d : PinData K k i H M)
    (x : K p) : ∃ ε, 0 < ε ∧ Directed (fun q => K q ∧ Close ε p q) p.2 i r := by
  let t := basicScale complete
  apply Classical.byContradiction
  intro no
  have pick n : ∃ z : State R × State R, (K z.1 ∧ Close (t.val n) p z.1) ∧
      (K z.2 ∧ Close (t.val n) p z.2) ∧ z.1 ≠ z.2 ∧ height p.2 z.1 ≤ height p.2 z.2 ∧
      ¬ Controls p.2 z.1 z.2 i r := by
    apply Classical.byContradiction
    intro h
    apply no
    refine ⟨_,t.pos n,fun _ hp => d.units _ hp.1,?_⟩
    intro a b ha hb ne le
    exact Classical.byContradiction fun w => h ⟨(a,b),ha,hb,ne,le,w⟩
  let P n := (Classical.choose (pick n)).1
  let Q n := (Classical.choose (pick n)).2
  have c n : (K (P n) ∧ Close (t.val n) p (P n)) ∧
      (K (Q n) ∧ Close (t.val n) p (Q n)) ∧ P n ≠ Q n ∧ height p.2 (P n) ≤ height p.2 (Q n) ∧
      ¬ Controls p.2 (P n) (Q n) i r := Classical.choose_spec (pick n)
  have l := (state_const p).transfer (u:=P) t.null fun n => (c n).1.2
  have u := (state_const p).transfer (u:=Q) t.null fun n => (c n).2.1.2
  obtain ⟨σ,_,s,a,b,h⟩ := normalize_pair complete l u (fun n => (c n).2.2.1)
  have z := controls_tail h d x (fun n => (c (σ n)).1.1) (fun n => (c (σ n)).2.1.1)
    (fun n => (c (σ n)).2.2.2.1) sq
  obtain ⟨n,k⟩ := z.pick
  exact (c (σ n)).2.2.2.2 k

/-- An actual shifted unit window rather than a linearized formal probe. -/
def turnDir (t : Scale R) (s : Root R) (v : Pt R) (n : Nat) : Pt R :=
  spin v ((step t s 1 n).1*2⁻¹,(step t s 1 n).2*2⁻¹)

def pivotAt (p : State R) (i : Nat) (V : Pt R) : State R :=
  (((markAt p i).1-(i:R)*V.1,(markAt p i).2-(i:R)*V.2),V)

def drift (v : Pt R) := (-v.2*2⁻¹,v.1*2⁻¹)

theorem turn_data (t : Scale R) (s : Root R) (u : norm2 v = 1) :
    PointJet t (turnDir t s v) v (drift v) ∧
    Tail (fun n => norm2 (turnDir t s v n) = 1) := by
  obtain ⟨h,r⟩ := step_data t s 1 (by grind)
  have l := h.fst.mul (Jet.const t (2:R)⁻¹)
  have b := h.snd.mul (Jet.const t (2:R)⁻¹)
  constructor
  · constructor
    · apply ((l.mul (Jet.const t v.1)).sub (b.mul (Jet.const t v.2))).cast <;>
        dsimp [drift] <;> grind
    · apply ((l.mul (Jet.const t v.2)).add (b.mul (Jet.const t v.1))).cast <;>
        dsimp [drift] <;> grind
  · apply r.map
    intro n e
    apply spin_norm u
    dsimp [norm2] at e ⊢
    grind

theorem pivot_site (p : State R) (i j : Nat) (N : Pt R)
    (h : PointJet t X p.2 (drift p.2)) :
    PointJet t (fun n => site (pivotAt p i (X n)) j N) (site p j N)
      (plus (spin (drift p.2) N) (((j:R)-(i:R))*(drift p.2).1,
        ((j:R)-(i:R))*(drift p.2).2)) := by
  have ax := (Jet.const t (markAt p i).1).sub ((Jet.const t (i:R)).mul h.fst)
  have ay := (Jet.const t (markAt p i).2).sub ((Jet.const t (i:R)).mul h.snd)
  have lx := ax.add ((Jet.const t (j:R)).mul h.fst)
  have ly := ay.add ((Jet.const t (j:R)).mul h.snd)
  have bx := ((Jet.const t N.1).mul h.fst).sub ((Jet.const t N.2).mul h.snd)
  have by' := ((Jet.const t N.1).mul h.snd).add ((Jet.const t N.2).mul h.fst)
  constructor
  · apply (lx.add bx).cast <;> dsimp [site,markAt,window,plus,spin] <;> grind
  · apply (ly.add by').cast <;> dsimp [site,markAt,window,plus,spin] <;> grind

theorem exact_turn_rate (p : State R) (i j : Nat) (h : PointJet t X p.2 (drift p.2))
    (u : norm2 p.2 = 1) (z : norm2 N = 1) :
    Jet t (fun n => sqd (site (pivotAt p i (X n)) j N) (markAt p j)) 1
      (N.2*((j:R)-(i:R))) := by
  apply ((pivot_site p i j N h).dist (markAt p j)).cast
  · have e := spin_norm u z
    dsimp [site,plus,sqd,norm2] at *
    grind
  · have scale : N.2*((j:R)-(i:R))*norm2 p.2=N.2*((j:R)-(i:R)) := by grind
    rw [← scale]
    dsimp [site,plus,spin,drift,norm2]
    grind



end Erdos188.Mixed.Secants

/-! The gap perturbation for an ordered patch: each slot is straddled
    simultaneously, not just along different perturbations. -/
namespace Erdos188.Mixed.Secants
open Coordinates Pivot Link


variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {p q : State R} {P Q : Nat → State R} {t : Scale R}
variable {K : State R → Prop} {C O : Pt R → Prop} {v N : Pt R} {i j k : Nat} {r : R}

theorem turn_straddles {X : Nat → Pt R} (u : norm2 p.2 = 1) (w : norm2 N = 1)
    (cmp : Oriented p q i j N) (h : PointJet t X p.2 (drift p.2)) :
    Tail (fun n => Straddled (site (pivotAt p i (X n)) j N) (markAt p j) (markAt q j)) := by
  have l := exact_turn_rate p i j h u w
  have m := ((pivot_site p i j N h).dist (markAt q j)).lim
  rcases cmp with ⟨pos,b,_⟩|⟨neg,b,_⟩
  · rw [sqd_symm] at b
    apply ((l.pos pos).both (m.below _ b)).map
    intro n h
    exact .inr (by rw [sqd_symm (markAt p j),sqd_symm (markAt q j)]; exact h)
  · rw [sqd_symm] at b
    apply ((l.neg neg).both (m.above _ b)).map
    intro n h
    exact .inl (by rw [sqd_symm (markAt p j),sqd_symm (markAt q j)]; exact h)

def probe (p : State R) (r : R) := plus p.1 (spin p.2 (normal r false true))

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem upper_left (p : State R) (j : Nat) (r : R) :
    window (probe p r) p.2 j = site p j (normal r false true) := by
  apply Prod.ext <;> dsimp [probe,site,window,markAt,plus] <;> grind

theorem upper_right (p : State R) (j : Nat) (r : R) :
    window (probe p r) p.2 j = site p (j+1) (normal r true true) := by
  apply Prod.ext <;> dsimp [probe,site,window,markAt,plus,normal,spin] <;>
    rw [Erdos188.OrderFacts.rule_natCast_succ] <;> grind

theorem Directed.injective (h : Directed K v i r) : StrictOrder K (height v) := by
  intro x y a b k
  exact Classical.byContradiction fun ne =>
    (Std.lt_irrefl (show height v x < height v x from by
      have := (h.cmp x y a b ne (by grind)).1; grind))

def Gap (p q : State R) (i : Nat) :=
  ∃ a v, norm2 v = 1 ∧ ∀ j < 8, ∀ k, k = j ∨ k = j+1 → k ≠ i →
    Straddled (window a v j) (markAt p k) (markAt q k)

omit [IsStrictOrderedRing R] in
theorem Gap.symm (h : Gap p q i) : Gap q p i := by
  obtain ⟨a,w,z,m⟩ := h
  refine ⟨a,w,z,?_⟩
  intro j b k l n
  rcases m j b k l n with ⟨s,t⟩|⟨s,t⟩
  · exact .inr ⟨t,s⟩
  · exact .inl ⟨t,s⟩

theorem test_gap (complete : Complete R) (sq : r^2 = 3)
    (u : norm2 p.2 = 1) (cmp : Controls v p q i r) : Gap p q i := by
  obtain ⟨s⟩ := root_exists complete
  let t := basicScale complete
  let V := turnDir t s p.2
  let P := fun n => pivotAt p i (V n)
  obtain ⟨jet,unit⟩ := turn_data t s u
  have all : Tail (fun n => ∀ j < 9, j ≠ i → ∀ right,
      Straddled (site (P n) j (normal r right true)) (markAt p j) (markAt q j)) := by
    apply tail_all
    intro j hj
    by_cases eq : j = i
    · exact ⟨0,fun _ _ ne => False.elim (ne eq)⟩
    · have z : Tail (fun n => ∀ right,
          Straddled (site (P n) j (normal r right true)) (markAt p j) (markAt q j)) := by
        apply bool_tail
        intro right
        exact turn_straddles u (normal_data sq right true).1 (cmp.2 j hj eq right true) jet
      exact z.map fun _ k _ => k
  obtain ⟨n,h,z⟩ := (unit.both all).pick
  refine ⟨probe (P n) r,(P n).2,h,?_⟩
  intro j b k l ne
  rcases l with e|e
  · subst k; rw [upper_left]; exact z j (by omega) ne false
  · subst k; rw [upper_right]; exact z (j+1) (by omega) ne true

theorem middle_straddle {x y z : State R} (h : Oriented x y i j N) (k : Oriented y z i j N) :
    Straddled (site y j N) (markAt x j) (markAt z j) := by
  unfold Oriented Signed at h k
  unfold Straddled
  grind

def Touches (C : Pt R → Prop) (p : State R) (r : R) (T : List Nat) :=
  ∃ j ∈ T, j < 9 ∧ ∃ right high, C (site p j (normal r right high))

theorem Directed.tests (complete : Complete R) (sq : r^2 = 3) (h : Directed K v i r)
    (touch : ∀ p, K p → ∀ T ∈ marks, i ∉ T → Touches C p r T) :
    PivotTests K C i (height v) := by
  refine ⟨h.injective,?_,?_⟩
  · intro T ht miss x y z a b c l u
    obtain ⟨j,m,n,right,high,hit⟩ := touch y b T ht miss
    have h₁ := h.cmp x y a b (by intro e; subst y; exact Std.lt_irrefl l) (Std.le_of_lt l)
    have h₂ := h.cmp y z b c (by intro e; subst z; exact Std.lt_irrefl u) (Std.le_of_lt u)
    have ne : j ≠ i := fun e => miss (e ▸ m)
    exact ⟨j,m,_,hit,middle_straddle (h₁.2 j n ne right high) (h₂.2 j n ne right high)⟩
  · intro x y a b ne
    by_cases le : height v x ≤ height v y
    · exact test_gap complete sq (h.units _ a) (h.cmp _ _ a b ne le)
    · exact (test_gap complete sq (h.units _ b) (h.cmp _ _ b a (Ne.symm ne) (by grind))).symm

/-! Local Baire selection on an open chart. We need only nested compact
    boxes; no postulate of a topology or a component process is used. -/
variable {Z D U V : State R → Prop}

omit [IsStrictOrderedRing R] in
theorem intersect_open (u : StateOpen U) (v : StateOpen V) :
    StateOpen (fun x => U x ∧ V x) :=
  fun x h s l => (u x h.1 s l).both (v x h.2 s l)

omit [IsStrictOrderedRing R] in
theorem complement_open (c : ClosedSet U) :
    StateOpen (fun x => ¬ U x) := by
  intro x h s l
  apply tail_of_no_subseq
  intro σ e k
  exact h (c _ _ (l.subseq e) (fun n => Classical.byContradiction (k n)))

structure Patch (Z : State R → Prop) where
  dom : State R → Prop
  op : StateOpen dom
  center : State R
  mem : Z center
  inc : dom center

structure Block (Z : State R → Prop) extends Patch Z where
  box : State R → Prop
  inner : ∀ x, dom x → box x
  compact : CompactSet (fun x => Z x ∧ box x)

def WithinZ (Z U V : State R → Prop) := ∀ x, Z x → U x → V x

theorem shrink (complete : Complete R) (cl : ClosedIn D Z)
    (u : Patch Z) (ud : ∀ x, u.dom x → D x) :
    ∃ b : Block Z, ∀ x, b.box x → u.dom x := by
  obtain ⟨s,ps,e⟩ := u.op.ball complete u.inc
  let h := s*2⁻¹
  have pos : 0 < h := by unfold h; grind
  have sub (x) (a : InBox h u.center x) : u.dom x := by
    apply e
    dsimp [InBox,Band,h] at a
    unfold Close Within
    grind
  have closed : ClosedSet (fun x => Z x ∧ InBox h u.center x) := by
    intro f z l m
    have a := box_closed _ _ _ _ l (fun n => (m n).2)
    exact ⟨cl f z (ud z (sub z a)) l (fun n => (m n).1),a⟩
  have compact := compact_of_bounded complete closed u.center s ps (by
    intro z m
    have a := m.2
    dsimp [InBox,Band,h] at a
    unfold Close Within
    grind)
  exact ⟨⟨⟨_,close_open _ h,u.center,u.mem,Close.self _ pos⟩,
          _,fun _ e => e.box,compact⟩,sub⟩

def Refines (u v : Patch Z) := ∀ x, u.dom x → v.dom x
def Uniform (u : Patch Z) (P : State R → Prop) := WithinZ Z u.dom P

theorem patch_baire (complete : Complete R) (cl : ClosedIn D Z) (u : Patch Z)
    (ud : ∀ x, u.dom x → D x) (F : Nat → State R → Prop)
    (cf : ∀ n, ClosedSet (F n))
    (cover : ∀ x, Z x → u.dom x → ∃ n, F n x) :
    ∃ n, ∃ v : Patch Z, Refines v u ∧ Uniform v (F n) := by
  apply Classical.byContradiction
  intro fail
  let Tile := {b : Block Z // ∀ x, b.box x → u.dom x}
  obtain ⟨b,s⟩ := shrink complete cl u ud
  let start : Tile := ⟨b,s⟩
  have make (n) (a : Tile) : ∃ e : Tile, ∀ x, e.val.box x → a.val.dom x ∧ ¬F n x := by
    have bad : ∃ p, Z p ∧ a.val.dom p ∧ ¬ F n p := by
      apply Classical.byContradiction
      intro no
      exact fail ⟨n,a.val.toPatch,fun x h => a.property x (a.val.inner _ h),
        fun x g h => Classical.byContradiction (fun w => no ⟨x,g,h,w⟩)⟩
    obtain ⟨p,g,h,w⟩ := bad
    let z : Patch Z := ⟨_,intersect_open a.val.op (complement_open (cf n)),p,g,h,w⟩
    have subset (x) (m : z.dom x) : u.dom x := a.property _ (a.val.inner _ m.1)
    obtain ⟨d,f⟩ := shrink complete cl z (fun x m => ud x (subset x m))
    exact ⟨⟨d,fun x m => subset _ (f x m)⟩,f⟩
  let nest : Nat → Tile := Nat.rec start fun n a => Classical.choose (make n a)
  have step (n) : ∀ x, (nest (n+1)).val.box x → (nest n).val.dom x ∧ ¬F n x :=
    Classical.choose_spec (make n (nest n))
  have nested (n m) (le : n ≤ m) (x) (h : (nest m).val.box x) : (nest n).val.box x := by
    induction le with
    | refl => exact h
    | @step k _ ih => exact ih ((nest k).val.inner _ (step k x h).1)
  let f n := (nest n).val.center
  have mem (n) : Z (f n) ∧ (nest n).val.box (f n) :=
    ⟨(nest n).val.mem,(nest n).val.inner _ (nest n).val.inc⟩
  obtain ⟨σ,e,y,m,l⟩ := (nest 0).val.compact f (fun n =>
    ⟨(mem n).1,nested _ _ (Nat.zero_le n) _ (mem n).2⟩)
  obtain ⟨n,a⟩ := cover y m.1 ((nest 0).property _ m.2)
  have inNext := (nest (n+1)).val.compact.closed.event l
    ⟨n+1,fun k hk => ⟨(mem _).1,nested _ _ (Nat.le_trans hk (e k)) _ (mem _).2⟩⟩
  exact (step n y inNext.2).2 a

omit [IsStrictOrderedRing R] in
theorem union_closed (u : ClosedSet U) (v : ClosedSet V) :
    ClosedSet (fun x => U x ∨ V x) := by
  intro s p l h
  apply Classical.byContradiction
  intro no
  obtain ⟨n,a,b⟩ := ((complement_open u p (fun e => no (.inl e)) _ l).both
    (complement_open v p (fun e => no (.inr e)) _ l)).pick
  exact (h n).elim a b

omit [IsStrictOrderedRing R] in
theorem finite_closed {A : Type} (l : List A) (F : A → State R → Prop)
    (closed : ∀ a, ClosedSet (F a)) : ClosedSet (fun x => ∃ a ∈ l, F a x) := by
  induction l with
  | nil => exact fun _ _ _ h => by obtain ⟨a,e,_⟩ := h 0; contradiction
  | cons a l ih =>
    intro s p lim h
    have z := union_closed (closed a) ih s p lim (by
      intro n
      obtain ⟨b,h,k⟩ := h n
      rcases List.mem_cons.mp h with rfl|t
      · exact .inl k
      · exact .inr ⟨b,t,k⟩)
    rcases z with z|⟨b,t,z⟩
    · exact ⟨a,.head _,z⟩
    · exact ⟨b,.tail _ t,z⟩

omit [IsStrictOrderedRing R] in
theorem patch_finite {A : Type} (u : Patch Z) (l : List A) (F : A → State R → Prop)
    (closed : ∀ a, ClosedSet (F a)) (cover : Uniform u (fun x => ∃ a ∈ l, F a x)) :
    ∃ a ∈ l, ∃ v : Patch Z, Refines v u ∧ Uniform v (F a) := by
  induction l generalizing u with
  | nil =>
    obtain ⟨a,e,_⟩ := cover _ u.mem u.inc
    contradiction
  | cons a l ih =>
    by_cases h : Uniform u (F a)
    · exact ⟨a,.head _,u,fun _ x => x,h⟩
    · have k : ∃ p, Z p ∧ u.dom p ∧ ¬F a p := by
        apply Classical.byContradiction
        intro no
        exact h (fun p z t => Classical.byContradiction (fun w => no ⟨p,z,t,w⟩))
      obtain ⟨p,z,t,w⟩ := k
      let y : Patch Z := ⟨_,intersect_open u.op (complement_open (closed a)),p,z,t,w⟩
      have cov : Uniform y (fun x => ∃ b ∈ l, F b x) := by
        intro x m n
        obtain ⟨b,h,c⟩ := cover x m n.1
        rcases List.mem_cons.mp h with rfl|k
        · exact False.elim (n.2 c)
        · exact ⟨b,k,c⟩
      obtain ⟨b,h,v,e,k⟩ := ih y cov
      exact ⟨b,.tail _ h,v,fun x h => (e x h).1,k⟩

theorem select_closed {A : Type} (complete : Complete R) (cl : ClosedIn D Z)
    (u : Patch Z) (ud : ∀ x, u.dom x → D x) (l : List A)
    (F : Nat → A → State R → Prop) (closed : ∀ n a, ClosedSet (F n a))
    (cover : ∀ x, Z x → u.dom x → ∃ n, ∃ a ∈ l, F n a x) :
    ∃ n, ∃ a ∈ l, ∃ v : Patch Z, Refines v u ∧ Uniform v (F n a) := by
  obtain ⟨n,v,h,k⟩ := patch_baire complete cl u ud (fun n x => ∃ a ∈ l, F n a x)
    (fun n => finite_closed l (F n) (closed n)) cover
  obtain ⟨a,g,w,e,i⟩ := patch_finite v l (F n) (closed n) k
  exact ⟨n,a,g,w,fun x z => h x (e x z),i⟩




end Erdos188.Mixed.Secants

/-! A closed, first-order replacement for Hausdorff convergence
    of components in the persistence argument. -/
namespace Erdos188.Mixed.Secants
open Coordinates Pivot Link


variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {p q : State R} {P Q : Nat → State R} {t : Scale R}
variable {K : State R → Prop} {C O : Pt R → Prop} {v N : Pt R} {i j k : Nat} {r : R}
variable {Z D U V : State R → Prop}

def OneSide (long : Bool) (x : R) : Prop := if long then 1 ≤ x else x ≤ 1

/-- Every actual witness at the mark forces such a one-sided estimate.
    Note that the tested site at q need not be a permanent contact. -/
structure SideAt (C : Pt R → Prop) (Z : State R → Prop) (j : Nat) (N : Pt R)
    (long : Bool) (δ : R) (p : State R) : Prop where
  contact : C (site p j N)
  bound : ∀ q, Z q → Close δ p q → C (site q j N) → OneSide long (sqd (markAt p j) (site q j N))

theorem site_lim (l : StateLim P p) (j : Nat) (N : Pt R) :
    Lim (fun n => (site (P n) j N).1) (site p j N).1 ∧
    Lim (fun n => (site (P n) j N).2) (site p j N).2 :=
  ⟨(l.x.add ((Lim.const (j:R)).mul l.v)).add
       (((Lim.const N.1).mul l.v).sub ((Lim.const N.2).mul l.w)),
   (l.y.add ((Lim.const (j:R)).mul l.w)).add
       (((Lim.const N.1).mul l.w).add ((Lim.const N.2).mul l.v))⟩

theorem distance_site (l : StateLim P p) (j : Nat) (N w : Pt R) :
    Lim (fun n => sqd w (site (P n) j N)) (sqd w (site p j N)) :=
  (((Lim.const w.1).sub (site_lim l j N).1).square).add
    (((Lim.const w.2).sub (site_lim l j N).2).square)

theorem side_closed (cc : PointClosed C) (Z : State R → Prop) (j : Nat) (N : Pt R)
    (long : Bool) (δ : R) : ClosedSet (SideAt C Z j N long δ) := by
  intro s p h k
  have l := site_lim h j N
  refine ⟨cc _ _ l.1 l.2 (fun n => (k n).contact),?_⟩
  intro q z near contact
  have limit := moving_distance j (site q j N) h
  have close := close_open q δ p near.symm _ h
  have good := close.map fun n e => (k n).bound q z e.symm contact
  cases long
  · apply Classical.byContradiction
    intro bad
    dsimp [OneSide] at bad
    obtain ⟨n,m,b⟩ := (good.both (limit.above 1 (by grind))).pick
    dsimp [OneSide] at m
    grind
  · apply Classical.byContradiction
    intro bad
    dsimp [OneSide] at bad
    obtain ⟨n,m,b⟩ := (good.both (limit.below 1 (by grind))).pick
    dsimp [OneSide] at m
    grind

structure Label (R : Type) where
  j : Nat
  N : Pt R

def Witness (C : Pt R → Prop) (p : State R) (d : Label R) :=
  C (site p d.j d.N) ∧ ∃ T q, d.j ∈ T ∧ Linked (Carrier C T) p q ∧
      sqd (markAt q d.j) (site p d.j d.N) ≠ 1

theorem witnessed {d : Label R} (complete : Complete R) (env : UnitEnvelope C O)
    (t : Scale R) (Z : State R → Prop) (a : Witness C p d) :
    ∃ n, SideAt C Z d.j d.N true (t.val n) p ∨ SideAt C Z d.j d.N false (t.val n) p := by
  obtain ⟨c,T,q,m,h,ne⟩ := a
  let f := fun x => sqd (markAt q d.j) (site x d.j d.N)
  have cont (x) (s) (l : StateLim s x) : Lim (fun n => f (s n)) (f x) :=
    distance_site l _ _ _
  rcases Std.lt_trichotomy 1 (f p) with left|eq|right
  · have op : StateOpen (fun x => 1 < f x) := fun x a s l => (cont x s l).above _ a
    obtain ⟨r,rp,e⟩ := op.ball complete left
    obtain ⟨n,b⟩ := (t.null.below _ rp).pick
    refine ⟨n,.inl ⟨c,?_⟩⟩
    intro x _ close contact
    have u := e x (close.widen (Std.le_of_lt b))
    have z := no_straddle_unit complete env h m contact
    dsimp [OneSide]
    exact Classical.byContradiction fun k => z (.inl ⟨by grind,u⟩)
  · exact False.elim (ne eq.symm)
  · have op : StateOpen (fun x => f x < 1) := fun x a s l => (cont x s l).below _ a
    obtain ⟨r,rp,e⟩ := op.ball complete right
    obtain ⟨n,b⟩ := (t.null.below _ rp).pick
    refine ⟨n,.inr ⟨c,?_⟩⟩
    intro x _ close contact
    have u := e x (close.widen (Std.le_of_lt b))
    have z := no_straddle_unit complete env h m contact
    dsimp [OneSide]
    exact Classical.byContradiction fun k => z (.inr ⟨by grind,u⟩)

theorem paired_of_side {long : Bool} {δ : R} (a : SideAt C Z j N long δ p)
    (b : SideAt C Z j N long δ q) (m : Z p) (n : Z q) (h : Close δ p q) : Paired p q j N := by
  have x := a.bound q n h b.contact
  have y := b.bound p m h.symm a.contact
  cases long
  · exact .inr ⟨y,x⟩
  · exact .inl ⟨y,x⟩

def PairedOn (u : Patch Z) (d : Label R) :=
  ∀ p q, Z p → u.dom p → Z q → u.dom q → Paired p q d.j d.N

theorem select_sides (complete : Complete R) (cl : ClosedIn D Z)
    (cc : PointClosed C) (env : UnitEnvelope C O)
    (u : Patch Z) (ud : ∀ x, u.dom x → D x) (l : List (Label R))
    (cover : Uniform u (fun p => ∃ d ∈ l, Witness C p d)) :
    ∃ d ∈ l, ∃ v : Patch Z, Refines v u ∧ PairedOn v d := by
  let t := basicScale complete
  let F := fun n (d : Label R) (long : Bool) => SideAt C Z d.j d.N long (t.val n)
  let G := fun n d p => F n d true p ∨ F n d false p
  have closed n d : ClosedSet (G n d) :=
    union_closed (side_closed cc _ _ _ _ _) (side_closed cc _ _ _ _ _)
  obtain ⟨n,d,m,b,e,h⟩ := select_closed complete cl u ud l G closed (by
    intro x z w
    obtain ⟨d,a,y⟩ := cover x z w
    obtain ⟨n,k⟩ := witnessed complete env t Z y
    exact ⟨n,d,a,k⟩)
  obtain ⟨long,_,w,hb,side⟩ := patch_finite b [true,false] (F n d)
    (fun _ => side_closed cc _ _ _ _ _) (by
      intro x z g
      rcases h x z g with k|k
      · exact ⟨true,by decide,k⟩
      · exact ⟨false,by decide,k⟩)
  let δ := t.val n * 2⁻¹
  have pos : 0 < δ := by have := t.pos n; unfold δ; grind
  let a : Patch Z := ⟨_,intersect_open w.op (close_open w.center δ),w.center,w.mem,
      w.inc,Close.self _ pos⟩
  refine ⟨d,m,a,fun x y => e _ (hb _ y.1),?_⟩
  intro p q zp ap zq aq
  have near : Close (t.val n) p q :=
    (ap.2.symm.step aq.2).widen (by unfold δ; grind)
  exact paired_of_side (side p zp ap.1) (side q zq aq.1) zp zq near

def horizontal (R : Type) [Field R] (right : Bool) : Pt R :=
  (if right then -1 else 1,0)

def axes (R : Type) [Field R] : List (Label R) :=
  (List.range 9).flatMap fun j => [true,false].map (fun b => ⟨j,horizontal R b⟩)

def mirrors (r : R) : List (Label R) :=
  (List.range 9).flatMap fun j => [true,false].flatMap (fun a =>
    [true,false].map fun b => ⟨j,normal r a b⟩)

def off_axis (r : R) (i : Nat) := (mirrors r).filter (fun d => d.j != i)

variable {d h : Label R}

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem axes_iff : h ∈ axes R ↔ h.j < 9 ∧ ∃ b, h.N = horizontal R b := by
  unfold axes
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨j,m,k⟩
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp k
    exact ⟨List.mem_range.mp m,b,rfl⟩
  · rintro ⟨n,b,e⟩
    exact ⟨h.j,List.mem_range.mpr n,List.mem_map.mpr ⟨b,by cases b <;> decide,by rw [← e]⟩⟩

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem mirrors_iff : d ∈ mirrors r ↔ d.j < 9 ∧ ∃ a b, d.N = normal r a b := by
  unfold mirrors
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨j,m,k⟩
    obtain ⟨a,_,e⟩ := List.mem_flatMap.mp k
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp e
    exact ⟨List.mem_range.mp m,a,b,rfl⟩
  · rintro ⟨n,a,b,e⟩
    exact ⟨d.j,List.mem_range.mpr n,List.mem_flatMap.mpr ⟨a,by cases a <;> decide,
      List.mem_map.mpr ⟨b,by cases b <;> decide,by rw [← e]⟩⟩⟩

theorem aligned_data {u : Patch Z} (sq : r^2 = 3) (mh : h ∈ axes R) (md : d ∈ mirrors r)
    (units : ∀ p, Z p → norm2 p.2 = 1) (hs : PairedOn u h) (ds : PairedOn u d) :
    PinData (fun x => Z x ∧ u.dom x) h.j d.j h.N d.N := by
  obtain ⟨_,b,e⟩ := axes_iff.mp mh
  obtain ⟨_,a,c,f⟩ := mirrors_iff.mp md
  refine ⟨fun x m => units _ m.1,?_,?_,?_,?_,?_⟩
  · rw [e]; cases b <;> dsimp [horizontal,norm2] <;> grind
  · rw [e]; rfl
  · rw [f]; exact (normal_data sq a c).1
  · rw [f]; exact (normal_data sq a c).2
  · exact fun x y m n => ⟨hs x y m.1 m.2 n.1 n.2,ds x y m.1 m.2 n.1 n.2⟩

theorem oriented_not_paired (s : Oriented p q i j N) (a : Paired p q j N) : False := by
  unfold Oriented Signed at s
  dsimp [Paired] at a
  grind

theorem directed_conflict {u : Patch Z} (direct : Directed (fun z => Z z ∧ u.dom z) v i r)
    (sub : Patch Z) (e : Refines sub u) (md : d ∈ off_axis r i) (m : PairedOn sub d)
    (q : State R) (z : Z q) (w : sub.dom q) (ne : q ≠ sub.center) : False := by
  obtain ⟨a,b⟩ := List.mem_filter.mp md
  have diff : d.j ≠ i := by simpa using b
  obtain ⟨j,x,y,f⟩ := mirrors_iff.mp a
  have w₀ := e sub.center sub.inc
  have w₁ := e q w
  by_cases le : height v q ≤ height v sub.center
  · have k := direct.cmp q sub.center ⟨z,w₁⟩ ⟨sub.mem,w₀⟩ ne le
    have t := m q _ z w sub.mem sub.inc
    rw [f] at t
    exact oriented_not_paired (k.2 _ j diff x y) t
  · have k := direct.cmp sub.center q ⟨sub.mem,w₀⟩ ⟨z,w₁⟩ (Ne.symm ne) (by grind)
    have t := m _ q sub.mem sub.inc z w
    rw [f] at t
    exact oriented_not_paired (k.2 _ j diff x y) t

/-- The local mask input is separated from the contact propagation
    argument and may depend on p. No constant-mask patch is needed. -/
structure ContactFacts (C : Pt R → Prop) (p : State R) (r : R) : Prop where
  touch : ∀ T ∈ marks, Touches C p r T
  arm : ∀ T ∈ marks, ∀ S, UnitArm C p T S →
    (∃ d ∈ axes R, Witness C p d) ∧ (∃ d ∈ mirrors r, d.j ∈ T ∧ Witness C p d)

def TrivialAt (C : Pt R → Prop) (p : State R) :=
  ∀ T ∈ marks, ∀ S, ¬ UnitArm C p T S

structure MixedContext (C O : Pt R → Prop) (Z D : State R → Prop) : Prop where
  cl : ClosedIn D Z
  cc : PointClosed C
  env : UnitEnvelope C O
  units : ∀ x, Z x → norm2 x.2 = 1
  perfect : ∀ u : Patch Z, ∃ q, Z q ∧ u.dom q ∧ q ≠ u.center
  force : ∀ i < 9, ∀ u : Patch Z, (∀ x, u.dom x → D x) → ∀ f, ScalarCont f →
    PivotTests (fun z => Z z ∧ u.dom z) C i f →
    ∀ p, Z p → u.dom p → ∃ T ∈ marks, i ∉ T ∧ ∃ S, UnitArm C p T S

theorem no_directed (complete : Complete R) (ctx : MixedContext C O Z D) (u : Patch Z)
    (ud : ∀ x, u.dom x → D x) (sq : r^2 = 3) (facts : Uniform u (fun x => ContactFacts C x r))
    (hi : i < 9) (direct : Directed (fun z => Z z ∧ u.dom z) v i r) : False := by
  have tests := direct.tests complete sq (C:=C) (fun x h T ht _ => (facts x h.1 h.2).touch T ht)
  have force := ctx.force i hi u ud _ (height_cont v) tests
  have cover : Uniform u (fun p => ∃ d ∈ off_axis r i, Witness C p d) := by
    intro p m n
    obtain ⟨T,a,b,S,h⟩ := force p m n
    obtain ⟨d,g,k,e⟩ := ((facts p m n).arm T a S h).2
    have ne : d.j ≠ i := fun e => b (e ▸ k)
    exact ⟨d,List.mem_filter.mpr ⟨g,by simpa using ne⟩,e⟩
  obtain ⟨d,g,w,e,k⟩ := select_sides complete ctx.cl ctx.cc ctx.env u ud _ cover
  obtain ⟨q,z,o,ne⟩ := ctx.perfect w
  exact directed_conflict direct w e g k q z o ne

theorem no_paired_patch (complete : Complete R) (ctx : MixedContext C O Z D) (u : Patch Z)
    (ud : ∀ x, u.dom x → D x) (sq : r^2 = 3) (facts : Uniform u (fun x => ContactFacts C x r))
    (mh : h ∈ axes R) (md : d ∈ mirrors r) (hs : PairedOn u h) (ds : PairedOn u d) : False := by
  have pin := aligned_data sq mh md ctx.units hs ds
  obtain ⟨ε,pos,dir⟩ := support_secants complete sq pin (p:=u.center) ⟨u.mem,u.inc⟩
  let w : Patch Z := ⟨_,intersect_open u.op (close_open u.center ε),u.center,u.mem,
    u.inc,Close.self _ pos⟩
  have dir' : Directed (fun z => Z z ∧ w.dom z) u.center.2 d.j r := by
    refine ⟨fun x a => ctx.units _ a.1,?_⟩
    intro x y a b
    exact dir.cmp x y ⟨⟨a.1,a.2.1⟩,a.2.2⟩ ⟨⟨b.1,b.2.1⟩,b.2.2⟩
  exact no_directed complete ctx w (fun x y => ud x y.1) sq
    (fun x a b => facts x a b.1) (mirrors_iff.mp md).1 dir'

theorem trivial_in_patch (complete : Complete R) (ctx : MixedContext C O Z D) (u : Patch Z)
    (ud : ∀ x, u.dom x → D x) (sq : r^2 = 3) (facts : Uniform u (fun x => ContactFacts C x r)) :
    ∃ x, Z x ∧ u.dom x ∧ TrivialAt C x := by
  apply Classical.byContradiction
  intro fail
  have both : Uniform u (fun x => (∃ d ∈ axes R, Witness C x d) ∧
      (∃ d ∈ mirrors r, Witness C x d)) := by
    intro x m n
    apply Classical.byContradiction
    intro no
    apply fail
    refine ⟨x,m,n,?_⟩
    intro T a S h
    obtain ⟨e,d,g,_,b⟩ := (facts x m n).arm T a S h
    exact no ⟨e,d,g,b⟩
  obtain ⟨h,mh,w,e,hs⟩ := select_sides complete ctx.cl ctx.cc ctx.env u ud (axes R)
    (fun x m n => (both x m n).1)
  obtain ⟨d,md,y,f,ds⟩ := select_sides complete ctx.cl ctx.cc ctx.env w
    (fun x z => ud x (e x z)) (mirrors r) (fun x m n => (both x m (e x n)).2)
  exact no_paired_patch complete ctx y (fun x z => ud x (e x (f x z))) sq
    (fun x m n => facts x m (e x (f x n))) mh md
    (fun p q a b c d => hs p q a (f p b) c (f q d)) ds

variable {W X : Type} {s : Charge.Scheme W X} {code : Nat → W} {ν : W → Bool}
  {cut : Incidence.Tag → W → Prop}

theorem mesh_context (c : Chart s R) (complete : Complete R)
    (sys : TestSpace s code) (env : UnitEnvelope C O) (cc : PointClosed C)
    (recognize : c.Recognizes C cut) (scalar : Bridge.Scalar s.Join cut .mixed ν) :
    MixedContext C O (c.Z ν) c.D := by
  refine ⟨c.closed_support ν,cc,env,?_,?_,?_⟩
  · intro x m
    exact ((c.mixed_profiles complete sys cc recognize scalar).1 [0,2,5,8]
      (by decide) x m).1
  · intro u
    exact c.no_isolated complete sys env cc recognize scalar u.mem u.op u.inc
  · intro i hi u ud f cont tests p m n
    exact mixed_ordered_arm c complete sys env cc recognize scalar hi m u.op n ud cont tests

/-- Input from the finite charge mesh. In particular this statement
    does not require choosing any continuous family of physical arms. -/
theorem generic_mixed (c : Chart s R) (complete : Complete R)
    (sys : TestSpace s code) (env : UnitEnvelope C O) (cc : PointClosed C)
    (recognize : c.Recognizes C cut) (scalar : Bridge.Scalar s.Join cut .mixed ν)
    (sq : r^2 = 3) (facts : ∀ p, c.Z ν p → ContactFacts C p r)
    (p : State R) (m : c.Z ν p) (op : StateOpen U) (n : U p) :
    ∃ x, c.Z ν x ∧ U x ∧ TrivialAt C x := by
  let u : Patch (c.Z ν) := ⟨_,intersect_open c.dom op,p,m,m.1,n⟩
  obtain ⟨x,z,h,k⟩ := trivial_in_patch complete
    (mesh_context c complete sys env cc recognize scalar) u (fun _ h => h.1) sq
    (fun x z _ => facts x z)
  exact ⟨x,z,h.2,k⟩



end Erdos188.Mixed.Secants
