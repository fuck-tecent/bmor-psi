import Conjectures.Cuts.Refute2dd41a34ed2b63d053bc4aa9.Erdos188Geo10

-- ArcMovingPlan.lean
namespace Erdos188.Arc
open Mixed Mixed.Coordinates Mixed.Secants Mixed.Pivot Mixed.Fibers
open East UnitPairSigns

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {C O : Pt R → Prop} {K H U B : State R → Prop}
variable {p q z x y : State R} {P Q : Nat → State R} {i j k m : Nat}
variable {e a b v w : Pt R} {s t r d : R}
open Stationary

def Mate (C : Pt R → Prop) (K : State R → Prop) (i j : Nat) :=
  (Edge C K i ∧ j=i+1) ∨ (Edge C K j ∧ i=j+1)

def FromBelow (C : Pt R → Prop) (K : State R → Prop) (rank : Nat → R) (l i : Nat) :=
  tag i=l ∧ ∃ j, Mate C K i j ∧ rank j<rank i
def FromAbove (C : Pt R → Prop) (K : State R → Prop) (rank : Nat → R) (l i : Nat) :=
  tag i=l ∧ ∃ j, Mate C K i j ∧ rank i<rank j

omit [IsStrictOrderedRing R] in
theorem moving_split (h : Piece C K) (hp : K p)
    (ρ : Nat → R) (sep : ∀i j, Mate C K i j → ρ i ≠ ρ j)
    (live : ∀x, U x → ∀ i ≤ 8, C (markAt x i) → C (markAt p i))
    (a : Active C U x (tag j)) (b : Active C U y (tag (j+1))) (w : j<8) :
    ¬Ordered (FromBelow C K ρ) (FromAbove C K ρ) ρ (tag j) (tag (j+1)) ∨
    ¬Ordered (FromBelow C K ρ) (FromAbove C K ρ) ρ (tag (j+1)) (tag j) := by
  have e : Edge C K j :=
    ⟨w,fun z h' => ⟨h.fixed p z hp h' j (by omega) (live x a.1 _ (by omega) (active_tag a)),
      h.fixed p z hp h' (j+1) (by omega) (live y b.1 _ (by omega) (active_tag b))⟩⟩
  have m : Mate C K j (j+1) := .inl ⟨e,rfl⟩
  have n : Mate C K (j+1) j := .inr ⟨e,rfl⟩
  rcases Std.lt_trichotomy (ρ j) (ρ (j+1)) with d|d|d
  · right;intro u
    exact Std.not_lt_of_ge (u (j+1) (by omega) ⟨rfl,j,n,d⟩ j (by omega) ⟨rfl,j+1,m,d⟩) d
  · exact (sep _ _ m d).elim
  · left;intro u
    exact Std.not_lt_of_ge (u j (by omega) ⟨rfl,j+1,m,d⟩ (j+1) (by omega) ⟨rfl,j,n,d⟩) d

omit [IsStrictOrderedRing R] in
theorem moving_plan (h : Piece C K) (hp : K p) (U : State R → Prop) (op : StateOpen U)
    (ho : U p) (rank : Nat → R) (sep : ∀i j,Mate C K i j → rank i≠rank j)
    (live : ∀x,U x → ∀i≤8,C (markAt x i) → C (markAt p i))
    (rule : ∀ x,U x → Clear C x → ∀i j a b,Mate C K i a → Mate C K j b → rank a<rank i →
      rank j<rank b → C (markAt x i) → C (markAt x j) → rank i≤rank j) :
    Nonempty (RayPlan C p) := by
  refine ⟨⟨U,op,ho,8,fun _ => false,FromBelow C K rank,FromAbove C K rank,rank,?_,?_,?_,?_⟩⟩
  · exact fun _ _ _ _ => ⟨0, fun _ _ _ => rfl⟩
  · rintro x _ _ _ _ a b i _ ⟨rfl,u,m,f⟩ j _ ⟨rfl,v,n,g⟩
    exact rule x a.1 a.2.1 i j u v m n f g (active_tag a) (active_tag b)
  · intro x y i j _ _ a b n
    rcases adjacency a.2.2.1 b.2.2.1 n with ⟨k,w,rfl,rfl⟩|⟨k,w,rfl,rfl⟩
    · exact moving_split h hp rank sep live a b w
    · exact Or.symm (moving_split h hp rank sep live b a w)
  · intro x y i j _ _ a
    exact (Nat.lt_irrefl 8 a.2.2.1).elim


end Erdos188.Arc

-- ArcCenter.lean
namespace Erdos188.Arc
open Mixed Mixed.Coordinates Mixed.Secants Mixed.Pivot Mixed.Fibers
open East UnitPairSigns

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {C O : Pt R → Prop} {K H U B : State R → Prop}
variable {p q z x y : State R} {P Q : Nat → State R} {i j k m : Nat}
variable {e a b v w : Pt R} {s t r d : R}
variable {f : Nat→R}

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem Mate.flip (m : Mate C K i j) : Mate C K j i := Or.symm m

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem Mate.used (m : Mate C K i j) : Used C K i := by
  rcases m with ⟨a,b⟩|⟨a,b⟩
  · exact ⟨i,a,.inl rfl⟩
  · exact ⟨j,a,.inr b⟩

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem Used.bound (m : Used C K i) : i<9 := by
  obtain ⟨j,⟨a,_⟩,b⟩ := m
  omega

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem Used.active (m : Used C K i) (h : K p) : C (markAt p i) := by
  obtain ⟨j,f,rfl|rfl⟩ := m
  · exact (f.2 _ h).1
  · exact (f.2 _ h).2

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem Used.block (m : Used C K i) (h : K p) (n : Clear C p) : False := by
  obtain ⟨j,f,_⟩ := m
  exact n.2 _ f.1 (f.2 _ h)

theorem Ranked.sep (h : Ranked C K e f) (m : Mate C K i j) : f i≠f j := by
  have a := m.used
  have b := m.flip.used
  rcases m with ⟨_,rfl⟩|⟨_,rfl⟩
  · exact h.distinct a b (by omega)
  · exact Ne.symm (h.distinct b a (by omega))

def Middle (K : State R→Prop) (e : Pt R) (p : State R) (i : Nat) :=
  ∃ x y,K x ∧ K y ∧ ht e i x<ht e i p ∧ ht e i p<ht e i y

structure Center (C : Pt R→Prop) (K : State R→Prop) (e : Pt R) (f : Nat→R)
    (p : State R) : Prop extends Ranked C K e f where
  mem : K p
  mid : ∀ i,Used C K i→Middle K e p i

theorem Ranked.center_from (h : Ranked C K e f) (complete : Complete R)
    (a : Used C K i) (m : K x) (n : K y) (l : ht e i x < ht e i y) :
    ∃ p,Center C K e f p := by
  let v : R := (ht e i x+ht e i y)/2
  have s : ht e i x<v := by dsimp [v];grind
  have t : v<ht e i y := by dsimp [v];grind
  obtain ⟨p,d,eq⟩ := ivt h.joined (ht_cont e i) m n s t
  refine ⟨p,h,d,?_⟩
  intro j b
  have ne : x≠y := fun r=>Std.lt_irrefl (show ht e i x<ht e i x from r.symm ▸ l)
  have u : ht e i x<ht e i p := eq.symm ▸ s
  have w : ht e i p<ht e i y := eq.symm ▸ t
  rcases order_or_reverse complete h.compact h.joined (ht_cont e i) (ht_cont e j)
      (h.strict i a) (h.strict j b) m n ne with z|z
  · exact ⟨x,y,m,n,z _ _ m d u,z _ _ d n w⟩
  · have g := z _ _ m d u
    have r := z _ _ d n w
    exact ⟨y,x,n,m,by grind⟩

theorem Ranked.center (h : Ranked C K e f) (complete : Complete R) :
    ∃ p,Center C K e f p := by
  obtain ⟨x,y,m,n,w⟩ := h.nontrivial
  by_cases u : ∃ i, Used C K i
  · obtain ⟨i,a⟩ := u
    rcases Std.lt_trichotomy (ht e i x) (ht e i y) with g|g|g
    · exact h.center_from complete a m n g
    · exact False.elim (w (h.strict i a _ _ m n g))
    · exact h.center_from complete a n m g
  · exact ⟨x,h,m,fun i a=>False.elim (u ⟨i,a⟩)⟩

def Band (e : Pt R) (p : State R) (i : Nat) (q : State R) :=
  ax e i p-run e p/3<ax e i q ∧ ax e i q<ax e i p+run e p/3

theorem Center.band (h : Center C K e f p) (i : Nat) (l : StateLim P p) :
    Tail fun n => Band e p i (P n) := by
  have b := h.ahead _ h.mem
  have t := ax_cont e i _ _ l
  exact (t.above _ (show ax e i p-run e p/3<ax e i p by grind)).both
    (t.below _ (show ax e i p<ax e i p+run e p/3 by grind))

theorem Center.separate (h : Center C K e f p) (i_lt : i<j) (u : Band e p i x) (v : Band e p j y) :
    ax e i x<ax e j y := by
  have d := h.ahead _ h.mem
  have g := Erdos188.OrderFacts.rule_natCast_le_natCast_of_le (R:=R) (i+1) j i_lt
  rw [Erdos188.OrderFacts.rule_natCast_succ] at g
  have t := Erdos188.OrderFacts.rule_mul_nonneg (show 0≤(j:R)-(i:R)-1 by grind) (Std.le_of_lt d)
  have l := u.2
  have r := v.1
  rw [ax_eq e i p] at l
  rw [ax_eq e j p] at r
  grind

theorem Center.tight (h : Center C K e f p) (u : Used C K i) (l : StateLim P p) :
    Tail fun n => ∀ q,K q→ht e i q=ht e i (P n)→Band e p i q := by
  apply tail_of_no_subseq
  intro σ inc bad
  have pick n : ∃ q,K q ∧ ht e i q=ht e i (P (σ n)) ∧ ¬Band e p i q := by
    apply Classical.byContradiction
    intro none
    exact bad n (fun q z w => Classical.byContradiction (fun a => none ⟨q,z,w,a⟩))
  let Q n := Classical.choose (pick n)
  have m n : K (Q n) ∧ ht e i (Q n)=ht e i (P (σ n)) ∧ ¬Band e p i (Q n) :=
    Classical.choose_spec (pick n)
  obtain ⟨τ,d,a,k,v⟩ := h.compact Q (fun n=>(m n).1)
  have r := (ht_cont e i _ _ ((l.subseq inc).subseq d))
  have r' : Lim (fun n => ht e i (Q (τ n))) (ht e i p) :=
    r.same (fun n=>(m _).2.1)
  have eq := h.strict i u _ _ k h.mem ((ht_cont e i _ _ v).unique r')
  subst a
  obtain ⟨z,g⟩ := (h.band i v).pick
  exact (m (τ z)).2.2 g

def Match (K : State R→Prop) (e : Pt R) (p x : State R) (i : Nat) (z : State R) :=
  K z ∧ Band e p i z ∧ ht e i z=ht e i x

theorem Center.matching (h : Center C K e f p) (u : Used C K i) (l : StateLim P p) :
    Tail fun n => ∃ z,Match K e p (P n) i z := by
  obtain ⟨x,y,a,b,c,d⟩ := h.mid i u
  have t := ht_cont e i _ _ l
  apply ((h.tight u l).both ((t.above _ c).both (t.below _ d))).map
  rintro n ⟨g,r,s⟩
  obtain ⟨z,k,m⟩ := ivt h.joined (ht_cont e i) a b r s
  exact ⟨z,k,g _ k m,m⟩




end Erdos188.Arc

-- ArcBounds.lean
/-! A nearby off-contact state sits on the required side of every arc threshold. -/
namespace Erdos188.Arc
open Mixed Mixed.Coordinates Mixed.Secants Mixed.Pivot Mixed.Fibers
open East UnitPairSigns

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {C O : Pt R → Prop} {K H U B : State R → Prop}
variable {p q z x y : State R} {P Q : Nat → State R} {i j k m : Nat}
variable {e a b v w : Pt R} {s t r d : R}
variable {f : Nat→R}

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem chart_dist (un : norm2 e=1) (x y : State R) (i j : Nat) :
    sqd (markAt y j) (markAt x i) =
      (ax e j y-ax e i x)^2+(ht e j y-ht e i x)^2 := by
  have d := decomp un (minus (markAt y j) (markAt x i))
  dsimp [norm2,minus,dot,wedge] at d
  dsimp [sqd,ax,ht,dot,wedge];grind

theorem square_order {u v:R} (p : 0<u) (q : 0<v) (w : u^2 ≤ v^2) : u≤v := by
  by_cases b : v<u
  · have m := Erdos188.OrderFacts.rule_mul_pos (show 0<u-v by grind) (show 0<u+v by grind)
    grind
  grind

theorem chart_order (un : norm2 e=1)
    (a : ax e i x < ax e j y) (b : ax e i p < ax e j q)
    (l : ht e i x=ht e i p) (r : ht e j y=ht e j q)
    (m : sqd (markAt y j) (markAt x i) ≤ sqd (markAt q j) (markAt p i)) :
    ax e j y-ax e i x ≤ ax e j q-ax e i p := by
  rw [chart_dist un x y,chart_dist un p q,l,r] at m
  exact square_order (by grind) (by grind) (by grind)

theorem Centermatch.lower (h : Center C K e f p)
    (a : Match K e p x i z) (b : Band e p i x)
    (d : Mate C K i j) (byz : Band e p j z)
    (l : i<j → sqd (markAt z j) (markAt x i) ≤ 1)
    (r : j<i → 1 ≤ sqd (markAt z j) (markAt x i)) :
    ax e i z ≤ ax e i x := by
  have u := h.unit _ a.1
  rcases d with ⟨_,rfl⟩|⟨_,rfl⟩
  · have m := mark_distance z u (i+1) i
    rw [Erdos188.OrderFacts.rule_natCast_succ] at m
    have t := l (by omega)
    have g := chart_order h.ref (h.separate (by omega) b byz) (h.separate (by omega) a.2.1 byz)
      a.2.2.symm rfl (by grind)
    grind
  · have m := mark_distance z u (j+1) j
    rw [Erdos188.OrderFacts.rule_natCast_succ] at m
    have t := r (by omega)
    rw [sqd_symm] at t
    have g := chart_order h.ref (h.separate (by omega) byz a.2.1) (h.separate (by omega) byz b)
      rfl a.2.2 (by grind)
    grind

theorem Centermatch.upper (h : Center C K e f p)
    (a : Match K e p x i z) (b : Band e p i x)
    (d : Mate C K i j) (byz : Band e p j z)
    (l : i<j → 1 ≤ sqd (markAt z j) (markAt x i))
    (r : j<i → sqd (markAt z j) (markAt x i) ≤ 1) :
    ax e i x ≤ ax e i z := by
  have u := h.unit _ a.1
  rcases d with ⟨_,rfl⟩|⟨_,rfl⟩
  · have m := mark_distance z u (i+1) i
    rw [Erdos188.OrderFacts.rule_natCast_succ] at m
    have t := l (by omega)
    have g := chart_order h.ref (h.separate (by omega) a.2.1 byz) (h.separate (by omega) b byz)
      a.2.2 rfl (by grind)
    grind
  · have m := mark_distance z u (j+1) j
    rw [Erdos188.OrderFacts.rule_natCast_succ] at m
    have t := r (by omega)
    rw [sqd_symm] at t
    have g := chart_order h.ref (h.separate (by omega) byz b) (h.separate (by omega) byz a.2.1)
      rfl a.2.2.symm (by grind)
    grind

def DistanceLaw (K : State R→Prop) (f : Nat→R) (x : State R) (i j : Nat) :=
  ∀ z,K z →
  (f j<f i → (i<j → sqd (markAt z j) (markAt x i)≤1) ∧
               (j<i → 1≤sqd (markAt z j) (markAt x i))) ∧
  (f i<f j → (i<j → 1≤sqd (markAt z j) (markAt x i)) ∧
               (j<i → sqd (markAt z j) (markAt x i)≤1))

theorem Center.orientation (h : Center C K e f p) (d : Mate C K i j)
    (k : K q) (n : p≠q) :
    ((f j<f i ∧ i<j) ∨ (f i<f j ∧ j<i)) ∧ sqd (markAt q j) (markAt p i)<1 ∨
    ((f i<f j ∧ i<j) ∨ (f j<f i ∧ j<i)) ∧ 1<sqd (markAt q j) (markAt p i) := by
  have a := d.used
  have b := d.flip.used
  have ne := h.sep d
  rcases d with ⟨_,rfl⟩|⟨_,rfl⟩
  · rcases Std.lt_trichotomy (f i) (f (i+1)) with g|g|g
    · have t := h.long a b (by omega) g h.mem k n
      rw [Erdos188.OrderFacts.rule_natCast_succ] at t
      exact .inr ⟨.inl ⟨g,by omega⟩,by grind⟩
    · contradiction
    · have t := h.short a b (by omega) g h.mem k n
      rw [Erdos188.OrderFacts.rule_natCast_succ] at t
      exact .inl ⟨.inl ⟨g,by omega⟩,by grind⟩
  · rcases Std.lt_trichotomy (f j) (f (j+1)) with g|g|g
    · have t := h.long b a (by omega) g k h.mem n.symm
      rw [Erdos188.OrderFacts.rule_natCast_succ,sqd_symm] at t
      exact .inr ⟨.inr ⟨g,by omega⟩,by grind⟩
    · exact False.elim (ne g.symm)
    · have t := h.short b a (by omega) g k h.mem n.symm
      rw [Erdos188.OrderFacts.rule_natCast_succ,sqd_symm] at t
      exact .inl ⟨.inr ⟨g,by omega⟩,by grind⟩

theorem Center.law (h : Center C K e f p) (complete : Complete R) (env : UnitEnvelope C O)
    (d : Mate C K i j) (l : StateLim P p) :
    Tail fun n => C (markAt (P n) i) → DistanceLaw K f (P n) i j := by
  obtain ⟨q,_,k,_,s,_⟩ := h.mid i d.used
  have n : p≠q := fun u=>Std.lt_irrefl (show ht e i p<ht e i p from u.symm ▸ s)
  have g := moving_distance i (markAt q j) l
  have a : ∀ w,K w → C (markAt w j) := fun _ r => d.flip.used.active r
  rcases h.orientation d k n with ⟨o,t⟩|⟨o,t⟩
  · rw [sqd_symm] at t
    apply (g.below _ t).map
    intro m ta c z kz
    rw [sqd_symm] at ta
    have v : sqd (markAt z j) (markAt (P m) i) ≤ 1 := by
      apply Classical.byContradiction
      intro z'
      exact straddle complete env h.joined (mcont j) a k kz c ta (by grind)
    grind
  · rw [sqd_symm] at t
    apply (g.above _ t).map
    intro m ta c z kz
    rw [sqd_symm] at ta
    have v : 1 ≤ sqd (markAt z j) (markAt (P m) i) := by
      apply Classical.byContradiction
      intro z'
      exact straddle complete env h.joined (mcont j) a kz k c (by grind) ta
    grind

theorem Center.tight_other (j:Nat) (h : Center C K e f p) (u : Used C K i) (l : StateLim P p) :
    Tail fun n => ∀ q,K q→ht e i q=ht e i (P n)→Band e p j q := by
  apply tail_of_no_subseq
  intro σ inc bad
  have pick n : ∃ q,K q ∧ ht e i q=ht e i (P (σ n)) ∧ ¬Band e p j q := by
    apply Classical.byContradiction
    intro none
    exact bad n (fun q z w => Classical.byContradiction (fun a => none ⟨q,z,w,a⟩))
  let Q n := Classical.choose (pick n)
  have m n : K (Q n) ∧ ht e i (Q n)=ht e i (P (σ n)) ∧ ¬Band e p j (Q n) :=
    Classical.choose_spec (pick n)
  obtain ⟨τ,d,a,k,v⟩ := h.compact Q (fun n=>(m n).1)
  have r := (ht_cont e i _ _ ((l.subseq inc).subseq d))
  have r' : Lim (fun n => ht e i (Q (τ n))) (ht e i p) :=
    r.same (fun n=>(m _).2.1)
  have eq := h.strict i u _ _ k h.mem ((ht_cont e i _ _ v).unique r')
  subst a
  obtain ⟨z,g⟩ := (h.band j v).pick
  exact (m (τ z)).2.2 g



end Erdos188.Arc

-- ArcGeometry.lean
/-! Finish moving ray compatibility and combine with the stationary case. -/
namespace Erdos188.Arc
open Mixed Mixed.Coordinates Mixed.Secants Mixed.Pivot Mixed.Fibers
open East UnitPairSigns

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {C O : Pt R → Prop} {K H U B : State R → Prop}
variable {p q z x y : State R} {P Q : Nat → State R} {i j k m : Nat}
variable {e a b v w : Pt R} {s t r d : R}
variable {f : Nat→R}

theorem chart_eq (un : norm2 e=1) (a : ax e i p=ax e i q) (b : ht e i p=ht e i q) :
    markAt p i=markAt q i := by
  have t := chart_dist un q p i i
  rw [a,b] at t
  have z := Erdos188.OrderFacts.rule_sq_nonneg (a:=(markAt p i).1-(markAt q i).1)
  have w := Erdos188.OrderFacts.rule_sq_nonneg (a:=(markAt p i).2-(markAt q i).2)
  unfold sqd at t
  apply Prod.ext
  · by_cases g : (markAt p i).1=(markAt q i).1
    · exact g
    have d := Erdos188.OrderFacts.rule_sq_pos (show (markAt p i).1-(markAt q i).1≠0 by grind)
    grind
  · by_cases g : (markAt p i).2=(markAt q i).2
    · exact g
    have d := Erdos188.OrderFacts.rule_sq_pos (show (markAt p i).2-(markAt q i).2≠0 by grind)
    grind

theorem Center.compatible (h : Center C K e f p) (ui : Used C K i) (uj : Used C K j)
    (c : Clear C z) (bi : Band e p i z) (bj : Band e p j z)
    (a : Match K e p z i x) (b : Match K e p z j y)
    (l : ax e i x ≤ ax e i z) (u : ax e j z ≤ ax e j y) : f i≤f j := by
  apply Classical.byContradiction
  intro no
  have bad : f j<f i := by grind
  have ne : i≠j := by intro eq;subst j;exact Std.lt_irrefl bad
  have cut : ax e i z=ax e i x → ax e j z=ax e j y → False := by
    intro vi vj
    have ai := chart_eq h.ref vi a.2.2.symm
    have aj := chart_eq h.ref vj b.2.2.symm
    by_cases eq : x=y
    · subst y
      have n := determined ne ai aj
      subst z
      exact ui.block a.1 c
    · have s := mark_distance z c.1 j i
      rw [ai,aj] at s
      rcases Nat.lt_or_gt_of_ne ne with g|g
      · have m := h.short ui uj g bad a.1 b.1 eq
        rw [s] at m; exact Std.lt_irrefl m
      · have m := h.long uj ui g bad b.1 a.1 (Ne.symm eq)
        rw [sqd_symm,s,show ((j:R)-(i:R))^2=((i:R)-(j:R))^2 by grind] at m
        exact Std.lt_irrefl m
  rcases Nat.lt_or_gt_of_ne ne with g|g
  · have dist : sqd (markAt y j) (markAt x i) ≤ sqd (markAt z j) (markAt z i) := by
      rw [mark_distance _ c.1]
      by_cases eq : x=y
      · subst y;rw [mark_distance _ (h.unit _ a.1)]
      · exact Std.le_of_lt (h.short ui uj g bad a.1 b.1 eq)
    have t := chart_order h.ref (h.separate g a.2.1 b.2.1)
      (h.separate g bi bj) a.2.2 b.2.2 dist
    exact cut (by grind) (by grind)
  · have dist : sqd (markAt z i) (markAt z j) ≤ sqd (markAt x i) (markAt y j) := by
      rw [mark_distance _ c.1]
      by_cases eq : x=y
      · subst y;rw [mark_distance _ (h.unit _ a.1)]
      · exact Std.le_of_lt (h.long uj ui g bad b.1 a.1 (Ne.symm eq))
    have t := chart_order h.ref (h.separate g bj bi)
      (h.separate g b.2.1 a.2.1) b.2.2.symm a.2.2.symm dist
    exact cut (by grind) (by grind)


def Matched (C : Pt R→Prop) (K : State R→Prop) (e : Pt R) (f : Nat→R)
    (p z : State R) (i k : Nat) :=
  Mate C K i k → C (markAt z i) → Band e p i z ∧ ∃ x,Match K e p z i x ∧
   (f k<f i → ax e i x ≤ ax e i z) ∧ (f i<f k → ax e i z ≤ ax e i x)

theorem Center.matched (h : Center C K e f p) (complete : Complete R) (env : UnitEnvelope C O)
    (l : StateLim P p) (i k : Nat) : Tail fun n => Matched C K e f p (P n) i k := by
  by_cases d : Mate C K i k
  · have u := d.used
    apply ((h.band i l).both ((h.matching u l).both
      ((h.tight_other k u l).both (h.law complete env d l)))).map
    rintro n ⟨b,⟨x,t⟩,a,g⟩ _ ci
    have byz := a _ t.1 t.2.2
    obtain ⟨v,w⟩ := g ci x t.1
    exact ⟨b,x,t,fun k=>Centermatch.lower h t b d byz (v k).1 (v k).2,
      fun k=>Centermatch.upper h t b d byz (w k).1 (w k).2⟩
  · exact ⟨0,fun _ _ d' => (d d').elim⟩





def Valid (C : Pt R→Prop) (K : State R→Prop) (e : Pt R) (f : Nat→R)
    (p z : State R) :=
  (∀ i,i<9 → C (markAt z i) → C (markAt p i)) ∧
  (∀ i,i<9 → ∀ j,j<9 → Matched C K e f p z i j)

theorem Center.valid (h : Center C K e f p) (complete : Complete R) (env : UnitEnvelope C O)
    (cc : PointClosed C) (l : StateLim P p) :
    Tail fun n => Valid C K e f p (P n) := by
  have live : Tail fun n => ∀j, j<9 → C (markAt (P n) j) → C (markAt p j) := by
    apply tail_all (P:=fun j n => C (markAt (P n) j) → C (markAt p j)) 9
    intro j _
    by_cases c : C (markAt p j)
    · exact ⟨0,fun _ _ _ => c⟩
    · exact (complement_open (Stationary.closed_mark cc j) _ c _ l).map
        (fun _ a b => (a b).elim)
  apply live.both
  apply tail_all (P:=fun i n => ∀j,j<9 → Matched C K e f p (P n) i j) 9
  intro i _
  apply tail_all (P:=fun j n => Matched C K e f p (P n) i j) 9
  exact fun j _=>h.matched complete env l i j

theorem Center.patch (h : Center C K e f p) (complete : Complete R) (env : UnitEnvelope C O)
    (cc : PointClosed C) : ∃ U, StateOpen U ∧ U p ∧ ∀ z,U z → Valid C K e f p z := by
  let u := basicScale complete
  apply Classical.byContradiction
  intro no
  have point : ∀n,∃z,Close (u.val n) p z ∧ ¬Valid C K e f p z := by
    intro n
    apply Classical.byContradiction
    intro bad
    exact no ⟨_,close_open p (u.val n),Close.self p (u.pos n),
      fun z m => Classical.byContradiction (fun nn => bad ⟨z,m,nn⟩)⟩
  let P n := Classical.choose (point n)
  have l : StateLim P p := (state_const p).transfer u.null (fun n => (Classical.choose_spec (point n)).1)
  obtain ⟨n,v⟩ := (h.valid complete env cc l).pick
  exact (Classical.choose_spec (point n)).2 v

theorem Center.plan (h : Center C K e f p) (complete : Complete R) (env : UnitEnvelope C O)
    (cc : PointClosed C) : Nonempty (RayPlan C p) := by
  obtain ⟨U,op,here,good⟩ := h.patch complete env cc
  refine moving_plan h.toPiece h.mem U op here f (fun _ _ d=>h.sep d)
    (fun z m i hi => (good z m).1 i (by omega)) ?_
  intro z m c i j a b u v l r si sj
  obtain ⟨bi,x,qi,lo,_⟩ := (good z m).2 i u.used.bound a u.flip.used.bound u si
  obtain ⟨bj,y,qj,_,hi⟩ := (good z m).2 j v.used.bound b v.flip.used.bound v sj
  exact h.compatible u.used v.used c bi bj qi qj (lo l) (hi r)

/-- The moving arc and stationary pivot exhaust the two possibilities on a
nontrivial compact connected normalized contact piece. -/
theorem ray_geometry (complete : Complete R) (env : UnitEnvelope C O)
    (cc : PointClosed C) (inside : ∀x,O x→C x) : RayGeometry C := by
  intro K h
  obtain ⟨H,e,v,sub⟩ := narrow complete env h
  rcases rest_or_flow complete env v with ⟨B,i,b,sub',u,fixed⟩|g
  · obtain ⟨p,x,t⟩ := stationary complete env cc inside b u fixed
    exact ⟨p,sub _ (sub' _ x),t⟩
  · obtain ⟨f,a⟩ := g.rank complete env
    obtain ⟨p,c⟩ := a.center complete
    exact ⟨p,sub _ c.mem,c.plan complete env cc⟩



end Erdos188.Arc

-- FlowPotential.lean
/-! Chordal graphs have edge potentials modulo the given triangle
boundaries. Vertex types may be repeated, and a tie in the elimination
order is allowed. -/
namespace Erdos188
namespace Flow
open Chain Carrier Bridge Charge Incidence GridGeometry East TagGrid Obstacle
open Mixed Mixed.Coordinates Mixed.Link



variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

variable {V A : Type} {Q : List A → Prop}
variable {D W B : P3 R → Prop} {x y z : P3 R} {r d : R} {s t : List (P3 R)}
  {k : Nat} {c u v : Chain (P3 R)}
variable {C O : Pt R → Prop} {a : Root R} {cat : Catalog A R}


def SameMod (Q : List A → Prop) (a b : Chain A) := Bounds Q ((Chain.sum (a) (b)))

def Diff (Q : List A → Prop) (e a b : Chain A) := Bounds Q ((Chain.sum (((Chain.sum (a) (b)))) (e)))

variable {l m n e j : Chain A}

theorem SameMod.refl (a : Chain A) : SameMod Q a a :=
  Bounds.empty.eq (add_self _).symm

theorem SameMod.symm (u : SameMod Q l m) : SameMod Q m l := by
  apply Bounds.eq u
  intro f
  simp [eval,Bool.xor_comm]

theorem SameMod.trans (u : SameMod Q l m) (v : SameMod Q m n) : SameMod Q l n := by
  apply Bounds.eq (Bounds.add u v)
  intro f
  simp [eval]

theorem SameMod.bounds (u : SameMod Q l m) (v : Bounds Q l) : Bounds Q m := by
  apply Bounds.eq (Bounds.add v u)
  intro f
  simp [eval]

theorem Diff.refl (a : Chain A) : Diff Q zero a a := by
  apply Bounds.empty.eq
  intro f
  simp [eval]

theorem Diff.symmetric (u : Diff Q e l m) : Diff Q e m l := by
  apply Bounds.eq u
  intro f
  simp only [eval]
  rw [Bool.xor_comm (eval f l)]

private theorem renorm (a b c d f : Bool) :
    (((a ^^ b) ^^ c) ^^ ((d ^^ f) ^^ b)) = (((a ^^ d) ^^ f) ^^ c) := by decide +revert

theorem Diff.extend (u : Diff Q e l m) (j' : Diff Q n e j) :
    Diff Q n ((Chain.sum (l) (m))) j := by
  apply Bounds.eq (Bounds.add u j')
  intro f
  simp only [eval,Bool.xor_assoc]
  rw [←Bool.xor_assoc (eval f e),Bool.xor_self,Bool.false_xor]

theorem Diff.step (u : Diff Q e l m) (v : Diff Q e j n) :
    SameMod Q ((Chain.sum (l) (j))) ((Chain.sum (m) (n))) := by
  apply Bounds.eq (Bounds.add u v)
  intro f
  simp only [eval]
  exact (show ∀ a b c d e : Bool, (((a^^b)^^e)^^((c^^d)^^e))=((a^^c)^^(b^^d))
    from by decide) _ _ _ _ _

theorem Diff.delta (u : SameMod Q ((Chain.sum (l) (j))) ((Chain.sum (m) (n)))) (v : Diff Q e j n) :
    Diff Q e l m := by
  apply Bounds.eq (Bounds.add u v)
  intro f
  simp only [eval]
  exact (show ∀ a b c d e : Bool, (((a^^c)^^(b^^d))^^((c^^d)^^e))=((a^^b)^^e)
    from by decide) _ _ _ _ _

structure Chord (G : V → V → Prop) (order : V → V → Prop) : Prop where
  sym : ∀ a b, G a b → G b a
  total : ∀ a b, order a b ∨ order b a
  trans : ∀ a b c, order a b → order b c → order a c
  elim : ∀ u t v, G u t → G t v → order t u → order t v → G u v

variable {G order : V → V → Prop} {E : V → V → Chain A}

theorem Chord.least (h : Chord G order) (a : V) (l : List V) :
    ∃ t ∈ a::l, ∀ v ∈ a::l, order t v := by
  induction l generalizing a with
  | nil =>
    refine ⟨a,.head _,?_⟩
    intro v mv
    rw [List.mem_singleton.mp mv]
    exact (h.total a a).elim id id
  | cons x l ih =>
    obtain ⟨t,ht,hm⟩ := ih x
    rcases h.total a t with k|k
    · refine ⟨a,.head _,?_⟩
      intro v m
      rcases List.mem_cons.mp m with e|e
      · rw [e]
        exact (h.total a a).elim id id
      · exact h.trans _ _ _ k (hm _ e)
    · refine ⟨t,.tail _ ht,?_⟩
      intro v m
      rcases List.mem_cons.mp m with e|e
      · rw [e]; exact k
      · exact hm _ e

def Laws (Q : List A → Prop) (G : V → V → Prop) (E : V → V → Chain A)
    (L : List V) (T : V → Chain A) :=
  ∀ x ∈ L, ∀ y ∈ L, G x y → Diff Q (E x y) (T x) (T y)

structure Full (Q : List A → Prop) (G : V → V → Prop) (E : V → V → Chain A) : Prop where
  refl : ∀ x, E x x = zero
  sym : ∀ x y, E x y = E y x
  tri : ∀ x y z, G x y → G y z → G x z → Tri Q E x y z

theorem Chord.extend (h : Chord G order) (full : Full Q G E)
    (t : V) {L : List V} (min : ∀ v ∈ L, order t v)
    {T : V → Chain A} (ih : Laws Q G E L T) :
    ∃ P : Chain A, ∀ y ∈ L, G t y → Diff Q (E t y) P (T y) := by
  by_cases k : ∃ r ∈ L, G t r
  · obtain ⟨r,m,n⟩ := k
    refine ⟨(Chain.sum (E t r) (T r)),?_⟩
    intro y u v
    have ry := h.elim _ _ _ (h.sym _ _ n) v (min r m) (min y u)
    have tri := full.tri _ _ _ n ry v
    have d := ih r m y u ry
    apply Bounds.eq (Bounds.add tri d)
    intro f
    simp only [eval]
    exact renorm _ _ _ _ _
  · exact ⟨zero,fun y m n => (k ⟨y,m,n⟩).elim⟩


theorem Chord.potential (h : Chord G order) (full : Full Q G E) (L : List V) :
    ∃ T, Laws Q G E L T := by
  classical
  suffices ∀ n, ∀ L : List V, L.length ≤ n → ∃ T, Laws Q G E L T from
    this L.length L (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro l len
    rw [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero len)]
    exact ⟨fun _ => zero,by intro _ m;cases m⟩
  | succ n ih =>
    intro l len
    cases l with
    | nil => exact ⟨fun _ => zero,by intro _ m;cases m⟩
    | cons a as =>
      obtain ⟨t,mt,min⟩ := h.least a as
      obtain ⟨left,right,eq⟩ := List.append_of_mem mt
      rw [eq] at len min ⊢
      let l := left++right
      have all (x) : x ∈ left ++ t::right ↔ x=t ∨ x∈l := by
        simp [l,or_left_comm]
      have small : l.length ≤ n := by
        unfold l
        simp only [List.length_append,List.length_cons] at len ⊢
        omega
      obtain ⟨T,k⟩ := ih l small
      obtain ⟨P,g⟩ := h.extend full t (L:=l)
        (fun _ q => min _ ((all _).mpr (.inr q))) k
      refine ⟨fun x => if x=t then P else T x,?_⟩
      intro x mx y my e
      by_cases i : x=t
      · subst x
        by_cases j : y=t
        · subst y
          rw [full.refl]
          exact Diff.refl _
        · simp only [ite_true,ite_false,j]
          exact g _ (((all _).mp my).resolve_left j) e
      · by_cases j : y=t
        · subst y
          rw [full.sym]
          simp only [ite_true,ite_false,i]
          exact (g _ (((all _).mp mx).resolve_left i) (h.sym _ _ e)).symmetric
        · simp only [ite_false,i,j]
          exact k _ (((all _).mp mx).resolve_left i) _ (((all _).mp my).resolve_left j) e

end Flow
end Erdos188

-- FlowLabels.lean
/-! Actual tags, their temporal order, and allowable edge and triangle
relations at one point. -/
namespace Erdos188
namespace Flow
open Chain Carrier Bridge Charge Incidence GridGeometry East TagGrid Obstacle
open Mixed Mixed.Coordinates Mixed.Link



variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

variable {V A : Type} {Q : List A → Prop}
variable {D W B : P3 R → Prop} {x y z : P3 R} {r d : R} {s t : List (P3 R)}
  {k : Nat} {c u v : Chain (P3 R)}
variable {C O : Pt R → Prop} {a : Root R} {cat : Catalog A R}


structure World (A R : Type) [Field R] [LinearOrder R] [IsStrictOrderedRing R] where
  complete : Complete R
  C : Pt R → Prop
  O : Pt R → Prop
  closed : PointClosed C
  env : UnitEnvelope C O
  root : Root R
  cat : Catalog A R
  act : Actual root cat C
  stable : Stability cat

namespace World
variable (F : World A R) {i j : Nat}

def clear (p : P3 R) := Off F.root F.C p

theorem mask : Mask F.clear := off_mask F.root F.complete F.closed F.env

theorem clear_iff (x : P3 R) : F.clear x ↔ Arc.Clear F.C (East.encode F.root x) :=
  (and_iff_right (unit F.root x).2).symm

theorem range {b : A} (h : F.cat.live x b) : F.cat.time b < 8 :=
  Nat.lt_succ_of_le (F.cat.estimate (frame F.root x) _ h).1

theorem held {b : A} (h : F.cat.live x b) :
    Held F.C (East.encode F.root x) (F.cat.time b) :=
  (F.act x _ (F.range h)).mp ⟨b,h,rfl⟩

theorem has_label (x : P3 R) : ∃ b, F.cat.live x b := by
  let P := East.encode F.root x
  obtain ⟨i,m,h⟩ := F.env.cover P.1 P.2 (unit F.root x).2
  have take (i) (z : i<8) (u : Held F.C P i) : ∃ b, F.cat.live x b := by
    obtain ⟨b,e,_⟩ := (F.act x i z).mpr u
    exact ⟨b,e⟩
  by_cases hit : i=0
  · subst i
    obtain ⟨j,n,k⟩ := F.env.cover (markAt P 1) P.2 (unit F.root x).2
    have e : window (markAt P 1) P.2 j = markAt P (j+1) := by
      unfold window markAt
      simp only [window,Erdos188.OrderFacts.rule_natCast_succ,Erdos188.OrderFacts.rule_natCast_zero,Prod.mk.injEq]
      grind
    rw [e] at k
    by_cases end' : j+1=8
    · rw [end'] at k
      exact take 0 (by decide) ⟨h,fun _ => k⟩
    · exact take (j+1) (by omega) ⟨k,by intro; omega⟩
  · exact take i m ⟨h,fun n => (hit n).elim⟩

noncomputable def lab (x : P3 R) : A := Classical.choose (F.has_label x)
theorem live (x : P3 R) : F.cat.live x (F.lab x) := Classical.choose_spec (F.has_label x)
noncomputable def time (x : P3 R) := F.cat.time (F.lab x)

noncomputable def base (x : P3 R) (i : Nat) : A := by
  classical
  exact if m : F.cat.act x i then Classical.choose m else F.lab x

theorem base_eq {b : A} (h : F.cat.live x b) : F.base x (F.cat.time b) = b := by
  have k : F.cat.act x (F.cat.time b) := ⟨b,h,rfl⟩
  unfold base
  rw [dite_eq_left k]
  exact F.cat.unique x _ _ (Classical.choose_spec k).1 h (Classical.choose_spec k).2

theorem base_live (x : P3 R) (i : Nat) : F.cat.live x (F.base x i) := by
  unfold base
  split
  · rename_i h; exact (Classical.choose_spec h).1
  · exact F.live x

theorem base_time (h : F.cat.act x i) : F.cat.time (F.base x i)=i := by
  obtain ⟨b,m,rfl⟩ := h
  rw [F.base_eq m]

theorem no_next (h : F.clear x) (m : i<8) (n : j<8)
    (u : Held F.C (East.encode F.root x) i) (v : Held F.C (East.encode F.root x) j) :
    ¬Arc.Next i j := by
  rintro (e|e|⟨a,b⟩|⟨b,a⟩)
  · subst j
    exact h i m ⟨u.1,v.1⟩
  · subst i
    exact h j n ⟨v.1,u.1⟩
  · subst i;subst j
    exact h 7 (by decide) ⟨v.1,u.2 rfl⟩
  · subst j;subst i
    exact h 7 (by decide) ⟨u.1,v.2 rfl⟩

theorem spaced (h : F.clear x) {b c : A} (m : F.cat.live x b) (n : F.cat.live x c) :
    ¬Arc.Next (F.cat.time b) (F.cat.time c) :=
  F.no_next h (F.range m) (F.range n) (F.held m) (F.held n)

theorem edge_bd {b c : A} (m : F.cat.live x b) (n : F.cat.live x c) :
    (Chain.Same (bd (Edge F.cat.time b c)) (((Chain.sum (gen [b]) (gen [c]))))) := by
  rcases Nat.lt_trichotomy (F.cat.time b) (F.cat.time c) with l|l|l
  · intro f
    rw [Edge.inc l,bd_gen]
    simp only [faces,eval,eval_cone,Bool.xor_false]
    rw [Bool.xor_comm]
  · have e := F.cat.unique x b c m n l
    subst c
    rw [Edge.refl]
    exact (add_self _).symm
  · intro f
    rw [Edge.symm F.cat.time b c,Edge.inc l,bd_gen]
    simp only [faces,eval,eval_cone,Bool.xor_false]

theorem edge_ok (d : D x) (h : F.clear x) {b c : A}
    (m : F.cat.live x b) (n : F.cat.live x c) :
    All (Local.Seen F.cat D) (Edge F.cat.time b c) := by
  have off := F.spaced h m n
  unfold Arc.Next at off
  unfold Edge
  split
  · exact ⟨x,d,by simp [InList,m,n],b,c,rfl,by omega⟩
  · split
    · exact ⟨x,d,by simp [InList,m,n],c,b,rfl,by omega⟩
    · trivial

theorem sorted_tri (d : D x) {u v w : A}
    (a : F.cat.live x u) (b : F.cat.live x v) (c : F.cat.live x w)
    (uv : ¬Arc.Next (F.cat.time u) (F.cat.time v))
    (vw : ¬Arc.Next (F.cat.time v) (F.cat.time w))
    (uw : ¬Arc.Next (F.cat.time u) (F.cat.time w))
    (h : F.cat.time u ≤ F.cat.time v) (k : F.cat.time v ≤ F.cat.time w) :
    Tri (Local.Filled F.cat D) (Edge F.cat.time) u v w := by
  rcases Nat.lt_or_eq_of_le h with hx | hx
  · rcases Nat.lt_or_eq_of_le k with hy | hy
    · apply tri_increasing hx hy
      have m := F.range c
      unfold Arc.Next at uv vw uw
      exact ⟨x,d,by simp [InList,a,b,c],rfl,
        F.cat.time u,F.cat.time v,F.cat.time w,rfl,by omega,by omega,m,by omega⟩
    · have e' := F.cat.unique x _ _ b c hy
      subst w
      apply Bounds.empty.eq
      intro f
      simp [Edge.refl,eval]
  · have e' := F.cat.unique x _ _ a b hx
    subst v
    apply Bounds.empty.eq
    intro f
    simp [Edge.refl,eval]

theorem triangle (d : D x) {u v w : A}
    (a : F.cat.live x u) (b : F.cat.live x v) (c : F.cat.live x w)
    (uv : ¬Arc.Next (F.cat.time u) (F.cat.time v))
    (vw : ¬Arc.Next (F.cat.time v) (F.cat.time w))
    (uw : ¬Arc.Next (F.cat.time u) (F.cat.time w)) :
    Tri (Local.Filled F.cat D) (Edge F.cat.time) u v w := by
  have rev {i j : Nat} (h : ¬Arc.Next i j) : ¬Arc.Next j i := by
    unfold Arc.Next at *
    omega
  rcases Nat.le_total (F.cat.time u) (F.cat.time v) with h | h
  · rcases Nat.le_total (F.cat.time v) (F.cat.time w) with j | j
    · exact F.sorted_tri d a b c uv vw uw h j
    · rcases Nat.le_total (F.cat.time u) (F.cat.time w) with k | k
      · exact (F.sorted_tri d a c b uw (rev vw) uv k j).turn.flip
      · exact (F.sorted_tri d c a b (rev uw) uv (rev vw) k h).turn.turn
  · rcases Nat.le_total (F.cat.time u) (F.cat.time w) with j | j
    · exact (F.sorted_tri d b a c (rev uv) uw vw h j).flip
    · rcases Nat.le_total (F.cat.time v) (F.cat.time w) with k | k
      · exact (F.sorted_tri d b c a vw (rev uw) (rev uv) k j).turn
      · exact (F.sorted_tri d c b a (rev vw) (rev uv) (rev uw) k h).flip.turn

theorem clear_tri (d : D x) (h : F.clear x) {u v w : A}
    (a : F.cat.live x u) (b : F.cat.live x v) (c : F.cat.live x w) :
    Tri (Local.Filled F.cat D) (Edge F.cat.time) u v w :=
  F.triangle d a b c (F.spaced h a b) (F.spaced h b c) (F.spaced h a c)

noncomputable def E (x y : P3 R) := Edge F.cat.time (F.lab x) (F.lab y)

theorem E_symm (x y : P3 R) : F.E x y = F.E y x := Edge.symm _ _ _

noncomputable def cost : List (P3 R) → Chain A
  | [x,y] => F.E x y
  | _ => zero

noncomputable def vertex : List (P3 R) → Chain A
  | [x] => gen [F.lab x]
  | _ => zero

end World

end Flow
end Erdos188

-- FlowEdges.lean
namespace Erdos188
namespace Flow
open Chain Carrier Bridge Charge Incidence GridGeometry East TagGrid Obstacle
open Mixed Mixed.Coordinates Mixed.Link



variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

variable {V A : Type} {Q : List A → Prop}
variable {D W B : P3 R → Prop} {x y z : P3 R} {r d : R} {s t : List (P3 R)}
  {k : Nat} {c u v : Chain (P3 R)}
variable {C O : Pt R → Prop} {a : Root R} {cat : Catalog A R}

variable {F : World A R} {i j : Nat}

namespace World
variable (F)

/-- Each segment of a polygonal chain lies in the stars of one common
off-contact owner. The owner lies in the target carrier D, while the
segment itself must also lie in the possibly smaller open region W. -/
def Cell (D W : P3 R → Prop) (z p : P3 R) :=
  D p ∧ W p ∧ F.clear p ∧ Local.Through F.cat p z

def Trace (D W : P3 R → Prop) (x y : P3 R) :=
  ∃ z, D z ∧ F.clear z ∧ ∃ B, Convex B ∧ B x ∧ B y ∧ ∀ p, B p → F.Cell D W z p

def Good (D W : P3 R → Prop) (s : List (P3 R)) := ∃ x y, s=[x,y] ∧ F.Trace D W x y

def Success (D W : P3 R → Prop) :=
  ∀ c, All (F.Good D W) c → (Chain.Same (bd c) (zero)) → Bounds (Local.Filled F.cat D) (lin F.cost c)

def Bad (D : P3 R → Prop) (x : P3 R) :=
  ¬ ∃ W, Open3 W ∧ W x ∧ F.Success D W

def Ambient (D : P3 R → Prop) (x y : P3 R) (c : Chain (P3 R)) :=
  All (F.Good D D) c ∧ (Chain.Same (bd c) (Ends x y))

def Traversable (D : P3 R → Prop) (x y : P3 R) := ∃ c, F.Ambient D x y c

variable {F}

theorem Trace.hits (h : F.Trace D W x y) :
    ∃ z, D z ∧ F.clear z ∧ F.cat.live z (F.lab x) ∧ F.cat.live z (F.lab y) := by
  obtain ⟨z,m,n,B,_,l,r,t⟩ := h
  exact ⟨z,m,n,(t _ l).2.2.2 _ (F.live _),(t _ r).2.2.2 _ (F.live _)⟩

theorem Trace.widen (h : F.Trace D W x y) {D' W' : P3 R → Prop}
    (d : ∀ p, D p → D' p) (w : ∀ p, W p → W' p) : F.Trace D' W' x y := by
  obtain ⟨z,m,n,B,k,l,r,t⟩ := h
  refine ⟨z,d z m,n,B,k,l,r,?_⟩
  intro p a
  exact ⟨d _ (t p a).1,w _ (t p a).2.1,(t p a).2.2⟩

theorem Trace.in_region (h : F.Trace D W x y) (b : Convex B) (l : B x) (r : B y) :
    F.Trace D B x y := by
  obtain ⟨z,m,n,A,k,i,j,t⟩ := h
  exact ⟨z,m,n,_,k.both b,⟨i,l⟩,⟨j,r⟩,
    fun p e => ⟨(t p e.1).1,e.2,(t p e.1).2.2⟩⟩

theorem Good.widen (h : F.Good D W s) {D' W' : P3 R → Prop}
    (d : ∀ p, D p → D' p) (w : ∀ p, W p → W' p) : F.Good D' W' s := by
  obtain ⟨x,y,rfl,a⟩ := h
  exact ⟨x,y,rfl,a.widen d w⟩

theorem Good.pair (h : F.Good D W [x,y]) : F.Trace D W x y := by
  obtain ⟨p,q,e,m⟩ := h
  simp at e
  exact e.1.symm ▸ e.2.symm ▸ m

theorem Ambient.widen (h : F.Ambient D x y c) (d : ∀ p, D p → B p) : F.Ambient B x y c :=
  ⟨h.1.imp (fun _ e => e.widen d d),h.2⟩

theorem Success.smaller (h : F.Success D W) (d : ∀ p, B p → W p) : F.Success D B :=
  fun c l e => h c (l.imp (fun _ g => g.widen (fun _ k => k) d)) e

theorem Good.seen (h : F.Good D W s) : All (Local.Seen F.cat D) (F.cost s) := by
  obtain ⟨x,y,rfl,a⟩ := h
  obtain ⟨_,m,u,v,w⟩ := a.hits
  exact F.edge_ok m u v w

theorem Good.bd (h : F.Good D W s) :
    (Chain.Same (Chain.bd (F.cost s)) (lin F.vertex (faces s))) := by
  obtain ⟨x,y,rfl,a⟩ := h
  obtain ⟨_,_,_,v,w⟩ := a.hits
  apply (F.edge_bd v w).trans
  intro f
  simp [faces,cone,lin,vertex,eval,Bool.xor_comm]

theorem cost_boundary (h : All (F.Good D W) c) :
    (Chain.Same (bd (lin F.cost c)) (lin F.vertex (bd c))) := by
  induction c with
  | zero => exact .refl _
  | gen s => exact Good.bd h
  | sum c d ih ik => exact (ih h.1).add (ik h.2)

theorem Ambient.labels (h : F.Ambient D x y c) :
    All (Local.Seen F.cat D) (lin F.cost c) ∧
    (Chain.Same (bd (lin F.cost c)) (((Chain.sum (gen [F.lab y]) (gen [F.lab x]))))) := by
  refine ⟨h.1.linear (fun _ m => m.seen),
    (cost_boundary h.1).trans ((h.2.lin_map _).trans ?_)⟩
  intro f
  simp [Ends,lin,vertex,eval,Bool.xor_comm]

theorem Ambient.rev (h : F.Ambient D x y c) : F.Ambient D y x c := by
  refine ⟨h.1,h.2.trans ?_⟩
  intro f
  simp [Ends,eval,Bool.xor_comm]

theorem Ambient.add (h : F.Ambient D x y c) (g : F.Ambient D y z u) :
    F.Ambient D x z ((Chain.sum (c) (u))) := by
  refine ⟨⟨h.1,g.1⟩,(h.2.add g.2).trans ?_⟩
  intro f
  simp [Ends,eval]

theorem Ambient.direct (h : F.Trace D D x y) : F.Ambient D x y (gen [x,y]) := by
  refine ⟨⟨x,y,rfl,h⟩,?_⟩
  intro f
  simp [bd,lin,faces,cone,eval,Ends,Bool.xor_comm]

theorem Traversable.step (h : F.Traversable D x y)
    (g : F.Traversable D y z) : F.Traversable D x z := by
  obtain ⟨_,a⟩ := h
  obtain ⟨_,b⟩ := g
  exact ⟨_,a.add b⟩

theorem Traversable.rev (h : F.Traversable D x y) : F.Traversable D y x := by
  obtain ⟨_,a⟩ := h
  exact ⟨_,a.rev⟩

theorem Traversable.self (F : World A R) (D : P3 R → Prop) (x : P3 R) :
    F.Traversable D x x := ⟨zero,trivial,(add_self _).symm⟩

end World

end Flow
end Erdos188

-- FlowBalls.lean
/-! Elementary geometry of Euclidean balls, written in squared radii. -/
namespace Erdos188
namespace Flow
open Chain Carrier Bridge Charge Incidence GridGeometry East TagGrid Obstacle
open Mixed Mixed.Coordinates Mixed.Link



variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

variable {V A : Type} {Q : List A → Prop}
variable {D W B : P3 R → Prop} {x y z : P3 R} {r d : R} {s t : List (P3 R)}
  {k : Nat} {c u v : Chain (P3 R)}
variable {C O : Pt R → Prop} {a : Root R} {cat : Catalog A R}

variable {F : World A R} {i j : Nat}

open Local (Ball)

def ClosedBall (x : P3 R) (r : R) (y : P3 R) := sq y x ≤ r

theorem sq_nonnegative (x y : P3 R) : 0 ≤ sq x y := by
  have a := Erdos188.OrderFacts.rule_sq_nonneg (a:=x.1-y.1)
  have b := Erdos188.OrderFacts.rule_sq_nonneg (a:=x.2.1-y.2.1)
  have c := Erdos188.OrderFacts.rule_sq_nonneg (a:=x.2.2-y.2.2)
  unfold GridGeometry.sq
  grind

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem sq_symm (x y : P3 R) : GridGeometry.sq x y = GridGeometry.sq y x := by unfold GridGeometry.sq;grind

theorem self_ball (x : P3 R) (rp : 0 < r) : Ball x r x := by
  unfold Ball GridGeometry.sq;grind

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem blend_sq (x y z : P3 R) (t : R) :
    GridGeometry.sq (blend t x y) z = t*GridGeometry.sq x z+(1-t)*GridGeometry.sq y z-t*(1-t)*GridGeometry.sq x y := by
  unfold blend plus times GridGeometry.sq
  grind

theorem blend_bound (x y z : P3 R) {t : R} (l : 0≤t) (m : t≤1) :
    sq (blend t x y) z ≤ t*sq x z+(1-t)*sq y z := by
  have k := Erdos188.OrderFacts.rule_mul_nonneg (Erdos188.OrderFacts.rule_mul_nonneg l
    (show 0≤1-t by grind)) (sq_nonnegative x y)
  rw [blend_sq]
  grind

theorem closed_convex (z : P3 R) (r : R) : Convex (ClosedBall z r) := by
  intro x m y n t l u
  unfold ClosedBall at *
  have a := blend_bound x y z l u
  have b := Erdos188.OrderFacts.rule_mul_nonneg l (show 0≤r-sq x z by grind)
  have c := Erdos188.OrderFacts.rule_mul_nonneg (show 0≤1-t by grind) (show 0≤r-sq y z by grind)
  grind

theorem ball_convex (z : P3 R) (r : R) : Convex (Ball z r) := by
  intro x m y n t l u
  unfold Ball at *
  have a := blend_bound x y z l u
  by_cases h : t=0
  · rw [h] at a; grind
  have b := Erdos188.OrderFacts.rule_mul_pos (show 0<t by grind) (show 0<r-sq x z by grind)
  have c := Erdos188.OrderFacts.rule_mul_nonneg (show 0≤1-t by grind) (show 0≤r-sq y z by grind)
  grind

theorem sq_limit {f g : Nat → P3 R} (l : Lim3 f x) (m : Lim3 g y) :
    Lim (fun i => sq (f i) (g i)) (sq x y) :=
  ((l.x.sub m.x).square.add (l.y.sub m.y).square).add (l.z.sub m.z).square

theorem ball_open (x : P3 R) (r : R) : Open3 (Ball x r) :=
  fun _ h _ l => (sq_limit l (Lim3.const _)).below _ h

theorem Open3.radius (complete : Complete R) (op : Open3 D) (m : D x) :
    ∃ r, 0<r ∧ ∀ y, Ball x r y → D y := by
  obtain ⟨b,bp,s⟩ := op.box complete m
  refine ⟨b^2,Erdos188.OrderFacts.rule_sq_pos (by grind),?_⟩
  intro y h
  apply s
  have k := sq_coords (a:=y) (b:=x) (r:=b^2) (by unfold Ball at h;grind)
  have test (u v : R) (e : (u-v)^2≤b^2) : Band b v u := by
    constructor
    · apply Classical.byContradiction
      intro no
      have := Erdos188.OrderFacts.rule_mul_pos (show 0<v-u-b by grind) (show 0<v-u+b by grind)
      grind
    · apply Classical.byContradiction
      intro no
      have := Erdos188.OrderFacts.rule_mul_pos (show 0<u-v-b by grind) (show 0<u-v+b by grind)
      grind
  exact ⟨test _ _ k.1,test _ _ k.2.1,test _ _ k.2.2,by unfold Band rep;grind⟩

def Flat (D : P3 R → Prop) (p : State R) := D (xyz p) ∧ p.2.2=0

theorem closed_flat (x : P3 R) (r : R) : ClosedSet (Flat (ClosedBall x r)) := by
  intro f p h m
  have z : Lim (fun i => (f i).2.2) 0 := (Lim.const 0).same (fun i => (m i).2)
  refine ⟨?_,h.w.unique z⟩
  apply Classical.byContradiction
  intro no
  unfold ClosedBall at no
  obtain ⟨i,u⟩ := ((sq_limit (xyz_lim h) (Lim3.const x)).above r (by grind)).pick
  exact Std.lt_irrefl (Std.lt_of_lt_of_le u (m i).1)

theorem compact_ball (complete : Complete R) (x : P3 R) (rp : 0 < r) :
    CompactSet (Flat (ClosedBall x r)) := by
  apply compact_of_bounded complete (closed_flat x r) (rep x) (r+1) (by grind)
  intro y h
  have e := sq_coords (a:=xyz y) (b:=x) h.1
  have test (a b : R) (m : (a-b)^2 ≤ r) : Within (r+1) b a := by
    have l := Erdos188.OrderFacts.rule_sq_nonneg (a:=a-b+1/2)
    have u := Erdos188.OrderFacts.rule_sq_nonneg (a:=a-b-1/2)
    unfold Within
    grind
  exact ⟨test _ _ e.1,test _ _ e.2.1,test _ _ e.2.2,by have := h.2;unfold Within rep;grind⟩

end Flow
end Erdos188

-- FlowRoutes.lean
namespace Erdos188
namespace Flow
open Chain Carrier Bridge Charge Incidence GridGeometry East TagGrid Obstacle
open Mixed Mixed.Coordinates Mixed.Link



variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

variable {V A : Type} {Q : List A → Prop}
variable {D W B : P3 R → Prop} {x y z : P3 R} {r d : R} {s t : List (P3 R)}
  {k : Nat} {c u v : Chain (P3 R)}
variable {C O : Pt R → Prop} {a : Root R} {cat : Catalog A R}

variable {F : World A R} {i j : Nat}

namespace World
variable (F)

open Local (Ball)

theorem through_open (x : P3 R) : Open3 (fun p => Local.Through F.cat p x) := by
  intro p m f l
  exact (F.stable f p l).map (fun i h a u => m a (h _ u))

theorem through_self (x : P3 R) : Local.Through F.cat x x := fun _ h => h

theorem near_trace (o : Open3 D) (m : InMask D F.clear x)
    {f : Nat → P3 R} (l : Lim3 f x) : Tail (fun i => F.Trace D D x (f i)) := by
  have op := (o.both F.mask.op).both (F.through_open x)
  obtain ⟨r,rp,k⟩ := op.box F.complete ⟨m,F.through_self x⟩
  apply ((rep_lim l).near _ rp).map
  intro i y
  refine ⟨x,m.1,m.2,Box x r,box_convex _ _,(box_self x rp).box,y.box,?_⟩
  intro p a
  obtain ⟨⟨h,u⟩,e⟩ := k p a
  exact ⟨h,h,u,e⟩

noncomputable def reached (D : P3 R → Prop) (x y : P3 R) : Bool := by
  classical
  exact decide (F.Traversable D x y)

theorem reached_iff : F.reached D x y = true ↔ F.Traversable D x y := by
  classical
  simp [reached]

theorem locally_reached (o : Open3 D) (x : P3 R) :
    Varies (InMask D F.clear) (F.reached D x) := by
  intro y m f l _
  apply (F.near_trace o m l).map
  intro i d
  have a : F.Traversable D y (f i) := ⟨_,Ambient.direct d⟩
  apply Bool.eq_iff_iff.mpr
  rw [F.reached_iff,F.reached_iff]
  exact ⟨fun k => k.step a.rev,fun k => k.step a⟩

theorem route (o : Open3 D) (dc : Convex D)
    (m : D x) (n : D y) (a : F.clear x) (b : F.clear y) :
    F.Traversable D x y := by
  have k := F.mask.pass D o (dc.connected F.complete) _ (F.locally_reached o x)
    y ⟨n,b⟩ x ⟨m,a⟩
  exact F.reached_iff.mp (k.trans (F.reached_iff.mpr (Traversable.self F _ _)))

theorem in_ball (x : P3 R) (rp : 0 < r) :
    ∃ y, Ball x r y ∧ F.clear y :=
  F.mask.dense _ (ball_open _ _) ⟨x,self_ball _ rp⟩

theorem disk_reduction (W : P3 R → Prop)
    (all : F.Success W W)
    (h : F.Ambient W x y c) (g : F.Ambient W x z u) (l : F.Ambient W y z v) :
    Bounds (Local.Filled F.cat W)
      ((Chain.sum (lin F.cost v) (((Chain.sum (lin F.cost u) (((Chain.sum (lin F.cost c) (zero))))))))) := by
  apply all ((Chain.sum (v) (((Chain.sum (u) (((Chain.sum (c) (zero))))))))) ⟨l.1,g.1,h.1,trivial⟩
  apply (l.2.add (g.2.add (h.2.add (Same.refl zero)))).trans
  intro f
  simp only [Ends,eval,Bool.xor_false]
  exact (show ∀ a b c : Bool, ((b^^c)^^((a^^c)^^(a^^b)))=false from by decide) _ _ _

def AllDisks := ∀ x : P3 R, ∀ r : R, 0<r → F.Success (Ball x r) (Ball x r)

noncomputable def paths (h : F.AllDisks) : Local.Paths F.cat where
  Sample := {p : P3 R // F.clear p}
  point := Subtype.val
  label p := F.lab p.val
  lives p := F.live p.val
  dense x r rp := by
    obtain ⟨y,z,m⟩ := F.in_ball x rp
    exact ⟨⟨y,m⟩,z⟩
  path U a b e := ∃ c, F.Ambient U a.val b.val c ∧ e = lin F.cost c
  choose x r _ a b u v := by
    obtain ⟨c,m⟩ := F.route (ball_open x r) (ball_convex x r) u v a.property b.property
    exact ⟨_,c,m,rfl⟩
  widen := by
    rintro X Y sub a b e ⟨c,m,rfl⟩
    exact ⟨c,m.widen sub,rfl⟩
  edges := by
    rintro X a b e ⟨c,m,rfl⟩
    exact m.labels
  disk := by
    rintro x r rp a b c e f g ⟨p,i,rfl⟩ ⟨q,j,rfl⟩ ⟨u,k,rfl⟩
    exact F.disk_reduction _ (h x r rp) i j k

end World

end Flow
end Erdos188

-- FlowSuccess.lean
/-!
Extend a local mod-triangle potential to all polygonal chains. Across
a given segment, compare the potential to the fixed cone at its owner.
Their difference is locally constant, so constant along that segment.
No limit of chains or choice of a singular-homology model is needed.
-/
namespace Erdos188
namespace Flow
open Chain Carrier Bridge Charge Incidence GridGeometry East TagGrid Obstacle
open Mixed Mixed.Coordinates Mixed.Link



variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

variable {V A : Type} {Q : List A → Prop}
variable {D W B : P3 R → Prop} {x y z : P3 R} {r d : R} {s t : List (P3 R)}
  {k : Nat} {c u v : Chain (P3 R)}
variable {C O : Pt R → Prop} {a : Root R} {cat : Catalog A R}

variable {F : World A R} {i j : Nat}


def pointCost (T : V → Chain A) : List V → Chain A
  | [x] => T x
  | _ => zero

omit [IsStrictOrderedRing R] in
theorem mod_constant (T : P3 R → Chain A)
    (conn : Connected B)
    (lc : ∀ x, B x → ∀ f, Lim3 f x → (∀ i, B (f i)) →
      Tail (fun i => SameMod Q (T x) (T (f i)))) (l : B x) (r : B y) :
    SameMod Q (T x) (T y) := by
  classical
  let color := fun z => decide (SameMod Q (T x) (T z))
  have ok : Varies B color := by
    intro z m f lim sub
    apply (lc z m f lim sub).map
    intro i u
    apply Bool.eq_iff_iff.mpr
    simp only [color,decide_eq_true_eq]
    exact ⟨fun h => h.trans u.symm,fun h => h.trans u⟩
  have k := conn color ok x l y r
  have h : color x=true := decide_eq_true (SameMod.refl _)
  exact of_decide_eq_true (k.symm.trans h)

namespace World

def Potential (F : World A R) (D W : P3 R → Prop) (T : P3 R → Chain A) :=
  ∀ p, W p → F.clear p → ∀ f, Lim3 f p →
    Tail (fun i => W (f i) → F.clear (f i) →
      Diff (Local.Filled F.cat D) (F.E p (f i)) (T p) (T (f i)))

variable {T : P3 R → Chain A}

theorem Trace.diff (g : F.Trace D W x y) (loc : F.Potential D W T) :
    Diff (Local.Filled F.cat D) (F.E x y) (T x) (T y) := by
  obtain ⟨z,m,n,B,k,l,r,hit⟩ := g
  have simpAt (p q : P3 R) (a : B p) (b : B q) :
      Diff (Local.Filled F.cat D) (F.E p q) (F.E p z) (F.E q z) := by
    rw [F.E_symm q z]
    exact F.clear_tri m n ((hit p a).2.2.2 _ (F.live _)) (F.live z)
      ((hit q b).2.2.2 _ (F.live _))
  have eq : SameMod (Local.Filled F.cat D) ((Chain.sum (T x) (F.E x z))) ((Chain.sum (T y) (F.E y z))) := by
    refine mod_constant (fun p => (Chain.sum (T p) (F.E p z))) (k.connected F.complete) ?_ l r
    intro p h f lim sub
    have a := hit p h
    apply (loc p a.2.1 a.2.2.1 _ lim).map
    intro i e
    have b := hit _ (sub i)
    exact (e b.2.1 b.2.2.1).step (simpAt p _ h (sub i))
  exact Diff.delta eq (simpAt _ _ l r)

theorem cost_shift (h : F.Potential D W T) (g : All (F.Good D W) c) :
    Bounds (Local.Filled F.cat D) ((Chain.sum (lin (pointCost T) (bd c)) (lin F.cost c))) := by
  induction c with
  | zero => exact Bounds.empty.eq (add_zero _).symm
  | gen s =>
    obtain ⟨p,q,rfl,t⟩ := g
    apply Bounds.eq (t.diff h)
    intro f
    simp [bd,lin,cost,pointCost,faces,cone,eval,Bool.xor_comm]
  | sum c u ih ig =>
    apply Bounds.eq ((ih g.1).add (ig g.2))
    intro f
    simp only [bd_add,lin,eval,Bool.xor_assoc]
    rw [Bool.xor_left_comm (eval f (lin F.cost c))]

theorem Potential.success (h : F.Potential D W T) : F.Success D W := by
  intro c g cycle
  apply (cost_shift h g).eq
  intro f
  rw [eval,(cycle.lin_map (pointCost T)) f]
  simp [lin,eval]

theorem Success.good (s : F.Success D W) (op : Open3 W) (m : W x) :
    ¬F.Bad D x := fun h => h ⟨W,op,m,s⟩

theorem bad_closed (F : World A R) (D : P3 R → Prop) :
    ClosedSet (fun p => F.Bad D (xyz p)) := by
  rintro f p l a ⟨W,o,m,s⟩
  obtain ⟨i,j⟩ := (o _ m _ (xyz_lim l)).pick
  exact a i ⟨W,o,j,s⟩

/-- A temporal vertex with no other active neighbor cones off all
local edges, even if some physical contact is present. -/
theorem cone_to {b : A} (dx : D x) (l : F.cat.live x b)
    (free : ∀ c, F.cat.live x c → ¬Arc.Next (F.cat.time b) (F.cat.time c)) :
    ¬ F.Bad D x := by
  let U := fun y => Local.Through F.cat y x
  let P := fun y => Edge F.cat.time (F.lab y) b
  have localP : F.Potential D U P := by
    intro p m c f k
    apply (F.stable f p k).map
    intro i h y _
    have n := m _ (F.live p)
    have r := y _ (F.live (f i))
    have e := free _ n
    have rev : ¬Arc.Next (F.time p) (F.cat.time b) := by
      unfold time
      unfold Arc.Next at *
      omega
    have tri := F.triangle dx n l r rev (free _ r) (F.spaced c (F.live _) (h _ (F.live _)))
    have u : P (f i)=Edge F.cat.time b (F.lab (f i)) := Edge.symm _ _ _
    rw [u]
    exact tri
  exact localP.success.good (F.through_open _) (F.through_self _)

theorem bad_not_clear (d : D x) (b : F.Bad D x) : ¬F.clear x :=
  fun h => cone_to d (F.live _) (fun _ m => F.spaced h (F.live _) m) b

theorem bad_neighbors (d : D x) (b : F.Bad D x) (i : Nat) (hi : i<8)
    (e : Held F.C (East.encode F.root x) i) :
    ∃ j<8, Arc.Next i j ∧ Held F.C (East.encode F.root x) j := by
  obtain ⟨a,m,rfl⟩ := (F.act x i hi).mpr e
  apply Classical.byContradiction
  intro no
  exact cone_to d m (fun c t q => no ⟨_,F.range t,q,F.held t⟩) b

end World

end Flow
end Erdos188

-- FlowArc.lean
/-! Convert the interval and stationary geometric data into an
honest local potential. The stationary time is eliminated first. -/
namespace Erdos188
namespace Flow
open Chain Carrier Bridge Charge Incidence GridGeometry East TagGrid Obstacle
open Mixed Mixed.Coordinates Mixed.Link



variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

variable {V A : Type} {Q : List A → Prop}
variable {D W B : P3 R → Prop} {x y z : P3 R} {r d : R} {s t : List (P3 R)}
  {k : Nat} {c u v : Chain (P3 R)}
variable {C O : Pt R → Prop} {a : Root R} {cat : Catalog A R}

variable {F : World A R} {i j : Nat}


abbrev Key := Nat × Bool

def keys : List Key :=
  [(0,false),(0,true),(1,false),(1,true),(2,false),(2,true),(3,false),(3,true),
   (4,false),(4,true),(5,false),(5,true),(6,false),(6,true),(7,false),(7,true)]

theorem in_keys (u : Key) (k : u.1<8) : u ∈ keys := by
  obtain ⟨i,b⟩ := u
  change i<8 at k
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 by omega)
    with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> decide

structure Stage (F : World A R) (x : P3 R) where
  plan : Arc.Plan F.C (East.encode F.root x)

namespace Stage

variable (S : Stage F x) {g h w : Key}

def mid (u : P3 R) := East.encode F.root u

def scope (p : P3 R) := Local.Through F.cat p x ∧ S.plan.U (East.encode F.root p)

def sign (p : P3 R) (i : Nat) :=
  if i=S.plan.pivot then S.plan.side (East.encode F.root p) else false

noncomputable def symbol (p : P3 R) : Key := (F.time p,S.sign p (F.time p))

def Occ (p : P3 R) (g : Key) :=
  Local.Through F.cat p x ∧ Arc.Active F.C S.plan.U (East.encode F.root p) g.1 ∧
    g.2=S.sign p g.1

def Used (g : Key) := ∃ p, S.Occ p g

def Link (g h : Key) :=
  (∃ p, S.Occ p g ∧ S.Occ p h) ∨ (g.1 ≠ S.plan.pivot ∧ h.1 ≠ S.plan.pivot ∧
    S.Used g ∧ S.Used h ∧ Arc.Overlap S.plan.lo S.plan.hi g.1 h.1)

def Before (g h : Key) :=
  g.1=S.plan.pivot ∨ (h.1≠S.plan.pivot ∧ S.plan.hi g.1 ≤ S.plan.hi h.1)

noncomputable def edge (g h : Key) :=
  Edge F.cat.time (F.base x g.1) (F.base x h.1)

theorem scope_open : Open3 S.scope :=
  (F.through_open _).both (fun _ m _ l => S.plan.opened _ m _ (l.encode_lim F.root))

theorem scope_self : S.scope x := ⟨F.through_self _,S.plan.here⟩

theorem occurs {p : P3 R} (m : S.scope p) (c : F.clear p) :
    S.Occ p (S.symbol p) :=
  ⟨m.1,⟨m.2,(F.clear_iff _).mp c,F.range (F.live _),F.held (F.live _)⟩,rfl⟩

variable {S}

theorem Link.flip (l : S.Link g h) : S.Link h g := by
  rcases l with ⟨p,m,n⟩|⟨a,b,u,v,o⟩
  · exact .inl ⟨p,n,m⟩
  · exact .inr ⟨b,a,v,u,o.2,o.1⟩

theorem Link.used (l : S.Link g h) : S.Used g :=
  l.elim (fun ⟨p,m,_⟩ => ⟨p,m⟩) (fun e => e.2.2.1)

theorem Link.free (l : S.Link g h) : ¬Arc.Next g.1 h.1 := by
  rcases l with ⟨p,m,n⟩|⟨a,b,⟨p,u⟩,⟨q,v⟩,o⟩
  · exact F.no_next ((F.clear_iff p).mpr m.2.1.2.1) m.2.1.2.2.1 n.2.1.2.2.1
      m.2.1.2.2.2 n.2.1.2.2.2
  · exact fun e => S.plan.split _ _ _ _ a b u.2.1 v.2.1 e o

theorem Used.active (u : S.Used g) : F.cat.act x g.1 := by
  obtain ⟨p,m,j,_⟩ := u
  obtain ⟨c,h,e⟩ := (F.act p g.1 j.2.2.1).mpr j.2.2.2
  exact ⟨c,m c h,e⟩

theorem Link.ordinary (l : S.Link g h) (u : g.1≠S.plan.pivot) (v : h.1≠S.plan.pivot) :
    Arc.Overlap S.plan.lo S.plan.hi g.1 h.1 :=
  l.elim (fun ⟨_,a,b⟩ => S.plan.linked _ _ _ u v a.2.1 b.2.1) (fun e => e.2.2.2.2)

theorem Link.withPivot (l : S.Link g h) (a : h.1=S.plan.pivot) :
    ∃ p, S.Occ p g ∧ Arc.Active F.C S.plan.U (East.encode F.root p) S.plan.pivot ∧
      h.2=S.plan.side (East.encode F.root p) := by
  obtain ⟨p,m,n⟩ := l.resolve_right (fun e => e.2.1 a)
  have z := n.2.2
  unfold sign at z
  rw [ite_eq_left a] at z
  exact ⟨p,m,a ▸ n.2.1,z⟩

theorem Link.pivot_same (l : S.Link g h) (a : h.1=S.plan.pivot) (b : g.1=S.plan.pivot) :
    g=h := by
  obtain ⟨p,m,_,e⟩ := l.withPivot a
  have z := m.2.2
  unfold sign at z
  rw [ite_eq_left b] at z
  exact Prod.ext (b.trans a.symm) (z.trans e.symm)

theorem shortcut (l : S.Link g h) (m : S.Link h w) (a : h.1=S.plan.pivot) :
    S.Link g w := by
  by_cases b : g.1=S.plan.pivot
  · rw [l.pivot_same a b]
    exact m
  by_cases c : w.1=S.plan.pivot
  · rw [m.flip.pivot_same a c]
    exact l
  obtain ⟨p,i,k,e⟩ := l.withPivot a
  obtain ⟨q,j,t,f⟩ := m.flip.withPivot a
  exact .inr ⟨b,c,l.used,m.flip.used,S.plan.skip _ _ _ _ b c k t (e.symm.trans f) i.2.1 j.2.1⟩

variable (S)

theorem chord : Chord S.Link S.Before := by
  refine ⟨fun _ _ m => m.flip,?_,?_,?_⟩
  · intro g h
    unfold Before
    grind
  · intro g h w i j
    unfold Before at *
    grind
  · intro g h w l m p q
    by_cases a : h.1=S.plan.pivot
    · exact shortcut l m a
    obtain ⟨b,u⟩ := p.resolve_left a
    obtain ⟨c,v⟩ := q.resolve_left a
    have e := l.ordinary b a
    have f := m.ordinary a c
    exact .inr ⟨b,c,l.used,m.flip.used,Std.le_trans e.1 v,Std.le_trans f.2 u⟩

theorem full (dx : D x) :
    Full (Local.Filled F.cat D) S.Link (edge (x:=x) (F:=F)) := by
  constructor
  · exact fun _ => Edge.refl _ _
  · exact fun _ _ => Edge.symm _ _ _
  · intro a b c ab bc ac
    apply F.triangle dx (F.base_live x a.1) (F.base_live x b.1) (F.base_live x c.1)
    · rw [F.base_time ab.used.active,F.base_time bc.used.active]
      exact ab.free
    · rw [F.base_time bc.used.active,F.base_time ac.flip.used.active]
      exact bc.free
    · rw [F.base_time ab.used.active,F.base_time ac.flip.used.active]
      exact ac.free

theorem retain {p : P3 R} (m : S.scope p) (cl : F.clear p)
    (f : Nat → P3 R) (lim : Lim3 f p) :
    Tail (fun i => S.scope (f i) → F.clear (f i) → S.Occ p (S.symbol (f i))) := by
  have pivot : Tail (fun i => Arc.Active F.C S.plan.U (East.encode F.root (f i)) S.plan.pivot →
      Arc.Active F.C S.plan.U (East.encode F.root p) S.plan.pivot →
      S.plan.side (East.encode F.root (f i))=S.plan.side (East.encode F.root p)) := by
    by_cases h : Arc.Active F.C S.plan.U (East.encode F.root p) S.plan.pivot
    · exact (S.plan.stable _ h _ (lim.encode_lim F.root)).map (fun _ t m _ => t m)
    · exact ⟨0,fun _ _ _ e => (h e).elim⟩
  apply ((F.stable _ _ lim).both pivot).map
  intro i g hi ci
  have u := g.1 _ (F.live _)
  have v : Arc.Active F.C S.plan.U (East.encode F.root p) (F.time (f i)) :=
    ⟨m.2,(F.clear_iff _).mp cl,F.range u,F.held u⟩
  refine ⟨m.1,v,?_⟩
  change S.sign (f i) (F.time (f i))=S.sign p (F.time (f i))
  unfold sign
  split
  · rename_i e
    have w : Arc.Active F.C S.plan.U (East.encode F.root (f i)) (F.time (f i)) :=
      (S.occurs hi ci).2.1
    exact g.2 (e ▸ w) (e ▸ v)
  · rfl

theorem actual_edge {p q : P3 R} (m : S.scope p) (n : S.scope q) :
    edge (F:=F) (x:=x) (S.symbol p) (S.symbol q)=F.E p q := by
  change Edge F.cat.time (F.base x (F.cat.time (F.lab p)))
    (F.base x (F.cat.time (F.lab q))) = F.E p q
  rw [F.base_eq (m.1 _ (F.live p)),F.base_eq (n.1 _ (F.live q))]
  rfl

theorem success (dx : D x) : F.Success D S.scope := by
  obtain ⟨T,h⟩ := S.chord.potential (S.full dx) keys
  apply World.Potential.success (T:=fun x => T (S.symbol x))
  intro p m c f l
  apply (S.retain m c f l).map
  intro i u n k
  rw [←S.actual_edge m n]
  exact h _ (in_keys _ (F.range (F.live p))) _ (in_keys _ (F.range (F.live (f i))))
    (.inl ⟨p,S.occurs m c,u n k⟩)

include S in
theorem excludes (dx : D x) : ¬F.Bad D x := (S.success dx).good S.scope_open S.scope_self

end Stage

end Flow
end Erdos188

-- FlowHull.lean
namespace Erdos188
namespace Flow
open Chain Carrier Bridge Charge Incidence GridGeometry East TagGrid Obstacle
open Mixed Mixed.Coordinates Mixed.Link



variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

variable {V A : Type} {Q : List A → Prop}
variable {D W B : P3 R → Prop} {x y z : P3 R} {r d : R} {s t : List (P3 R)}
  {k : Nat} {c u v : Chain (P3 R)}
variable {C O : Pt R → Prop} {a : Root R} {cat : Catalog A R}

variable {F : World A R} {i j : Nat}

open Local (Ball)

/-- Barycentric coordinates with a third coefficient 1-u-v. -/
def Admits (u v : R) := 0 ≤ u ∧ 0 ≤ v ∧ u+v ≤ 1

def mix (x y z : P3 R) (u v : R) :=
  plus (plus (times u x) (times v y)) (times (1-u-v) z)

def Hull (x y z : P3 R) (p : State R) :=
  ∃ u v, Admits u v ∧ p=rep (mix x y z u v)

variable {α β γ δ lam : R} {p : State R}

theorem Admits.convex (a : Admits α β) (b : Admits γ δ)
    (l : 0≤lam) (r : lam≤1) : Admits (lam*α+(1-lam)*γ) (lam*β+(1-lam)*δ) := by
  have k : 0 ≤ 1-lam := by grind
  have g := Erdos188.OrderFacts.rule_mul_nonneg l a.1
  have h := Erdos188.OrderFacts.rule_mul_nonneg k b.1
  have m := Erdos188.OrderFacts.rule_mul_nonneg l a.2.1
  have n := Erdos188.OrderFacts.rule_mul_nonneg k b.2.1
  have s := Erdos188.OrderFacts.rule_mul_nonneg l (show 0≤1-α-β by have := a.2.2;grind)
  have t := Erdos188.OrderFacts.rule_mul_nonneg k (show 0≤1-γ-δ by have := b.2.2;grind)
  unfold Admits
  grind

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem mix_blend (x y z : P3 R) (a b c d t : R) :
    blend t (mix x y z a b) (mix x y z c d) =
      mix x y z (t*a+(1-t)*c) (t*b+(1-t)*d) := by
  unfold blend mix plus times
  apply Prod.ext
  · simp only;grind
  · apply Prod.ext <;> simp only <;> grind

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem rep_inj (h : rep x=rep y) : x=y := congrArg xyz h

theorem hull_convex (x y z : P3 R) : Convex (fun w => Hull x y z (rep w)) := by
  rintro p ⟨a,b,ab,h⟩ q ⟨c,d,cd,k⟩ t l r
  refine ⟨_,_,ab.convex cd l r,?_⟩
  rw [rep_inj h,rep_inj k,mix_blend]

theorem hull_vertices (x y z : P3 R) :
    Hull x y z (rep x) ∧ Hull x y z (rep y) ∧ Hull x y z (rep z) := by
  refine ⟨⟨1,0,by unfold Admits;grind,?_⟩,⟨0,1,by unfold Admits;grind,?_⟩,
    ⟨0,0,by unfold Admits;grind,?_⟩⟩
  all_goals
    apply congrArg rep
    unfold mix plus times
    apply Prod.ext
    · simp only; grind
    · apply Prod.ext <;> simp only <;> grind

theorem Admits.lim {u v : Nat → R} (lu : Lim u α) (lv : Lim v β)
    (h : ∀ i, Admits (u i) (v i)) : Admits α β := by
  refine ⟨?_,?_,?_⟩
  · apply Classical.byContradiction
    intro bad
    obtain ⟨i,k⟩ := (lu.below 0 (by grind)).pick
    exact Std.lt_irrefl (Std.lt_of_lt_of_le k (h i).1)
  · apply Classical.byContradiction
    intro bad
    obtain ⟨i,k⟩ := (lv.below 0 (by grind)).pick
    exact Std.lt_irrefl (Std.lt_of_lt_of_le k (h i).2.1)
  · apply Classical.byContradiction
    intro bad
    obtain ⟨i,k⟩ := ((lu.add lv).above 1 (by grind)).pick
    exact Std.lt_irrefl (Std.lt_of_lt_of_le k (h i).2.2)

theorem mix_lim (x y z : P3 R) {u v : Nat → R} (lu : Lim u α) (lv : Lim v β) :
    Lim3 (fun i => mix x y z (u i) (v i)) (mix x y z α β) := by
  have coord (x y z : R) :=
    ((lu.mul (Lim.const x)).add (lv.mul (Lim.const y))).add
      ((((Lim.const 1).sub lu).sub lv).mul (Lim.const z))
  exact ⟨coord _ _ _,coord _ _ _,coord _ _ _⟩

theorem hull_closed (complete : Complete R) (x y z : P3 R) : ClosedSet (Hull x y z) := by
  intro f p l m
  have pick (i) : ∃ w : Pt R, Admits w.1 w.2 ∧ f i=rep (mix x y z w.1 w.2) := by
    obtain ⟨a,b,h,e⟩ := m i
    exact ⟨(a,b),h,e⟩
  let u := fun i => (Classical.choose (pick i)).1
  let v := fun i => (Classical.choose (pick i)).2
  have e i : Admits (u i) (v i) ∧ f i=rep (mix x y z (u i) (v i)) :=
    Classical.choose_spec (pick i)
  have b (i) : Within 2 0 (u i) ∧ Within 2 0 (v i) := by
    have h := (e i).1
    unfold Admits at h
    unfold Within
    grind
  obtain ⟨σ,n,a,h⟩ := bounded_subsequence complete u 2 (by grind) 0 (fun i => (b i).1)
  obtain ⟨τ,w,c,k⟩ := bounded_subsequence complete (fun i => v (σ i)) 2 (by grind) 0 (fun i => (b _).2)
  have g : Lim (fun i => u (σ (τ i))) a := h.subseq w
  refine ⟨a,c,Admits.lim g k (fun _ => (e _).1),?_⟩
  have q := rep_lim (mix_lim x y z g k)
  have eq : (fun i => f (σ (τ i))) = (fun i => rep (mix x y z (u (σ (τ i))) (v (σ (τ i))))) :=
    funext (fun i => (e _).2)
  have s : StateLim (fun i => f (σ (τ i))) p := l.subseq (n.comp w)
  rw [eq] at s
  exact s.unique q

end Flow
end Erdos188

-- FlowPlanes.lean
namespace Erdos188
namespace Flow
open Chain Carrier Bridge Charge Incidence GridGeometry East TagGrid Obstacle
open Mixed Mixed.Coordinates Mixed.Link



variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

variable {V A : Type} {Q : List A → Prop}
variable {D W B : P3 R → Prop} {x y z : P3 R} {r d : R} {s t : List (P3 R)}
  {k : Nat} {c u v : Chain (P3 R)}
variable {C O : Pt R → Prop} {a : Root R} {cat : Catalog A R}

variable {F : World A R} {i j : Nat}

open Local (Ball)

def form (a b c : R) (p x : P3 R) :=
  a*(x.1-p.1)+b*(x.2.1-p.2.1)+c*(x.2.2-p.2.2)

def Miss (p x y z : P3 R) :=
  ∃ a b c, form a b c p x=0 ∧ form a b c p y=0 ∧ form a b c p z≠0

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem normal_exists (a b c d e f : R) : ∃ u v w,
    u*a+v*b+w*c=0 ∧ u*d+v*e+w*f=0 ∧ (u≠0 ∨ v≠0 ∨ w≠0) := by
  by_cases k : b*f-c*e≠0 ∨ c*d-a*f≠0 ∨ a*e-b*d≠0
  · exact ⟨b*f-c*e,c*d-a*f,a*e-b*d,by grind,by grind,k⟩
  by_cases h : a≠0 ∨ b≠0
  · exact ⟨b,-a,0,by grind⟩
  by_cases h' : d≠0 ∨ e≠0
  · exact ⟨e,-d,0,by grind⟩
  exact ⟨1,0,0,by grind⟩

theorem form_open (a b c : R) (p : P3 R) :
    Open3 (fun x => form a b c p x ≠ 0) := by
  intro x h f l
  exact ((((Lim.const a).mul (l.x.sub (Lim.const p.1))).add
    ((Lim.const b).mul (l.y.sub (Lim.const p.2.1)))).add
    ((Lim.const c).mul (l.z.sub (Lim.const p.2.2)))).avoid h

theorem form_dense (complete : Complete R) {a b c : R}
    (h : a≠0 ∨ b≠0 ∨ c≠0) (p : P3 R) :
    Dense (fun x => form a b c p x ≠ 0) := by
  rintro U o ⟨x,m⟩
  by_cases k : form a b c p x≠0
  · exact ⟨x,m,k⟩
  obtain ⟨r,t,w⟩ := o.box complete m
  have n : r≠0 := by grind
  unfold form at k ⊢
  rcases h with l|l|l
  · refine ⟨(x.1+r,x.2.1,x.2.2),w _ ?_,?_⟩
    · unfold Box InBox Band rep;grind
    · intro e
      have eq : a*r=0 := by simp only at e;grind
      exact (Erdos188.OrderFacts.rule_of_mul_eq_zero eq).elim l n
  · refine ⟨(x.1,x.2.1+r,x.2.2),w _ ?_,?_⟩
    · unfold Box InBox Band rep;grind
    · intro e
      have eq : b*r=0 := by simp only at e;grind
      exact (Erdos188.OrderFacts.rule_of_mul_eq_zero eq).elim l n
  · refine ⟨(x.1,x.2.1,x.2.2+r),w _ ?_,?_⟩
    · unfold Box InBox Band rep;grind
    · intro e
      have eq : c*r=0 := by simp only at e;grind
      exact (Erdos188.OrderFacts.rule_of_mul_eq_zero eq).elim l n

theorem miss_patch (complete : Complete R) (p x y : P3 R)
    (o : Open3 D) (m : ∃ z, D z) :
    ∃ U, Open3 U ∧ (∃ z, U z) ∧ ∀ z, U z → D z ∧ Miss p x y z := by
  obtain ⟨a,b,c,l,k,n⟩ := normal_exists (x.1-p.1) (x.2.1-p.2.1) (x.2.2-p.2.2)
    (y.1-p.1) (y.2.1-p.2.1) (y.2.2-p.2.2)
  obtain ⟨z,h,t⟩ := form_dense complete n p D o m
  exact ⟨_,o.both (form_open a b c p),⟨z,h,t⟩,
    fun _ j => ⟨j.1,a,b,c,l,k,j.2⟩⟩

def Skips (p z : P3 R) (s : List (P3 R)) := ∀ x y, s=[x,y] → Miss p x y z

theorem miss_chain (complete : Complete R) (p : P3 R) (l : Layer 2 c)
    (o : Open3 D) (m : ∃ z, D z) :
    ∃ U, Open3 U ∧ (∃ z, U z) ∧ ∀ z, U z → D z ∧ All (Skips p z) c := by
  induction c generalizing D with
  | zero => exact ⟨D,o,m,fun _ h => ⟨h,trivial⟩⟩
  | gen s =>
    change s.length=2 at l
    obtain ⟨x,y,rfl⟩ : ∃ x y, s=[x,y] := by
      cases s with
      | nil => simp at l
      | cons x t =>
        cases t with
        | nil => simp at l
        | cons y u =>
          have : u=[] := by simp at l;exact l
          exact ⟨x,y,by rw [this]⟩
    obtain ⟨U,a,b,g⟩ := miss_patch complete p x y o m
    refine ⟨U,a,b,?_⟩
    intro z h
    refine ⟨(g z h).1,?_⟩
    intro u v eq
    simp at eq
    exact eq.1 ▸ eq.2 ▸ (g _ h).2
  | sum c d ih ik =>
    obtain ⟨U,a,b,g⟩ := ih l.1 o m
    obtain ⟨V,i,j,k⟩ := ik l.2 a b
    exact ⟨V,i,j,fun z h => ⟨(g z (k z h).1).1,(g z (k z h).1).2,(k z h).2⟩⟩


omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem form_mix (a b c u v : R) (p x y z : P3 R) :
    form a b c p (mix x y z u v) =
      u*form a b c p x+v*form a b c p y+(1-u-v)*form a b c p z := by
  unfold form mix plus times
  grind

theorem Miss.avoids {p : P3 R} (m : Miss p x y z)
    (h : Convex B) (i : B x) (j : B y) (k : ¬B p) : ¬Hull x y z (rep p) := by
  obtain ⟨a,b,c,u,v,w⟩ := m
  rintro ⟨r,t,e,l⟩
  have eq := rep_inj l
  have d := form_mix a b c r t p x y z
  rw [←eq,u,v] at d
  have pp : form a b c p p=0 := by unfold form;grind
  have zero : (1-r-t)*form a b c p z=0 := by grind
  have zc := (Erdos188.OrderFacts.rule_of_mul_eq_zero zero).resolve_right w
  have f : mix x y z r t=blend r x y := by
    unfold mix blend plus times
    apply Prod.ext
    · simp only; grind
    · apply Prod.ext <;> simp only <;> grind
  have m : r ≤ 1 := by have := e.2.1;grind
  exact k ((eq.trans f).symm ▸ h x i y j r e.1 m)

end Flow
end Erdos188

-- FlowObstacle.lean
namespace Erdos188
namespace Flow
open Chain Carrier Bridge Charge Incidence GridGeometry East TagGrid Obstacle
open Mixed Mixed.Coordinates Mixed.Link



variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

variable {V A : Type} {Q : List A → Prop}
variable {D W B : P3 R → Prop} {x y z : P3 R} {r d : R} {s t : List (P3 R)}
  {k : Nat} {c u v : Chain (P3 R)}
variable {C O : Pt R → Prop} {a : Root R} {cat : Catalog A R}

variable {F : World A R} {i j : Nat}

open Local (Ball)

/-- Compact passage to a continuum of constant active pattern.
The hypotheses concern actual four-coordinate states, not charges. -/
def Picker (C : Pt R → Prop) (a : Root R) :=
  ∀ H, CompactSet H → Joined H → (∀ p, H p → p.2.2=0) →
    (∃ p q, H p ∧ H q ∧ p≠q) →
    (∀ p, H p → ∀ i<8, Held C (East.encode a (xyz p)) i →
      ∃ j<8, Arc.Next i j ∧ Held C (East.encode a (xyz p)) j) →
    ∃ K, Arc.Piece C K ∧ ∀ P, K P → ∃ p, H p ∧ P=East.encode a (xyz p)

namespace World

def Trouble (F : World A R) (D : P3 R → Prop) (x : P3 R) (r : R)
    (p : State R) := Flat (ClosedBall x r) p ∧ F.Bad D (xyz p)

theorem trouble_compact (F : World A R) (D : P3 R → Prop) (x : P3 R) (rp : 0<r) :
    CompactSet (F.Trouble D x r) := by
  apply (compact_ball F.complete x rp).subset _ (fun p h => h.1)
  intro f p l k
  exact ⟨closed_flat _ _ f p l (fun i => (k i).1),
    F.bad_closed D f p l (fun i => (k i).2)⟩

theorem one_point (geom : Arc.Geometric F.C) (pick : Picker F.C F.root)
    (sub : ∀ y, ClosedBall x r y → D y) {H : State R → Prop}
    (co : CompactSet H) (j : Joined H) (h : ∀ p, H p → F.Trouble D x r p)
    {p q : State R} (m : H p) (n : H q) : p=q := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨K,a,k⟩ := pick H co j (fun p e => (h p e).1.2) ⟨p,q,m,n,bad⟩
    (fun p e => bad_neighbors (sub _ (h p e).1.1) (h p e).2)
  obtain ⟨P,b,⟨g⟩⟩ := geom K a
  obtain ⟨z,u,rfl⟩ := k P b
  have S : Stage F (xyz z) := ⟨g⟩
  exact S.excludes (sub _ (h z u).1.1) (h z u).2

theorem Good.layer (h : F.Good D W s) : s.length=2 := by
  obtain ⟨p,q,rfl,_⟩ := h
  rfl

theorem Good.inside (h : F.Good D W s) : InList D s := by
  obtain ⟨p,q,rfl,_,_,_,_,_,m,n,k⟩ := h
  simp [InList,(k _ m).1,(k _ n).1]

theorem inner_radius (rp : 0<r) (h : All (F.Good (Ball x r) W) c) :
    ∃ d, 0<d ∧ d<r ∧ All (InList (ClosedBall x d)) c := by
  induction c with
  | zero => exact ⟨r/2,by grind,by grind,trivial⟩
  | gen s =>
    obtain ⟨p,q,rfl,_,_,_,_,_,m,n,k⟩ := h
    have hp : sq p x < r := (k _ m).1
    have hq : sq q x < r := (k _ n).1
    by_cases l : sq p x ≤ sq q x
    · have := sq_nonnegative q x
      refine ⟨(r+sq q x)/2,by grind,by grind,?_⟩
      change InList (ClosedBall _ _) _
      simp [InList,ClosedBall]
      grind
    · have := sq_nonnegative p x
      refine ⟨(r+sq p x)/2,by grind,by grind,?_⟩
      change InList (ClosedBall _ _) _
      simp [InList,ClosedBall]
      grind
  | sum c u ih ik =>
    obtain ⟨a,ap,ar,l⟩ := ih h.1
    obtain ⟨b,bp,br,m⟩ := ik h.2
    have up {a b : R} (k : a ≤ b) (v : Chain (P3 R)) (p : All (InList (ClosedBall x a)) v) :
        All (InList (ClosedBall x b)) v :=
      p.imp (fun _ z y j => Std.le_trans (z _ j) k)
    rcases (show a≤b ∨ b≤a from Std.le_total) with t|t
    · exact ⟨b,bp,br,up t c l,m⟩
    · exact ⟨a,ap,ar,l,up t u m⟩

theorem singleton_cone (rp : 0<r) (good : All (F.Good D W) c)
    (inside : All (InList (ClosedBall x r)) c) (cycle : (Chain.Same (bd c) (zero)))
    (b : F.Bad D y) :
    Solution (ClosedBall x r) 2 c (fun p => p=rep y) := by
  have l : Layer 2 c := good.imp (fun _ h => h.layer)
  obtain ⟨_,_,⟨z,m⟩,g⟩ := miss_chain F.complete y l (ball_open x r) ⟨x,self_ball _ rp⟩
  obtain ⟨zh,skip⟩ := g z m
  refine ⟨0,cone z c,?_,cone_fill _ cycle⟩
  apply (All.both good (All.both inside skip)).cone
  intro s h
  obtain ⟨p,q,e,w⟩ := h.1
  subst s
  obtain ⟨o,_,_,B,bconv,mp,mq,a⟩ := w
  have dn : ¬ B y := fun m => bad_not_clear (a _ m).1 b (a _ m).2.2.1
  have n := (h.2.2 p q rfl).avoids bconv mp mq dn
  obtain ⟨i,j,k⟩ := hull_vertices p q z
  refine ⟨rfl,?_,Hull p q z,hull_closed F.complete _ _ _,hull_convex _ _ _,?_,?_⟩
  · intro v v'
    rcases List.mem_cons.mp v' with t|t
    · exact t.symm ▸ (show ClosedBall x r z from Std.le_of_lt zh)
    · exact h.2.1 _ t
  · simp [InList,i,j,k]
  · rintro _ u rfl
    exact n u

theorem avoid_trouble (geom : Arc.Geometric F.C) (pick : Picker F.C F.root)
    (rp : 0<r) (sub : ∀ y, ClosedBall x r y → D y)
    (good : All (F.Good D W) c) (inside : All (InList (ClosedBall x r)) c)
    (cycle : (Chain.Same (bd c) (zero))) :
    Solution (ClosedBall x r) 2 c (F.Trouble D x r) := by
  have l : Layer 2 c := good.imp (fun _ h => h.layer)
  have m : ClosedBall x r x := Std.le_of_lt (self_ball _ rp)
  refine reduce_to_connected F.complete (closed_convex x r) m (by decide : 2≤2) l inside cycle
    (F.trouble_compact _ _ rp) ?_
  rintro H co j ⟨p,u⟩ h
  have one := singleton_cone rp good inside cycle (h _ u).2
  have wrap : rep (xyz p)=p := by
    apply Prod.ext
    · rfl
    · exact Prod.ext rfl (h _ u).1.2.symm
  exact (solves F.complete (closed_convex _ _) m (by decide : 2≤2) l inside cycle).smaller
    H _ (fun q w => (one_point geom pick sub co j h w u).trans wrap.symm) one

end World

end Flow
end Erdos188

-- FlowRefine.lean
namespace Erdos188
namespace Flow
open Chain Carrier Bridge Charge Incidence GridGeometry East TagGrid Obstacle
open Mixed Mixed.Coordinates Mixed.Link



variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

variable {V A : Type} {Q : List A → Prop}
variable {D W B : P3 R → Prop} {x y z : P3 R} {r d : R} {s t : List (P3 R)}
  {k : Nat} {c u v : Chain (P3 R)}
variable {C O : Pt R → Prop} {a : Root R} {cat : Catalog A R}

variable {F : World A R} {i j : Nat}

open Local (Ball)

theorem SameMod.add {l m n t : Chain A} (h : SameMod Q l m) (k : SameMod Q n t) :
    SameMod Q ((Chain.sum (l) (n))) ((Chain.sum (m) (t))) := by
  apply Bounds.eq (Bounds.add h k)
  intro f
  simp only [eval,Bool.xor_assoc]
  rw [Bool.xor_left_comm (eval f m)]

namespace World

theorem Good.step (h : F.Good D W s) :
    All (F.Good D W) (sd mean 2 (gen s)) ∧
    SameMod (Local.Filled F.cat D) (F.cost s) (lin F.cost (sd mean 2 (gen s))) := by
  obtain ⟨p,q,rfl,z,d,op,B,v,a,b,g⟩ := h
  have n : B (mean [p,q]) := v.mean_in (by simp [InList,a,b]) (by simp)
  have t : Tri (Local.Filled F.cat D) F.E p (mean [p,q]) q :=
    F.clear_tri d op ((g _ a).2.2.2 _ (F.live _)) ((g _ n).2.2.2 _ (F.live _))
      ((g _ b).2.2.2 _ (F.live _))
  simp only [sd,lin,sdOne,cone,faces,point_fixed]
  constructor
  · simp only [All]
    exact ⟨⟨⟨_,_,rfl,z,d,op,B,v,n,b,g⟩,trivial⟩,
      ⟨⟨⟨_,_,rfl,z,d,op,B,v,n,a,g⟩,trivial⟩,trivial⟩⟩
  · apply Bounds.eq t
    intro f
    simp [eval,cost,F.E_symm (mean [p,q]) p,Bool.xor_comm]

theorem refine_step (h : All (F.Good D W) c) :
    All (F.Good D W) (sd mean 2 c) ∧
    SameMod (Local.Filled F.cat D) (lin F.cost c) (lin F.cost (sd mean 2 c)) := by
  induction c with
  | zero => exact ⟨trivial,SameMod.refl _⟩
  | gen s => exact Good.step h
  | sum a b l m =>
    obtain ⟨u,v⟩ := l h.1
    obtain ⟨w,g⟩ := m h.2
    exact ⟨⟨u,w⟩,v.add g⟩

theorem refine_edges (h : All (F.Good D W) c) (n : Nat) :
    All (F.Good D W) (refineN mean 2 n c) ∧
    SameMod (Local.Filled F.cat D) (lin F.cost c) (lin F.cost (refineN mean 2 n c)) := by
  induction n with
  | zero => exact ⟨h,SameMod.refl _⟩
  | succ n ih =>
    obtain ⟨u,v⟩ := refine_step ih.1
    exact ⟨u,ih.2.trans v⟩

end World

end Flow
end Erdos188

-- FlowUniform.lean
namespace Erdos188
namespace Flow
open Chain Carrier Bridge Charge Incidence GridGeometry East TagGrid Obstacle
open Mixed Mixed.Coordinates Mixed.Link



variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

variable {V A : Type} {Q : List A → Prop}
variable {D W B : P3 R → Prop} {x y z : P3 R} {r d : R} {s t : List (P3 R)}
  {k : Nat} {c u v : Chain (P3 R)}
variable {C O : Pt R → Prop} {a : Root R} {cat : Catalog A R}

variable {F : World A R} {i j : Nat}

open Local (Ball)

namespace World

def Eligible (F : World A R) (D : P3 R → Prop) (r : R) (p : P3 R) :=
  (∀ q, Ball p (100*r) q → D q) ∧ F.Success D (Ball p (100*r))

theorem uniform {S : State R → Prop} (co : CompactSet S) (o : Open3 D)
    (sub : ∀ p, S p → D (xyz p)) (ok : ∀ p, S p → ¬ F.Bad D (xyz p)) :
    ∃ r, 0<r ∧ ∀ p, S p → F.Eligible D r (xyz p) := by
  apply Classical.byContradiction
  intro no
  let a := basicScale F.complete
  have test (i : Nat) : ∃ p, S p ∧ ¬ F.Eligible D (a.val i) (xyz p) := by
    apply Classical.byContradiction
    intro none
    exact no ⟨_,a.pos i,fun p m => Classical.byContradiction (fun g => none ⟨p,m,g⟩)⟩
  let f := fun i => Classical.choose (test i)
  have bad (i : Nat) : S (f i) ∧ ¬ F.Eligible D (a.val i) (xyz (f i)) :=
    Classical.choose_spec (test i)
  obtain ⟨σ,h,p,m,l⟩ := co f (fun i => (bad i).1)
  obtain ⟨U,op,mem,success⟩ := Classical.byContradiction (ok p m)
  obtain ⟨b,bp,cover⟩ := Open3.radius F.complete (o.both op) ⟨sub p m,mem⟩
  have zero_lt : sq (xyz p) (xyz p)<b/5 := self_ball _ (by grind)
  obtain ⟨i,s,t⟩ := (((sq_limit (xyz_lim l) (Lim3.const _)).below (b/5) zero_lt).both
    ((a.null.subseq h).below (b/500) (by grind))).pick
  have land : ∀ q, Ball (xyz (f (σ i))) (100*a.val (σ i)) q → D q ∧ U q := by
    intro q u
    have w : Ball (xyz p) (5*(b/5)) q :=
      Local.widen (by grind : 0<b/5) s q (Local.narrow (by grind) q u)
    exact cover _ (Local.narrow (by grind) q w)
  exact (bad (σ i)).2 ⟨fun q g => (land q g).1,success.smaller (fun q g => (land q g).2)⟩

theorem away {H : State R → Prop} (o : Open3 D) (dp : 0<d)
    (sub : ∀ y, ClosedBall x d y → D y)
    (op : StateOpen H) (nb : ∀ p, F.Trouble D x d p → H p) :
    ∃ r, 0<r ∧ ∀ s, Safe (ClosedBall x d) H 3 s → InList (F.Eligible D r) s := by
  let S := fun p => Flat (ClosedBall x d) p ∧ ¬H p
  have co : CompactSet S := by
    apply (compact_ball F.complete x dp).subset _ (fun _ h => h.1)
    intro f p l h
    refine ⟨closed_flat _ _ f p l (fun i => (h i).1),?_⟩
    intro m
    obtain ⟨i,e⟩ := (op p m f l).pick
    exact (h i).2 e
  obtain ⟨r,rp,u⟩ := uniform (F:=F) co o (fun _ h => sub _ h.1.1)
    (fun _ h b => h.2 (nb _ ⟨h.1,b⟩))
  refine ⟨r,rp,?_⟩
  rintro s ⟨_,m,B,_,_,j,a⟩ p t
  exact u (rep p) ⟨⟨m _ t,rfl⟩,a _ (j _ t)⟩

def Small (F : World A R) (D : P3 R → Prop) (r : R) (s : List (P3 R)) :=
  s.length=3 ∧ InList (F.Eligible D r) s ∧ Local.Near r s

theorem small_cells (o : Open3 D) (dp : 0<d) (sub : ∀ y, ClosedBall x d y → D y)
    (sol : Solution (ClosedBall x d) 2 c (F.Trouble D x d)) :
    ∃ r, 0<r ∧ Fills mean 2 c (F.Small D r) := by
  obtain ⟨n,u,s,bd⟩ := sol
  obtain ⟨H,op,nb,k⟩ := safe_thick s
  obtain ⟨r,rp,away'⟩ := away o dp sub op nb
  have l : Layer 3 u := s.imp (fun _ h => h.1)
  have ex : ∃ a : R, 0<a ∧ a≤1 ∧ a≤r := by
    rcases (show (1:R)≤r ∨ r≤1 from Std.le_total) with e|e
    · exact ⟨1,by grind,by grind,e⟩
    · exact ⟨r,rp,e,by grind⟩
  obtain ⟨a,ap,an,ar⟩ := ex
  obtain ⟨m,w⟩ := (shrinks F.complete l (by decide) ap).some
  have k' := safe_refined (closed_convex _ _) u k m
  refine ⟨r,rp,n+m,refineN mean 3 m u,?_,?_⟩
  · apply (All.both k' w).imp
    rintro s ⟨e,h⟩
    refine ⟨e.1,away' s e,?_⟩
    intro x i y j
    have := Shrink.edge_square h i j
    have := Erdos188.OrderFacts.rule_mul_nonneg (show 0≤a by grind) (show 0≤1-a by grind)
    grind
  · rw [refine_plus]
    exact (bd_refine mean 2 m u).trans (bd.refine_map mean 2 m)

end World

end Flow
end Erdos188

-- FlowTransport.lean
namespace Erdos188
namespace Flow
open Chain Carrier Bridge Charge Incidence GridGeometry East TagGrid Obstacle
open Mixed Mixed.Coordinates Mixed.Link



variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

variable {V A : Type} {Q : List A → Prop}
variable {D W B : P3 R → Prop} {x y z : P3 R} {r d : R} {s t : List (P3 R)}
  {k : Nat} {c u v : Chain (P3 R)}
variable {C O : Pt R → Prop} {a : Root R} {cat : Catalog A R}

variable {F : World A R} {i j : Nat}

open Local (Ball)

/-- The alternate paths use exactly the same off-contact
replacement vertex wherever a face is repeated. Ordered pairs that
already carry a label star are fixed, including on the subdivided rim. -/
structure Matrix (F : World A R) (D : P3 R → Prop) (r : R) where
  vertex : P3 R → P3 R
  path : P3 R → P3 R → Chain (P3 R)
  direct : ∀ p q, F.Trace D D p q → path p q = gen [p,q]
  ok : ∀ p q, F.Eligible D r p → sq p q<r →
    All (F.Good D (Ball p (5*r))) (path p q) ∧
    (Chain.Same (bd (path p q)) (Ends (vertex p) (vertex q)))

namespace World

theorem project_clear (F : World A R) (rp : 0<r) :
    ∃ h : P3 R → P3 R, ∀ x,
      Ball x r (h x) ∧ F.clear (h x) ∧ (F.clear x → h x = x) := by
  have k (x : P3 R) : ∃ y, Ball x r y ∧ F.clear y ∧ (F.clear x → y=x) := by
    by_cases m : F.clear x
    · exact ⟨x,self_ball _ rp,m,fun _ => rfl⟩
    · obtain ⟨y,a,b⟩ := F.in_ball x rp
      exact ⟨y,a,b,fun u => (m u).elim⟩
  exact ⟨_,fun x => Classical.choose_spec (k x)⟩

theorem matrix (F : World A R) (D : P3 R → Prop) (rp : 0<r) :
    Nonempty (Matrix F D r) := by
  obtain ⟨h,l⟩ := F.project_clear rp
  have k (p q : P3 R) : ∃ c,
      (F.Trace D D p q → c=gen [p,q]) ∧
      (F.Eligible D r p → sq p q<r →
        All (F.Good D (Ball p (5*r))) c ∧ (Chain.Same (bd c) (Ends (h p) (h q)))) := by
    by_cases m : F.Trace D D p q
    · refine ⟨gen [p,q],fun _ => rfl,?_⟩
      intro _ e
      have small : Ball p (5*r) q := by
        unfold Ball
        rw [sq_symm]
        grind
      have mk := m.in_region (ball_convex p (5*r)) (self_ball _ (by grind)) small
      refine ⟨⟨p,q,rfl,mk⟩,?_⟩
      have db := (Ambient.direct m).2
      obtain ⟨_,_,_,_,_,a,b,g⟩ := m
      rw [(l p).2.2 (g _ a).2.2.1,(l q).2.2 (g _ b).2.2.1]
      exact db
    · by_cases u : F.Eligible D r p ∧ sq p q < r
      · have hp : Ball p (5*r) (h p) := Local.narrow (by grind) _ (l p).1
        have hq : Ball p (5*r) (h q) :=
          Local.widen rp ((sq_symm q p) ▸ u.2 : sq q p<r) _ (l q).1
        obtain ⟨c,a,b⟩ := F.route (ball_open _ _) (ball_convex _ _) hp hq
          (l p).2.1 (l q).2.1
        have sub : ∀ t, Ball p (5*r) t → D t :=
          fun t i => u.1.1 t (Local.narrow (by grind) _ i)
        exact ⟨c,fun w => (m w).elim,fun _ _ =>
          ⟨a.imp (fun _ j => j.widen sub (fun _ g => g)),b⟩⟩
      · exact ⟨zero,fun w => (m w).elim,fun a b => (u ⟨a,b⟩).elim⟩
  let P := fun p q => Classical.choose (k p q)
  exact ⟨h,P,fun p q => (Classical.choose_spec (k p q)).1,
    fun p q => (Classical.choose_spec (k p q)).2⟩

end World


namespace Matrix

variable (M : Matrix F D r)

noncomputable def weight : List (P3 R) → Chain A
  | [p,q] => lin F.cost (M.path p q)
  | _ => zero

theorem direct_eq (g : F.Good D D s) : (Chain.Same (M.weight s) (F.cost s)) := by
  obtain ⟨p,q,rfl,b⟩ := g
  simp only [weight,M.direct _ _ b,lin]
  exact .refl _

theorem face (rp : 0<r) (small : F.Small D r s) :
    Bounds (Local.Filled F.cat D) (lin M.weight (faces s)) := by
  obtain ⟨l,v,t⟩ := small
  obtain ⟨p,q,w,rfl⟩ : ∃ p q w, s=[p,q,w] := by
    match s with
    | [p,q,w] => exact ⟨p,q,w,rfl⟩
    | [] | [_] | [_,_] | _::_::_::_::_ => simp at l
  have a := v p (by simp)
  have b := v q (by simp)
  have h := M.ok p q a (t p (by simp) q (by simp))
  have g := M.ok p w a (t p (by simp) w (by simp))
  have d := M.ok q w b (t q (by simp) w (by simp))
  have span : ∀ z, Ball q (5*r) z → Ball p (100*r) z := by
    intro z m
    have hqp := t q (by simp) p (by simp)
    have k := Local.widen (by grind : 0<5*r) (show sq q p <5*r by grind) z m
    exact Local.narrow (by grind) z k
  have inc : ∀ z, Ball p (5*r) z → Ball p (100*r) z := Local.narrow (by grind)
  simp only [faces,cone,lin,weight]
  apply a.2 ((Chain.sum (M.path q w) (((Chain.sum (M.path p w) (((Chain.sum (M.path p q) (zero)))))))))
    ⟨d.1.imp (fun _ h => h.widen (fun _ e => e) span),
      g.1.imp (fun _ h => h.widen (fun _ e => e) inc),
      h.1.imp (fun _ h => h.widen (fun _ e => e) inc),trivial⟩
  apply (d.2.add (g.2.add (h.2.add (Same.refl zero)))).trans
  intro f
  simp only [Ends,eval,Bool.xor_false]
  exact (show ∀ a b c : Bool, ((b^^c)^^((a^^c)^^(a^^b)))=false from by decide) _ _ _

end Matrix

namespace World

theorem transport (good : All (F.Good D D) c) (rp : 0<r)
    (sol : Fills mean 2 c (F.Small D r)) :
    Bounds (Local.Filled F.cat D) (lin F.cost c) := by
  obtain ⟨M⟩ := F.matrix D rp
  obtain ⟨n,u,k,b⟩ := sol
  obtain ⟨m,h⟩ := refine_edges good n
  have w := Carrier.glue M.weight (k.imp (fun _ e => M.face rp e)) b
  exact h.symm.bounds (w.eq (lin_congr (m.imp (fun _ e => M.direct_eq e))))

theorem disks (geom : Arc.Geometric F.C) (picker : Picker F.C F.root) : F.AllDisks := by
  intro x r rp c good cycle
  obtain ⟨d,dp,dr,k⟩ := inner_radius rp good
  have sub : ∀ y, ClosedBall x d y → Ball x r y := fun _ m => Std.lt_of_le_of_lt m dr
  have a := avoid_trouble geom picker dp sub good k cycle
  obtain ⟨t,tp,n⟩ := small_cells (ball_open x r) dp sub a
  exact transport good tp n

end World

end Flow
end Erdos188

-- ArcPick.lean
namespace Erdos188.Arc
open Mixed Mixed.Coordinates Mixed.Secants Mixed.Pivot Mixed.Fibers
open East UnitPairSigns

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {C O : Pt R → Prop} {K H U B : State R → Prop}
variable {p q z x y : State R} {P Q : Nat → State R} {i j k m : Nat}
variable {e a b v w : Pt R} {s t r d : R}
open Obstacle GridGeometry
namespace Pick

/-- A compact connected patch containing two distinct parameters. -/
structure Continuum (K : State R → Prop) : Prop where
  compact : CompactSet K
  joined : Joined K
  pair : ∃ p q, K p ∧ K q ∧ p ≠ q

def image (s : Root R) (H : State R → Prop) (z : State R) :=
  ∃p,H p ∧ z = East.encode s (xyz p)

theorem Continuum.lift (d : Continuum H) (s : Root R) (real : ∀p,H p → p.2.2=0) :
    Continuum (image s H) := by
  let F p := East.encode s (xyz p)
  have pre : ∀ U, StateOpen U → StateOpen (fun x => U (F x)) :=
    fun U o p h seq l => o (F p) h _ ((xyz_lim l).encode_lim s)
  have got : ∀ p,H p → image s H (F p) := fun p m => ⟨p,m,rfl⟩
  constructor
  · intro P mp
    let Q i := Classical.choose (mp i)
    have spec (i) : H (Q i) ∧ P i=F (Q i) := Classical.choose_spec (mp i)
    obtain ⟨σ,n,p,m,l⟩ := d.compact Q (fun i => (spec i).1)
    refine ⟨σ,n,F p,got p m,?_⟩
    rw [show (fun i => P (σ i))=(fun i => F (Q (σ i))) from funext (fun i => (spec (σ i)).2)]
    exact (xyz_lim l).encode_lim s
  · rintro U V op oq all dis x y ⟨p,mp,rfl⟩ ⟨q,mq,rfl⟩ a b
    exact d.joined _ _ (pre _ op) (pre _ oq) (fun p m => all _ (got _ m))
      (fun p m => dis _ (got _ m)) p q mp mq a b
  · obtain ⟨p,q,mp,mq,n⟩ := d.pair
    refine ⟨F p,F q,got _ mp,got _ mq,?_⟩
    intro e
    have u : xyz p=xyz q := (East.project_encode s _).symm.trans
      ((congrArg East.project e).trans (East.project_encode s _))
    have a := real _ mp
    have b := real _ mq
    unfold xyz at u
    apply n
    exact Prod.ext (Prod.ext (by grind) (by grind)) (Prod.ext (by grind) (by grind))

theorem Continuum.local (d : Continuum K) (complete : Complete R) (o : StateOpen U)
    (a : K p) (b : U p) :
    ∃ H, Continuum H ∧ ∀ z, H z → K z ∧ U z := by
  obtain ⟨x,y,m,n,h⟩ := d.pair
  have z : ∃q,K q ∧ p ≠ q := by
    by_cases t : p=x
    · exact ⟨y,n,t.symm ▸ h⟩
    · exact ⟨x,m,t⟩
  obtain ⟨q,t,u⟩ := z
  obtain ⟨S,c,j,w,v,r,f,g⟩ := bump complete d.compact d.joined o a t b u
  exact ⟨S,⟨c,j,r,p,f,v,g⟩,w⟩

theorem Continuum.uniform (d : Continuum K) (complete : Complete R) (cc : PointClosed C) (m : Nat) :
    ∃ H, Continuum H ∧ (∀ x,H x → K x) ∧
      ∀ x y, H x → H y → ∀ k<m, C (markAt x k) → C (markAt y k) := by
  induction m with
  | zero => exact ⟨K,d,fun _ a => a,fun _ _ _ _ _ bad => (Nat.not_lt_zero _ bad).elim⟩
  | succ m ih =>
    obtain ⟨S,b,h,u⟩ := ih
    by_cases present : ∀ p,S p → C (markAt p m)
    · refine ⟨S,b,h,?_⟩
      intro x y a e k g t
      by_cases eq : k=m
      · exact eq.symm ▸ present _ e
      exact u x y a e k (by omega) t
    have empty : ∃ p,S p ∧ ¬C (markAt p m) := by
      apply Classical.byContradiction
      intro no
      exact present (fun p mp => Classical.byContradiction (fun nc => no ⟨p,mp,nc⟩))
    have closed : ClosedSet (fun z => C (markAt z m)) :=
      fun _ _ l a => cc _ _ (focus_lim l m).x (focus_lim l m).y a
    obtain ⟨p,mp,n⟩ := empty
    obtain ⟨T,d,w⟩ := b.local complete (complement_open closed) mp n
    refine ⟨T,d,fun z a => h _ (w z a).1,?_⟩
    intro x y a e k g t
    by_cases eq : k=m
    · exact ((w x a).2 (eq ▸ t)).elim
    exact u _ _ (w _ a).1 (w _ e).1 k (by omega) t

end Pick

/-- Pass from an arbitrary nontrivial connected component of the bad locus
to a compact connected subpiece with one fixed nine-bit incidence word. -/
theorem pick_piece (complete : Complete R) (cc : PointClosed C) (s : Root R)
    (co : CompactSet H) (j : Joined H) (real : ∀p,H p→p.2.2=0)
    (nontrivial : ∃p q,H p∧H q∧p≠q)
    (neighbors : ∀p,H p→∀i<8,Held C (East.encode s (xyz p)) i→
      ∃k<8, Next i k∧Held C (East.encode s (xyz p)) k) :
    ∃ K, Piece C K ∧ ∀P,K P→∃p,H p∧P=East.encode s (xyz p) := by
  have d : Pick.Continuum H := ⟨co,j,nontrivial⟩
  obtain ⟨K,h,sub,u⟩ := (d.lift s real).uniform complete cc 9
  refine ⟨K,⟨h.compact,h.joined,h.pair,?_,?_,?_,?_⟩,sub⟩
  · intro x a
    obtain ⟨p,_,rfl⟩ := sub _ a
    exact (East.unit s _).2
  · intro x a
    obtain ⟨p,_,rfl⟩ := sub _ a
    exact (East.unit s _).1
  · exact fun x y a b k t => u x y a b k (by omega)
  · intro x a
    obtain ⟨p,m,rfl⟩ := sub _ a
    exact neighbors p m


end Erdos188.Arc

-- ArcIntervals.lean
/-! Empty sets of lower and upper cutoffs receive finite sentinels
enclosing every one of the nine possible physical thresholds. -/
namespace Erdos188
namespace Arc
open Mixed Mixed.Coordinates
variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

theorem rank_bound (f : Nat → R) (n : Nat) : ∃ d : R, 0<d ∧
    ∀ i ≤ n, -d ≤ f i ∧ f i ≤ d := by
  have one (a : R) : ∃ d : R, 0 < d ∧ -d ≤ a ∧ a ≤ d := by
    by_cases h : 0 ≤ a
    · exact ⟨a+1,by grind⟩
    · exact ⟨1-a,by grind⟩
  induction n with
  | zero =>
    obtain ⟨d,p,m⟩ := one (f 0)
    exact ⟨d,p,fun i h => Nat.eq_zero_of_le_zero h ▸ m⟩
  | succ n ih =>
    obtain ⟨d,p,m⟩ := ih
    obtain ⟨e,q,h⟩ := one (f (n+1))
    refine ⟨d+e,by grind,?_⟩
    intro i k
    rcases Nat.lt_or_eq_of_le k with l|l
    · have := m i (Nat.le_of_lt_succ l)
      grind
    · rw [l];grind

omit [Field R] [IsStrictOrderedRing R] in
theorem cap_exists (f : Nat → R) (P : Nat → Prop) (a : R) (n : Nat) :
    ∃ b, (∀ i ≤ n, P i → f i ≤ b) ∧ (b=a ∨ ∃ i≤n, P i ∧ b=f i) := by
  classical
  induction n with
  | zero =>
    by_cases h : P 0
    · exact ⟨f 0,fun i z _ => by rw [Nat.eq_zero_of_le_zero z],.inr ⟨0,by decide,h,rfl⟩⟩
    · exact ⟨a,fun i z p => (h (Nat.eq_zero_of_le_zero z ▸ p)).elim,.inl rfl⟩
  | succ n ih =>
    obtain ⟨b,ub,k⟩ := ih
    by_cases t : P (n+1) ∧ b≤f (n+1)
    · refine ⟨f (n+1),?_,.inr ⟨n+1,Nat.le_refl _,t.1,rfl⟩⟩
      intro i z p
      rcases Nat.lt_or_eq_of_le z with l|l
      · exact Std.le_trans (ub _ (Nat.le_of_lt_succ l) p) t.2
      · rw [l]
    · refine ⟨b,?_,?_⟩
      · intro i z p
        rcases Nat.lt_or_eq_of_le z with l|l
        · exact ub _ (Nat.le_of_lt_succ l) p
        · subst i
          exact (show f (n+1) ≤ b ∨ b ≤ f (n+1) from Std.le_total).resolve_right (fun h => t ⟨p,h⟩)
      · exact k.imp_right (fun ⟨i,z,w,e⟩ => ⟨i,Nat.le_succ_of_le z,w,e⟩)

theorem endpoints (f : Nat → R) (lower upper : Nat → Nat → Prop) :
    ∃ lo hi : Nat → R, ∀ i j, lo i ≤ hi j ↔ Ordered lower upper f i j := by
  obtain ⟨d,p,h⟩ := rank_bound f 8
  let l i := cap_exists f (lower i) (-d) 8
  let u j := cap_exists (fun i => -(f i)) (upper j) (-d) 8
  let lo := fun i => Classical.choose (l i)
  let hi := fun j => -Classical.choose (u j)
  refine ⟨lo,hi,?_⟩
  intro i j
  obtain ⟨L,lc⟩ := Classical.choose_spec (l i)
  obtain ⟨U,uc⟩ := Classical.choose_spec (u j)
  unfold lo hi
  constructor
  · intro m a e y b z t
    have s := L a e y
    have k : -f b ≤ Classical.choose (u j) := U b z t
    grind
  · intro m
    rcases lc with l|⟨a,e,k,s⟩
    · rcases uc with z|⟨b,g,r,v⟩
      · grind
      · have := h b g;grind
    · rcases uc with z|⟨b,g,r,v⟩
      · have := h a e; grind
      · have := m _ e k _ g r
        grind

variable {C : Pt R → Prop} {P : State R}

theorem plan_exists (a : RayPlan C P) : Nonempty (Plan C P) := by
  obtain ⟨lo,hi,k⟩ := endpoints a.rank a.lower a.upper
  refine ⟨⟨a.U,a.opened,a.here,a.pivot,a.side,lo,hi,a.stable,?_,?_,?_⟩⟩
  · intro p i j u v e f
    exact ⟨(k i j).mpr (a.linked p i j u v e f),(k j i).mpr (a.linked p j i v u f e)⟩
  · intro p q i j u v e f z y
    exact (a.split p q i j u v e f z).elim (fun n => n ((k i j).mp y.1))
      (fun n => n ((k j i).mp y.2))
  · intro p q i j u v m n z e f
    exact ⟨(k i j).mpr (a.skip p q i j u v m n z e f),
      (k j i).mpr (a.skip q p j i v u n m z.symm f e)⟩

theorem RayGeometry.geometric (h : RayGeometry C) : Geometric C := by
  intro K m
  obtain ⟨p,hp,⟨a⟩⟩ := h K m
  exact ⟨p,hp,plan_exists a⟩

end Arc
end Erdos188

-- FlowClosure.lean
namespace Erdos188
namespace Flow
open Chain Carrier Bridge Charge Incidence GridGeometry East TagGrid Obstacle
open Mixed Mixed.Coordinates Mixed.Link



variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

variable {V A : Type} {Q : List A → Prop}
variable {D W B : P3 R → Prop} {x y z : P3 R} {r d : R} {s t : List (P3 R)}
  {k : Nat} {c u v : Chain (P3 R)}
variable {C O : Pt R → Prop} {a : Root R} {cat : Catalog A R}

variable {F : World A R} {i j : Nat}

open Local (Ball)

noncomputable def real_world (complete : Complete R) (cl : PointClosed C)
    (env : UnitEnvelope C O) (s : Root R) : World (Tags.Label R) R :=
  ⟨complete,C,O,cl,env,s,Tags.actualTags complete env s,
    (Tags.family complete env).actual s complete,
    (Tags.family complete env).stable s complete cl env⟩

theorem all_disks (complete : Complete R) (cl : PointClosed C)
    (env : UnitEnvelope C O) (s : Root R) (rays : Arc.RayGeometry C) :
    (real_world complete cl env s).AllDisks := by
  apply World.disks rays.geometric
  exact fun _ => Arc.pick_piece complete cl s

noncomputable def actual_paths (complete : Complete R) (cl : PointClosed C)
    (env : UnitEnvelope C O) (s : Root R) (rays : Arc.RayGeometry C) :
    Local.Paths (Tags.actualTags complete env s) :=
  (real_world complete cl env s).paths (all_disks complete cl env s rays)

end Flow
end Erdos188

namespace Erdos188.Perfect
open Mixed Mixed.Coordinates
variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R] {C O : Pt R → Prop}

theorem no_rays (complete : Complete R) (cl : PointClosed C) (env : UnitEnvelope C O)
    (inside : ∀ z,O z → C z) (geometry : Arc.RayGeometry C) : False := by
  obtain ⟨s⟩ := root_exists complete
  exact no_paths complete cl env inside s (Flow.actual_paths complete cl env s geometry)

/-- On a complete ordered field no closed envelope, dense set, and
unit-distance exclusions can simultaneously cover all eight point windows.
This is conditional only on the geometric data, not on any regularity
of a parametrization or auxiliary chain. -/
theorem no_envelope (complete : Complete R) (cl : PointClosed C) (env : UnitEnvelope C O)
    (inside : ∀ z,O z → C z) : False :=
  no_rays complete cl env inside (Arc.ray_geometry complete env cl inside)


end Erdos188.Perfect
