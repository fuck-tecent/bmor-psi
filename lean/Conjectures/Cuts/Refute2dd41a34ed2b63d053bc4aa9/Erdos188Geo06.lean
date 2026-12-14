import Conjectures.Cuts.Refute2dd41a34ed2b63d053bc4aa9.Erdos188Geo05

/-! Two mirrors at one retained mark, plus a contact away from
    any chosen mark. This is the complete small covering calculation
    behind §§8.2 and 8.4. -/
namespace Erdos188.Mixed.Mask


def Hits (j i : Nat) := i = j ∨ i = j+1

structure Pattern (T : List Nat) where
  a : Nat
  b : Nat
  c : Nat
  l : Nat
  h : Nat
  k : Nat
  ha : a ∈ T
  hb : b ∈ T
  hc : c ∈ T
  hl : l < 7
  hh : h < 8
  hk : k < 8
  holes : ∀ j < 8, j ≠ h → j ≠ k → ∃ i ∈ T, Hits j i
  tip : ∀ j < 8, j ≠ l → j ≠ l+1 → j ≠ h → Hits j a ∨ Hits j b ∨ Hits j c

theorem patterns (T : List Nat) (ht : T ∈ marks) : Nonempty (Pattern T) := by
  simp only [marks,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨⟨0,2,5,6,3,6,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
    all_goals first | decide | (intro j; simp [Hits]; omega)
  · refine ⟨⟨3,5,8,0,6,1,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
    all_goals first | decide | (intro j; simp [Hits]; omega)
  · refine ⟨⟨3,6,8,0,4,1,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
    all_goals first | decide | (intro j; simp [Hits]; omega)
  · refine ⟨⟨1,3,6,6,4,7,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
    all_goals first | decide | (intro j; simp [Hits]; omega)
  · refine ⟨⟨1,4,6,6,2,7,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
    all_goals first | decide | (intro j; simp [Hits]; omega)
  · refine ⟨⟨1,4,7,5,2,5,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
    all_goals first | decide | (intro j; simp [Hits]; omega)
  · refine ⟨⟨2,4,7,0,5,0,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
    all_goals first | decide | (intro j; simp [Hits]; omega)
  · refine ⟨⟨2,5,7,0,3,0,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
    all_goals first | decide | (intro j; simp [Hits]; omega)

theorem Screen.pick {A : Nat → Prop} (s : Screen A) {l h k : Nat} (hl : l < 7)
    (hh : h < 8) (hk : k < 8) :
    ∃ j < 8, j ≠ l ∧ j ≠ l+1 ∧ j ≠ h ∧ j ≠ k ∧ A j := by
  let repl := fun i : Nat => if i=l ∨ i=l+1 then (if l=0 then 7 else 0) else i
  have diff i (hi : i < 8) : repl i < 8 ∧ l ≠ repl i ∧ l+1 ≠ repl i := by
    unfold repl; split <;> first | omega | (split <;> omega)
  obtain ⟨a,b,c⟩ := diff h hh
  obtain ⟨x,y,z⟩ := diff k hk
  obtain ⟨j,q,e,f,g,u,w⟩ := s _ hl _ a _ x b y c z
  refine ⟨j,q,e,f,?_,?_,w⟩
  · intro eq; subst h; exact g (by simp [repl,e,f])
  · intro eq; subst k; exact u (by simp [repl,e,f])

variable {T : List Nat} {A : Bool → Nat → Prop}

def Incident (A : Bool → Nat → Prop) (e : Bool) (j i : Nat) := j < 8 ∧ A e j ∧ Hits j i

theorem Pattern.away (t : Pattern T) (s : Screen (A true)) (i : Nat) (hi : i < 9) :
    ∃ k ∈ T, k ≠ i ∧ ∃ j, Incident A true j k := by
  let l := if i=0 then 0 else if i=8 then 6 else i-1
  have a : l < 7 := by dsimp [l]; split <;> first | omega | (split <;> omega)
  obtain ⟨j,b,c,d,e,f,z⟩ := s.pick a t.hh t.hk
  obtain ⟨k,h,r⟩ := t.holes _ b e f
  refine ⟨k,h,?_,j,b,z,r⟩
  unfold Hits at r
  unfold l at c d
  by_cases a : i = 0 <;> by_cases b' : i = 8 <;> simp [a,b'] at c d <;> omega

def Core (t : Pattern T) (i : Nat) := i=t.a ∨ i=t.b ∨ i=t.c

theorem Pattern.two (t : Pattern T) (e : Bool) (s : Screen (A e)) :
    ∃ j k, j ≠ k ∧ (∃ i, Core t i ∧ Incident A e j i) ∧
      (∃ i, Core t i ∧ Incident A e k i) := by
  have core j (h : j < 8) (b : j ≠ t.l) (c : j ≠ t.l+1) (d : j ≠ t.h) (a : A e j) :
      ∃ i, Core t i ∧ Incident A e j i := by
    rcases t.tip j h b c d with g|g|g
    · exact ⟨_,.inl rfl,h,a,g⟩
    · exact ⟨_,.inr (.inl rfl),h,a,g⟩
    · exact ⟨_,.inr (.inr rfl),h,a,g⟩
  obtain ⟨j,h,b,c,d,_,a⟩ := s.pick t.hl t.hh t.hh
  obtain ⟨k,q,r,u,v,z,w⟩ := s.pick t.hl t.hh h
  exact ⟨j,k,Ne.symm z,core j h b c d a,core k q r u v w⟩

theorem pigeon {a b c i j k l : Nat} (hi : i=a ∨ i=b ∨ i=c) (hj : j=a ∨ j=b ∨ j=c)
    (hk : k=a ∨ k=b ∨ k=c) (hl : l=a ∨ l=b ∨ l=c) :
    i=j ∨ i=k ∨ i=l ∨ j=k ∨ j=l ∨ k=l := by
  grind

theorem Pattern.double (t : Pattern T) (s : ∀ e, Screen (A e)) :
    ∃ i ∈ T, ∃ e f j k, Incident A e j i ∧ Incident A f k i ∧ (e ≠ f ∨ j ≠ k) := by
  obtain ⟨p,q,pq,⟨i,a,x⟩,⟨j,b,y⟩⟩ := t.two true (s true)
  obtain ⟨r,u,ru,⟨k,c,z⟩,⟨l,d,w⟩⟩ := t.two false (s false)
  have mem i (m : Core t i) : i ∈ T := by
    rcases m with rfl|rfl|rfl
    · exact t.ha
    · exact t.hb
    · exact t.hc
  rcases pigeon a b c d with e|e|e|e|e|e
  · subst j; exact ⟨_,mem _ a,true,true,p,q,x,y,.inr pq⟩
  · subst k; exact ⟨_,mem _ a,true,false,p,r,x,z,.inl (by decide)⟩
  · subst l; exact ⟨_,mem _ a,true,false,p,u,x,w,.inl (by decide)⟩
  · subst k; exact ⟨_,mem _ b,true,false,q,r,y,z,.inl (by decide)⟩
  · subst l; exact ⟨_,mem _ b,true,false,q,u,y,w,.inl (by decide)⟩
  · subst l; exact ⟨_,mem _ c,false,false,r,u,z,w,.inr ru⟩



end Erdos188.Mixed.Mask

/-! Geometric input to the mixed support theorem. Two different
    circle constraints force an entire connected projection to be
    constant, even if the radii are unequal. -/
namespace Erdos188.Mixed.Secants
open Coordinates Pivot Link


variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {p q : State R} {S : State R → Prop} {T : List Nat}
variable {C O : Pt R → Prop} {a b x y : Pt R} {u v r : R} {i j k : Nat} {e : Bool}

theorem chord_cross (ne : x ≠ y) (hx : sqd x a = u ∧ sqd x b = v)
    (hy : sqd y a = u ∧ sqd y b = v) :
    (a.1-b.1)*(x.2+y.2-2*a.2) - (a.2-b.2)*(x.1+y.1-2*a.1) = 0 := by
  have h₁ : (a.1-b.1)*(x.1-y.1)+(a.2-b.2)*(x.2-y.2)=0 := by
    unfold sqd at *; grind
  have h₂ : (x.1+y.1-2*a.1)*(x.1-y.1)+(x.2+y.2-2*a.2)*(x.2-y.2)=0 := by
    unfold sqd at *; grind
  exact (Erdos188.OrderFacts.rule_of_mul_eq_zero (dep_det _ _ _ _ _ _ h₁ h₂)).resolve_right (sqd_nonzero ne)

theorem two_radii (a b : Pt R) (ne : a ≠ b) (x y z : Pt R) (xy : x ≠ y)
    (hx : sqd x a = u ∧ sqd x b = v) (hy : sqd y a = u ∧ sqd y b = v)
    (hz : sqd z a = u ∧ sqd z b = v) : z = x ∨ z = y := by
  by_cases zx : z=x
  · exact .inl zx
  · right
    apply Classical.byContradiction
    intro zy
    have d : (a.1-b.1)*(z.1-y.1)+(a.2-b.2)*(z.2-y.2)=0 := by
      unfold sqd at *; grind
    have e := chord_cross xy hx hy
    have f := chord_cross (Ne.symm zx) hx hz
    apply det_ne _ _ _ _ (sqd_nonzero ne) (sqd_nonzero zy) d
    grind

def Fixed (S : State R → Prop) (p : State R) (j : Nat) :=
  ∀ q, S q → markAt q j = markAt p j

theorem two_centers (h : UnitArm C p T S) (ne : a ≠ b)
    (ca : ∀ q, S q → sqd (markAt q j) a = u)
    (cb : ∀ q, S q → sqd (markAt q j) b = v) : Fixed S p j := by
  intro q m
  apply Classical.byContradiction
  intro diff
  let U := fun z => sqd (markAt z j) (markAt p j) ≠ 0
  let V := fun z => sqd (markAt z j) (markAt q j) ≠ 0
  have left : StateOpen U := fun _ g _ l => (moving_distance j (markAt p j) l).avoid g
  have right : StateOpen V := fun _ g _ l => (moving_distance j (markAt q j) l).avoid g
  have cover (z) (_ : S z) : U z ∨ V z := by
    by_cases e : markAt z j = markAt p j
    · right; unfold V; rw [e]; exact sqd_nonzero (Ne.symm diff)
    · exact .inl (sqd_nonzero e)
  have sep (z) (k : S z) (x : U z) (y : V z) : False := by
    rcases two_radii _ _ ne _ _ _ diff
        ⟨ca _ m,cb _ m⟩ ⟨ca _ h.through,cb _ h.through⟩ ⟨ca _ k,cb _ k⟩ with e|e
    · apply y; rw [e]; dsimp [sqd]; grind
    · apply x; rw [e]; dsimp [sqd]; grind
  exact h.connected U V left right cover sep q p m h.through
    (sqd_nonzero diff) (sqd_nonzero (Ne.symm diff))

theorem cast_offset (ne : i ≠ j) : (i:R)-(j:R) ≠ 0 := by
  rcases Nat.lt_or_gt_of_ne ne with l|l
  · have := Erdos188.OrderFacts.rule_natCast_lt_natCast_of_lt (R:=R) _ _ l
    grind
  · have := Erdos188.OrderFacts.rule_natCast_lt_natCast_of_lt (R:=R) _ _ l
    grind

theorem determined (ne : i ≠ j) (hi : markAt q i = markAt p i)
    (hj : markAt q j = markAt p j) : q=p := by
  have one (x y u v : R) (a : x+(i:R)*u = y+(i:R)*v) (b : x+(j:R)*u = y+(j:R)*v) :
      x=y ∧ u=v := by
    have e : ((i:R)-(j:R))*(u-v)=0 := by grind
    have same := (Erdos188.OrderFacts.rule_of_mul_eq_zero e).resolve_left (cast_offset ne)
    grind
  have x := one q.1.1 p.1.1 q.2.1 p.2.1 (congrArg Prod.fst hi) (congrArg Prod.fst hj)
  have y := one q.1.2 p.1.2 q.2.2 p.2.2 (congrArg Prod.snd hi) (congrArg Prod.snd hj)
  exact Prod.ext (Prod.ext x.1 y.1) (Prod.ext x.2 y.2)

theorem single_fixed (h : UnitArm C p T S) (ne : i ≠ j)
    (fi : Fixed S p i) (fj : Fixed S p j) : False := by
  obtain ⟨q,m,n⟩ := h.nontrivial
  exact n (determined ne (fi _ m) (fj _ m))

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem mark_distance (p : State R) (unit : norm2 p.2 = 1) (i j : Nat) :
    sqd (markAt p i) (markAt p j) = ((i:R)-(j:R))^2 := by
  calc
    _ = ((i:R)-(j:R))^2*norm2 p.2 := by dsimp [sqd,markAt,window,norm2]; grind
    _ = _ := by rw [unit]; grind

def AllNine (C : Pt R → Prop) (p : State R) := ∀ i < 9, C (markAt p i)

theorem two_inner (h : T ∈ marks) :
    ∃ i ∈ T, ∃ j ∈ T, i ≠ j ∧ 0 < i ∧ i < 8 ∧ 0 < j ∧ j < 8 := by
  simp only [marks,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp

omit [IsStrictOrderedRing R] in
theorem from_arm (h : UnitArm C p T S) (m : j ∈ T) (n : C (site p j a))
    (no : ¬ Witness C p ⟨j,a⟩) :
    ∀ q, S q → sqd (markAt q j) (site p j a) = 1 := by
  intro q z
  have link : Linked (Carrier C T) p q :=
    ⟨S,h.connected,fun x w => ⟨h.unit _ w,h.kept _ w⟩,h.through,z⟩
  exact Classical.byContradiction fun e => no ⟨n,T,q,m,link,e⟩

theorem horizontal_sites (all : AllNine C p) (unit : norm2 p.2 = 1)
    (lo : 0 < j) (hi : j < 8) :
    C (site p j (horizontal R true)) ∧ C (site p j (horizontal R false)) ∧
    site p j (horizontal R true) ≠ site p j (horizontal R false) := by
  have right : site p j (horizontal R false) = markAt p (j+1) := by
    apply Prod.ext <;> dsimp [site,plus,markAt,window,spin,horizontal] <;>
      rw [Erdos188.OrderFacts.rule_natCast_succ] <;> grind
  have left : site p j (horizontal R true) = markAt p (j-1) := by
    cases j with
    | zero => omega
    | succ j =>
      apply Prod.ext <;> dsimp [site,plus,markAt,window,spin,horizontal] <;>
        rw [Erdos188.OrderFacts.rule_natCast_succ] <;> grind
  rw [left,right]
  refine ⟨all _ (by omega),all _ (by omega),?_⟩
  intro e
  have nz := cast_offset (R:=R) (i:=j-1) (j:=j+1) (by omega)
  have pos := Erdos188.OrderFacts.rule_sq_pos nz
  rw [←mark_distance p unit,e] at pos
  dsimp [sqd] at pos
  grind

theorem horizontal_witness (all : AllNine C p) (t : T ∈ marks) (h : UnitArm C p T S) :
    ∃ d ∈ axes R, Witness C p d := by
  apply Classical.byContradiction
  intro none
  have fixed (j) (m : j ∈ T) (lo : 0 < j) (hi : j < 8) : Fixed S p j := by
    have no (b) : ¬ Witness C p ⟨j,horizontal R b⟩ :=
      fun e => none ⟨_,axes_iff.mpr ⟨by change j<9; omega,b,rfl⟩,e⟩
    obtain ⟨a,b,e⟩ := horizontal_sites all (h.unit _ h.through) lo hi
    exact two_centers h e (from_arm h m a (no _)) (from_arm h m b (no _))
  obtain ⟨i,mi,j,mj,ne,l,r,u,v⟩ := two_inner t
  exact single_fixed h ne (fixed _ mi l r) (fixed _ mj u v)

def mirrorAt (p : State R) (r : R) (e : Bool) (j : Nat) :=
  site p j (normal r false e)

def Active (C : Pt R → Prop) (p : State R) (r : R) (e : Bool) (j : Nat) :=
  C (mirrorAt p r e j)

theorem mirror_incident (p : State R) (r : R) (e : Bool) (h : Mask.Hits j i) :
    ∃ b, mirrorAt p r e j = site p i (normal r b e) := by
  rcases h with h|h
  · subst i; exact ⟨false,rfl⟩
  · subst i
    refine ⟨true,?_⟩
    apply Prod.ext <;> dsimp [mirrorAt,site,markAt,window,plus,spin,normal] <;>
      rw [Erdos188.OrderFacts.rule_natCast_succ] <;> grind

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem mark_coord (unit : norm2 p.2 = 1) (i : Nat) :
    normalPoint p (markAt p i) = anchor R i := by
  rw [mark_normal,normal_start unit]
  apply Prod.ext <;> dsimp [start,markAt,window,anchor] <;> grind

theorem mirror_coord (unit : norm2 p.2 = 1) (r : R) (e : Bool) (j : Nat) :
    normalPoint p (mirrorAt p r e j) = slot r e j := by
  have unit' := unit
  unfold norm2 at unit'
  cases e <;> apply Prod.ext <;>
    dsimp [normalPoint,rotate,mirrorAt,site,markAt,window,plus,spin,normal,slot] <;> grind

theorem mirror_distinct {f : Bool} (unit : norm2 p.2 = 1) (rp : 0 < r)
    (ne : e ≠ f ∨ j ≠ k) : mirrorAt p r e j ≠ mirrorAt p r f k := by
  intro eq
  have h := congrArg (normalPoint p) eq
  rw [mirror_coord unit,mirror_coord unit] at h
  rcases ne with n|n
  · have snd := congrArg Prod.snd h
    cases e <;> cases f <;> dsimp [slot] at snd <;> grind
  · have fst := congrArg Prod.fst h
    dsimp [slot] at fst
    exact cast_offset (R:=R) n (by grind)

theorem mirror_off_line (unit : norm2 p.2 = 1) (rp : 0 < r) (e : Bool) (j k : Nat) :
    mirrorAt p r e j ≠ markAt p k := by
  intro eq
  have h := congrArg (normalPoint p) eq
  rw [mirror_coord unit,mark_coord unit] at h
  have snd := congrArg Prod.snd h
  cases e <;> dsimp [slot,anchor] at snd <;> grind

theorem transverse_witness (rp : 0 < r) (t : T ∈ marks) (h : UnitArm C p T S)
    (screen : ∀ e, Mask.Screen (Active C p r e)) :
    ∃ d ∈ mirrors r, d.j ∈ T ∧ Witness C p d := by
  apply Classical.byContradiction
  intro none
  have unit := h.unit _ h.through
  have on (i) (m : i ∈ T) (e j) (hit : Mask.Incident (Active C p r) e j i) :
      ∀ q, S q → sqd (markAt q i) (mirrorAt p r e j) = 1 := by
    obtain ⟨b,k⟩ := mirror_incident p r e hit.2.2
    have c : C (mirrorAt p r e j) := hit.2.1
    rw [k] at c ⊢
    exact from_arm h m c (fun w => none ⟨_,mirrors_iff.mpr
         ⟨(mark_info t).2 _ m,b,e,rfl⟩,m,w⟩)
  obtain ⟨pattern⟩ := Mask.patterns T t
  obtain ⟨i,mi,e,f,j,k,a,b,d⟩ := pattern.double screen
  have fixed := two_centers h (mirror_distinct unit rp d) (on i mi _ _ a) (on i mi _ _ b)
  obtain ⟨l,ml,diff,z,u⟩ := pattern.away (A:=Active C p r) (screen true) i ((mark_info t).2 _ mi)
  have also : Fixed S p l := by
    apply two_centers h (mirror_off_line unit rp true z i) (on l ml _ _ u)
      (v:=((l:R)-(i:R))^2)
    intro q w
    rw [← fixed q w,mark_distance q (h.unit _ w)]
  exact single_fixed h diff also fixed

theorem touches_of_screen (t : T ∈ marks) (screen : ∀ e, Mask.Screen (Active C p r e)) :
    Touches C p r T := by
  obtain ⟨pattern⟩ := Mask.patterns T t
  obtain ⟨i,mi,e,_,j,_,a,_⟩ := pattern.double screen
  obtain ⟨b,k⟩ := mirror_incident p r e a.2.2
  have c : C (mirrorAt p r e j) := a.2.1
  exact ⟨i,mi,(mark_info t).2 _ mi,b,e,k ▸ c⟩

theorem point_injective (unit : norm2 p.2 = 1) (e : normalPoint p a = normalPoint p b) :
    a = b := by
  have k := congrArg (unrotate p.2) e
  unfold normalPoint at k
  rw [decode_encode unit,decode_encode unit] at k
  exact Prod.ext (by grind) (by grind)

theorem observed (unit : norm2 p.2 = 1) (a : Pt R)
    (h : imageOf (normalPoint p) C (normalPoint p a)) : C a := by
  obtain ⟨b,m,k⟩ := h
  exact point_injective unit k ▸ m

theorem contact_facts (complete : Complete R) (rp : 0 < r) (rs : r^2 = 3)
    (unit : norm2 p.2 = 1) (all : AllNine C p)
    (ctx : Mask.Context (imageOf (normalPoint p) C) (imageOf (normalPoint p) O)) :
    ContactFacts C p r := by
  have nine (i) (h : i < 9) : imageOf (normalPoint p) C (anchor R i) :=
    ⟨_,all i h,mark_coord unit i⟩
  have screen e : Mask.Screen (Active C p r e) := by
    intro l hl m hm k hk a b c d
    obtain ⟨j,jb,n,s,t,u,hit⟩ := Mask.screen_of_nine complete ctx rp rs nine e l hl m hm k hk a b c d
    rw [← mirror_coord unit] at hit
    exact ⟨j,jb,n,s,t,u,observed unit _ hit⟩
  exact ⟨fun _ h => touches_of_screen h screen, fun _ t _ arm =>
      ⟨horizontal_witness all t arm,transverse_witness rp t arm screen⟩⟩


end Erdos188.Mixed.Secants

/-! Section 2.1: the last adjacent pair.
    All distances are doubled. We use explicit nearby circle
    intersections, not a Jacobian or inverse-function theorem. -/

namespace Erdos188.Mixed.LastPair

open Erdos188.Mixed.Coordinates
variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]


def plus (a b : Pt R) : Pt R := (a.1+b.1,a.2+b.2)
def diff (a b : Pt R) : Pt R := (a.1-b.1,a.2-b.2)

structure Nearby (Y : Nat → Pt R) (x : Pt R) : Prop where
  fst : Lim (fun i => (Y i).1) x.1
  snd : Lim (fun i => (Y i).2) x.2

variable {Y Z : Nat → Pt R} {a b v w : Pt R}

theorem Nearby.const (x : Pt R) : Nearby (fun _ => x) x := ⟨Lim.const _,Lim.const _⟩

theorem Nearby.add (p : Nearby Y a) (q : Nearby Z b) :
    Nearby (fun k => plus (Y k) (Z k)) (plus a b) := ⟨p.fst.add q.fst,p.snd.add q.snd⟩

theorem Nearby.sub (p : Nearby Y a) (q : Nearby Z b) :
    Nearby (fun k => diff (Y k) (Z k)) (diff a b) := ⟨p.fst.sub q.fst,p.snd.sub q.snd⟩

theorem Nearby.motion (p : Nearby Y a) (q : Nearby Z b) (d : R) :
    Nearby (fun k => move (Y k) (Z k) d) (move a b d) :=
  ⟨p.fst.add ((Lim.const d).mul q.fst),p.snd.add ((Lim.const d).mul q.snd)⟩

variable {C O : Pt R → Prop}

def ClosedEnvelope (C : Pt R → Prop) :=
  ∀ z, ¬ C z → ∃ ε : R, 0 < ε ∧ ∀ x, sqd x z < ε → ¬ C x

def Regular (C O : Pt R → Prop) :=
  ∀ x, (∀ Y, Nearby Y x → Tail (fun k => C (Y k))) → O x

theorem Nearby.off (cl : ClosedEnvelope C) (p : Nearby Y a) (h : ¬C a) :
    Tail fun k => ¬C (Y k) := by
  obtain ⟨ε,ep,d⟩ := cl a h
  have e : sqd a a < ε := by dsimp [sqd]; grind
  exact ((point_continuity a p.fst p.snd).below _ e).map (fun i hi => d _ hi)

/-- a is slot l and a+v is slot l+1. -/
def Sparse (C : Pt R → Prop) (l : Nat) (a v : Pt R) :=
  ∀ i < 8, i ≠ l → i ≠ l+1 → ¬ C (move a v ((i:R)-(l:R)))

variable {l : Nat}

theorem Sparse.near (cl : ClosedEnvelope C) (p : Sparse C l a v)
    (ha : Nearby Y a) (hv : Nearby Z v) :
    Tail fun k => Sparse C l (Y k) (Z k) := by
  apply tail_all (P:=fun i k => i ≠ l → i ≠ l+1 → ¬C (move (Y k) (Z k) ((i:R)-(l:R)))) 8
  intro i hi
  by_cases ne : i ≠ l ∧ i ≠ l+1
  · exact ((ha.motion hv _).off cl (p i hi ne.1 ne.2)).map fun k h _ _ => h
  · exact ⟨0,fun _ _ x y => (ne ⟨x,y⟩).elim⟩

omit [IsStrictOrderedRing R] in
theorem Sparse.either (env : Envelope C O) (p : Sparse C l a v) (unit : norm2 v = 4) :
    C a ∨ C (plus a v) := by
  obtain ⟨j,hj,c⟩ := env.cover (move a v (-(l:R))) v unit
  have eq : window (move a v (-(l:R))) v j = move a v ((j:R)-(l:R)) := by
    dsimp [move,window]
    exact Prod.ext (by grind) (by grind)
  rw [eq] at c
  by_cases e : j = l
  · subst j
    have id : move a v ((l:R)-(l:R)) = a := by dsimp [move]; exact Prod.ext (by grind) (by grind)
    rw [id] at c
    exact Or.inl c
  by_cases f : j = l+1
  · subst j
    have id : move a v (((l+1:Nat):R)-(l:R)) = plus a v := by
      rw [Erdos188.OrderFacts.rule_natCast_succ]
      dsimp [move,plus]; exact Prod.ext (by grind) (by grind)
    rw [id] at c
    exact Or.inr c
  exact (p j hj e f c).elim

theorem Sparse.left (env : Envelope C O) (cl : ClosedEnvelope C) (reg : Regular C O)
    (p : Sparse C l a v) (unit : norm2 v = 4) (other : ¬ C (plus a v)) : O a := by
  apply reg
  intro Y ha
  have hv := Nearby.const v
  exact ((p.near cl ha hv).both ((ha.add hv).off cl other)).map
    (fun _ h => (h.1.either env unit).resolve_right h.2)

theorem Sparse.right (env : Envelope C O) (cl : ClosedEnvelope C) (reg : Regular C O)
    (p : Sparse C l a v) (unit : norm2 v = 4) (other : ¬ C a) : O (plus a v) := by
  apply reg
  intro Y hb
  have hv := Nearby.const v
  have ha := hb.sub hv
  rw [show diff (plus a v) v = a by dsimp [diff,plus]; exact Prod.ext (by grind) (by grind)] at ha
  apply ((p.near cl ha hv).both (ha.off cl other)).map
  intro k h
  have hh := (h.1.either env unit).resolve_left h.2
  rwa [show plus (diff (Y k) v) v = Y k by
    dsimp [diff,plus]; exact Prod.ext (by grind) (by grind)] at hh

theorem Sparse.keep_right (env : Envelope C O) (cl : ClosedEnvelope C) (reg : Regular C O)
    (p : Sparse C l a v) (unit : norm2 v = 4) (other : ¬ O a) : C (plus a v) :=
  Classical.byContradiction (fun hc => other (p.left env cl reg unit hc))

theorem Sparse.keep_left (env : Envelope C O) (cl : ClosedEnvelope C) (reg : Regular C O)
    (p : Sparse C l a v) (unit : norm2 v = 4) (other : ¬ O (plus a v)) : C a :=
  Classical.byContradiction (fun hc => other (p.right env cl reg unit hc))


def crossStep (v : Pt R) (q t : R) : Pt R :=
  (q*v.1-t*v.2,q*v.2+t*v.1)
def displacement (v : Pt R) (t : R) : Pt R := (-2*t*v.2,2*t*v.1)
def chord (d : Pt R) (r : R) := correction (-1) r d.1 d.2

section Algebra
omit [LinearOrder R] [IsStrictOrderedRing R]

theorem distance_add (a v : Pt R) : sqd a (plus a v) = norm2 v := by
  dsimp [sqd,plus,norm2]; grind

theorem cross_norm {q t : R} (unit : norm2 v = 4) (qt : q^2 = 1-t^2) :
    norm2 (crossStep v q t) = 4 := by
  calc
    _ = (q^2+t^2)*norm2 v := by dsimp [crossStep,norm2]; grind
    _ = 4 := by rw [qt,unit]; grind

theorem displacement_norm (unit : norm2 v = 4) (t : R) :
    norm2 (displacement v t) = 16*t^2 := by
  calc
    _ = 4*t^2*norm2 v := by dsimp [norm2,displacement]; grind
    _ = 16*t^2 := by rw [unit]; grind

theorem cross_match (a v : Pt R) (q t : R) :
    plus (plus a (displacement v t)) (crossStep v q (-t)) = plus a (crossStep v q t) := by
  dsimp [plus,crossStep,displacement]
  exact Prod.ext (by grind) (by grind)

end Algebra

theorem chord_match (v : Pt R) (q t : R) (nt : t ≠ 0) :
    chord (displacement v t) (q*t⁻¹) = crossStep v q t := by
  dsimp [chord,displacement,correction,crossStep]
  exact Prod.ext (by grind) (by grind)

theorem cross_near {q t : Nat → R} (v : Pt R) (hq : Lim q 1) (ht : Lim t 0) :
    Nearby (fun k => crossStep v (q k) (t k)) v := by
  have h : Nearby (fun k => crossStep v (q k) (t k)) (crossStep v 1 0) :=
    ⟨(hq.mul (Lim.const v.1)).sub (ht.mul (Lim.const v.2)),
     (hq.mul (Lim.const v.2)).add (ht.mul (Lim.const v.1))⟩
  rwa [show crossStep v 1 0 = v by
    dsimp [crossStep]; exact Prod.ext (by grind) (by grind)] at h

theorem perturb_near {t : Nat → R} (a v : Pt R) (ht : Lim t 0) :
    Nearby (fun k => plus a (displacement v (t k))) a := by
  have hd : Nearby (fun k => displacement v (t k)) (displacement v 0) :=
    ⟨((Lim.const (-2:R)).mul ht).mul (Lim.const v.2),
     ((Lim.const 2).mul ht).mul (Lim.const v.1)⟩
  have h := (Nearby.const a).add hd
  rwa [show plus a (displacement v 0) = a by
    dsimp [plus,displacement]; exact Prod.ext (by grind) (by grind)] at h

theorem cross_point (scale : Scale R) (s : Root R)
    (env : Envelope C O) (cl : ClosedEnvelope C) (reg : Regular C O)
    (p : Sparse C l a v) (unit : norm2 v = 4) (ca : C a) :
    ∃ d r, 0 < norm2 d ∧ 0 < r ∧ r^2 = ratio (norm2 d) ∧
      C (plus a d) ∧ Sparse C l a (chord d r) := by
  let q := fun k => s.root (1-(scale.val k)^2)
  have rad : Lim (fun k => 1-(scale.val k)^2) 1 := by
    have u := (Lim.const 1).sub scale.null.square
    rwa [show (1:R) - 0^2 = 1 by grind] at u
  have limq : Lim q 1 := rad.root s 1 (by grind) (by grind)
  have neg : Lim (fun k => -scale.val k) 0 := by
    have u := (Lim.const 0).sub scale.null
    rw [show (0:R) - 0 = 0 by grind] at u
    exact u.same (fun k => by grind)
  have p₁ := p.near cl (Nearby.const a) (cross_near v limq scale.null)
  have p₂ := p.near cl (perturb_near a v scale.null) (cross_near v limq neg)
  obtain ⟨k,⟨u,w⟩,h⟩ := ((p₁.both p₂).both (rad.above 0 (by grind))).pick
  let t := scale.val k
  let d := displacement v t
  have tp : 0 < t := scale.pos k
  have nz : t ≠ 0 := by grind
  have qp : 0 < q k := s.positive _ h
  have qt : (q k)^2=1-t^2 := s.square _ h
  have hp : 0 < norm2 d := by
    have sq := Erdos188.OrderFacts.rule_sq_pos nz
    rw [show norm2 d = 16*t^2 from displacement_norm unit t]; grind
  have up : norm2 (crossStep v (q k) t) = 4 := cross_norm unit qt
  have wp : norm2 (crossStep v (q k) (-t)) = 4 := cross_norm unit (by grind)
  have ob : ¬O (plus a (crossStep v (q k) t)) := by
    intro b
    exact env.excludes _ _ ca b ((distance_add _ _).trans up)
  have left : C (plus a d) := by
    apply w.keep_left env cl reg wp
    rw [cross_match]
    exact ob
  have rp := Erdos188.OrderFacts.rule_mul_pos qp (Erdos188.OrderFacts.rule_inv_pos_iff.mpr tp)
  refine ⟨d,q k*t⁻¹,hp,rp,?_,left,?_⟩
  · dsimp [ratio,d]
    rw [displacement_norm unit]
    have ne : 16*t^2 ≠ 0 := by grind
    grind
  · dsimp [d]
    rw [chord_match v _ _ nz]
    exact u


theorem lifted_intersection (s : Root R) {d : Pt R} {r : R}
    (np : 0 < norm2 d) (rp : 0 < r) (rr : r^2 = ratio (norm2 d))
    (z : Nearby Y d) :
    ∃ V : Nat → Pt R, Nearby V (chord d r) ∧
      Tail fun k => norm2 (V k) = 4 ∧ sqd (V k) (Y k) = 4 := by
  have n : Lim (fun k => norm2 (Y k)) (norm2 d) := z.fst.square.add z.snd.square
  have L : Lim (fun k => ratio (norm2 (Y k))) (ratio (norm2 d)) :=
    ((Lim.const 16).mul (n.inv np)).sub (Lim.const 1)
  have lr := L.root s r rp rr
  have live : 0 < ratio (norm2 d) := by
    rw [←rr]
    exact Erdos188.OrderFacts.rule_sq_pos (by grind)
  let V := fun k => chord (Y k) (s.root (ratio (norm2 (Y k))))
  refine ⟨V,?_,?_⟩
  · have b := (Lim.const (-1:R)).mul lr
    exact ⟨(z.fst.sub (b.mul z.snd)).mul (Lim.const 2⁻¹),
           (z.snd.add (b.mul z.fst)).mul (Lim.const 2⁻¹)⟩
  · apply ((n.above _ np).both (L.above _ live)).map
    rintro k ⟨pn,pr⟩
    apply circle_identity _ _ _ _ (by grind)
    change s.root (ratio (norm2 (Y k))) ^ 2 * norm2 (Y k) = 16 - norm2 (Y k)
    rw [s.square _ pr]
    unfold ratio
    grind

/-- Any covered left slot in an otherwise empty adjacent pair belongs
    to O. Density at the intermediate crossed point supplies a genuine
    O-anchor; the lifted intersection forces a forbidden unit neighbor. -/
theorem Sparse.promote (scale : Scale R) (s : Root R) (env : Envelope C O)
    (cl : ClosedEnvelope C) (reg : Regular C O)
    (p : Sparse C l a v) (unit : norm2 v = 4) (ca : C a) : O a := by
  apply Classical.byContradiction
  intro oa
  obtain ⟨d,r,np,rp,sq,cd,sp⟩ := cross_point scale s env cl reg p unit ca
  obtain ⟨Y,oy,jet⟩ := open_approx scale (env.dense _ cd)
  have ny : Nearby Y (plus a d) := ⟨jet.fst.lim,jet.snd.lim⟩
  have step := ny.sub (Nearby.const a)
  rw [show diff (plus a d) a = d by dsimp [diff,plus]; exact Prod.ext (by grind) (by grind)] at step
  obtain ⟨V,nv,circle⟩ := lifted_intersection s np rp sq step
  obtain ⟨k,gap,un,uc⟩ := ((sp.near cl (Nearby.const a) nv).both circle).pick
  apply env.excludes _ _ (gap.keep_right env cl reg un oa) (oy k)
  rw [show sqd (plus a (V k)) (Y k) = sqd (V k) (diff (Y k) a) by
    dsimp [sqd,plus,diff]; grind]
  exact uc

theorem adjacent_slots (scale : Scale R) (s : Root R)
    (env : Envelope C O) (cl : ClosedEnvelope C) (reg : Regular C O)
    (p : Sparse C l a v) (unit : norm2 v = 4) :
    (O a ∧ ¬ C (plus a v)) ∨ (O (plus a v) ∧ ¬ C a) := by
  by_cases ca : C a
  · have oa := p.promote scale s env cl reg unit ca
    exact Or.inl ⟨oa,fun cb => env.excludes _ _ cb oa
      ((sqd_symm _ _).trans ((distance_add a v).trans unit))⟩
  · exact Or.inr ⟨p.right env cl reg unit ca,ca⟩




omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem rebase_window (x v : Pt R) (l i : Nat) :
    move (window x v l) v ((i:R)-(l:R)) = window x v i := by
  dsimp [window,move]
  exact Prod.ext (by grind) (by grind)

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem window_succ (x v : Pt R) (l : Nat) :
    window x v (l+1) = plus (window x v l) v := by
  dsimp [window,plus]
  rw [Erdos188.OrderFacts.rule_natCast_succ]
  exact Prod.ext (by grind) (by grind)

/-! The preceding local argument is the adjacent-slots calculation
    from P188Adjacent, namespaced for the mixed release. Only closure,
    accessibility, exclusion and coverage are necessary. -/
def enlarged (C O : Pt R → Prop) (x : Pt R) :=
  O x ∨ (∀ Y, Nearby Y x → Tail (fun k => C (Y k)))

theorem enlarge (complete : Complete R) (env : Envelope C O) :
    Envelope C (enlarged C O) := by
  constructor
  · intro z c ε p
    obtain ⟨x,o,h⟩ := env.dense z c ε p
    exact ⟨x,.inl o,h⟩
  · intro z x c m d
    rcases m with o|saturated
    · exact env.excludes z x c o d
    obtain ⟨Y,o,h⟩ := open_approx (basicScale complete) (env.dense z c)
    have y : Nearby Y z := ⟨h.fst.lim,h.snd.lim⟩
    have k := (y.sub (Nearby.const z)).add (Nearby.const x)
    have eq : plus (diff z z) x = x := by
      apply Prod.ext <;> dsimp [plus,diff] <;> grind
    rw [eq] at k
    obtain ⟨n,u⟩ := (saturated _ k).pick
    apply env.excludes _ _ u (o n)
    dsimp [plus,diff,sqd] at d ⊢
    grind
  · exact env.cover

theorem context_of_closed (complete : Complete R) (env : Envelope C O)
    (closed : ClosedEnvelope C) : Mask.Context C O := by
  obtain ⟨s⟩ := root_exists complete
  have expanded := enlarge complete env
  have reg : Regular C (enlarged C O) := fun _ h => .inr h
  refine ⟨env,closed,?_⟩
  intro a v unit l _ gap
  have p : Sparse C l (window a v l) v := by
    intro j n b c
    rw [rebase_window]
    exact gap j n b c
  have h := adjacent_slots (basicScale complete) s expanded closed reg p unit
  rw [←window_succ] at h
  exact h.elim (fun h => .inr h.2) (fun h => .inl h.2)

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

theorem normal_closed {p : State R} (unit : norm2 p.2 = 1) (cl : ClosedEnvelope C) :
    ClosedEnvelope (imageOf (normalPoint p) C) := by
  intro z n
  have no : ¬ C (unnormal p z) := fun m => n ⟨_,m,normal_surj unit z⟩
  obtain ⟨r,pos,h⟩ := cl _ no
  refine ⟨4*r,by grind,?_⟩
  rintro _ m ⟨x,c,rfl⟩
  have g := normal_dist unit x (unnormal p z)
  rw [normal_surj unit] at g
  exact h x (by grind) c

theorem normal_context (complete : Complete R) (cc : PointClosed C) (env : UnitEnvelope C O)
    {p : State R} (unit : norm2 p.2 = 1) :
    Mask.Context (imageOf (normalPoint p) C) (imageOf (normalPoint p) O) :=
  context_of_closed complete (normal_envelope complete env unit)
    (normal_closed unit (closed_radius complete cc))

end Erdos188.Mixed.LastPair

namespace Erdos188.Mixed.Secants
open Coordinates Pivot Link

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R] {C O : Pt R → Prop} {p : State R}

theorem contact_facts_auto (complete : Complete R) (env : UnitEnvelope C O)
    (cc : PointClosed C) {r : R} (rp : 0 < r) (rs : r^2 = 3)
    (unit : norm2 p.2 = 1) (all : AllNine C p) : ContactFacts C p r :=
  contact_facts complete rp rs unit all (LastPair.normal_context complete cc env unit)

variable {W X : Type} {s : Charge.Scheme W X} {code : Nat → W} {ν : W → Bool}
  {cut : Incidence.Tag → W → Prop} {U : State R → Prop}

theorem mesh_nine (c : Chart s R) (complete : Complete R)
    (sys : TestSpace s code) (cc : PointClosed C)
    (recognize : c.Recognizes C cut) (scalar : Bridge.Scalar s.Join cut .mixed ν)
    (m : c.Z ν p) : norm2 p.2 = 1 ∧ AllNine C p := by
  have a := (c.mixed_profiles complete sys cc recognize scalar).1
  refine ⟨(a [0,2,5,8] (by decide) _ m).1,?_⟩
  intro j h
  obtain ⟨T,k,e⟩ := each_mark j h
  exact (a T k _ m).2 _ e

/-- The support of a mixed scalar has points of simultaneous
    triviality in every nonempty open patch. No regularity of the
    contact mask, availability of secants, arm assumptions or
    chosen persistent witnesses are inputs. -/
theorem dense_trivial (c : Chart s R) (complete : Complete R)
    (sys : TestSpace s code) (env : UnitEnvelope C O) (cc : PointClosed C)
    (recognize : c.Recognizes C cut) (scalar : Bridge.Scalar s.Join cut .mixed ν)
    (m : c.Z ν p) (op : StateOpen U) (n : U p) :
    ∃ x, c.Z ν x ∧ U x ∧ TrivialAt C x := by
  obtain ⟨s⟩ := root_exists complete
  apply generic_mixed c complete sys env cc recognize scalar
    (s.square 3 (by grind)) _ p m op n
  intro x z
  obtain ⟨unit,nine⟩ := mesh_nine c complete sys cc recognize scalar z
  exact contact_facts_auto complete env cc (s.positive 3 (by grind)) (s.square 3 (by grind))
    unit nine



end Erdos188.Mixed.Secants

/-! Two normal rigidity. Normalization is at the scale of a single
    marked-point separation; no lower bound relative to angular
    separation is assumed. -/
namespace Erdos188.Mixed.Fibers
open Coordinates Pivot Link Secants


variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {p q : State R} {P Q : Nat → State R} {t : Scale R} {j k : Nat}
variable {C O : Pt R → Prop} {a b v H N : Pt R}

def focus (j : Nat) (p : State R) : State R := (markAt p j,(0,0))

theorem focus_lim (h : StateLim P p) (j : Nat) :
    StateLim (fun n => focus j (P n)) (focus j p) :=
  ⟨h.x.add ((Lim.const (j:R)).mul h.v),h.y.add ((Lim.const (j:R)).mul h.w),
   Lim.const _,Lim.const _⟩

theorem focus_rate (h : PairJet t (fun n => focus j (P n)) (fun n => focus j (Q n))
      (focus j p) a b)
    (l : StateLim P p) (u : ∀ n, norm2 (P n).2 = 1) (z : norm2 N = 1) :
    Jet t (fun n => sqd (markAt (Q n) j) (site (P n) j N)) 1 (-2*dot a (spin p.2 N)) := by
  have m := moving_unit (Y:=fun n => spin (P n).2 N) (v:=spin p.2 N) h.base
    (((Lim.const N.1).mul l.v).sub ((Lim.const N.2).mul l.w))
    (((Lim.const N.1).mul l.w).add ((Lim.const N.2).mul l.v))
    (fun n => spin_norm (u n) z)
  apply jet_same m
  intro n
  dsimp [focus,minus,site,plus,sqd]
  grind

theorem focus_zero (h : PairJet t (fun n => focus j (P n)) (fun n => focus j (Q n))
      (focus j p) a b)
    (l : StateLim P p) (r : StateLim Q p)
    (u : ∀ n, norm2 (P n).2 = 1) (v : ∀ n, norm2 (Q n).2 = 1) (z : norm2 N = 1)
    (d : ∀ n, Paired (P n) (Q n) j N) :
    dot a (spin p.2 N) = 0 := by
  let x := dot a (spin p.2 N)
  have left := focus_rate h l u z
  have right := focus_rate h.flip r v z
  have e : dot (-a.1,-a.2) (spin p.2 N) = -x := by dsimp [x,dot]; grind
  rw [e] at right
  change x = 0
  rcases Std.lt_trichotomy x 0 with s|s|s
  · obtain ⟨n,l',r'⟩ := ((left.pos (by change 0 < -2*x; grind)).both (right.neg (by grind))).pick
    have k := d n
    dsimp [Paired] at k; grind
  · exact s
  · obtain ⟨n,l',r'⟩ := ((left.neg (by change -2*x < 0; grind)).both (right.pos (by grind))).pick
    have k := d n
    dsimp [Paired] at k; grind

structure Frame (R : Type) [Field R] where
  mark : Nat
  H : Pt R
  N : Pt R
  unitH : norm2 H = 1
  first : H.1 ≠ 0
  axial : H.2 = 0
  unitN : norm2 N = 1
  transverse : N.2 ≠ 0

theorem frame_free {v a : Pt R} (u : norm2 v = 1) (F : Frame R)
    (h : dot a (spin v F.H) = 0) (m : dot a (spin v F.N) = 0) : norm2 a = 0 := by
  have e : F.H.1 * dot a v = 0 := by
    have k := F.axial
    dsimp [spin,dot] at *; grind
  have d := (Erdos188.OrderFacts.rule_of_mul_eq_zero e).resolve_left F.first
  have f : F.N.2 * wedge v a = 0 := by
    dsimp [spin,dot,wedge] at *; grind
  exact dot_wedge _ _ u d ((Erdos188.OrderFacts.rule_of_mul_eq_zero f).resolve_left F.transverse)

def RigidOn (K : State R → Prop) (F : Frame R) :=
  ∀ x y, K x → K y → norm2 x.2 = 1 → norm2 y.2 = 1 →
    Paired x y F.mark F.H → Paired x y F.mark F.N → markAt x F.mark = markAt y F.mark

theorem two_normal_rigidity (complete : Complete R) (u : norm2 p.2 = 1) (F : Frame R) :
    ∃ ε, 0 < ε ∧ RigidOn (Close ε p) F := by
  let d := basicScale complete
  apply Classical.byContradiction
  intro fail
  let Bad := fun n (x y : State R) =>
    Close (d.val n) p x ∧ Close (d.val n) p y ∧ norm2 x.2 = 1 ∧ norm2 y.2 = 1 ∧
    Paired x y F.mark F.H ∧ Paired x y F.mark F.N ∧ markAt x F.mark ≠ markAt y F.mark
  have pick n : ∃ z : State R × State R, Bad n z.1 z.2 := by
    apply Classical.byContradiction
    intro no
    apply fail
    refine ⟨_,d.pos n,?_⟩
    intro x y a b c e m w
    exact Classical.byContradiction fun h => no ⟨(x,y),a,b,c,e,m,w,h⟩
  let P n := (Classical.choose (pick n)).1
  let Q n := (Classical.choose (pick n)).2
  have data n : Bad n (P n) (Q n) := Classical.choose_spec (pick n)
  have l := (state_const p).transfer (u:=P) d.null fun n => (data n).1
  have r := (state_const p).transfer (u:=Q) d.null fun n => (data n).2.1
  have ne (n) : focus F.mark (P n) ≠ focus F.mark (Q n) :=
    fun e => (data n).2.2.2.2.2.2 (congrArg Prod.fst e)
  obtain ⟨σ,hσ,t,a,b,h⟩ := normalize_pair complete (focus_lim l _) (focus_lim r _) ne
  have pu n := (data (σ n)).2.2.1
  have qu n := (data (σ n)).2.2.2.1
  have m := focus_zero h (l.subseq hσ) (r.subseq hσ) pu qu F.unitH
    (fun n => (data (σ n)).2.2.2.2.1)
  have k := focus_zero h (l.subseq hσ) (r.subseq hσ) pu qu F.unitN
    (fun n => (data (σ n)).2.2.2.2.2.1)
  have z := frame_free u F m k
  have e := jet_const_rate h.step.fst (by intro n; dsimp [minus,focus]; grind)
  have f := jet_const_rate h.step.snd (by intro n; dsimp [minus,focus]; grind)
  have w := h.unit
  unfold sphere at w
  unfold norm2 at z
  grind

/-- Clopen information at a single original mark. It is weaker than
    membership in the same component, and is sufficient here. -/
def SameAt (O : Pt R → Prop) (j : Nat) (p q : State R) :=
  ∀ o, O o → (sqd (markAt p j) o < 1 ↔ sqd (markAt q j) o < 1)

omit [IsStrictOrderedRing R] in
theorem SameAt.trans {x : State R} (h : SameAt O j x p) (k : SameAt O j x q) :
    SameAt O j p q := fun o a => (h o a).symm.trans (k o a)

theorem SameAt.avoids (h : SameAt O j p q) (complete : Complete R)
    (env : UnitEnvelope C O) (m : C a)
    (l : sqd (markAt p j) a < 1) (r : 1 < sqd (markAt q j) a) : False := by
  obtain ⟨Y,c,z⟩ := open_approx (basicScale complete) (env.dense _ m)
  rw [sqd_symm] at l r
  obtain ⟨n,u,v⟩ := (((z.dist _).lim.below _ l).both ((z.dist _).lim.above _ r)).pick
  rw [sqd_symm] at u v
  exact Std.lt_irrefl (Std.lt_trans v ((h _ (c n)).mp u))

variable {K : State R → Prop}

noncomputable def long (K : State R → Prop) (p : State R) (j : Nat) (N : Pt R) : Bool := by
  classical
  exact decide (∀ x, K x → 1 ≤ sqd (markAt x j) (site p j N))

theorem side_choice (complete : Complete R) (env : UnitEnvelope C O)
    (same : ∀ x y, K x → K y → SameAt O j x y)
    (siteC : C (site p j N)) (m : K q) :
    OneSide (long K p j N) (sqd (markAt q j) (site p j N)) := by
  classical
  by_cases h : ∀ x, K x → 1 ≤ sqd (markAt x j) (site p j N)
  · rw [show long K p j N = true by unfold long; exact decide_eq_true h]
    exact h q m
  · have left : ∃ x, K x ∧ sqd (markAt x j) (site p j N) < 1 := by
      apply Classical.byContradiction
      intro no
      exact h (fun x e => Classical.byContradiction (fun z => no ⟨x,e,by grind⟩))
    obtain ⟨x,e,l⟩ := left
    rw [show long K p j N = false by unfold long; exact decide_eq_false h]
    dsimp [OneSide]
    exact Classical.byContradiction fun bad => (same x q e m).avoids complete env siteC l (by grind)

theorem paired_choice (complete : Complete R) (env : UnitEnvelope C O)
    (same : ∀ x y, K x → K y → SameAt O j x y)
    (alive : ∀ x, K x → C (site x j N)) (mp : K p) (mq : K q)
    (eq : long K p j N = long K q j N) : Paired p q j N := by
  have l := side_choice complete env same (alive p mp) mq
  have r := side_choice complete env same (alive q mq) mp
  rw [eq] at l
  cases h : long K q j N
  · rw [h] at l r
    exact .inr ⟨l,r⟩
  · rw [h] at l r
    exact .inl ⟨l,r⟩

abbrev Code := Bool × Bool
noncomputable def signPair (K : State R → Prop) (F : Frame R) (p : State R) : Code :=
  (long K p F.mark F.H,long K p F.mark F.N)

structure Frozen (C O : Pt R → Prop) (K : State R → Prop) (F : Frame R) : Prop where
  units : ∀ x, K x → norm2 x.2 = 1
  h : ∀ x, K x → C (site x F.mark F.H)
  n : ∀ x, K x → C (site x F.mark F.N)
  same : ∀ x y, K x → K y → SameAt O F.mark x y
  rigid : RigidOn K F

theorem Frozen.same_mark {F : Frame R} (f : Frozen C O K F) (complete : Complete R)
    (env : UnitEnvelope C O) (mp : K p) (mq : K q) (h : signPair K F p = signPair K F q) :
    markAt p F.mark = markAt q F.mark :=
  f.rigid _ _ mp mq (f.units _ mp) (f.units _ mq)
    (paired_choice complete env f.same f.h mp mq (congrArg Prod.fst h))
    (paired_choice complete env f.same f.n mp mq (congrArg Prod.snd h))

def codes : List Code := [(false,false),(false,true),(true,false),(true,true)]
def pairs := codes.flatMap fun a => codes.map (fun b => (a,b))

theorem code_mem (a : Code) : a ∈ codes := by
  obtain ⟨x,y⟩ := a
  cases x <;> cases y <;> decide

theorem pair_mem (ab : Code × Code) : ab ∈ pairs :=
  List.mem_flatMap.mpr ⟨_,code_mem ab.1,List.mem_map.mpr ⟨_,code_mem ab.2,rfl⟩⟩

theorem list_of_inj {A B : Type} (f : A → B) (K : A → Prop)
    (inj : ∀ x y, K x → K y → f x = f y → x=y)
    (l : List B) (all : ∀ x, K x → f x ∈ l) :
    ∃ L : List A, L.Nodup ∧ L.length ≤ l.length ∧ ∀ x, x ∈ L ↔ K x := by
  induction l generalizing K with
  | nil =>
    refine ⟨[],.nil,Nat.le_refl _,?_⟩
    exact fun x => ⟨by simp,fun m => False.elim (List.not_mem_nil (all x m))⟩
  | cons b l ih =>
    let T := fun x => K x ∧ f x ≠ b
    have sub (x) (h : T x) : f x ∈ l := (List.mem_cons.mp (all x h.1)).resolve_left h.2
    obtain ⟨L,n,len,h⟩ := ih T (fun x y g w => inj x y g.1 w.1) sub
    by_cases t : ∃ x, K x ∧ f x = b
    · obtain ⟨x,k,e⟩ := t
      have no : x ∉ L := fun m => ((h x).mp m).2 e
      refine ⟨x::L,List.nodup_cons.mpr ⟨no,n⟩,by simp; exact len,?_⟩
      intro y
      rw [List.mem_cons,h]
      constructor
      · rintro (rfl|a)
        · exact k
        · exact a.1
      · intro m
        by_cases eq : f y = b
        · exact .inl (inj y x m k (eq.trans e.symm))
        · exact .inr ⟨m,eq⟩
    · refine ⟨L,n,by simp; omega,?_⟩
      intro x
      rw [h]
      exact ⟨fun m => m.1,fun m => ⟨m,fun e => t ⟨x,m,e⟩⟩⟩

/-- A four-bit name suffices on the simultaneous fiber of two
    touched marks. No coding hypothesis is required from the mesh. -/
theorem at_most_sixteen {F G : Frame R} (f : Frozen C O K F) (g : Frozen C O K G)
    (ne : F.mark ≠ G.mark) (complete : Complete R) (env : UnitEnvelope C O) :
    ∃ L : List (State R), L.Nodup ∧ L.length ≤ 16 ∧ ∀ x, x ∈ L ↔ K x := by
  have len : pairs.length = 16 := by decide
  rw [←len]
  apply list_of_inj (fun x => (signPair K F x,signPair K G x)) K _ pairs
  · exact fun x _ => pair_mem _
  · intro x y a b h
    exact determined ne (f.same_mark complete env a b (congrArg Prod.fst h))
      (g.same_mark complete env a b (congrArg Prod.snd h))



end Erdos188.Mixed.Fibers

/-! Conditioning in a compact local block K of the support Z. The
    protected cuts are required to agree with their tests on ALL
    of Z, including outside K. This avoids cutting off escape paths. -/
namespace Erdos188.Mixed.Fibers
open Coordinates Pivot Link Secants Erdos188.Charge


variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {Z K D H S Y : State R → Prop} {C O : Pt R → Prop} {L : List (List Nat)} {p q : State R}
variable {U X : Type} {s : Scheme U X} {code : Nat → U} {μ : U → Bool}

abbrev Piece (K : State R → Prop) := { B : State R → Prop // CompactOpenIn K B }

def emptyPiece (K : State R → Prop) : Piece K :=
  ⟨fun _ => False, fun _ m => m.elim, fun _ h => (h 0).elim,fun _ _ _ _ m => m.elim⟩

omit [IsStrictOrderedRing R] in
theorem piece_unique (c : Chart s R) (localK : CompactOpenIn (c.Z μ) K)
    {t : U} {A B : Piece K}
    (a : c.represents μ t A.val) (b : c.represents μ t B.val) : A=B := by
  have f (W : Piece K) (mw : c.represents μ t W.val)
      (p) (z : c.Z μ p) : s.mem t (c.toLift p) ↔ W.val p := by
    rw [mw _ z.2]
    constructor
    · rintro ⟨q,h,k⟩
      have d := (localK.inside q (W.property.inside _ h)).1
      exact (c.inj q p d z.1 z.2.1 k) ▸ h
    · exact fun h => ⟨p,h,rfl⟩
  apply Subtype.ext
  funext p
  apply propext
  have za (m : A.val p) := localK.inside _ (A.property.inside _ m)
  have zb (m : B.val p) := localK.inside _ (B.property.inside _ m)
  exact ⟨fun m => (f B b p (za m)).mp ((f A a p (za m)).mpr m),
         fun m => (f A a p (zb m)).mp ((f B b p (zb m)).mpr m)⟩

theorem countable_pieces (c : Chart s R) (complete : Complete R)
    (sys : TestSpace s code) (localK : CompactOpenIn (c.Z μ) K) :
    ∃ enum : Nat → Piece K, ∀ A, ∃ n, enum n = A := by
  have pick n : ∃ A : Piece K, ∀ B : Piece K, c.represents μ (code n) B.val → A=B := by
    by_cases h : ∃ B : Piece K, c.represents μ (code n) B.val
    · obtain ⟨A,a⟩ := h
      exact ⟨A,fun _ b => piece_unique c localK a b⟩
    · exact ⟨emptyPiece K,fun B k => False.elim (h ⟨B,k⟩)⟩
  refine ⟨fun n => Classical.choose (pick n),?_⟩
  intro A
  obtain ⟨w,h⟩ := test_for c complete sys (localK.trans A.property)
  obtain ⟨n,rfl⟩ := sys.onto w
  exact ⟨n,Classical.choose_spec (pick n) A h⟩


/-- A separator need only be locally constant on the block and on
    each selected carrier. It need not extend continuously elsewhere. -/
def StableOn (S : State R → Prop) (f : State R → Bool) :=
  ∀ s p, StateLim s p → S p → (∀ n, S (s n)) → Tail (fun n => f (s n) = f p)

structure Level (C : Pt R → Prop) (K : State R → Prop) (L : List (List Nat)) where
  f : State R → Bool
  localK : StableOn K f
  carriers : ∀ T ∈ L, StableOn (Carrier C T) f

def Reads (A : Piece K) (u : Level C K L) :=
  ∀ x, K x → (A.val x ↔ u.f x = true)

omit [IsStrictOrderedRing R] in
theorem reading (A : Piece K) (C : Pt R → Prop) (L : List (List Nat)) :
    ∃ u : Level C K L, (∃ v : Level C K L, Reads A v) → Reads A u := by
  by_cases h : ∃ u : Level C K L, Reads A u
  · obtain ⟨v,m⟩ := h
    exact ⟨v,fun _ => m⟩
  · have stable (V : State R → Prop) : StableOn V (fun _ => false) :=
      fun _ _ _ _ _ => ⟨0,fun _ _ => rfl⟩
    exact ⟨⟨_,stable _,fun _ _ => stable _⟩,fun e => False.elim (h e)⟩

noncomputable def chooseLevel (A : Piece K) (C : Pt R → Prop) (L : List (List Nat)) :=
  Classical.choose (reading A C L)

theorem bit_clopen {f : State R → Bool} (stable : StableOn S f) (b : Bool)
    (h : CompactOpenIn S H) : CompactOpenIn S (fun x => H x ∧ f x = b) := by
  refine ⟨fun _ m => h.inside _ m.1,h.compact.subset ?_ (fun _ m => m.1),?_⟩
  · intro s p l m
    have k := h.compact.closed s p l (fun n => (m n).1)
    obtain ⟨n,e⟩ := (stable _ _ l (h.inside _ k) (fun n => h.inside _ (m n).1)).pick
    exact ⟨k,e.symm.trans (m n).2⟩
  · intro s p l m k
    apply (h.rel _ _ l m k.1).both
    exact (stable _ _ l (h.inside _ k.1) m).map fun _ e => e.trans k.2

noncomputable def fiberScheme (C : Pt R → Prop) (L : List (List Nat)) (enum : Nat → Piece K) :
    Scheme (Piece K) (State R) where
  mem A := A.val
  bit n := (chooseLevel (enum n) C L).f
  split n b A := ⟨_,bit_clopen (chooseLevel (enum n) C L).localK b A.property⟩
  split_spec _ _ _ _ := Iff.rfl

variable {enum : Nat → Piece K}

theorem fiber_compact (C : Pt R → Prop) (L : List (List Nat)) (enum : Nat → Piece K) :
    (fiberScheme C L enum).CompactNest := by
  intro u sub nonempty
  change ∀ n x, (u (n+1)).val x → (u n).val x at sub
  change ∀ n, ∃ x, (u n).val x at nonempty
  let w n := Classical.choose (nonempty n)
  have mem (n m) (le : n ≤ m) : (u n).val (w m) := by
    have general (x) (h : (u m).val x) : (u n).val x := by
      induction le with
      | refl => exact h
      | step _ ih => exact ih (sub _ x h)
    exact general _ (Classical.choose_spec (nonempty m))
  obtain ⟨σ,e,p,_,t⟩ := (u 0).property.compact w (fun n => mem 0 n (Nat.zero_le _))
  exact ⟨p,fun n => (u n).property.compact.closed.event t
    ⟨n,fun i h => mem _ _ (Nat.le_trans h (e i))⟩⟩

/-- Identity on the full original support is essential here. -/
def Protected (C : Pt R → Prop) (Z D : State R → Prop) (L : List (List Nat))
    (A : Piece K) :=
  ∃ T ∈ L, ∃ H, CompactOpenIn (Carrier C T) H ∧ (∀ p, H p → D p) ∧
    ∀ p, Z p → (A.val p ↔ H p)

theorem protect_stable (A : Piece K) (h : Protected C Z D L A) (n : Nat) (b : Bool) :
    Protected C Z D L ((fiberScheme C L enum).split n b A) := by
  obtain ⟨T,m,H,w,sub,matchAt⟩ := h
  let u := chooseLevel (enum n) C L
  refine ⟨T,m,_,bit_clopen (u.carriers T m) b w,fun x h => sub _ h.1,?_⟩
  intro x z
  change (A.val x ∧ u.f x = b) ↔ (H x ∧ u.f x = b)
  rw [matchAt x z]

def Fiber (C : Pt R → Prop) (K : State R → Prop) (L : List (List Nat)) (x y : State R) :=
  K y ∧ ∀ u : Level C K L, u.f x = u.f y

theorem full_fiber (onto : ∀ A, ∃ i, enum i=A)
    (co : CompactSet K) (kp : K p) (kq : K q)
    (same : (fiberScheme C L enum).SameCell p q) : Fiber C K L p q := by
  refine ⟨kq,?_⟩
  intro u
  have base : CompactOpenIn K K :=
    ⟨fun _ h => h,co,fun _ _ _ k _ => ⟨0,fun n _ => k n⟩⟩
  let A : Piece K := ⟨_,bit_clopen u.localK true base⟩
  obtain ⟨n,e⟩ := onto A
  have reads : Reads A u := fun x m => ⟨And.right,fun z => ⟨m,z⟩⟩
  have read : Reads A (chooseLevel A C L) := Classical.choose_spec (reading A C L) ⟨u,reads⟩
  have h : (chooseLevel (enum n) C L).f p = (chooseLevel (enum n) C L).f q := same n
  rw [e] at h
  have t₁ := (reads p kp).symm.trans (read p kp)
  have t₂ := (reads q kq).symm.trans (read q kq)
  rw [h] at t₁
  exact Bool.eq_iff_iff.mpr (t₁.trans t₂.symm)

def PieceAdd (ν : Piece K → Bool) :=
  ∀ A B E : Piece K, (∀ x, E.val x ↔ A.val x ∨ B.val x) →
    (∀ x, A.val x → ¬B.val x) → ν E = (ν A ^^ ν B)

structure Conditioned (C : Pt R → Prop) (Z D : State R → Prop) (L : List (List Nat))
    (W : Piece K) (ν : Piece K → Bool) (p : State R) : Prop where
  base : W.val p
  odd : ν W = true
  add : PieceAdd ν
  kills : ∀ A, Protected C Z D L A → ν A = false
  carried : ∀ A, ν A = true → ∃ q, A.val q ∧ Fiber C K L p q

theorem local_condition (c : Chart s R) (complete : Complete R) (sys : TestSpace s code)
    (localK : CompactOpenIn (c.Z μ) K) (L : List (List Nat)) (W : Piece K)
    (odd : c.charge μ W.val = true) (add : s.Additive μ)
    (cuts : ∀ T ∈ L, KillsCuts c.D (c.Z μ) (Carrier C T) (c.charge μ)) :
    ∃ ν p, Conditioned C (c.Z μ) c.D L W ν p := by
  obtain ⟨enum,onto⟩ := countable_pieces c complete sys localK
  let σ := fiberScheme C L enum
  let a : Piece K → Bool := fun A => c.charge μ A.val
  have law : σ.Additive a := by
    intro A B E j
    exact chart_add c complete sys add _ _ _ (localK.trans A.property)
      (localK.trans B.property) (localK.trans E.property) j.1 j.2
  have zero A (h : Protected C (c.Z μ) c.D L A) : a A = false := by
    obtain ⟨T,m,H,w,d,e⟩ := h
    have eq : A.val = (fun x => c.Z μ x ∧ H x) := by
      funext x
      apply propext
      have z (k : A.val x) := localK.inside _ (A.property.inside _ k)
      exact ⟨fun k => ⟨z k,(e _ (z k)).mp k⟩,fun k => (e _ k.1).mpr k.2⟩
    unfold a
    rw [eq]
    exact cuts T m H w d
  obtain ⟨ν,p,m,y,b,k,r⟩ := σ.condition enum onto (fiber_compact C L enum)
    (Protected C (c.Z μ) c.D L) (protect_stable (enum:=enum)) law zero (W:=W) odd
  refine ⟨ν,p,m,y,fun A B E j l => b A B E ⟨j,l⟩,k,?_⟩
  intro A h
  obtain ⟨q,g,v⟩ := r A h
  exact ⟨q,g,full_fiber onto localK.compact (W.property.inside _ m) (A.property.inside _ g) v⟩

def Shared (L : List (List Nat)) (j : Nat) := ∀ T ∈ L, j ∈ T

variable {j : Nat} {o : Pt R}
noncomputable def sideBit (j : Nat) (o : Pt R) (p : State R) : Bool := by
  classical
  exact decide (sqd (markAt p j) o < 1)

omit [IsStrictOrderedRing R] in
theorem sideBit_true : sideBit j o p = true ↔ sqd (markAt p j) o < 1 := by
  classical
  unfold sideBit
  exact decide_eq_true_iff

theorem side_stable (env : UnitEnvelope C O) (ho : O o) (on : ∀ x, S x → C (markAt x j)) :
    StableOn S (sideBit j o) := by
  intro f x h m _
  have k := moving_distance j o h
  rcases Std.lt_trichotomy (sqd (markAt x j) o) 1 with a|a|a
  · exact (k.below _ a).map fun _ z => (sideBit_true.mpr z).trans (sideBit_true.mpr a).symm
  · exact False.elim (env.excludes _ _ (on _ m) ho a)
  · apply (k.above _ a).map
    intro n w
    apply Bool.eq_iff_iff.mpr
    rw [sideBit_true,sideBit_true]
    grind

theorem Fiber.same_at (h : Fiber C K L p q) (env : UnitEnvelope C O)
    (shared : Shared L j) (on : ∀ x, K x → C (markAt x j)) : SameAt O j p q := by
  intro o ho
  let u : Level C K L := ⟨sideBit j o,side_stable env ho on,fun T m =>
    side_stable env ho (fun x k => k.2 _ (shared T m))⟩
  rw [← sideBit_true,← sideBit_true]
  exact Bool.eq_iff_iff.mp (h.2 u)

theorem Fiber.common {x : State R} (a : Fiber C K L x p) (b : Fiber C K L x q)
    (env : UnitEnvelope C O) (shared : Shared L j) (on : ∀ y, K y → C (markAt y j)) :
    SameAt O j p q :=
  (a.same_at env shared on).trans (b.same_at env shared on)



end Erdos188.Mixed.Fibers

/-! Lifting conditioned bits to actual connected components
    of the physical set, without any local connectivity hypothesis. -/
namespace Erdos188.Mixed.Fibers
open Coordinates Pivot Link Secants Erdos188.Charge


variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {Z K D H S Y : State R → Prop} {C O : Pt R → Prop} {L : List (List Nat)} {p q : State R}
variable {U X : Type} {s : Scheme U X} {code : Nat → U} {μ : U → Bool}
variable {j : Nat} {o : Pt R}

def PointCarrier (C : Pt R → Prop) (p : State R) := C p.1 ∧ p.2=(0,0)

def BallCarrier (C : Pt R → Prop) (o : Pt R) (p : State R) :=
  PointCarrier C p ∧ sqd p.1 o < 1

def PointLink (C : Pt R → Prop) (a b : Pt R) :=
  Linked (PointCarrier C) (a,(0,0)) (b,(0,0))

theorem carrier_closed_point (cc : PointClosed C) : ClosedSet (PointCarrier C) := by
  intro f p l m
  have x : Lim (fun n => (f n).2.1) 0 :=
    (Lim.const 0).same (fun n => congrArg Prod.fst (m n).2)
  have y : Lim (fun n => (f n).2.2) 0 :=
    (Lim.const 0).same (fun n => congrArg Prod.snd (m n).2)
  exact ⟨cc (fun n => (f n).1) p.1 l.x l.y (fun n => (m n).1),
    Prod.ext (l.v.unique x) (l.w.unique y)⟩

theorem ball_compact (complete : Complete R) (env : UnitEnvelope C O)
    (cc : PointClosed C) (ho : O o) :
    CompactOpenIn (PointCarrier C) (BallCarrier C o) := by
  have cl : ClosedSet (BallCarrier C o) := by
    intro f p l m
    have h := carrier_closed_point cc _ _ l (fun n => (m n).1)
    have lim := point_continuity o (Y:=fun n => (f n).1) (p:=p.1) l.x l.y
    refine ⟨h,?_⟩
    rcases Std.lt_trichotomy (sqd p.1 o) 1 with k|k|k
    · exact k
    · exact False.elim (env.excludes _ _ h.1 ho k)
    · obtain ⟨n,w⟩ := (lim.above _ k).pick
      exact False.elim (Std.lt_irrefl (Std.lt_trans (m n).2 w))
  have bound (p) (h : BallCarrier C o p) : Close 1 (o,(0,0)) p := by
    have d := h.2
    have z := h.1.2
    have low : ∀ x y : R, (x-y)^2<1 → Within 1 y x := by
      intro x y a
      constructor
      · apply Classical.byContradiction
        intro bad
        have := Erdos188.OrderFacts.rule_mul_nonneg (show 0 ≤ y-x-1 by grind) (show 0 ≤ y-x+1 by grind)
        grind
      · apply Classical.byContradiction
        intro bad
        have := Erdos188.OrderFacts.rule_mul_nonneg (show 0 ≤ x-y-1 by grind) (show 0 ≤ x-y+1 by grind)
        grind
    have a := Erdos188.OrderFacts.rule_sq_nonneg (a:=p.1.1-o.1)
    have b := Erdos188.OrderFacts.rule_sq_nonneg (a:=p.1.2-o.2)
    unfold sqd at d
    refine ⟨low _ _ (by grind),low _ _ (by grind),?_⟩
    rw [z]
    dsimp [Within]
    grind
  refine ⟨fun _ m => m.1,compact_of_bounded complete cl (o,(0,0)) 1 (by grind) bound,?_⟩
  intro f p l m k
  have z := point_continuity o (Y:=fun n => (f n).1) (p:=p.1) l.x l.y
  exact (z.below _ k.2).map (fun n q => ⟨m n,q⟩)

noncomputable def member (A : State R → Prop) (x : State R) : Bool := by
  classical
  exact decide (A x)

omit [Field R] [LinearOrder R] [IsStrictOrderedRing R] in
theorem member_true : member H p = true ↔ H p := by
  classical
  unfold member
  exact decide_eq_true_iff

theorem member_stable (co : CompactOpenIn S H) : StableOn S (member H) := by
  intro f p l m h
  by_cases k : H p
  · exact (co.rel _ _ l h k).map fun _ y => (member_true.mpr y).trans (member_true.mpr k).symm
  · apply (complement_open co.compact.closed p k _ l).map
    intro n y
    apply Bool.eq_iff_iff.mpr
    rw [member_true,member_true]
    exact iff_of_false y k

theorem projected_stable (co : CompactOpenIn (PointCarrier C) H)
    (on : ∀ x, S x → C (markAt x j)) :
    StableOn S (fun p => member H (focus j p)) := by
  intro s p l n k
  exact member_stable co _ _ (focus_lim l j) ⟨on _ n,rfl⟩ (fun i => ⟨on _ (k i),rfl⟩)

theorem Fiber.on_piece (h : Fiber C K L p q)
    (shared : Shared L j) (on : ∀ x, K x → C (markAt x j))
    (co : CompactOpenIn (PointCarrier C) H) :
    H (focus j p) ↔ H (focus j q) := by
  let u : Level C K L := ⟨_,projected_stable co on, fun T t =>
    projected_stable co (fun x m => m.2 _ (shared T t))⟩
  exact member_true.symm.trans ((Bool.eq_iff_iff.mp (h.2 u)).trans member_true)

/-- The conditioned coordinates actually lie in the same connected
    component, not merely in a fiber of pairwise distance signs. -/
theorem Fiber.physical (h : Fiber C K L p q) (kp : K p) (complete : Complete R)
    (cc : PointClosed C) (env : UnitEnvelope C O) (shared : Shared L j)
    (on : ∀ x, K x → C (markAt x j)) :
    PointLink C (markAt p j) (markAt q j) := by
  obtain ⟨Y,c,l⟩ := open_approx (basicScale complete) (env.dense _ (on _ kp))
  have near : sqd (markAt p j) (markAt p j) < 1 := by unfold sqd; grind
  obtain ⟨i,t⟩ := ((l.dist _).lim.below _ near).pick
  rw [sqd_symm] at t
  have ball := ball_compact complete env cc (c i)
  have m : BallCarrier C (Y i) (focus j p) := ⟨⟨on _ kp,rfl⟩,t⟩
  refine ⟨_,ClassAt.connected complete ball.compact m,fun _ k => ball.inside _ k.mem,
    fun _ _ => .here m,?_⟩
  intro r a
  have sub : CompactOpenIn (BallCarrier C (Y i)) (Reach (BallCarrier C (Y i)) (focus j p) r) :=
    ⟨fun _ k => k.mem,Reach.compact ball.compact a,Reach.open_in a⟩
  exact (h.on_piece shared on (ball.trans sub)).mp (.here m)

theorem linked_focus {T : List Nat} (h : Linked (Carrier C T) p q) (m : j ∈ T) :
    PointLink C (markAt p j) (markAt q j) := by
  obtain ⟨A,a,b,c,d⟩ := h
  refine ⟨imageOf (focus j) A,?_,?_,⟨_,c,rfl⟩,⟨_,d,rfl⟩⟩
  · rintro U V hu hv cover sep _ _ ⟨p,mp,rfl⟩ ⟨q,mq,rfl⟩ u v
    exact a (fun x => U (focus j x)) (fun x => V (focus j x))
      (fun _ x _ s => hu _ x _ (focus_lim s j)) (fun _ x _ s => hv _ x _ (focus_lim s j))
      (fun _ x => cover _ ⟨_,x,rfl⟩) (fun _ x => sep _ ⟨_,x,rfl⟩) _ _ mp mq u v
  · rintro _ ⟨x,y,rfl⟩
    exact ⟨(b x y).2 _ m,rfl⟩

variable {a b z : Pt R}

omit [IsStrictOrderedRing R] in
theorem PointLink.symm (h : PointLink C a b) : PointLink C b a := by
  obtain ⟨S,h,u,v,w⟩ := h
  exact ⟨S,h,u,w,v⟩

omit [IsStrictOrderedRing R] in
theorem PointLink.trans (h : PointLink C a b) (k : PointLink C b z) :
    PointLink C a z := by
  obtain ⟨A,ja,sa,m,n⟩ := h
  obtain ⟨B,jb,sb,u,v⟩ := k
  refine ⟨fun p => A p ∨ B p,?_,fun p t => t.elim (sa p) (sb p),.inl m,.inr v⟩
  intro U V ou ov cover sep p q hp hq x y
  have i := ja U V ou ov (fun p e => cover p (.inl e)) (fun p e => sep p (.inl e))
  have j := jb U V ou ov (fun p e => cover p (.inr e)) (fun p e => sep p (.inr e))
  rcases cover _ (.inl n) with f|f
  · exact hq.elim (fun t => i _ _ n t f y) (fun t => j _ _ u t f y)
  · exact hp.elim (fun t => i _ _ t n x f) (fun t => j _ _ t u x f)

theorem PointLink.side (link : PointLink C a b) (env : UnitEnvelope C O) (ho : O o) :
    sqd a o < 1 ↔ sqd b o < 1 := by
  have one {x y : Pt R} (h : PointLink C x y) (k : sqd x o < 1) : sqd y o < 1 := by
    obtain ⟨A,j,w,u,v⟩ := h
    let U := fun p : State R => sqd p.1 o < 1
    let V := fun p : State R => 1 < sqd p.1 o
    have l : StateOpen U :=
      fun _ m s t => (point_continuity o (Y:=fun n => (s n).1) t.x t.y).below _ m
    have r : StateOpen V :=
      fun _ m s t => (point_continuity o (Y:=fun n => (s n).1) t.x t.y).above _ m
    have both p (m : A p) : U p ∨ V p := by
      have := env.excludes _ _ (w p m).1 ho
      unfold U V
      grind
    exact (both _ v).resolve_right (j U V l r both
      (fun _ _ lo hi => Std.lt_irrefl (Std.lt_trans lo hi)) _ _ u v k)
  exact ⟨one link,one link.symm⟩

theorem PointLink.no_straddle (h : PointLink C a b) (complete : Complete R)
    (env : UnitEnvelope C O) (cz : C z) (l : sqd a z < 1) (r : 1 < sqd b z) : False := by
  obtain ⟨Y,c,k⟩ := open_approx (basicScale complete) (env.dense _ cz)
  rw [sqd_symm] at l r
  obtain ⟨n,u,v⟩ := (((k.dist _).lim.below _ l).both ((k.dist _).lim.above _ r)).pick
  rw [sqd_symm] at u v
  exact Std.lt_irrefl (Std.lt_trans v ((h.side env (c n)).mp u))




end Erdos188.Mixed.Fibers

/-! Atomization of a possibly unbounded finitely additive charge
    once a small actual finite fiber has been obtained. -/
namespace Erdos188.Mixed.Fibers
open Coordinates Pivot Link Secants Erdos188.Charge


variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {Z K D H S Y : State R → Prop} {C O : Pt R → Prop} {L : List (List Nat)} {p q : State R}
variable {U X : Type} {s : Scheme U X} {code : Nat → U} {μ : U → Bool}
variable {j : Nat} {o : Pt R}

def HasBasis (K : State R → Prop) :=
  ∀ p, K p → ∀ V, StateOpen V → V p → ∃ B : Piece K, B.val p ∧ ∀ x, B.val x → V x

theorem chart_basis (c : Chart s R) (μ : U → Bool) : HasBasis (c.Z μ) := by
  intro p m V op v
  obtain ⟨t,h,e⟩ := c.basis p m.1 m.2.1 V op v
  let B := fun x => c.Z μ x ∧ s.mem t (c.toLift x)
  have here : c.here t := by
    intro x k
    obtain ⟨q,j,_,r⟩ := e x k
    exact ⟨q,j,r⟩
  have sub (x) (y : B x) : V x := by
    obtain ⟨q,j,l,r⟩ := e _ y.2
    exact (c.inj q x j y.1.1 ⟨t,y.2⟩ r) ▸ l
  have cl : ClosedSet B := by
    intro f x l k
    have b := (c.testCompact t here).closed _ _ l (fun n => ⟨(k n).1.1,(k n).2⟩)
    exact ⟨c.closed_support μ _ _ b.1 l (fun n => (k n).1),b.2⟩
  have compact := (c.testCompact t here).subset cl (fun x b => ⟨b.1.1,b.2⟩)
  have rel : RelativeOpen (c.Z μ) B := by
    intro f x l y k
    apply (c.testOpen t f x l (fun n => ⟨(y n).1,(y n).2.1⟩) ⟨k.1.1,k.2⟩).map
    exact fun n a => ⟨y n,a.2⟩
  exact ⟨⟨B,fun _ h => h.1,compact,rel⟩,⟨m,h⟩,sub⟩

theorem base_inside (basis : HasBasis Z) (co : CompactOpenIn Z K) : HasBasis K := by
  intro p m V op v
  obtain ⟨B,h,e⟩ := basis p (co.inside p m) V op v
  let D := fun x => K x ∧ B.val x
  have cl : ClosedSet D := fun f x l k =>
    ⟨co.compact.closed _ _ l (fun n => (k n).1), B.property.compact.closed _ _ l (fun n => (k n).2)⟩
  have compact := co.compact.subset cl (fun x a => a.1)
  have rel : RelativeOpen K D := by
    intro f x l n k
    exact (B.property.rel f x l (fun i => co.inside _ (n i)) k.2).map fun i a => ⟨n i,a⟩
  exact ⟨⟨D,fun _ h => h.1,compact,rel⟩,⟨m,h⟩,fun _ w => e _ w.2⟩

theorem closed_list (F : List (State R)) : ClosedSet (fun x => x ∈ F) := by
  have closed (p : State R) : ClosedSet (fun x => x=p) := by
    intro s q l k
    have e : s = fun _ => p := funext k
    rw [e] at l
    exact l.unique (state_const p)
  have co := finite_closed F (fun p x => x=p) closed
  simpa using co

theorem avoid_list (basis : HasBasis K) (m : K p)
    (F : List (State R)) (n : p ∉ F) :
    ∃ B : Piece K, B.val p ∧ ∀ q ∈ F, ¬B.val q := by
  obtain ⟨B,w,k⟩ := basis _ m _ (complement_open (closed_list F)) n
  exact ⟨B,w,fun q a b => k q b a⟩

def clip (B A : Piece K) (b : Bool) : Piece K :=
  ⟨_,bit_clopen (member_stable A.property) b B.property⟩

theorem clip_true (B A : Piece K) (p : State R) :
    (clip B A true).val p ↔ B.val p ∧ A.val p := by
  change B.val p ∧ member A.val p = true ↔ _
  rw [member_true]

theorem clip_false (B A : Piece K) (p : State R) :
    (clip B A false).val p ↔ B.val p ∧ ¬A.val p := by
  change B.val p ∧ member A.val p = false ↔ _
  rw [←member_true (H:=A.val) (p:=p)]
  cases member A.val p <;> simp

variable {ν : Piece K → Bool}

theorem split_piece (h : PieceAdd ν) (B A : Piece K) :
    ν B = (ν (clip B A true) ^^ ν (clip B A false)) := by
  apply h
  · intro x; rw [clip_true,clip_false]; grind
  · intro x; rw [clip_true,clip_false]; grind

theorem clip_add (h : PieceAdd ν) (A : Piece K) :
    PieceAdd (fun B => ν (clip B A false)) := by
  intro U V W e m
  apply h
  · intro x; rw [clip_false,clip_false,clip_false,e]; grind
  · intro x; rw [clip_false,clip_false]; have := m x; grind

def OnList (ν : Piece K → Bool) (F : List (State R)) :=
  ∀ A : Piece K, ν A = true → ∃ x ∈ F, A.val x

omit [IsStrictOrderedRing R] in
theorem no_atom {F : List (State R)} (h : OnList ν F) (A : Piece K)
    (m : ∀ x ∈ F, ¬ A.val x) : ν A = false := by
  cases e : ν A
  · rfl
  · obtain ⟨x,i,k⟩ := h A e
    exact False.elim (m x i k)

theorem read_atom {F : List (State R)} (h : PieceAdd ν) (c : OnList ν (p::F))
    (A : Piece K) (ap : A.val p) (cut : ∀ x ∈ F, ¬A.val x) (B : Piece K) :
    ν (clip B A true) = (member B.val p && ν A) := by
  by_cases k : B.val p
  · rw [member_true.mpr k,Bool.true_and]
    have e := split_piece h A B
    have z := no_atom c (clip A B false) (by
      intro x w g
      rw [clip_false] at g
      rcases List.mem_cons.mp w with rfl|r
      · exact g.2 k
      · exact cut _ r g.1)
    have eq : clip A B true = clip B A true := by
      apply Subtype.ext
      funext x
      apply propext
      rw [clip_true,clip_true,and_comm]
    rw [z,eq,Bool.xor_false] at e
    exact e.symm
  · have z : member B.val p = false := by
      have := member_true (H:=B.val) (p:=p)
      cases e : member B.val p <;> grind
    rw [z,Bool.false_and]
    apply no_atom c
    intro x w g
    rw [clip_true] at g
    rcases List.mem_cons.mp w with rfl|r
    · exact k g.1
    · exact cut _ r g.2

noncomputable def parity (E : List (State R)) (A : State R → Prop) :=
  E.foldr (fun x b => member A x ^^ b) false

def Atomic (ν : Piece K → Bool) (E : List (State R)) :=
  ∀ B : Piece K, ν B = parity E B.val

theorem atomize (basis : HasBasis K) (F : List (State R)) (n : F.Nodup)
    (sub : ∀ x ∈ F, K x) (h : PieceAdd ν) (c : OnList ν F) :
    ∃ E, E.Sublist F ∧ Atomic ν E := by
  induction F generalizing ν with
  | nil =>
    refine ⟨[],.slnil,fun B => ?_⟩
    exact no_atom c B (by simp)
  | cons p F ih =>
    obtain ⟨nd,nF⟩ := List.nodup_cons.mp n
    obtain ⟨A,m,s⟩ := avoid_list basis (sub p (.head _)) F nd
    have carry : OnList (fun B => ν (clip B A false)) F := by
      intro B q
      obtain ⟨x,w,b⟩ := c _ q
      rw [clip_false] at b
      rcases List.mem_cons.mp w with rfl|e
      · exact False.elim (b.2 m)
      · exact ⟨x,e,b.1⟩
    obtain ⟨E,l,k⟩ := ih nF (fun x e => sub x (.tail _ e)) (clip_add h A) carry
    cases e : ν A
    · refine ⟨E,l.cons p,?_⟩
      intro B
      rw [split_piece h B A,read_atom h c A m s B,e,Bool.and_false,Bool.false_xor]
      exact k B
    · refine ⟨p::E,l.cons_cons p,?_⟩
      intro B
      have t : ν (clip B A false) = parity E B.val := k B
      rw [split_piece h B A,read_atom h c A m s B,e,Bool.and_true,t]
      rfl

section Parity
omit [Field R] [LinearOrder R] [IsStrictOrderedRing R]

theorem parity_cons (p : State R) (E : List (State R)) (A : State R → Prop) :
    parity (p::E) A = (member A p ^^ parity E A) := rfl

theorem parity_none {E : List (State R)} (h : ∀ x ∈ E, ¬H x) : parity E H = false := by
  induction E with
  | nil => rfl
  | cons p E ih =>
    rw [parity_cons,ih (fun _ e => h _ (.tail _ e)),Bool.xor_false]
    have a := h p (.head _)
    have b := member_true (H:=H) (p:=p)
    cases k : member H p <;> grind

theorem parity_hit {E : List (State R)} (h : parity E H = true) :
    ∃ x ∈ E, H x := by
  apply Classical.byContradiction
  intro no
  have e := parity_none (H:=H) (E:=E) (fun x m k => no ⟨x,m,k⟩)
  rw [e] at h
  contradiction

theorem parity_congr {E : List (State R)} (h : ∀ x ∈ E, H x ↔ S x) :
    parity E H = parity E S := by
  induction E with
  | nil => rfl
  | cons p E ih =>
    have a : member H p = member S p := by
      apply Bool.eq_iff_iff.mpr
      rw [member_true,member_true]
      exact h _ (.head _)
    rw [parity_cons,parity_cons,a,ih (fun _ z => h _ (.tail _ z))]

theorem parity_one {E : List (State R)} (nd : E.Nodup) (mp : p ∈ E)
    (h : ∀ x ∈ E, H x ↔ x=p) : parity E H = true := by
  induction E with
  | nil => contradiction
  | cons x E ih =>
    obtain ⟨n,u⟩ := List.nodup_cons.mp nd
    rw [parity_cons]
    rcases List.mem_cons.mp mp with rfl|m
    · rw [member_true.mpr ((h _ (.head _)).mpr rfl),
        parity_none (E:=E) (H:=H) (fun y my k => n (((h _ (.tail _ my)).mp k) ▸ my))]
      rfl
    · rw [ih u m (fun _ e => h _ (.tail _ e))]
      have e : x ≠ p := fun eq => n (eq.symm ▸ m)
      have k := h x (.head _)
      have a := member_true (H:=H) (p:=x)
      cases z : member H x <;> grind

theorem parity_filter (E : List (State R)) (S H : State R → Prop) :
    parity (E.filter (member S)) H = parity E (fun x => S x ∧ H x) := by
  induction E with
  | nil => rfl
  | cons p E ih =>
    rw [List.filter_cons,parity_cons]
    split
    · next h =>
      have m := member_true.mp h
      have e : member (fun x => S x ∧ H x) p = member H p :=
        Bool.eq_iff_iff.mpr (by rw [member_true,member_true]; exact and_iff_right m)
      rw [parity_cons,ih,e]
    · next h =>
      have e : member (fun x => S x ∧ H x) p = false := by
        have a := member_true (H:=fun x => S x ∧ H x) (p:=p)
        have m := member_true (H:=S) (p:=p)
        cases k : member (fun x => S x ∧ H x) p <;> grind
      rw [ih,e,Bool.false_xor]

theorem parity_length (E : List (State R)) :
    parity E (fun _ => True) = decide (E.length % 2 = 1) := by
  induction E with
  | nil => rfl
  | cons x E ih =>
    rw [parity_cons,member_true.mpr trivial,ih,List.length_cons]
    by_cases h : HMod.hMod E.length 2=1
    · have k : (E.length+1) % 2 ≠ 1 := by omega
      simp [h,k]
    · have k : (E.length+1) % 2 = 1 := by omega
      simp [h,k]

end Parity

structure Contacts (C : Pt R → Prop) (K : State R → Prop) (F : Frame R) : Prop where
  h : ∀ x, K x → C (site x F.mark F.H)
  n : ∀ x, K x → C (site x F.mark F.N)

structure LocalFrame (C : Pt R → Prop) (K : State R → Prop) (L : List (List Nat))
    (F : Frame R) : Prop extends Contacts C K F where
  shared : Shared L F.mark
  holds : ∀ x, K x → C (markAt x F.mark)
  rigid : RigidOn K F

variable {F G : Frame R}

theorem LocalFrame.freeze (d : LocalFrame C K L F) (env : UnitEnvelope C O)
    (units : ∀ x, K x → norm2 x.2 = 1) (p : State R) :
    Frozen C O (Fiber C K L p) F :=
  ⟨fun x a => units x a.1,fun x a => d.h x a.1,fun x a => d.n x a.1,
   fun _ _ m n => Fiber.common m n env d.shared d.holds,fun x y m n => d.rigid x y m.1 n.1⟩

structure Atoms (C : Pt R → Prop) (Z D : State R → Prop) (L : List (List Nat))
    (W : Piece K) (E : List (State R)) : Prop where
  nodup : E.Nodup
  small : E.length ≤ 16
  inside : ∀ x ∈ E, K x
  meet : ∃ x ∈ E, W.val x
  fixed : ∀ j, Shared L j → ∀ x y, x ∈ E → y ∈ E → PointLink C (markAt x j) (markAt y j)
  cuts : ∀ B : Piece K, Protected C Z D L B → parity E B.val = false

theorem conditioned_atoms (complete : Complete R) (env : UnitEnvelope C O)
    (cc : PointClosed C) (basis : HasBasis K) {W : Piece K}
    (fixed : Conditioned C Z D L W ν p) (ff : LocalFrame C K L F) (gg : LocalFrame C K L G)
    (ne : F.mark ≠ G.mark) (units : ∀ x, K x → norm2 x.2 = 1)
    (car : ∀ j, Shared L j → ∀ x, K x → C (markAt x j)) :
    ∃ E, Atoms C Z D L W E := by
  obtain ⟨A,n,len,h⟩ := at_most_sixteen (ff.freeze env units p) (gg.freeze env units p)
    ne complete env
  have carried : OnList ν A := by
    intro t y
    obtain ⟨x,m,f⟩ := fixed.carried t y
    exact ⟨x,(h x).mpr f,m⟩
  obtain ⟨E,sub,read⟩ := atomize basis A n (fun x m => ((h x).mp m).1) fixed.add carried
  have f (x) (m : x ∈ E) := (h x).mp (sub.subset m)
  have kp := W.property.inside _ fixed.base
  refine ⟨E,n.sublist sub,Nat.le_trans sub.length_le len,fun x m => (f x m).1,
    parity_hit ((read W).symm.trans fixed.odd),?_,?_⟩
  · intro j m x y a b
    have linked (z) (w : z ∈ E) := (f z w).physical kp complete cc env m (car j m)
    exact (linked _ a).symm.trans (linked _ b)
  · exact fun B prot => (read B).symm.trans (fixed.kills _ prot)



end Erdos188.Mixed.Fibers

/-! A conditional charge, on its own genuine support, obtained without
    any countable additivity or finite variation. The smaller domain
    prevents truncation at the boundary of a conditioning block. -/
namespace Erdos188.Pure.Angular
open Erdos188.Mixed Erdos188.Mixed.Coordinates Erdos188.Mixed.Pivot Erdos188.Mixed.Link
open Erdos188.Mixed.Secants Erdos188.Mixed.Fibers Erdos188.Charge


variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {Z K D H S Y : State R → Prop} {C O : Pt R → Prop} {L : List (List Nat)} {p q : State R}
variable {U X : Type} {s : Scheme U X} {code : Nat → U} {μ : U → Bool}

def whole (co : CompactSet K) : Piece K :=
  ⟨K,fun _ h => h,co,fun _ _ _ k _ => ⟨0,fun n _ => k n⟩⟩

variable {enum : Nat → Piece K}

theorem compact_tests (C : Pt R → Prop) (L : List (List Nat)) (co : CompactSet K)
    (onto : ∀ A, ∃ n, enum n=A) : TestSpace (fiberScheme C L enum) enum := by
  refine ⟨onto,fiber_compact C L enum,?_,?_⟩
  · exact fun A B => ⟨clip A B false,clip_false _ _⟩
  · intro A B
    let W := whole co
    refine ⟨clip W (clip (clip W A false) B false) false,?_⟩
    intro x
    change (clip W (clip (clip W A false) B false) false).val x ↔ A.val x ∨ B.val x
    rw [clip_false,clip_false,clip_false]
    have a : A.val x → W.val x := A.property.inside _
    have b : B.val x → W.val x := B.property.inside _
    grind

def localChart (C : Pt R → Prop) (L : List (List Nat)) (co : CompactSet K)
    (basis : HasBasis K) (enum : Nat → Piece K) :
    Chart (fiberScheme C L enum) R where
  D _ := True
  toLift := id
  dom := fun _ _ _ _ => ⟨0,fun _ _ => trivial⟩
  inj := fun _ _ _ _ _ e => e
  closed := by
    intro f x _ l k
    refine ⟨trivial,whole co,co.closed f x l ?_⟩
    intro n
    obtain ⟨A,h⟩ := (k n).2
    exact A.property.inside _ h
  testOpen := by
    intro A f x l h a
    have m n : K (f n) := by
      obtain ⟨B,b⟩ := (h n).2
      exact B.property.inside _ b
    exact (A.property.rel _ _ l m a.2).map fun _ b => ⟨trivial,b⟩
  testCompact := by
    intro A _
    apply A.property.compact.subset _ (fun _ a => a.2)
    exact fun f x l h => ⟨trivial,A.property.compact.closed _ _ l (fun n => (h n).2)⟩
  basis := by
    rintro x _ ⟨A,a⟩ V op v
    obtain ⟨B,b,h⟩ := basis x (A.property.inside _ a) V op v
    exact ⟨B,b,fun y m => ⟨y,trivial,h _ m,rfl⟩⟩

def inner (D Z K : State R → Prop) (x : State R) := D x ∧ (Z x → K x)

omit [IsStrictOrderedRing R] in
theorem inner_open (op : StateOpen D) (cl : ClosedIn D Z) (co : CompactOpenIn Z K) :
    StateOpen (inner D Z K) := by
  intro x a f l
  apply (op _ a.1 _ l).both
  apply tail_of_no_subseq
  intro σ r k
  have zz n : Z (f (σ n)) := Classical.byContradiction fun e =>
    k n (fun z => False.elim (e z))
  obtain ⟨n,b⟩ := (co.rel _ x (l.subseq r) zz (a.2 (cl _ _ a.1 (l.subseq r) zz))).pick
  exact k n (fun _ => b)

structure Supported (C : Pt R → Prop) (L : List (List Nat)) (D Y : State R → Prop)
    (ν : (State R → Prop) → Bool) : Prop where
  live : ∃ x, Y x
  dom : StateOpen D
  inside : ∀ x, Y x → D x
  compact : CompactSet Y
  basis : HasBasis Y
  on : ∀ T ∈ L, ∀ z, Y z → Carrier C T z
  kills : ∀ T ∈ L, KillsCuts D Y (Carrier C T) ν
  support : ∀ x, Y x → SupportAt Y ν x
  add : LocalAdd Y ν

theorem derive_support (complete : Complete R) (op : StateOpen D) (cl : ClosedIn D Z)
    (inside : ∀ x, Z x → D x) (co : CompactOpenIn Z K) (basis : HasBasis K)
    (onto : ∀ A, ∃ n, enum n = A) (on : ∀ T ∈ L, ∀ z, Z z → Carrier C T z)
    {W : Piece K} {a : Piece K → Bool}
    (cond : Conditioned C Z D L W a p) :
    ∃ Y ν, Supported C L (inner D Z K) Y ν ∧ ∀ x, Y x → Fiber C K L p x := by
  let t := fiberScheme C L enum
  let c := localChart C L co.compact basis enum
  let Y := c.Z a
  have sys : TestSpace t enum := compact_tests C L co.compact onto
  have add : t.Additive a := fun A B E j => cond.add A B E j.1 j.2
  have sub (x) (m : Y x) : K x := by
    obtain ⟨A,h⟩ := m.2.1
    exact A.property.inside _ h
  have fib (x) (m : Y x) : Fiber C K L p x := by
    refine ⟨sub _ m,?_⟩
    intro u
    let A : Piece K := ⟨_,bit_clopen u.localK (u.f x) (whole co.compact).property⟩
    obtain ⟨B,odd,b⟩ := m.2.2 A ⟨sub _ m,rfl⟩
    obtain ⟨y,h,v⟩ := cond.carried B odd
    exact (v.2 u).trans (b y h).2
  obtain ⟨z,_,e⟩ := carried sys add _ cond.odd
  refine ⟨Y,c.charge a,⟨⟨z,trivial,e⟩,inner_open op cl co,
    fun x m => ⟨inside _ (co.inside x (sub _ m)),fun _ => sub _ m⟩,
    co.compact.subset (fun f q l n => c.closed_support _ f q trivial l n) sub,
    chart_basis c a,fun T m x y => on T m _ (co.inside x (sub _ y)),?_,
    fun _ m => c.support m,chart_add c complete sys add⟩,fib⟩
  intro T h H k d
  have q : CompactOpenIn K (fun x => K x ∧ H x) := by
    refine ⟨fun _ m => m.1,co.compact.subset ?_ (fun _ m => m.1),?_⟩
    · exact fun f x l m => ⟨co.compact.closed _ _ l (fun i => (m i).1),
        k.compact.closed _ _ l (fun i => (m i).2)⟩
    · intro f x l m b
      exact (k.rel _ _ l (fun i => on T h _ (co.inside _ (m i))) b.2).map fun i w => ⟨m i,w⟩
  let B : Piece K := ⟨_,q⟩
  have protect : Protected C Z D L B :=
    ⟨T,h,H,k,fun x r => (d x r).1,fun x z => ⟨And.right,fun r => ⟨(d x r).2 z,r⟩⟩⟩
  have rep : c.represents a B (fun x => Y x ∧ H x) := by
    intro x ess
    constructor
    · exact fun b => ⟨x,⟨⟨trivial,ess⟩,b.2⟩,rfl⟩
    · rintro ⟨y,b,rfl⟩
      exact ⟨sub _ b.1,b.2⟩
  rw [c.charge_read sys add rep]
  exact cond.kills B protect

theorem support_in_patch (c : Chart s R) (complete : Complete R) (sys : TestSpace s code)
    (add : s.Additive μ) (env : UnitEnvelope C O)
    (on : ∀ T ∈ L, ∀ z, c.Z μ z → Carrier C T z)
    (cuts : ∀ T ∈ L, KillsCuts c.D (c.Z μ) (Carrier C T) (c.charge μ))
    (V : State R → Prop) (op : StateOpen V) (zp : c.Z μ p) (vp : V p) :
    ∃ Y D ν, Supported C L D Y ν ∧
      (∀ x, Y x → c.Z μ x ∧ V x) ∧
      ∀ j, Shared L j → (∀ x, c.Z μ x → C (markAt x j)) →
        ∀ x y, Y x → Y y → SameAt O j x y := by
  obtain ⟨K,k,sub,h⟩ := (c.support zp).2 V op vp
  obtain ⟨a,x,fixed⟩ := local_condition c complete sys k L (whole k.compact) h add cuts
  obtain ⟨enum,onto⟩ := countable_pieces c complete sys k
  obtain ⟨Y,ν,b,f⟩ := derive_support complete c.dom (c.closed_support μ) (fun _ a => a.1)
    k (base_inside (chart_basis c μ) k) (enum:=enum) onto on fixed
  exact ⟨Y,_,ν,b,fun x m => ⟨k.inside _ (f x m).1,sub _ (f x m).1⟩,
    fun j shared live x y u v => Fiber.common (f _ u) (f _ v) env shared
      (fun z m => live z (k.inside _ m))⟩

variable {ν : (State R → Prop) → Bool}

theorem Supported.planes (sup : Supported C L D Y ν) (complete : Complete R)
    (cc : PointClosed C) (m : Y p)
    (no : (∀ T ∈ L, ∃ S, UnitArm C p T S) → False) :
    ∀ V, StateOpen V → V p → ∃ q, Y q ∧ V q ∧ q ≠ p := by
  intro V op v
  apply Classical.byContradiction
  intro bad
  apply no
  intro T h
  exact arm_of_isolated complete cc (fun _ _ _ l z => sup.compact.closed _ _ l z)
    (sup.on T h) (sup.kills T h) (sup.support p m) (intersect_open sup.dom op)
    ⟨sup.inside p m,v⟩ (fun _ b => b.1)
    (fun x a b => Classical.byContradiction (fun n => bad ⟨x,a,b.2,n⟩))




end Erdos188.Pure.Angular



/-! Two physical mirror normals at the same retained pure mark force
    a local angular order on a conditioned support. -/
namespace Erdos188.Pure.Angular
open Erdos188.Mixed Erdos188.Mixed.Coordinates Erdos188.Mixed.Pivot Erdos188.Mixed.Link
open Erdos188.Mixed.Secants Erdos188.Mixed.Fibers Erdos188.Charge


variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {Z K D H S Y : State R → Prop} {C O : Pt R → Prop} {L : List (List Nat)} {p q : State R}
variable {U X : Type} {s : Scheme U X} {code : Nat → U} {μ : U → Bool}
variable {N M : Pt R} {i j : Nat} {r : R} {e f : Bool}

def ClosedChoice (K : State R → Prop) (i : Nat) (N : Pt R) (b : Bool) (p : State R) :=
  ∀ x, K x → OneSide b (sqd (markAt x i) (site p i N))

theorem closed_choice (K : State R → Prop) (i : Nat) (N : Pt R) (b : Bool) :
    ClosedSet (ClosedChoice K i N b) := by
  intro g z h m x a
  have e := distance_site h i N (markAt x i)
  apply Classical.byContradiction
  intro no
  dsimp [OneSide] at no
  cases b
  · obtain ⟨n,k⟩ := (e.above 1 (by grind)).pick
    exact Std.lt_irrefl (Std.lt_of_lt_of_le k (m n x a))
  · obtain ⟨n,k⟩ := (e.below 1 (by grind)).pick
    exact Std.lt_irrefl (Std.lt_of_le_of_lt (m n x a) k)

theorem paired_patch (complete : Complete R) (env : UnitEnvelope C O)
    (same : ∀ x y, Y x → Y y → SameAt O i x y)
    (u : Patch Y) (active : ∀ p, Y p → u.dom p → C (site p i N)) :
    ∃ b : Patch Y, Refines b u ∧ PairedOn b ⟨i,N⟩ := by
  obtain ⟨s,_,v,ref,side⟩ := patch_finite u [true,false] (ClosedChoice Y i N)
    (closed_choice _ _ _) (by
      intro p y d
      exact ⟨long Y p i N,by cases long Y p i N <;> decide,
        fun _ m => side_choice complete env same (active p y d) m⟩)
  refine ⟨v,ref,?_⟩
  intro p q a b c d
  have x := side p a b q c
  have y := side q c d p a
  cases s
  · exact .inr ⟨x,y⟩
  · exact .inl ⟨x,y⟩

/-- The sign of the horizontal half-offset equals the product of
    the normal type and the mirror side. -/
def arrow (r : R) (e n : Bool) := normal r (e != n) e

theorem arrow_free {v a : Pt R} (u : norm2 v = 1) (rs : r^2=3)
    (h : dot a (spin v (arrow r e false)) = 0)
    (m : dot a (spin v (arrow r f true)) = 0) : norm2 a = 0 := by
  have both : dot a v = 0 ∧ r * wedge v a = 0 := by
    cases e <;> cases f <;> dsimp [dot,wedge,spin,arrow,normal] at * <;> grind
  exact dot_wedge _ _ u both.1 ((Erdos188.OrderFacts.rule_of_mul_eq_zero both.2).resolve_left (by grind))

theorem lock_radius (complete : Complete R) (u : norm2 p.2 = 1) (rs : r^2=3)
    (i : Nat) (e f : Bool) : ∃ ε, 0 < ε ∧ ∀ x y, Close ε p x → Close ε p y →
      norm2 x.2=1 → norm2 y.2=1 → Paired x y i (arrow r e false) →
      Paired x y i (arrow r f true) → markAt x i = markAt y i := by
  let d := basicScale complete
  apply Classical.byContradiction
  intro fail
  let Bad := fun n (x y : State R) =>
    Close (d.val n) p x ∧ Close (d.val n) p y ∧ norm2 x.2 = 1 ∧ norm2 y.2 = 1 ∧
    Paired x y i (arrow r e false) ∧ Paired x y i (arrow r f true) ∧ markAt x i ≠ markAt y i
  have pick n : ∃ z : State R × State R, Bad n z.1 z.2 := by
    apply Classical.byContradiction
    intro no
    apply fail
    refine ⟨_,d.pos n,?_⟩
    intro x y a b c j m w
    exact Classical.byContradiction fun h => no ⟨(x,y),a,b,c,j,m,w,h⟩
  let P n := (Classical.choose (pick n)).1
  let Q n := (Classical.choose (pick n)).2
  have data n : Bad n (P n) (Q n) := Classical.choose_spec (pick n)
  have l := (state_const p).transfer (u:=P) d.null fun n => (data n).1
  have g := (state_const p).transfer (u:=Q) d.null fun n => (data n).2.1
  have ne (n) : focus i (P n) ≠ focus i (Q n) :=
    fun w => (data n).2.2.2.2.2.2 (congrArg Prod.fst w)
  obtain ⟨σ,hσ,t,a,b,h⟩ := normalize_pair complete (focus_lim l _) (focus_lim g _) ne
  have pu n := (data (σ n)).2.2.1
  have qu n := (data (σ n)).2.2.2.1
  have m := focus_zero h (l.subseq hσ) (g.subseq hσ) pu qu
    (normal_data rs (e != false) e).1 (fun n => (data (σ n)).2.2.2.2.1)
  have k := focus_zero h (l.subseq hσ) (g.subseq hσ) pu qu
    (normal_data rs (f != true) f).1 (fun n => (data (σ n)).2.2.2.2.2.1)
  have z := arrow_free (e:=e) (f:=f) u rs m k
  have x := jet_const_rate h.step.fst (by intro n; dsimp [minus,focus]; grind)
  have y := jet_const_rate h.step.snd (by intro n; dsimp [minus,focus]; grind)
  have w := h.unit
  unfold sphere at w
  unfold norm2 at z
  grind

theorem pair_at_lock (h : markAt p i = markAt q i)
    (u : norm2 p.2=1) (v : norm2 q.2=1) (s : norm2 N=1) : Paired p q i N := by
  have x := spin_norm u s
  have y := spin_norm v s
  left
  unfold site
  rw [h]
  dsimp [sqd,plus,norm2] at x y ⊢
  grind

theorem directed_patch (complete : Complete R) (env : UnitEnvelope C O)
    (rs : r^2=3) (units : ∀ x, Y x → norm2 x.2=1)
    (same : ∀ x y, Y x → Y y → SameAt O i x y)
    (a : ∀ x, Y x → C (site x i (arrow r e false)))
    (b : ∀ x, Y x → C (site x i (arrow r f true)))
    (u : Patch Y) :
    ∃ v : Patch Y, Refines v u ∧
      Directed (fun x => Y x ∧ v.dom x) v.center.2 i r := by
  obtain ⟨w,hw,m⟩ := paired_patch complete env same u (fun x y _ => a x y)
  obtain ⟨z,hz,n⟩ := paired_patch complete env same w (fun x y _ => b x y)
  obtain ⟨ε,ep,l⟩ := lock_radius complete (units _ z.mem) rs i e f
  let A := fun x => (Y x ∧ z.dom x) ∧ Close ε z.center x
  let M := normal r true true
  have normM := normal_data rs true true
  have data : PinData A i i (1,0) M := by
    refine ⟨fun _ h => units _ h.1.1,by dsimp [norm2]; grind,rfl,normM.1,normM.2,?_⟩
    intro x y k s
    have ux := units x k.1.1
    have uy := units y s.1.1
    have eq := l _ _ k.2 s.2 ux uy
      (m x y k.1.1 (hz x k.1.2) s.1.1 (hz y s.1.2))
      (n x y k.1.1 k.1.2 s.1.1 s.1.2)
    exact ⟨pair_at_lock eq ux uy (by dsimp [norm2]; grind),pair_at_lock eq ux uy normM.1⟩
  obtain ⟨δ,dp,d⟩ := support_secants complete rs data
    (show A z.center from ⟨⟨z.mem,z.inc⟩,Close.self _ ep⟩)
  let v : Patch Y := ⟨_,intersect_open (intersect_open z.op (close_open _ ε)) (close_open _ δ),
    z.center,z.mem,⟨z.inc,Close.self _ ep⟩,Close.self _ dp⟩
  have incl (x) (m : Y x ∧ v.dom x) : A x ∧ Close δ z.center x :=
    ⟨⟨⟨m.1,m.2.1.1⟩,m.2.1.2⟩,m.2.2⟩
  exact ⟨v,fun x h => hw _ (hz _ h.1.1),fun _ h => units _ h.1,
    fun x y s t => d.cmp _ _ (incl x s) (incl y t)⟩



end Erdos188.Pure.Angular



/-! Ordered-angle links in the three physical carriers through a pure
    mark. Every link misses one of the two cuts of an odd interval. -/
namespace Erdos188.Pure.Angular
open Erdos188.Mixed Erdos188.Mixed.Coordinates Erdos188.Mixed.Pivot Erdos188.Mixed.Link
open Erdos188.Mixed.Secants Erdos188.Mixed.Fibers Erdos188.Charge


variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {Z K D H S Y : State R → Prop} {C O : Pt R → Prop} {L : List (List Nat)} {p q : State R}
variable {U X : Type} {s : Scheme U X} {code : Nat → U} {μ : U → Bool}
open Erdos188.Incidence
open Erdos188.Pure.Coordinates (physicalMarks)

variable {i j c d o : Nat} {r : R} {e f : Bool} {v : Pt R} {k : Kind}
variable {ν : (State R → Prop) → Bool}

def slot (o j : Nat) := 2*j+o

def row (k : Kind) (d : Nat) := physical (pureTag k d)
def circle (k : Kind) (c : Nat) := (Erdos188.Pure.retained c).map (row k)

theorem row_mem (hk : k ≠ .mixed) (hd : d<4) (hj : j<4) (ne : j≠d) :
    slot (Link.parity k) j ∈ row k d :=
  (pureTag_spec k hk hd).2 _ (List.mem_map.mpr ⟨j,Erdos188.Pure.kept.mpr ⟨hj,ne⟩,rfl⟩)

theorem circle_mem (hd : d<4) (ne : d≠c) : row k d ∈ circle k c :=
  List.mem_map.mpr ⟨d,Erdos188.Pure.kept.mpr ⟨hd,ne⟩,rfl⟩

theorem circle_shared (hk : k ≠ .mixed) (hc : c<4) :
    Shared (circle k c) (slot (Link.parity k) c) := by
  intro T h
  obtain ⟨d,g,rfl⟩ := List.mem_map.mp h
  obtain ⟨a,b⟩ := Erdos188.Pure.kept.mp g
  exact row_mem hk a hc (Ne.symm b)

theorem slot_small (k : Kind) (hj : j < 4) : slot (Link.parity k) j < 9 := by
  unfold slot Link.parity; split <;> omega

theorem slot_ne (o : Nat) (ne : i ≠ j) : slot o i ≠ slot o j := by
  unfold slot; omega

theorem circle_cover (env : UnitEnvelope C O) (u : norm2 p.2=1) (o : Nat) (r : R) :
    ∃ j<4, ∃ b, C (site p (slot o j) (normal r b true)) := by
  obtain ⟨m,h,g⟩ := env.cover (site p o (normal r true true)) p.2 u
  let j := m/2
  have hj : j<4 := by unfold j; omega
  rcases (show m=2*j ∨ m=2*j+1 by unfold j; omega) with a|a
  · refine ⟨j,hj,true,?_⟩
    rw [a] at g
    have eq : window (site p o (normal r true true)) p.2 (2*j) =
        site p (slot o j) (normal r true true) := by
      apply Prod.ext <;> dsimp [slot,site,markAt,plus,window] <;>
        rw [Erdos188.OrderFacts.rule_natCast_add] <;> grind
    rwa [eq] at g
  · refine ⟨j,hj,false,?_⟩
    rw [a] at g
    have eq : window (site p o (normal r true true)) p.2 (2*j+1) =
        site p (slot o j) (normal r false true) := by
      apply Prod.ext <;> dsimp [slot,site,markAt,plus,window,normal,spin] <;>
        rw [Erdos188.OrderFacts.rule_natCast_succ,Erdos188.OrderFacts.rule_natCast_add] <;> grind
    rwa [eq] at g

theorem other_contact (complete : Complete R) (env : UnitEnvelope C O)
    (cc : PointClosed C) (u : norm2 p.2=1) (sq : r^2=3) (_hc : c<4)
    (live : C (markAt p (slot o c))) :
    ∃ j<4, j ≠ c ∧ ∃ b, C (site p (slot o j) (normal r b true)) := by
  obtain ⟨A,a,l⟩ := open_approx (basicScale complete) (env.dense _ live)
  let w := markAt p (slot o c)
  let Q := fun n => (plus p.1 (minus (A n) w),p.2)
  have near : StateLim Q p := by
    refine ⟨?_,?_,Lim.const _,Lim.const _⟩
    · have m := (Lim.const p.1.1).add (l.fst.lim.sub (Lim.const w.1))
      rw [show p.1.1 + ((markAt p (slot o c)).1 - w.1) = p.1.1 by dsimp [w]; grind] at m
      exact m
    · have m := (Lim.const p.1.2).add (l.snd.lim.sub (Lim.const w.2))
      rw [show p.1.2 + ((markAt p (slot o c)).2 - w.2) = p.1.2 by dsimp [w]; grind] at m
      exact m
  apply Classical.byContradiction
  intro bad
  have misses : Tail (fun n => ∀ j<4, ∀ b, ¬C (site (Q n) (slot o j) (normal r b true))) := by
    apply tail_all
    intro j hj
    apply bool_tail
    intro b
    by_cases ne : j=c
    · subst j
      refine ⟨0,fun n _ h => env.excludes _ _ h (a n) ?_⟩
      have m := spin_norm u (normal_data sq b true).1
      dsimp [sqd,site,Q,plus,minus,w,markAt,window,norm2] at m ⊢
      grind
    · apply tail_of_no_subseq
      intro σ late yes
      have m := site_lim (near.subseq late) (slot o j) (normal r b true)
      exact bad ⟨j,hj,ne,b,cc _ _ m.1 m.2 (fun i => Classical.byContradiction (yes i))⟩
  obtain ⟨n,x⟩ := misses.pick
  obtain ⟨j,h,b,z⟩ := circle_cover (p:=Q n) env u o r
  exact x j h b z

def Alone (K : State R → Prop) (C : Pt R → Prop) (k : Kind) (c : Nat) :=
  ∀ x y, K x → K y → x ≠ y → ∃ j<4, ∀ d<4, d≠c →
    Linked (Carrier C (row k d)) x y → d=j

theorem unique_gap (complete : Complete R) (env : UnitEnvelope C O)
    (cc : PointClosed C) (hk : k ≠ .mixed) (sq : r^2=3) (hc : c<4)
    (live : C (markAt p (slot (Link.parity k) c))) (u : norm2 p.2=1)
    (cmp : Controls v p q (slot (Link.parity k) c) r) :
    ∃ j<4, ∀ d<4, d≠c → Linked (Carrier C (row k d)) p q → d=j := by
  let o := Link.parity k
  let i := slot o c
  obtain ⟨s⟩ := root_exists complete
  let t := basicScale complete
  let V := turnDir t s p.2
  let P := fun n => pivotAt p i (V n)
  obtain ⟨jet,unit⟩ := turn_data t s u
  have all : Tail (fun n => ∀ j<4, j ≠ c → ∀ b,
      Straddled (site (P n) (slot o j) (normal r b true))
        (markAt p (slot o j)) (markAt q (slot o j))) := by
    apply tail_all
    intro j hj
    by_cases eq : j=c
    · exact ⟨0,fun _ _ ne => False.elim (ne eq)⟩
    · have z : Tail (fun n => ∀ b,
          Straddled (site (P n) (slot o j) (normal r b true))
            (markAt p (slot o j)) (markAt q (slot o j))) := by
        apply bool_tail
        intro b
        exact turn_straddles u (normal_data sq b true).1
          (cmp.2 _ (slot_small k hj) (slot_ne o eq) b true) jet
      exact z.map fun _ k _ => k
  obtain ⟨n,h,z⟩ := (unit.both all).pick
  have fixed : markAt (P n) (slot o c) = markAt p (slot o c) := by
    apply Prod.ext <;> dsimp [P,pivotAt,markAt,window,i] <;> grind
  obtain ⟨j,hj,ne,b,yes⟩ := other_contact (p:=P n) (o:=o) complete env cc h sq hc
    (by rw [fixed]; exact live)
  refine ⟨j,hj,?_⟩
  intro d hd _ link
  exact Classical.byContradiction fun no =>
    no_straddle_unit complete env link (row_mem hk hd hj (Ne.symm no)) yes (z j hj ne b)

theorem unique_link (complete : Complete R) (env : UnitEnvelope C O)
    (cc : PointClosed C) (hk : k ≠ .mixed) (sq : r^2=3) (hc : c<4)
    (live : ∀ x, K x → C (markAt x (slot (Link.parity k) c)))
    (direct : Directed K v (slot (Link.parity k) c) r) : Alone K C k c := by
  intro x y a b ne
  by_cases le : height v x ≤ height v y
  · exact unique_gap complete env cc hk sq hc (live _ a) (direct.units _ a) (direct.cmp _ _ a b ne le)
  obtain ⟨j,h,m⟩ := unique_gap complete env cc hk sq hc (live _ b) (direct.units _ b)
    (direct.cmp _ _ b a (Ne.symm ne) (by grind))
  refine ⟨j,h,?_⟩
  rintro d hd e ⟨W,w,f,l,t⟩
  exact m _ hd e ⟨W,w,f,t,l⟩



variable {B : State R → Prop} {g : State R → R}

def Clear (K : State R → Prop) (C : Pt R → Prop) (k : Kind) (c : Nat) (g : State R → R) :=
  ∀ d<4, d≠c → ∀ x y z, K x → K y → K z →
    Linked (Carrier C (row k d)) x z → g x < g y → g y < g z → False

def Both (C : Pt R → Prop) (o : Nat) (r : R) (p : State R) :=
  ∀ j<4, ∀ e, ∃ b, C (site p (slot o j) (normal r b e))

theorem no_middle (complete : Complete R) (env : UnitEnvelope C O)
    (hk : k≠.mixed) (all : ∀ x, K x → Both C (Link.parity k) r x)
    (direct : Directed K v (slot (Link.parity k) c) r) :
    Clear K C k c (height v) := by
  intro d hd _ x y z a b m l u w
  obtain ⟨j,hj,ne,other⟩ : ∃ j<4, j≠c ∧ j≠d := by
    by_cases s : 0=c ∨ 0=d
    · by_cases t : 1=c ∨ 1=d
      · exact ⟨2,by omega,by omega,by omega⟩
      · exact ⟨1,by omega,by omega,by omega⟩
    · exact ⟨0,by omega,by omega,by omega⟩
  obtain ⟨f,h⟩ := all y b j hj true
  have h₁ := direct.cmp x y a b (by intro e; subst y; exact Std.lt_irrefl u) (Std.le_of_lt u)
  have h₂ := direct.cmp y z b m (by intro e; subst z; exact Std.lt_irrefl w) (Std.le_of_lt w)
  exact no_straddle_unit complete env l (row_mem hk hd hj other) h
    (middle_straddle (h₁.2 _ (slot_small k hj) (slot_ne _ ne) f true)
      (h₂.2 _ (slot_small k hj) (slot_ne _ ne) f true))

theorem one_exit (inj : StrictOrder K g) (cv : OrderConvex g K B)
    (sub : ∀ z, B z → K z) (miss : Alone K C k c) :
    ∃ j<4, ∀ d<4, d≠c → ∀ x y,
      Crossing K g B x y → Linked (Carrier C (row k d)) x y → d=j := by
  by_cases h : ∃ p q, Crossing K g B p q
  · obtain ⟨p,q,a⟩ := h
    obtain ⟨j,hj,e⟩ := miss p q (sub _ a.1) a.2.1
      (fun m => Std.lt_irrefl (show g p < g p by simpa [←m] using a.2.2.2.1))
    refine ⟨j,hj,?_⟩
    intro d hd ne x y u
    obtain ⟨rfl,rfl⟩ := crossing_unique inj cv sub a u
    exact e d hd ne
  · exact ⟨0,by decide,fun _ _ _ x y a => False.elim (h ⟨x,y,a⟩)⟩

theorem two_exits (inj : StrictOrder K g) (cv : OrderConvex g K B)
    (sub : ∀ z, B z → K z) (miss : Alone K C k c) (mid : Clear K C k c g)
    (cross : ∀ d<4, d≠c → ∃ x y, B x ∧ K y ∧ ¬ B y ∧ Linked (Carrier C (row k d)) x y) :
    False := by
  let f := fun z => -g z
  have ri : StrictOrder K f := fun p q a b e => inj p q a b (by dsimp [f] at e; grind)
  have rc : OrderConvex f K B := by
    intro x y z a b c l r
    dsimp [f] at l r
    exact cv z y x c b a (by grind) (by grind)
  obtain ⟨j,hj,le⟩ := one_exit inj cv sub miss
  obtain ⟨h,hh,ge⟩ := one_exit ri rc sub miss
  obtain ⟨d,hd,ne,tj,th⟩ := Erdos188.Pure.omit_one c j h
  obtain ⟨x,y,b,z,n,L⟩ := cross d hd ne
  rcases Std.lt_trichotomy (g x) (g y) with lt | eq | gt
  · exact tj (le d hd ne x y ⟨b,z,n,lt,fun w p =>
      mid d hd ne x w y (sub _ b) p z L⟩ L).symm
  · exact n ((inj x y (sub _ b) z eq) ▸ b)
  · have rev : Linked (Carrier C (row k d)) y x := by
      obtain ⟨H,m,k,l,r⟩ := L
      exact ⟨H,m,k,r,l⟩
    apply th
    symm
    apply ge d hd ne x y _ L
    refine ⟨b,z,n,by dsimp [f]; grind,?_⟩
    intro w p u v
    dsimp [f] at u v
    exact mid d hd ne y w x z p (sub _ b) rev (by grind) (by grind)

theorem forced_arm (complete : Complete R) (cc : PointClosed C) (env : UnitEnvelope C O)
    (hk : k≠.mixed) (hc : c<4) (sq : r^2=3)
    (sup : Supported C (circle k c) D Y ν) (mem : Y p)
    (live : ∀ x, Y x → C (markAt x (slot (Link.parity k) c)))
    (all : ∀ x, Y x → Both C (Link.parity k) r x)
    {V : State R → Prop} (op : StateOpen V) (vp : V p) (sub : ∀ x, V x → D x)
    (direct : Directed (fun z => Y z ∧ V z) v (slot (Link.parity k) c) r) :
    ∃ d<4, d≠c ∧ ∃ S, UnitArm C p (row k d) S := by
  apply Classical.byContradiction
  intro bad
  have station d (hd : d<4) (ne : d≠c) : Stationary (Carrier C (row k d)) p := by
    intro S j m i x h
    exact Classical.byContradiction fun z =>
      bad ⟨d,hd,ne,S,j,m,⟨x,h,z⟩,fun q n => (i _ n).1,fun q n => (i _ n).2⟩
  obtain ⟨A,ap,small⟩ := sup.basis _ mem V op vp
  let K := A.val
  obtain ⟨δ,dp,localA⟩ := A.property.rel.ball complete ap
  let U := fun z => V z ∧ Close δ p z
  have uo : StateOpen U := intersect_open op (close_open p δ)
  have up : U p := ⟨vp,Close.self _ dp⟩
  have dir : Directed K v (slot (Link.parity k) c) r :=
    ⟨fun _ a => direct.units _ ⟨A.property.inside _ a,small _ a⟩,
      fun _ _ x y => direct.cmp _ _ ⟨A.property.inside _ x,small _ x⟩
        ⟨A.property.inside _ y,small _ y⟩⟩
  have miss := unique_link complete env cc hk sq hc (fun _ m => live _ (A.property.inside _ m)) dir
  have mid := no_middle complete env hk (fun _ m => all _ (A.property.inside _ m)) dir
  let t := basicScale complete
  have pick (n) :
      ∃ I, CompactOpenIn Y I ∧ (∀ z, I z → K z) ∧ ν I=true ∧
        OrderConvex (height v) K I ∧ (∀ z, I z → Close (t.val n) p z) := by
    obtain ⟨B,b,small,odd⟩ := (sup.support p mem).2 _
      (intersect_open uo (close_open p (t.val n))) ⟨up,Close.self _ (t.pos n)⟩
    have bk (z) (m : B z) := localA _ (b.inside _ m) (small z m).1.2
    obtain ⟨I,k,r,g,l⟩ := odd_interval complete sup.add (height_cont v) dir.injective
      A.property.compact A.property.inside b bk odd
    exact ⟨I,k,fun _ m => bk _ (r _ m),g,l,fun _ m => (small _ (r _ m)).2⟩
  let I := fun n => Classical.choose (pick n)
  have e (n) : CompactOpenIn Y (I n) ∧ (∀ z, I n z → K z) ∧ ν (I n)=true ∧
      OrderConvex (height v) K (I n) ∧ (∀ z, I n z → Close (t.val n) p z) :=
    Classical.choose_spec (pick n)
  let Cross := fun (d : Nat) (n : Nat) =>
    d≠c → ∃ x y, I n x ∧ K y ∧ ¬ I n y ∧ Linked (Carrier C (row k d)) x y
  have success (d) (hd : d<4) : Tail (Cross d) := by
    by_cases it : d=c
    · exact ⟨0,fun _ _ ne => False.elim (ne it)⟩
    have liveT := sup.on _ (circle_mem hd it)
    obtain ⟨H,h,hp,hv⟩ := tiny_cut complete (carrier_closed cc _)
      (liveT _ mem) (station d hd it) uo up
    obtain ⟨r,rp,small⟩ := h.rel.ball complete hp
    apply (t.null.below _ rp).map
    intro n lt _
    have a := e n
    have ih (z) (m : I n z) :=
      small _ (liveT _ (a.1.inside _ m)) ((a.2.2.2.2 _ m).widen (by grind))
    obtain ⟨x,y,_,zy,_,hy,b,nb,_,S,j,k,l,w⟩ :=
      linked_across_test complete (fun _ _ _ g n => sup.compact.closed _ _ g n)
        (sup.kills _ (circle_mem hd it)) h (fun z m => sub _ (hv z m).1)
        a.1 ih a.2.2.1
    exact ⟨x,y,b,localA y zy (hv _ hy).2,nb,S,j,fun z m => h.inside _ (k z m),l,w⟩
  obtain ⟨n,nice⟩ := (tail_all (P:=Cross) 4 success).pick
  exact two_exits dir.injective (e n).2.2.2.1 (e n).2.1 miss mid nice



theorem opposite_centers (u : norm2 p.2=1) (sq : r^2=3) (i : Nat) (a b : Bool) :
    site p i (normal r a true) ≠ site p i (normal r b false) := by
  intro eq
  have w (N : Pt R) : wedge p.2 (site p i N) = wedge p.2 (markAt p i) + N.2 := by
    have e := congrArg (fun z => z*N.2) u
    dsimp [wedge,site,plus,spin,norm2] at e ⊢
    grind
  have y := w (normal r a true)
  rw [eq,w] at y
  dsimp [normal] at y
  grind

theorem forced_witness (hk : k≠.mixed) (sq : r^2=3) (hd : d<4)
    (h : UnitArm C p (row k d) S) (all : Both C (Link.parity k) r p) (c : Nat) :
    ∃ z ∈ off_axis r (slot (Link.parity k) c), Witness C p z := by
  let o := Link.parity k
  apply Classical.byContradiction
  intro bad
  have fixed (j) (hj : j<4) (ne : j≠c) (k' : j≠d) : Fixed S p (slot o j) := by
    have no (a b) : ¬ Witness C p ⟨slot o j,normal r a b⟩ := by
      intro yes
      apply bad
      refine ⟨_,List.mem_filter.mpr ⟨mirrors_iff.mpr ⟨slot_small k hj,a,b,rfl⟩,?_⟩,yes⟩
      exact bne_iff_ne.mpr (slot_ne _ ne)
    obtain ⟨a,l⟩ := all j hj true
    obtain ⟨b,m⟩ := all j hj false
    have jj := row_mem hk hd hj k'
    exact two_centers h (opposite_centers (h.unit _ h.through) sq _ a b)
      (from_arm h jj l (no _ _)) (from_arm h jj m (no _ _))
  obtain ⟨i,hi,a,b,_⟩ := Erdos188.Pure.omit_one c d d
  obtain ⟨j,hj,x,y,z⟩ := Erdos188.Pure.omit_one c d i
  exact single_fixed h (slot_ne o z) (fixed i hi a b.symm) (fixed j hj x y.symm)

/-- A prioritized dual index supplies three actual arms at ONE point.
    Neither counts of disjoint clopen sets nor unsigned total variation
    of the conditional charge are bounded. -/
theorem common_three (complete : Complete R) (cc : PointClosed C) (env : UnitEnvelope C O)
    (hk : k≠.mixed) (hc : c<4) (sq : r^2=3)
    (sup : Supported C (circle k c) D Y ν)
    (units : ∀ x, Y x → norm2 x.2=1)
    (live : ∀ x, Y x → C (markAt x (slot (Link.parity k) c)))
    (all : ∀ x, Y x → Both C (Link.parity k) r x)
    (same : ∀ x y, Y x → Y y → SameAt O (slot (Link.parity k) c) x y)
    (a : ∀ x, Y x → C (site x (slot (Link.parity k) c) (arrow r e false)))
    (b : ∀ x, Y x → C (site x (slot (Link.parity k) c) (arrow r f true))) :
    ∃ p, Y p ∧ ∀ d<4, d≠c → ∃ S, UnitArm C p (row k d) S := by
  obtain ⟨p,m⟩ := sup.live
  let u : Patch Y := ⟨D,sup.dom,p,m,sup.inside p m⟩
  obtain ⟨v,sub,h⟩ := directed_patch complete env sq units same a b u
  have every : Uniform v (fun q =>
      ∃ z ∈ off_axis r (slot (Link.parity k) c), Witness C q z) := by
    intro q y g
    obtain ⟨d,hd,_,S,w⟩ := forced_arm complete cc env hk hc sq sup y live all v.op g sub h
    exact forced_witness hk sq hd w (all _ y) c
  obtain ⟨_,z,w,n,s⟩ := select_sides complete
    (fun _ _ _ g a => sup.compact.closed _ _ g a) cc env v
    (show ∀ x, v.dom x → D x from sub) _ every
  refine ⟨w.center,w.mem,?_⟩
  intro d hd ne
  exact arm_of_isolated complete cc (fun _ _ _ l a => sup.compact.closed _ _ l a)
    (sup.on _ (circle_mem hd ne)) (sup.kills _ (circle_mem hd ne))
    (sup.support _ w.mem) w.op w.inc (fun _ k => sub _ (n _ k))
    (fun q y k => Classical.byContradiction (directed_conflict h w n z s q y k))



end Erdos188.Pure.Angular



/-! The physical dual-profile obstruction.  The only occupancy input is
    that a carrier continuum cannot back every hit of a mirror window. -/
namespace Erdos188.Pure.Angular
open Erdos188.Mixed Erdos188.Mixed.Coordinates Erdos188.Mixed.Pivot Erdos188.Mixed.Link
open Erdos188.Mixed.Secants Erdos188.Mixed.Fibers Erdos188.Charge


variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {Z K D H S Y : State R → Prop} {C O : Pt R → Prop} {L : List (List Nat)} {p q : State R}
variable {U X : Type} {s : Scheme U X} {code : Nat → U} {μ : U → Bool}
open Erdos188.Incidence
open Erdos188.Pure.Coordinates (physicalMarks reindex reindex_arm odd datum filling Model
  reindex_mark normalized_model addr slot_base KeptArms pure_no_dual)

variable {i j c d o : Nat} {r : R} {e f : Bool} {k : Kind} {a : Root R}
variable {ν : (State R → Prop) → Bool}

structure Session (C : Pt R → Prop) (k : Kind) (D Z : State R → Prop)
    (ν : (State R → Prop) → Bool) : Prop where
  pure : k ≠ .mixed
  dom : StateOpen D
  cl : ClosedIn D Z
  inside : ∀ x, Z x → D x
  on : ∀ d<4, ∀ x, Z x → Carrier C (row k d) x
  cuts : ∀ d<4, KillsCuts D Z (Carrier C (row k d)) ν
  sup : ∀ x, Z x → SupportAt Z ν x

theorem chart_session (c : Chart s R) (complete : Complete R) (sys : TestSpace s code)
    (cc : PointClosed C) {cut : Tag → U → Prop} (hk : k≠.mixed)
    (read : c.ReadsKind C cut k) (scalar : Bridge.Scalar s.Join cut k μ) :
    Session C k c.D (c.Z μ) (c.charge μ) := by
  obtain ⟨on,cuts⟩ := c.kind_profiles complete sys cc read scalar
  exact ⟨hk,c.dom,c.closed_support μ,fun _ z => z.1,
    fun _ hd => on _ (pureTag_spec k hk hd).1,
    fun _ hd => cuts _ (pureTag_spec k hk hd).1,fun _ z => c.support z⟩

omit [IsStrictOrderedRing R] in
theorem Session.units (h : Session C k D Z ν) (x) (z : Z x) : norm2 x.2=1 :=
  (h.on 0 (by decide) x z).1

omit [IsStrictOrderedRing R] in
theorem Session.live (h : Session C k D Z ν) (i) (hi : i<4) (x) (z : Z x) :
    C (markAt x (slot (Link.parity k) i)) := by
  by_cases b : i=0
  · exact (h.on 1 (by decide) x z).2 _ (row_mem h.pure (by decide) hi (by omega))
  · exact (h.on 0 (by decide) x z).2 _ (row_mem h.pure (by decide) hi b)

def Unanchored (C : Pt R → Prop) (r : R) :=
  ∀ p T S, UnitArm C p T S → ∀ o e, ∃ j<4, slot o j ∉ T ∧
    ∃ b, C (site p (slot o j) (normal r b e))

omit [IsStrictOrderedRing R] in
theorem row_back (hk : k≠.mixed) (hd : d<4) (h : Unanchored C r)
    (arm : UnitArm C p (row k d) S) (e : Bool) :
    ∃ b, C (site p (slot (Link.parity k) d) (normal r b e)) := by
  obtain ⟨j,m,g,b,u⟩ := h p _ _ arm (Link.parity k) e
  by_cases a : j=d
  · exact ⟨b,a ▸ u⟩
  · exact False.elim (g (row_mem hk hd m a))

theorem contact_closed (cc : PointClosed C) (j : Nat) (N : Pt R) :
    ClosedSet (fun x => C (site x j N)) :=
  fun _ _ l w => cc _ _ (site_lim l _ _).1 (site_lim l _ _).2 w

theorem occupancy (complete : Complete R) (cc : PointClosed C) (h : Unanchored C r)
    (ses : Session C k D Z ν) (x) (m : Z x) : Both C (Link.parity k) r x := by
  intro d hd e
  let j := slot (Link.parity k) d
  let V := fun y => D y ∧ ¬(C (site y j (normal r false e)) ∨ C (site y j (normal r true e)))
  have op : StateOpen V := intersect_open ses.dom
    (complement_open (union_closed (contact_closed cc _ _) (contact_closed cc _ _)))
  apply Classical.byContradiction
  intro bad
  have v : V x := ⟨ses.inside x m,fun s => s.elim (fun y => bad ⟨false,y⟩) (fun y => bad ⟨true,y⟩)⟩
  have st : Stationary (Carrier C (row k d)) x := by
    intro B g bx l y by'
    apply Classical.byContradiction
    intro ne
    exact bad (row_back ses.pure hd h
      (show UnitArm C x (row k d) B from
       ⟨g,bx,⟨y,by',ne⟩,fun z w => (l z w).1,fun z w => (l z w).2⟩) e)
  obtain ⟨p,q,_,_,ne,B,g,l,bp,bq⟩ :=
    linked_in_every_patch complete ses.cl (carrier_closed cc _) (ses.on _ hd)
      (ses.cuts _ hd) (ses.sup x m) st op v (fun _ h => h.1)
  have arm : UnitArm C p (row k d) B :=
    ⟨g,bp,⟨q,bq,Ne.symm ne⟩,fun z w => (l z w).2.1,fun z w => (l z w).2.2⟩
  obtain ⟨b,on⟩ := row_back ses.pure hd h arm e
  cases b
  · exact (l p bp).1.2 (.inl on)
  · exact (l p bp).1.2 (.inr on)

omit [IsStrictOrderedRing R] in
theorem lock_finite {A : Type} (u : Patch Z) (l : List A) (F : A → State R → Prop)
    (closed : ∀ a, ClosedSet (F a)) :
    ∃ v : Patch Z, Refines v u ∧ ∀ x y, Z x → v.dom x → Z y → v.dom y →
      ∀ a ∈ l, F a x ↔ F a y := by
  induction l generalizing u with
  | nil => exact ⟨u,fun _ x => x,fun _ _ _ _ _ _ _ e => False.elim (by contradiction)⟩
  | cons a l ih =>
    have good : ∃ v : Patch Z, Refines v u ∧ ∀ x y, Z x → v.dom x → Z y → v.dom y →
        (F a x ↔ F a y) := by
      by_cases all : Uniform u (F a)
      · exact ⟨u,fun _ x => x,fun _ _ s t z w => iff_of_true (all _ s t) (all _ z w)⟩
      have no : ∃ p, Z p ∧ u.dom p ∧ ¬ F a p := by
        apply Classical.byContradiction
        intro fail
        exact all (fun x z b => Classical.byContradiction (fun n => fail ⟨x,z,b,n⟩))
      obtain ⟨p,m,d,n⟩ := no
      let v : Patch Z := ⟨_,intersect_open u.op (complement_open (closed a)),p,m,d,n⟩
      exact ⟨v,fun _ h => h.1,fun _ _ _ t _ w => iff_of_false t.2 w.2⟩
    obtain ⟨w,s,k⟩ := good
    obtain ⟨v,t,b⟩ := ih w
    refine ⟨v,fun _ x => s _ (t _ x),?_⟩
    intro x y i j m n z h
    rcases List.mem_cons.mp h with rfl|e
    · exact k x y i (t _ j) m (t _ n)
    · exact b x y i j m n z e

def SameMask (C : Pt R → Prop) (o : Nat) (r : R) (u : Patch Z) :=
  ∀ x, Z x → u.dom x → ∀ j<4, ∀ e n,
    C (site x (slot o j) (arrow r e n)) ↔ C (site u.center (slot o j) (arrow r e n))

theorem freeze (cc : PointClosed C) (k : Kind) (r : R) (u : Patch Z) :
    ∃ v : Patch Z, Refines v u ∧ SameMask C (Link.parity k) r v := by
  obtain ⟨v,ref,e⟩ := lock_finite u (mirrors r)
    (fun d x => C (site x d.j d.N)) (fun d => contact_closed cc _ _)
  exact ⟨v,ref,fun x z m j hj b n => e x v.center z m v.mem v.inc
    ⟨slot (Link.parity k) j,arrow r b n⟩ (mirrors_iff.mpr ⟨slot_small k hj,b != n,b,rfl⟩)⟩

def IsDual (C : Pt R → Prop) (o : Nat) (r : R) (p : State R) (i : Nat) :=
  (∃ e, C (site p (slot o i) (arrow r e false))) ∧
  (∃ e, C (site p (slot o i) (arrow r e true)))

def centerAt (o : Nat) (p : State R) := normalPoint (reindex o p)

theorem frame_site (u : norm2 p.2=1) (o i : Nat) (r : R) (e n : Bool) :
    centerAt o p (site p (slot o i) (arrow r e n)) =
      Mixed.Coordinates.slot r e (addr e n i) := by
  rw [slot_base]
  have h := mark_coord (p:=reindex o p) u (odd i)
  rw [reindex_mark] at h
  have eq : centerAt o p (site p (slot o i) (arrow r e n)) =
      plus (anchor R (odd i)) (rotate p.2 (spin p.2 (arrow r e n))) := by
    rw [←h]
    dsimp [centerAt,site,slot,plus,normalPoint,rotate,reindex] at *
    exact Prod.ext (by grind) (by grind)
  rw [eq]
  have k (a b : R) : rotate p.2 (spin p.2 (a,b)) = (2*a,2*b) := by
    dsimp [rotate,spin]
    have m := congrArg (fun x => x*a) u
    have s := congrArg (fun x => x*b) u
    dsimp [norm2] at m s
    exact Prod.ext (by grind) (by grind)
  rw [show rotate p.2 (spin p.2 (arrow r e n)) = (2*(arrow r e n).1,2*(arrow r e n).2)
        from k _ _]
  cases e <;> cases n <;> dsimp [plus,anchor,arrow,normal,sgn] <;> exact Prod.ext (by grind) (by grind)

theorem frame_contact (u : norm2 p.2=1) (o i : Nat) (C O : Pt R → Prop) (a : Root R) (e n : Bool) :
    let F := datum (imageOf (centerAt o p) C) O a
    F.frame.C (F.frame.z e n i) ↔ C (site p (slot o i) (arrow (a.root 3) e n)) := by
  change imageOf _ C (Mixed.Coordinates.slot (a.root 3) e (addr e n i)) ↔ _
  rw [←frame_site u]
  exact ⟨observed (p:=reindex o p) u _,fun h => ⟨_,h,rfl⟩⟩

theorem frame_dual (u : norm2 p.2=1) (o i : Nat) (C O : Pt R → Prop) (a : Root R) :
    Erdos188.Pure.actualDual (datum (imageOf (centerAt o p) C) O a).frame i ↔
      IsDual C o (a.root 3) p i :=
  and_congr (exists_congr fun e => frame_contact u o i C O a e false)
    (exists_congr fun e => frame_contact u o i C O a e true)



theorem triple_normal (hk : k≠.mixed) (hd : d<4)
    (h : UnitArm C p (row k d) S) :
    ∃ Y, GenuineArm (imageOf (centerAt (Link.parity k) p) C)
      (Erdos188.Pure.Coordinates.retainedMarks d) Y := by
  have m : UnitArm C p (physicalMarks (Link.parity k) d) S :=
    ⟨h.connected,h.through,h.nontrivial,h.unit,fun q z j jj =>
      h.kept _ z _ ((pureTag_spec k hk hd).2 _ jj)⟩
  exact ⟨_,normal_arm (reindex_arm m)⟩

theorem session_no_dual (b : Chart s R) (complete : Complete R) (sys : TestSpace s code)
    (cc : PointClosed C) (env : UnitEnvelope C O) (inside : ∀ x,O x → C x)
    (add : s.Additive μ) (a : Root R) (ses : Session C k b.D (b.Z μ) (b.charge μ))
    (both : ∀ z, b.Z μ z → Both C (Link.parity k) (a.root 3) z)
    (u : Patch (b.Z μ)) (same : SameMask C (Link.parity k) (a.root 3) u) :
    ∀ i<4, ¬ IsDual C (Link.parity k) (a.root 3) u.center i := by
  let o := Link.parity k
  let r := a.root 3
  have sq : r^2=3 := a.square 3 (by grind)
  apply pure_no_dual (R:=R) complete
  intro c hc du
  obtain ⟨⟨e,em⟩,f,fm⟩ := du
  have sub (T : List Nat) (t : T ∈ circle k c) : ∃ d<4,T=row k d := by
    obtain ⟨d,g,rfl⟩ := List.mem_map.mp t
    exact ⟨d,(Erdos188.Pure.kept.mp g).1,rfl⟩
  obtain ⟨Y,D,ν,s,h,m⟩ := support_in_patch b complete sys add env
    (L:=circle k c) (fun T t => by obtain ⟨d,hd,rfl⟩ := sub T t; exact ses.on d hd)
    (fun T t => by obtain ⟨d,hd,rfl⟩ := sub T t; exact ses.cuts d hd)
    u.dom u.op u.mem u.inc
  have cover := ses.live c hc
  obtain ⟨p,y,t⟩ := common_three (e:=e) (f:=f) complete cc env ses.pure hc sq s
    (fun _ x => ses.units _ (h _ x).1) (fun _ x => cover _ (h _ x).1)
    (fun _ x => both _ (h _ x).1) (m _ (circle_shared ses.pure hc) cover)
    (fun _ x => (same _ (h _ x).1 (h _ x).2 c hc _ _).mpr em)
    (fun _ x => (same _ (h _ x).1 (h _ x).2 c hc _ _).mpr fm)
  have unit := ses.units _ (h _ y).1
  have normalized := normalized_model (P:=reindex o p) complete env (closed_radius complete cc)
    inside unit
  refine ⟨_,_,a,?_,normalized,?_⟩
  · intro j hj
    refine (frame_dual unit o j C _ a).trans ?_
    exact and_congr
      (exists_congr fun e => same _ (h _ y).1 (h _ y).2 j hj e false)
      (exists_congr fun e => same _ (h _ y).1 (h _ y).2 j hj e true)
  · intro d hd
    obtain ⟨g,ne⟩ := Erdos188.Pure.kept.mp hd
    obtain ⟨_,w⟩ := t d g ne
    exact triple_normal ses.pure g w

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem single_side {p : State R} (both : Both C o r p) (i : Nat) (hi : i<4) (e : Bool) :
    ∃ n, C (site p (slot o i) (arrow r e n)) := by
  obtain ⟨b,w⟩ := both i hi e
  exact ⟨e != b,by cases e <;> cases b <;> exact w⟩

def Pattern (C : Pt R → Prop) (o : Nat) (r : R) (p : State R) (f : Nat → Bool) :=
  ∀ i<4, ∀ e n, C (site p (slot o i) (arrow r e n)) ↔ n=f i

theorem single_patch (b : Chart s R) (complete : Complete R) (sys : TestSpace s code)
    (cc : PointClosed C) (env : UnitEnvelope C O) (inside : ∀ x,O x → C x)
    (add : s.Additive μ) (a : Root R) (ses : Session C k b.D (b.Z μ) (b.charge μ))
    (unc : Unanchored C (a.root 3)) (start : b.Z μ p) :
    ∃ u : Patch (b.Z μ), ∃ f : Nat → Bool,
      Uniform u (fun q => Pattern C (Link.parity k) (a.root 3) q f) := by
  have both := occupancy complete cc unc ses
  let base : Patch (b.Z μ) := ⟨b.D,b.dom,p,start,start.1⟩
  obtain ⟨u,_,m⟩ := freeze cc k (a.root 3) base
  have no := session_no_dual b complete sys cc env inside add a ses both u m
  let P := fun i e n => C (site u.center (slot (Link.parity k) i) (arrow (a.root 3) e n))
  have pick (i : Nat) : ∃ n, i<4 → P i true n := by
    by_cases hi : i<4
    · obtain ⟨n,w⟩ := single_side (both _ u.mem) i hi true
      exact ⟨n,fun _ => w⟩
    · exact ⟨false,fun k => False.elim (hi k)⟩
  let g := fun i => Classical.choose (pick i)
  refine ⟨u,g,?_⟩
  intro q z y i hi e n
  rw [m q z y i hi e n]
  have fixed : P i true (g i) := Classical.choose_spec (pick i) hi
  have unique (b) (m : P i e b) : b=g i := by
    cases h : g i <;> rw [h] at fixed <;> cases b
    · rfl
    · exact False.elim (no i hi ⟨⟨true,fixed⟩,e,m⟩)
    · exact False.elim (no i hi ⟨⟨e,m⟩,true,fixed⟩)
    · rfl
  obtain ⟨j,w⟩ := single_side (both _ u.mem) i hi e
  exact ⟨unique n,fun a => (a.trans (unique j w).symm).symm ▸ w⟩




end Erdos188.Pure.Angular
