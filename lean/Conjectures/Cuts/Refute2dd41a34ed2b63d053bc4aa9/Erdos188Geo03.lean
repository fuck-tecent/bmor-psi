import Conjectures.Cuts.Refute2dd41a34ed2b63d053bc4aa9.Erdos188Geo02



/-! Quantitative small circular movements in the pure branch.
    Work at scale 2, with root r = sqrt(3). -/
namespace Erdos188.Pure.Coordinates

open Erdos188.Mixed.Coordinates
variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]


def tiny (x : R) := -1 < 100*x ∧ 100*x < 1
def Small (x : R) := 0 < x ∧ 100*x < 1

theorem tiny_of_square {x t : R} (small : Small t) (b : x^2 ≤ t^2) : tiny x := by
  obtain ⟨pos,hi⟩ := small
  have bd : -t ≤ x ∧ x ≤ t := by
    constructor
    · apply Classical.byContradiction
      intro no
      have p := Erdos188.OrderFacts.rule_mul_pos (show 0 < -x-t by grind) (show 0 < -x+t by grind)
      grind
    · apply Classical.byContradiction
      intro no
      have p := Erdos188.OrderFacts.rule_mul_pos (show 0 < x-t by grind) (show 0 < x+t by grind)
      grind
  unfold tiny
  grind

theorem step_bound {c d : R} (tc : tiny c) (td : tiny d)
    (h : (2+c)^2+d^2=4) :
    (c=0 ∧ d=0) ∨ (c<0 ∧ (300*c < -d ∨ 300*c < d) ∧ (d < 300*c ∨ -d < 300*c)) := by
  unfold tiny at tc td
  have cs : 0 ≤ c^2 := Erdos188.OrderFacts.rule_sq_nonneg
  have ds : 0 ≤ d^2 := Erdos188.OrderFacts.rule_sq_nonneg
  by_cases eq : c = 0
  · have zz : d = 0 := by
      apply Classical.byContradiction
      intro ne
      have dp := Erdos188.OrderFacts.rule_sq_pos ne
      grind
    exact Or.inl ⟨eq,zz⟩
  have neg : c < 0 := by grind
  have cc := Erdos188.OrderFacts.rule_mul_pos (show 0 < 1+c by grind) (show 0 < -c by grind)
  have n : 0 < d^2 := by grind
  by_cases pos : 0 < d
  · have dp := Erdos188.OrderFacts.rule_mul_pos (show 0 < 1-100*d by grind) pos
    exact Or.inr ⟨neg,Or.inr (by grind),Or.inr (by grind)⟩
  · have dp := Erdos188.OrderFacts.rule_mul_pos (show 0 < 1+100*d by grind)
      (show 0 < -d by grind)
    exact Or.inr ⟨neg,Or.inl (by grind),Or.inl (by grind)⟩

def residual (n e x y r c d i j : R) :=
  (n + e*(2*(i+j)-x))*c + (r-e*y)*d

theorem residual_sign {x y r c d i j : R}
    (tx : tiny x) (ty : tiny y) (rp : 1 < r)
    (hi : 0 ≤ i ∧ i ≤ 7) (hj : 0 ≤ j ∧ j ≤ 7)
    (neg : c < 0) (steep : d < 300*c ∨ -d < 300*c) (n e : Bool) :
    let z := residual (sgn R n) (sgn R e) x y r c d i j
    (d < 0 ∧ z < 0) ∨ (0 < d ∧ 0 < z) := by
  unfold tiny at tx ty
  let a := sgn R n + sgn R e*(2*(i+j)-x)
  let b := r-sgn R e*y
  have ab : -30 < a ∧ a < 30 := by cases n <;> cases e <;> dsimp [a,sgn] <;> grind
  have bp : 1 < 2*b := by cases e <;> dsimp [b,sgn] <;> grind
  have l := Erdos188.OrderFacts.rule_mul_pos (show 0 < 30-a by grind) (show 0 < -c by grind)
  have u := Erdos188.OrderFacts.rule_mul_pos (show 0 < a+30 by grind) (show 0 < -c by grind)
  change (d < 0 ∧ a*c+b*d < 0) ∨ (0 < d ∧ 0 < a*c+b*d)
  rcases steep with p|p
  · have q := Erdos188.OrderFacts.rule_mul_pos (show 0 < 2*b-1 by grind) (show 0 < -d by grind)
    left; grind
  · have q := Erdos188.OrderFacts.rule_mul_pos (show 0 < 2*b-1 by grind) (show 0 < d by grind)
    right; grind

def cut (N E x y : R) (r : R) := 2*(N*x+r*y)-E*(x^2+y^2)
def incCut (N E x y r c d i : R) := cut N E (x+i*c) (y+i*d) r

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem cut_increment (N E x y r c d i j : R) (unit : (2+c)^2+d^2=4) :
    incCut N E x y r c d j - incCut N E x y r c d i =
      2*(j-i)*residual N E x y r c d i j := by
  have h : c^2+d^2 = -4*c := by grind
  calc
    _ = (j-i)*(2*(N*c+r*d)-E*(2*x*c+2*y*d+(i+j)*(c^2+d^2))) := by
      dsimp [incCut,cut]; grind
    _ = _ := by rw [h]; dsimp [residual]; grind

def allows (s : Bool) (a : R) := if s then 0 ≤ a else a ≤ 0

theorem alt_rotate {x y r c d i j k : R} (n e s : Bool)
    (tx : tiny x) (ty : tiny y) (tc : tiny c) (td : tiny d)
    (rp : 1 < r) (unit : (2+c)^2+d^2=4)
    (il : 0 ≤ i) (ij : i < j) (jk : j < k) (ku : k ≤ 7)
    (p : allows s (incCut (sgn R n) (sgn R e) x y r c d i))
    (q : allows (!s) (incCut (sgn R n) (sgn R e) x y r c d j))
    (z : allows s (incCut (sgn R n) (sgn R e) x y r c d k)) :
    c=0 ∧ d=0 ∧ cut (sgn R n) (sgn R e) x y r=0 := by
  rcases step_bound tc td unit with ⟨rfl,rfl⟩ | ⟨neg,_,steep⟩
  · cases s <;> dsimp [allows,incCut] at p q ⊢ <;> grind
  have monotone (a b : R) (ha : 0 ≤ a) (lt : a < b) (hb : b ≤ 7) :
      let f := incCut (sgn R n) (sgn R e) x y r c d
      (d < 0 ∧ f b < f a) ∨ (0 < d ∧ f a < f b) := by
    have g := cut_increment (sgn R n) (sgn R e) x y r c d a b unit
    have po : 0 < 2*(b-a) := by grind
    rcases residual_sign (i:=a) (j:=b) tx ty rp ⟨ha,by grind⟩ ⟨by grind,hb⟩ neg steep n e
      with ⟨dn,lo⟩|⟨dp,hi⟩
    · have hh := Erdos188.OrderFacts.rule_mul_neg_of_pos_of_neg po lo
      exact Or.inl ⟨dn,by grind⟩
    · have hh := Erdos188.OrderFacts.rule_mul_pos po hi
      exact Or.inr ⟨dp,by grind⟩
  have f := monotone i j il ij (by grind)
  have g := monotone j k (by grind) jk ku
  cases s <;> dsimp [allows] at p q z <;> grind


variable {C O : Pt R → Prop} {S : State R → Prop} {a : Root R}
  {c d i : Nat} {n e s : Bool}

theorem mark_allow (env : Envelope C O)
    (arm : GenuineArm C (retainedMarks d) S) {P : State R} (hp : S P)
    (hi : i ∈ retained d)
    (h : signMask (datum C O a).frame e n i s) :
    allows s (incCut (sgn R n) (sgn R e) P.1.1 P.1.2 (datum C O a).r
      (P.2.1-2) P.2.2 (odd i:R)) := by
  have q := h.2 _ (arm.to_cell env hp (List.mem_map.mpr ⟨i,hi,rfl⟩))
  change ¬ compareAt (sqd (slot (datum C O a).r e (addr e n i)) (markAt P (odd i)))
    4 (!(e == s)) at q
  have dist : sqd (slot (datum C O a).r e (addr e n i)) (markAt P (odd i)) =
      4-sgn R e * incCut (sgn R n) (sgn R e) P.1.1 P.1.2 (datum C O a).r
        (P.2.1-2) P.2.2 (odd i:R) := by
    have sq := (datum C O a).r_sq
    rw [slot_base]
    cases e <;> cases n <;> dsimp [sqd,markAt,window,sgn,incCut,cut] <;> grind
  rw [dist] at q
  cases e <;> cases s <;> dsimp [sgn,compareAt,allows] at q ⊢ <;> grind

theorem energy_between (arm : GenuineArm C (retainedMarks d) S)
    {ε : R} (pe : 0 < ε) {q : State R} (sq : S q) (lt : ε < energy q) :
    ∃ p, S p ∧ energy p = ε := by
  apply Classical.byContradiction
  intro bad
  let U := fun p : State R => energy p < ε
  let V := fun p : State R => ε < energy p
  have u : StateOpen U := fun _ h _ conv => (energy_cont conv).below _ h
  have v : StateOpen V := fun _ h _ conv => (energy_cont conv).above _ h
  exact arm.connected U V u v
    (fun p sp => by
      have ne : energy p ≠ ε := fun z => bad ⟨p,sp,z⟩
      unfold U V; grind)
    (fun _ _ h k => Std.lt_irrefl (Std.lt_trans h k))
    _ _ arm.through sq (by unfold U; rw [start_energy]; exact pe) lt

theorem root_large (F : Model R) : 1 < F.r := by
  have rp := F.r_pos
  have sq := F.r_sq
  apply Classical.byContradiction
  intro no
  have bd := Erdos188.OrderFacts.rule_mul_nonneg (show 0 ≤ 1-F.r by grind) (show 0 ≤ 1+F.r by grind)
  grind


theorem idx_bounds (hd : d < 4) :
    0 ≤ (odd (lft d):R) ∧ (odd (lft d):R) < (odd (mid d):R) ∧
      (odd (mid d):R) < (odd (rgt d):R) ∧ (odd (rgt d):R) ≤ 7 := by
  have l := Erdos188.OrderFacts.rule_natCast_le_natCast_of_le (R:=R) 0 (odd (lft d)) (by omega)
  rw [Erdos188.OrderFacts.rule_natCast_zero] at l
  have u := Erdos188.OrderFacts.rule_natCast_le_natCast_of_le (R:=R) (odd (rgt d)) 7 (by
    unfold odd rgt; split <;> omega)
  have seven : ((7:Nat):R) = 7 := by
    change ((((((((0+1)+1)+1)+1)+1)+1)+1:Nat):R) = 7
    repeat rw [Erdos188.OrderFacts.rule_natCast_succ]
    rw [Erdos188.OrderFacts.rule_natCast_zero]
    grind
  rw [seven] at u
  refine ⟨l,?_,?_,u⟩
  · apply Erdos188.OrderFacts.rule_natCast_lt_natCast_of_lt
    unfold odd lft mid; split <;> split <;> omega
  · apply Erdos188.OrderFacts.rule_natCast_lt_natCast_of_lt
    unfold odd mid rgt; split <;> split <;> omega

structure Legal (C O : Pt R → Prop) (a : Root R) (e n : Bool) (d : Nat) (t : R)
    (w : Pt R) : Prop where
  small : Small t
  radius : norm2 w = t^2
  circle : cut (sgn R n) (sgn R e) w.1 w.2 (datum C O a).r = 0
  stay : ∀ i ∈ retained d, cell C O (odd i) (plus (anchor R (odd i)) w)

theorem legal_tiny (env : Envelope C O) (hd : d < 4)
    (arm : GenuineArm C (retainedMarks d) S)
    (alt : Alternates (signMask (datum C O a).frame e) n d) {t : R}
    (small : Small t) {q : State R} (sq : S q) (lt : t^2 < energy q) :
    ∃ w, Legal C O a e n d t w := by
  obtain ⟨p,hp,eq⟩ := energy_between arm (Erdos188.OrderFacts.rule_sq_pos
    (show t ≠ 0 from fun h => Std.lt_irrefl (h ▸ small.1))) sq lt
  obtain ⟨σ,h1,h2,h3⟩ := alt
  have x : 0 ≤ p.1.1^2 := Erdos188.OrderFacts.rule_sq_nonneg
  have y : 0 ≤ p.1.2^2 := Erdos188.OrderFacts.rule_sq_nonneg
  have c0 : 0 ≤ (p.2.1-2)^2 := Erdos188.OrderFacts.rule_sq_nonneg
  have d0 : 0 ≤ p.2.2^2 := Erdos188.OrderFacts.rule_sq_nonneg
  unfold energy at eq
  have unit := arm.unit p hp
  unfold norm2 at unit
  obtain ⟨l,ij,jk,u⟩ := idx_bounds (R:=R) hd
  obtain ⟨c1,c2,cy⟩ := alt_rotate (x:=p.1.1) (y:=p.1.2)
    (c:=p.2.1-2) (d:=p.2.2) n e σ
    (tiny_of_square small (by grind)) (tiny_of_square small (by grind))
    (tiny_of_square small (by grind)) (tiny_of_square small (by grind))
    (root_large (datum C O a)) (by grind) l ij jk u
    (mark_allow env arm hp (kept.mpr (by unfold lft; split <;> omega)) h1)
    (mark_allow env arm hp (kept.mpr (by unfold mid; split <;> omega)) h2)
    (mark_allow env arm hp (kept.mpr (by unfold rgt; split <;> omega)) h3)
  refine ⟨p.1,small,by unfold norm2; grind,cy,?_⟩
  intro i hi
  have move : plus (anchor R (odd i)) p.1 = markAt p (odd i) := by
    dsimp [plus,anchor,markAt,window]
    exact Prod.ext (by grind) (by grind)
  rw [move]
  exact arm.to_cell env hp (List.mem_map.mpr ⟨i,hi,rfl⟩)


def inner (w v : Pt R) := w.1*v.1+w.2*v.2
def radial (r : R) (n : Bool) (w : Pt R) := sgn R n*w.1 + r*w.2
def along (r : R) (n : Bool) (w : Pt R) := -3*sgn R n*w.1 + r*w.2

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem split_axis (r : R) (n : Bool) (w : Pt R) :
    2*radial r (!n) w = along r n w + radial r n w := by
  cases n <;> dsimp [radial,along,sgn] <;> grind

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem inner_axes {r : R} (sq : r^2=3) (n : Bool) (w v : Pt R) :
    12*inner w v = 3*radial r n w*radial r n v + along r n w*along r n v := by
  cases n <;> dsimp [inner,radial,along,sgn] <;> grind

variable {t : R} {w v u : Pt R} {η : Bool}

theorem Legal.rad (p : Legal C O a e n d t w) :
    2*radial (datum C O a).r n w = sgn R e*t^2 := by
  have h := p.circle
  have v := p.radius
  dsimp [norm2,cut] at h v
  dsimp [radial]
  grind

theorem Legal.small_rad (p : Legal C O a e n d t w) :
    -t < 100*radial (datum C O a).r n w ∧ 100*radial (datum C O a).r n w < t := by
  obtain ⟨tp,th⟩ := p.small
  have x := Erdos188.OrderFacts.rule_mul_pos tp (show 0 < 1-100*t by grind)
  have sq : 0 ≤ t^2 := Erdos188.OrderFacts.rule_sq_nonneg
  have h := p.rad
  cases e <;> dsimp [sgn] at h <;> grind

theorem Legal.large_axis (p : Legal C O a e n d t w) :
    let A := along (datum C O a).r n w
    (-4*t ≤ A ∧ A < -3*t) ∨ (3*t < A ∧ A ≤ 4*t) := by
  let A := along (datum C O a).r n w
  let P := radial (datum C O a).r n w
  have tp := p.small.1
  have pb : -t < 100*P ∧ 100*P < t := p.small_rad
  have pp := Erdos188.OrderFacts.rule_mul_pos (show 0<t+P by grind) (show 0<t-P by grind)
  have pn : 0 ≤ P^2 := Erdos188.OrderFacts.rule_sq_nonneg
  have eq : 12*t^2 = 3*P^2+A^2 := by
    have h := inner_axes (datum C O a).r_sq n w w
    have q := p.radius
    dsimp [inner,P,A,norm2] at h q ⊢
    grind
  have l : 9*t^2 < A^2 := by grind
  have u : A^2 ≤ 12*t^2 := by grind
  have lo : A < -3*t ∨ 3*t < A := by
    apply Classical.byContradiction
    intro no
    have h := Erdos188.OrderFacts.rule_mul_nonneg (show 0 ≤ 3*t+A by grind) (show 0 ≤ 3*t-A by grind)
    grind
  have a4 : -4*t ≤ A ∧ A ≤ 4*t := by
    have t2 : 0 ≤ t^2 := Erdos188.OrderFacts.rule_sq_nonneg
    constructor
    · apply Classical.byContradiction
      intro no
      have h := Erdos188.OrderFacts.rule_mul_pos (show 0 < -A-4*t by grind) (show 0 < -A+4*t by grind)
      grind
    · apply Classical.byContradiction
      intro no
      have h := Erdos188.OrderFacts.rule_mul_pos (show 0 < A-4*t by grind) (show 0 < A+4*t by grind)
      grind
  change (-4*t ≤ A ∧ A < -3*t) ∨ (3*t < A ∧ A ≤ 4*t)
  grind


theorem marker_sign {e' n' : Bool} (p : Legal C O a e n d t w)
    (hi : i ∈ retained d) (h : signMask (datum C O a).frame e' n' i s) :
    allows s (2*radial (datum C O a).r n' w - sgn R e'*t^2) := by
  have q := h.2 _ (p.stay i hi)
  change ¬ compareAt (sqd (slot (datum C O a).r e' (addr e' n' i))
    (plus (anchor R (odd i)) w)) 4 (!(e' == s)) at q
  have dist : sqd (slot (datum C O a).r e' (addr e' n' i)) (plus (anchor R (odd i)) w) =
      4-sgn R e' * (2*radial (datum C O a).r n' w-sgn R e'*t^2) := by
    have sq := (datum C O a).r_sq
    have rr := p.radius
    rw [slot_base]
    cases e' <;> cases n' <;> dsimp [sqd,anchor,plus,norm2,radial,sgn] at rr ⊢ <;> grind
  rw [dist] at q
  cases e' <;> cases s <;> dsimp [sgn,compareAt,allows] at q ⊢ <;> grind

theorem Legal.lock_normal (p : Legal C O a e n d t w)
    (hi : i ∈ retained d) (h : signMask (datum C O a).frame (!e) n i s) : s = e := by
  have q := marker_sign p hi h
  have eq := p.rad
  have tp := p.small.1
  have sq := Erdos188.OrderFacts.rule_mul_pos tp tp
  cases e <;> cases s <;> first | rfl | dsimp [sgn,allows] at q eq; grind

def Oriented (r : R) (n η : Bool) (t : R) (w : Pt R) :=
  3*t < sgn R η * along r n w ∧ sgn R η * along r n w ≤ 4*t

theorem Legal.orient (p : Legal C O a e n d t w)
    (hi : i ∈ retained d) (h : pool (signMask (datum C O a).frame) (!n) i η) :
    Oriented (datum C O a).r n η t w := by
  obtain ⟨e',he⟩ := h
  have q := marker_sign p hi he
  rw [split_axis] at q
  have pb := p.small_rad
  have al := p.large_axis
  obtain ⟨tp,th⟩ := p.small
  have x := Erdos188.OrderFacts.rule_mul_pos tp (show 0 < 1-100*t by grind)
  have sq := Erdos188.OrderFacts.rule_mul_pos tp tp
  cases η <;> cases e' <;> dsimp [Oriented,sgn,allows] at q ⊢ <;> grind

theorem Legal.lock_other (p : Legal C O a e n d t w)
    (dir : Oriented (datum C O a).r n η t w)
    (hi : i ∈ retained d) (h : pool (signMask (datum C O a).frame) (!n) i s) : s = η := by
  have q := p.orient hi h
  have tp := p.small.1
  cases η <;> cases s <;> first | rfl | dsimp [Oriented,sgn] at q dir; grind

theorem Legal.oblique (p : Legal C O a e n d t w)
    (dir : Oriented (datum C O a).r n η t w) :
    2*t < 2*sgn R η*radial (datum C O a).r (!n) w ∧
    2*sgn R η*radial (datum C O a).r (!n) w < 5*t := by
  have v := split_axis (datum C O a).r n w
  have pb := p.small_rad
  have tp := p.small.1
  cases η <;> dsimp [Oriented,sgn] at dir ⊢ <;> grind


/-- The opposite mirror, translated by w. -/
def moved (r : R) (e : Bool) (w : Pt R) : Window (Pt R) := fun n i =>
  plus (slot r (!e) (addr (!e) n i)) w

omit [IsStrictOrderedRing R] in
theorem moved_valid (F : Model R) (e : Bool) (w : Pt R) : F.frame.window (moved F.r e w) := by
  let x := (1+w.1,-sgn R e * F.r+w.2)
  refine ⟨!e,window x (2,0),⟨_,_,by dsimp [norm2]; grind,rfl⟩,?_⟩
  funext n i
  cases e <;> dsimp [moved,plus,slot,grid,window,x,sgn] <;> exact Prod.ext (by grind) (by grind)

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem moved_dist {r : R} (sq : r^2=3) (e n : Bool) (i : Nat) (w v : Pt R) :
    sqd (moved r e w n i) (plus (anchor R (odd i)) v) =
      4+norm2 (diff w v)+2*sgn R e*(radial r n v-radial r n w) := by
  unfold moved
  rw [slot_base]
  cases e <;> cases n <;> dsimp [plus,diff,sqd,anchor,norm2,radial,sgn] <;> grind

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem moved_base {r : R} (sq : r^2=3) (e n : Bool) (i : Nat) (w : Pt R) :
    sqd (moved r e w n i) (anchor R (odd i)) =
      4+norm2 w-2*sgn R e*radial r n w := by
  unfold moved
  rw [slot_base]
  cases e <;> cases n <;> dsimp [plus,sqd,anchor,norm2,radial,sgn] <;> grind

theorem Legal.tangent (p : Legal C O a e n d t w) (j : Nat) :
    sqd (moved (datum C O a).r e w n j) (anchor R (odd j)) = 4 := by
  rw [moved_base (datum C O a).r_sq,p.radius]
  have eq := p.rad
  cases e <;> dsimp [sgn] at eq ⊢ <;> grind

theorem Legal.same_dist {t' : R} (p : Legal C O a e n d t w)
    (f : Legal C O a e n d t' v) (j : Nat) :
    sqd (moved (datum C O a).r e w n j) (plus (anchor R (odd j)) v) =
      4+2*(t'^2-inner w v) := by
  rw [moved_dist (datum C O a).r_sq]
  have eq := p.rad
  have eq' := f.rad
  have h := p.radius
  have h' := f.radius
  dsimp [norm2,diff,inner] at h h' ⊢
  cases e <;> dsimp [sgn] at eq eq' ⊢ <;> grind

theorem inner_small (p : Legal C O a e n d (4*t) w) (f : Legal C O a e n d t v)
    (pw : Oriented (datum C O a).r n η (4*t) w) (pv : Oriented (datum C O a).r n η t v) :
    t^2 < inner w v := by
  let r := (datum C O a).r
  let P := radial r n w
  let Q := radial r n v
  let A := along r n w
  let B := along r n v
  have eq : 12*inner w v = 3*P*Q+A*B := inner_axes (datum C O a).r_sq n w v
  have tp := f.small.1
  have h : -(4*t)<100*P ∧ 100*P<4*t := p.small_rad
  have k : -t<100*Q ∧ 100*Q<t := f.small_rad
  have h1 := Erdos188.OrderFacts.rule_mul_pos (show 0<4*t+P by grind) (show 0<t+Q by grind)
  have h2 := Erdos188.OrderFacts.rule_mul_pos (show 0<4*t-P by grind) (show 0<t-Q by grind)
  have l : 12*t < sgn R η*A := pw.1 |> (fun k => by grind)
  have m : 3*t < sgn R η*B := pv.1
  have ab := Erdos188.OrderFacts.rule_mul_pos (show 0<sgn R η*A-12*t by grind)
    (show 0<sgn R η*B by grind)
  have bb := Erdos188.OrderFacts.rule_mul_pos tp (show 0<sgn R η*B-3*t by grind)
  have s := Erdos188.OrderFacts.rule_mul_pos tp tp
  cases η <;> dsimp [sgn] at ab bb <;> grind

theorem inner_big (p : Legal C O a e n d (4*t) w) (f : Legal C O a e n d (16*t) u) :
    inner w u < (16*t)^2 := by
  have x : 0 ≤ (w.1-u.1)^2 := Erdos188.OrderFacts.rule_sq_nonneg
  have y : 0 ≤ (w.2-u.2)^2 := Erdos188.OrderFacts.rule_sq_nonneg
  have h := p.radius
  have k := f.radius
  have tp := p.small.1
  have s := Erdos188.OrderFacts.rule_mul_pos tp tp
  have ex : 2*inner w u + (w.1-u.1)^2 + (w.2-u.2)^2 = (4*t)^2+(16*t)^2 := by
    rw [←h,←k]
    dsimp [inner,norm2]; grind
  clear h k
  grind


theorem cross_oblique (p : Legal C O a e n d (4*t) w) (f : Legal C O a e n d (16*t) u)
    (pw : Oriented (datum C O a).r n η (4*t) w) (pu : Oriented (datum C O a).r n η (16*t) u)
    (j : Nat) :
    let z := moved (datum C O a).r e w (!n) j
    compareAt (sqd z (anchor R (odd j))) 4 ((!e) == (!η)) ∧
    compareAt (sqd z (plus (anchor R (odd j)) u)) 4 (!((!e) == (!η))) := by
  dsimp only
  rw [moved_base (datum C O a).r_sq,moved_dist (datum C O a).r_sq,p.radius]
  have a1 := p.oblique pw
  have a2 := f.oblique pu
  have tp : 0 < t := by have := p.small.1; grind
  have th := f.small.2
  have tl := Erdos188.OrderFacts.rule_mul_pos tp (show 0<1-1600*t by grind)
  have ts := Erdos188.OrderFacts.rule_mul_pos tp tp
  have x : 0 ≤ (w.1+u.1)^2 := Erdos188.OrderFacts.rule_sq_nonneg
  have y : 0 ≤ (w.2+u.2)^2 := Erdos188.OrderFacts.rule_sq_nonneg
  have eq : norm2 (diff w u) + (w.1+u.1)^2 + (w.2+u.2)^2 =
      2*((4*t)^2+(16*t)^2) := by
    rw [←p.radius,←f.radius]
    dsimp [norm2,diff]; grind
  have bd : norm2 (diff w u) < t := by grind
  have lo : 0 ≤ norm2 (diff w u) := by
    have h : 0 ≤ (w.1-u.1)^2 := Erdos188.OrderFacts.rule_sq_nonneg
    have k : 0 ≤ (w.2-u.2)^2 := Erdos188.OrderFacts.rule_sq_nonneg
    dsimp [norm2,diff]; grind
  clear x y eq
  cases η <;> cases e <;> dsimp [compareAt,sgn] at a1 a2 ⊢ <;> grind

theorem all_gaps (law : Cover (datum C O a).frame)
    (p : Legal C O a e n d (4*t) w) (f : Legal C O a e n d t v)
    (g : Legal C O a e n d (16*t) u)
    (pw : Oriented (datum C O a).r n η (4*t) w)
    (pv : Oriented (datum C O a).r n η t v)
    (pu : Oriented (datum C O a).r n η (16*t) u) :
    Narrow (datum C O a).frame d (moved (datum C O a).r e w) := by
  refine ⟨moved_valid (datum C O a) e w,?_⟩
  intro m i hi ne yes
  have hd := kept.mpr ⟨hi,ne⟩
  rcases (show m = n ∨ m = !n by cases m <;> cases n <;> decide) with rfl | rfl
  · have h1 := p.same_dist f i
    have h2 := p.same_dist g i
    have s := inner_small p f pw pv
    have l := inner_big p g
    exact law.noStraddle _ hi _ _ _ yes (f.stay _ hd) (g.stay _ hd)
      (show sqd _ _ < 4 by rw [h1]; grind)
      (show 4 < sqd _ _ by rw [h2]; grind)
  · obtain ⟨q,r⟩ := cross_oblique p g pw pu i
    exact no_opposite law hi yes (law.base i hi) (g.stay _ hd) q r

theorem omitted_sign_test (complete : Complete R) (law : Cover (datum C O a).frame)
    (env : LocalEnvelope C O) (hd : d < 4)
    (p : Legal C O a e n d (4*t) w) (f : Legal C O a e n d t v)
    (g : Legal C O a e n d (16*t) u)
    (pw : Oriented (datum C O a).r n η (4*t) w)
    (pv : Oriented (datum C O a).r n η t v)
    (pu : Oriented (datum C O a).r n η (16*t) u) :
    let z := moved (datum C O a).r e w (!n) d
    C z ∧ compareAt (sqd z (anchor R (odd d))) 4 ((!e) == (!η)) := by
  have gap := all_gaps law p f g pw pv pu
  constructor
  · rcases adjacent_grid (basicScale complete) a env.env env.closed env.regular d hd _ gap n
      with ⟨h,_⟩ | ⟨h,_⟩
    · have eq := p.tangent d
      rw [sqd_symm] at eq
      exact False.elim (env.env.excludes _ _ (law.base d hd).1 h eq)
    · exact env.inside _ h
  · exact (cross_oblique p g pw pu d).1


/-- Three tests at geometric scales 1,4,16. -/
structure Triple (C O : Pt R → Prop) (a : Root R) (e n : Bool)
    (d : Nat) (t : R) (w : Pt R) : Prop where
  center : Legal C O a e n d (4*t) w
  inner : ∃ v, Legal C O a e n d t v
  outer : ∃ u, Legal C O a e n d (16*t) u

theorem triple_tail (T : Scale R) (env : Envelope C O) (hd : d < 4)
    (arm : GenuineArm C (retainedMarks d) S)
    (alt : Alternates (signMask (datum C O a).frame e) n d) :
    ∃ W : Nat → Pt R, Tail (fun k => Triple C O a e n d (T.val k) (W k)) := by
  obtain ⟨q,sq,ne⟩ := arm.nontrivial
  have qt := positive_energy ne
  have x := ((Lim.const 1600).mul_zero T.null).below 1 (by grind)
  have y := ((Lim.const 16).mul_zero T.null).square.below (energy q) (by grind)
  obtain ⟨m,b⟩ := x.both y
  have get (k : Nat) : ∃ w, m ≤ k → Triple C O a e n d (T.val k) w := by
    by_cases h : m ≤ k
    · obtain ⟨hi,lt⟩ := b k h
      have tp := T.pos k
      have ts := Erdos188.OrderFacts.rule_mul_pos tp tp
      obtain ⟨w,hw⟩ := legal_tiny env hd arm alt
        (t:=4*T.val k) ⟨by grind,by grind⟩ sq (by grind)
      exact ⟨w,fun _ => ⟨hw,
        legal_tiny env hd arm alt ⟨tp,by grind⟩ sq (by grind),
        legal_tiny env hd arm alt ⟨by grind,by grind⟩ sq lt⟩⟩
    · exact ⟨(0,0),fun yes => False.elim (h yes)⟩
  exact ⟨fun k => Classical.choose (get k),m,fun k h => Classical.choose_spec (get k) h⟩

theorem component_lim (T : Scale R) (f : Nat → R)
    (bd : Tail fun k => (f k)^2 ≤ (4*T.val k)^2) : Lim f 0 := by
  intro ε pos
  apply (bd.both (((Lim.const 4).mul_zero T.null).below _ pos)).map
  rintro k ⟨le,lt⟩
  have tp := T.pos k
  have q := Erdos188.OrderFacts.rule_mul_pos (show 0 < ε-4*T.val k by grind)
    (show 0 < ε+4*T.val k by grind)
  constructor
  · apply Classical.byContradiction
    intro no
    have p := Erdos188.OrderFacts.rule_mul_nonneg (show 0 ≤ -f k-ε by grind) (show 0 ≤ -f k+ε by grind)
    grind
  · apply Classical.byContradiction
    intro no
    have p := Erdos188.OrderFacts.rule_mul_nonneg (show 0 ≤ f k-ε by grind) (show 0 ≤ f k+ε by grind)
    grind

theorem triple_near (T : Scale R) {W : Nat → Pt R}
    (p : Tail (fun k => Triple C O a e n d (T.val k) (W k))) :
    Nearby W (0,0) := by
  constructor
  · apply component_lim T
    apply p.map
    intro k h
    have v := h.center.radius
    have y : 0 ≤ (W k).2^2 := Erdos188.OrderFacts.rule_sq_nonneg
    rw [←v]
    unfold norm2; grind
  · apply component_lim T
    apply p.map
    intro k h
    have v := h.center.radius
    have x : 0 ≤ (W k).1^2 := Erdos188.OrderFacts.rule_sq_nonneg
    rw [←v]
    unfold norm2; grind

theorem translated_near (F : Model R) (cl : ClosedEnvelope F.C) (z : Pt R)
    {W : Nat → Pt R} (p : Nearby W (0,0)) :
    Near F.frame z (fun k => plus z (W k)) := by
  have q := (Nearby.const z).add p
  have eq : plus z (0,0) = z := by dsimp [plus]; exact Prod.ext (by grind) (by grind)
  rw [eq] at q
  constructor
  · exact q.off cl
  · intro x s h
    have distance := point_continuity (Y:=fun k => plus z (W k)) (p:=z) x q.fst q.snd
    cases s
    · exact distance.above 4 h
    · exact distance.below 4 h


theorem circle_law (complete : Complete R) (env : LocalEnvelope C O)
    (hc : c < 4) (arms : KeptArms C c)
    (du : Dual (pool (signMask (datum C O a).frame)) c) :
    ReducedMirror (signMask (datum C O a).frame) c := by
  intro e n d hd alt
  have law := coord_cover complete env.env a hc arms
  have core : c ∈ retained d := kept.mpr ⟨hc,(kept.mp hd).2.symm⟩
  have hd4 := retained_lt hd
  have sh : Has (pool (signMask (datum C O a).frame)) (!n) c := by
    cases n
    · exact du.2
    · exact du.1
  obtain ⟨η,sign⟩ := sh
  obtain ⟨S,arm⟩ := arms d hd
  let T := basicScale complete
  obtain ⟨W,tail⟩ := triple_tail T env.env hd4 arm alt
  obtain ⟨k,q⟩ := tail.pick
  refine ⟨fun _ hi _ h => q.center.lock_normal hi h,η,?_,
    fun _ hi _ h => q.center.lock_other (q.center.orient core sign) hi h⟩
  let Y := fun k => moved (datum C O a).r e (W k) (!n) d
  have test : Tail fun k => C (Y k) ∧
      compareAt (sqd (Y k) (anchor R (odd d))) 4 ((!e) == (!η)) := by
    apply tail.map
    intro i h
    obtain ⟨v,hv⟩ := h.inner
    obtain ⟨u,hu⟩ := h.outer
    exact omitted_sign_test complete law env hd4 h.center hv hu
      (h.center.orient core sign) (hv.orient core sign) (hu.orient core sign)
  have near : Near (datum C O a).frame ((datum C O a).frame.z (!e) (!n) d) Y :=
    translated_near _ env.closed _ (triple_near T tail)
  apply recurring_sign law hd4 near _ (test.map fun _ h => h.2)
  intro hx
  obtain ⟨l,g,bad⟩ := (test.both hx).pick
  exact bad g.1



/-- Genuine three-arm exclusion on a fixed dual status patch.
    No supplied arc, velocity, path, pin, adjacency or projection data.
    The upstream assumptions are the closed/open envelope, common dual
    profile, per-side unsigned contact shape, and incidence at c. -/
theorem pure_circular (complete : Complete R) (D : Nat → Prop)
    (data : ∀ c < 4, D c → ∃ (C O : Pt R → Prop) (a : Root R),
      (∀ j < 4, actualDual (datum C O a).frame j ↔ D j) ∧
      LocalEnvelope C O ∧ KeptArms C c ∧
      (∀ e, ShapeInput (datum C O a).frame e) ∧
      ∀ e, ∃ n, C ((datum C O a).frame.z e n c)) : ∀ c < 4, ¬ D c := by
  have add : AdditionLaw R := ⟨fun _ => by grind,fun _ _ _ _ => by grind⟩
  apply no_reduced_dual
  intro c hc hd
  obtain ⟨C,O,a,same,loc,arms,shape,both⟩ := data c hc hd
  have law := coord_cover complete loc.env a hc arms
  have pts := kept_anchor (F:=datum C O a) hc arms
  have dense : DenseMarks (datum C O a) :=
    ⟨fun i hi => loc.env.dense _ (pts i hi),loc.closed⟩
  have pins := pinning dense (basicScale complete)
  obtain ⟨A,h,nz,tr⟩ := tracks_from_arms complete loc.env a arms
  have du := (dual_iff law hc).mpr ((same c hc).mpr hd)
  refine ⟨signMask (datum C O a).frame,
    ⟨zeros_from_pins law pins,slopes_from_pins law pins,
    fun e => shape_from_cover law (shape e),?_,
    affine_motion add nz (compatible_tracks tr),circle_law complete loc hc arms du⟩,
    fun j hj => (dual_iff law hj).trans (same j hj)⟩
  intro e
  obtain ⟨n,hn⟩ := both e
  exact ⟨n,(has_sign law e n hc).mpr hn⟩



end Erdos188.Pure.Coordinates



/-! §5.5: the two-arc switch, by *one straight segment*.
    All lengths are doubled; t,4t,16t are test radii.
    No tangent parametrizations, differentiability hypotheses or IFT. -/
namespace Erdos188.Pure.Coordinates

open Erdos188.Mixed.Coordinates
variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

variable {C O : Pt R → Prop} {a : Root R} {i d k : Nat}
  {n e s b η : Bool} {w u v : Pt R} {t l : R}

def seg (l : R) (w u : Pt R) : Pt R :=
  ((1-l)*w.1+l*u.1,(1-l)*w.2+l*u.2)
def UnitI (l : R) := 0 ≤ l ∧ l ≤ 1

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem seg_rev (l : R) (w u : Pt R) : seg l w u = seg (1-l) u w := by
  dsimp [seg]; exact Prod.ext (by grind) (by grind)

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem seg_left (w u : Pt R) : seg 0 w u = w := by
  dsimp [seg]; exact Prod.ext (by grind) (by grind)

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem seg_right (w u : Pt R) : seg 1 w u = u := by
  dsimp [seg]; exact Prod.ext (by grind) (by grind)

theorem nonneg_norm (w : Pt R) : 0 ≤ norm2 w := by
  have x : 0 ≤ w.1^2 := Erdos188.OrderFacts.rule_sq_nonneg
  have y : 0 ≤ w.2^2 := Erdos188.OrderFacts.rule_sq_nonneg
  unfold norm2; grind

theorem diff_bound (w v : Pt R) : norm2 (diff w v) ≤ 2*(norm2 w+norm2 v) := by
  have x : norm2 (diff w v)+norm2 (plus w v) = 2*(norm2 w+norm2 v) := by
    dsimp [norm2,plus,diff]; grind
  have y := nonneg_norm (plus w v)
  grind

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem seg_norm (w u : Pt R) (l : R) :
    norm2 (seg l w u) = (1-l)*norm2 w+l*norm2 u-l*(1-l)*norm2 (diff w u) := by
  dsimp [norm2,seg,diff]; grind

theorem seg_bound (hl : UnitI l) (hw : norm2 w = (4*t)^2) (hu : norm2 u = (4*t)^2) :
    norm2 (seg l w u) ≤ 16*t^2 := by
  obtain ⟨p,q⟩ := hl
  have nn := Erdos188.OrderFacts.rule_mul_nonneg
    (Erdos188.OrderFacts.rule_mul_nonneg p (show 0 ≤ 1-l by grind)) (nonneg_norm (diff w u))
  rw [seg_norm,hw,hu]
  grind

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem seg_radial (r : R) (n : Bool) (l : R) (w u : Pt R) :
    2*radial r n (seg l w u) = (1-l)*(2*radial r n w)+l*(2*radial r n u) := by
  dsimp [radial,seg]; grind

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem seg_dist (r : R) (b n : Bool) (i : Nat) (l : R) (w u x : Pt R) :
    sqd (moved r b (seg l w u) n i) x =
      (1-l)*sqd (moved r b w n i) x+l*sqd (moved r b u n i) x-
      l*(1-l)*norm2 (diff w u) := by
  dsimp [sqd,moved,plus,seg,diff,norm2]; grind

theorem interp_keep {x y h : R}
    (hl : UnitI l) (nh : 0 ≤ h)
    (sx : compareAt x 4 s) (sy : compareAt y (if s then 4 else 4+h) s) :
    compareAt ((1-l)*x+l*y-l*(1-l)*h) 4 s := by
  obtain ⟨lp,lu⟩ := hl
  cases s
  · change 4<x at sx
    change 4+h<y at sy
    change 4<_
    have r := Erdos188.OrderFacts.rule_mul_nonneg (show 0≤1-l by grind) (show 0≤x-4 by grind)
    have t2 := Erdos188.OrderFacts.rule_mul_nonneg (show 0≤l^2 from Erdos188.OrderFacts.rule_sq_nonneg) nh
    by_cases z : l=0
    · rw [z]; grind
    have u := Erdos188.OrderFacts.rule_mul_pos (show 0<l by grind) (show 0<y-(4+h) by grind)
    grind
  · change x<4 at sx
    change y<4 at sy
    change _<4
    have r := Erdos188.OrderFacts.rule_mul_nonneg (show 0≤1-l by grind) (show 0≤4-x by grind)
    have t2 := Erdos188.OrderFacts.rule_mul_nonneg (Erdos188.OrderFacts.rule_mul_nonneg lp (show 0≤1-l by grind)) nh
    by_cases z : l=0
    · rw [z]; grind
    have u := Erdos188.OrderFacts.rule_mul_pos (show 0<l by grind) (show 0<4-y by grind)
    grind


theorem Legal.other_dist {t' : R} (p : Legal C O a e n d t w)
    (f : Legal C O a e n d t' v) (j : Nat) :
    sqd (moved (datum C O a).r (!e) w n j) (plus (anchor R (odd j)) v) =
      4+2*(t^2-inner w v) := by
  rw [moved_dist (datum C O a).r_sq]
  have eq := p.rad
  have eq' := f.rad
  have h := p.radius
  have h' := f.radius
  dsimp [norm2,diff,inner] at h h' ⊢
  cases e <;> dsimp [sgn] at eq eq' ⊢ <;> grind

structure Trial (C O : Pt R → Prop) (a : Root R) (n : Bool) (i : Nat) (t : R)
    (v : Pt R) : Prop where
  belong : cell C O (odd i) (plus (anchor R (odd i)) v)
  size : norm2 v ≤ 256*t^2
  tiny : -(256*t^2) ≤ 2*radial (datum C O a).r n v ∧
    2*radial (datum C O a).r n v ≤ 256*t^2

theorem trial_of_legal {t' : R} (p : Legal C O a e n d t' v)
    (hi : i ∈ retained d) (bd : t'^2 ≤ 256*t^2) : Trial C O a n i t v := by
  refine ⟨p.stay i hi,by rw [p.radius]; exact bd,?_⟩
  have rad := p.rad
  have ts : 0 ≤ t'^2 := Erdos188.OrderFacts.rule_sq_nonneg
  cases e <;> dsimp [sgn] at rad <;> grind

theorem test_at_start (p : Triple C O a e n d t w)
    (hc : k ∈ retained d) (sign : pool (signMask (datum C O a).frame) (!n) k η)
    (hi : i ∈ retained d) (b s : Bool) :
    ∃ v, Trial C O a n i t v ∧ compareAt
      (sqd (moved (datum C O a).r b w n i) (plus (anchor R (odd i)) v)) 4 s := by
  obtain ⟨v,hv⟩ := p.inner
  obtain ⟨u,hu⟩ := p.outer
  have hw := p.center
  have m := inner_small hw hv (hw.orient hc sign) (hv.orient hc sign)
  have z := inner_big hw hu
  have ts := Erdos188.OrderFacts.rule_mul_pos hv.small.1 hv.small.1
  have vt : Trial C O a n i t v := trial_of_legal hv hi (by grind)
  have ut : Trial C O a n i t u := trial_of_legal hu hi (by grind)
  rcases (show b=e ∨ b=(!e) by cases b <;> cases e <;> decide) with rfl|rfl
  · cases s
    · refine ⟨u,ut,?_⟩
      rw [hw.same_dist hu]; change 4 < _; grind
    · refine ⟨v,vt,?_⟩
      rw [hw.same_dist hv]; change _ < 4; grind
  · cases s
    · have x : 0 ≤ (w.1-v.1)^2 := Erdos188.OrderFacts.rule_sq_nonneg
      have y : 0 ≤ (w.2-v.2)^2 := Erdos188.OrderFacts.rule_sq_nonneg
      have eq : 2*inner w v + (w.1-v.1)^2 + (w.2-v.2)^2 = (4*t)^2+t^2 := by
        rw [←hw.radius,←hv.radius]
        dsimp [inner,norm2]; grind
      refine ⟨v,vt,?_⟩
      rw [hw.other_dist hv]; change 4 < _; grind
    · have hh : Legal C O a e n d (4*(4*t)) u := by
        rw [show 4*(4*t) = 16*t by grind]; exact hu
      have more := inner_small hh hw (hh.orient hc sign) (hw.orient hc sign)
      have symm : inner u w = inner w u := by dsimp [inner]; grind
      refine ⟨u,ut,?_⟩
      rw [hw.other_dist hu]; change _ < 4; grind


/-- A test far along the second arc gives the reverse sign at both
    endpoints. A witness close to the first arc gives the forward sign
    at u with enough margin to keep the sign across the entire segment. -/
def margin (z h : R) (s : Bool) := compareAt z (if s then 4 else 4+h) s

theorem margin_pos {z h : R} (s : Bool) (hh : 0 ≤ h) (m : margin z h s) :
    compareAt z 4 s := by
  cases s <;> dsimp [margin,compareAt] at * <;> grind

theorem margin_test {r : R} (sq : r^2=3) (b n η : Bool) (j : Nat)
    (t : R) (tp : 0<t) (ts : 1600*t<1)
    {x z : Pt R} {h : R} (hx : norm2 x = (4*t)^2) (hz : norm2 z ≤ 256*t^2)
    (hh : h ≤ 64*t^2)
    (gap : 4*t < 2*sgn R η*radial r n x-2*sgn R η*radial r n z) :
    margin (sqd (moved r b x n j) (plus (anchor R (odd j)) z)) h (b == η) := by
  rw [moved_dist sq]
  have lo := nonneg_norm (diff x z)
  have hi := diff_bound x z
  rw [hx] at hi
  have t2 := Erdos188.OrderFacts.rule_mul_pos tp (show 0 < 1-1600*t by grind)
  have sqt := Erdos188.OrderFacts.rule_mul_pos tp tp
  cases b <;> cases η <;> dsimp [margin,compareAt,sgn] at gap ⊢ <;> grind

theorem sweep_close (p : Triple C O a e n d t w)
    (q : Triple C O a (!e) (!n) k t u)
    (hi : i ∈ retained d)
    (hp : ∃ j ∈ retained d, ∃ σ, pool (signMask (datum C O a).frame) (!n) j σ)
    (hq : ∃ j ∈ retained k, pool (signMask (datum C O a).frame) n j η)
    (b : Bool) (hl : UnitI l) :
    ∃ z, cell C O (odd i) z ∧ compareAt
      (sqd (moved (datum C O a).r b (seg l w u) n i) z) 4 (b == η) := by
  obtain ⟨m,hm,hq⟩ := hq
  obtain ⟨j,hj,σ,hp⟩ := hp
  obtain ⟨v,trial,hw⟩ := test_at_start p hj hp hi b (b == η)
  have tp := (Classical.choose_spec p.inner).small.1
  have ts : 1600*t<1 := by have := (Classical.choose_spec p.outer).small.2; grind
  have udir := q.center.oblique (η:=η) (q.center.orient hm (by simpa using hq))
  rw [Bool.not_not] at udir
  have h := diff_bound w u
  rw [p.center.radius,q.center.radius] at h
  have hb : norm2 (diff w u) ≤ 64*t^2 := by grind
  have m := margin_test (datum C O a).r_sq b n η i t tp ts q.center.radius trial.size hb
    (by
      have m := trial.tiny
      have t2 := Erdos188.OrderFacts.rule_mul_pos tp (show 0 < 1-1600*t by grind)
      cases η <;> dsimp [sgn] at udir ⊢ <;> grind)
  refine ⟨_,trial.belong,?_⟩
  rw [seg_dist]
  exact interp_keep hl (nonneg_norm _) hw m

theorem sweep_far (p : Triple C O a e n d t w)
    (q : Triple C O a (!e) (!n) k t u)
    (hi : i ∈ retained k)
    (hq : ∃ j ∈ retained k, pool (signMask (datum C O a).frame) n j η)
    (b : Bool) (hl : UnitI l) :
    ∃ z, cell C O (odd i) z ∧ compareAt
      (sqd (moved (datum C O a).r b (seg l w u) n i) z) 4 (!(b == η)) := by
  obtain ⟨m,hm,hq⟩ := hq
  obtain ⟨v,hv⟩ := q.outer
  have tp := (Classical.choose_spec p.inner).small.1
  have ts : 1600*t<1 := by have := hv.small.2; grind
  have udir := q.center.oblique (η:=η) (q.center.orient hm (by simpa using hq))
  have vdir := hv.oblique (η:=η) (hv.orient hm (by simpa using hq))
  rw [Bool.not_not] at udir vdir
  have h := diff_bound w u
  rw [p.center.radius,q.center.radius] at h
  have hb : norm2 (diff w u) ≤ 64*t^2 := by grind
  have vz : norm2 v ≤ 256*t^2 := by rw [hv.radius]; grind
  have hiw : 4*t < 2*sgn R (!η)*radial (datum C O a).r n w-
      2*sgn R (!η)*radial (datum C O a).r n v := by
    have tq := Erdos188.OrderFacts.rule_mul_pos tp tp
    have z := p.center.rad
    rw [show (4*t)^2=16*t^2 by grind] at z
    have t2 := Erdos188.OrderFacts.rule_mul_pos tp (show 0 < 1-1600*t by grind)
    cases η <;> cases e <;> dsimp [sgn] at vdir z ⊢ <;> grind
  have hiu : 4*t < 2*sgn R (!η)*radial (datum C O a).r n u-
      2*sgn R (!η)*radial (datum C O a).r n v := by
    cases η <;> dsimp [sgn] at vdir udir ⊢ <;> grind
  have pw := margin_test (datum C O a).r_sq b n (!η) i t tp ts p.center.radius vz hb hiw
  have pu := margin_test (datum C O a).r_sq b n (!η) i t tp ts q.center.radius vz hb hiu
  refine ⟨_,hv.stay _ hi,?_⟩
  rw [seg_dist,show (!(b == η)) = (b == !η) by cases b <;> cases η <;> rfl]
  exact interp_keep hl (nonneg_norm _) (margin_pos _ (nonneg_norm _) pw) pu


def Touched (F : Model R) (n : Bool) (d : Nat) :=
  ∃ j ∈ retained d, ∃ σ, pool (signMask F.frame) n j σ

theorem sweep_slot (complete : Complete R) (env : Envelope C O)
    (p : Triple C O a e n d t w)
    (q : Triple C O a (!e) (!n) k t u)
    (hid : i ∈ retained d) (hik : i ∈ retained k)
    (hp : Touched (datum C O a) (!n) d)
    (hq : Touched (datum C O a) n k)
    (b : Bool) (hl : UnitI l) :
    ¬C (moved (datum C O a).r b (seg l w u) n i) := by
  intro bad
  obtain ⟨j,hj,η,yes⟩ := hq
  have q' : ∃ j ∈ retained k, pool (signMask (datum C O a).frame) n j η := ⟨j,hj,yes⟩
  obtain ⟨x,cx,hx⟩ := sweep_close p q hid hp q' b hl
  obtain ⟨y,cy,hy⟩ := sweep_far p q hik q' b hl
  cases s : (b == η) <;> rw [s] at hx hy
  · exact no_straddle complete env _ _ _ _ bad cy cx hy hx
  · exact no_straddle complete env _ _ _ _ bad cx cy hx hy

theorem sweep_ends (complete : Complete R) (env : Envelope C O)
    (p : Triple C O a e n d t w)
    (q : Triple C O a (!e) (!n) k t u)
    (hid : i ∈ retained d) (hik : i ∈ retained k)
    (hp : Touched (datum C O a) (!n) d)
    (hq : Touched (datum C O a) n k)
    (b m : Bool) (hl : UnitI l) :
    ¬C (moved (datum C O a).r b (seg l w u) m i) := by
  rcases (show m=n ∨ m=(!n) by cases m <;> cases n <;> decide) with rfl|rfl
  · exact sweep_slot complete env p q hid hik hp hq b hl
  · rw [seg_rev]
    have nl : UnitI (1-l) := by unfold UnitI at hl ⊢; grind
    refine sweep_slot complete env q (by simpa using p) hik hid (by simpa using hq) hp b nl




/-- Two continuous slots cannot exchange roles if exactly one is
    covered at every point of the segment. -/
theorem seg_near {f : Nat → R} {y : R} (h : Lim f y) (w u z : Pt R) :
    Nearby (fun i => plus z (seg (f i) w u)) (plus z (seg y w u)) := by
  have h' := (Lim.const 1).sub h
  exact ⟨(Lim.const z.1).add ((h'.mul (Lim.const w.1)).add (h.mul (Lim.const u.1))),
    (Lim.const z.2).add ((h'.mul (Lim.const w.2)).add (h.mul (Lim.const u.2)))⟩

theorem no_exchange (complete : Complete R) (cl : ClosedEnvelope C) (w u X Y : Pt R)
    (all : ∀ l, UnitI l →
      (C (plus X (seg l w u)) ∧ ¬ C (plus Y (seg l w u))) ∨
      (¬ C (plus X (seg l w u)) ∧ C (plus Y (seg l w u))))
    (left : ¬C (plus X w)) (right : ¬C (plus Y u)) : False := by
  let T := basicScale complete
  let P := fun l => UnitI l ∧ C (plus Y (seg l w u))
  have p0 : P 0 := by
    have z : UnitI (0:R) := by unfold UnitI; grind
    have h := all 0 z
    rw [seg_left] at h
    exact ⟨z,by rw [seg_left]; exact (h.resolve_left (fun t => left t.1)).2⟩
  obtain ⟨r,bnd,approx⟩ := complete P ⟨0,p0⟩ ⟨1,fun _ p => p.1.2⟩
  have lo := bnd 0 p0
  have hi : r ≤ 1 := by
    apply Classical.byContradiction
    intro no
    obtain ⟨s,p,lt⟩ := approx 1 (by grind)
    exact Std.lt_irrefl (Std.lt_of_lt_of_le lt p.1.2)
  have y : C (plus Y (seg r w u)) := by
    apply Classical.byContradiction
    intro ny
    have ch (k : Nat) := approx (r-T.val k) (by have := T.pos k; grind)
    let f := fun k => Classical.choose (ch k)
    have ok (k) : P (f k) ∧ r-T.val k < f k := Classical.choose_spec (ch k)
    have lim : Lim f r := by
      intro ε hε
      apply (T.null.below ε hε).map
      intro i hi
      have fp := bnd _ (ok i).1
      have fl := (ok i).2
      grind
    obtain ⟨i,bad⟩ := ((seg_near lim w u Y).off cl ny).pick
    exact bad (ok i).1.2
  have lt : r < 1 := by
    by_cases h : r = 1
    · rw [h,seg_right] at y
      exact False.elim (right y)
    grind
  have fail : ¬C (plus X (seg r w u)) :=
    ((all r ⟨lo,hi⟩).resolve_left (fun h => h.2 y)).1
  have lim : Lim (fun i => r + T.val i) r := by
    have h := (Lim.const r).add T.null
    rw [show r+0 = r by grind] at h
    exact h
  obtain ⟨i,off,small⟩ := (((seg_near lim w u X).off cl fail).both
    (lim.below 1 lt)).pick
  have rp := T.pos i
  have good : UnitI (r+T.val i) := by unfold UnitI; grind
  have h : P (r+T.val i) := ⟨good,((all _ good).resolve_left (fun z => off z.1)).2⟩
  have := bnd _ h
  grind

theorem tilted_choice (a : Root R) (complete : Complete R) (env : LocalEnvelope C O)
    (r : R) (e : Bool) (z : Pt R)
    (gap : ∀ j < 8, j ≠ 3 → j ≠ 4 → ¬ C (plus (slot r e j) z)) :
    (O (plus (slot r e 3) z) ∧ ¬ C (plus (slot r e 4) z)) ∨
    (O (plus (slot r e 4) z) ∧ ¬ C (plus (slot r e 3) z)) := by
  let x := (1+z.1, (if e then r else -r)+z.2)
  let v : Pt R := (2,0)
  have eq (j) : plus (slot r e j) z = window x v j := by
    dsimp [plus,slot,window,x,v]; exact Prod.ext (by grind) (by grind)
  have g : Sparse C 3 (window x v 3) v := by
    intro j hj n3 n4
    rw [rebase_window,←eq]
    exact gap _ hj n3 n4
  have h := adjacent_slots (basicScale complete) a env.env env.closed env.regular g
    (show norm2 v = 4 by dsimp [norm2,v]; grind)
  rw [←window_succ,←eq,←eq] at h
  exact h


def sideAt (n : Bool) (k : Nat) := if k = 1 then n else !n

theorem adjacent_middle (a : Root R) (complete : Complete R) (env : LocalEnvelope C O)
    (r : R) (n : Bool) (z : Pt R) (pair : InteriorPair k d)
    (gap : ∀ m i, i < 4 → (i ≠ k ∨ m ≠ n) → (i ≠ d ∨ m ≠ !n) →
      ¬ C (plus (slot r (sideAt n k) (addr (sideAt n k) m i)) z)) :
    let X := slot r (sideAt n k) (addr (sideAt n k) n k)
    let Y := slot r (sideAt n k) (addr (sideAt n k) (!n) d)
    (O (plus X z) ∧ ¬ C (plus Y z)) ∨ (O (plus Y z) ∧ ¬ C (plus X z)) := by
  have h : ∀ j < 8, j ≠ 3 → j ≠ 4 → ¬ C (plus (slot r (sideAt n k) j) z) := by
    intro j hj n3 n4
    obtain ⟨m,i,hi,h⟩ := index_full (sideAt n k) hj
    rw [←h]
    apply gap _ _ hi
    · by_cases ik : i = k
      · right
        intro mn
        subst i m
        rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> cases n <;>
          simp [sideAt,addr,odd] at h <;> omega
      · exact Or.inl ik
    · by_cases id : i = d
      · right
        intro mn
        subst i m
        rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> cases n <;>
          simp [sideAt,addr,odd] at h <;> omega
      · exact Or.inl id
  have q := tilted_choice a complete env _ _ _ h
  rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> cases n <;> first | exact q | exact q.symm

theorem tested_anchor (r : R) (sq : r^2=3) (e n : Bool) (i : Nat) (z : Pt R) :
    sqd (plus (anchor R (odd i)) z) (plus (slot r e (addr e n i)) z) = 4 := by
  rw [slot_base]
  cases e <;> cases n <;> dsimp [sqd,plus,anchor,sgn] <;> grind

theorem no_middle_exchange (a : Root R) (complete : Complete R) (env : LocalEnvelope C O)
    (r : R) (sq : r^2=3) (n : Bool) (pair : InteriorPair k d)
    (ck : C (plus (anchor R (odd k)) w)) (cd : C (plus (anchor R (odd d)) u))
    (gap : ∀ l, UnitI l → ∀ m i, i < 4 → (i ≠ k ∨ m ≠ n) → (i ≠ d ∨ m ≠ !n) →
      ¬C (plus (slot r (sideAt n k) (addr (sideAt n k) m i)) (seg l w u))) : False := by
  let X := slot r (sideAt n k) (addr (sideAt n k) n k)
  let Y := slot r (sideAt n k) (addr (sideAt n k) (!n) d)
  have choice (l) (hl : UnitI l) := adjacent_middle a complete env r n (seg l w u) pair (gap l hl)
  apply no_exchange complete env.closed w u X Y
  · intro l hl
    rcases choice l hl with ⟨x,y⟩|⟨y,x⟩
    · exact Or.inl ⟨env.inside _ x,y⟩
    · exact Or.inr ⟨x,env.inside _ y⟩
  · have h := choice 0 (by unfold UnitI; grind)
    rw [seg_left] at h
    exact (h.resolve_left fun x => env.env.excludes _ _ ck x.1 (tested_anchor r sq _ _ _ _)).2
  · have h := choice 1 (by unfold UnitI; grind)
    rw [seg_right] at h
    exact (h.resolve_right fun x => env.env.excludes _ _ cd x.1 (tested_anchor r sq _ _ _ _)).2


theorem seg_miss (T : Scale R) (cl : ClosedEnvelope C) (x : Pt R) (hx : ¬C x) :
    Tail (fun j => ∀ w u : Pt R, norm2 w=(4*T.val j)^2 → norm2 u=(4*T.val j)^2 →
      ∀ l, UnitI l → ¬C (plus x (seg l w u))) := by
  obtain ⟨ε,ep,h⟩ := cl _ hx
  have p := ((Lim.const 16).mul T.null.square).below ε (by grind)
  apply p.map
  intro j hi w u hw hu l hl
  apply h
  rw [sqd_symm,distance_add]
  have b := seg_bound hl hw hu
  grind

/-- Two opposed circular arms are incompatible when the other two
    middle slots cannot be active. -/
theorem two_arc_obstruction (complete : Complete R) (env : LocalEnvelope C O)
    (law : Cover (datum C O a).frame)
    (pair : InteriorPair k d)
    (hm : NoInteriorDual (pool (signMask (datum C O a).frame)))
    {σ τ : Bool}
    (ha : Edge (signMask (datum C O a).frame e) n k σ)
    (hb : Edge (signMask (datum C O a).frame (!e)) (!n) d τ)
    {S L : State R → Prop}
    (arm : GenuineArm C (retainedMarks d) S)
    (arm' : GenuineArm C (retainedMarks k) L) : False := by
  let T := basicScale complete
  let r := (datum C O a).r
  let b := sideAt n k
  have kk := pair.swap.second
  have dd := pair.second
  have kd : k ≠ d := by unfold InteriorPair at pair; omega
  have dk : d ≠ k := Ne.symm kd
  have hk : k<4 := by omega
  have hd : d<4 := by omega
  have ck : ¬C (slot r b (addr b (!n) k)) := by
    intro yes
    exact separate hm kk n ⟨!σ,e,ha.2.1⟩ (pool_has ((has_sign law b (!n) hk).mpr yes))
  have cd : ¬C (slot r b (addr b n d)) := by
    intro yes
    exact separate hm dd n (pool_has ((has_sign law b n hd).mpr yes)) ⟨!τ,!e,hb.2.1⟩
  obtain ⟨W,tw⟩ := triple_tail T env.env hd arm (ha.alternates pair)
  obtain ⟨U,tu⟩ := triple_tail T env.env hk arm' (hb.alternates pair.swap)
  have gap := (seg_miss T env.closed _ ck).both (seg_miss T env.closed _ cd)
  obtain ⟨j,⟨p,q⟩,gk,gd⟩ := ((tw.both tu).both gap).pick
  have hp : Touched (datum C O a) (!n) d := ⟨0,kept.mpr (by omega),τ,!e,hb.1⟩
  have hq : Touched (datum C O a) n k := ⟨0,kept.mpr (by omega),σ,e,ha.1⟩
  apply no_middle_exchange a complete env r (datum C O a).r_sq n pair
    (p.center.stay k (kept.mpr ⟨hk,kd⟩)).1 (q.center.stay d (kept.mpr ⟨hd,dk⟩)).1
  intro l hl m i hi X Y
  by_cases ik : i=k
  · subst i
    have mn : m=(!n) := by
      have ne := X.resolve_left (fun no => no rfl)
      cases m <;> cases n <;> first | rfl | exact False.elim (ne rfl)
    subst m
    exact gk _ _ p.center.radius q.center.radius l hl
  by_cases id : i=d
  · subst i
    have mn : m=n := by
      have ne := Y.resolve_left (fun no => no rfl)
      cases m <;> cases n <;> first | rfl | exact False.elim (ne rfl)
    subst m
    exact gd _ _ p.center.radius q.center.radius l hl
  have h := sweep_ends complete env.env p q (kept.mpr ⟨hi,id⟩)
    (kept.mpr ⟨hi,ik⟩) hp hq (!b) m hl
  unfold moved at h
  rw [Bool.not_not] at h
  exact h



end Erdos188.Pure.Coordinates



/-! Local sparse-window obstruction, common to mixed and pure arms.
    Distances are doubled. Two opposed anchor equations have explicit
    solutions throughout an interval. No implicit-function theorem. -/
namespace Erdos188.Mixed.Mask
open Coordinates


variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {C O : Pt R → Prop} {u v t r : R} {x y : Pt R} {X Y : Nat → Pt R}
variable {m n j l : Nat} {e : Bool}

structure Context (C O : Pt R → Prop) : Prop where
  env : Envelope C O
  closed : ∀ z, ¬ C z → ∃ ε : R, 0 < ε ∧ ∀ x, sqd x z < ε → ¬ C x
  pair : ∀ a v, norm2 v = 4 → ∀ l < 7, (∀ j < 8, j ≠ l → j ≠ l+1 → ¬ C (window a v j)) →
    ¬ C (window a v l) ∨ ¬ C (window a v (l+1))

def Segment (u v x : R) := u ≤ x ∧ x ≤ v

def OpenOn (u v : R) (A : R → Prop) :=
  ∀ z, Segment u v z → A z → ∀ f, Lim f z → Tail fun n => A (f n)

/-- A connected interval in a Dedekind complete ordered field. -/
theorem interval (complete : Complete R) (le : u ≤ v) {A B : R → Prop}
    (a : OpenOn u v A) (b : OpenOn u v B)
    (cover : ∀ z, Segment u v z → A z ∨ B z)
    (sep : ∀ z, Segment u v z → A z → B z → False)
    (au : A u) : A v := by
  let t := basicScale complete
  let P := fun z => Segment u v z ∧ A z
  have first : P u := ⟨⟨Std.le_refl _,le⟩,au⟩
  obtain ⟨s,ub,approach⟩ := complete P ⟨u,first⟩ ⟨v,fun _ m => m.1.2⟩
  have seg : Segment u v s := by
    refine ⟨ub _ first,?_⟩
    by_cases e : s ≤ v
    · exact e
    · obtain ⟨x,⟨⟨_,k⟩,_⟩,lt⟩ := approach v (by grind)
      grind
  have hit : A s := by
    rcases cover s seg with m | m
    · exact m
    · have choice (n) := approach (s - t.val n) (by have := t.pos n; grind)
      let f n := Classical.choose (choice n)
      have h n : P (f n) ∧ s-t.val n < f n := Classical.choose_spec (choice n)
      have lim : Lim f s := by
        intro ε ep
        apply (t.null.below _ ep).map
        intro n hn
        have lo := (h n).2
        have hi := ub _ (h n).1
        grind
      obtain ⟨n,z⟩ := (b s seg m f lim).pick
      exact False.elim (sep _ (h n).1.1 (h n).1.2 z)
  by_cases eq : s = v
  · exact eq ▸ hit
  · have gt : 0 < v-s := by have := seg.2; grind
    have l := (Lim.const s).add t.null
    rw [show s + 0 = s by grind] at l
    obtain ⟨n,k,w⟩ := ((a s seg hit _ l).both (t.null.below _ gt)).pick
    have z := t.pos n
    have lower := seg.1
    have high := ub (s+t.val n) ⟨by unfold Segment; grind,k⟩
    grind

structure Near (X : Nat → Pt R) (x : Pt R) : Prop where
  fst : Lim (fun i => (X i).1) x.1
  snd : Lim (fun i => (X i).2) x.2

theorem Near.const (x : Pt R) : Near (fun _ => x) x := ⟨Lim.const _,Lim.const _⟩

theorem Near.dist (h : Near X x) (y : Pt R) : Lim (fun n => sqd (X n) y) (sqd x y) :=
  ((h.fst.sub (Lim.const y.1)).square).add ((h.snd.sub (Lim.const y.2)).square)

theorem Near.outside (ctx : Context C O) (h : Near X x) (no : ¬ C x) :
    Tail fun n => ¬ C (X n) := by
  obtain ⟨ε,pos,e⟩ := ctx.closed x no
  have a : sqd x x < ε := by unfold sqd; grind
  exact ((h.dist x).below ε a).map fun n k => e _ k

def Curve (u v : R) (f : R → Pt R) :=
  ∀ z, Segment u v z → ∀ g, Lim g z → Near (fun n => f (g n)) (f z)

variable {f g : R → Pt R}

theorem disjoint_arc (complete : Complete R) (ctx : Context C O) (le : u ≤ v)
    (a : Curve u v f) (b : Curve u v g)
    (cover : ∀ x, Segment u v x → C (f x) ∨ C (g x))
    (sep : ∀ x, Segment u v x → ¬ C (f x) ∨ ¬ C (g x))
    (start : C (f u)) {o : Pt R} (m : O o) {short : Bool}
    (beginning : onSide (sqd (f u) o) 4 short) :
    onSide (sqd (f v) o) 4 short := by
  let A := fun z => ¬ C (g z) ∧ onSide (sqd (f z) o) 4 short
  let B := fun z => ¬ C (f z) ∨ onSide (sqd (f z) o) 4 (!short)
  have yes : OpenOn u v A := by
    intro z seg k s l
    have r := (a z seg s l).dist o
    apply ((b z seg s l).outside ctx k.1).both
    have e := k.2
    cases short
    · exact r.above _ e
    · exact r.below _ e
  have no : OpenOn u v B := by
    intro z seg k s l
    have r := (a z seg s l).dist o
    rcases k with e|e
    · exact ((a z seg s l).outside ctx e).map fun _ z => .inl z
    · cases short
      · exact (r.below _ e).map fun _ z => .inr z
      · exact (r.above _ e).map fun _ z => .inr z
  have both (z) (h : Segment u v z) : A z ∨ B z := by
    by_cases k : C (f z)
    · have w := (sep z h).resolve_left (fun e => e k)
      have ne := ctx.env.excludes _ _ k m
      cases short <;> dsimp [A,B,onSide] <;> grind
    · exact .inr (.inl k)
  have apart (z) (h : Segment u v z) (p : A z) (q : B z) : False := by
    have k := cover z h
    cases short <;> dsimp [A,B,onSide] at p q <;> grind
  have init := (sep u ⟨Std.le_refl _,le⟩).resolve_left (fun e => e start)
  exact (interval complete le yes no both apart ⟨init,beginning⟩).2

def Crosses (C : Pt R → Prop) (a b : Pt R) :=
  ∃ z, C z ∧ ∃ short : Bool, onSide (sqd a z) 4 short ∧ onSide (sqd b z) 4 (!short)

theorem crossing_arc (complete : Complete R) (ctx : Context C O) (le : u ≤ v)
    (a : Curve u v f) (b : Curve u v g)
    (cover : ∀ x, Segment u v x → C (f x) ∨ C (g x))
    (sep : ∀ x, Segment u v x → ¬ C (f x) ∨ ¬ C (g x))
    (start : C (f u)) (swap : Crosses C (f u) (f v)) : False := by
  obtain ⟨z,c,short,d₁,d₂⟩ := swap
  obtain ⟨Y,h,t⟩ := open_approx (basicScale complete) (ctx.env.dense _ c)
  have keep (x : Pt R) (s : Bool) (e : onSide (sqd x z) 4 s) :
      Tail (fun n => onSide (sqd x (Y n)) 4 s) := by
    rw [sqd_symm] at e
    have near := t.near x s e
    apply near.map
    intro n d
    rw [sqd_symm]
    exact d
  obtain ⟨n,k,l⟩ := ((keep _ _ d₁).both (keep _ _ d₂)).pick
  have e := disjoint_arc complete ctx le a b cover sep start (h n) k
  cases short <;> dsimp [onSide] at e l <;> grind

def radial (z : R) := 4-z^2
def tilt (s : Root R) (z : R) : Pt R := (s.root (radial z), z)
def offset (m n : Nat) : R := (n:R)-1-(m:R)
def sepVec (s : Root R) (m n : Nat) (a b : Pt R) (z : R) : Pt R :=
  delta a b (tilt s z) (offset m n)
def corner (s : Root R) (m n : Nat) (e : Bool) (a b : Pt R) (z : R) :=
  let d := sepVec s m n a b z
  pinBase a d (sgn R e) (s.root (ratio (norm2 d)))
def path (s : Root R) (m n : Nat) (e : Bool) (a b : Pt R) (j : Nat) (z : R) :=
  move (corner s m n e a b z) (tilt s z) ((j:R)-(m:R))

structure Live (s : Root R) (m n : Nat) (a b : Pt R) (z : R) : Prop where
  rad : 0 < radial z
  pos : 0 < norm2 (sepVec s m n a b z)
  ratio_pos : 0 < ratio (norm2 (sepVec s m n a b z))

variable {s : Root R} {A B : Nat → Pt R} {a b : Pt R}

theorem root_lim {X : Nat → R} (s : Root R) (h : Lim X t) (p : 0 < t) :
    Lim (fun n => s.root (X n)) (s.root t) :=
  h.root s _ (s.positive _ p) (s.square _ p)

theorem tilt_lim {Z : Nat → R} (s : Root R) (h : Lim Z t) (p : 0 < radial t) :
    Near (fun n => tilt s (Z n)) (tilt s t) :=
  ⟨root_lim s ((Lim.const 4).sub h.square) p,h⟩

theorem vector_lim {Z : Nat → R} (s : Root R) (m n : Nat)
    (x : Near A a) (y : Near B b) (h : Lim Z t) (p : 0 < radial t) :
    Near (fun k => sepVec s m n (A k) (B k) (Z k)) (sepVec s m n a b t) :=
  let z := tilt_lim s h p
  ⟨(y.fst.sub x.fst).sub ((Lim.const (offset (R:=R) m n)).mul z.fst),
   (y.snd.sub x.snd).sub ((Lim.const (offset (R:=R) m n)).mul z.snd)⟩

theorem path_lim {Z : Nat → R} (s : Root R) (m n : Nat) (e : Bool) (j : Nat)
    (x : Near A a) (y : Near B b) (h : Lim Z t) (p : Live s m n a b t) :
    Near (fun k => path s m n e (A k) (B k) j (Z k)) (path s m n e a b j t) ∧
    Tail (fun k => Live s m n (A k) (B k) (Z k)) := by
  have z := tilt_lim s h p.rad
  have d := vector_lim s m n x y h p.rad
  have len := d.fst.square.add d.snd.square
  have rad := ((Lim.const 16).mul (len.inv p.pos)).sub (Lim.const 1)
  have factor := (Lim.const (sgn R e)).mul (root_lim s rad p.ratio_pos)
  have cx := x.fst.add ((d.fst.sub (factor.mul d.snd)).mul (Lim.const 2⁻¹))
  have cy := x.snd.add ((d.snd.add (factor.mul d.fst)).mul (Lim.const 2⁻¹))
  refine ⟨⟨cx.add ((Lim.const ((j:R)-(m:R))).mul z.fst),
      cy.add ((Lim.const ((j:R)-(m:R))).mul z.snd)⟩,?_⟩
  apply ((((Lim.const 4).sub h.square).above _ p.rad).both
    ((len.above _ p.pos).both (rad.above _ p.ratio_pos))).map
  exact fun _ w => ⟨w.1,w.2.1,w.2.2⟩

theorem root_unique (s : Root R) (p : 0 < r) (sq : r^2 = t) : s.root t = r := by
  have pos : 0 < t := sq ▸ Erdos188.OrderFacts.rule_sq_pos (show r ≠ 0 by grind)
  have y := s.positive _ pos
  have x := s.square _ pos
  have e : (s.root t-r)*(s.root t+r)=0 := by grind
  rcases Erdos188.OrderFacts.rule_of_mul_eq_zero e with e|e <;> grind

theorem tilt_zero (s : Root R) : tilt s 0 = (2,0) := by
  exact Prod.ext (root_unique s (by show 0 < (2:R); grind) (by dsimp [radial]; grind)) rfl

theorem sep_zero (s : Root R) (m n : Nat) :
    sepVec s m n (anchor R m) (anchor R n) 0 = (2,0) := by
  unfold sepVec
  rw [tilt_zero]
  apply Prod.ext <;> dsimp [delta,offset,anchor] <;> grind

theorem live_zero (s : Root R) (m n : Nat) :
    Live s m n (anchor R m) (anchor R n) 0 := by
  constructor
  · unfold radial; grind
  · rw [sep_zero]; dsimp [norm2]; grind
  · rw [sep_zero]; dsimp [norm2,ratio]; grind

theorem path_zero (s : Root R) (m n : Nat) (e : Bool) (j : Nat)
    (p : 0 < r) (sq : r^2 = 3) :
    path s m n e (anchor R m) (anchor R n) j 0 = slot r e j := by
  have eq : s.root (ratio (norm2 ((2,0) : Pt R))) = r :=
    root_unique s p (by dsimp [ratio,norm2]; grind)
  unfold path corner
  rw [sep_zero,tilt_zero]
  dsimp only
  rw [eq]
  cases e <;> apply Prod.ext <;>
    dsimp [slot,move,pinBase,correction,sgn,anchor] <;> grind

theorem pins (s : Root R) (m k : Nat) (e : Bool) (h : Live s m (k+1) a b t) :
    norm2 (tilt s t) = 4 ∧ sqd (path s m (k+1) e a b m t) a = 4 ∧
    sqd (path s m (k+1) e a b k t) b = 4 := by
  have z := pin_both a b (tilt s t) (offset m (k+1)) (sgn R e) s (sgn_sq _) h.pos h.ratio_pos
  change sqd (corner s m (k+1) e a b t) a = 4 ∧
    sqd (move (corner s m (k+1) e a b t) (tilt s t) (offset m (k+1))) b = 4 at z
  refine ⟨?_,?_,?_⟩
  · have sq := s.square _ h.rad
    dsimp [norm2,tilt]
    rw [sq]; dsimp [radial]; grind
  · unfold path
    rw [show ∀ x v : Pt R, move x v ((m:R)-(m:R)) = x by
      intro x v; apply Prod.ext <;> dsimp [move] <;> grind]
    exact z.1
  · have oo : offset (R:=R) m (k+1) = (k:R)-(m:R) := by
      unfold offset; rw [Erdos188.OrderFacts.rule_natCast_succ]; grind
    rw [oo] at z
    exact z.2

omit [IsStrictOrderedRing R] in
theorem path_cover (s : Root R) (m n : Nat) (e : Bool) (t : R) (a b : Pt R) :
    ∃ x, ∀ i, window x (tilt s t) i = path s m n e a b i t := by
  refine ⟨move (corner s m n e a b t) (tilt s t) (-(m:R)),?_⟩
  intro j
  apply Prod.ext <;> dsimp [move,path,window] <;> grind

theorem tail_all_subseq {A : Nat → Prop}
    (h : ∀ σ, Later σ → (∀ n, ¬A (σ n)) → False) : Tail A := by
  apply Classical.byContradiction
  intro bad
  have choose (n) : ∃ k, n ≤ k ∧ ¬A k := by
    apply Classical.byContradiction
    intro no
    exact bad ⟨n,fun k a => Classical.byContradiction (fun b => no ⟨k,a,b⟩)⟩
  exact h (fun n => Classical.choose (choose n))
    (fun i => (Classical.choose_spec (choose i)).1) (fun i => (Classical.choose_spec (choose i)).2)

/-- Uniformization over the entire short pinning interval. -/
theorem uniform_segment (d : Scale R) (P : Nat → R → Prop)
    (h : ∀ σ, Later σ → ∀ f, Lim f 0 → Tail (fun i => P (σ i) (f i))) :
    Tail (fun n => ∀ t, Segment (-(d.val n)) (d.val n) t → P n t) := by
  apply tail_all_subseq
  intro σ e fail
  have point (i) : ∃ t, Segment (-(d.val (σ i))) (d.val (σ i)) t ∧ ¬ P (σ i) t := by
    apply Classical.byContradiction
    intro no
    exact fail i (fun x b => Classical.byContradiction (fun k => no ⟨x,b,k⟩))
  let f i := Classical.choose (point i)
  have c i : Segment (-(d.val (σ i))) (d.val (σ i)) (f i) ∧ ¬ P (σ i) (f i) :=
    Classical.choose_spec (point i)
  have lim : Lim f 0 := by
    intro ε pos
    apply ((d.null.subseq e).below _ pos).map
    intro i hi
    have a := (c i).1
    unfold Segment at a; grind
  obtain ⟨i,k⟩ := (h σ e f lim).pick
  exact (c i).2 k

variable {d : Scale R} {k : Nat}

theorem endpoint_motion (s : Root R) (m n : Nat) (e up : Bool) (rp : 0 < r) (rs : r^2 = 3)
    (ha : PointJet d A (anchor R m) (0,0)) (hb : PointJet d B (anchor R n) (0,0)) (j : Nat) :
    PointJet d (fun i => path s m n e (A i) (B i) j (sgn R up * d.val i))
      (slot r e j) (tangent r e up m n j) := by
  let D : R := offset m n
  let V := step d s (sgn R up)
  have eq : ∀ i, tilt s (sgn R up * d.val i) = V i := by
    intro i
    have h : (sgn R up * d.val i)^2 = (d.val i)^2 := by
      have a := sgn_sq (R:=R) up
      rw [show (sgn R up * d.val i)^2 = (sgn R up)^2 * (d.val i)^2 by grind,a]
      grind
    dsimp [tilt,radial,V,step]
    rw [h]
  have hv := (step_data d s _ (sgn_sq up)).1
  let q := fun i => delta (A i) (B i) (V i) D
  have hq : PointJet d q (2,0) (0,-D*sgn R up) := delta_data m n _ ha hb hv
  obtain ⟨hl,_⟩ := norm_data s r rp rs hq
  let Z := fun i => pinBase (A i) (q i) (sgn R e) (s.root (ratio (norm2 (q i))))
  have hz := pin_data m r (sgn R e) _ ha hq hl
  have motion := test_motion m n r e up (Z:=Z) (V:=V) hv hz j
  have same : (fun i => path s m n e (A i) (B i) j (sgn R up * d.val i)) =
      (fun i => move (Z i) (V i) ((j:R)-(m:R))) := by
    funext i
    dsimp [path,corner,sepVec]
    rw [eq]
  rw [same]
  exact motion

def Backed (C : Pt R → Prop) (j : Nat) := C (anchor R j) ∨ C (anchor R (j+1))

theorem ends_cross (s : Root R) (m k : Nat) (e : Bool) (rp : 0 < r) (rs : r^2 = 3)
    (ha : PointJet d A (anchor R m) (0,0)) (hb : PointJet d B (anchor R (k+1)) (0,0))
    (j : Nat) (jm : j ≠ m) (jk : j ≠ k) (mark : Backed C j) :
    Tail (fun i => Crosses C (path s m (k+1) e (A i) (B i) j (-(d.val i)))
      (path s m (k+1) e (A i) (B i) j (d.val i))) := by
  have l := endpoint_motion s m (k+1) e false rp rs ha hb j
  have h := endpoint_motion s m (k+1) e true rp rs ha hb j
  have triangle (X Y : Nat → Pt R) (a b : Nat) (n : a ≠ b) (c : C (anchor R a))
      (x : Jet d (fun i => sqd (X i) (anchor R a)) 4
        (2*sgn R e*r*sgn R false*((a:R)-(b:R))))
      (y : Jet d (fun i => sqd (Y i) (anchor R a)) 4
        (2*sgn R e*r*sgn R true*((a:R)-(b:R)))) :
      Tail fun i => Crosses C (X i) (Y i) := by
    apply ((compare_root a b r e false rp x n).both (compare_root a b r e true rp y n)).map
    intro i u
    refine ⟨_,c,_,u.1,?_⟩
    have eq : (!(e == (decide (a < b) == false))) = (e == (decide (a < b) == true)) := by
      cases e <;> cases decide (a < b) <;> decide
    rw [eq]; exact u.2
  have result : Tail (fun i => Crosses C
      (path s m (k+1) e (A i) (B i) j (sgn R false * d.val i))
      (path s m (k+1) e (A i) (B i) j (sgn R true * d.val i))) := by
    rcases mark with x|x
    · exact triangle _ _ j m jm x (left_rate _ _ _ _ _ _ rs l) (left_rate _ _ _ _ _ _ rs h)
    · exact triangle _ _ (j+1) (k+1) (by omega) x
        (right_rate _ _ _ _ _ _ rs l) (right_rate _ _ _ _ _ _ rs h)
  apply result.map
  intro i a
  rw [show -(d.val i) = sgn R false * d.val i by dsimp [sgn]; grind]
  rw [show sgn R true * d.val i = d.val i by dsimp [sgn]; grind] at a
  exact a

/-- The two prescribed pins are m (using anchor m) and k (using
    anchor k+1). The remaining two slots are adjacent. A sparse
    subcase with fewer slots is automatically included. -/
theorem sparse_impossible (complete : Complete R) (ctx : Context C O)
    (rp : 0 < r) (rs : r^2 = 3) (e : Bool) (l m k : Nat) (hl : l < 7)
    (lm : l ≠ m) (lk : l ≠ k) (rm : l+1 ≠ m) (rk : l+1 ≠ k)
    (a : C (anchor R m)) (b : C (anchor R (k+1)))
    (left : Backed C l) (right : Backed C (l+1))
    (support : ∀ j < 8, j ≠ l → j ≠ l+1 → j ≠ m → j ≠ k → ¬ C (slot r e j)) : False := by
  obtain ⟨s⟩ := root_exists complete
  let d := basicScale complete
  obtain ⟨A,oa,ha⟩ := open_approx d (ctx.env.dense _ a)
  obtain ⟨B,ob,hb⟩ := open_approx d (ctx.env.dense _ b)
  let P i j := path s m (k+1) e (A i) (B i) j
  have first := ends_cross s m k e rp rs ha hb l lm lk left
  have second := ends_cross s m k e rp rs ha hb (l+1) rm rk right
  let Fine := fun i t => Live s m (k+1) (A i) (B i) t ∧
    ∀ j < 8, j ≠ l → j ≠ l+1 → ¬ C (P i j t)
  have valid : Tail (fun i => ∀ t, Segment (-(d.val i)) (d.val i) t → Fine i t) := by
    apply uniform_segment d Fine
    intro σ later f lim
    have AA : Near (fun i => A (σ i)) (anchor R m) :=
      ⟨ha.fst.lim.subseq later,ha.snd.lim.subseq later⟩
    have BB : Near (fun i => B (σ i)) (anchor R (k+1)) :=
      ⟨hb.fst.lim.subseq later,hb.snd.lim.subseq later⟩
    have L j := path_lim s m (k+1) e j AA BB lim (live_zero _ _ _)
    have all : Tail (fun i => ∀ j < 8, j ≠ l → j ≠ l+1 → ¬ C (P (σ i) j (f i))) := by
      apply tail_all
      intro j hj
      by_cases extra : j ≠ l ∧ j ≠ l+1 ∧ j ≠ m ∧ j ≠ k
      · have h := (L j).1
        rw [path_zero s m (k+1) e j rp rs] at h
        have no := support j hj extra.1 extra.2.1 extra.2.2.1 extra.2.2.2
        exact (h.outside ctx no).map fun _ g _ _ => g
      · apply (L j).2.map
        intro i live d₁ d₂ c
        obtain ⟨_,x,y⟩ := pins s m k e live
        have z : j=m ∨ j=k := by omega
        rcases z with rfl|rfl
        · exact ctx.env.excludes _ _ c (oa _) x
        · exact ctx.env.excludes _ _ c (ob _) y
    exact (L 0).2.both all
  obtain ⟨i,z,f,g⟩ := (valid.both (first.both second)).pick
  let u := -(d.val i)
  let v := d.val i
  have le : u ≤ v := by dsimp [u,v]; have := d.pos i; grind
  have curve (j) : Curve u v (P i j) :=
    fun t h q lim => (path_lim s m (k+1) e j (Near.const _) (Near.const _) lim (z _ h).1).1
  have split (t) (seg : Segment u v t) :
      (C (P i l t) ∨ C (P i (l+1) t)) ∧ (¬ C (P i l t) ∨ ¬ C (P i (l+1) t)) := by
    have ok := z t seg
    have unit := (pins s m k e ok.1).1
    obtain ⟨x,w⟩ := path_cover s m (k+1) e t (A i) (B i)
    change ∀ j, window x (tilt s t) j = P i j t at w
    constructor
    · obtain ⟨j,hj,c⟩ := ctx.env.cover x _ unit
      rw [w] at c
      by_cases first : j=l
      · exact .inl (first ▸ c)
      by_cases snd : j=l+1
      · exact .inr (snd ▸ c)
      exact False.elim (ok.2 j hj first snd c)
    · rw [← w,← w]
      exact ctx.pair x _ unit l hl (fun j h n m => by rw [w]; exact ok.2 _ h n m)
  rcases (split u ⟨Std.le_refl _,le⟩).1 with y|y
  · exact crossing_arc complete ctx le (curve l) (curve (l+1))
        (fun _ h => (split _ h).1) (fun _ h => (split _ h).2) y f
  · exact crossing_arc complete ctx le (curve (l+1)) (curve l)
        (fun _ h => (split _ h).1.symm) (fun _ h => (split _ h).2.symm) y g

/-- Every four-slot screen with a consecutive pair leaves an
    active slot outside the screen, whenever all nine marks are in C. -/
def Screen (A : Nat → Prop) :=
  ∀ l < 7, ∀ m < 8, ∀ k < 8,
    l ≠ m → l ≠ k → l+1 ≠ m → l+1 ≠ k →
      ∃ j < 8, j ≠ l ∧ j ≠ l+1 ∧ j ≠ m ∧ j ≠ k ∧ A j

theorem screen_of_nine (complete : Complete R) (ctx : Context C O)
    (rp : 0 < r) (rs : r^2 = 3) (all : ∀ i < 9, C (anchor R i)) (e : Bool) :
    Screen (fun j => C (slot r e j)) := by
  intro l hl m hm k hk lm lk rm rk
  apply Classical.byContradiction
  intro no
  exact sparse_impossible complete ctx rp rs e l m k hl lm lk rm rk
    (all m (by omega)) (all (k+1) (by omega)) (.inl (all l (by omega)))
    (.inl (all (l+1) (by omega))) (fun j hj a b c d z => no ⟨j,hj,a,b,c,d,z⟩)



end Erdos188.Mixed.Mask



/-! A strict weakening of the unsigned screen for the pure dual case.
    There is no occupancy assumption and no exclusion of a 3+1 split.
    Only a sparse 2+2 pattern is ruled out, by two explicit tilt pins. -/
namespace Erdos188.Pure

def SquareFree (T : Mask) :=
  ∀ n m, Has T n 0 → Has T (!n) 1 → Has T m 2 → Has T (!m) 3 → ∃ i < 4, Dual T i

def squareCode : Rule := Rule.all signs fun n => Rule.all signs fun m =>
  (((hit n 0).meet (hit (!n) 1)).meet ((hit m 2).meet (hit (!m) 3))).neg.join
    (Rule.any marks fun i => (hit false i).meet (hit true i))

def looseAssumptions (c : Nat) : Rule :=
  (((((arms c).meet (notAlternating c)).meet flatTests).meet tiltedTests).meet squareCode).meet
    (if c == 0 then singleMiddle else Rule.yes)

def looseViolation (c : Nat) : Rule :=
  (looseAssumptions c).meet (Rule.any signs fun n => (hit n c).meet (side c n).neg)

theorem loose_table : (looseViolation 0).table = 0 ∧ (looseViolation 1).table = 0 := by
  decide +kernel

theorem loose_probes_test {x c : Nat} {T : Mask} (enc : Models x T)
    (hm : c = 0 → NoInteriorDual T)
    (ha : ∀ d ∈ retained c, Movable T (retained d))
    (hn : ∀ d ∈ retained c, ∀ n, ¬ Alternates T n d)
    (hflat : FlatProbes T) (htilt : TiltProbes T) (ho : SquareFree T) :
    (looseAssumptions c).holds x = true := by
  unfold looseAssumptions
  simp only [Rule.meet_iff]
  refine ⟨⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩
  · exact (Rule.all_iff _ _ _).mpr fun d hd => movable_test enc (ha d hd)
  · simp only [notAlternating, Rule.all_iff, Rule.neg_iff, alt_iff enc, bmem]
    exact fun d hd n _ => hn d hd n
  · simp only [flatTests, Rule.all_iff, Rule.any_iff, Rule.join_iff, in_marks, bmem]
    intro n _ s _
    rcases hflat n s with ⟨j,hj,h⟩ | ⟨d,hd,h⟩
    · exact Or.inl ⟨j,hj,(enc n j s hj).mpr h⟩
    · exact Or.inr ⟨d,hd,fun j hj => (hit_iff enc _ (retained_lt hj)).mpr (h j hj)⟩
  · simp only [tiltedTests, Rule.all_iff, Rule.any_iff, in_marks, bmem, true_and]
    intro h _
    obtain ⟨n,hn⟩ := htilt h
    refine ⟨n, ?_⟩
    intro r hr
    obtain ⟨j,hj,hne,hv⟩ := hn r hr
    refine ⟨j,hj,?_⟩
    rw [ite_eq_right hne, enc _ _ _ hj]
    exact hv
  · simp only [squareCode, Rule.all_iff, Rule.any_iff, Rule.join_iff, Rule.neg_iff,
      Rule.meet_iff, in_marks, hit_iff enc _ (show 0 < 4 by decide),
      hit_iff enc _ (show 1 < 4 by decide), hit_iff enc _ (show 2 < 4 by decide),
      hit_iff enc _ (show 3 < 4 by decide)]
    intro n _ m _
    by_cases p : (Has T n 0 ∧ Has T (!n) 1) ∧ (Has T m 2 ∧ Has T (!m) 3)
    · obtain ⟨i,hi,hu,hv⟩ := ho n m p.1.1 p.1.2 p.2.1 p.2.2
      exact Or.inr ⟨i,hi,(hit_iff enc _ hi).mpr hu,(hit_iff enc _ hi).mpr hv⟩
    · exact Or.inl p
  · split
    · rename_i h
      exact middle_test enc (hm (by simpa using h))
    · rfl


theorem loose_reduction {c : Nat} {T : Mask} (hc : c ≤ 1)
    (hm : c = 0 → NoInteriorDual T)
    (ha : ∀ d ∈ retained c, Movable T (retained d))
    (hn : ∀ d ∈ retained c, ∀ n, ¬ Alternates T n d)
    (hflat : FlatProbes T) (htilt : TiltProbes T) (ho : SquareFree T)
    {n : Bool} (has : Has T n c) : SideWitness T c n := by
  obtain ⟨x,hx,enc⟩ := encoding T
  have h : (side c n).holds x = true := by
    have no : (looseViolation c).holds x = false := by
      rw [← (looseViolation c).sound x hx]
      rcases (show c = 0 ∨ c = 1 by omega) with rfl|rfl
      · rw [loose_table.1, Nat.zero_testBit]
      · rw [loose_table.2, Nat.zero_testBit]
    apply Classical.byContradiction
    intro bad
    have hitbad : (looseViolation c).holds x = true := by
      apply (Rule.meet_iff _ _ _).mpr
      refine ⟨loose_probes_test enc hm ha hn hflat htilt ho,?_⟩
      apply (Rule.any_iff _ _ _).mpr
      refine ⟨n,bmem n,?_⟩
      rw [Rule.meet_iff, Rule.neg_iff, hit_iff enc _ (by omega)]
      exact ⟨has,bad⟩
    rw [no] at hitbad
    contradiction
  obtain ⟨s,_,p⟩ := (Rule.any_iff _ _ _).mp h
  rw [Rule.meet_iff, Rule.join_iff, enc n c s (by omega)] at p
  refine ⟨s,p.1,?_⟩
  rcases p.2 with h'|h'
  · obtain ⟨t,_,ht⟩ := (Rule.any_iff _ _ _).mp h'
    rw [Rule.meet_iff, Rule.meet_iff, enc _ _ _ (by split <;> decide),
      enc _ 2 _ (by decide), enc _ 3 _ (by decide)] at ht
    left
    exact ⟨t,by simpa using ht.1.1,ht.1.2,ht.2⟩
  · obtain ⟨⟨k,l,r⟩,hk,ht⟩ := (Rule.any_iff _ _ _).mp h'
    obtain ⟨lk,lr,rt,ck,cl,cr,kl,kr⟩ := from_choices hc hk
    dsimp only at ht
    rw [Rule.meet_iff, Rule.meet_iff, Rule.meet_iff, enc _ k _ lk, enc _ l _ (by omega),
      enc _ r _ rt] at ht
    right
    refine ⟨k,l,r,lk,lr,rt,ck,cl,cr,kl,kr,ht.1.1.1,ht.1.1.2,ht.1.2,?_⟩
    intro hz hne
    have he := ht.2
    unfold extra at he
    rw [ite_eq_left (by simp [hz,hne]), Rule.join_iff, enc _ 0 _ (by decide)] at he
    by_cases e : k = 2
    · subst k
      simpa [enc _ 3 _ (by decide)] using he
    · simpa [e,enc _ 3 _ (by decide)] using he

theorem loose_pair_obstruction (U : PairMask) (c : Nat) (hc : c ≤ 1)
    (hm : c = 0 → NoInteriorDual (pool U))
    (dual : Dual (pool U) c) (ha : ∀ d ∈ retained c, Movable (pool U) (retained d))
    (hn : ∀ e, ∀ d ∈ retained c, ∀ n, ¬ Alternates (U e) n d)
    (hflat : ∀ e, FlatProbes (U e)) (htilt : ∀ e, TiltProbes (U e))
    (ho : ∀ e, SquareFree (U e)) : False := by
  apply pure_projection _ c hc hm _ ha
  intro n
  have hs : Has (pool U) n c := by cases n; exact dual.1; exact dual.2
  obtain ⟨s,e,he⟩ := hs
  have incl : ∀ m j t, U e m j t → pool U m j t := fun _ _ _ h => ⟨e,h⟩
  have middle : c = 0 → NoInteriorDual (U e) := by
    intro hz i hi p q hp hq
    exact hm hz i hi p q (incl _ _ _ hp) (incl _ _ _ hq)
  exact (loose_reduction hc middle (fun d hd => (ha d hd).restrict incl) (hn e)
    (hflat e) (htilt e) (ho e) (n := n) ⟨s,he⟩).weaken incl



theorem SquareFree.reverse {T : Mask} (h : SquareFree T) : SquareFree (reverseMask T) := by
  intro n m h0 h1 h2 h3
  have hp : Has T (!(!m)) 1 := by rw [Bool.not_not]; exact h2
  have hq : Has T (!(!n)) 3 := by rw [Bool.not_not]; exact h0
  obtain ⟨i,hi,dual⟩ := h (!m) (!n) h3 hp h1 hq
  refine ⟨3-i,by omega,?_⟩
  change Dual T (3-(3-i))
  rwa [opp_index hi]




variable {U : PairMask} {e n s : Bool} {c d : Nat}

theorem no_balanced_dual (hc : c < 4) (dual : Dual (pool U) c)
    (hm : Endpoint c → NoInteriorDual (pool U))
    (moves : Motions (pool U) c)
    (flat : ∀ e, FlatProbes (U e)) (tilt : ∀ e, TiltProbes (U e))
    (sq : ∀ e, SquareFree (U e))
    (no : ∀ e, ∀ d ∈ retained c, ∀ n, ¬Alternates (U e) n d) : False := by
  by_cases lo : c≤1
  · exact loose_pair_obstruction U c lo (fun eq => hm (Or.inl eq))
      dual moves no flat tilt sq
  have mid : 3-c = 0 → NoInteriorDual (pool (reversePair U)) := by
    intro h i hi s t a b
    have ii : i=1 ∨ i=2 := by simpa using hi
    exact hm (Or.inr (by omega)) (3-i) (by simp; omega) s t a b
  have rev : Dual (pool (reversePair U)) (3-c) := by
    change Dual (pool U) (3-(3-c))
    rwa [opp_index hc]
  apply loose_pair_obstruction (reversePair U) (3-c) (by omega) mid rev _ _
    (fun e => (flat e).reverse) (fun e => (tilt e).reverse) (fun e => (sq e).reverse)
  · intro d hd
    have d4 := retained_lt hd
    have mem : 3-d ∈ retained c := by rw [kept] at *; omega
    have p := (moves _ mem).reverse (by omega)
    rw [opp_index d4] at p
    exact p
  · intro e d hd n alt
    have d4 := retained_lt hd
    have mem : 3-d ∈ retained c := by rw [kept] at *; omega
    exact no e _ mem n (Alternates.reverse d4 alt)

/-- The side opposite any actual alternating arm has an m-contact
    across d from c. This part does not use any occupancy input. -/
theorem away_from_dual
    (hc : c < 4) (hd : d ∈ retained c) (du : Dual (pool U) c)
    (moves : Motions (pool U) c) (tilt : ∀ h, TiltProbes (U h))
    (law : ReducedMirror U c) (alt : Alternates (U e) n d) :
    (d=1 ∨ d=2) ∧ ∃ η, pool U (!n) c η ∧ U (!e) (!n) d (!η) ∧
      ∃ j < 4, ((j < d ∧ d < c) ∨ (c < d ∧ d < j)) ∧ U (!e) (!n) j η := by
  obtain ⟨fix,η,om,lock⟩ := law e n d hd alt
  have probes := tilt (!e)
  obtain ⟨d4,dc⟩ := kept.mp hd
  have cmark := kept.mpr (show c < 4 ∧ c ≠ d from ⟨hc,Ne.symm dc⟩)
  have mc : pool U (!n) c η := by
    have h : Has (pool U) (!n) c := by cases n; exact du.2; exact du.1
    obtain ⟨t,ht⟩ := h
    exact (lock c cmark t ht) ▸ ht
  have md : pool U (!n) d (!η) := ⟨!e,om⟩
  have fit := hit_pair d4 probes fix
    (fun i hi r hr => lock i hi r ⟨!e,hr⟩)
  have away : ∃ j ∈ retained d, U (!e) (!n) j η ∧ dir j d η ≠ dir c d η := by
    rcases fit (!(dir c d η)) with ⟨nd,i,hi,u,eq⟩ | ⟨_,j,hj,v,eq⟩
    · obtain ⟨i4,id⟩ := kept.mp hi
      have same := same_dir moves i4 hc d4 id (Ne.symm dc) (Or.inr (Or.inl rfl))
        (n:=n) (s:=e) ⟨!e,u⟩ ⟨!e,nd⟩ mc md
      rw [same] at eq
      exact False.elim ((show ∀ r : Bool, r ≠ (!r) by decide) _ eq)
    · exact ⟨j,hj,v,by rw [eq]; cases dir c d η <;> decide⟩
  obtain ⟨j,hj,v,diff⟩ := away
  obtain ⟨j4,jd⟩ := kept.mp hj
  have splitSides : ¬(j < d ↔ c < d) := mt dir_iff.mpr diff
  have di : d = 1 ∨ d = 2 := by omega
  exact ⟨di,η,mc,om,j,j4,by omega,v⟩

theorem no_inner_three (hc : c < 4) (inner : c=1 ∨ c=2)
    (hd : d ∈ retained c) (du : Dual (pool U) c)
    (moves : Motions (pool U) c) (tilt : ∀ h, TiltProbes (U h))
    (law : ReducedMirror U c) (alt : Alternates (U e) n d) : False := by
  obtain ⟨di,η,mc,md,j,j4,pos,mj⟩ := away_from_dual hc hd du moves tilt law alt
  obtain ⟨s,left,middle,right⟩ := alt
  obtain ⟨d4,ne⟩ := kept.mp hd
  have blocks (f : Nat) (fx : f ∈ retained c)
      (fc : c ∈ retained f) (fd : d ∈ retained f) (fj : j ∈ retained f)
      (nc : U e n c (!s)) (nj : U e n j s) : False := by
    have pa := oriented (T:=pool U) (n:=n) (s:=s) ⟨e,nj⟩ ⟨e,nc⟩ (by omega) fj fc
    have pb := oriented (T:=pool U) (n:=!n) (s:=η) mc ⟨!e,md⟩ (by omega) fc fd
    have pc := oriented (T:=pool U) (n:=!n) (s:=η) ⟨!e,mj⟩ ⟨!e,md⟩ (by omega) fj fd
    apply opp_blocks (moves f fx) pa pb
    intro up
    refine ⟨!n,?_⟩
    by_cases eq : dir c d η = up
    · exact eq ▸ pb
    · have neq : dir c d η ≠ dir j d η := mt dir_iff.mp (by omega)
      have v : dir j d η = up := by
        generalize dir c d η = a at *
        generalize dir j d η = b at *
        cases a <;> cases b <;> cases up <;> first | rfl | contradiction
      exact v ▸ pc
  rcases inner with rfl|rfl
  · have de : d=2 := by omega
    have je : j=3 := by omega
    subst d j
    exact blocks 0 (by decide) (by decide) (by decide) (by decide) middle right
  · have de : d=1 := by omega
    have je : j=0 := by omega
    subst d j
    exact blocks 3 (by decide) (by decide) (by decide) (by decide) middle left



/-- For an endpoint center the middle marks are already non-dual.
    Consequently both slopes on the reverse side need a survivor on
    the opposite normal; its two flanking sites have to be 0 and 3. -/
theorem opposite_edge {k : Nat}
    (hd : d ∈ retained c) (pair : InteriorPair k d)
    (hm : NoInteriorDual (pool U))
    (tilt : ∀ h, TiltProbes (U h))
    (law : ReducedMirror U c) (edge : Edge (U e) n k s) :
    ∃ η, Edge (U (!e)) (!n) d η := by
  obtain ⟨fix,η,om,lock⟩ := law e n d hd (edge.alternates pair)
  have h := hit_pair (retained_lt hd) (tilt (!e)) fix
    (fun i hi r hr => lock i hi r ⟨!e,hr⟩)
  have on_m (up : Bool) :
      ∃ j ∈ retained d, U (!e) (!n) j η ∧ dir j d η = up := by
    rcases h up with ⟨nd,_⟩ | ⟨_,yes⟩
    · exact False.elim (separate hm pair.second n ⟨!e,!e,nd⟩ ⟨!η,!e,om⟩)
    · exact yes
  have f (j) (hj : j ∈ retained d) (p : U (!e) (!n) j η) : j = 0 ∨ j = 3 := by
    have ne : j ≠ k := by
      intro eq; subst j
      exact separate hm pair.swap.second n ⟨!s,e,edge.2.1⟩ ⟨η,!e,p⟩
    obtain ⟨j4,jd⟩ := kept.mp hj
    unfold InteriorPair at pair; omega
  obtain ⟨i,hi,p,pi⟩ := on_m η
  obtain ⟨j,hj,q,qj⟩ := on_m (!η)
  have i0 := f i hi p
  have j3 := f j hj q
  have iL : i<d := by
    unfold dir at pi
    split at pi
    · assumption
    · cases η <;> contradiction
  have jR : ¬ j<d := by
    unfold dir at qj
    split at qj
    · cases η <;> contradiction
    · assumption
  have dd := pair.second
  have ii : i=0 := by omega
  have jj : j=3 := by omega
  subst i j
  exact ⟨η,p,om,q⟩

/-- All retained alternations are excluded by the one-arm and
    two-arm geometric tests. -/
def SwitchLaw (U : PairMask) (c : Nat) :=
  ∀ e n k d s t, InteriorPair k d → d ∈ retained c → k ∈ retained c →
  NoInteriorDual (pool U) → Edge (U e) n k s → Edge (U (!e)) (!n) d t → False

theorem no_three_mirror
    (hc : c < 4) (du : Dual (pool U) c)
    (hm : Endpoint c → NoInteriorDual (pool U))
    (moves : Motions (pool U) c) (tilt : ∀ h, TiltProbes (U h))
    (single : ReducedMirror U c) (both : SwitchLaw U c) :
    ∀ e, ∀ d ∈ retained c, ∀ n, ¬ Alternates (U e) n d := by
  intro e d hd n alt
  by_cases inside : c=1 ∨ c=2
  · exact no_inner_three hc inside hd du moves tilt single alt
  have out : Endpoint c := by unfold Endpoint; omega
  have di := (away_from_dual hc hd du moves tilt single alt).1
  let k := mid d
  have pair : InteriorPair k d := by
    rcases di with rfl|rfl
    · exact Or.inr ⟨rfl,rfl⟩
    · exact Or.inl ⟨rfl,rfl⟩
  have hk : k ∈ retained c := by
    have := pair.swap.second
    exact kept.mpr (by omega)
  obtain ⟨s,sign⟩ := alt
  have edge : Edge (U e) n k s := by rcases di with rfl|rfl <;> exact sign
  obtain ⟨t,back⟩ := opposite_edge hd pair (hm out) tilt single edge
  exact both e n k d s t pair hd hk (hm out) edge back

structure CleanData (U : PairMask) (c : Nat) : Prop where
  flat : ∀ e, FlatProbes (U e)
  tilt : ∀ e, TiltProbes (U e)
  sq : ∀ e, SquareFree (U e)
  moves : Motions (pool U) c
  single : ReducedMirror U c
  both : SwitchLaw U c

theorem no_clean_dual (hc : c < 4) (du : Dual (pool U) c)
    (hm : Endpoint c → NoInteriorDual (pool U)) (p : CleanData U c) : False :=
  no_balanced_dual hc du hm p.moves p.flat p.tilt p.sq
    (no_three_mirror hc du hm p.moves p.tilt p.single p.both)




namespace Coordinates


open Erdos188.Mixed.Coordinates
variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

variable {C O : Pt R → Prop} {a : Root R} {i c d : Nat}
  {n e s : Bool}

theorem sparse_context (complete : Complete R) (a : Root R) (env : LocalEnvelope C O) :
    Erdos188.Mixed.Mask.Context C O := by
  refine ⟨env.env,env.closed,?_⟩
  intro z v unit l _ gap
  have g : Sparse C l (window z v l) v := by
    intro j hj nj nk
    rw [rebase_window]
    exact gap _ hj nj nk
  have h := adjacent_slots (basicScale complete) a env.env env.closed env.regular g unit
  rw [←window_succ] at h
  exact h.symm.imp And.right And.right

def fourSlots (e n m : Bool) := [addr e n 0,addr e (!n) 1,addr e m 2,addr e (!m) 3]

theorem square_indices (e n m : Bool) :
    ∃ l j k : Nat, l<7 ∧ j<8 ∧ k<8 ∧ HMod.hMod j 2=1 ∧ HMod.hMod k 2=0 ∧ l≠j ∧ l≠k ∧
      l+1≠j ∧ l+1≠k ∧ ∀ i ∈ fourSlots e n m, i=l ∨ i=l+1 ∨ i=j ∨ i=k := by
  cases e <;> cases n <;> cases m
  · exact ⟨1,5,6,by decide⟩
  · exact ⟨1,7,4,by decide⟩
  · exact ⟨5,3,0,by decide⟩
  · exact ⟨3,7,0,by decide⟩
  · exact ⟨3,7,0,by decide⟩
  · exact ⟨5,3,0,by decide⟩
  · exact ⟨1,7,4,by decide⟩
  · exact ⟨1,5,6,by decide⟩

theorem square_free (complete : Complete R) (env : LocalEnvelope C O)
    (law : Cover (datum C O a).frame) (e : Bool) :
    SquareFree (signMask (datum C O a).frame e) := by
  intro n m h0 h1 h2 h3
  apply Classical.byContradiction
  intro bad
  let F := datum C O a
  have single {x y : Bool} {i : Nat} (hi : i<4)
      (ha : Has (signMask F.frame e) x i) (hb : Has (signMask F.frame e) y i) : x=y := by
    cases x <;> cases y
    · rfl
    · exact False.elim (bad ⟨i,hi,ha,hb⟩)
    · exact False.elim (bad ⟨i,hi,hb,ha⟩)
    · rfl
  have cover (j : Nat) (hj : j<8) (pos : C (slot F.r e j)) : j ∈ fourSlots e n m := by
    obtain ⟨x,i,hi,rfl⟩ := index_full e hj
    have px := (has_sign law e x hi).mpr pos
    unfold fourSlots
    rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega) with rfl|rfl|rfl|rfl
    · rw [single hi px h0]; simp
    · rw [single hi px h1]; simp
    · rw [single hi px h2]; simp
    · rw [single hi px h3]; simp
  have base (j : Nat) (hj : j<8) (j1 : HMod.hMod j 2=1) : C (anchor R j) := by
    have p : C (anchor R (odd (j/2))) := (law.base _ (by omega)).1
    rwa [show odd (j/2)=j by unfold odd; omega] at p
  have backed (j : Nat) (hj : j<8) : Erdos188.Mixed.Mask.Backed C j := by
    by_cases h : HMod.hMod j 2=1
    · exact Or.inl (base j hj h)
    · exact Or.inr (base (j+1) (by omega) (by omega))
  obtain ⟨l,j,k,hl,hj,hk,p,q,x,y,z,h,showing⟩ := square_indices e n m
  apply Erdos188.Mixed.Mask.sparse_impossible complete (sparse_context complete a env)
    F.r_pos F.r_sq e l j k hl x y z h (base j hj p) (base (k+1) (by omega) (by omega))
    (backed l (by omega)) (backed (l+1) (by omega))
  intro i hi no1 no2 no3 no4 yes
  rcases showing i (cover i hi yes) with h'|h'|h'|h' <;> contradiction




theorem clean_data (complete : Complete R) (env : LocalEnvelope C O) (hc : c<4)
    (du : actualDual (datum C O a).frame c) (arms : KeptArms C c) :
    CleanData (signMask (datum C O a).frame) c := by
  have add : AdditionLaw R := ⟨fun _ => by grind,fun _ _ _ _ => by grind⟩
  have law := coord_cover complete env.env a hc arms
  have pts := kept_anchor (F:=datum C O a) hc arms
  have dense : DenseMarks (datum C O a) :=
    ⟨fun i hi => env.env.dense _ (pts i hi),env.closed⟩
  have pins := pinning dense (basicScale complete)
  obtain ⟨A,h,nz,tr⟩ := tracks_from_arms complete env.env a arms
  have yes := (dual_iff law hc).mpr du
  refine ⟨zeros_from_pins law pins,slopes_from_pins law pins,
    square_free complete env law,affine_motion add nz (compatible_tracks tr),
    circle_law complete env hc arms yes,?_⟩
  intro e n k d s t pair hd hk hm ha hb
  obtain ⟨S,arm⟩ := arms d hd
  obtain ⟨L,arm'⟩ := arms k hk
  exact two_arc_obstruction complete env law pair hm ha hb arm arm'

/-- A prioritized dual site cannot have all three genuine arms.
    Priority means: prefer 1 or 2 to an endpoint when possible.
    No contact status beyond that priority and the two contacts
    at c are specified. -/
theorem pure_three (complete : Complete R) (env : LocalEnvelope C O) (hc : c<4)
    (du : actualDual (datum C O a).frame c)
    (priority : Endpoint c → ∀ j, j=1 ∨ j=2 → ¬ actualDual (datum C O a).frame j)
    (arms : KeptArms C c) : False := by
  have law := coord_cover complete env.env a hc arms
  apply no_clean_dual hc ((dual_iff law hc).mpr du) _ (clean_data complete env hc du arms)
  intro ep i hi s t p q
  have marked : i=1 ∨ i=2 := by simpa using hi
  exact priority ep i marked ((dual_iff law (by omega)).mp ⟨⟨s,p⟩,⟨t,q⟩⟩)

theorem pure_no_dual (complete : Complete R) (D : Nat → Prop)
    (data : ∀ c < 4, D c → ∃ (C O : Pt R → Prop) (a : Root R),
      (∀ j < 4, actualDual (datum C O a).frame j ↔ D j) ∧
      LocalEnvelope C O ∧ KeptArms C c) : ∀ c < 4, ¬ D c := by
  have inner (j) (hj : j=1 ∨ j=2) (active : D j) : False := by
    obtain ⟨C,O,a,m,h,arms⟩ := data j (by omega) active
    exact pure_three complete h (by omega) ((m j (by omega)).mpr active)
      (fun ep => False.elim (by unfold Endpoint at ep; omega)) arms
  intro c hc active
  obtain ⟨C,O,a,m,h,arms⟩ := data c hc active
  exact pure_three complete h hc ((m c hc).mpr active)
    (fun _ j hj hu => inner j hj ((m j (by omega)).mp hu)) arms




end Coordinates

end Erdos188.Pure



/-! Pure branch: a single-type alternation, *without* any dual site.
    Repeated orientations are obtained by a two-color thinning, so the
    arc need not even be given as a parametrized curve. -/
namespace Erdos188.Pure.Coordinates

open Erdos188.Mixed.Coordinates
variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

variable {C O : Pt R → Prop} {a : Root R} {i d k : Nat}
  {n e s b η : Bool} {w u v : Pt R} {t x y : R}

theorem Legal.direction (p : Legal C O a e n d t w) :
    ∃ η, Oriented (datum C O a).r n η t w := by
  rcases p.large_axis with h|h
  · exact ⟨false,by dsimp [Oriented,sgn]; grind⟩
  · exact ⟨true,by dsimp [Oriented,sgn]; grind⟩

theorem often_bool {P : Nat → Bool → Prop} (h : Tail fun j => ∃ η, P j η) :
    ∃ η, ∀ Q : Nat → Prop, Tail Q → ∃ j, P j η ∧ Q j := by
  apply Classical.byContradiction
  intro fail
  have no (η : Bool) : Tail fun j => ¬P j η := by
    apply Classical.byContradiction
    intro bad
    apply fail
    refine ⟨η,?_⟩
    intro Q t
    apply Classical.byContradiction
    intro b
    exact bad (t.map fun j g f => b ⟨j,f,g⟩)
  obtain ⟨j,⟨η,yes⟩,u,v⟩ := (h.both ((no false).both (no true))).pick
  cases η
  · exact u yes
  · exact v yes

theorem inner_frequent (p : Legal C O a e n d t w) (f : Legal C O a e n d x v)
    (gap : 2*x < t)
    (pw : Oriented (datum C O a).r n η t w) (pv : Oriented (datum C O a).r n η x v) :
    x^2 < inner w v := by
  let r := (datum C O a).r
  let P := radial r n w
  let Q := radial r n v
  let A := along r n w
  let B := along r n v
  have eq : 12*inner w v = 3*P*Q+A*B := inner_axes (datum C O a).r_sq n w v
  have xp := f.small.1
  have tp := p.small.1
  have h : -t<100*P ∧ 100*P<t := p.small_rad
  have k : -x<100*Q ∧ 100*Q<x := f.small_rad
  have h1 := Erdos188.OrderFacts.rule_mul_pos (show 0<t+P by grind) (show 0<x+Q by grind)
  have h2 := Erdos188.OrderFacts.rule_mul_pos (show 0<t-P by grind) (show 0<x-Q by grind)
  have l : 3*t < sgn R η*A := pw.1
  have m : 3*x < sgn R η*B := pv.1
  have ab := Erdos188.OrderFacts.rule_mul_pos (show 0<sgn R η*A-3*t by grind)
    (show 0<sgn R η*B by grind)
  have bb := Erdos188.OrderFacts.rule_mul_pos tp (show 0<sgn R η*B-3*x by grind)
  have mult := Erdos188.OrderFacts.rule_mul_pos xp (show 0<t-2*x by grind)
  cases η <;> dsimp [sgn] at ab bb <;> grind

theorem inner_far (p : Legal C O a e n d t w) (f : Legal C O a e n d y u)
    (gap : t < y) : inner w u < y^2 := by
  have nn := nonneg_norm (diff w u)
  have eq : 2*inner w u + norm2 (diff w u) = t^2+y^2 := by
    rw [←p.radius,←f.radius]
    dsimp [inner,norm2,diff]; grind
  have a := p.small.1
  have b := Erdos188.OrderFacts.rule_mul_pos (show 0<y+t by grind) (show 0<y-t by grind)
  grind

theorem no_transverse_gap (complete : Complete R) (env : LocalEnvelope C O)
    (law : Cover (datum C O a).frame) (hd : d<4)
    (p : Legal C O a e n d t w) (f : Legal C O a e n d x v) (g : Legal C O a e n d y u)
    (small : 2*x<t) (big : t<y)
    (pw : Oriented (datum C O a).r n η t w) (pv : Oriented (datum C O a).r n η x v)
    (no : ∀ j < 4, ¬ C (moved (datum C O a).r e w (!n) j)) : False := by
  have gap : Narrow (datum C O a).frame d (moved (datum C O a).r e w) := by
    refine ⟨moved_valid (datum C O a) e w,?_⟩
    intro m i hi ne yes
    have hd := kept.mpr ⟨hi,ne⟩
    rcases (show m=n ∨ m=(!n) by cases m <;> cases n <;> decide) with rfl|rfl
    · have h1 := p.same_dist f i
      have h2 := p.same_dist g i
      have s := inner_frequent p f small pw pv
      have l := inner_far p g big
      exact law.noStraddle _ hi _ _ _ yes (f.stay _ hd) (g.stay _ hd)
        (show sqd _ _ < 4 by rw [h1]; grind)
        (show 4 < sqd _ _ by rw [h2]; grind)
    · exact no i hi yes
  rcases adjacent_grid (basicScale complete) a env.env env.closed env.regular d hd _ gap n
    with ⟨h,_⟩ | ⟨h,_⟩
  · have eq := p.tangent d
    rw [sqd_symm] at eq
    exact env.env.excludes _ _ (law.base d hd).1 h eq
  · exact no d hd (env.inside _ h)


theorem absent_transverse (complete : Complete R) (env : LocalEnvelope C O)
    (law : Cover (datum C O a).frame) (hd : d<4) {S : State R → Prop}
    (arm : GenuineArm C (retainedMarks d) S)
    (alt : Alternates (signMask (datum C O a).frame e) n d)
    (no : ∀ j<4, ¬ C ((datum C O a).frame.z (!e) (!n) j)) : False := by
  let T := basicScale complete
  let r := (datum C O a).r
  obtain ⟨W,h⟩ := triple_tail T env.env hd arm alt
  have lim := triple_near T h
  let P := fun k η => Oriented r n η (4*T.val k) (W k)
  have ok : Tail (fun k => ∃ η, P k η) := h.map fun i g => g.center.direction
  obtain ⟨η,many⟩ := often_bool ok
  obtain ⟨j,p⟩ := h.pick
  have miss : Tail (fun k => ∀ i<4, ¬ C (moved r e (W k) (!n) i)) := by
    apply tail_all (P:=fun i k => ¬ C (moved r e (W k) (!n) i))
    intro i hi
    exact (translated_near (datum C O a) env.closed
      ((datum C O a).frame.z (!e) (!n) i) lim).outside (no i hi)
  obtain ⟨k,dir,⟨q,absent⟩,small⟩ := many _ ((h.both miss).both
      (((Lim.const 4).mul_zero T.null).below _ p.center.small.1))
  obtain ⟨z,dir',f,sm⟩ := many _ (h.both
    (((Lim.const 8).mul_zero T.null).below _ q.center.small.1))
  exact no_transverse_gap complete env law hd q.center f.center p.center
    (by grind) small dir dir' absent

theorem no_single_alt (complete : Complete R) (env : LocalEnvelope C O)
    (law : Cover (datum C O a).frame) (hd : d<4) {S : State R → Prop}
    (arm : GenuineArm C (retainedMarks d) S)
    (single : ∀ j<4, ¬actualDual (datum C O a).frame j)
    (probes : ∀ b, TiltProbes (signMask (datum C O a).frame b))
    (alt : Alternates (signMask (datum C O a).frame e) n d) : False := by
  have unique (j) (hj : j<4) (side : Bool)
      (p : Has (signMask (datum C O a).frame side) n j) :
      ¬ C ((datum C O a).frame.z (!e) (!n) j) := by
    intro q
    have contact := (has_sign law side n hj).mp p
    apply single j hj
    cases n
    · exact ⟨⟨side,contact⟩,!e,q⟩
    · exact ⟨⟨!e,q⟩,side,contact⟩
  have fixed (j) (hj : j ∈ retained d) : Has (signMask (datum C O a).frame e) n j := by
    obtain ⟨s,x,y,z⟩ := alt
    obtain ⟨j4,ne⟩ := kept.mp hj
    have f : j=lft d ∨ j=mid d ∨ j=rgt d := by
      unfold lft mid rgt; split <;> split <;> split <;> omega
    rcases f with rfl|rfl|rfl
    · exact ⟨s,x⟩
    · exact ⟨!s,y⟩
    · exact ⟨s,z⟩
  obtain ⟨W,k⟩ := triple_tail (basicScale complete) env.env hd arm alt
  obtain ⟨_,p⟩ := k.pick
  have un (j) (hj : j ∈ retained d) (s) (h : signMask (datum C O a).frame (!e) (!n) j s) :
      s = true := False.elim (unique j (retained_lt hj) e (fixed j hj) h.1)
  have ne : Has (signMask (datum C O a).frame (!e)) n d := by
    rcases hit_pair hd (probes (!e)) (n:=n) (s:=e)
      (fun j hj _ hs => p.center.lock_normal hj hs) un true with
      ⟨x,_⟩|⟨_,j,hj,h,_⟩
    · exact ⟨!e,x⟩
    · exact False.elim (unique j (retained_lt hj) e (fixed j hj) h.1)
  apply absent_transverse complete env law hd arm alt
  intro j hj
  by_cases eq : j=d
  · subst j; exact unique d hd (!e) ne
  · exact unique j hj e (fixed j (kept.mpr ⟨hj,eq⟩))




def noDualCode := Rule.all marks fun i => ((hit false i).meet (hit true i)).neg
def noAltCode := Rule.all marks fun d => Rule.all signs fun n => (alternatingRule n d).neg
def orderedCode := Rule.any signs fun n =>
  ((hit n 0).meet (hit n 1)).meet ((hit (!n) 2).meet (hit (!n) 3))
def allMoves := Rule.all marks fun d => arm (retained d)
def singleViolation :=
  ((((((noDualCode.meet allMoves).meet noAltCode).meet flatTests).meet tiltedTests).meet squareCode).meet
    orderedCode.neg)

theorem single_table : singleViolation.table = 0 := by decide +kernel

theorem single_order {T : Mask} (no : ∀ i < 4, ¬Dual T i)
    (moves : ∀ d < 4, Movable T (retained d))
    (hne : ∀ d < 4, ∀ n, ¬Alternates T n d)
    (hflat : FlatProbes T) (htilt : TiltProbes T) (ho : SquareFree T) :
    ∃ n, (Has T n 0 ∧ Has T n 1) ∧ (Has T (!n) 2 ∧ Has T (!n) 3) := by
  obtain ⟨x,hx,enc⟩ := encoding T
  apply Classical.byContradiction
  intro bad
  have ok : singleViolation.holds x = false := by
    rw [←singleViolation.sound x hx,single_table,Nat.zero_testBit]
  have bound : singleViolation.holds x = true := by
    unfold singleViolation
    simp only [Rule.meet_iff]
    refine ⟨⟨⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩
    · simp only [noDualCode,Rule.all_iff,in_marks,Rule.neg_iff,Rule.meet_iff]
      rintro i hi ⟨a,b⟩
      exact no i hi ⟨(hit_iff enc _ hi).mp a,(hit_iff enc _ hi).mp b⟩
    · exact (Rule.all_iff _ _ _).mpr fun d hd => movable_test enc (moves d (in_marks.mp hd))
    · simp only [noAltCode,Rule.all_iff,in_marks,Rule.neg_iff,alt_iff enc,bmem]
      exact fun d hd n _ => hne d hd n
    · simp only [flatTests, Rule.all_iff, Rule.any_iff, Rule.join_iff, in_marks, bmem]
      intro n _ s _
      rcases hflat n s with ⟨j,hj,h⟩ | ⟨d,hd,h⟩
      · exact Or.inl ⟨j,hj,(enc n j s hj).mpr h⟩
      · exact Or.inr ⟨d,hd,fun j hj => (hit_iff enc _ (retained_lt hj)).mpr (h j hj)⟩
    · simp only [tiltedTests, Rule.all_iff, Rule.any_iff, in_marks, bmem, true_and]
      intro h _
      obtain ⟨n,hn⟩ := htilt h
      refine ⟨n, ?_⟩
      intro r hr
      obtain ⟨j,hj,hne,hv⟩ := hn r hr
      refine ⟨j,hj,?_⟩
      rw [ite_eq_right hne, enc _ _ _ hj]
      exact hv
    · simp only [squareCode, Rule.all_iff, Rule.any_iff, Rule.join_iff, Rule.neg_iff,
        Rule.meet_iff, in_marks, hit_iff enc _ (show 0 < 4 by decide),
        hit_iff enc _ (show 1 < 4 by decide), hit_iff enc _ (show 2 < 4 by decide),
        hit_iff enc _ (show 3 < 4 by decide)]
      intro n _ m _
      by_cases p : (Has T n 0 ∧ Has T (!n) 1) ∧ (Has T m 2 ∧ Has T (!m) 3)
      · obtain ⟨i,hi,hu,hv⟩ := ho n m p.1.1 p.1.2 p.2.1 p.2.2
        exact Or.inr ⟨i,hi,(hit_iff enc _ hi).mpr hu,(hit_iff enc _ hi).mpr hv⟩
      · exact Or.inl p
    · simp only [orderedCode,Rule.neg_iff,Rule.any_iff,Rule.meet_iff,bmem,true_and,
        hit_iff enc _ (show 0<4 by decide),hit_iff enc _ (show 1<4 by decide),
        hit_iff enc _ (show 2<4 by decide),hit_iff enc _ (show 3<4 by decide)]
      exact bad
  rw [ok] at bound
  contradiction




theorem late_early (complete : Complete R) (env : LocalEnvelope C O)
    (law : Cover (datum C O a).frame)
    (single : ∀ j<4, ¬actualDual (datum C O a).frame j)
    (order : ∃ n, (Has (signMask (datum C O a).frame e) n 0 ∧
      Has (signMask (datum C O a).frame e) n 1) ∧
      (Has (signMask (datum C O a).frame e) (!n) 2 ∧
       Has (signMask (datum C O a).frame e) (!n) 3)) :
    C ((datum C O a).frame.z e (!e) 0) := by
  obtain ⟨n,⟨x,y⟩,z,v⟩ := order
  let F := datum C O a
  by_cases same : n=e
  · subst n
    have only {m j : Bool} {i : Nat} (hi : i<4)
        (p : Has (signMask F.frame e) m i) (q : Has (signMask F.frame e) j i) :
        m=j := by
      have no := mt (dual_iff law hi).mp (single i hi)
      cases m <;> cases j
      · rfl
      · exact False.elim (no ⟨pool_has p,pool_has q⟩)
      · exact False.elim (no ⟨pool_has q,pool_has p⟩)
      · rfl
    apply False.elim
    apply Erdos188.Mixed.Mask.sparse_impossible complete (sparse_context complete a env)
      F.r_pos F.r_sq e 3 1 6 (by decide) (by decide) (by decide) (by decide) (by decide)
      (law.base 0 (by decide)).1 (law.base 3 (by decide)).1
      (Or.inl (law.base 1 (by decide)).1) (Or.inr (law.base 2 (by decide)).1)
    intro j hj n3 n4 n1 n6 yes
    obtain ⟨m,i,hi,rfl⟩ := index_full e hj
    have px := (has_sign law e m hi).mpr yes
    rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega) with rfl|rfl|rfl|rfl
    · rw [only hi px x] at n1
      exact n1 (by cases e <;> rfl)
    · rw [only hi px y] at n3
      exact n3 (by cases e <;> rfl)
    · rw [only hi px z] at n4
      exact n4 (by cases e <;> rfl)
    · rw [only hi px v] at n6
      exact n6 (by cases e <;> rfl)
  have nt : n = !e := by cases n <;> cases e <;> first | rfl | contradiction
  subst n
  exact (has_sign law e (!e) (by decide)).mp x

def FourArms (C : Pt R → Prop) :=
  ∀ d < 4, ∃ S, GenuineArm C (retainedMarks d) S

omit [IsStrictOrderedRing R] in
theorem FourArms.keep {c : Nat} (all : FourArms C) : KeptArms C c :=
  fun d hd => all d (retained_lt hd)

/-- No four genuine pure arms meet.  There is no input about masks,
    contacts, projections, velocities, probes or incidence. -/
theorem no_pure_four_arms (complete : Complete R) (env : LocalEnvelope C O)
    (all : FourArms C) : False := by
  obtain ⟨a⟩ := root_exists complete
  let F := datum C O a
  let D := actualDual F.frame
  have single : ∀ j<4, ¬ D j :=
    pure_no_dual complete D (fun c _ _ => ⟨C,O,a,fun _ _ => Iff.rfl,env,all.keep⟩)
  have law := coord_cover complete env.env a (show 0<4 by decide) all.keep
  have dense : DenseMarks F :=
    ⟨fun i hi => env.env.dense _ (law.base i hi).1,env.closed⟩
  have pins := pinning dense (basicScale complete)
  have flat := zeros_from_pins law pins
  have tilt := slopes_from_pins law pins
  have add : AdditionLaw R := ⟨fun _ => by grind,fun _ _ _ _ => by grind⟩
  have every (d) (hd : d<4) : Movable (pool (signMask F.frame)) (retained d) := by
    let c := if d=0 then 1 else 0
    have h : d ∈ retained c := by apply kept.mpr; unfold c; split <;> omega
    obtain ⟨A,r,nz,tr⟩ := tracks_from_arms complete env.env a (c:=c) all.keep
    exact affine_motion add nz (compatible_tracks tr) _ h
  have f (e : Bool) : C (F.frame.z e (!e) 0) := by
    apply late_early complete env law single
    apply single_order _ _ _ (flat e) (tilt e) (square_free complete env law e)
    · intro i hi dual
      exact single i hi ((dual_iff law hi).mp ⟨pool_has dual.1,pool_has dual.2⟩)
    · exact fun d hd => (every d hd).restrict (fun _ _ _ h => ⟨e,h⟩)
    · intro d hd n alt
      obtain ⟨S,arm⟩ := all d hd
      exact no_single_alt complete env law hd arm single tilt alt
  exact single 0 (by decide) ⟨⟨true,f true⟩,false,f false⟩




/-! Restore physical scale and arbitrary direction and starting point.
  O need not be given as the interior: enlarge it by the interior
  without losing the strict no-unit-pair property. -/
def filling (C O : Pt R → Prop) (x : Pt R) :=
  O x ∨ (∀ Y, Nearby Y x → Tail fun i => C (Y i))

theorem fill_model (complete : Complete R) (env : Envelope C O)
    (cl : ClosedEnvelope C) (inside : ∀ z, O z → C z) :
    LocalEnvelope C (filling C O) := by
  refine ⟨⟨?_,?_,env.cover⟩,cl,?_,fun _ h => Or.inr h⟩
  · intro z hz ε e
    obtain ⟨y,h,p⟩ := env.dense _ hz ε e
    exact ⟨y,Or.inl h,p⟩
  · rintro z x hz (h|h) eq
    · exact env.excludes z x hz h eq
    obtain ⟨Y,hy,p⟩ := open_approx (basicScale complete) (env.dense z hz)
    have ny : Nearby Y z := ⟨p.fst.lim,p.snd.lim⟩
    have ns := ((Nearby.const x).add ny).sub (Nearby.const z)
    have loc : diff (plus x z) z = x := by
      dsimp [diff,plus]; exact Prod.ext (by grind) (by grind)
    rw [loc] at ns
    obtain ⟨i,good⟩ := (h _ ns).pick
    apply env.excludes _ _ good (hy i)
    dsimp [sqd,plus,diff] at eq ⊢; grind
  · rintro x (h|h)
    · exact inside x h
    · obtain ⟨_,yes⟩ := (h _ (Nearby.const x)).pick
      exact yes

variable {P Q : State R} {S : State R → Prop}

theorem normal_closed (cl : ClosedEnvelope C) (u : norm2 P.2=1) :
    ClosedEnvelope (imageOf (normalPoint P) C) := by
  intro z nz
  have ne : ¬C (unnormal P z) := fun h => nz ⟨_,h,normal_surj u _⟩
  obtain ⟨ε,ep,h⟩ := cl _ ne
  refine ⟨4*ε,by grind,?_⟩
  rintro _ lt ⟨x,hx,rfl⟩
  have g := normal_dist u x (unnormal P z)
  rw [normal_surj u] at g
  exact h _ (by grind) hx

theorem normalized_model (complete : Complete R) (env : UnitEnvelope C O)
    (cl : ClosedEnvelope C) (inside : ∀ z, O z → C z) (u : norm2 P.2=1) :
    LocalEnvelope (imageOf (normalPoint P) C)
      (filling (imageOf (normalPoint P) C) (imageOf (normalPoint P) O)) := by
  apply fill_model complete (normal_envelope complete env u) (normal_closed cl u)
  rintro _ ⟨x,h,rfl⟩
  exact ⟨x,inside _ h,rfl⟩

def reindex (offset : Nat) (P : State R) : State R :=
  (move P.1 P.2 ((offset:R)-1),P.2)

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem reindex_mark (o : Nat) (P : State R) (i : Nat) :
    markAt (reindex o P) (odd i) = markAt P (2*i+o) := by
  dsimp [reindex,move,markAt,window,odd]
  rw [Erdos188.OrderFacts.rule_natCast_succ,Erdos188.OrderFacts.rule_natCast_add]
  exact Prod.ext (by grind) (by grind)

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem reindex_inj (o : Nat) (eq : reindex o P = reindex o Q) : P=Q := by
  have v := congrArg Prod.snd eq
  change P.2 = Q.2 at v
  have p := congrArg Prod.fst eq
  dsimp [reindex,move] at p
  rw [v] at p
  have q := Prod.mk.inj p
  exact Prod.ext (Prod.ext (by grind) (by grind)) v

theorem reindex_cont (o : Nat) {U : Nat → State R} (lim : StateLim U P) :
    StateLim (fun k => reindex o (U k)) (reindex o P) := by
  have p := (Nearby.motion (a:=P.1) (b:=P.2)
    (Y:=fun k => (U k).1) (Z:=fun k => (U k).2)
    ⟨lim.x,lim.y⟩ ⟨lim.v,lim.w⟩ ((o:R)-1))
  exact ⟨p.fst,p.snd,lim.v,lim.w⟩

def physicalMarks (o d : Nat) := (retained d).map fun i => 2*i+o

theorem reindex_arm {o : Nat} (arm : UnitArm C P (physicalMarks o d) S) :
    UnitArm C (reindex o P) (retainedMarks d) (imageOf (reindex o) S) := by
  obtain ⟨q,hq,ne⟩ := arm.nontrivial
  refine ⟨?_,⟨P,arm.through,rfl⟩,⟨_,⟨q,hq,rfl⟩,fun eq => ne (reindex_inj o eq)⟩,?_,?_⟩
  · rintro U V hu hv both none _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩ u v
    exact arm.connected (fun z => U (reindex o z)) (fun z => V (reindex o z))
      (fun _ h _ c => hu _ h _ (reindex_cont o c))
      (fun _ h _ c => hv _ h _ (reindex_cont o c))
      (fun z hz => both _ ⟨z,hz,rfl⟩) (fun z hz => none _ ⟨z,hz,rfl⟩) _ _ hx hy u v
  · rintro _ ⟨x,hx,rfl⟩
    exact arm.unit x hx
  · rintro _ ⟨x,hx,rfl⟩ j hj
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
    rw [reindex_mark]
    exact arm.kept x hx _ (List.mem_map.mpr ⟨i,hi,rfl⟩)

/-- Physical unit-scale form of §5. Offset 0 gives even marks,
    offset 1 odd marks. Extra constraints on slot 8 may be discarded.
    Only the hypotheses displayed here are required. -/
theorem no_unit_pure_arms (complete : Complete R) (env : UnitEnvelope C O)
    (cl : ClosedEnvelope C) (inside : ∀ z, O z → C z)
    (o : Nat) (all : ∀ d<4, ∃ S, UnitArm C P (physicalMarks o d) S) : False := by
  obtain ⟨_,arm⟩ := all 0 (by decide)
  have u := (reindex_arm arm).unit _ (reindex_arm arm).through
  apply no_pure_four_arms complete (normalized_model complete env cl inside u)
  intro d hd
  obtain ⟨_,a⟩ := all d hd
  exact ⟨_,normal_arm (reindex_arm a)⟩




end Erdos188.Pure.Coordinates
