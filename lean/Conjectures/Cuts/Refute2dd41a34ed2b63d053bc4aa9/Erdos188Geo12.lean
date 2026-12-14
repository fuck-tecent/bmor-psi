import Conjectures.Cuts.Refute2dd41a34ed2b63d053bc4aa9.Erdos188Geo11

-- P188Repair.lean
-- RepairAreaBase.lean
namespace Erdos188
namespace Repair

open Mixed Mixed.Coordinates
variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

variable {D E F B O U : Pt R → Prop} {p q x y z a b u v w : Pt R}
  {r s t d e k m : R} {i j : Nat}


abbrev Tile (R : Type) := Pt R × R

def Box (x : Pt R) (r : R) (p : Pt R) := Within r x.1 p.1 ∧ Within r x.2 p.2
def Cube (r : R) (p : Pt R) := r ≤ p.1 ∧ p.1 ≤ 2*r ∧ r ≤ p.2 ∧ p.2 ≤ 2*r
def Hit (l : List (Tile R)) (p : Pt R) := ∃ t ∈ l, Box t.1 t.2 p
def cost : List (Tile R) → R
  | [] => 0
  | t::l => t.2^2 + cost l

end Repair
end Erdos188

-- RepairArea.lean
namespace Erdos188
namespace Repair

open Mixed Mixed.Coordinates
variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

variable {D E F B O U : Pt R → Prop} {p q x y z a b u v w : Pt R}
  {r s t d e k m : R} {i j : Nat}


/-- A countable open square cover, given by its increasing
finite prefixes. Costs are sums of squared half-side lengths.
No measurability of the covered predicate is assumed. -/
def Cheap (E : Pt R → Prop) (m : R) : Prop :=
  ∃ L : Nat → List (Tile R), (∀ n, cost (L n) ≤ m) ∧
    (∀ n k, n ≤ k → ∀ t ∈ L n, t ∈ L k) ∧ (∀ x, E x → ∃ n, Hit (L n) x)

def Thin (E : Pt R → Prop) (x : Pt R) : Prop :=
  ∀ ε : R, 0<ε → ∃ δ : R, 0<δ ∧ ∀ r : R, 0<r → r<δ →
    Cheap (fun z => Box x r z ∧ E z) (ε*r^2)

/-- The bad parameter sets are small for all nearby translations.
In applications the second input is the pair of small angle parameters. -/
def Rare (g : Pt R → Pt R → Prop) (x : Pt R) : Prop :=
  ∀ ε : R, 0<ε → ∃ δ : R, 0<δ ∧ ∀ r : R, 0<r → r<δ →
    ∀ y, Box x r y → Cheap (fun p => Cube r p ∧ g y p) (ε*r^2)

def Coarse (f : Pt R → Pt R) (r k : R) :=
  ∀ p q, Cube r p → Cube r q → ∀ s, Box (f p) s (f q) → Box p (k*s) q

theorem Box.same (x : Pt R) (rp : 0<r) : Box x r x := by
  unfold Box Within;grind

theorem Box.reverse (h : Box x r y) : Box y r x :=
  ⟨h.1.symm,h.2.symm⟩

theorem Box.join (h : Box x r y) (g : Box y s z) : Box x (r+s) z :=
  ⟨h.1.step g.1,h.2.step g.2⟩

theorem Box.enlarge (h : Box x r y) (g : r ≤ s) : Box x s y :=
  ⟨h.1.widen g,h.2.widen g⟩

theorem cutoff (sp : 0<s) (tp : 0<t) :
    ∃ d : R, 0<d ∧ d≤s ∧ d≤t := by
  rcases (show s≤t ∨ t≤s from Std.le_total) with h|h
  · exact ⟨s,sp,by grind,h⟩
  · exact ⟨t,tp,h,by grind⟩

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem cost_append (l u : List (Tile R)) : cost (l++u) = cost l + cost u := by
  induction l with
  | nil => simp [cost]
  | cons t l h =>
    rw [List.cons_append,cost,h,cost]
    grind

omit [IsStrictOrderedRing R] in
theorem Cheap.less (h : Cheap E m) (a : ∀ p, D p → E p) (b : m≤s) : Cheap D s := by
  obtain ⟨l,c,u,g⟩ := h
  exact ⟨l,fun n => Std.le_trans (c n) b,u,fun p k => g p (a p k)⟩

omit [IsStrictOrderedRing R] in
theorem Cheap.empty (e : ∀ p, E p → False) (mp : 0≤m) : Cheap E m :=
  ⟨fun _ => [],fun _ => mp,fun _ _ _ _ u => u,fun p g => (e p g).elim⟩

theorem Cheap.join (h : Cheap D r) (g : Cheap E s) :
    Cheap (fun p => D p ∨ E p) (r+s) := by
  obtain ⟨l,c,u,a⟩ := h
  obtain ⟨k,d,v,b⟩ := g
  refine ⟨fun i => l i ++ k i,?_,?_,?_⟩
  · intro i
    rw [cost_append]
    have := c i
    have := d i
    grind
  · intro n m e t f
    apply List.mem_append.mpr
    exact (List.mem_append.mp f).imp (u n m e t) (v n m e t)
  · intro x e
    rcases e with x'|x'
    · obtain ⟨i,t,j,w⟩ := a x x'
      exact ⟨i,t,List.mem_append.mpr (.inl j),w⟩
    · obtain ⟨i,t,j,w⟩ := b x x'
      exact ⟨i,t,List.mem_append.mpr (.inr j),w⟩

theorem Cheap.pull (h : Cheap E m) {f : Pt R → Pt R} (inv : Coarse f r k) :
    Cheap (fun p => Cube r p ∧ E (f p)) (4*k^2*m) := by
  obtain ⟨l,c,u,g⟩ := h
  have pick (t : Tile R) : ∃ x, ∀ p, Cube r p → Box t.1 t.2 (f p) →
      Box x (k*(t.2+t.2)) p := by
    by_cases has : ∃ x, Cube r x ∧ Box t.1 t.2 (f x)
    · obtain ⟨x,a,b⟩ := has
      exact ⟨x,fun p n w => inv x p a n _ (b.reverse.join w)⟩
    · exact ⟨(0,0),fun p n w => (has ⟨p,n,w⟩).elim⟩
  let J := fun t : Tile R => (Classical.choose (pick t), k*(t.2+t.2))
  have total (L : List (Tile R)) : cost (L.map J) = 4*k^2*cost L := by
    induction L with
    | nil => simp only [List.map_nil,cost];grind
    | cons t L h =>
      rw [List.map_cons,cost,h,cost]
      unfold J
      grind
  refine ⟨fun i => (l i).map J,?_,?_,?_⟩
  · intro n
    rw [total]
    have := Erdos188.OrderFacts.rule_mul_nonneg (show 0≤k^2 from Erdos188.OrderFacts.rule_sq_nonneg)
      (show 0≤m-cost (l n) by have := c n; grind)
    grind
  · intro n i e t b
    obtain ⟨q,w,rfl⟩ := List.mem_map.mp b
    exact List.mem_map.mpr ⟨q,u n i e q w,rfl⟩
  · rintro p ⟨a,b⟩
    obtain ⟨n,t,j,z⟩ := g (f p) b
    exact ⟨n,J t,List.mem_map.mpr ⟨t,j,rfl⟩,Classical.choose_spec (pick t) p a z⟩


def Normal (v w : Pt R) : R := v.1*w.2 - v.2*w.1
def back (x u : Pt R) : Pt R := (x.1-u.1,x.2-u.2)

def Anchor (D : Pt R → Prop) (x u : Pt R) := norm2 u=1 ∧ D (back x u)
def Double (D : Pt R → Prop) (x : Pt R) :=
  ∃ u v, Anchor D x u ∧ Anchor D x v ∧ Normal u v ≠ 0

def Clean (D : Pt R → Prop) := ∀ x y, D x → D y → sqd x y ≠ 1
def Regular (D : Pt R → Prop) := ∀ x, D x → Thin (fun p => ¬D p) x
def BoxOpen (D : Pt R → Prop) := ∀ p, D p → ∃ r : R, 0<r ∧ ∀ z, Box p r z → D z
def Interior (D : Pt R → Prop) (p : Pt R) := ∃ r : R, 0<r ∧ ∀ z, Box p r z → D z

def Rich (D : Pt R → Prop) :=
  ∀ a v, norm2 v=1 → ∃ i < 8, ¬ Thin D (window a v i)
def Amplify (D : Pt R → Prop) :=
  ∀ x u, Anchor D x u → ∀ r, 0<r → ∃ p, Box x r p ∧ Double D p

omit [IsStrictOrderedRing R] in
theorem Thin.sub (h : Thin E x) (s : ∀ p, D p → E p) : Thin D x := by
  intro ε ep
  obtain ⟨d,dp,k⟩ := h ε ep
  exact ⟨d,dp,fun r rp rd => (k r rp rd).less (fun p e => ⟨e.1,s _ e.2⟩) (by exact Std.le_refl _)⟩

end Repair
end Erdos188

-- RepairFinite.lean
/-! Finite square-cover inequality in an ordered field. Slice twice.
For weighted intervals, the sum of clipped ramps has the required slope
between successive endpoints. Splitting at any interior endpoint gives
the estimate recursively without sorting. No positivity of the input
radii is required. -/
namespace Erdos188.Repair
open Mixed Mixed.Coordinates
variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {l : List (Tile R)} {a b t c r d : R}
namespace Area

noncomputable def span (r : R) : R := by
  classical
  exact if 0<r then 2*r else 0

noncomputable def ramp (c r y : R) : R := by
  classical
  exact if y≤c-r then 0 else if c+r≤y then span r else y-(c-r)

noncomputable def weight (c r w y : R) : R := by
  classical
  exact if Within r c y then w else 0

theorem span_nonnegative (r : R) : 0 ≤ span r := by
  unfold span;split<;>grind

theorem span_square (r : R) : (span r)^2 ≤ 4*r^2 := by
  have n := Erdos188.OrderFacts.rule_sq_nonneg (a:=r)
  unfold span;split<;>grind

theorem ramp_range (c r t : R) : 0 ≤ ramp c r t ∧ ramp c r t ≤ span r := by
  have n := span_nonnegative r
  unfold ramp
  split
  · exact ⟨Std.le_refl _,n⟩
  split
  · exact ⟨n,Std.le_refl _⟩
  unfold span;split<;>grind

theorem ramp_linear (ab : a<b) (left : ¬(a<c-r ∧ c-r<b)) (right : ¬(a<c+r ∧ c+r<b))
    (w : R) : w*(ramp c r b-ramp c r a) = weight c r w ((a+b)/2)*(b-a) := by
  by_cases m : b≤c-r
  · have u : a≤c-r := by grind
    have n : ¬Within r c ((a+b)/2) := by unfold Within;grind
    simp only [ramp,weight,ite_eq_left m,ite_eq_left u,ite_eq_right n]
    grind
  have g : c-r≤a := by grind
  by_cases s : c+r≤a
  · have n : ¬Within r c ((a+b)/2) := by unfold Within;grind
    have q : c+r≤b := by grind
    simp only [ramp,weight,ite_eq_right m,ite_eq_left s,ite_eq_left q,ite_eq_right n]
    split
    · have t : ¬0<r := by grind
      simp only [span,ite_eq_right t];grind
    · grind
  have k : b≤c+r := by grind
  have y : Within r c ((a+b)/2) := by unfold Within;grind
  have rp : 0<r := by grind
  have ra : ramp c r a=a-(c-r) := by unfold ramp;split <;> grind
  have rb : ramp c r b=b-(c-r) := by
    simp only [ramp,ite_eq_right m,span,ite_eq_left rp]
    split<;>grind
  simp only [weight,ite_eq_left y,ra,rb]
  grind

def total (f : Tile R → R) : List (Tile R) → R
  | [] => 0
  | t::l => f t + total f l

def cuts (c : Tile R → R) : List (Tile R) → List R
  | [] => []
  | t::l => (c t-t.2)::(c t+t.2)::cuts c l

variable (x w : Tile R → R)
noncomputable def primitive (l : List (Tile R)) (y : R) :=
  total (fun t => w t * ramp (x t) t.2 y) l
noncomputable def level (l : List (Tile R)) (y : R) :=
  total (fun t => weight (x t) t.2 (w t) y) l

theorem linear (ab : a<b) (clean : ∀ z ∈ cuts x l, ¬(a<z ∧ z<b)) :
    primitive x w l b - primitive x w l a = level x w l ((a+b)/2) * (b-a) := by
  induction l with
  | nil => simp only [primitive,total,level];grind
  | cons t l ih =>
    have q := ramp_linear (c:=x t) (r:=t.2) ab (clean _ (by simp [cuts])) (clean _ (by simp [cuts])) (w t)
    have h := ih (fun z m => clean z (by simp [cuts,m]))
    dsimp [primitive,level,total] at h ⊢
    grind

theorem slope (s : List R) (ab : a<b)
    (all : ∀ y,a<y → y<b → d≤level x w l y)
    (contains : ∀ z ∈ cuts x l, a<z → z<b → z∈s) :
    d*(b-a)≤primitive x w l b - primitive x w l a := by
  induction s generalizing a b with
  | nil =>
    have clean : ∀ z ∈ cuts x l, ¬(a<z ∧ z<b) :=
      fun z m h => List.not_mem_nil (contains z m h.1 h.2)
    rw [linear x w ab clean]
    have p := all ((a+b)/2) (by grind) (by grind)
    exact Erdos188.OrderFacts.rule_mul_le_mul_of_nonneg_right p (by grind)
  | cons v s ih =>
    have head (z) (h : z∈cuts x l) (l₀ : a<z) (r₀ : z<b) (ne : z≠v) : z∈s :=
      (List.mem_cons.mp (contains _ h l₀ r₀)).resolve_left ne
    by_cases inner : a<v ∧ v<b
    · have h := ih inner.1 (fun z g t => all z g (Std.lt_trans t inner.2))
        (fun z m n q => head z m n (Std.lt_trans q inner.2) (by grind))
      have k := ih inner.2 (fun z g t => all z (Std.lt_trans inner.1 g) t)
        (fun z m n q => head z m (Std.lt_trans inner.1 n) q (by grind))
      grind
    · exact ih ab all (fun z m n q => head z m n q (fun e => inner (e ▸ And.intro n q)))

theorem primitive_bound (wpos : ∀ t,0≤w t) :
    primitive x w l b - primitive x w l a ≤ total (fun t => w t * span t.2) l := by
  induction l with
  | nil => dsimp [primitive,total];grind
  | cons t l ih =>
    have c := (ramp_range (x t) t.2 b).2
    have p := (ramp_range (x t) t.2 a).1
    have q := Erdos188.OrderFacts.rule_mul_le_mul_of_nonneg_left
      (show ramp (x t) t.2 b-ramp (x t) t.2 a ≤ span t.2 by grind) (wpos t)
    dsimp [primitive,total] at ih ⊢
    grind

theorem weighted (ab : a<b) (wpos : ∀ t,0≤w t)
    (all : ∀ y,a<y → y<b → d≤level x w l y) :
    d*(b-a) ≤ total (fun t => w t * span t.2) l :=
  Std.le_trans (slope x w (cuts x l) ab all (fun _ m _ _ => m)) (primitive_bound x w wpos)

theorem total_positive (l : List (Tile R)) (h : ∀ t,0≤w t) : 0 ≤ total w l := by
  induction l with
  | nil => exact Std.le_refl _
  | cons t l ih => have := h t;rw [total];grind

theorem total_term (h : ∀ t,0≤w t) {t : Tile R} (mem : t∈l) : w t ≤ total w l := by
  induction l with
  | nil => simp at mem
  | cons u l ih =>
    rw [total]
    rcases List.mem_cons.mp mem with e|e
    · have := total_positive w l h;rw [e];grind
    · have := h u;have k := ih e;grind

def fst (t : Tile R) := t.1.1
def snd (t : Tile R) := t.1.2
noncomputable def row (y : R) (t : Tile R) := weight (snd t) t.2 1 y

theorem row_nonnegative (y : R) (t : Tile R) : 0 ≤ row y t := by
  dsimp [row,weight];split<;>grind

theorem hit_level {z y : R} (h : Hit l (z,y)) : 1≤level fst (row y) l z := by
  obtain ⟨t,m,u,v⟩ := h
  let g := fun k : Tile R => weight (fst k) k.2 (row y k) z
  have pos : ∀ k,0≤g k := by
    intro k;unfold g weight;split
    · exact row_nonnegative _ _
    · exact Std.le_refl _
  have one : g t = 1 := by
    have a : Within t.2 (fst t) z := u
    have b : Within t.2 (snd t) y := v
    simp only [g,row,weight,ite_eq_left a,ite_eq_left b]
  exact Std.le_trans (Std.le_of_eq one.symm) (total_term g pos m)

omit [IsStrictOrderedRing R] in
theorem column_level (l : List (Tile R)) (y : R) :
    total (fun t => row y t * span t.2) l = level snd (fun t => span t.2) l y := by
  have eq : (fun t : Tile R => row y t * span t.2) =
      (fun t => weight (snd t) t.2 (span t.2) y) := by
    funext t
    dsimp [weight,row]
    split<;>grind
  rw [eq]
  rfl

theorem square_bound (l : List (Tile R)) :
    total (fun t => span t.2 * span t.2) l ≤ 4*cost l := by
  induction l with
  | nil => dsimp [cost,total];grind
  | cons t l ih =>
    have q := span_square t.2
    dsimp [cost,total]
    grind

end Area

theorem finite_cover (rp : 0<r) (l : List (Tile R)) (h : ∀ p, Cube r p → Hit l p) :
    r^2 ≤ 4*cost l := by
  have ab : r<2*r := by grind
  have row (y : R) (a : r<y) (b : y<2*r) :
      r ≤ Area.level Area.snd (fun t => Area.span t.2) l y := by
    have v := Area.weighted Area.fst (Area.row y) (l:=l) (d:=1) ab (Area.row_nonnegative _)
      (fun x p q => Area.hit_level (h (x,y)
        ⟨Std.le_of_lt p,Std.le_of_lt q,Std.le_of_lt a,Std.le_of_lt b⟩))
    rw [Area.column_level] at v
    grind
  have z := Area.weighted Area.snd (fun t => Area.span t.2) ab
    (fun t => Area.span_nonnegative t.2) row
  have u := Std.le_trans z (Area.square_bound l)
  grind


end Erdos188.Repair

-- RepairCost.lean
namespace Erdos188
namespace Repair

open Mixed Mixed.Coordinates
variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

variable {D E F B O U : Pt R → Prop} {p q x y z a b u v w : Pt R}
  {r s t d e k m : R} {i j : Nat}


theorem closed_ivl {f : Nat → R} (h : Lim f r)
    (mem : ∀ i, s≤f i ∧ f i≤t) : s≤r ∧ r≤t := by
  constructor
  · apply Classical.byContradiction
    intro no
    obtain ⟨i,u⟩ := (h.below s (by grind)).pick
    have := mem i
    grind
  · apply Classical.byContradiction
    intro no
    obtain ⟨i,u⟩ := (h.above t (by grind)).pick
    have := mem i
    grind

theorem within_tail {f : Nat → R} (h : Lim f r) (k : Within d s r) :
    Tail (fun i => Within d s (f i)) :=
  (h.above _ k.1).both (h.below _ k.2)

theorem Cheap.bound (complete : Complete R) (rp : 0<r) (c : Cheap (Cube r) m) :
    r^2 ≤ 4*m := by
  obtain ⟨L,k,u,h⟩ := c
  have yes : ∃ n, ∀ p, Cube r p → Hit (L n) p := by
    apply Classical.byContradiction
    intro no
    have pick (n : Nat) : ∃ p, Cube r p ∧ ¬Hit (L n) p := by
      apply Classical.byContradiction
      intro e
      exact no ⟨n,fun p g => Classical.byContradiction (fun f => e ⟨p,g,f⟩)⟩
    let f := fun i => Classical.choose (pick i)
    have a (n) : Cube r (f n) ∧ ¬Hit (L n) (f n) := Classical.choose_spec (pick n)
    obtain ⟨σ,hs,x,b⟩ := bounded_subsequence complete (fun n => (f n).1)
      (3*r) (by grind) 0 (by
        intro i
        have := (a i).1
        unfold Within Cube at *
        grind)
    obtain ⟨τ,ht,y,d⟩ := bounded_subsequence complete (fun n => (f (σ n)).2)
      (3*r) (by grind) 0 (by
        intro i
        have := (a (σ i)).1
        unfold Within Cube at *
        grind)
    have e := b.subseq ht
    have t : Cube r (x,y) :=
      ⟨(closed_ivl e (fun i => ⟨(a _).1.1,(a _).1.2.1⟩)).1,
        (closed_ivl e (fun i => ⟨(a _).1.1,(a _).1.2.1⟩)).2,
        closed_ivl d (fun i => (a _).1.2.2)⟩
    obtain ⟨n,p,j,t⟩ := h _ t
    obtain ⟨i,g⟩ := (within_tail e t.1).both (within_tail d t.2)
    let l := i+n
    have after : n ≤ σ (τ l) := Nat.le_trans (Nat.le_add_left n i) ((hs.comp ht) l)
    exact (a _).2 ⟨p,u _ _ after p j,g l (Nat.le_add_right _ _)⟩
  obtain ⟨n,b⟩ := yes
  have := finite_cover rp _ b
  have := k n
  grind

theorem Cheap.miss (complete : Complete R) (rp : 0<r)
    (a : Cheap (fun p => Cube r p ∧ E p) m) (b : 4*m < r^2) :
    ∃ p, Cube r p ∧ ¬ E p := by
  apply Classical.byContradiction
  intro no
  have c : Cheap (Cube r) m := a.less (fun p e => ⟨e,
    Classical.byContradiction (fun h => no ⟨p,e,h⟩)⟩) (Std.le_refl _)
  have := c.bound complete rp
  grind

theorem Thin.shift (h : Thin E (back y u)) (a : ∀ z, D z → E (back z u)) :
    Thin D y := by
  intro ε ep
  obtain ⟨d,dp,l⟩ := h ε ep
  refine ⟨d,dp,?_⟩
  intro r rp rd
  obtain ⟨L,c,j,k⟩ := l r rp rd
  let J := fun t : Tile R => ((t.1.1+u.1,t.1.2+u.2),t.2)
  have same (l : List (Tile R)) : cost (l.map J) = cost l := by
    induction l with
    | nil => rfl
    | cons t l g => rw [List.map_cons,cost,g,cost]
  refine ⟨fun i => (L i).map J,?_,?_,?_⟩
  · intro i
    rw [same]
    exact c i
  · intro n i e t b
    obtain ⟨q,w,rfl⟩ := List.mem_map.mp b
    exact List.mem_map.mpr ⟨q,j n i e q w,rfl⟩
  · rintro p ⟨b,f⟩
    have q : Box (back y u) r (back p u) := by
      unfold Box Within back at *
      grind
    obtain ⟨n,t,i,m⟩ := k _ ⟨q,a _ f⟩
    refine ⟨n,J t,List.mem_map.mpr ⟨t,i,rfl⟩,?_⟩
    unfold Box Within back J at *
    grind

theorem seed (rich : Rich D) (sub : ∀ z,D z→E z) (cl : Clean E) (reg : Regular E)
    (a v : Pt R) (u : norm2 v=1) (hits : ∀ i<8,Double E (window a v i)) : False := by
  obtain ⟨i,h,n⟩ := rich _ _ u
  obtain ⟨w,_,⟨l,d⟩,_⟩ := hits i h
  apply n
  apply (reg _ d).shift
  intro z m b
  apply cl z _ (sub _ m) b
  unfold sqd back norm2 at *
  grind

end Repair
end Erdos188

-- RepairRare.lean
namespace Erdos188
namespace Repair

open Mixed Mixed.Coordinates
variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

variable {D E F B O U : Pt R → Prop} {p q x y z a b u v w : Pt R}
  {r s t d e k m : R} {i j : Nat}


theorem divide_small (rp : 0<r) (dp : 0<d) : ∃ e : R, 0<e ∧ d*e=r := by
  have a := Erdos188.OrderFacts.rule_inv_pos_iff.mpr dp
  have eq := Erdos188.OrderFacts.rule_inv_mul_cancel (show d≠0 by grind)
  exact ⟨r*d⁻¹,Erdos188.OrderFacts.rule_mul_pos rp a,by grind⟩

/-- Quantitative pullback under a co-Lipschitz map. There is no
differentiation, inverse function theorem, or measurable-image issue. -/
theorem Thin.priced (h : Thin E x) (kp : 0<k) (dp : 0<d) (ep : 0<e) :
    ∃ δ : R, 0<δ ∧ ∀ r : R, 0<r → r<δ → ∀ f : Pt R → Pt R,
      Coarse f r k → (∀ p,Cube r p → Box x (d*r) (f p)) →
      Cheap (fun p => Cube r p ∧ E (f p)) (e*r^2) := by
  have K := Erdos188.OrderFacts.rule_sq_pos (show k ≠ 0 by grind)
  have L := Erdos188.OrderFacts.rule_sq_pos (show d ≠ 0 by grind)
  have T := Erdos188.OrderFacts.rule_mul_pos K L
  obtain ⟨z,zp,c⟩ := divide_small ep (show 0<4*k^2*d^2 by grind)
  obtain ⟨a,ap,b⟩ := h _ zp
  obtain ⟨δ,δp,m⟩ := divide_small ap dp
  refine ⟨δ,δp,?_⟩
  intro r rp rd f u v
  have q := Erdos188.OrderFacts.rule_mul_pos dp (show 0<δ-r by grind)
  have cheap := (b (d*r) (Erdos188.OrderFacts.rule_mul_pos dp rp) (by grind)).pull u
  apply cheap.less (fun p t => ⟨t.1,v p t.1,t.2⟩)
  have t := congrArg (fun v => v*r^2) c
  grind

variable {g h : Pt R → Pt R → Prop}

theorem Rare.less (m : Rare h x) (dp : 0<d)
    (sub : ∀ r : R, 0<r → r<d → ∀ y, Box x r y → ∀ p, Cube r p → g y p → h y p) :
    Rare g x := by
  intro ε ep
  obtain ⟨a,ap,c⟩ := m _ ep
  obtain ⟨δ,b,w,t⟩ := cutoff ap dp
  refine ⟨δ,b,?_⟩
  intro r rp rd y n
  exact (c r rp (by grind) y n).less (fun p e => ⟨e.1,sub _ rp (by grind) y n p e.1 e.2⟩)
    (Std.le_refl _)

theorem Rare.empty (m : ∀ y p, g y p → False) : Rare g x := by
  intro ε ep
  refine ⟨1,by grind,?_⟩
  intro r rp _ y _
  have := Erdos188.OrderFacts.rule_mul_pos ep (Erdos188.OrderFacts.rule_sq_pos (show r ≠ 0 by grind))
  exact Cheap.empty (fun p h => m y p h.2) (by grind)

theorem Rare.join (m : Rare g x) (n : Rare h x) :
    Rare (fun y p => g y p ∨ h y p) x := by
  intro ε ep
  obtain ⟨a,ap,c⟩ := m (ε/2) (by grind)
  obtain ⟨b,bp,f⟩ := n (ε/2) (by grind)
  obtain ⟨δ,t,i,j⟩ := cutoff ap bp
  refine ⟨δ,t,?_⟩
  intro r rp rd y k
  apply ((c r rp (by grind) y k).join (f r rp (by grind) y k)).less
  · rintro p ⟨u,v|v⟩
    · exact .inl ⟨u,v⟩
    · exact .inr ⟨u,v⟩
  · grind

theorem Rare.finite (n : Nat) (f : Nat → Pt R → Pt R → Prop)
    (m : ∀ j<n, Rare (f j) x) : Rare (fun y p => ∃ j<n, f j y p) x := by
  induction n with
  | zero =>
    apply Rare.empty
    rintro y p ⟨j,k,_⟩
    omega
  | succ n ih =>
    have e := (ih (fun j k => m j (by omega))).join (m n (by omega))
    apply e.less (show (0:R)<1 by grind)
    rintro _ _ _ y _ p _ ⟨j,k,a⟩
    by_cases q : j=n
    · exact .inr (q ▸ a)
    · exact .inl ⟨j,by omega,a⟩

theorem Rare.select (complete : Complete R) (m : Rare g x) :
    ∃ r, 0<r ∧ ∀ y, Box x r y → ∃ p, Cube r p ∧ ¬g y p := by
  obtain ⟨d,dp,h⟩ := m (1/8) (by grind)
  let r := d/2
  have rp : 0<r := by unfold r;grind
  refine ⟨r,rp,?_⟩
  intro y k
  have := Erdos188.OrderFacts.rule_sq_pos (show r ≠ 0 by grind)
  exact (h r rp (by unfold r;grind) y k).miss complete rp (by grind)

end Repair
end Erdos188

-- RepairInverse.lean
namespace Erdos188
namespace Repair

open Mixed Mixed.Coordinates
variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

variable {D E F B O U : Pt R → Prop} {p q x y z a b u v w : Pt R}
  {r s t d e k m : R} {i j : Nat}


def AtZero (P : Nat → Pt R) := Lim (fun i => (P i).1) 0 ∧ Lim (fun i => (P i).2) 0

def StablePair (F : Pt R → Pt R → Pt R) (a : Pt R) :=
  ∀ P Q, AtZero P → AtZero Q →
    Lim (fun i => (F (P i) (Q i)).1) a.1 ∧ Lim (fun i => (F (P i) (Q i)).2) a.2

theorem cube_zero (t : Scale R) {f : Nat → R} (h : ∀ i,0<f i ∧ f i<t.val i)
    {P : Nat → Pt R} (m : ∀ i, Cube (f i) (P i)) : AtZero P := by
  constructor
  · intro ε e
    apply (t.null.below (ε/2) (by grind)).map
    intro i a
    have := h i
    have := m i
    unfold Cube at this
    grind
  · intro ε e
    apply (t.null.below (ε/2) (by grind)).map
    intro i a
    have := h i
    have := m i
    unfold Cube at this
    grind

theorem on_cubes (complete : Complete R) (A : Pt R → Pt R → Prop)
    (h : ∀ P Q, AtZero P → AtZero Q → Tail (fun i => A (P i) (Q i))) :
    ∃ δ : R, 0<δ ∧ ∀ r : R, 0<r → r<δ → ∀ p q,Cube r p → Cube r q → A p q := by
  apply Classical.byContradiction
  intro no
  let t := basicScale complete
  have pick (i) : ∃ a : R × Pt R × Pt R, (0<a.1 ∧ a.1<t.val i) ∧
      Cube a.1 a.2.1 ∧ Cube a.1 a.2.2 ∧ ¬ A a.2.1 a.2.2 := by
    apply Classical.byContradiction
    intro bad
    exact no ⟨_,t.pos i,fun r rp rd p q u v =>
      Classical.byContradiction (fun m => bad ⟨(r,p,q),⟨rp,rd⟩,u,v,m⟩)⟩
  let f := fun i => Classical.choose (pick i)
  have k (i) : (0<(f i).1 ∧ (f i).1<t.val i) ∧ Cube (f i).1 (f i).2.1 ∧
      Cube (f i).1 (f i).2.2 ∧ ¬ A (f i).2.1 (f i).2.2 := Classical.choose_spec (pick i)
  have l {P : Nat→Pt R} (c : ∀ i,Cube (f i).1 (P i)) :=
    cube_zero t (f:=fun i => (f i).1) (fun i => (k i).1) (P:=P) c
  obtain ⟨i,a⟩ := (h (fun i => (f i).2.1) (fun i => (f i).2.2)
    (l (fun i => (k i).2.1)) (l (fun i => (k i).2.2.1))).pick
  exact (k i).2.2.2 a

def reserve (a b : Pt R) := norm2 a + norm2 b + (Normal a b)^2 + 1

theorem reserve_pos (a b : Pt R) : 0<reserve a b := by
  have := Erdos188.OrderFacts.rule_sq_nonneg (a:=a.1)
  have := Erdos188.OrderFacts.rule_sq_nonneg (a:=a.2)
  have := Erdos188.OrderFacts.rule_sq_nonneg (a:=b.1)
  have := Erdos188.OrderFacts.rule_sq_nonneg (a:=b.2)
  have := Erdos188.OrderFacts.rule_sq_nonneg (a:=Normal a b)
  unfold reserve norm2
  grind

theorem entry_bound {A B M : R} (h : A^2+B^2 < M) : -M<A*B ∧ A*B<M := by
  have := Erdos188.OrderFacts.rule_sq_nonneg (a:=A)
  have := Erdos188.OrderFacts.rule_sq_nonneg (a:=B)
  have := Erdos188.OrderFacts.rule_sq_nonneg (a:=A-B)
  have := Erdos188.OrderFacts.rule_sq_nonneg (a:=A+B)
  grind

theorem cramer {A B X Y u v s m l k : R}
    (bA : A^2+s^2 < m) (bB : B^2+s^2 < m)
    (h : l<s^2) (sp : 0<l) (eq : l*k=2*m)
    (f : -u<X ∧ X<u) (g : -u<Y ∧ Y<u)
    (link : s*v = X*A - Y*B) :
    -(k*u)<v ∧ v<k*u := by
  have e := product_box f (entry_bound bA)
  have w := product_box g (entry_bound bB)
  have a : -(2*m*u) < s^2*v ∧ s^2*v < 2*m*u := by
    have := congrArg (fun t => s*t) link
    grind
  have mp : 0<m := by have := Erdos188.OrderFacts.rule_sq_nonneg (a:=A); grind
  have kp : 0<k := by
    apply Classical.byContradiction
    intro no
    have := Erdos188.OrderFacts.rule_mul_nonneg (Std.le_of_lt sp) (show 0≤ -k by grind)
    grind
  have h' := Erdos188.OrderFacts.rule_mul_pos kp (show 0<u by grind)
  have z := Erdos188.OrderFacts.rule_mul_pos (show 0<s^2-l by grind) h'
  have := congrArg (fun w => w*u) eq
  constructor
  · apply Classical.byContradiction
    intro no
    have := Erdos188.OrderFacts.rule_mul_nonneg (Erdos188.OrderFacts.rule_sq_nonneg (a:=s)) (show 0≤ -k*u-v by grind)
    grind
  · apply Classical.byContradiction
    intro no
    have := Erdos188.OrderFacts.rule_mul_nonneg (Erdos188.OrderFacts.rule_sq_nonneg (a:=s)) (show 0≤v-k*u by grind)
    grind


def Split (a b p q x y : Pt R) :=
  x.1-y.1=(p.1-q.1)*a.1+(p.2-q.2)*b.1 ∧
  x.2-y.2=(p.1-q.1)*a.2+(p.2-q.2)*b.2

theorem inverse_step (l : R) (lp : 0<l) (eq : l*k=2*m)
    (u : l < (Normal a b)^2) (v : reserve a b < m)
    (w : Split a b p q x y) (h : Box x s y) : Box p (k*s) q := by
  have X : -s < x.1-y.1 ∧ x.1-y.1 < s := by have := h.1;unfold Within at this;grind
  have Y : -s < x.2-y.2 ∧ x.2-y.2 < s := by have := h.2;unfold Within at this;grind
  have a1 := Erdos188.OrderFacts.rule_sq_nonneg (a:=a.1)
  have a2 := Erdos188.OrderFacts.rule_sq_nonneg (a:=a.2)
  have b1 := Erdos188.OrderFacts.rule_sq_nonneg (a:=b.1)
  have b2 := Erdos188.OrderFacts.rule_sq_nonneg (a:=b.2)
  unfold reserve norm2 at v
  have H : Normal a b*(p.1-q.1)=(x.1-y.1)*b.2-(x.2-y.2)*b.1 := by
    rw [w.1,w.2]
    unfold Normal
    grind
  have I : Normal a b*(p.2-q.2)=(x.2-y.2)*a.1-(x.1-y.1)*a.2 := by
    rw [w.1,w.2]
    unfold Normal
    grind
  have i := cramer (by grind) (by grind) u lp eq X Y H
  have j := cramer (by grind) (by grind) u lp eq Y X I
  unfold Box Within
  grind

theorem uniform_inverse (complete : Complete R) {A B : Pt R → Pt R → Pt R}
    (ha : StablePair A a) (hb : StablePair B b) (ab : Normal a b ≠ 0) :
    ∃ k δ : R, 0<k ∧ 0<δ ∧ ∀ r : R, 0<r → r<δ → ∀ f : Pt R → Pt R,
      (∀ p q, Split (A p q) (B p q) p q (f p) (f q)) → Coarse f r k := by
  let l := (Normal a b)^2 / 2
  let m := reserve a b + 1
  have h := Erdos188.OrderFacts.rule_sq_pos ab
  have lp : 0<l := by unfold l;grind
  have mp : 0<m := by have := reserve_pos a b;unfold m;grind
  obtain ⟨k,kp,e⟩ := divide_small (show 0<2*m by grind) lp
  let W := fun p q => l < (Normal (A p q) (B p q))^2 ∧ reserve (A p q) (B p q) < m
  have localW (P Q : Nat → Pt R) (p : AtZero P) (q : AtZero Q) :
      Tail (fun i => W (P i) (Q i)) := by
    obtain ⟨h1,h2⟩ := ha P Q p q
    obtain ⟨g1,g2⟩ := hb P Q p q
    have e := ((h1.mul g2).sub (h2.mul g1)).square
    have w := ((((h1.square.add h2.square).add (g1.square.add g2.square)).add e).add (Lim.const 1))
    exact (e.above l (by change l < (Normal a b)^2;unfold l;grind)).both
      (w.below m (by change reserve a b < m;unfold m;grind))
  obtain ⟨δ,dp,good⟩ := on_cubes complete W localW
  refine ⟨k,δ,kp,dp,?_⟩
  intro r rp rd f g p q i j s b'
  obtain ⟨i',j'⟩ := good r rp rd p q i j
  exact inverse_step l lp e i' j' (g p q) b'

end Repair
end Erdos188

-- RepairSpin.lean
/-! Rational angular displacements. All identities are over an arbitrary
linearly ordered field and all estimates are uniform in the unit vector. -/
namespace Erdos188.Repair
open Mixed Mixed.Coordinates
variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {r s t d x y : R} {v : Pt R}

def spin (v : Pt R) (t : R) : Pt R :=
  ((1-t^2)*(1+t^2)⁻¹*v.1-2*t*(1+t^2)⁻¹*v.2,
   (1-t^2)*(1+t^2)⁻¹*v.2+2*t*(1+t^2)⁻¹*v.1)

theorem spin_inv (t : R) : (1+t^2)*(1+t^2)⁻¹=1 :=
  Erdos188.OrderFacts.rule_mul_inv_cancel (by have : 0≤t^2 := Erdos188.OrderFacts.rule_sq_nonneg;grind)

theorem spin_unit (v : Pt R) (h : norm2 v=1) (t : R) : norm2 (spin v t)=1 := by
  have e : norm2 (spin v t) = ((1+t^2)*(1+t^2)⁻¹)^2*norm2 v := by
    dsimp [norm2,spin];grind
  rw [e,spin_inv,h];grind

theorem spin_trans (v : Pt R) (h : norm2 v=1) (tp : 0<t) (tu : t<1) :
    Normal (spin v t) (spin v (-t)) ≠ 0 := by
  have e : Normal (spin v t) (spin v (-t)) =
      -4*t*(1-t^2)*((1+t^2)⁻¹)^2*norm2 v := by
    dsimp [Normal,spin,norm2];rw [show (-t)^2=t^2 by grind];grind
  have p := Erdos188.OrderFacts.rule_mul_pos (show 0<1-t by grind) (show 0<1+t by grind)
  have q := Erdos188.OrderFacts.rule_mul_pos tp (show 0<1-t^2 by grind)
  have n : (1+t^2)⁻¹≠0 := by intro k; have g := spin_inv t;rw [k] at g;grind
  have u := Erdos188.OrderFacts.rule_mul_pos q (Erdos188.OrderFacts.rule_sq_pos n)
  rw [e,h]
  grind

theorem spin_length (v : Pt R) (h : norm2 v=1) (t : R) :
    sqd v (spin v t) * (1+t^2) = 4*t^2 := by
  have e : sqd v (spin v t) = norm2 v + norm2 (spin v t) -
      2*((1-t^2)*(1+t^2)⁻¹)*norm2 v := by dsimp [norm2,sqd,spin];grind
  rw [e,h,spin_unit v h t]
  have u := spin_inv t
  grind

theorem spin_component (rp : 0<r) (u : (x-y)^2≤16*r^2) : Within (20*r) x y := by
  have n := Erdos188.OrderFacts.rule_sq_pos (show r≠0 by grind)
  constructor
  · apply Classical.byContradiction
    intro bad
    have t := Erdos188.OrderFacts.rule_mul_nonneg (show 0≤x-y-20*r by grind) (show 0≤x-y+20*r by grind)
    grind
  · apply Classical.byContradiction
    intro bad
    have t := Erdos188.OrderFacts.rule_mul_nonneg (show 0≤y-x-20*r by grind) (show 0≤y-x+20*r by grind)
    grind

theorem spin_box (v : Pt R) (h : norm2 v=1) (rp : 0<r) (ru : r<1)
    (lo : -2*r≤t) (hi : t≤2*r) : Box v (20*r) (spin v t) := by
  have _ := ru
  have g := Erdos188.OrderFacts.rule_mul_nonneg (show 0≤2*r+t by grind) (show 0≤2*r-t by grind)
  have p : t^2≤4*r^2 := by grind
  have a := Erdos188.OrderFacts.rule_sq_nonneg (a:=v.1-(spin v t).1)
  have b := Erdos188.OrderFacts.rule_sq_nonneg (a:=v.2-(spin v t).2)
  have u := spin_length v h t
  have e := Erdos188.OrderFacts.rule_mul_nonneg (show 0≤sqd v (spin v t) by unfold sqd;grind)
    (Erdos188.OrderFacts.rule_sq_nonneg (a:=t))
  have f : sqd v (spin v t)≤16*r^2 := by grind
  unfold sqd at f
  exact ⟨spin_component rp (by grind),spin_component rp (by grind)⟩




end Erdos188.Repair

-- RepairSecant.lean
namespace Erdos188.Repair
open Mixed Mixed.Coordinates
variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Divided difference, including at a=b. -/
def slope (v : Pt R) (a b : R) : Pt R :=
  let c := -2*(a+b)*(1+a^2)⁻¹*(1+b^2)⁻¹
  let s := 2*(1-a*b)*(1+a^2)⁻¹*(1+b^2)⁻¹
  (c*v.1-s*v.2,c*v.2+s*v.1)

theorem spin_split (v : Pt R) (a b : R) :
    (spin v a).1-(spin v b).1=(a-b)*(slope v a b).1 ∧
    (spin v a).2-(spin v b).2=(a-b)*(slope v a b).2 := by
  have p := spin_inv a
  have q := spin_inv b
  have m : (1-a^2)*(1+a^2)⁻¹-(1-b^2)*(1+b^2)⁻¹ =
      (a-b)*(-2*(a+b)*(1+a^2)⁻¹*(1+b^2)⁻¹) := by grind
  have n : 2*a*(1+a^2)⁻¹-2*b*(1+b^2)⁻¹ =
      (a-b)*(2*(1-a*b)*(1+a^2)⁻¹*(1+b^2)⁻¹) := by grind
  dsimp [spin,slope];grind

theorem slope_lim (v : Pt R) {f g : Nat → R} (h : Lim f 0) (k : Lim g 0) :
    Lim (fun n => (slope v (f n) (g n)).1) (-2*v.2) ∧
    Lim (fun n => (slope v (f n) (g n)).2) (2*v.1) := by
  have a := ((Lim.const (1:R)).add h.square).inv (by grind)
  have b := ((Lim.const (1:R)).add k.square).inv (by grind)
  have m := (((Lim.const (-2:R)).mul (h.add k)).mul a).mul b
  have n := (((Lim.const (2:R)).mul ((Lim.const 1).sub (h.mul k))).mul a).mul b
  have u := ((m.mul (Lim.const v.1)).sub (n.mul (Lim.const v.2)))
  have q := ((m.mul (Lim.const v.2)).add (n.mul (Lim.const v.1)))
  have e : (1+(0:R)^2)⁻¹ = 1 := by grind
  rw [e] at u q
  rw [show (-2:R)*(0+0)*1*1*v.1-2*(1-0*0)*1*1*v.2= -2*v.2 by grind] at u
  rw [show (-2:R)*(0+0)*1*1*v.2+2*(1-0*0)*1*1*v.1=2*v.1 by grind] at q
  exact ⟨u,q⟩



end Erdos188.Repair

-- RepairAngles.lean
namespace Erdos188
namespace Repair

open Mixed Mixed.Coordinates
variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

variable {D E F B O U : Pt R → Prop} {p q x y z a b u v w : Pt R}
  {r s t d e k m : R} {i j : Nat}


def mulp (d : R) (v : Pt R) : Pt R := (d*v.1,d*v.2)

def column (v : Pt R) (d : R) := (d*(-2*v.2),d*(2*v.1))

def first (v : Pt R) (d : R) (p q : Pt R) := mulp d (slope v p.1 q.1)
def second (w : Pt R) (e : R) (p q : Pt R) :=
  mulp (-e) (slope w (e*p.2) (e*q.2))

theorem first_lim (v : Pt R) (d : R) : StablePair (first v d) (column v d) := by
  intro P Q p q
  obtain ⟨a,b⟩ := slope_lim v p.1 q.1
  exact ⟨(Lim.const d).mul a,(Lim.const d).mul b⟩

theorem second_lim (w : Pt R) (e : R) : StablePair (second w e) (column w (-e)) := by
  intro P Q p q
  obtain ⟨a,b⟩ := slope_lim w ((Lim.const e).mul_zero p.2) ((Lim.const e).mul_zero q.2)
  exact ⟨(Lim.const (-e)).mul a,(Lim.const (-e)).mul b⟩

def shift (x v : Pt R) (d : R) : Pt R := (x.1+d*v.1,x.2+d*v.2)
def face (v : Pt R) (d : R) (y p : Pt R) := shift y (spin v p.1) d

def lift (v w : Pt R) (d e : R) (y p : Pt R) :=
  back (face v d y p) (spin w (e*p.2))

theorem lift_split (v w : Pt R) (d e : R) (y p q : Pt R) :
    Split (first v d p q) (second w e p q) p q (lift v w d e y p) (lift v w d e y q) := by
  obtain ⟨a,b⟩ := spin_split v p.1 q.1
  obtain ⟨c,f⟩ := spin_split w (e*p.2) (e*q.2)
  have A := congrArg (fun h => d*h) a
  have B := congrArg (fun h => d*h) b
  dsimp [Split,first,second,mulp,lift,back,face,shift]
  grind

theorem lift_inverse (complete : Complete R) (u : Normal v w ≠ 0) (dd : d≠0) (ee : e≠0) :
    ∃ k δ : R, 0<k ∧ 0<δ ∧ ∀ r : R, 0<r → r<δ → ∀ y, Coarse (lift v w d e y) r k := by
  have n : Normal (column v d) (column w (-e)) ≠ 0 := by
    have q : Normal (column v d) (column w (-e))= -4*d*e*Normal v w := by
      dsimp [Normal,column]
      grind
    rw [q]
    have a := Erdos188.OrderFacts.rule_sq_pos dd
    have b := Erdos188.OrderFacts.rule_sq_pos ee
    have c := Erdos188.OrderFacts.rule_sq_pos u
    have := Erdos188.OrderFacts.rule_mul_pos (Erdos188.OrderFacts.rule_mul_pos a b) c
    intro h
    have := congrArg (fun z => z^2) h
    grind
  obtain ⟨k,δ,kp,dp,h⟩ := uniform_inverse complete (first_lim v d) (second_lim w e) n
  exact ⟨k,δ,kp,dp,fun r rp rd y => h r rp rd _ (lift_split v w d e y)⟩

theorem face_bounds (unit : norm2 v=1) (dlim : -8<d ∧ d<8)
    (rp : 0<r) (ru : r<1) (g : Box x r y) (t : Cube r p) :
    Box (shift x v d) (170*r) (face v d y p) := by
  have n := spin_box v unit rp ru (show -2*r≤p.1 by unfold Cube at t;grind) (by unfold Cube at t;grind)
  have n1 := product_box dlim
    (show -(20*r)<(spin v p.1).1-v.1 ∧ (spin v p.1).1-v.1<20*r by
      have := n.1;unfold Within at this;grind)
  have n2 := product_box dlim
    (show -(20*r)<(spin v p.1).2-v.2 ∧ (spin v p.1).2-v.2<20*r by
      have := n.2;unfold Within at this;grind)
  dsimp [Box,Within,shift,face] at g ⊢
  grind

theorem lift_bounds (uv : norm2 v=1) (uw : norm2 w=1) (dlim : -8<d ∧ d<8)
    (sign : e=1 ∨ e= -1) (rp : 0<r) (ru : r<1) (g : Box x r y) (t : Cube r p) :
    Box (back (shift x v d) w) (200*r) (lift v w d e y p) := by
  have h := face_bounds uv dlim rp ru g t
  have l : -2*r≤e*p.2 ∧ e*p.2≤2*r := by
    unfold Cube at t
    rcases sign with rfl|rfl <;> grind
  have a := spin_box w uw rp ru l.1 l.2
  dsimp [Box,Within,lift,back] at a h ⊢
  grind


theorem lift_rare (complete : Complete R) (reg : Regular D) (unit : norm2 v=1)
    (n : Normal v w ≠ 0) (a : Anchor D (shift x v d) w)
    (dlim : -8<d ∧ d<8) (dd : d≠0) (sign : e=1 ∨ e= -1) :
    Rare (fun y p => ¬D (lift v w d e y p)) x := by
  obtain ⟨k,δ,kp,dp,z⟩ := lift_inverse complete n dd (show e≠0 by grind)
  intro ε ep
  obtain ⟨b,bp,h⟩ := (reg _ a.2).priced kp (show (0:R)<200 by grind) ep
  obtain ⟨g,gp,i,j⟩ := cutoff dp bp
  obtain ⟨t,tp,q,u⟩ := cutoff gp (show (0:R)<1 by grind)
  refine ⟨t,tp,?_⟩
  intro r rp rd y l
  exact h r rp (by grind) _ (z r rp (by grind) y)
    (fun p c => lift_bounds unit a.1 dlim sign rp (by grind) l c)

theorem cross_available (unit : norm2 v=1) (h : Double D x) :
    ∃ w, Anchor D x w ∧ Normal v w ≠ 0 := by
  obtain ⟨p,q,l,r,n⟩ := h
  by_cases m : Normal v p ≠ 0
  · exact ⟨p,l,m⟩
  · refine ⟨q,r,?_⟩
    intro t
    have k : Normal v p=0 := Classical.byContradiction m
    have eq : v.1*Normal p q = 0 ∧ v.2*Normal p q =0 := by
      have i : v.1*Normal p q = p.1*Normal v q-q.1*Normal v p := by unfold Normal;grind
      have j : v.2*Normal p q = p.2*Normal v q-q.2*Normal v p := by unfold Normal;grind
      rw [i,j,t,k]
      grind
    have m := congrArg (fun z => z*Normal p q) unit
    have i := congrArg (fun z => v.1*z) eq.1
    have j := congrArg (fun z => v.2*z) eq.2
    unfold norm2 at m
    grind

theorem double_rare (complete : Complete R) (reg : Regular D) (unit : norm2 v=1)
    (h : Double D (shift x v d)) (dlim : -8<d ∧ d<8) (dd : d≠0) :
    Rare (fun y p => ¬Double D (face v d y p)) x := by
  obtain ⟨w,a,n⟩ := cross_available unit h
  have m := lift_rare complete reg unit n a dlim dd (e:=1) (.inl rfl)
  have k := lift_rare complete reg unit n a dlim dd (e:= -1) (.inr rfl)
  apply (m.join k).less (show (0:R)<1/2 by grind)
  intro r rp rd y _ p t bad
  apply Classical.byContradiction
  intro none
  have u : D (lift v w d 1 y p) := Classical.byContradiction (fun e => none (.inl e))
  have l : D (lift v w d (-1) y p) := Classical.byContradiction (fun e => none (.inr e))
  have b := spin_trans w a.1 (show 0<p.2 by unfold Cube at t;grind) (by unfold Cube at t;grind)
  apply bad
  refine ⟨spin w p.2,spin w (-p.2),⟨spin_unit _ a.1 _,?_⟩,
    ⟨spin_unit _ a.1 _,?_⟩,b⟩
  · unfold lift at u
    rw [show (1:R)*p.2=p.2 by grind] at u
    exact u
  · unfold lift at l
    rw [show (-1:R)*p.2= -p.2 by grind] at l
    exact l

theorem open_rare (unit : norm2 v=1) (op : BoxOpen U) (a : U (shift x v d))
    (dlim : -8<d ∧ d<8) : Rare (fun y p => ¬U (face v d y p)) x := by
  obtain ⟨z,zp,m⟩ := op _ a
  have trivial_set : Rare (fun (_ _ : Pt R) => False) x := Rare.empty (fun _ _ h => h)
  obtain ⟨b,bp,t,u⟩ := cutoff (show (0:R)<1 by grind) (show 0<z/170 by grind)
  apply trivial_set.less bp
  intro r rp rd y l p c no
  exact no (m _ ((face_bounds unit dlim rp (by grind) l c).enlarge (by grind)))

end Repair
end Erdos188

-- RepairAmplify.lean
namespace Erdos188
namespace Repair

open Mixed Mixed.Coordinates
variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

variable {D E F B O U : Pt R → Prop} {p q x y z a b u v w : Pt R}
  {r s t d e k m : R} {i j : Nat}


def move (x p : Pt R) : Pt R := (x.1+p.1,x.2+p.2)

/-- One density anchor near a point precludes an entire open box
around that point from missing the double-anchor set. Both anchors
are chosen at the same translated point. -/
theorem amplify (complete : Complete R) (reg : Regular D) : Amplify D := by
  rintro x u ⟨unit,m⟩ r rp
  obtain ⟨δ,dp,t⟩ := (reg _ m).priced (show (0:R)<1 by grind)
    (show (0:R)<24 by grind) (show (0:R)<1/16 by grind)
  obtain ⟨b,bp,bd,br⟩ := cutoff dp rp
  obtain ⟨a,ap,ab,an⟩ := cutoff bp (show (0:R)<1 by grind)
  let w := a/4
  have wp : 0<w := by unfold w;grind
  have wd : w<δ := by unfold w;grind
  have wn : w<1 := by unfold w;grind
  let g := fun (v p : Pt R) => back (move x p) v
  have cost_of (v : Pt R) (h : Box u (20*w) v) :
      Cheap (fun p => Cube w p ∧ ¬D (g v p)) ((1/16)*w^2) := by
    apply t w wp wd (g v)
    · intro p q _ _ s l
      dsimp [Box,Within,g,move,back] at *
      grind
    · intro p k
      dsimp [Box,Within,Cube,g,move,back] at *
      grind
  have c := (cost_of _ (spin_box u unit wp wn (by grind : -2*w ≤ w) (by grind))).join
    (cost_of _ (spin_box u unit wp wn (by grind : -2*w ≤ -w) (by grind)))
  have sq := Erdos188.OrderFacts.rule_sq_pos (show w ≠ 0 by grind)
  have cheap : Cheap (fun p => Cube w p ∧
      (¬D (g (spin u w) p) ∨ ¬D (g (spin u (-w)) p))) (w^2/8) := by
    apply c.less
    · rintro p ⟨a,b|b⟩
      · exact .inl ⟨a,b⟩
      · exact .inr ⟨a,b⟩
    · grind
  obtain ⟨p,h,l⟩ := cheap.miss complete wp (by grind)
  have e : Box x r (move x p) := by
    dsimp [Box,Within,move]
    unfold Cube w at h
    grind
  exact ⟨move x p,e,spin u w,spin u (-w),
    ⟨spin_unit u unit _,Classical.byContradiction (fun k => l (.inl k))⟩,
    ⟨spin_unit u unit _,Classical.byContradiction (fun k => l (.inr k))⟩,
    spin_trans _ unit wp wn⟩

end Repair
end Erdos188

-- P188Zorn.lean
/-! A classical maximal-element principle for a union-closed chain
of predicates.  No ordinal arithmetic or additional order library is used. -/
namespace Erdos188.Repair
namespace Tower
variable {α : Type}

def Sub (A B : α→Prop) := ∀ x,A x→B x
def Union (F : (α→Prop)→Prop) : α→Prop := fun x=>∃ d,F d ∧ d x
def Total (F : (α→Prop)→Prop) := ∀ d e,F d→F e→Sub d e ∨ Sub e d

variable {A B C D X Y : α→Prop} {F G : (α→Prop)→Prop}
variable {act : (α→Prop)→α→Prop}

theorem refl (A : α→Prop) : Sub A A := fun _ h=>h

theorem Sub.trans (a : Sub A B) (b : Sub B C) : Sub A C := fun x h=>b x (a x h)

theorem Sub.eq (a : Sub A B) (b : Sub B A) : A=B :=
  funext fun x=>propext ⟨a x,b x⟩

theorem below (a : F A) : Sub A (Union F) := fun _ h=>⟨A,a,h⟩

theorem union_le (a : ∀ X,F X→Sub X B) : Sub (Union F) B := by
  rintro x ⟨Y,g,e⟩
  exact a _ g x e

structure Closed (D : α→Prop) (act : (α→Prop)→α→Prop) (F : (α→Prop)→Prop) : Prop where
  start : F D
  next : ∀ A,F A→F (act A)
  sup : ∀ G:(α→Prop)→Prop,(∃ d,G d)→Total G→(∀ d,G d→F d)→ F (Union G)

def T (D : α→Prop) (act : (α→Prop)→α→Prop) (x : α→Prop) :=
  ∀ F:(α→Prop)→Prop, Closed D act F→F x

theorem built (D : α→Prop) (act : (α→Prop)→α→Prop) : Closed D act (T D act) := by
  constructor
  · exact fun _ c=>c.start
  · exact fun _ h _ c=>c.next _ (h _ c)
  · exact fun g ne tot m _ c=>c.sup g ne tot (fun _ a=>m _ a _ c)

theorem induct (F : (α→Prop)→Prop) (start : F D)
    (next : ∀ A,T D act A→F A→F (act A))
    (sup : ∀ G:(α→Prop)→Prop,(∃d,G d)→Total G→(∀d,G d→T D act d)→(∀d,G d→F d)→F (Union G))
    (h : T D act X) : F X := by
  have c := built D act
  have z : Closed D act (fun A=>T D act A∧F A) :=
    ⟨⟨c.start,start⟩,fun A k=>⟨c.next A k.1,next _ k.1 k.2⟩,
      fun G a b d=>⟨c.sup G a b (fun _ k=>(d _ k).1),
        sup G a b (fun _ k=>(d _ k).1) (fun _ k=>(d _ k).2)⟩⟩
  exact (h _ z).2

structure Up (D : α→Prop) (act : (α→Prop)→α→Prop) : Prop where
  low : ∀ x,T D act x→Sub D x
  grow : ∀ x,T D act x→Sub x (act x)

def Gap (D : α→Prop) (act : (α→Prop)→α→Prop) (x : α→Prop) :=
  ∀ z,T D act z→Sub z x→¬Sub x z→Sub (act z) x

theorem cut (h : Up D act) (m : T D act X) (g : Gap D act X)
    (k : T D act Y) : Sub Y X ∨ Sub (act X) Y := by
  apply induct (fun z=>Sub z X ∨ Sub (act X) z) (.inl (h.low _ m)) _ _ k
  · intro z u d
    rcases d with l|r
    · by_cases a : Sub X z
      · rw [l.eq a];exact .inr (refl _)
      · exact .inl (g z u l a)
    · exact .inr (r.trans (h.grow _ u))
  · intro Z _ _ _ d
    by_cases a : ∀ z,Z z→Sub z X
    · exact .inl (union_le a)
    · right
      apply Classical.byContradiction
      intro no
      exact a (fun z i=>(d z i).resolve_right (fun l=>no (l.trans (below i))))

theorem every (h : Up D act) (m : T D act X) : Gap D act X := by
  apply induct (Gap D act) _ _ _ m
  · exact fun z i _ n=>False.elim (n (h.low _ i))
  · intro x k d z u _ n
    have l := (cut h k d u).resolve_right n
    by_cases v : Sub x z
    · rw [l.eq v];exact refl _
    · exact (d z u l v).trans (h.grow _ k)
  · intro Z _ _ inc d z u _ n
    apply Classical.byContradiction
    intro no
    apply n
    apply union_le
    intro x i
    by_cases v : Sub x z
    · exact v
    have p := inc _ i
    have l := (cut h p (d _ i) u).resolve_right (fun r=>v ((h.grow _ p).trans r))
    exact False.elim (no ((d x i z u l v).trans (below i)))

theorem chain (h : Up D act) : Total (T D act) := by
  intro x y a b
  rcases cut h a (every h a) b with l|r
  · exact .inr l
  · exact .inl ((h.grow _ a).trans r)
end Tower

open Tower

theorem maximal {α : Type} (P : (α→Prop)→Prop) (D:α→Prop) (init:P D)
    (step:∀F:(α→Prop)→Prop,(∃d,F d)→(∀d,F d→P d)→
      (∀d e,F d→F e→(∀x,d x→e x)∨(∀x,e x→d x))→P (fun x=>∃d,F d∧ d x)) :
    ∃M,P M∧(∀x,D x→M x)∧∀U,P U→(∀x,M x→U x)→∀x,U x→M x := by
  apply Classical.byContradiction
  intro no
  have pick : ∀X:α→Prop,∃Y:α→Prop,
      (P X∧Sub D X)→P Y∧Sub X Y∧¬Sub Y X := by
    intro X
    by_cases d : P X ∧ Sub D X
    · apply Classical.byContradiction
      intro a
      exact no ⟨X,d.1,d.2,fun Y p l=>Classical.byContradiction
        (fun k=>a ⟨Y,fun _=>⟨p,l,k⟩⟩)⟩
    · exact ⟨X,fun h=>(d h).elim⟩
  let act (x:α→Prop) := Classical.choose (pick x)
  have growth (x:α→Prop) : (P x∧Sub D x)→P (act x)∧Sub x (act x)∧¬Sub (act x) x :=
    Classical.choose_spec (pick x)
  have law : Closed D act (fun x=>P x ∧ Sub D x) := by
    refine ⟨⟨init,refl _⟩,fun x h=>⟨(growth x h).1,h.2.trans (growth x h).2.1⟩,?_⟩
    intro G g t a
    refine ⟨step G g (fun _ k=>(a _ k).1) t,?_⟩
    obtain ⟨x,k⟩ := g
    exact (a _ k).2.trans (below k)
  have h : Up D act :=
    ⟨fun _ e=>(e _ law).2,fun x e=>(growth x (e _ law)).2.1⟩
  have c := built D act
  have u := c.sup (T D act) ⟨D,c.start⟩ (chain h) (fun _ a=>a)
  exact (growth _ (u _ law)).2.2 (below (c.next _ u))



end Erdos188.Repair

-- RepairZorn.lean
/-! Maximal extension by density points, without cardinality or
measurability assumptions on the resulting maximal extension. -/
namespace Erdos188.Repair

open Mixed Mixed.Coordinates
variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

variable {D E : Pt R → Prop} {x y z : Pt R} {r s : R}

theorem box_refine (h : Box x r y) : ∃ d:R,0<d ∧ ∀ z,Box y d z→Box x r z := by
  obtain ⟨⟨a,b⟩,c,e⟩ := h
  obtain ⟨l,lp,l₁,l₂⟩ := cutoff (show 0<y.1-(x.1-r) by grind) (show 0<x.1+r-y.1 by grind)
  obtain ⟨t,tp,t₁,t₂⟩ := cutoff (show 0<y.2-(x.2-r) by grind) (show 0<x.2+r-y.2 by grind)
  obtain ⟨d,dp,dl,dt⟩ := cutoff lp tp
  refine ⟨d,dp,?_⟩
  rintro z ⟨⟨f,g⟩,j,k⟩
  unfold Box Within
  grind

theorem interior_subset (h : Interior D x) : D x := by
  obtain ⟨r,rp,g⟩ := h
  exact g x (Box.same x rp)

theorem interior_open (D : Pt R→Prop) : BoxOpen (Interior D) := by
  rintro x ⟨r,rp,f⟩
  refine ⟨r,rp,?_⟩
  intro y m
  obtain ⟨s,sp,g⟩ := box_refine m
  exact ⟨s,sp,fun z h=>f _ (g z h)⟩

theorem interior_regular (h : Interior D x) : Thin (fun p=>¬D p) x := by
  obtain ⟨r,rp,f⟩ := h
  intro ε ep
  refine ⟨r,rp,?_⟩
  intro s _ lt
  exact Cheap.empty (fun p g=>g.2 (f p (g.1.enlarge (Std.le_of_lt lt))))
    (Erdos188.OrderFacts.rule_mul_nonneg (Std.le_of_lt ep) Erdos188.OrderFacts.rule_sq_nonneg)

omit [IsStrictOrderedRing R] in
theorem chain_clean_regular (F : (Pt R→Prop)→Prop)
    (mem : ∀d,F d→Clean d ∧ Regular d)
    (tot : ∀d e,F d→F e→(∀z,d z→e z) ∨ (∀z,e z→d z)) :
    Clean (fun z=>∃d,F d∧d z) ∧ Regular (fun z=>∃d,F d∧d z) := by
  constructor
  · rintro x y ⟨d,l,u⟩ ⟨e,r,v⟩
    rcases tot d e l r with a|b
    · exact (mem e r).1 _ _ (a x u) v
    · exact (mem d l).1 _ _ u (b y v)
  · rintro x ⟨d,l,u⟩
    exact ((mem d l).2 x u).sub (fun z k m=>k ⟨d,l,m⟩)

theorem no_anchor (amp : Amplify D) (h : ∀z,Box y r z→¬Double D z) (b : Box y r x)
    (m : D z) : sqd x z≠1 := by
  intro eq
  let u : Pt R := (x.1-z.1,x.2-z.2)
  have t : back x u=z := by apply Prod.ext <;> dsimp [back,u] <;> grind
  have f : Anchor D x u := ⟨eq,by rw [t];exact m⟩
  obtain ⟨δ,p,g⟩ := box_refine b
  obtain ⟨q,a,j⟩ := amp x u f _ p
  exact h _ (g _ a) j

theorem tiny_clean (s : r≤1/4) (x : Pt R) : Clean (Box x r) := by
  rintro y z ⟨⟨a,b⟩,c,d⟩ ⟨⟨e,f⟩,g,h⟩ eq
  have j := Erdos188.OrderFacts.rule_mul_pos (show 0<1/2-(y.1-z.1) by grind)
    (show 0<1/2+(y.1-z.1) by grind)
  have k := Erdos188.OrderFacts.rule_mul_pos (show 0<1/2-(y.2-z.2) by grind)
    (show 0<1/2+(y.2-z.2) by grind)
  unfold sqd at eq;grind

theorem enlarged (clean : Clean D) (reg : Regular D) (amp : Amplify D)
    (h : ∀z,Box y r z→¬Double D z) (s₁ : s≤r) (s₂ : s≤1/4) :
    Clean (fun x=>D x ∨ Box y s x) ∧ Regular (fun x=>D x ∨ Box y s x) := by
  constructor
  · rintro x z (a|b) (c|d)
    · exact clean _ _ a c
    · rw [sqd_symm];exact no_anchor amp h (d.enlarge s₁) a
    · exact no_anchor amp h (b.enlarge s₁) c
    · exact tiny_clean s₂ _ _ _ b d
  · rintro x (a|b)
    · exact (reg _ a).sub (fun _ k m=>k (.inl m))
    · obtain ⟨t,p,g⟩ := box_refine b
      exact interior_regular ⟨t,p,fun z l=>.inr (g z l)⟩

theorem saturate (clean : Clean D) (reg : Regular D)
    (amp : ∀ M : Pt R → Prop, Regular M → Amplify M) :
    ∃ M, (∀ x, D x → M x) ∧ Clean M ∧ Regular M ∧
    BoxOpen (Interior M) ∧ Clean (Interior M) ∧
    ∀ y r, 0<r → (∀ z,Box y r z → ¬Double M z) → Interior M y := by
  obtain ⟨M,⟨c,d⟩,sub,top⟩ := maximal (fun m=>Clean m ∧ Regular m) D ⟨clean,reg⟩
    (fun F _ =>chain_clean_regular F)
  refine ⟨M,sub,c,d,interior_open M,
    fun x y a b=>c x y (interior_subset a) (interior_subset b),?_⟩
  intro y r p h
  obtain ⟨s,q,a,b⟩ := cutoff p (show (0:R)<1/4 by grind)
  have u := enlarged c d (amp _ d) h a b
  exact ⟨s,q,fun z k=>top _ u (fun _ w=>.inl w) z (.inr k)⟩



end Erdos188.Repair

-- RepairWindow.lean
namespace Erdos188
namespace Repair

open Mixed Mixed.Coordinates
variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

variable {D E F B O U : Pt R → Prop} {p q x y z a b u v w : Pt R}
  {r s t d e k m : R} {i j : Nat}


def Repairable (B : Pt R → Prop) :=
  ∀ U, BoxOpen U → ∀ a v i, norm2 v=1 → i<8 →
    (∀ j<8,j≠i → B (window a v j) ∨ U (window a v j)) →
    ∃ r : R, 0<r ∧ ∀ z, Box (window a v i) r z → ∃ a' v',
      norm2 v'=1 ∧ window a' v' i=z ∧
      ∀ j<8,j≠i → B (window a' v' j) ∨ U (window a' v' j)

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem shift_eq (a v : Pt R) (i j : Nat) :
    shift (window a v i) v ((j:R)-(i:R))=window a v j := by
  dsimp [shift,window]
  exact Prod.ext (by grind) (by grind)

theorem diff_num (R : Type) [Field R] [LinearOrder R] [IsStrictOrderedRing R] (i j : Nat) (m : i<8) (n : j<8) (ne : j≠i) :
    (-8<(j:R)-(i:R) ∧ (j:R)-(i:R)<8) ∧ (j:R)-(i:R) ≠ 0 := by
  have x := Erdos188.OrderFacts.rule_natCast_nonneg (R:=R) (a:=i)
  have y := Erdos188.OrderFacts.rule_natCast_nonneg (R:=R) (a:=j)
  have u := Erdos188.OrderFacts.rule_natCast_lt_natCast_of_lt (R:=R) _ _ m
  have v := Erdos188.OrderFacts.rule_natCast_lt_natCast_of_lt (R:=R) _ _ n
  have k : i<j ∨ j<i := by omega
  rcases k with k|k
  · have := Erdos188.OrderFacts.rule_natCast_lt_natCast_of_lt (R:=R) _ _ k
    grind
  · have := Erdos188.OrderFacts.rule_natCast_lt_natCast_of_lt (R:=R) _ _ k
    grind

theorem slot (complete : Complete R) (reg : Regular D) (op : BoxOpen U)
    (unit : norm2 v=1) (m : i<8) (n : j<8)
    (h : j≠i → Double D (window a v j) ∨ U (window a v j)) :
    Rare (fun y p => j≠i ∧ ¬ (Double D (face v ((j:R)-(i:R)) y p) ∨
      U (face v ((j:R)-(i:R)) y p))) (window a v i) := by
  by_cases ne : j≠i
  · obtain ⟨u,w⟩ := diff_num R i j m n ne
    have e := h ne
    rw [← shift_eq a v i j] at e
    rcases e with b|b
    · apply (double_rare complete reg unit b u w).less (show (0:R)<1 by grind)
      exact fun _ _ _ _ _ _ _ l t => l.2 (.inl t)
    · apply (open_rare unit op b u).less (show (0:R)<1 by grind)
      exact fun _ _ _ _ _ _ _ l t => l.2 (.inr t)
  · exact Rare.empty (fun _ _ g => ne g.1)

/-- Two common angular parameters suffice: the first rotates the
progression, while the second rotates a transverse anchor both ways.
The two signs at each of at most seven other slots are covered together. -/
theorem repair (complete : Complete R) (reg : Regular D) : Repairable (Double D) := by
  intro U op a v i unit m h
  let f := fun j y p => j≠i ∧ ¬ (Double D (face v ((j:R)-(i:R)) y p) ∨
    U (face v ((j:R)-(i:R)) y p))
  have all := Rare.finite 8 f (fun j n => slot complete reg op unit m n (h j n))
  obtain ⟨r,rp,q⟩ := all.select complete
  refine ⟨r,rp,?_⟩
  intro z l
  obtain ⟨p,_,k⟩ := q z l
  let w := spin v p.1
  let b := shift z w (-(i:R))
  have e : window b w i=z := by
    dsimp [window,b,shift]
    exact Prod.ext (by grind) (by grind)
  refine ⟨b,w,spin_unit _ unit _,e,?_⟩
  intro j n ne
  rw [←shift_eq b w i j,e]
  exact Classical.byContradiction (fun g => k ⟨j,n,ne,g⟩)

theorem mask (complete : Complete R) (cl : Clean D) (reg : Regular D) (rich : Rich D) :
    ∃ O B : Pt R → Prop, BoxOpen O ∧ Clean O ∧
      (∀ a v, norm2 v=1 → (∀ j<8,B (window a v j)) → False) ∧
      (∀ y r, 0<r → (∀ z,Box y r z → ¬B z) → O y) ∧ Repairable B := by
  obtain ⟨M,sub,m,n,t,u,w⟩ := saturate cl reg (fun _ => amplify complete)
  exact ⟨Interior M,Double M,t,u,seed rich sub m n,w,repair complete n⟩

end Repair
end Erdos188

-- RepairAEdense.lean
/-! Extension from a dense set of direction-wise almost-everywhere
constraints. We never intersect uncountably many exceptional sets.
Each alleged failure chooses one nearby good direction and one common
translation avoiding all the bad slots as well as its own exceptional set. -/
namespace Erdos188.Repair
open Mixed Mixed.Coordinates

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {D A E B : Pt R → Prop} {p q x y z a b u v w : Pt R}
  {r s t d e k m : R} {i j : Nat}

/-- Null in the elementary open square content. -/
def ZeroCost (E : Pt R → Prop) := ∀ ε : R,0<ε → Cheap E ε

/-- One-sided version of the density-one core: D captures almost every
point of A and all its points have A-density one. -/
def DensityCore (A D : Pt R → Prop) :=
  (∀ z,D z → Thin (fun y => ¬A y) z) ∧ ZeroCost (fun y => A y ∧ ¬D y)

def Bad (A : Pt R → Prop) (v a : Pt R) :=
  (A a ∧ A (window a v 1)) ∨ (∀ j<8, ¬A (window a v j))

def DirectionAE (A : Pt R → Prop) :=
  ∀ v : Pt R,norm2 v=1 → ∀ r : R, 0<r → ∃ w : Pt R,
    norm2 w=1 ∧ Box v r w ∧ ZeroCost (Bad A w)

namespace AE
def offset (a p : Pt R) : Pt R := (a.1+p.1,a.2+p.2)
def sample (a : Pt R) (i : Nat) (w p : Pt R) := window (offset a p) w i

theorem thin_mod (h : Thin E z) (f : ZeroCost B)
    (sub : ∀ p,D p → E p ∨ B p) : Thin D z := by
  intro ε ep
  obtain ⟨δ,g,k⟩ := h (ε/2) (by grind)
  refine ⟨δ,g,?_⟩
  intro r rp rd
  have m := Erdos188.OrderFacts.rule_mul_pos (show 0<ε/2 by grind) (Erdos188.OrderFacts.rule_sq_pos (show r≠0 by grind))
  exact ((k r rp rd).join (f _ m)).less
    (fun p m => (sub p m.2).imp (fun u => ⟨m.1,u⟩) (fun u => u)) (by grind)

theorem regular (h : DensityCore A D) : Regular D := by
  intro x d
  apply thin_mod (h.1 x d) h.2
  intro p m
  by_cases a : A p
  · exact .inr ⟨a,m⟩
  · exact .inl a

theorem transfer (h : DensityCore A D) (t : Thin D x) : Thin A x := by
  apply thin_mod t h.2
  intro p a
  by_cases m : D p
  · exact .inl m
  · exact .inr ⟨a,m⟩

theorem coordinate (a b c : R) (p : R) (rp : 0<r) (j : Nat) (small : j<8)
    (near : Within r b c) (u : r≤p) (w : p≤2*r) :
    Within (10*r) (a+(j:R)*b) (a+p+(j:R)*c) := by
  have pos : 0≤(j:R) := Erdos188.OrderFacts.rule_natCast_nonneg
  have bound := Erdos188.OrderFacts.rule_natCast_le_natCast_of_le (R:=R) _ _ (show j≤7 by omega)
  have seven : ((7:Nat):R)=7 := by grind
  have v := Erdos188.OrderFacts.rule_mul_nonneg (show 0≤7-(j:R) by grind) (Std.le_of_lt rp)
  unfold Within at near ⊢
  have f := Erdos188.OrderFacts.rule_mul_nonneg pos (show 0≤r+c-b by grind)
  have g := Erdos188.OrderFacts.rule_mul_nonneg pos (show 0≤r+b-c by grind)
  grind

theorem tested (j : Nat) (small : j<8) (h : Thin E (window a v j)) :
    Rare (fun w p => E (sample a j w p)) v := by
  intro ε ep
  obtain ⟨δ,d,m⟩ := h.priced (show (0:R)<1 by grind) (show (0:R)<10 by grind) ep
  refine ⟨δ,d,?_⟩
  intro r rp rd w k
  apply m r rp rd (sample a j w)
  · intro p q _ _ s b
    dsimp [sample,window,offset,Box,Within] at b ⊢
    grind
  · intro p b
    exact ⟨coordinate _ _ _ _ rp j small k.1 b.1 b.2.1,coordinate _ _ _ _ rp j small k.2 b.2.2.1 b.2.2.2⟩

theorem select (complete : Complete R) (ae : DirectionAE A) (unit : norm2 v=1)
    (a : Pt R) {g : Pt R → Pt R → Prop} (m : Rare g v) :
    ∃ w p, ¬Bad A w (offset a p) ∧ ¬g w p := by
  obtain ⟨δ,d,c⟩ := m (1/16) (by grind)
  let r := δ/2
  have rp : 0<r := by unfold r;grind
  have sq := Erdos188.OrderFacts.rule_sq_pos (show r≠0 by grind)
  obtain ⟨w,_,h,b⟩ := ae v unit r rp
  have t := c r rp (by unfold r;grind) w h
  have u : Coarse (offset a) r 1 := by
    intro p q _ _ s m
    dsimp [offset,Box,Within] at m ⊢;grind
  have bad := (b (r^2/64) (by grind)).pull u
  have all : Cheap (fun p => Cube r p ∧ (Bad A w (offset a p) ∨ g w p)) (r^2/8) := by
    apply (bad.join t).less
    · rintro p ⟨h,j|j⟩
      · exact .inl ⟨h,j⟩
      · exact .inr ⟨h,j⟩
    · grind
  obtain ⟨p,_,n⟩ := all.miss complete rp (by grind)
  exact ⟨w,p,fun j => n (.inl j),fun j => n (.inr j)⟩

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem zero (x v : Pt R) : window x v 0=x := by
  apply Prod.ext <;> dsimp [window] <;> grind

theorem clean (complete : Complete R) (ae : DirectionAE A) (core : DensityCore A D) : Clean D := by
  intro x y d e s
  let v := back y x
  have u : norm2 v=1 := by dsimp [v,back,norm2,sqd] at s ⊢;grind
  have one : window x v 1=y := by apply Prod.ext <;> dsimp [v,back,window] <;> grind
  have m : Thin (fun p => ¬A p) (window x v 0) := by rw [zero];exact core.1 x d
  have n : Thin (fun p => ¬A p) (window x v 1) := by rw [one];exact core.1 y e
  obtain ⟨w,p,k,l⟩ := select complete ae u x
    ((tested 0 (by decide) m).join (tested 1 (by decide) n))
  have a : A (sample x 0 w p) := Classical.byContradiction (fun h => l (.inl h))
  dsimp [sample] at a
  rw [zero] at a
  exact k (.inl ⟨a,Classical.byContradiction (fun h => l (.inr h))⟩)

theorem rich (complete : Complete R) (ae : DirectionAE A) (core : DensityCore A D) : Rich D := by
  intro x v u
  apply Classical.byContradiction
  intro bad
  have m : ∀ j<8,Thin A (window x v j) := fun j t =>
    transfer core (Classical.byContradiction (fun e => bad ⟨j,t,e⟩))
  have n := Rare.finite 8 (fun j w p => A (sample x j w p))
    (fun j t => tested j t (m j t))
  obtain ⟨w,p,k,l⟩ := select complete ae u x n
  exact k (.inr (fun j t a => l ⟨j,t,a⟩))

end AE

theorem from_dense_ae (complete : Complete R) (h : DirectionAE A) (core : DensityCore A D) :
    Clean D ∧ Regular D ∧ Rich D :=
  ⟨AE.clean complete h core,AE.regular core,AE.rich complete h core⟩


end Erdos188.Repair

-- RepairPacking.lean
/-! Finite disjoint square packing, by integration of the same two
piecewise-linear primitives as the square-cover inequality. -/
namespace Erdos188.Repair.Packing
open Mixed Mixed.Coordinates Area
variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {l : List (Tile R)} {a b t c r d x y : R}

def Fits (r : R) (t : Tile R) :=
  0<t.2 ∧ (-r≤fst t-t.2 ∧ fst t+t.2≤r) ∧ (-r≤snd t-t.2 ∧ snd t+t.2≤r)

def Packed (r : R) : List (Tile R) → Prop
  | [] => True
  | t::l => Fits r t ∧ (∀ p, Box t.1 t.2 p → ¬Hit l p) ∧ Packed r l

omit [IsStrictOrderedRing R] in
theorem Packed.fits (h : Packed r l) : ∀ t∈l, Fits r t := by
  induction l with
  | nil => simp
  | cons t l ih =>
    intro q m
    rcases List.mem_cons.mp m with e|e
    · exact e.symm ▸ h.1
    · exact ih h.2.2 _ e

variable (x w : Tile R → R)

theorem upper_slope (s : List R) (ab : a<b)
    (all : ∀ y,a<y → y<b → level x w l y≤d)
    (contains : ∀ z ∈ cuts x l, a<z → z<b → z∈s) :
    primitive x w l b - primitive x w l a≤d*(b-a) := by
  induction s generalizing a b with
  | nil =>
    have clean : ∀ z ∈ cuts x l, ¬(a<z ∧ z<b) :=
      fun z m h => List.not_mem_nil (contains z m h.1 h.2)
    rw [linear x w ab clean]
    have p := all ((a+b)/2) (by grind) (by grind)
    exact Erdos188.OrderFacts.rule_mul_le_mul_of_nonneg_right p (by grind)
  | cons v s ih =>
    have head (z) (h : z∈cuts x l) (l₀ : a<z) (r₀ : z<b) (ne : z≠v) : z∈s :=
      (List.mem_cons.mp (contains _ h l₀ r₀)).resolve_left ne
    by_cases inner : a<v ∧ v<b
    · have h := ih inner.1 (fun z g t => all z g (Std.lt_trans t inner.2))
        (fun z m n q => head z m n (Std.lt_trans q inner.2) (by grind))
      have k := ih inner.2 (fun z g t => all z (Std.lt_trans inner.1 g) t)
        (fun z m n q => head z m (Std.lt_trans inner.1 n) q (by grind))
      grind
    · exact ih ab all (fun z m n q => head z m n q (fun e => inner (e ▸ And.intro n q)))


theorem primitive_full (h : ∀ t∈l,0<t.2 ∧ a≤x t-t.2 ∧ x t+t.2≤b) :
    primitive x w l b - primitive x w l a = total (fun t => w t * span t.2) l := by
  induction l with
  | nil => dsimp [primitive,total];grind
  | cons t l ih =>
    obtain ⟨p,u,v⟩ := h t (by simp)
    have g := ih (fun q m => h _ (by simp [m]))
    have n : ¬b≤x t-t.2 := by grind
    have e : ramp (x t) t.2 b=span t.2 := by simp only [ramp,ite_eq_right n,ite_eq_left v]
    have f : ramp (x t) t.2 a=0 := by simp only [ramp,ite_eq_left u]
    dsimp [primitive,total] at g ⊢
    rw [e,f];grind

theorem integrate_le (ab : a<b) (h : ∀ t∈l,0<t.2 ∧ a≤x t-t.2 ∧ x t+t.2≤b)
    (all : ∀ y,level x w l y≤d) :
    total (fun t => w t * span t.2) l ≤ d*(b-a) := by
  rw [←primitive_full x w h]
  exact upper_slope x w (cuts x l) ab (fun z _ _ => all z) (fun _ m _ _ => m)

omit [IsStrictOrderedRing R] in
theorem empty_level (h : ¬Hit l (a,b)) : level fst (row b) l a=0 := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    have m : level fst (row b) l a=0 :=
      ih (fun ⟨u,v,k⟩ => h ⟨u,List.mem_cons_of_mem _ v,k⟩)
    have no : ¬(Within t.2 (fst t) a ∧ Within t.2 (snd t) b) :=
      fun r => h ⟨t,by simp,r⟩
    dsimp [level,total] at m ⊢
    rw [m]
    dsimp [weight,row]
    split <;> try split
    all_goals grind

theorem level_le (h : Packed r l) (z y : R) : level fst (row y) l z ≤ 1 := by
  induction l with
  | nil => dsimp [level,total];grind
  | cons t l ih =>
    have m := ih h.2.2
    by_cases b : Box t.1 t.2 (z,y)
    · have e := empty_level (h.2.1 _ b)
      have u : Within t.2 (fst t) z := b.1
      have v : Within t.2 (snd t) y := b.2
      dsimp [level,total] at e ⊢
      rw [e]
      simp only [weight,row,ite_eq_left u,ite_eq_left v]
      grind
    have no : ¬(Within t.2 (fst t) z ∧ Within t.2 (snd t) y) := b
    have e : weight (fst t) t.2 (row y t) z=0 := by
      dsimp [weight,row]
      split <;> try split
      all_goals grind
    dsimp [level,total] at m ⊢
    rw [e];grind

omit [IsStrictOrderedRing R] in
theorem full_square (h : Packed r l) :
    total (fun t => span t.2 * span t.2) l=4*cost l := by
  induction l with
  | nil => dsimp [cost,total];grind
  | cons t l ih =>
    have e := ih h.2.2
    have k : span t.2=2*t.2 := by simp only [span,ite_eq_left h.1.1]
    rw [cost,total,e,k];grind

theorem bound (rp : 0<r) (h : Packed r l) : cost l ≤ r^2 := by
  have e : -r<r := by grind
  have line (y : R) : level snd (fun t => span t.2) l y ≤ 1*(r-(-r)) := by
    rw [←column_level]
    exact integrate_le fst (row y) e
      (fun t m => ⟨(h.fits _ m).1,(h.fits _ m).2.1⟩) (fun z => level_le h z y)
  have v := integrate_le snd (fun t => span t.2) e
    (fun t m => ⟨(h.fits _ m).1,(h.fits _ m).2.2⟩) line
  rw [full_square h] at v
  grind

end Erdos188.Repair.Packing

-- RepairExhaust.lean
/-! Greedy disjoint subboxes with shrinking total tail. Fourfold dilations
hit every point of the open set, and fivefold dilations remain inside
one of the specified open sets. -/
namespace Erdos188.Repair.Packing
open Mixed Mixed.Coordinates

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {l k : List (Tile R)} {a b r d ε : R} {x y p : Pt R} {t u : Tile R}
  {F : Nat → Pt R → Prop} {V U : Pt R → Prop}

def Region (r : R) (x : Pt R) := Box (0,0) r x

def Allowed (F : Nat → Pt R → Prop) (r : R) (t : Tile R) :=
  Fits r t ∧ t.2≤1 ∧ ∃ i,∀ y,Box t.1 (5*t.2) y → F i y

def Wide (l : List (Tile R)) (x : Pt R) :=
  ∃ t∈l, Box t.1 (4*t.2) x

def Pending (F : Nat → Pt R → Prop) (r : R) (l : List (Tile R)) (t : Tile R) :=
  Allowed F r t ∧ ¬Wide l t.1

structure Stock (F : Nat → Pt R → Prop) (r : R) (l : List (Tile R)) : Prop where
  ok : ∀ t∈l, Allowed F r t
  packed : Packed r l
  disjoint : ∀ t, Pending F r l t → ∀ y, Box t.1 t.2 y → ¬Hit l y

theorem available (op : ∀ i,BoxOpen (F i)) (reg : Region r x) (hit : ∃ i,F i x) :
    ∃ s,Allowed F r (x,s) := by
  obtain ⟨i,m⟩ := hit
  obtain ⟨t,p,o⟩ := op i x m
  obtain ⟨u,e,k⟩ := box_refine reg
  obtain ⟨b,d,q,a⟩ := cutoff p e
  obtain ⟨w,h,g,v⟩ := cutoff d (show (0:R)<1 by grind)
  have inside : Region r (x.1+w/2,x.2+w/2) := k _ (by dsimp [Box,Within];grind)
  have lower : Region r (x.1-w/2,x.2-w/2) := k _ (by dsimp [Box,Within];grind)
  refine ⟨w/8,?_,by dsimp;grind,i,?_⟩
  · dsimp [Within,Box,Region,Fits,Area.fst,Area.snd] at inside lower ⊢
    grind
  · exact fun _ j => o _ (j.enlarge (by dsimp;grind))

omit [IsStrictOrderedRing R] in
theorem wide_in {u v : List (Tile R)} (e : ∀ t ∈ u,t∈v) (m : Wide u x) : Wide v x := by
  obtain ⟨t,a,h⟩ := m
  exact ⟨t,e t a,h⟩

theorem Stock.insert (h : Stock F r l) (p : Pending F r l t)
    (largest : ∀u, Pending F r l u → u.2 ≤ 2*t.2) : Stock F r (t::l) := by
  constructor
  · intro u m
    rcases List.mem_cons.mp m with e|e
    · exact e.symm ▸ p.1
    · exact h.ok _ e
  · exact ⟨p.1.1,h.disjoint _ p,h.packed⟩
  intro u b y d k
  have q : Pending F r l u := ⟨b.1,fun n => b.2 (wide_in (fun _ a => List.mem_cons_of_mem _ a) n)⟩
  obtain ⟨z,m,w⟩ := k
  rcases List.mem_cons.mp m with e|e
  · subst z
    have g := largest _ q
    have a := p.1.1.1
    exact b.2 ⟨t,by simp,(w.join d.reverse).enlarge (by grind)⟩
  · exact h.disjoint _ q y d ⟨z,e,w⟩

def Step (F : Nat → Pt R → Prop) (r : R) (l k : List (Tile R)) :=
  (∃ v,k=v++l) ∧ ∀t,Pending F r l t → t.2^2 ≤ 4*(cost k-cost l)

theorem Stock.increase (complete : Complete R) (h : Stock F r l) :
    ∃k, Stock F r k ∧ Step F r l k := by
  by_cases any : ∃t,Pending F r l t
  case neg => exact ⟨l,h,⟨[],rfl⟩,fun t m => (any ⟨t,m⟩).elim⟩
  let P := fun s : R => ∃ t, Pending F r l t ∧ s=t.2
  obtain ⟨u,f⟩ := any
  obtain ⟨a,m,j⟩ := complete P ⟨u.2,u,f,rfl⟩ ⟨1,fun _ ⟨_,s,e⟩ => e.symm ▸ s.1.2.1⟩
  have ap : 0<a := Std.lt_of_lt_of_le f.1.1.1 (m _ ⟨u,f,rfl⟩)
  obtain ⟨_,⟨t,b,rfl⟩,p⟩ := j (a/2) (by grind)
  have gr : ∀z,Pending F r l z → z.2 ≤ 2*t.2 := by
    intro z w
    have g := m _ ⟨z,w,rfl⟩
    grind
  refine ⟨t::l,h.insert b gr,⟨[t],rfl⟩,?_⟩
  intro z w
  have e := gr z w
  have d := w.1.1.1
  have k := Erdos188.OrderFacts.rule_mul_nonneg (show 0≤2*t.2-z.2 by grind)
    (show 0≤2*t.2+z.2 by grind)
  rw [cost];grind

theorem trajectory (complete : Complete R) (F : Nat → Pt R → Prop) (r : R) :
    ∃ L : Nat → List (Tile R), ∀ n, Stock F r (L n) ∧ Step F r (L n) (L (n+1)) := by
  let A := {l : List (Tile R) // Stock F r l}
  have empty : Stock F r [] := by
    constructor
    · exact fun _ m => (List.not_mem_nil m).elim
    · exact trivial
    · exact fun _ _ _ _ ⟨_,m,_⟩ => List.not_mem_nil m
  let inc := fun l : A => l.property.increase complete
  let next := fun l : A => (⟨Classical.choose (inc l),(Classical.choose_spec (inc l)).1⟩ : A)
  let seq : Nat → A := Nat.rec (⟨[],empty⟩ : A) (fun _ l => next l)
  exact ⟨fun n => (seq n).val,fun n => ⟨(seq n).property,(Classical.choose_spec (inc (seq n))).2⟩⟩

variable {L : Nat → List (Tile R)}

omit [Field R] [LinearOrder R] [IsStrictOrderedRing R] in
theorem suffix {f : Nat → List (Tile R)} (step : ∀n,∃v,f (n+1)=v++f n) {i j : Nat}
    (le : i≤j) : ∃v, f j=v++f i := by
  induction le with
  | refl => exact ⟨[],rfl⟩
  | @step k _ h =>
    obtain ⟨u,q⟩ := h
    obtain ⟨v,t⟩ := step k
    exact ⟨v++u,by rw [t,q,List.append_assoc]⟩

theorem near_total (complete : Complete R) (rp : 0<r)
    (h : ∀n,Stock F r (L n) ∧ Step F r (L n) (L (n+1))) (ep : 0<ε) :
    ∃ N,∀n,cost (L n)-cost (L N)<ε := by
  let P := fun t : R => ∃ n,t=cost (L n)
  obtain ⟨a,b,c⟩ := complete P ⟨_,0,rfl⟩
    ⟨r^2,fun _ ⟨n,e⟩ => e.symm ▸ bound rp (h n).1.packed⟩
  obtain ⟨_,⟨N,rfl⟩,g⟩ := c (a-ε) (by grind)
  exact ⟨N,fun n => by have := b _ ⟨n,rfl⟩;grind⟩

theorem reaches (complete : Complete R) (rp : 0<r)
    (h : ∀n,Stock F r (L n) ∧ Step F r (L n) (L (n+1)))
    (a : Allowed F r t) : ∃N,Wide (L N) t.1 := by
  have d := Erdos188.OrderFacts.rule_sq_pos (show t.2 ≠ 0 by have := a.1.1;grind)
  obtain ⟨N,g⟩ := near_total complete rp h (show 0<t.2^2/4 by grind)
  refine ⟨N,Classical.byContradiction ?_⟩
  intro z
  have u := g (N+1)
  have b := (h N).2.2 t ⟨a,z⟩
  grind

def enlarge (t : Tile R) : Tile R := (t.1,4*t.2)

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem expanded (l : List (Tile R)) : cost (l.map enlarge) = 16*cost l := by
  induction l with
  | nil => simp only [cost,List.map_nil];grind
  | cons t l h =>
    simp only [List.map_cons,cost,h,enlarge]
    grind

theorem tail_cover (complete : Complete R) (rp : 0<r) (ep : 0<ε)
    (h : ∀n,Stock F r (L n) ∧ Step F r (L n) (L (n+1))) :
    ∃ N, Cheap (fun p => (∃s,Allowed F r (p,s)) ∧ ¬Wide (L N) p) ε := by
  have step := fun n => (h n).2.1
  obtain ⟨N,b⟩ := near_total complete rp h (show 0<ε/16 by grind)
  have w (k : Nat) : ∃u,L (N+k)=u++L N := suffix step (Nat.le_add_right N k)
  let W := fun k => Classical.choose (w k)
  have eq (k) : L (N+k)=W k++L N := Classical.choose_spec (w k)
  refine ⟨N,fun k => (W k).map enlarge,?_,?_,?_⟩
  · intro k
    have m := b (N+k)
    rw [eq k,cost_append] at m
    rw [expanded];grind
  · intro i j le t m
    obtain ⟨u,o,k⟩ := List.mem_map.mp m
    obtain ⟨v,z⟩ := suffix step (show N+i ≤ N+j by omega)
    rw [eq i,eq j,←List.append_assoc] at z
    have f := List.append_cancel_right z
    exact List.mem_map.mpr ⟨u,by rw [f];exact List.mem_append.mpr (.inr o),k⟩
  rintro p ⟨⟨s,a⟩,n⟩
  obtain ⟨j,t,m,u⟩ := reaches complete rp h a
  obtain ⟨v,g⟩ := suffix step (show j≤N+j by omega)
  have mk : t∈L (N+j) := by rw [g];exact List.mem_append.mpr (.inr m)
  rw [eq j] at mk
  have z := (List.mem_append.mp mk).resolve_right (fun e => n ⟨t,e,u⟩)
  exact ⟨j,enlarge t,List.mem_map.mpr ⟨t,z,rfl⟩,u⟩

theorem open_inter (a : BoxOpen U) (b : BoxOpen V) : BoxOpen (fun p => U p ∧ V p) := by
  intro z h
  obtain ⟨r,m,q⟩ := a z h.1
  obtain ⟨s,u,v⟩ := b z h.2
  obtain ⟨t,w,i,j⟩ := cutoff m u
  exact ⟨t,w,fun y h => ⟨q y (h.enlarge i),v y (h.enlarge j)⟩⟩

theorem open_all : BoxOpen (fun _ : Pt R => True) := fun _ _ => ⟨1,by grind,fun _ _ => trivial⟩

def Escape (t : Tile R) (z : Pt R) :=
  ∃ s : R,0<s ∧ ∀ y,Box z s y → ¬Box t.1 (4*t.2) y

theorem escape_open (t : Tile R) : BoxOpen (Escape t) := by
  rintro p ⟨s,b,g⟩
  have u : 0<s/2 := by grind
  exact ⟨s/2,u,fun q m => ⟨s/2,u,fun z n => g _ ((m.join n).enlarge (by grind))⟩⟩

theorem escape_five (e : ¬Escape t p) (k : 0<t.2) : Box t.1 (5*t.2) p := by
  apply Classical.byContradiction
  intro no
  exact e ⟨t.2,k,fun z h g => no ((g.join h.reverse).enlarge (by grind))⟩

def Beyond (l : List (Tile R)) (z : Pt R) := ∀t∈l,Escape t z

theorem beyond_open (l : List (Tile R)) : BoxOpen (Beyond l) := by
  induction l with
  | nil =>
    intro p _
    exact ⟨1,by grind,fun _ _ _ m => (List.not_mem_nil m).elim⟩
  | cons t l h =>
    have e : Beyond (t::l) = fun z => Escape t z ∧ Beyond l z := by
      funext z;unfold Beyond;simp
    rw [e]
    exact open_inter (escape_open t) h

theorem beyond_gap (h : Beyond l x) : ¬Wide l x := by
  rintro ⟨t,m,g⟩
  obtain ⟨s,d,n⟩ := h t m
  exact n _ (Box.same _ d) g

theorem finite_range (d : ∀t∈l, Allowed F r t) :
    ∃N : Nat,∀x, ¬Beyond l x → ∃i<N,F i x := by
  induction l with
  | nil =>
    exact ⟨0,fun _ no => (no (fun _ m => (List.not_mem_nil m).elim)).elim⟩
  | cons t l h =>
    have a := d t (by simp)
    obtain ⟨n,g⟩ := h (fun u m => d u (List.mem_cons_of_mem _ m))
    obtain ⟨i,m⟩ := a.2.2
    refine ⟨n+i+1,?_⟩
    intro x z
    by_cases b : Escape t x
    · have k : ¬Beyond l x := by
        intro e;apply z
        intro u f
        rcases List.mem_cons.mp f with q|q
        · exact q.symm ▸ b
        · exact e u q
      obtain ⟨j,k,a⟩ := g x k
      exact ⟨j,by omega,a⟩
    · exact ⟨i,by omega,m _ (escape_five b a.1.1)⟩

theorem trim (complete : Complete R) (op : ∀i,BoxOpen (F i)) (rp : 0<r) (ep : 0<ε) :
    ∃ V : Pt R → Prop, ∃ N : Nat, BoxOpen V ∧
      (∀x, ¬V x → ∃i<N,F i x) ∧ Cheap (fun x => Region r x ∧ (∃i,F i x) ∧ V x) ε := by
  obtain ⟨L,h⟩ := trajectory complete F r
  obtain ⟨n,w⟩ := tail_cover complete rp ep h
  obtain ⟨N,b⟩ := finite_range (h n).1.ok
  exact ⟨Beyond (L n),N,beyond_open _,b,w.less
    (fun p h => ⟨available op h.1 h.2.1,beyond_gap h.2.2⟩) (Std.le_refl _)⟩


end Erdos188.Repair.Packing

-- Prelim.lean
/-! The deterministic passage from a saturated small-translation witness
property to the closed unit envelope. The analytic witness property, and
the local path/face carrier, remain explicit inputs. -/
namespace Erdos188.Prelim
open Mixed Coordinates

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

def Box (p : Pt R) (r : R) (z : Pt R) : Prop :=
  p.1-r < z.1 ∧ z.1 < p.1+r ∧ p.2-r < z.2 ∧ z.2 < p.2+r

def BoxOpen (U : Pt R → Prop) : Prop :=
  ∀ p, U p → ∃ r, 0 < r ∧ ∀ z, Box p r z → U z

def AvoidsUnit (U : Pt R → Prop) : Prop :=
  ∀ p q, U p → U q → sqd p q ≠ 1

def NoBlueEight (B : Pt R → Prop) : Prop :=
  ∀ a v, norm2 v = 1 → (∀ j < 8, B (window a v j)) → False

def BadColor (B : Pt R → Prop) : Prop :=
  AvoidsUnit (fun z => ¬ B z) ∧ NoBlueEight B

def Unite (U V : Pt R → Prop) (p : Pt R) : Prop := U p ∨ V p

theorem small {a b : R} (ha : 0 < a) (hb : 0 < b) :
    ∃ r, 0 < r ∧ r ≤ a ∧ r ≤ b := by
  by_cases h : a ≤ b
  · exact ⟨a,ha,by grind,h⟩
  · exact ⟨b,hb,by grind,by grind⟩

theorem box_mono {p y : Pt R} {r s : R} (h : Box p r y) (rs : r ≤ s) :
    Box p s y := by
  rcases h with ⟨a,b,c,d⟩
  exact ⟨by grind,by grind,by grind,by grind⟩

theorem box_center (p : Pt R) {r : R} (hr : 0 < r) : Box p r p :=
  ⟨by grind,by grind,by grind,by grind⟩

theorem box_open (p : Pt R) (r : R) : BoxOpen (Box p r) := by
  rintro z ⟨a,b,c,d⟩
  have A : 0 < z.1-(p.1-r) := by grind
  have B : 0 < p.1+r-z.1 := by grind
  have C : 0 < z.2-(p.2-r) := by grind
  have D : 0 < p.2+r-z.2 := by grind
  obtain ⟨u,up,ua,ub⟩ := small A B
  obtain ⟨v,vp,vc,vd⟩ := small C D
  obtain ⟨w,wp,wu,wv⟩ := small up vp
  exact ⟨w,wp,fun y ⟨f,g,h,i⟩ => ⟨by grind,by grind,by grind,by grind⟩⟩

omit [IsStrictOrderedRing R] in
theorem boxUnion {U V : Pt R → Prop} (hu : BoxOpen U) (hv : BoxOpen V) :
    BoxOpen (Unite U V) := by
  rintro p (h|h)
  · obtain ⟨r,rp,g⟩ := hu p h
    exact ⟨r,rp,fun z hz => Or.inl (g z hz)⟩
  · obtain ⟨r,rp,g⟩ := hv p h
    exact ⟨r,rp,fun z hz => Or.inr (g z hz)⟩

theorem box_lt_one {p x y : Pt R} {r : R} (small : r ≤ 1/4)
    (hx : Box p r x) (hy : Box p r y) : sqd x y < 1 := by
  rcases hx with ⟨a,b,c,d⟩
  rcases hy with ⟨e,f,g,h⟩
  have f₁ : 0 < (1/2:R) - (x.1-y.1) := by grind
  have f₂ : 0 < (1/2:R) + (x.1-y.1) := by grind
  have f₃ : 0 < (1/2:R) - (x.2-y.2) := by grind
  have f₄ : 0 < (1/2:R) + (x.2-y.2) := by grind
  have A := Erdos188.OrderFacts.rule_mul_pos f₁ f₂
  have B := Erdos188.OrderFacts.rule_mul_pos f₃ f₄
  unfold sqd
  grind

theorem length_gap {i j : Nat} (h : i < j) : (1:R) ≤ (j:R)-(i:R) := by
  have z := Erdos188.OrderFacts.rule_natCast_le_natCast_of_le (R:=R) (i+1) j (by omega)
  rw [Erdos188.OrderFacts.rule_natCast_add,Erdos188.OrderFacts.rule_natCast_one] at z
  grind

theorem window_gap (a v : Pt R) (hv : norm2 v = 1) {i j : Nat} (ne : i ≠ j) :
    1 ≤ sqd (window a v i) (window a v j) := by
  have d := Mixed.Secants.mark_distance (a,v) hv i j
  change sqd (window a v i) (window a v j) = ((i:R)-(j:R))^2 at d
  rw [d]
  by_cases h : i < j
  · have g := length_gap (R:=R) h
    have P := Erdos188.OrderFacts.rule_mul_nonneg (show 0 ≤ (j:R)-(i:R)-1 by grind)
      (show 0 ≤ (j:R)-(i:R)+1 by grind)
    grind
  · have g := length_gap (R:=R) (i:=j) (j:=i) (by omega)
    have P := Erdos188.OrderFacts.rule_mul_nonneg (show 0 ≤ (i:R)-(j:R)-1 by grind)
      (show 0 ≤ (i:R)-(j:R)+1 by grind)
    grind

theorem box_avoided {O : Pt R → Prop} {z : Pt R} (h : ¬ accessible O z) :
    ∃ r, 0 < r ∧ r ≤ 1/4 ∧ ∀ p, Box z r p → ¬ O p := by
  classical
  apply Classical.byContradiction
  intro n
  apply h
  intro e ep
  obtain ⟨r,rp,re,rq⟩ := small ep (show 0 < (1/4:R) by grind)
  by_cases q : ∃ p, Box z r p ∧ O p
  · obtain ⟨p,b,hp⟩ := q
    exact ⟨p,hp,box_mono b re⟩
  · exact False.elim (n ⟨r,rp,rq,fun p bp hp => q ⟨p,bp,hp⟩⟩)

theorem inside_accessible {O : Pt R → Prop} (p : Pt R) (h : O p) :
    accessible O p := fun _ hr => ⟨p,h,box_center p hr⟩

theorem closure_closed (O : Pt R → Prop) : PointClosed (accessible O) := by
  intro f z hx hy h r hr
  have hp : 0 < r/2 := by grind
  obtain ⟨n,⟨a,b⟩,c,d⟩ := ((hx _ hp).both (hy _ hp)).pick
  obtain ⟨p,sp,e,g,i,j⟩ := h n _ hp
  exact ⟨p,sp,by grind,by grind,by grind,by grind⟩

theorem closure_avoids {O : Pt R → Prop} (op : BoxOpen O) (unit : AvoidsUnit O)
    {z o : Pt R} (hz : accessible O z) (ho : O o) : sqd z o ≠ 1 := by
  intro e
  obtain ⟨r,rp,h⟩ := op o ho
  obtain ⟨z',oz,a,b,c,d⟩ := hz r rp
  let o' : Pt R := (o.1+z'.1-z.1,o.2+z'.2-z.2)
  have b' : Box o r o' := by
    dsimp [Box,o']
    exact ⟨by grind,by grind,by grind,by grind⟩
  have eq : sqd z' o' = sqd z o := by dsimp [sqd,o']; grind
  exact (unit z' o' oz (h o' b')) (eq.trans e)

/-- For each translation of the distinguished site, keep all the other
sites in the open auxiliary mask or in the certified blue class. This
is the only part below that will use the two-angle density estimate. -/
def Repair (B : Pt R → Prop) : Prop :=
  ∀ (U : Pt R → Prop), BoxOpen U →
    ∀ (a v : Pt R) (i : Nat), norm2 v = 1 → i < 8 →
      (∀ j < 8, j ≠ i → Unite B U (window a v j)) →
      ∃ r, 0 < r ∧ ∀ z, Box (window a v i) r z →
        ∃ a' v', norm2 v' = 1 ∧ window a' v' i = z ∧
          ∀ j < 8, j ≠ i → Unite B U (window a' v' j)

structure Input (O B : Pt R → Prop) : Prop where
  openO : BoxOpen O
  unitO : AvoidsUnit O
  seed : NoBlueEight B
  localRed : ∀ y r, 0 < r → (∀ z, Box y r z → ¬ B z) → O y
  repair : Repair B

theorem extend_box {O B U : Pt R → Prop} (h : Input O B) (op : BoxOpen U)
    (legal : NoBlueEight (Unite B U)) {p : Pt R} {r : R} (small : r ≤ 1/4)
    (outside : ∀ z, Box p r z → ¬ O z) :
    NoBlueEight (Unite B (Unite U (Box p r))) := by
  intro a v hv all
  classical
  by_cases atBox : ∃ i, i < 8 ∧ Box p r (window a v i)
  · obtain ⟨i,hi,y⟩ := atBox
    have rest (j : Nat) (hj : j < 8) (ne : j ≠ i) :
        Unite B U (window a v j) := by
      rcases all j hj with b|u|bx
      · exact Or.inl b
      · exact Or.inr u
      · have a₁ := box_lt_one small bx y
        have a₂ := window_gap a v hv ne
        grind
    obtain ⟨s,sp,repair⟩ := h.repair U op a v i hv hi rest
    have localNone (z : Pt R) (hz : Box (window a v i) s z) : ¬ B z := by
      intro bz
      obtain ⟨a',v',hv',eq,hs⟩ := repair z hz
      apply legal a' v' hv'
      intro j hj
      by_cases e : j=i
      · subst j
        exact Or.inl (eq.symm ▸ bz)
      · exact hs j hj e
    exact (outside _ y) (h.localRed _ _ sp localNone)
  · apply legal a v hv
    intro j hj
    rcases all j hj with b|u|bx
    · exact Or.inl b
    · exact Or.inr u
    · exact False.elim (atBox ⟨j,hj,bx⟩)

theorem envelope_cover {O B : Pt R → Prop} (h : Input O B)
    (a v : Pt R) (hv : norm2 v = 1) : ∃ j < 8, accessible O (window a v j) := by
  classical
  apply Classical.byContradiction
  intro none
  have all (i : Nat) (hi : i < 8) : ¬ accessible O (window a v i) :=
    fun hp => none ⟨i,hi,hp⟩
  have aux (n : Nat) (hn : n ≤ 8) : ∃ U : Pt R → Prop, BoxOpen U ∧
      NoBlueEight (Unite B U) ∧ ∀ j < n, U (window a v j) := by
    induction n with
    | zero =>
      refine ⟨fun _ => False, (fun _ x => x.elim), ?_, fun j hj => (Nat.not_lt_zero j hj).elim⟩
      exact fun a' v' u H => h.seed a' v' u (fun j jh => (H j jh).resolve_right id)
    | succ n ih =>
      obtain ⟨U,op,legal,holds⟩ := ih (by omega)
      obtain ⟨r,rp,rs,out⟩ := box_avoided (all n (by omega))
      refine ⟨Unite U (Box (window a v n) r), boxUnion op (box_open _ _),
        extend_box h op legal rs out, ?_⟩
      intro j hj
      by_cases e : j=n
      · subst j
        exact Or.inr (box_center _ rp)
      · exact Or.inl (holds j (by omega))
  obtain ⟨U,_,legal,whole⟩ := aux 8 (by decide)
  exact legal a v hv (fun j hj => Or.inr (whole j hj))

theorem unit_envelope {O B : Pt R → Prop} (h : Input O B) :
    UnitEnvelope (accessible O) O where
  dense := fun _ h => h
  excludes := fun _ _ h₁ h₂ => closure_avoids h.openO h.unitO h₁ h₂
  cover := envelope_cover h

/-- The abstract root field and closure hypotheses need not be supplied
after a successful analytic transfer. The actual carrier theorem is a
separate, visible assumption; this does not prove the unrestricted target. -/
theorem no_bad_color (complete : Complete R)
    (transfer : ∀ B₀ : Pt R → Prop, BadColor B₀ → ∃ O B : Pt R → Prop, Input O B)
    (paths : ∀ O B : Pt R → Prop, ∀ h : Input O B, ∀ s : Root R,
      Local.Paths (Tags.actualTags complete (unit_envelope h) s)) :
    ∀ B₀ : Pt R → Prop, ¬ BadColor B₀ := by
  intro B₀ hb
  obtain ⟨O,B,h⟩ := transfer B₀ hb
  obtain ⟨s⟩ := root_exists complete
  exact Perfect.no_paths complete (closure_closed O) (unit_envelope h)
    inside_accessible s (paths O B h s)

/-- Transport the exact frozen colouring proposition across Cartesian
coordinates. Instantiation on complex numbers uses re/im and the norm
squared identity; the coordinates and operations are specified below. -/
structure Chart (X : Type) (R : Type) [Field R] where
  toPt : X → Pt R
  fromPt : Pt R → X
  left : ∀ x, fromPt (toPt x) = x
  right : ∀ p, toPt (fromPt p) = p
  distance : X → X → R
  length : X → R
  step : X → X → Nat → X
  distance_one : ∀ x y, distance x y = 1 ↔ sqd (toPt x) (toPt y) = 1
  length_one : ∀ x, length x = 1 ↔ norm2 (toPt x) = 1
  step_coords : ∀ a v j, toPt (step a v j) = window (toPt a) (toPt v) j

def FrozenAtEight {X : Type} (H : Chart X R) : Prop :=
  (1:Nat) ≤ 8 ∧ ∃ B : X → Prop,
    (∀ x, ¬ B x → ∀ y, ¬ B y → x ≠ y → H.distance x y ≠ 1) ∧
    ¬ ∃ a v, H.length v = 1 ∧ ∀ i < 8, B (H.step a v i)

theorem chart_of_frozen {X : Type} (H : Chart X R) (bad : FrozenAtEight H) :
    ∃ B : Pt R → Prop, BadColor B := by
  obtain ⟨_,B,hind,hout⟩ := bad
  refine ⟨fun p => B (H.fromPt p),?_,?_⟩
  · intro p q np nq e
    have pn : p ≠ q := by
      intro eq
      subst q
      unfold sqd at e
      grind
    have ne : H.fromPt p ≠ H.fromPt q := by
      intro eq
      apply pn
      simpa only [H.right] using congrArg H.toPt eq
    have d := (H.distance_one (H.fromPt p) (H.fromPt q)).mpr
      (by simpa only [H.right] using e)
    exact hind _ np _ nq ne d
  · intro a v hv all
    apply hout
    refine ⟨H.fromPt a,H.fromPt v, (H.length_one _).mpr ?_, ?_⟩
    · simpa only [H.right] using hv
    · intro j hj
      have eq := H.step_coords (H.fromPt a) (H.fromPt v) j
      rw [H.right,H.right] at eq
      simpa only [← eq, H.left] using all j hj

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem frozen_of_chart {X : Type} (H : Chart X R) (bad : ∃ B : Pt R → Prop, BadColor B) :
    FrozenAtEight H := by
  obtain ⟨B,red,blue⟩ := bad
  refine ⟨by decide,fun x => B (H.toPt x),?_,?_⟩
  · intro x hx y hy _ eq
    exact red _ _ hx hy ((H.distance_one _ _).mp eq)
  · rintro ⟨a,v,hv,all⟩
    apply blue (H.toPt a) (H.toPt v) ((H.length_one _).mp hv)
    intro j hj
    simpa only [H.step_coords] using all j hj

theorem frozen_iff {X : Type} (H : Chart X R) :
    FrozenAtEight H ↔ ∃ B : Pt R → Prop, BadColor B :=
  ⟨chart_of_frozen H,frozen_of_chart H⟩

theorem no_frozen {X : Type} (H : Chart X R) (complete : Complete R)
    (transfer : ∀ B₀ : Pt R → Prop, BadColor B₀ → ∃ O B : Pt R → Prop, Input O B)
    (paths : ∀ O B : Pt R → Prop, ∀ h : Input O B, ∀ s : Root R,
      Local.Paths (Tags.actualTags complete (unit_envelope h) s)) :
    ¬ FrozenAtEight H := by
  intro bad
  obtain ⟨B,b⟩ := chart_of_frozen H bad
  exact no_bad_color complete transfer paths B b

/-- Closed version after the local path/face carrier is instantiated. -/
theorem no_frozen_of_transfer {X : Type} (H : Chart X R) (complete : Complete R)
    (transfer : ∀ B₀ : Pt R → Prop, BadColor B₀ → ∃ O B : Pt R → Prop, Input O B) :
    ¬ FrozenAtEight H := by
  intro h
  obtain ⟨B,b⟩ := chart_of_frozen H h
  obtain ⟨O,Q,q⟩ := transfer B b
  exact Perfect.no_envelope complete (closure_closed O) (unit_envelope q) inside_accessible










end Erdos188.Prelim

-- P188Dense.lean
/-! From almost-everywhere constraints on a dense set of directions to a
contradiction. No hypothesis that the given coloring has the Baire property.
This file does NOT construct an almost-everywhere representative from an
arbitrary coloring. That remaining transfer has its exact type at the end. -/
namespace Erdos188
namespace Repair

open Mixed Mixed.Coordinates
variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

variable {D E F B O U : Pt R → Prop} {p q x y z a b u v w : Pt R}
  {r s t d e k m : R} {i j : Nat}

omit [IsStrictOrderedRing R] in
theorem box_iff : Prelim.Box x r y ↔ Box x r y :=
  ⟨fun ⟨i,j,k,l⟩ => ⟨⟨i,j⟩,k,l⟩,fun ⟨⟨i,j⟩,k,l⟩ => ⟨i,j,k,l⟩⟩

omit [IsStrictOrderedRing R] in
theorem op_iff : Prelim.BoxOpen U ↔ BoxOpen U := by
  constructor
  · intro h x m
    obtain ⟨r,p,t⟩ := h x m
    exact ⟨r,p,fun y k => t _ (box_iff.mpr k)⟩
  · intro h x m
    obtain ⟨r,p,t⟩ := h x m
    exact ⟨r,p,fun y k => t _ (box_iff.mp k)⟩

theorem dense_input (complete : Complete R) (h : DirectionAE E) (core : DensityCore E D) :
    ∃ O B : Pt R → Prop, Prelim.Input O B := by
  obtain ⟨c,d,r⟩ := from_dense_ae complete h core
  obtain ⟨O,B,op,cl,s,w,f⟩ := mask complete c d r
  refine ⟨O,B,op_iff.mpr op,cl,s,?_,?_⟩
  · intro x a t u
    exact w x a t (fun z p => u z (box_iff.mpr p))
  · intro U o a v i u n l
    obtain ⟨p,m,g⟩ := f U (op_iff.mp o) a v i u n l
    exact ⟨p,m,fun z t => g z (box_iff.mp t)⟩

theorem no_dense_ae (complete : Complete R) (h : DirectionAE E) (core : DensityCore E D) :
    False := by
  obtain ⟨O,B,f⟩ := dense_input complete h core
  exact Perfect.no_envelope complete (Prelim.closure_closed O)
    (Prelim.unit_envelope f) Prelim.inside_accessible

def DenseTransfer (R : Type) [Field R] [LinearOrder R] : Prop :=
  ∀ B : Pt R → Prop, Prelim.BadColor B →
    ∃ E D : Pt R → Prop, DirectionAE E ∧ DensityCore E D

theorem no_frozen_of_dense {X : Type} (H : Prelim.Chart X R) (complete : Complete R)
    (tr : DenseTransfer R) : ¬ Prelim.FrozenAtEight H := by
  intro bad
  obtain ⟨B,p⟩ := Prelim.chart_of_frozen H bad
  obtain ⟨_,_,q,w⟩ := tr B p
  exact no_dense_ae complete q w




end Repair
end Erdos188

-- P188Diff.lean
-- RepairNull.lean
namespace Erdos188
namespace Repair

open Mixed Mixed.Coordinates
variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

variable {D E F B O U : Pt R → Prop} {p q x y z a b u v w : Pt R}
  {r s t d e k m : R} {i j : Nat}


namespace Packs

def collect (P : Nat → Nat → List (Tile R)) (n : Nat) : Nat → List (Tile R)
  | 0 => []
  | i+1 => P i n ++ collect P n i

omit [Field R] [LinearOrder R] [IsStrictOrderedRing R] in
theorem mem {P : Nat → Nat → List (Tile R)} {w : Tile R} {n k : Nat} :
    w ∈ collect P n k ↔ ∃ j<k,w ∈ P j n := by
  induction k with
  | zero => simp [collect]
  | succ k ih =>
    rw [collect,List.mem_append,ih]
    constructor
    · rintro (m|⟨j,l,r⟩)
      · exact ⟨k,by omega,m⟩
      · exact ⟨j,by omega,r⟩
    · rintro ⟨j,l,r⟩
      by_cases h : j=k
      · exact .inl (h ▸ r)
      · exact .inr ⟨j,by omega,r⟩

theorem collect_bound {P : Nat → Nat → List (Tile R)} {a : Nat → R}
    (h : ∀ i n,cost (P i n)≤a i - a (i+1)) (n k : Nat) :
    cost (collect P n k) ≤ a 0 - a k := by
  induction k with
  | zero => simp only [collect,cost];grind
  | succ k ih =>
    rw [collect,cost_append]
    have := h k n
    grind

def budget (e : R) : Nat → R
  | 0 => e
  | n+1 => budget e n / 2

theorem positive (ep : 0<e) (n : Nat) : 0 < budget e n := by
  induction n with
  | zero => exact ep
  | succ n ih => rw [budget];grind

theorem price (ep : 0<e) (n : Nat) : 0 < budget e n - budget e (n+1) := by
  have := positive ep n
  rw [budget]
  grind

end Packs

open Packs

theorem Cheap.union {F : Nat → Pt R → Prop} {a : Nat → R}
    (p : ∀ n,0≤a n) (h : ∀ n, Cheap (F n) (a n - a (n+1))) :
    Cheap (fun x => ∃n,F n x) (a 0) := by
  let P := fun n => Classical.choose (h n)
  have k (i : Nat) : (∀ n, cost (P i n) ≤ a i - a (i+1)) ∧
      (∀ n k, n ≤ k → ∀ t ∈ P i n, t ∈ P i k) ∧ (∀ x, F i x → ∃ n, Hit (P i n) x) :=
    Classical.choose_spec (h i)
  refine ⟨fun n => collect P n n,?_,?_,?_⟩
  · intro n
    have := collect_bound (P:=P) (a:=a) (fun i => (k i).1) n n
    have := p n
    grind
  · intro n m l t b
    obtain ⟨i,j,u⟩ := mem.mp b
    exact mem.mpr ⟨i,by omega,(k i).2.1 _ _ l t u⟩
  · rintro x ⟨i,y⟩
    obtain ⟨n,t,j,u⟩ := (k i).2.2 _ y
    exact ⟨i+n+1,t,mem.mpr ⟨i,by omega,(k i).2.1 _ _ (by omega) t j⟩,u⟩

theorem ZeroCost.union {F : Nat → Pt R → Prop}
    (h : ∀ n,ZeroCost (F n)) : ZeroCost (fun x=>∃n,F n x) := by
  intro e ep
  exact Cheap.union (a:=budget e) (fun i => Std.le_of_lt (positive ep i))
    (fun i => h i _ (price ep i))

end Repair
end Erdos188

-- RepairInvoice.lean
/-! Dyadic-free maximal estimate with increasing countable square covers.
A cover need only be increasing by membership, not by multiplicity. -/
namespace Erdos188.Repair.Diff
open Mixed Mixed.Coordinates

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {A E : Pt R → Prop} {x y : Pt R} {s t m δ ε r : R}
variable {b c q : Tile R} {H : List (Tile R)} {L : Nat→List (Tile R)}

def Inc (L : Nat→List (Tile R)) :=
  ∀ n k,n≤k→∀t∈L n,t∈L k

def More (E : Pt R→Prop) (L : Nat→List (Tile R)) :=
  ∀ z,E z→∃n,Hit (L n) z

def BadBox (E : Pt R→Prop) (δ : R) (b : Tile R) :=
  0<b.2 ∧ b.2≤1 ∧ ¬Cheap (fun p=>Box b.1 b.2 p ∧ E p) (δ*b.2^2)

def Big (E : Pt R→Prop) (δ : R) (x : Pt R) :=
  ∃r,BadBox E δ (x,r)

def Loc (b q : Tile R) := Box b.1 (2*b.2) q.1

def Distant (b c : Tile R) := ∀ q,Loc b q→Loc c q→False

def Away (L : Nat→List (Tile R)) (x : Pt R) :=
  ∀ n,∀ q∈L n,¬Box q.1 (2*q.2) x

def Good (E : Pt R→Prop) (L : Nat→List (Tile R)) (δ : R) (b : Tile R) :=
  BadBox E δ b ∧ Away L b.1

def Invoice (E : Pt R→Prop) (δ : R) (H : List (Tile R)) (L : Nat→List (Tile R)) :=
  ∀ b∈H,BadBox E δ b ∧
    ∀ z,Box b.1 b.2 z→E z→∃ n,∃q∈L n,Loc b q ∧ Box q.1 q.2 z

omit [Field R] [LinearOrder R] [IsStrictOrderedRing R] in
theorem inc_aux {α : Type} (g : Nat → α) (u : α → α → Prop)
    (tr : ∀ x y z,u x y→u y z→u x z)
    (refl : ∀x,u x x) (succ : ∀i,u (g i) (g (i+1))) {n m:Nat} (p : n≤m) : u (g n) (g m) := by
  induction p with
  | refl => exact refl _
  | step h ih => exact tr _ _ _ ih (succ _)

theorem tail_charge (inc : Inc L) (cover : More A L) (bad : ¬Cheap A m) :
    Tail fun n=>m<cost (L n) := by
  apply Classical.byContradiction
  intro no
  have pick n : ∃k,n≤k ∧ cost (L k)≤m := by
    apply Classical.byContradiction
    intro np
    exact no ⟨n,fun i l=>Classical.byContradiction (fun v=>np ⟨i,l,by grind⟩)⟩
  let next n := Classical.choose (pick n)
  have ok n : n≤next n ∧ cost (L (next n))≤m := Classical.choose_spec (pick n)
  let f (n:Nat) := Nat.rec (motive:=fun _=>Nat) (next 0) (fun _ a=>next (a+1)) n
  have step n : f n < f (n+1) := (ok (f n+1)).1
  have low n : n≤f n := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => exact Nat.le_trans (Nat.succ_le_succ ih) (step n)
  have small n : cost (L (f n))≤m := by
    cases n with
    | zero => exact (ok 0).2
    | succ n => exact (ok (f n+1)).2
  refine bad ⟨fun n=>L (f n),small,?_,?_⟩
  · intro n k h
    exact inc _ _ (inc_aux f (·≤·) (fun _ _ _=>Nat.le_trans) Nat.le_refl
      (fun i=>Nat.le_of_lt (step i)) h)
  · intro x e
    obtain ⟨n,t,k,b⟩ := cover x e
    exact ⟨n,t,inc _ _ (low n) t k,b⟩

theorem charged {n : Nat} (g : Away L b.1) (k : q ∈ L n)
    (xq : Box q.1 q.2 x) (xb : Box b.1 b.2 x) : Loc b q := by
  have far := g n q k
  have m := xq.join xb.reverse
  have l : q.2<b.2 := by
    apply Classical.byContradiction
    intro no
    exact far (m.enlarge (by grind))
  exact m.reverse.enlarge (by grind)

theorem event (cover : More E L) (valid : ∀b∈H,Good E L δ b) : Invoice E δ H L := by
  intro b h
  refine ⟨(valid b h).1,?_⟩
  intro x a w
  obtain ⟨n,q,k,c⟩ := cover x w
  exact ⟨n,q,k,charged (valid b h).2 k c a,c⟩

theorem split_cost (f : Tile R→Bool) (l : List (Tile R)) :
    cost (l.filter f) + cost (l.filter (fun q=>!(f q)))=cost l := by
  induction l with
  | nil => simp only [List.filter_nil,cost];grind
  | cons x l ih =>
    cases a : f x <;> simp only [List.filter_cons,a,Bool.not_false,Bool.not_true,
       Bool.false_eq_true, ite_false, ite_true,cost] <;> grind

theorem nonneg (L : List (Tile R)) : 0≤cost L := by
  induction L with
  | nil => rw [cost]
  | cons b l ih => rw [cost];have := Erdos188.OrderFacts.rule_sq_nonneg (a:=b.2);grind

theorem charge (inc : Inc L) (bill : Invoice E δ H L) (far : H.Pairwise Distant) :
    Tail fun n => δ*cost H≤cost (L n) := by
  classical
  induction H generalizing L with
  | nil => exact ⟨0,fun n _=>by have := nonneg (L n);rw [cost];grind⟩
  | cons b l ih =>
    let g := fun q=>decide (Loc b q)
    have up (f : Tile R→Bool) : Inc (fun n=>(L n).filter f) := by
      intro n k h q m
      obtain ⟨a,s⟩ := List.mem_filter.mp m
      exact List.mem_filter.mpr ⟨inc _ _ h q a,s⟩
    have x := bill b (List.mem_cons_self)
    have c : More (fun p=>Box b.1 b.2 p∧E p) (fun n=>(L n).filter g) := by
      rintro z ⟨a,t⟩
      obtain ⟨n,q,k,e,r⟩ := x.2 z a t
      exact ⟨n,q,List.mem_filter.mpr ⟨k,decide_eq_true e⟩,r⟩
    have f := List.pairwise_cons.mp far
    have t : Invoice E δ l (fun n=>(L n).filter (fun q=>!(g q))) := by
      intro d m
      have a := bill _ (List.mem_cons_of_mem _ m)
      refine ⟨a.1,?_⟩
      intro z y p
      obtain ⟨n,q,k,e,r⟩ := a.2 z y p
      have j : ¬Loc b q := fun v=>f.1 d m q v e
      exact ⟨n,q,List.mem_filter.mpr ⟨k,by simp [g,j]⟩,e,r⟩
    apply ((tail_charge (up g) c x.1.2.2).both (ih (up _) t f.2)).map
    rintro n ⟨a,v⟩
    have e := split_cost g (L n)
    rw [cost];grind



end Erdos188.Repair.Diff

-- RepairSelect.lean
/-! Choose each remaining bad box with radius at least half the supremum.
The sixfold dilates cover every bad centre; the twofold boxes do not meet. -/
namespace Erdos188.Repair.Diff
open Mixed Mixed.Coordinates

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {A E : Pt R → Prop} {x y : Pt R} {s t m δ ε r : R}
variable {b c q : Tile R} {H : List (Tile R)} {L : Nat→List (Tile R)}

def scale (t:R) (b : Tile R) : Tile R := (b.1,t*b.2)

def New (G : Tile R→Prop) (H : List (Tile R)) (b : Tile R) :=
  G b ∧ ¬Hit (H.map (scale 6)) b.1

def Advance (G : Tile R→Prop) (H S : List (Tile R)) :=
  (S=H ∧ ∀ b,¬New G H b) ∨
  ∃ b,New G H b ∧ (∀ c,New G H c→c.2≤2*b.2) ∧ S=b::H

variable {G : Tile R→Prop} {S : List (Tile R)}

theorem choose_step (complete : Complete R)
    (range : ∀ b,G b→0<b.2 ∧ b.2≤1) (H : List (Tile R)) :
    ∃ S,Advance G H S := by
  by_cases a : ∃ b,New G H b
  · obtain ⟨b,m⟩ := a
    let P := fun x:R=>∃ b,New G H b ∧ x=b.2
    have bound : ∀x,P x→x≤1 := by
      rintro _ ⟨z,n,rfl⟩
      exact (range _ n.1).2
    obtain ⟨r,u,t⟩ := complete P ⟨_,b,m,rfl⟩ ⟨1,bound⟩
    have l : 0<r := Std.lt_of_lt_of_le (range _ m.1).1 (u _ ⟨b,m,rfl⟩)
    obtain ⟨_,⟨y,n,rfl⟩,v⟩ := t (r/2) (by grind)
    exact ⟨y::H,.inr ⟨y,n,fun c g=>Std.le_trans (u _ ⟨c,g,rfl⟩) (by grind),rfl⟩⟩
  · exact ⟨H,.inl ⟨rfl,fun b m=>a ⟨b,m⟩⟩⟩

omit [IsStrictOrderedRing R] in
theorem Advance.contains (a : Advance G H S) (t : Tile R) (u : t∈H) : t∈S := by
  rcases a with ⟨rfl,_⟩|⟨b,_,_,rfl⟩
  · exact u
  · exact List.mem_cons_of_mem _ u

theorem Advance.lengthens (a : Advance G H S) (m : New G H c) (pos : 0<c.2) :
    cost H + (c.2/2)^2 ≤ cost S := by
  rcases a with q|⟨b,_,t,rfl⟩
  · exact False.elim (q.2 c m)
  · rw [cost]
    have hb := t c m
    have g := Erdos188.OrderFacts.rule_mul_nonneg (show 0≤b.2-c.2/2 by grind) (show 0≤b.2+c.2/2 by grind)
    grind

def Prefix (G : Tile R→Prop) (H : List (Tile R)) :=
  (∀ b∈H,G b) ∧ H.Pairwise Distant ∧
  (∀ b∈H,∀ c,New G H c→c.2≤2*b.2)

omit [IsStrictOrderedRing R] in
theorem Advance.back (a : Advance G H S) (g : New G S b) : New G H b := by
  refine ⟨g.1,?_⟩
  rintro ⟨t,i,j⟩
  obtain ⟨x,n,rfl⟩ := List.mem_map.mp i
  exact g.2 ⟨_,List.mem_map.mpr ⟨x,a.contains _ n,rfl⟩,j⟩

theorem Advance.stepPrefix (a : Advance G H S) (m : Prefix G H) : Prefix G S := by
  have sub := fun b (v : New G S b)=>a.back v
  rcases a with ⟨rfl,_⟩|⟨b,u,w,rfl⟩
  · exact m
  · refine ⟨?_,List.pairwise_cons.mpr ⟨?_,m.2.1⟩,?_⟩
    · intro c s
      rcases List.mem_cons.mp s with rfl|t
      · exact u.1
      · exact m.1 _ t
    · intro c i q f g
      have l := m.2.2 c i b u
      have d := g.join f.reverse
      exact u.2 ⟨_,List.mem_map.mpr ⟨c,i,rfl⟩,d.enlarge (by dsimp [scale];grind)⟩
    · intro c i z q
      rcases List.mem_cons.mp i with rfl|t
      · exact w z (sub _ q)
      · exact m.2.2 _ t z (sub _ q)

theorem advancing (complete : Complete R) (range : ∀ b,G b→0<b.2 ∧ b.2≤1) :
    ∃ H:Nat→List (Tile R),Inc H ∧ (∀n,Prefix G (H n)) ∧ ∀n,Advance G (H n) (H (n+1)) := by
  let g H := Classical.choose (choose_step complete range H)
  let U (n : Nat) := Nat.rec (motive:=fun _=>List (Tile R)) [] (fun _ l=>g l) n
  have step n : Advance G (U n) (U (n+1)) := Classical.choose_spec (choose_step complete range (U n))
  refine ⟨U,?_,?_,step⟩
  · intro n k r
    exact inc_aux U (fun a b=>∀ t∈a,t∈b)
      (fun _ _ _ h g t x=>g t (h t x)) (fun _ _ h=>h) (fun i=>(step i).contains) r
  · intro n
    induction n with
    | zero => change Prefix G [];simp [Prefix]
    | succ n ih => exact (step n).stepPrefix ih

theorem escaping (complete : Complete R) {H : Nat→List (Tile R)}
    (step : ∀n,Advance G (H n) (H (n+1))) (cap : ∀n,cost (H n)≤m) (good : G b)
    (pos : 0<b.2) : ∃n,Hit ((H n).map (scale 6)) b.1 := by
  apply Classical.byContradiction
  intro no
  let x := (b.2/2)^2
  have l : 0<x := Erdos188.OrderFacts.rule_sq_pos (show b.2/2≠0 by grind)
  have lower (n:Nat) : (n:R)*x≤cost (H n) := by
    induction n with
    | zero => rw [Erdos188.OrderFacts.rule_natCast_zero];have := nonneg (H 0);grind
    | succ n ih =>
      have v := (step n).lengthens (c:=b) ⟨good,fun z=>no ⟨n,z⟩⟩ pos
      rw [Erdos188.OrderFacts.rule_natCast_succ]
      dsimp [x] at *;grind
  obtain ⟨n,t⟩ := arch complete (m*x⁻¹)
  have a := Erdos188.OrderFacts.rule_mul_lt_mul_of_pos_right t l
  have e := Erdos188.OrderFacts.rule_inv_mul_cancel (show x≠0 from Ne.symm (Std.ne_of_lt l))
  have c := Std.le_trans (lower n) (cap n)
  rw [Erdos188.OrderFacts.rule_mul_assoc,e,Erdos188.OrderFacts.rule_mul_one] at a
  exact Std.not_lt_of_ge c a



end Erdos188.Repair.Diff

-- RepairDensity.lean
/-! Density-one differentiation for arbitrary outer approximable sets. -/
namespace Erdos188.Repair.Diff
open Mixed Mixed.Coordinates

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {A E : Pt R → Prop} {x y : Pt R} {s t m δ ε r : R}
variable {b c q : Tile R} {H : List (Tile R)} {L : Nat→List (Tile R)}

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem scale_cost (s : R) (l : List (Tile R)) :
    cost (l.map (scale s))=s^2*cost l := by
  induction l with
  | nil => simp only [List.map_nil,cost];grind
  | cons x l ih =>
    rw [List.map_cons,cost,cost,ih]
    dsimp [scale];grind

def Swept (L : Nat→List (Tile R)) (s : R) (x : Pt R) :=
  ∃ n, Hit ((L n).map (scale s)) x

theorem sweep (s : R) (u : Inc L) (v : ∀ n,cost (L n) ≤ m) :
    Cheap (Swept L s) (s^2*m) := by
  refine ⟨fun n=>(L n).map (scale s),?_,?_,fun _ h=>h⟩
  · intro n
    rw [scale_cost]
    have g := Erdos188.OrderFacts.rule_mul_nonneg (Erdos188.OrderFacts.rule_sq_nonneg (a:=s))
      (show 0≤m-cost (L n) by have := v n;grind)
    grind
  · intro i j a t w
    obtain ⟨b,h,rfl⟩ := List.mem_map.mp w
    exact List.mem_map.mpr ⟨b,u _ _ a b h,rfl⟩

/-- Elementary weak maximal inequality in terms of countable increasing
square covers. The factor 4 covers the twice-enlarged input tiles; away from
them disjoint local invoices pay for the sixfold output boxes. -/
theorem maximal_estimate (complete : Complete R) (dp : 0<δ) (c : Cheap E (δ*m)) :
    Cheap (Big E δ) ((4*δ+36)*m) := by
  obtain ⟨L,k,u,t⟩ := c
  obtain ⟨H,h,v,w⟩ := advancing (G:=Good E L δ) complete
    (fun _ a=>⟨a.1.1,a.1.2.1⟩)
  have cap n : cost (H n)≤m := by
    obtain ⟨r,j⟩ := (charge (L:=L) u (event t (v n).1) (v n).2.1).pick
    have d := Std.le_trans j (k r)
    apply Classical.byContradiction
    intro no
    exact Std.not_lt_of_ge d
      (Erdos188.OrderFacts.rule_mul_lt_mul_of_pos_left (show m<cost (H n) by grind) dp)
  have b := (sweep (L:=L) 2 u k).join (sweep 6 h cap)
  apply b.less _ (by grind)
  rintro x ⟨r,g⟩
  by_cases z : Swept L 2 x
  · exact .inl z
  have far : Away L x := by
    intro n q l m
    exact z ⟨n,_,List.mem_map.mpr ⟨q,l,rfl⟩,m⟩
  exact .inr (escaping (b:=(x,r)) complete w cap ⟨g,far⟩ g.1)

def Defect (A : Pt R→Prop) (δ : R) (x : Pt R) :=
  A x ∧ ¬∃ d : R, 0 < d ∧ ∀ r : R, 0 < r → r < d → Cheap (fun z=>Box x r z ∧ ¬A z) (δ*r^2)

def Outer (A : Pt R→Prop) :=
  ∀ ε:R,0<ε→∃ U,BoxOpen U ∧ (∀ z,A z→U z) ∧ Cheap (fun z=>U z ∧ ¬A z) ε

theorem defect_small (complete : Complete R) (outer : Outer A) (dp : 0<δ) :
    ZeroCost (Defect A δ) := by
  intro ε ep
  obtain ⟨m,mp,eq⟩ := divide_small ep (show 0<4*δ+36 by grind)
  obtain ⟨U,op,sub,c⟩ := outer _ (Erdos188.OrderFacts.rule_mul_pos dp mp)
  apply (maximal_estimate complete dp c).less _ (by rw [eq])
  rintro x ⟨a,h⟩
  obtain ⟨r,rp,u⟩ := op x (sub _ a)
  obtain ⟨d,t,l,k⟩ := cutoff rp (show (0:R)<1 by grind)
  apply Classical.byContradiction
  intro no
  apply h
  refine ⟨d,t,?_⟩
  intro s sp lt
  have b : Cheap (fun z=>Box x s z ∧ U z ∧ ¬A z) (δ*s^2) :=
    Classical.byContradiction (fun v=>no ⟨s,sp,Std.le_trans (Std.le_of_lt lt) k,v⟩)
  exact b.less (fun z f=>⟨f.1,u _ (f.1.enlarge (Std.le_trans (Std.le_of_lt lt) l)),f.2⟩)
    (Std.le_refl _)

theorem outer_core (complete : Complete R)
    (outer : ∀ ε:R,0<ε→∃ U,BoxOpen U ∧ (∀ z,A z→U z) ∧ Cheap (fun z=>U z ∧ ¬A z) ε) :
    ∃D,DensityCore A D := by
  let d := basicScale complete
  have zero := ZeroCost.union (F:=fun n=>Defect A (d.val n))
    (fun n=>defect_small (A:=A) complete outer (d.pos n))
  refine ⟨fun z=>A z ∧ Thin (fun p=>¬A p) z,fun _ m=>m.2,?_⟩
  intro ε ep
  apply (zero _ ep).less _ (Std.le_refl _)
  rintro z ⟨a,fail⟩
  apply Classical.byContradiction
  intro no
  apply fail
  refine ⟨a,?_⟩
  intro t tp
  obtain ⟨n,k⟩ := (d.null.below _ tp).pick
  have u : ∃ r,0<r ∧ ∀ s,0<s→s<r→Cheap (fun x=>Box z s x ∧ ¬A x) (d.val n*s^2) :=
    Classical.byContradiction (fun v=>no ⟨n,a,v⟩)
  obtain ⟨r,rp,g⟩ := u
  refine ⟨r,rp,?_⟩
  intro s p l
  have v := Erdos188.OrderFacts.rule_mul_nonneg (show 0≤t-d.val n by grind) (Erdos188.OrderFacts.rule_sq_nonneg (a:=s))
  exact (g _ p l).less (fun _ y=>y) (by grind)




end Erdos188.Repair.Diff

-- P188Baire.lean
namespace Erdos188.Baire
open Mixed Mixed.Coordinates Mixed.Secants

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {C O A G : Pt R → Prop} {F : Nat → Pt R → Prop} {U V : State R → Prop}
variable {z y w a v : Pt R} {n j : Nat}

/-- Openness in the ordinary product topology, using strict boxes. -/
def Open (O : Pt R → Prop) :=
  ∀ z, O z → ∃ r : R, 0<r ∧ ∀ y : Pt R, Within r z.1 y.1 → Within r z.2 y.2 → O y

def DenseOpen (G : Pt R → Prop) := Open G ∧ ∀z, accessible G z

/-- The indicator of A agrees with that of an open set off a countable union
of closed nowhere-dense sets. No regularity on exceptional points is assumed. -/
def HasBaireProperty (A : Pt R → Prop) :=
  ∃ (O : Pt R → Prop) (G : Nat → Pt R → Prop), Open O ∧
    (∀ n, DenseOpen (G n)) ∧ ∀ z,(∀ n,G n z) → (A z ↔ O z)

def Residual (A O : Pt R → Prop) (G : Nat → Pt R → Prop) :=
  Open O ∧ (∀ n, DenseOpen (G n)) ∧ ∀ z,(∀ n,G n z) → (A z ↔ O z)

theorem Open.translate (o : Open O) (z : Pt R) :
    StateOpen (fun p => O (plus z p.1)) := by
  intro p m s l
  obtain ⟨r,t,u⟩ := o _ m
  have x := (Lim.const z.1).add l.x
  have y := (Lim.const z.2).add l.y
  apply (((x.above (z.1+p.1.1-r) (by grind)).both (x.below (z.1+p.1.1+r) (by grind))).both
    ((y.above (z.2+p.1.2-r) (by grind)).both (y.below (z.2+p.1.2+r) (by grind)))).map
  exact fun _ h => u _ h.1 h.2

def Hits (G : Pt R → Prop) (Z : Nat → Pt R) (n : Nat) (x : State R) :=
  ∀ j<n,G (plus (Z j) x.1)

theorem hits_open (o : Open G) (Z : Nat → Pt R) (n : Nat) : StateOpen (Hits G Z n) := by
  intro p h s l
  exact tail_all (P:=fun j i => G (plus (Z j) (s i).1)) n (fun j t => o.translate _ p (h j t) s l)

theorem hits_dense (complete : Complete R) (g : DenseOpen G) (Z : Nat → Pt R) (n : Nat)
    (o : StateOpen U) (ann : ∃ x,U x) : ∃ x,U x ∧ Hits G Z n x := by
  induction n with
  | zero =>
    obtain ⟨x,m⟩ := ann
    exact ⟨x,m,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    obtain ⟨x,m,h⟩ := ih
    obtain ⟨r,s,t⟩ := (intersect_open o (hits_open g.1 Z n)).ball complete (p:=x) ⟨m,h⟩
    obtain ⟨y,my,l₁,l₂,r₁,r₂⟩ := g.2 (plus (Z n) x.1) r s
    let w : State R := (minus y (Z n),x.2)
    have near : Close r x w := by
      dsimp [w,Close,Within,plus,minus] at l₁ l₂ r₁ r₂ ⊢;grind
    obtain ⟨p,q⟩ := t _ near
    refine ⟨w,p,?_⟩
    intro j u
    by_cases b : j=n
    · subst j
      have e : plus (Z n) w.1=y := by apply Prod.ext <;> dsimp [plus,w,minus] <;> grind
      exact e.symm ▸ my
    exact q j (by omega)

/-- One translation works for all finitely many sites and every one
of the dense open tests, inside any specified nonempty open patch. -/
theorem common (complete : Complete R) (g : ∀ i, DenseOpen (F i)) (Z : Nat → Pt R) (n : Nat)
    (o : StateOpen U) (ann : ∃ x,U x) : ∃ x,U x ∧ ∀ i,Hits (F i) Z n x := by
  apply Classical.byContradiction
  intro no
  let S := fun _ : State R => True
  obtain ⟨x,m⟩ := ann
  let u : Patch S := ⟨U,o,x,trivial,m⟩
  let K := fun i y => ¬Hits (F i) Z n y
  have op : ∀i,ClosedSet (K i) := by
    intro i s p l ms a
    obtain ⟨r,v⟩ := (hits_open (g i).1 Z n p a s l).pick
    exact ms r v
  have cover : ∀y,S y → u.dom y → ∃ i,K i y := by
    intro y _ t
    apply Classical.byContradiction
    intro k
    exact no ⟨y,t,fun i => Classical.byContradiction (fun v => k ⟨i,v⟩)⟩
  have cl : ClosedIn S S := fun _ _ _ _ _ => trivial
  obtain ⟨i,v,_,b⟩ := patch_baire complete cl u (fun _ _ => trivial) K op cover
  obtain ⟨p,h,k⟩ := hits_dense complete (g i) Z n v.op ⟨v.center,v.inc⟩
  exact b p trivial h k

def Independent (A : Pt R → Prop) :=
  ∀ x y : Pt R, A x → A y → sqd x y ≠ 1

def Covers (A : Pt R → Prop) :=
  ∀ a v : Pt R,norm2 v=1 → ∃ j<8,A (window a v j)

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem add_zero (z : Pt R) : plus z (0,0)=z := by
  apply Prod.ext <;> dsimp [plus] <;> grind

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem add_window (a v t : Pt R) (j : Nat) :
    window (plus a t) v j=plus (window a v j) t := by
  apply Prod.ext <;> dsimp [plus,window] <;> grind

theorem inside (m : O z) : accessible O z := by
  intro r e
  exact ⟨z,m,by grind⟩

theorem closure_closed (O : Pt R → Prop) : PointClosed (accessible O) := by
  intro f p l m c r t
  have u : 0<r/2 := by grind
  obtain ⟨n,⟨a,b⟩,d,e⟩ := (((l.above (p.1-r/2) (by grind)).both
    (l.below (p.1+r/2) (by grind))).both ((m.above (p.2-r/2) (by grind)).both
    (m.below (p.2+r/2) (by grind)))).pick
  obtain ⟨z,g,j,k,s,w⟩ := c n _ u
  exact ⟨z,g,by grind⟩

/-- A single translate of the pair is used; shifting one endpoint
alone would not preserve its distance to the other. -/
theorem Residual.independent (h : Residual A O F) (complete : Complete R)
    (ind : Independent A) : Independent O := by
  intro x y a b d
  let Z := fun j : Nat => if j=0 then x else y
  have op := intersect_open (h.1.translate x) (h.1.translate y)
  let zero : State R := ((0,0),(0,0))
  obtain ⟨p,⟨u,v⟩,q⟩ := common complete h.2.1 Z 2 op
    ⟨zero,show O (plus x (0,0)) from (add_zero x).symm ▸ a,
      show O (plus y (0,0)) from (add_zero y).symm ▸ b⟩
  have hx : A (plus x p.1) := (h.2.2 _ (fun n => q n 0 (by decide))).mpr u
  have hy : A (plus y p.1) := (h.2.2 _ (fun n => q n 1 (by decide))).mpr v
  exact ind _ _ hx hy (by dsimp [sqd,plus] at d ⊢; grind)

theorem closure_excludes (o : Open O) (ind : Independent O)
    (m : accessible O y) (b : O z) : sqd y z≠1 := by
  intro d
  obtain ⟨r,t,u⟩ := o _ b
  obtain ⟨w,mw,j,k,l,s⟩ := m r t
  let a := plus z (minus w y)
  have a₁ : Within r z.1 a.1 := by dsimp [a,Within,plus,minus];grind
  have a₂ : Within r z.2 a.2 := by dsimp [a,Within,plus,minus];grind
  exact ind w a mw (u a a₁ a₂) (by dsimp [sqd,a,plus,minus] at d ⊢; grind)

/-- If all eight original slots avoid the closure, this remains so on
an open patch of translations. One common displacement realizes all
eight colors on the residual agreement set. -/
theorem Residual.cover (h : Residual A O F) (complete : Complete R) (cover : Covers A) :
    Covers (accessible O) := by
  intro a v t
  apply Classical.byContradiction
  intro bad
  let Z := fun j => window a v j
  let U := fun p : State R => ∀ j<8,¬accessible O (plus (Z j) p.1)
  have o : StateOpen U := by
    intro p m s l
    apply tail_all (P:=fun j i => ¬accessible O (plus (Z j) (s i).1)) 8
    intro j e
    have c : ClosedSet (fun x => accessible O (plus (Z j) x.1)) := by
      exact fun _ _ r d => closure_closed O _ _ ((Lim.const (Z j).1).add r.x)
        ((Lim.const (Z j).2).add r.y) d
    exact complement_open c p (m j e) s l
  have z : U ((0,0),(0,0)) := by
    intro j e
    change ¬accessible O (plus (Z j) (0,0))
    rw [add_zero]
    exact fun r => bad ⟨j,e,r⟩
  obtain ⟨p,m,g⟩ := common complete h.2.1 Z 8 o ⟨_,z⟩
  obtain ⟨j,e,vj⟩ := cover (plus a p.1) v t
  rw [add_window] at vj
  exact m j e (inside ((h.2.2 _ (fun n => g n j e)).mp vj))

theorem Residual.envelope (h : Residual A O F) (complete : Complete R)
    (ind : Independent A) (cover : Covers A) : UnitEnvelope (accessible O) O :=
  ⟨fun _ a => a,fun _ _ => closure_excludes h.1 (h.independent complete ind),h.cover complete cover⟩

theorem no_baire (complete : Complete R) (h : HasBaireProperty A)
    (ind : Independent A) (cover : Covers A) : False := by
  obtain ⟨O,F,t⟩ := h
  exact Perfect.no_envelope complete (closure_closed O)
    (Residual.envelope t complete ind cover) (fun _ m => inside m)

theorem blue_eight (complete : Complete R) (h : HasBaireProperty A)
    (ind : Independent A) :
    ∃ a v : Pt R, norm2 v=1 ∧ ∀ j<8,¬A (window a v j) := by
  apply Classical.byContradiction
  intro no
  apply no_baire complete h ind
  intro a v t
  exact Classical.byContradiction (fun bad => no ⟨a,v,t,fun j e r => bad ⟨j,e,r⟩⟩)



theorem open_univ : Open (fun _ : Pt R => True) :=
  fun _ _ => ⟨1,by grind,fun _ _ _ => trivial⟩

theorem dense_univ : DenseOpen (fun _ : Pt R => True) :=
  ⟨open_univ, fun _ => inside trivial⟩

theorem Open.baire (o : Open A) : HasBaireProperty A :=
  ⟨A,fun _ _ => True,o,fun _ => dense_univ,fun _ _ => Iff.rfl⟩

omit [IsStrictOrderedRing R] in
theorem Open.union (a : Open A) (o : Open O) : Open (fun z => A z ∨ O z) := by
  intro p m
  rcases m with e|e
  · obtain ⟨r,h,g⟩ := a _ e
    exact ⟨r,h,fun y t w => .inl (g _ t w)⟩
  · obtain ⟨r,h,g⟩ := o _ e
    exact ⟨r,h,fun y t w => .inr (g _ t w)⟩

theorem Open.inter (a : Open A) (o : Open O) : Open (fun z => A z ∧ O z) := by
  intro p m
  obtain ⟨r,h,g⟩ := a _ m.1
  obtain ⟨s,e,f⟩ := o _ m.2
  rcases (show r≤s ∨ s≤r from Std.le_total) with u|u
  · exact ⟨r,h,fun y t w => ⟨g _ t w, f _ (t.widen u) (w.widen u)⟩⟩
  · exact ⟨s,e,fun y t w => ⟨g _ (t.widen u) (w.widen u),f _ t w⟩⟩

theorem rect_open (z : Pt R) (r : R) :
    Open (fun x : Pt R => Within r z.1 x.1 ∧ Within r z.2 x.2) := by
  intro y h
  have one (a b : R) (d : Within r a b) :
      ∃ s : R,0<s ∧ ∀t,Within s b t → Within r a t := by
    by_cases q : b≤a
    · refine ⟨b-a+r,by unfold Within at d;grind,?_⟩
      intro t h; unfold Within at h ⊢;grind
    · refine ⟨a+r-b,by unfold Within at d;grind,?_⟩
      intro t h; unfold Within at h ⊢;grind
  obtain ⟨s,t,u⟩ := one _ _ h.1
  obtain ⟨v,w,k⟩ := one _ _ h.2
  rcases (show s≤v ∨ v≤s from Std.le_total) with m|m
  · exact ⟨s,t,fun _ a b => ⟨u _ a,k _ (b.widen m)⟩⟩
  · exact ⟨v,w,fun _ a b => ⟨u _ (a.widen m),k _ b⟩⟩

theorem DenseOpen.inter (a : DenseOpen A) (o : DenseOpen O) :
    DenseOpen (fun z => A z ∧ O z) := by
  refine ⟨a.1.inter o.1,?_⟩
  intro z r t
  obtain ⟨p,b,l,k,u,v⟩ := a.2 z r t
  have n := a.1.inter (rect_open z r)
  obtain ⟨s,g,m⟩ := n p ⟨b,⟨l,k⟩,u,v⟩
  obtain ⟨q,c,L,K,U,V⟩ := o.2 p s g
  obtain ⟨e,⟨i,j⟩,w⟩ := m q ⟨L,K⟩ ⟨U,V⟩
  exact ⟨q,⟨e,c⟩,i,j,w⟩

theorem Open.exterior (O : Pt R → Prop) : Open (fun z => ¬accessible O z) := by
  intro p h
  have gap : ∃ r : R, 0<r ∧ ∀ y : Pt R, Within r p.1 y.1 → Within r p.2 y.2 → ¬O y := by
    apply Classical.byContradiction
    intro bad
    apply h
    intro r t
    apply Classical.byContradiction
    intro no
    exact bad ⟨r,t,fun y l m b => no ⟨y,b,l.1,l.2,m⟩⟩
  obtain ⟨r,t,u⟩ := gap
  refine ⟨r/2,by grind,?_⟩
  intro q a b c
  obtain ⟨y,m,d,e,f,g⟩ := c (r/2) (by grind)
  exact u y (by unfold Within at a ⊢;grind) (by unfold Within at b ⊢;grind) m

theorem regular (o : Open O) : DenseOpen (fun z => O z ∨ ¬accessible O z) := by
  refine ⟨o.union (Open.exterior O),?_⟩
  intro z
  by_cases h : accessible O z
  · intro r t
    obtain ⟨y,m,n⟩ := h r t
    exact ⟨y,.inl m,n⟩
  · exact inside (.inr h)

theorem HasBaireProperty.compl (h : HasBaireProperty A) :
    HasBaireProperty (fun z => ¬A z) := by
  obtain ⟨O,F,o,g,u⟩ := h
  refine ⟨_,fun n z => F n z ∧ (O z ∨ ¬accessible O z),Open.exterior O,
    fun n => (g n).inter (regular o),?_⟩
  intro z m
  have t := u z (fun n => (m n).1)
  exact ⟨fun no => ((m 0).2).resolve_left (fun c => no (t.mpr c)),
         fun v a => v (inside (t.mp a))⟩

theorem truncated (g : ∀ i,DenseOpen (F i)) (m : Nat) :
    DenseOpen (fun z => ∀i<m,F i z) := by
  induction m with
  | zero =>
    have e : (fun z => ∀i<0,F i z) = (fun _ => True) := by
      funext _;exact propext ⟨fun _ => trivial,fun _ _ h => (Nat.not_lt_zero _ h).elim⟩
    rw [e];exact dense_univ
  | succ n ih =>
    have e : (fun z => ∀i<n+1,F i z) = (fun z => (∀i<n,F i z) ∧ F n z) := by
      funext z;apply propext
      constructor
      · exact fun h => ⟨fun i e => h _ (by omega),h n (by omega)⟩
      · intro h i t
        by_cases q : i=n
        · exact q.symm ▸ h.2
        · exact h.1 i (by omega)
    rw [e]
    exact ih.inter (g n)

theorem HasBaireProperty.countable (b : ∀ i, HasBaireProperty (F i)) :
    HasBaireProperty (fun y => ∃i,F i y) := by
  let O := fun i => Classical.choose (b i)
  let G := fun i => Classical.choose (Classical.choose_spec (b i))
  have h (i) : Residual (F i) (O i) (G i) := Classical.choose_spec (Classical.choose_spec (b i))
  let H := fun n z => ∀i<n,∀j<n,G i j z
  refine ⟨fun y => ∃i,O i y,H,?_,?_,?_⟩
  · rintro p ⟨i,m⟩
    obtain ⟨r,t,u⟩ := (h i).1 p m
    exact ⟨r,t,fun q l s => ⟨i,u q l s⟩⟩
  · exact fun n => truncated (F:=fun i z => ∀j<n,G i j z) (fun i => truncated (h i).2.1 n) n
  · intro y m
    have k (i) : F i y ↔ O i y :=
      (h i).2.2 y (fun j => m (i+j+1) i (by omega) j (by omega))
    exact ⟨fun ⟨i,v⟩ => ⟨i,(k i).mp v⟩, fun ⟨i,v⟩ => ⟨i,(k i).mpr v⟩⟩

/-- Borel generation, by open sets, complementation, and countable union. -/
inductive Borel : (Pt R → Prop) → Prop
  | basic {A : Pt R → Prop} : Open A → Borel A
  | neg {A : Pt R → Prop} : Borel A → Borel (fun z => ¬A z)
  | union {F : Nat → Pt R → Prop} : (∀ i, Borel (F i)) → Borel (fun z => ∃i,F i z)

theorem Borel.baire (b : Borel A) : HasBaireProperty A := by
  induction b with
  | basic h => exact h.baire
  | neg _ ih => exact ih.compl
  | union _ ih => exact HasBaireProperty.countable ih

theorem borel_blue_eight (complete : Complete R) (h : Borel A) (ind : Independent A) :
    ∃ a v : Pt R, norm2 v=1 ∧ ∀ j<8,¬A (window a v j) :=
  blue_eight complete h.baire ind


end Erdos188.Baire

-- P188Regular.lean
/-! The open approximation property for the Borel sigma algebra,
proved from countable subadditivity and elementary finite square packing.
The local property uses a pair of open supersets of a predicate and
its complement, with cheap overlap on a specified bounded open box. -/
namespace Erdos188.Repair
open Mixed Mixed.Coordinates Packing Packs

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {A U V D : Pt R → Prop} {F : Nat → Pt R → Prop}
  {r ε : R} {p x : Pt R}

def OpenApprox (A : Pt R → Prop) :=
  ∀ ε : R,0<ε → ∃ U,BoxOpen U ∧ (∀ z,A z→U z) ∧ Cheap (fun z=>U z ∧ ¬A z) ε

namespace Approx

def Valid (A U V : Pt R → Prop) (r ε : R) :=
  BoxOpen U ∧ BoxOpen V ∧ (∀ x,A x → U x) ∧ (∀ x,¬A x → V x) ∧
    Cheap (fun x => Region r x ∧ U x ∧ V x) ε

def Local (A : Pt R → Prop) :=
  ∀ r ε : R, 0<r → 0<ε → ∃ U V,Valid A U V r ε

omit [IsStrictOrderedRing R] in
theorem opened (op : Baire.Open A) : BoxOpen A := by
  intro x m
  obtain ⟨r,p,q⟩ := op x m
  exact ⟨r,p,fun y h => q y h.1 h.2⟩

omit [IsStrictOrderedRing R] in
theorem union_open (op : ∀ n,BoxOpen (F n)) : BoxOpen (fun z => ∃n,F n z) := by
  rintro z ⟨n,m⟩
  obtain ⟨r,p,q⟩ := op n z m
  exact ⟨r,p,fun y h => ⟨n,q y h⟩⟩

theorem inter_finite (op : ∀ n,BoxOpen (F n)) (n : Nat) : BoxOpen (fun z => ∀i<n,F i z) := by
  induction n with
  | zero =>
    exact fun _ _ => ⟨1,by grind,fun _ _ _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    have eq : (fun z => ∀i<n+1,F i z)=(fun z => (∀i<n,F i z) ∧ F n z) := by
      funext z;apply propext;constructor
      · exact fun g => ⟨fun i h => g i (by omega),g n (by omega)⟩
      · intro g i h
        by_cases q : i=n
        · exact q.symm ▸ g.2
        exact g.1 i (by omega)
    rw [eq]
    exact open_inter ih (op n)

theorem basic (complete : Complete R) (op : BoxOpen A) : Local A := by
  intro r e rp ep
  obtain ⟨v,_,o,c,h⟩ := trim complete (F:=fun _ => A) (fun _ => op) rp ep
  refine ⟨A,v,op,o,fun _ m => m,?_,?_⟩
  · intro x n
    exact Classical.byContradiction (fun z => n (c _ z).choose_spec.2)
  · exact h.less (fun p g => ⟨g.1,⟨0,g.2.1⟩,g.2.2⟩) (Std.le_refl _)

omit [IsStrictOrderedRing R] in
theorem Local.complement (h : Local A) : Local (fun x => ¬A x) := by
  intro r e rp ep
  obtain ⟨U,V,u,v,b,c,t⟩ := h r e rp ep
  exact ⟨V,U,v,u,c,fun x m => b x (Classical.byContradiction m),
    t.less (fun p h => ⟨h.1,h.2.2,h.2.1⟩) (Std.le_refl _)⟩

theorem Local.countable (complete : Complete R) (h : ∀ n,Local (F n)) :
    Local (fun x => ∃i,F i x) := by
  intro r e rp ep
  let a := Packs.budget (e/2)
  have p : 0<e/2 := by grind
  have get (i : Nat) := h i r _ rp (price p i)
  let U := fun i => Classical.choose (get i)
  let V := fun i => Classical.choose (Classical.choose_spec (get i))
  have m (i) : Valid (F i) (U i) (V i) r (a i-a (i+1)) :=
    Classical.choose_spec (Classical.choose_spec (get i))
  have op : ∀i,BoxOpen (U i) := fun i => (m i).1
  obtain ⟨B,n,_,cut,gap⟩ := trim complete op rp p
  let E := fun i z => Region r z ∧ U i z ∧ V i z
  have q : Cheap (fun z => ∃i,E i z) (e/2) :=
    Cheap.union (F:=E) (a:=a) (fun n => Std.le_of_lt (positive p n)) (fun n => (m n).2.2.2.2)
  refine ⟨_,_,union_open op,inter_finite (F:=V) (fun i => (m i).2.1) n,?_,?_,?_⟩
  · exact fun x ⟨i,t⟩ => ⟨i,(m i).2.2.1 x t⟩
  · exact fun x no i _ => (m i).2.2.2.1 x (fun b => no ⟨i,b⟩)
  · apply (gap.join q).less _ (by grind)
    rintro z ⟨reg,act,off⟩
    by_cases b : B z
    · exact .inl ⟨reg,act,b⟩
    obtain ⟨i,hi,u⟩ := cut _ b
    exact .inr ⟨i,reg,u,off i hi⟩

theorem borel_local (complete : Complete R) (b : Baire.Borel A) : Local A := by
  induction b with
  | basic o => exact basic complete (opened o)
  | neg _ ih => exact ih.complement
  | union _ ih => exact Local.countable complete ih

def shell (n : Nat) : R := (n:R)+1

theorem shell_pos (n : Nat) : 0<shell (R:=R) n := by
  have e : 0≤(n:R) := Erdos188.OrderFacts.rule_natCast_nonneg
  unfold shell;grind

theorem shell_all (complete : Complete R) (x : Pt R) :
    ∃ n,Region (shell n) x := by
  obtain ⟨a,u⟩ := arch complete x.1
  obtain ⟨b,v⟩ := arch complete x.2
  obtain ⟨c,w⟩ := arch complete (-x.1)
  obtain ⟨d,h⟩ := arch complete (-x.2)
  let n := a+b+c+d
  have e := Erdos188.OrderFacts.rule_natCast_le_natCast_of_le (R:=R) _ _ (show a≤n by unfold n;omega)
  have f := Erdos188.OrderFacts.rule_natCast_le_natCast_of_le (R:=R) _ _ (show b≤n by unfold n;omega)
  have i := Erdos188.OrderFacts.rule_natCast_le_natCast_of_le (R:=R) _ _ (show c≤n by unfold n;omega)
  have j := Erdos188.OrderFacts.rule_natCast_le_natCast_of_le (R:=R) _ _ (show d≤n by unfold n;omega)
  exact ⟨n,by dsimp [Region,Box,Within,shell];grind⟩

theorem Local.global (complete : Complete R) (h : Local A) : OpenApprox A := by
  intro e ep
  let a := Packs.budget e
  have get (i : Nat) := h (shell i) _ (shell_pos i) (price ep i)
  let U := fun i => Classical.choose (get i)
  let V := fun i => Classical.choose (Classical.choose_spec (get i))
  have m (i) : Valid A (U i) (V i) (shell i) (a i-a (i+1)) :=
    Classical.choose_spec (Classical.choose_spec (get i))
  let W := fun i z => Region (shell i) z ∧ U i z
  let E := fun i z => Region (shell i) z ∧ U i z ∧ V i z
  have g : ∀i,BoxOpen (W i) := by
    intro i
    exact open_inter (fun _ k => box_refine k) (m i).1
  have q : Cheap (fun z => ∃i,E i z) e :=
    Cheap.union (F:=E) (a:=a) (fun n => Std.le_of_lt (positive ep n)) (fun n => (m n).2.2.2.2)
  refine ⟨_,union_open g,?_,?_⟩
  · intro x t
    obtain ⟨i,u⟩ := shell_all complete x
    exact ⟨i,u,(m i).2.2.1 _ t⟩
  · apply q.less _ (Std.le_refl _)
    rintro z ⟨⟨i,k,l⟩,t⟩
    exact ⟨i,k,l,(m i).2.2.2.1 _ t⟩

end Approx

theorem borel_open_approx (complete : Complete R) (b : Baire.Borel A) : OpenApprox A :=
  Approx.Local.global complete (Approx.borel_local complete b)

theorem no_open_approx_ae (complete : Complete R) (op : OpenApprox A) (h : DirectionAE A) :
    False := by
  obtain ⟨D,d⟩ := Diff.outer_core complete op
  exact no_dense_ae complete h d

theorem no_borel_ae (complete : Complete R) (b : Baire.Borel A) (h : DirectionAE A) : False :=
  no_open_approx_ae complete (borel_open_approx complete b) h

/-- Remaining target for unrestricted colorings. The output is only
an almost-everywhere statement on a dense family of directions. -/
def BorelTransfer (R : Type) [Field R] [LinearOrder R] :=
  ∀ B : Pt R → Prop, Prelim.BadColor B →
    ∃ A : Pt R → Prop, Baire.Borel A ∧ DirectionAE A

theorem no_frozen_of_borel {X : Type} (H : Prelim.Chart X R) (complete : Complete R)
    (transfer : BorelTransfer R) : ¬Prelim.FrozenAtEight H := by
  intro f
  obtain ⟨B,h⟩ := Prelim.chart_of_frozen H f
  obtain ⟨A,b,k⟩ := transfer B h
  exact no_borel_ae complete b k





end Erdos188.Repair
