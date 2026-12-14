import Conjectures.Cuts.Refute2dd41a34ed2b63d053bc4aa9.Erdos188Geo08

/-!
The actual tetrahedron and its iterated barycentric subdivision.
The estimate takes place over any ordered field. The Archimedean
property is required only to choose a sufficiently large iteration.
-/
namespace Erdos188
namespace Shrink

open Chain Carrier Bridge Incidence Charge GridGeometry Grouping Lift Slope
open Fixed (Inside)

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]


variable {t s : List (P3 R)} {i : Fin 4} {b D : R}

def Width (D : R) (s : List (P3 R)) : Prop :=
  ∀ i : Fin 4, ∀ p ∈ s, ∀ q ∈ s, w p i - w q i ≤ D

def mesh (R : Type) [Field R] (n : Nat) : Chain (P3 R) :=
  refineN mean 4 n (tetra 1000)

section
omit [LinearOrder R] [IsStrictOrderedRing R]
theorem sum_zero (i : Fin 4) : w (pointsum ([] : List (P3 R))) i = 0 := by
  rcases four i with rfl | rfl | rfl | rfl <;>
    simp only [pointsum,w0,w1,w2,w3] <;> grind

theorem mesh_length (n : Nat) : Layer 4 (mesh R n) :=
  Layer.refine (show Layer 4 (tetra (1000:R)) from rfl) _ _

end

theorem mean_identity (i : Fin 4) (ne : s ≠ []) :
    (s.length:R) * w (mean s) i = w (pointsum s) i := by
  rw [mean,w_times]
  have h := Erdos188.OrderFacts.rule_inv_mul_cancel (len_nonzero (R:=R) ne)
  grind

theorem len_pos (ne : s ≠ []) : 0 < (s.length:R) := by
  have h := len_nonzero (R:=R) ne
  have a := Erdos188.OrderFacts.rule_natCast_nonneg (R:=R) (a:=s.length)
  grind

theorem bounds_sum (h : ∀ x ∈ s, w x i ≤ b) :
    w (pointsum s) i ≤ (s.length:R) * b := by
  induction s with
  | nil => rw [sum_zero,List.length_nil]; grind
  | cons p t ih =>
    rw [pointsum,w_plus,List.length_cons,Erdos188.OrderFacts.rule_natCast_succ]
    have a := ih (fun x hx => h x (.tail _ hx))
    have c := h p (.head _)
    grind

theorem sum_bounds (h : ∀ x ∈ s, b ≤ w x i) :
    (s.length:R) * b ≤ w (pointsum s) i := by
  induction s with
  | nil => rw [sum_zero,List.length_nil]; grind
  | cons p t ih =>
    rw [pointsum,w_plus,List.length_cons,Erdos188.OrderFacts.rule_natCast_succ]
    have a := ih (fun x hx => h x (.tail _ hx))
    have c := h p (.head _)
    grind

theorem mean_le (ne : s ≠ []) (h : ∀ x ∈ s, w x i ≤ b) :
    w (mean s) i ≤ b := by
  have a := bounds_sum h
  have e := mean_identity i ne
  apply Classical.byContradiction
  intro bad
  have p := Erdos188.OrderFacts.rule_mul_pos (len_pos (R:=R) ne)
    (show 0 < w (mean s) i - b by grind)
  grind

theorem le_mean (ne : s ≠ []) (h : ∀ x ∈ s, b ≤ w x i) :
    b ≤ w (mean s) i := by
  have a := sum_bounds h
  have e := mean_identity i ne
  apply Classical.byContradiction
  intro bad
  have p := Erdos188.OrderFacts.rule_mul_pos (len_pos (R:=R) ne)
    (show 0 < b - w (mean s) i by grind)
  grind

theorem residual_upper (h : s.Sublist t) (m : ∀ x ∈ t, w x i ≤ b) :
    w (pointsum t) i - w (pointsum s) i ≤ ((t.length:R)-(s.length:R))*b := by
  induction h with
  | slnil => grind
  | cons a sub ih =>
    rw [pointsum,w_plus,List.length_cons,Erdos188.OrderFacts.rule_natCast_succ]
    have tx := m a (.head _)
    have rest := ih (fun z hz => m z (.tail _ hz))
    grind
  | cons_cons a sub ih =>
    rw [pointsum,pointsum,w_plus,w_plus,List.length_cons,List.length_cons,
      Erdos188.OrderFacts.rule_natCast_succ,Erdos188.OrderFacts.rule_natCast_succ]
    have rest := ih (fun z hz => m z (.tail _ hz))
    grind

theorem residual_lower (h : s.Sublist t) (m : ∀ x ∈ t, b ≤ w x i) :
    ((t.length:R)-(s.length:R))*b ≤ w (pointsum t) i - w (pointsum s) i := by
  induction h with
  | slnil => grind
  | cons a sub ih =>
    rw [pointsum,w_plus,List.length_cons,Erdos188.OrderFacts.rule_natCast_succ]
    have tx := m a (.head _)
    have rest := ih (fun z hz => m z (.tail _ hz))
    grind
  | cons_cons a sub ih =>
    rw [pointsum,pointsum,w_plus,w_plus,List.length_cons,List.length_cons,
      Erdos188.OrderFacts.rule_natCast_succ,Erdos188.OrderFacts.rule_natCast_succ]
    have rest := ih (fun z hz => m z (.tail _ hz))
    grind


theorem nested {u v : List (P3 R)} (ne : u ≠ []) (uv : u.Sublist v)
    (len : v.length ≤ 4) (pos : 0 ≤ D) (h : Width D v) (i : Fin 4) :
    4*(w (mean u) i - w (mean v) i) ≤ 3*D ∧
    4*(w (mean v) i - w (mean u) i) ≤ 3*D := by
  have n : 1 ≤ u.length := Nat.pos_of_ne_zero (fun e => ne (List.eq_nil_of_length_eq_zero e))
  have nn : v ≠ [] := by
    have h' := uv.length_le
    intro e
    simp [e] at h'
    exact ne h'
  have lower : ∀ x ∈ v, w (mean u) i - D ≤ w x i := by
    intro x hx
    have m := mean_le (i:=i) (b:=D+w x i) ne (fun y hy => by
      have e := h i y (uv.subset hy) x hx
      grind)
    grind
  have upper : ∀ x ∈ v, w x i ≤ w (mean u) i + D := by
    intro x hx
    have m := le_mean (i:=i) (b:=w x i-D) ne (fun y hy => by
      have e := h i x hx y (uv.subset hy)
      grind)
    grind
  have lo := residual_lower uv lower
  have hi := residual_upper uv upper
  have eq := mean_identity i ne
  have eq' := mean_identity i nn
  have up := Erdos188.OrderFacts.rule_natCast_le_natCast_of_le (R:=R) _ _ len
  have dn := Erdos188.OrderFacts.rule_natCast_le_natCast_of_le (R:=R) _ _ n
  have nz := len_pos (R:=R) nn
  have a := Erdos188.OrderFacts.rule_mul_nonneg (show 0 ≤ 4*(u.length:R) - (v.length:R) by grind) pos
  constructor
  · apply Classical.byContradiction
    intro bad
    have b := Erdos188.OrderFacts.rule_mul_pos nz
      (show 0 < 4*(w (mean u) i-w (mean v) i)-3*D by grind)
    grind
  · apply Classical.byContradiction
    intro bad
    have b := Erdos188.OrderFacts.rule_mul_pos nz
      (show 0 < 4*(w (mean v) i-w (mean u) i)-3*D by grind)
    grind

def scale (R : Type) [Field R] : Nat → R
  | 0 => 36000
  | n+1 => (4:R)⁻¹ * (3*scale R n)

theorem scale_step (n : Nat) : 4*scale R (n+1) = 3*scale R n := by
  rw [scale]
  have e := Erdos188.OrderFacts.rule_inv_mul_cancel (show (4:R) ≠ 0 by grind)
  grind

theorem scale_pos (n : Nat) : 0 < scale R n := by
  induction n with
  | zero => rw [scale]; grind
  | succ n ih => have e := scale_step (R:=R) n; grind

theorem scale_bound (n : Nat) : ((n:R)+4)*scale R n ≤ 144000 := by
  induction n with
  | zero => rw [scale]; grind
  | succ n ih =>
    rw [Erdos188.OrderFacts.rule_natCast_succ]
    have e := scale_step (R:=R) n
    have a := Erdos188.OrderFacts.rule_mul_nonneg (Erdos188.OrderFacts.rule_natCast_nonneg (R:=R) (a:=n))
      (show 0 ≤ scale R n by have h := scale_pos (R:=R) n; grind)
    have eq := congrArg (fun v : R => (n:R)*v) e
    have pos := scale_pos (R:=R) n
    grind

theorem flag_width {n : Nat} (h : Width (scale R n) s)
    (len : s.length = 4) (flag : Flag mean s t) :
    Width (scale R (n+1)) t := by
  intro i x hx y hy
  let rel := fun p q : P3 R => w p i - w q i ≤ scale R (n+1) ∧
      w q i - w p i ≤ scale R (n+1)
  have all (a b : List (P3 R)) (ab : a.Sublist b) (bs : b.Sublist s)
      (ne : a ≠ []) : rel (mean a) (mean b) := by
    have len' : b.length ≤ 4 := len ▸ bs.length_le
    have good : Width (scale R n) b :=
      fun j u hu v hv => h j u (bs.subset hu) v (bs.subset hv)
    have m := nested ne ab len' (by have e := scale_pos (R:=R) n; grind) good i
    have e := scale_step (R:=R) n
    unfold rel
    grind
  exact (flag.edge rel (fun _ _ hit => ⟨hit.2,hit.1⟩) all hx hy).1


theorem inside_scores (p : P3 R) :
    Inside p ↔ ∀ i, -6000 ≤ w p i := by
  unfold Inside
  constructor
  · intro h i
    rcases four i with rfl|rfl|rfl|rfl <;> simp only [w0,w1,w2,w3] <;> grind
  · intro h
    have a := h 0
    have b := h 1
    have c := h 2
    have d := h 3
    rw [w0] at a
    rw [w1] at b
    rw [w2] at c
    rw [w3] at d
    grind

theorem inside_upper {p : P3 R} (h : Inside p) (i : Fin 4) :
    w p i ≤ 30000 := by
  unfold Inside at h
  rcases four i with rfl|rfl|rfl|rfl <;> simp only [w0,w1,w2,w3] <;> grind

theorem inside_mean (h : InList Inside s) (ne : s ≠ []) : Inside (mean s) :=
  (inside_scores _).mpr fun i => le_mean ne (fun x hx => (inside_scores x).mp (h x hx) i)

theorem inside_tetra : All (InList Inside) (tetra (1000:R)) := by
  intro p h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;>
    simp only [Inside,firstCorner,xCorner,yCorner,zCorner] <;> grind

theorem mesh_inside (n : Nat) : All (InList Inside) (mesh R n) := by
  induction n with
  | zero => exact inside_tetra
  | succ n ih =>
    apply (All.both (mesh_length n) ih).linear
    intro t ht
    apply (sd_flag mean t 4 ht.1).imp
    intro u flag x hx
    obtain ⟨s,sub,ne,rfl⟩ := flag.vertex hx
    exact inside_mean (fun p hp => ht.2 p (sub.subset hp)) ne

theorem mesh_width (n : Nat) : All (Width (scale R n)) (mesh R n) := by
  induction n with
  | zero =>
    apply inside_tetra.imp
    intro t ht i x hx y hy
    have m := inside_upper (ht x hx) i
    have u := (inside_scores _).mp (ht y hy) i
    rw [scale]
    grind
  | succ n ih =>
    apply (All.both (mesh_length n) ih).linear
    intro t ht
    exact (sd_flag mean t 4 ht.1).imp (fun _ flag => flag_width ht.2 ht.1 flag)

def Arch (R : Type) [Field R] [LT R] : Prop := ∀ x : R, ∃ n : Nat, x < (n:R)

theorem scale_eventual (arch : Arch R) {ε : R} (pos : 0 < ε) :
    Eventually (fun n => scale R n < ε) := by
  obtain ⟨n,hn⟩ := arch (144000 * ε⁻¹)
  refine ⟨n,?_⟩
  intro m nm
  have m' := Erdos188.OrderFacts.rule_natCast_le_natCast_of_le (R:=R) _ _ nm
  have l := Erdos188.OrderFacts.rule_natCast_nonneg (R:=R) (a:=m)
  have e := Erdos188.OrderFacts.rule_inv_mul_cancel (show ε ≠ 0 by grind)
  have z := Erdos188.OrderFacts.rule_mul_pos (show 0 < (m:R) - 144000 * ε⁻¹ by grind) pos
  have bound := scale_bound (R:=R) m
  apply Classical.byContradiction
  intro h
  have q := Erdos188.OrderFacts.rule_mul_nonneg (show 0 ≤ (m:R) + 4 by grind)
    (show 0 ≤ scale R m-ε by grind)
  grind

theorem edge_square (h : Width D s) {x y : P3 R} (hx : x ∈ s) (hy : y ∈ s) :
    3*GridGeometry.sq x y ≤ D^2 := by
  have a := h 1 x hx y hy
  have b := h 2 x hx y hy
  have c := h 3 x hx y hy
  have a' := h 1 y hy x hx
  have b' := h 2 y hy x hx
  have c' := h 3 y hy x hx
  simp only [w1,w2,w3] at a b c a' b' c'
  have u := Erdos188.OrderFacts.rule_mul_nonneg (show 0 ≤ D + 3*x.1 - 3*y.1 by grind)
    (show 0 ≤ D - 3*x.1 + 3*y.1 by grind)
  have v := Erdos188.OrderFacts.rule_mul_nonneg (show 0 ≤ D + 3*x.2.1 - 3*y.2.1 by grind)
    (show 0 ≤ D - 3*x.2.1 + 3*y.2.1 by grind)
  have w' := Erdos188.OrderFacts.rule_mul_nonneg (show 0 ≤ D + 3*x.2.2 - 3*y.2.2 by grind)
    (show 0 ≤ D - 3*x.2.2 + 3*y.2.2 by grind)
  unfold GridGeometry.sq
  grind

theorem shrinking (arch : Arch R) {r : R} (pos : 0 < r) :
    Eventually (fun n => All (fun t => ∀ x ∈ t, ∀ y ∈ t, GridGeometry.sq x y < r) (mesh R n)) := by
  apply ((scale_eventual arch pos).and (scale_eventual arch (show (0:R) < 1 by grind))).imp
  intro m hm
  apply (mesh_width m).imp
  intro t ht x hx y hy
  have h := edge_square ht hx hy
  have a := Erdos188.OrderFacts.rule_mul_pos (scale_pos (R:=R) m)
    (show 0 < 1 - scale R m by grind)
  grind


theorem small_of_sq {p q : P3 R} (h : 4*GridGeometry.sq p q ≤ 1) : Small p q := by
  have x := Erdos188.OrderFacts.rule_sq_nonneg (a:=2*p.1-2*q.1)
  have x₁ := Erdos188.OrderFacts.rule_sq_nonneg (a:=2*p.1-2*q.1-1)
  have x₂ := Erdos188.OrderFacts.rule_sq_nonneg (a:=2*p.1-2*q.1+1)
  have y := Erdos188.OrderFacts.rule_sq_nonneg (a:=2*p.2.1-2*q.2.1)
  have y₁ := Erdos188.OrderFacts.rule_sq_nonneg (a:=2*p.2.1-2*q.2.1-1)
  have y₂ := Erdos188.OrderFacts.rule_sq_nonneg (a:=2*p.2.1-2*q.2.1+1)
  have z := Erdos188.OrderFacts.rule_sq_nonneg (a:=2*p.2.2-2*q.2.2)
  have z₁ := Erdos188.OrderFacts.rule_sq_nonneg (a:=2*p.2.2-2*q.2.2-1)
  have z₂ := Erdos188.OrderFacts.rule_sq_nonneg (a:=2*p.2.2-2*q.2.2+1)
  unfold GridGeometry.sq at h
  unfold Small
  grind

end Shrink
end Erdos188

/-!
From raw tagged paths and triangle fillings to scalar charge.
There is no input transfer, corrected chain, assumed noncancellation,
or assumed scalar equation in this statement.
-/
namespace Erdos188
namespace TagGrid

open Chain Carrier Bridge Incidence Charge GridGeometry Grouping Lift Slope
open Cuts (CarrierAt High UnionOn)

variable {R A U : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]


structure Catalog (A R : Type) [Field R] [LinearOrder R] where
  time : A → Nat
  center : A → R × R
  live : P3 R → A → Prop
  unique : ∀ p a b, live p a → live p b → time a = time b → a=b
  estimate : ∀ (F : Frame R) a, live F.point a → F.Spot time center a

namespace Catalog
variable (C : Catalog A R)

def act (p : P3 R) (i : Nat) := ∃ a, C.live p a ∧ C.time a = i

def Windows (test : U → P3 R → Prop) (l : List U) : Prop :=
  l.Nodup ∧
  (∀ u ∈ l, ∀ v ∈ l, ∀ p, test u p → test v p → u=v) ∧
  (∀ p, High C.act p → (∀ u ∈ l, ¬ test u p) → Fixed.OuterSide p)

def Regular (time : A → Nat) (s : List A) : Prop :=
  ∃ a b, s=[a,b] ∧ time a + 2 ≤ time b

def Adj (p : P3 R) (s : List A) : Prop :=
  InList (C.live p) s ∧ Regular C.time s

def Tight (p : P3 R) (s : List A) : Prop :=
  InList (C.live p) s ∧ s.length=3 ∧ Legal (s.map C.time)

section
omit [IsStrictOrderedRing R]
theorem adj_pair {F : Frame R} {s : List A} (h : C.Adj F.point s) :
    F.Pair C.time C.center s := by
  obtain ⟨hit,a,b,rfl,gap⟩ := h
  exact ⟨a,b,rfl,C.estimate F _ (hit _ (.head _)),
    C.estimate F _ (hit _ (.tail _ (.head _))),gap⟩

theorem tight_triple {F : Frame R} {s : List A} (h : C.Tight F.point s) :
    F.Triple C.time C.center s :=
  ⟨fun _ ha => C.estimate F _ (h.1 _ ha),h.2⟩

theorem active {p : P3 R} {s : List A} (h : InList (C.live p) s) :
    InList (C.act p) (s.map C.time) := by
  intro i hi
  obtain ⟨a,e,eq⟩ := List.mem_map.mp hi
  exact ⟨a,h a e,eq⟩

theorem consistent (p : P3 R) (base : A) :
    ∃ a : Nat → A, ∀ t, C.live p t → a (C.time t) = t := by
  classical
  let a (i : Nat) := if h : C.act p i then Classical.choose h else base
  refine ⟨a,?_⟩
  intro t h
  have on' : C.act p (C.time t) := ⟨t,h,rfl⟩
  have r := Classical.choose_spec on'
  dsimp [a]
  rw [dite_eq_left on']
  exact C.unique p _ t r.1 h r.2
end
end Catalog

structure Grid (C : Catalog A R) where
  label : P3 R → A
  path : List (P3 R) → Chain A
  face : List (P3 R) → Chain A
  star : List (P3 R) → Frame R

namespace Grid
variable {C : Catalog A R} (G : Grid C)

def raw : Raw A (P3 R) := ⟨G.label,C.time,G.path,G.face⟩

def pt (d : List (P3 R)) := (G.star d).point

def marks (p : P3 R) (d : List (P3 R)) :=
  All (fun f => All (InList (C.live p)) (G.face f)) (faces d)

def Good (d : List (P3 R)) : Prop :=
  (∀ v ∈ d, C.live (G.pt d) (G.label v)) ∧
  (∀ e, List.Sublist e d → e.length = 2 → All (C.Adj (G.pt d)) (G.path e)) ∧
  (∀ f, List.Sublist f d → f.length = 3 → All (C.Tight (G.pt d)) (G.face f)) ∧
  All G.raw.FaceOK (faces d)

def Witness (r : R) (f : List (P3 R)) :=
  All (fun s => ∃ p, InList (C.live p) s ∧ ∀ v ∈ f, 4*GridGeometry.sq p v ≤ r) (G.face f)

def Fine (r : R) (d : List (P3 R)) :=
  (∀ v ∈ d, 4*GridGeometry.sq (G.pt d) v ≤ r) ∧ All (G.Witness r) (faces d)

def Shared (test : U → P3 R → Prop) (l : List U) (n : Nat) :=
  ∀ u ∈ l, ∃ p, All (fun d => test u (G.pt d) → G.marks p d) (Shrink.mesh R n)

def tip (s : List (P3 R)) := s.headD (0,0,0)

noncomputable def sel (test : U → P3 R → Prop) (u : U) (d : List (P3 R)) : Bool := by
  classical
  exact decide (test u (G.pt d))

noncomputable def mesh (test : U → P3 R → Prop) (n : Nat) :=
  G.raw.mesh (plan C.center) n tip (G.sel test)

section
omit [IsStrictOrderedRing R]
variable {test : U → P3 R → Prop} {n : Nat} {d : List (P3 R)} {l : List U}

omit [LinearOrder R] in
theorem tip_good : Tip (R:=R) tip := by
  intro s h
  cases s with
  | nil => contradiction
  | cons p s => exact .head _

theorem selected (u : U) (d : List (P3 R)) :
    (G.mesh test n).sel u d = true ↔ test u (G.pt d) := by
  classical
  exact decide_eq_true_iff

theorem tag_star (h : G.Good d) (len : d.length=4) : G.marks (G.pt d) d := by
  apply (face_control d).imp
  intro f hf
  exact (h.2.2.1 _ hf.1 (by omega)).imp (fun _ t => t.1)

theorem agreed (p : P3 R) (a : Nat → A) (live : ∀ t, C.live p t → a (C.time t)=t)
    (h : G.marks p d) :
    All (G.raw.Agrees a) (faces d) := by
  apply h.imp
  intro f hf
  apply hf.imp
  intro s hs x hx
  exact live _ (hs x hx)

theorem disjoint (h : C.Windows test l) (n : Nat) :
    All (Disjoint (G.mesh test n).sel l) (Shrink.mesh R n) := by
  apply (Shrink.mesh_length n).imp
  intro d _ u hu v hv x y
  exact h.2.1 u hu v hv _ ((G.selected u d).mp x) ((G.selected v d).mp y)

theorem field (h : G.marks (G.pt d) d) :
    All (fun s => InList (C.act (G.pt d)) s) ((G.mesh test n).atom d) := by
  apply h.linear
  intro f hf
  exact hf.linear (fun _ e => C.active e)

theorem tiny (h : G.Good d) (len : d.length=4) :
    TinyStar (G.mesh test n) (G.raw.correction (plan C.center)) d := by
  obtain ⟨a,ha⟩ := C.consistent (G.pt d) (G.label (G.pt d))
  refine ⟨Raw.lift (plan C.center) a,?_⟩
  apply (h.2.2.2.both (G.agreed _ a ha (G.tag_star h len))).imp
  exact fun _ e => G.raw.mesh_glue _ a e.1 e.2

theorem window_lifts (shared : G.Shared test l n)
    (valid : All G.Good (Shrink.mesh R n)) (u : U) (hu : u ∈ l) :
    ∃ lift, All (fun d => (G.mesh test n).sel u d = true →
      All (Glue (G.mesh test n) (G.raw.correction (plan C.center)) lift)
        (faces d)) (Shrink.mesh R n) := by
  obtain ⟨p,hp⟩ := shared u hu
  obtain ⟨a,ha⟩ := C.consistent p (G.label p)
  refine ⟨Raw.lift (plan C.center) a,?_⟩
  apply (valid.both hp).imp
  intro d h use
  apply (h.1.2.2.2.both (G.agreed p a ha (h.2 ((G.selected u d).mp use)))).imp
  exact fun _ e => G.raw.mesh_glue _ a e.1 e.2

end
end Grid

namespace Grid
variable {C : Catalog A R} (G : Grid C)
variable {test : U → P3 R → Prop} {n : Nat} {d : List (P3 R)} {l : List U}

omit [IsStrictOrderedRing R] in
theorem peripheral (h : C.Windows test l)
    (data : G.Good d) (len : d.length=4)
    (off : ∀ u ∈ l, (G.mesh test n).sel u d = false)
    (nz : ¬Same ((G.mesh test n).atom d) zero) : Fixed.OuterSide (G.pt d) := by
  let M := G.mesh test n
  have valid := data.2.2.2.imp (fun _ e => G.raw.temporal e)
  have leg : All Legal (M.atom d) := valid.linear (fun _ t => t.1)
  have cyc : Same (bd (M.atom d)) zero :=
    face_cycle M.path M.face (gen d) (valid.imp (fun _ e => e.2))
  apply h.2.2 (G.pt d) (pure_or_mixed leg cyc nz _ (G.field (G.tag_star data len)))
  intro u hu y
  have e := (G.selected (test:=test) (n:=n) u d).mpr y
  rw [off u hu] at e
  contradiction

theorem display (ok : G.Good d) (small : G.Fine 1 d) :
    (G.star d).Display G.raw C.center d :=
  ⟨fun _ h => Shrink.small_of_sq (small.1 _ h),
    fun _ h => C.estimate (G.star d) _ (ok.1 _ h),
    fun _ t len => (ok.2.1 _ t len).imp (fun _ e => C.adj_pair e),
    fun _ t len => (ok.2.2.1 _ t len).imp (fun _ e => C.tight_triple e)⟩

theorem top (h : C.Windows test l) (shared : G.Shared test l n)
    (valid : All G.Good (Shrink.mesh R n)) (small : All (G.Fine 1) (Shrink.mesh R n)) :
    Fixed.LocalGeometry (G.mesh test n) l := by
  let M := G.mesh test n
  have faces' := valid.imp (fun _ e => e.2.2.2)
  have disp := ((valid.both small).both (Shrink.mesh_length n))
  refine ⟨G.raw.mesh_compatible _ faces',⟨rfl,rfl,tip_good,?_,fun _ e => e⟩,
    h.1,G.disjoint h n,(fun _ e => e),?_,G.raw.correction (plan C.center),?_,
    G.window_lifts shared valid,?_⟩
  · apply Slope.shell
    apply (disp.both (Shrink.mesh_inside n)).linear
    rintro t ⟨⟨⟨good,small'⟩,len⟩,inside⟩
    apply (face_control t).imp
    intro s sub
    have n₁ : s.length=3 := by omega
    exact (G.star t).close_side ((G.display good small').sub sub.1) n₁
      (fun _ e => inside _ (sub.1.subset e))
  · exact faces'.imp (fun _ e => e.imp (fun _ t => G.raw.triangle_bd _ t))
  · exact disp.imp (fun _ e => G.tiny e.1.1 e.2)
  · apply disp.imp
    rintro t ⟨⟨ok,small'⟩,len⟩ off nz
    exact ⟨G.pt t,G.peripheral h ok len off nz,
      (G.star t).close_faces (G.display ok small') len⟩

theorem joint {p q x : P3 R} {r : R} (hp : 4*GridGeometry.sq p x ≤ r) (hq : 4*GridGeometry.sq q x ≤ r) :
    GridGeometry.sq p q ≤ r := by
  have k : (4:R) ≠ 0 := by grind
  have e := congrArg (fun y : R => y*r) (Erdos188.OrderFacts.rule_inv_mul_cancel k)
  have z := Cuts.sq_tri p q x ((4:R)⁻¹*r) (by grind) (by grind)
  grind

omit [IsStrictOrderedRing R] in
theorem face_witness {f : List (P3 R)} {r : R} {t : Tag}
    (h : G.Witness r f) (e : coeff (G.raw.temporalFace f) t.word = true) :
    ∃ p, CarrierAt C.act t p ∧ ∀ v ∈ f, 4*GridGeometry.sq p v ≤ r := by
  have hint : All (fun s => ∃ p, InList (C.act p) s ∧ ∀ v ∈ f, 4*GridGeometry.sq p v ≤ r)
      (G.raw.temporalFace f) := by
    apply h.linear
    rintro s ⟨p,hp,k⟩
    exact ⟨p,C.active hp,k⟩
  exact detected hint e

theorem realized (valid : All G.Good (Shrink.mesh R n)) {r : R} (pos : 0 < r)
    (fine : All (G.Fine r) (Shrink.mesh R n)) :
    Fixed.Realized (G.mesh test n) C.act test r := by
  classical
  let Mark (t : Tag) (f : List (P3 R)) (p : P3 R) :=
    CarrierAt C.act t p ∧ ∀ v ∈ f, 4*GridGeometry.sq p v ≤ r
  let hit (t : Tag) (f : List (P3 R)) :=
    if h : ∃ p, Mark t f p then Classical.choose h else G.pt f
  have point (t : Tag) (f : List (P3 R)) (hf : G.Witness r f)
      (e : coeff (G.raw.temporalFace f) t.word = true) : Mark t f (hit t f) := by
    have m : ∃ p, Mark t f p := G.face_witness hf e
    dsimp [hit]
    rw [dite_eq_left m]
    exact Classical.choose_spec m
  refine ⟨G.pt,hit,rfl,rfl,?_,?_⟩
  · apply ((valid.both fine).both (Shrink.mesh_length n)).imp
    rintro d ⟨⟨good,small⟩,len⟩
    refine ⟨fun u => G.selected u d,G.field (G.tag_star good len),?_⟩
    apply (small.2.both (face_control d)).imp
    rintro f ⟨hf,sub,k⟩ t e
    obtain ⟨p,mem⟩ := List.exists_mem_of_ne_nil f (by intro eq; simp [eq] at k; omega)
    have m := point t f hf e
    exact ⟨m.1,joint (m.2 p mem) (small.1 p (sub.subset mem))⟩
  · apply Slope.shell
    apply (fine.both (Shrink.mesh_length n)).linear
    rintro d ⟨small,len⟩
    apply (small.2.both (face_control d)).imp
    rintro f ⟨hf,_,k⟩ t e
    obtain ⟨p,mem⟩ := List.exists_mem_of_ne_nil f (by intro eq; simp [eq] at k; omega)
    have m := (point t f hf e).2 p mem
    exact ⟨p,mem,by grind⟩

end Grid


namespace Grid
variable {C : Catalog A R} (G : Grid C)

theorem fine_mono {r s : R} {d : List (P3 R)} (h : G.Fine r d) (le : r ≤ s) :
    G.Fine s d := by
  refine ⟨fun v hv => ?_,?_⟩
  · have m := h.1 v hv
    grind
  · apply h.2.imp
    intro f hf
    apply hf.imp
    rintro t ⟨p,hp,z⟩
    refine ⟨p,hp,?_⟩
    intro v hv
    have m := z v hv
    grind

end Grid

/-- Only finite raw path and triangle data are requested at each
positive error. Stars agree on a window, not between all windows.
For different errors the mesh depths and witnesses are independent. -/
def Realizes (C : Catalog A R) (test : U → P3 R → Prop) (l : List U) : Prop :=
  ∀ r : R, 0 < r → ∃ n, ∃ G : Grid C,
    All G.Good (Shrink.mesh R n) ∧ G.Shared test l n ∧ All (G.Fine r) (Shrink.mesh R n)

/-- Fully constructed finite transfer. No compatibility of the
chosen answers at different scales is assumed. -/
theorem raw_to_charge (arch : Shrink.Arch R)
    (code : Nat → U) (onto : ∀ u, ∃ n, code n=u)
    (C : Catalog A R) (test : U → P3 R → Prop) (l : List U)
    (windows : C.Windows test l) (geo : Realizes C test l) :
    ∃ k : Kind, ∃ μ : U → Bool, Scalar (UnionOn test) (Fixed.Cut C.act test) k μ := by
  let choose (m : Nat) := geo (Shrink.scale R m) (Shrink.scale_pos m)
  let n (m : Nat) := Classical.choose (choose m)
  let G (m : Nat) := Classical.choose (Classical.choose_spec (choose m))
  have step (m : Nat) : All (G m).Good (Shrink.mesh R (n m)) ∧
      (G m).Shared test l (n m) ∧ All ((G m).Fine (Shrink.scale R m)) (Shrink.mesh R (n m)) :=
    Classical.choose_spec (Classical.choose_spec (choose m))
  let M (m : Nat) := (G m).mesh test (n m)
  have valid : Eventually (fun m => (M m).Admissible) := by
    refine ⟨0,?_⟩
    intro m _
    exact (G m).raw.mesh_admissible _ ((step m).1.imp (fun _ good => good.2.2.2))
  have fine (r : R) (pos : 0 < r) :
      Eventually (fun m => All ((G m).Fine r) (Shrink.mesh R (n m))) := by
    apply (Shrink.scale_eventual arch pos).imp
    intro m h
    exact (step m).2.2.imp (fun _ x => (G m).fine_mono x (by grind))
  apply Fixed.fixed_mesh_to_charge code onto M l C.act test valid
  · exact (fine 1 (by grind)).imp (fun m h => (G m).top windows (step m).2.1 (step m).1 h)
  · exact fun r pos => (fine r pos).imp (fun m h => (G m).realized (step m).1 pos h)

end TagGrid
end Erdos188

/-!
Local-to-global step for the one-chart proof. Start with the off-contact
samples and their local path and disk properties. Choose all samples,
then one path for every ordered pair, then one filling for every ordered
triple. Repeated vertices and choices across many tetrahedra are allowed.
-/
namespace Erdos188
namespace Local

open Chain Carrier Bridge Incidence Charge GridGeometry Grouping Lift Slope TagGrid
open Cuts (CarrierAt High UnionOn)
open Fixed (Inside)



variable {R A U : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]


def Ball (x : P3 R) (r : R) (y : P3 R) := GridGeometry.sq y x < r

def Near (r : R) (s : List (P3 R)) := ∀ x ∈ s, ∀ y ∈ s, GridGeometry.sq x y < r

def Through (C : Catalog A R) (x y : P3 R) : Prop :=
  ∀ a, C.live x a → C.live y a

def AtStar (C : Catalog A R) (p : P3 R) (r δ : R) (F : Frame R) :=
  16*GridGeometry.sq F.point p ≤ r ∧ ∀ q, Ball p δ q → Through C q F.point

def Stars (C : Catalog A R) : Prop :=
  ∀ r : R, 0 < r → ∃ δ : R, 0 < δ ∧ ∀ p, Inside p → ∃ F, AtStar C p r δ F

def Coarse (C : Catalog A R) (test : U → P3 R → Prop) (l : List U) : Prop :=
  ∀ u ∈ l, ∃ p, ∀ q, test u q → Through C q p

def Seen (C : Catalog A R) (U : P3 R → Prop) (s : List A) :=
  ∃ p, U p ∧ C.Adj p s

def Filled (C : Catalog A R) (U : P3 R → Prop) (s : List A) :=
  ∃ p, U p ∧ C.Tight p s

/-- A sample can be an off-contact point with an active tagged vertex.
The relation can record any labeled polygonal path supported in U;
it need not include paths between arbitrary abstract tags. -/
structure Paths (C : Catalog A R) where
  Sample : Type
  point : Sample → P3 R
  label : Sample → A
  lives : ∀ s, C.live (point s) (label s)
  dense : ∀ x r, 0 < r → ∃ s, Ball x r (point s)
  path : (P3 R → Prop) → Sample → Sample → Chain A → Prop
  choose : ∀ x r, 0 < r → ∀ a b, Ball x r (point a) → Ball x r (point b) →
    ∃ e, path (Ball x r) a b e
  widen : ∀ X Y, (∀ p, X p → Y p) → ∀ a b e, path X a b e → path Y a b e
  edges : ∀ X a b e, path X a b e →
    All (Seen C X) e ∧ (Chain.Same (bd e) (((Chain.sum (gen [label b]) (gen [label a])))))
  disk : ∀ x r, 0 < r → ∀ a b c e f g,
    path (Ball x r) a b e → path (Ball x r) a c f → path (Ball x r) b c g →
    Bounds (Filled C (Ball x r)) ((Chain.sum (g) (((Chain.sum (f) (((Chain.sum (e) (zero)))))))))

theorem widen {p q : P3 R} {h : R} (pos : 0 < h)
    (pq : GridGeometry.sq p q < h) : ∀ x, Ball p h x → Ball q (5*h) x := by
  intro x hx
  unfold Ball at hx ⊢
  have e : GridGeometry.sq q p = GridGeometry.sq p q := by unfold GridGeometry.sq; grind
  have t := Cuts.sq_tri x q p h (by grind) (by grind)
  grind

omit [IsStrictOrderedRing R] in
theorem transfer {C : Catalog A R} {p q : P3 R} {s : List A}
    (link : Through C p q) (h : InList (C.live p) s) :
    InList (C.live q) s := fun _ e => link _ (h _ e)

theorem narrow {p : P3 R} {r s : R} (h : r ≤ s) : ∀ x, Ball p r x → Ball p s x := by
  unfold Ball
  grind

omit [IsStrictOrderedRing R] in
theorem near_sub {h : R} {d e : List (P3 R)} (sub : e.Sublist d) (k : Near h d) :
    Near h e := fun _ a _ b => k _ (sub.subset a) _ (sub.subset b)

def edges (E : P3 R → P3 R → Chain A) : List (P3 R) → Chain A
  | [x,y] => E x y
  | _ => zero

def triangles (T : P3 R → P3 R → P3 R → Chain A) : List (P3 R) → Chain A
  | [x,y,z] => T x y z
  | _ => zero

theorem defaults {V : Type} {W : Type} (b : W) (P : V → Prop) (Q : V → W → Prop)
    (h : ∀ x, P x → ∃ y, Q x y) :
    ∃ f : V → W, ∀ x, P x → Q x (f x) := by
  classical
  let f (x : V) := if g : P x then Classical.choose (h x g) else b
  refine ⟨f,?_⟩
  intro x g
  unfold f
  rw [dite_eq_left g]
  exact Classical.choose_spec (h x g)


variable {C : Catalog A R}

structure Trial (C : Catalog A R) (r δ h : R) where
  topo : Paths C
  F : P3 R → Frame R
  sample : P3 R → topo.Sample
  E : P3 R → P3 R → Chain A
  T : P3 R → P3 R → P3 R → Chain A
  pos : 0 < h
  margin : 1024*h < r
  small : 125*h < δ
  star : ∀ p, Inside p → AtStar C p r δ (F p)
  near : ∀ p, Ball p h (topo.point (sample p))
  path : ∀ x y, GridGeometry.sq y x < h → topo.path (Ball x (5*h)) (sample x) (sample y) (E x y)
  face : ∀ x y z, Near h [x,y,z] →
    All (Filled C (Ball x (25*h))) (T x y z) ∧
    (Chain.Same (bd (T x y z)) (((Chain.sum (E y z) (((Chain.sum (E x z) (((Chain.sum (E x y) (zero)))))))))))

theorem trial_exists (topo : Paths C) (stars : Stars C) {r : R} (pos : 0 < r) :
    ∃ δ h : R, Nonempty (Trial C r δ h) := by
  obtain ⟨δ,good,witness⟩ := stars r pos
  have pick : ∃ h : R, 0 < h ∧ 1024*h < r ∧ 125*h < δ := by
    have e := Erdos188.OrderFacts.rule_inv_mul_cancel (show (2048:R) ≠ 0 by grind)
    by_cases he : r ≤ δ
    · have z := congrArg (fun t : R => t*r) e
      exact ⟨(2048:R)⁻¹*r,by grind⟩
    · have z := congrArg (fun t : R => t*δ) e
      exact ⟨(2048:R)⁻¹*δ,by grind⟩
  obtain ⟨h,hp,hr,hd⟩ := pick
  let defaultF : Frame R := ⟨(0,0,0),1,0,by grind,by grind,by grind⟩
  obtain ⟨F,hF⟩ := defaults defaultF Inside (fun p => AtStar C p r δ) witness
  let S (p : P3 R) := Classical.choose (topo.dense p h hp)
  have small (p) : Ball p h (topo.point (S p)) := Classical.choose_spec (topo.dense p h hp)
  have path (q : P3 R × P3 R) (e : GridGeometry.sq q.2 q.1 < h) :
      ∃ E, topo.path (Ball q.1 (5*h)) (S q.1) (S q.2) E :=
    topo.choose _ _ (by grind) _ _ (narrow (by grind) _ (small q.1))
      (widen hp e _ (small q.2))
  obtain ⟨E,hE⟩ := defaults zero (fun q : P3 R × P3 R => GridGeometry.sq q.2 q.1 < h)
    (fun q E => topo.path (Ball q.1 (5*h)) (S q.1) (S q.2) E) path
  have choose (q : P3 R × P3 R × P3 R) (e : Near h [q.1,q.2.1,q.2.2]) :
      Bounds (Filled C (Ball q.1 (25*h)))
        ((Chain.sum (E (q.2.1,q.2.2)) (((Chain.sum (E (q.1,q.2.2)) (((Chain.sum (E (q.1,q.2.1)) (zero))))))))) := by
    have yx := e q.2.1 (.tail _ (.head _)) q.1 (.head _)
    have zx := e q.2.2 (.tail _ (.tail _ (.head _))) q.1 (.head _)
    have zy := e q.2.2 (.tail _ (.tail _ (.head _))) q.2.1 (.tail _ (.head _))
    have sub := narrow (p:=q.1) (r:=5*h) (s:=25*h) (by grind)
    have sub' : ∀ p, Ball q.2.1 (5*h) p → Ball q.1 (25*h) p := by
      have e' := widen (p:=q.2.1) (q:=q.1) (h:=5*h) (by grind) (by grind)
      rw [show 25*h=5*(5*h) by grind]
      exact e'
    exact topo.disk _ _ (by grind) (S q.1) (S q.2.1) (S q.2.2) _ _ _
      (topo.widen _ _ sub _ _ _ (hE (q.1,q.2.1) yx))
      (topo.widen _ _ sub _ _ _ (hE (q.1,q.2.2) zx))
      (topo.widen _ _ sub' _ _ _ (hE (q.2.1,q.2.2) zy))
  obtain ⟨T,hT⟩ := defaults zero
    (fun q : P3 R × P3 R × P3 R => Near h [q.1,q.2.1,q.2.2])
    (fun q b => All (Filled C (Ball q.1 (25*h))) b ∧
      (Chain.Same (bd b) (((Chain.sum (E (q.2.1,q.2.2)) (((Chain.sum (E (q.1,q.2.2)) (((Chain.sum (E (q.1,q.2.1)) (zero)))))))))))) choose
  exact ⟨δ,h,⟨⟨topo,F,S,fun x y => E (x,y),fun x y z => T (x,y,z),hp,hr,hd,hF,small,
      fun x y => hE (x,y),fun x y z => hT (x,y,z)⟩⟩⟩


namespace Trial
variable {r δ h : R} (D : Trial C r δ h)
  {d e f : List (P3 R)} {p : P3 R}

def G : Grid C where
  label x := D.topo.label (D.sample x)
  path := edges D.E
  face := triangles D.T
  star s := D.F (Grid.tip s)

theorem near_transfer (at' : AtStar C p r δ (D.F p)) {x y : P3 R}
    (xp : GridGeometry.sq x p < h) (yx : Ball x (25*h) y) :
    Through C y (D.F p).point := by
  have h₀ := D.pos
  have hδ := D.small
  have z := widen (p:=x) (q:=p) (h:=25*h) (by grind) (by grind) _ yx
  exact at'.2 _ (narrow (by grind) _ z)

theorem vertex_hit (at' : AtStar C p r δ (D.F p)) {x : P3 R}
    (xp : GridGeometry.sq x p < h) : C.live (D.F p).point (D.G.label x) := by
  have h₀ := D.pos
  have sub := D.near_transfer at' xp (narrow (by grind) _ (D.near x))
  exact sub _ (D.topo.lives _)

theorem path_hit (at' : AtStar C p r δ (D.F p)) (small : Near h d)
    (hp : p ∈ d) (sub : e.Sublist d) (len : e.length=2) :
    All (C.Adj (D.F p).point) (D.G.path e) := by
  obtain ⟨x,y,rfl⟩ := len_two len
  have xmem : x ∈ d := sub.subset (.head _)
  have ymem : y ∈ d := sub.subset (.tail _ (.head _))
  have e := D.path x y (small _ ymem _ xmem)
  apply (D.topo.edges _ _ _ _ e).1.imp
  rintro s ⟨q,near,all,reg⟩
  have z := D.pos
  exact ⟨transfer (D.near_transfer at' (small _ xmem _ hp) (narrow (by grind) _ near)) all,reg⟩

theorem face_hit (at' : AtStar C p r δ (D.F p)) (small : Near h d)
    (hp : p ∈ d) (sub : f.Sublist d) (len : f.length=3) :
    All (C.Tight (D.F p).point) (D.G.face f) := by
  obtain ⟨x,y,z,rfl⟩ := len_three len
  have xmem : x ∈ d := sub.subset (.head _)
  apply (D.face x y z (near_sub sub small)).1.imp
  rintro s ⟨q,near,all,reg⟩
  exact ⟨transfer (D.near_transfer at' (small _ xmem _ hp) near) all,reg⟩

omit [IsStrictOrderedRing R] in
theorem edge_ok (small : Near h e) (len : e.length=2) : D.G.raw.EdgeOK e := by
  obtain ⟨x,y,rfl⟩ := len_two len
  have path' := D.path x y (small _ (.tail _ (.head _)) _ (.head _))
  obtain ⟨on',eq⟩ := D.topo.edges _ _ _ _ path'
  refine ⟨rfl,?_,?_⟩
  · apply on'.imp
    rintro t ⟨_,_,_,a,b,rfl,_⟩
    rfl
  · exact eq.trans ((Same.refl _).add (add_zero _).symm)

omit [IsStrictOrderedRing R] in
theorem face_ok (small : Near h f) (len : f.length=3) : D.G.raw.FaceOK f := by
  obtain ⟨x,y,z,rfl⟩ := len_three len
  obtain ⟨hit,eq⟩ := D.face x y z small
  refine ⟨rfl,?_,?_,eq⟩
  · apply (face_control [x,y,z]).imp
    intro e sub
    exact D.edge_ok (near_sub sub.1 small) (by omega)
  · apply hit.imp
    rintro t ⟨_,_,_,m⟩
    exact m

theorem good (small : Near h d) (len : d.length=4) (inside : InList Inside d) :
    D.G.Good d := by
  have mem := Grid.tip_good d (by intro k; simp [k] at len)
  have head := D.star _ (inside _ mem)
  refine ⟨fun _ hv => D.vertex_hit head (small _ hv _ mem),
    fun _ => D.path_hit head small mem,fun _ => D.face_hit head small mem,?_⟩
  apply (face_control d).imp
  intro f sub
  exact D.face_ok (near_sub sub.1 small) (by omega)

theorem witness (small : Near h f) (len : f.length=3) : D.G.Witness r f := by
  obtain ⟨x,y,z,rfl⟩ := len_three len
  apply (D.face x y z small).1.imp
  rintro s ⟨q,near,live,_⟩
  refine ⟨q,live,?_⟩
  intro v hv
  have a := small x (.head _) v hv
  have hp := D.pos
  have hr := D.margin
  have w := widen (p:=x) (q:=v) (h:=25*h) (by grind) (by grind) _ near
  unfold Ball at w
  grind

theorem fine (small : Near h d) (len : d.length=4) (inside : InList Inside d) :
    D.G.Fine r d := by
  have mem := Grid.tip_good d (by intro k; simp [k] at len)
  have head := D.star _ (inside _ mem)
  refine ⟨?_,?_⟩
  · intro v hv
    have k := head.1
    have y := small _ hv _ mem
    have hr := D.margin
    have hp := D.pos
    change 4*GridGeometry.sq (D.F (Grid.tip d)).point v ≤ r
    have m := TagGrid.Grid.joint
      (p:=(D.F (Grid.tip d)).point) (q:=v) (x:=Grid.tip d)
      (r:=(4:R)⁻¹*r) (by
        have e := congrArg (fun t : R => t*r) (Erdos188.OrderFacts.rule_inv_mul_cancel (show (4:R) ≠ 0 by grind))
        grind) (by
        have e := congrArg (fun t : R => t*r) (Erdos188.OrderFacts.rule_inv_mul_cancel (show (4:R) ≠ 0 by grind))
        grind)
    have e := congrArg (fun t : R => t*r) (Erdos188.OrderFacts.rule_inv_mul_cancel (show (4:R) ≠ 0 by grind))
    grind
  · apply (face_control d).imp
    intro f hf
    exact D.witness (near_sub hf.1 small) (by omega)

end Trial


omit [IsStrictOrderedRing R] in
theorem shared {test : U → P3 R → Prop} {l : List U}
    (coarse : Coarse C test l) (n : Nat) (G : Grid C)
    (valid : All G.Good (Shrink.mesh R n)) : G.Shared test l n := by
  intro u hu
  obtain ⟨p,hp⟩ := coarse u hu
  refine ⟨p,?_⟩
  apply (valid.both (Shrink.mesh_length n)).imp
  intro d h contains
  apply (G.tag_star h.1 h.2).imp
  intro f hf
  exact hf.imp (fun _ active => transfer (hp (G.pt d) contains) active)

/-- All scales of tagged simplicial data from the uniform star lemma,
the local path/disk carrier, and the actual barycentric mesh. -/
theorem realize (arch : Shrink.Arch R) (stars : Stars C) (topo : Paths C)
    {test : U → P3 R → Prop} {l : List U} (coarse : Coarse C test l) :
    Realizes C test l := by
  intro r pos
  obtain ⟨δ,h,⟨D⟩⟩ := trial_exists topo stars pos
  obtain ⟨n,fine⟩ := (Shrink.shrinking arch D.pos).some
  have all := (fine.both (Shrink.mesh_length n)).both (Shrink.mesh_inside n)
  have ok := all.imp (fun _ e => D.good e.1.1 e.1.2 e.2)
  exact ⟨n,D.G,ok,shared coarse _ _ ok,all.imp (fun _ e => D.fine e.1.1 e.1.2 e.2)⟩

/-- The local geometric input to the whole finite transfer is reduced
to stars on compact sets, plus off-contact samples and routes in a ball.
No mesh, order choice, transfer or group data are required as input. -/
theorem local_to_charge (arch : Shrink.Arch R)
    (code : Nat → U) (onto : ∀ u, ∃ n, code n=u)
    (C : Catalog A R) (test : U → P3 R → Prop) (l : List U)
    (windows : C.Windows test l) (coarse : Coarse C test l)
    (stars : Stars C) (topo : Paths C) :
    ∃ k : Kind, ∃ μ : U → Bool, Scalar (UnionOn test) (Fixed.Cut C.act test) k μ :=
  raw_to_charge arch code onto C test l windows (realize arch stars topo coarse)

end Local
end Erdos188

/-!
Connecting the mesh and the unit-state proof using one eastward chart.
Compact-open tests live directly on actual unit states; the finite mesh
uses their pullbacks to triples (x,y,slope).
-/
namespace Erdos188
namespace East

open GridGeometry TagGrid Slope Charge Incidence
open Mixed Mixed.Coordinates Mixed.Link
open Fixed (Inside OuterSide)

variable {R A U : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]


def encode (s : Root R) (p : P3 R) : State R :=
  let u := (s.root (1+p.2.2^2))⁻¹
  ((p.1,p.2.1),(u,p.2.2*u))

def project (P : State R) : P3 R := (P.1.1,P.1.2,P.2.2 * P.2.1⁻¹)

def Interior (p : P3 R) : Prop :=
  -2000 < p.1 ∧ -2000 < p.2.1 ∧ -2000 < p.2.2 ∧ p.1+p.2.1+p.2.2 < 6000

def domain (P : State R) := 0 < P.2.1 ∧ Interior (project P)

theorem unit (s : Root R) (p : P3 R) :
    0 < (encode s p).2.1 ∧ norm2 (encode s p).2 = 1 := by
  have pos : 0 < 1 + p.2.2^2 := by have := Erdos188.OrderFacts.rule_sq_nonneg (a:=p.2.2); grind
  have h := s.positive _ pos
  have e := s.square _ pos
  have cancel := Erdos188.OrderFacts.rule_inv_mul_cancel (show s.root (1+p.2.2^2) ≠ 0 by grind)
  refine ⟨Erdos188.OrderFacts.rule_inv_pos_iff.mpr h,?_⟩
  simp only [norm2,encode]
  grind

def frame (s : Root R) (p : P3 R) : Frame R :=
  ⟨p,(encode s p).2.1,(encode s p).2.2,(unit s p).1,(unit s p).2,rfl⟩

theorem project_encode (s : Root R) (p : P3 R) : project (encode s p) = p := by
  have e := (unit s p).1
  have k := Erdos188.OrderFacts.rule_inv_mul_cancel (show (encode s p).2.1 ≠ 0 by grind)
  refine Prod.ext rfl (Prod.ext rfl ?_)
  change p.2.2*(encode s p).2.1 * ((encode s p).2.1)⁻¹ = p.2.2
  grind

theorem unit_inj {P Q : State R} (hp : 0 < P.2.1) (hq : 0 < Q.2.1)
    (a : norm2 P.2 = 1) (b : norm2 Q.2 = 1) (e : project P = project Q) :
    P = Q := by
  have p := Erdos188.OrderFacts.rule_inv_mul_cancel (show P.2.1 ≠ 0 by grind)
  have q := Erdos188.OrderFacts.rule_inv_mul_cancel (show Q.2.1 ≠ 0 by grind)
  have cross : P.2.2*Q.2.1=P.2.1*Q.2.2 := by
    have m := congrArg (fun z : P3 R => z.2.2*P.2.1*Q.2.1) e
    unfold project at m
    grind
  unfold norm2 at a b
  have eq : P.2.1^2=Q.2.1^2 := by grind
  have xpos {b : R} (pos : 0 < b) := Erdos188.OrderFacts.rule_mul_pos (show 0 < P.2.1+Q.2.1 by grind) pos
  have xeq : P.2.1=Q.2.1 := by
    rcases Std.lt_trichotomy P.2.1 Q.2.1 with h|h|h
    · have z := xpos (show 0 < Q.2.1-P.2.1 by grind); grind
    · exact h
    · have z := xpos (show 0 < P.2.1-Q.2.1 by grind); grind
  have yeq : P.2.2=Q.2.2 := by grind
  unfold project at e
  have hx : P.1.1 = Q.1.1 := congrArg (fun t : P3 R => t.1) e
  have hy : P.1.2 = Q.1.2 := congrArg (fun t : P3 R => t.2.1) e
  exact Prod.ext (Prod.ext hx hy) (Prod.ext xeq yeq)

theorem encode_project (s : Root R) {P : State R} (east : 0 < P.2.1)
    (u : norm2 P.2=1) : encode s (project P) = P :=
  unit_inj (unit _ _).1 east (unit _ _).2 u (project_encode _ _)

theorem encoded_domain (s : Root R) (p : P3 R) : domain (encode s p) ↔ Interior p := by
  rw [domain,project_encode]
  exact and_iff_right (unit _ _).1

structure Lim3 (f : Nat → P3 R) (p : P3 R) : Prop where
  x : Lim (fun i => (f i).1) p.1
  y : Lim (fun i => (f i).2.1) p.2.1
  z : Lim (fun i => (f i).2.2) p.2.2

variable {p : P3 R} {P : State R} {f g : Nat → P3 R} {u : Nat → State R}

theorem project_lim (h : StateLim u P) (east : 0 < P.2.1) :
    Lim3 (fun i => project (u i)) (project P) :=
  ⟨h.x,h.y,h.w.mul (h.v.inv east)⟩

theorem Lim3.encode_lim (s : Root R) (h : Lim3 f p) :
    StateLim (fun i => encode s (f i)) (encode s p) := by
  have pos : 0 < 1 + p.2.2^2 := by have := Erdos188.OrderFacts.rule_sq_nonneg (a:=p.2.2); grind
  have a := (Lim.const 1).add h.z.square
  have b := a.root s _ (s.positive _ pos) (s.square _ pos)
  have c := b.inv (s.positive _ pos)
  exact ⟨h.x,h.y,c,h.z.mul c⟩

theorem Lim3.interior (h : Lim3 f p) (inside : Interior p) :
    Tail (fun i => Interior (f i)) :=
  (h.x.above _ inside.1).both ((h.y.above _ inside.2.1).both
    ((h.z.above _ inside.2.2.1).both (((h.x.add h.y).add h.z).below _ inside.2.2.2)))

theorem domain_open : StateOpen (domain (R:=R)) := by
  intro P hp u lim
  exact (lim.v.above _ hp.1).both ((project_lim lim hp.1).interior hp.2)

theorem avoids_wall {q : P3 R} (m : Interior q) : ¬Fixed.WallPoint q := by
  rintro ⟨i,wq⟩
  unfold Interior at m
  rcases four i with rfl|rfl|rfl|rfl <;>
    simp only [w0,w1,w2,w3] at wq <;> grind


theorem move_coord {x y r : Nat → R} {a : R} (l : Lim x a) (small : Lim r 0)
    (sq' : ∀ n, (x n-y n)^2 ≤ r n) : Lim y a := by
  intro ε e
  have ep : 0 < ε/2 := by grind
  have ep2 := Erdos188.OrderFacts.rule_sq_pos (show ε/2 ≠ 0 by grind)
  apply ((l _ ep).both (small.below _ ep2)).map
  intro n h
  have bound := sq' n
  have k := Erdos188.OrderFacts.rule_sq_nonneg (a:= x n-y n-ε/2)
  have j := Erdos188.OrderFacts.rule_sq_nonneg (a:= x n-y n+ε/2)
  by_cases h₁ : x n - y n ≥ ε/2
  · have b := Erdos188.OrderFacts.rule_mul_nonneg (show 0 ≤ x n-y n-ε/2 by grind)
      (show 0 ≤ x n-y n+ε/2 by grind)
    grind
  by_cases h₂ : x n - y n ≤ -(ε/2)
  · have b := Erdos188.OrderFacts.rule_mul_nonneg (show 0 ≤ y n-x n-ε/2 by grind)
      (show 0 ≤ y n-x n+ε/2 by grind)
    grind
  grind

theorem sq_coords {a b : P3 R} {r : R} (h : GridGeometry.sq a b ≤ r) :
    (a.1-b.1)^2 ≤ r ∧ (a.2.1-b.2.1)^2 ≤ r ∧ (a.2.2-b.2.2)^2 ≤ r := by
  have x := Erdos188.OrderFacts.rule_sq_nonneg (a:=a.1-b.1)
  have y := Erdos188.OrderFacts.rule_sq_nonneg (a:=a.2.1-b.2.1)
  have z := Erdos188.OrderFacts.rule_sq_nonneg (a:=a.2.2-b.2.2)
  unfold GridGeometry.sq at h
  grind

theorem Lim3.transfer (h : Lim3 f p) {r : Nat → R} (zero : Lim r 0)
    (near : ∀ i, GridGeometry.sq (f i) (g i) ≤ r i) : Lim3 g p :=
  ⟨move_coord h.x zero (fun i => (sq_coords (near i)).1),
   move_coord h.y zero (fun i => (sq_coords (near i)).2.1),
   move_coord h.z zero (fun i => (sq_coords (near i)).2.2)⟩

theorem Lim3.const (p : P3 R) : Lim3 (fun _ => p) p :=
  ⟨Lim.const _,Lim.const _,Lim.const _⟩

theorem Lim3.near (h : Lim3 f p) {r : R} (e : 0 < r) :
    Tail (fun n => GridGeometry.sq p (f n) < r) := by
  have q := ((((Lim.const p.1).sub h.x).square).add
    (((Lim.const p.2.1).sub h.y).square)).add (((Lim.const p.2.2).sub h.z).square)
  exact q.below _ (by grind)

theorem bounded_three (complete : Complete R) (f : Nat → P3 R)
    (h : ∀ n, Inside (f n)) : ∃ σ, Later σ ∧ ∃ p, Lim3 (fun n => f (σ n)) p := by
  have b (n) : Within 11000 0 (f n).1 ∧ Within 11000 0 (f n).2.1 ∧
      Within 11000 0 (f n).2.2 := by
    have a := h n
    unfold Inside at a
    unfold Within
    grind
  obtain ⟨s,hs,a,ha⟩ := bounded_subsequence complete _ _ (by grind) _
    (fun i => (b i).1)
  obtain ⟨t,ht,b',hb⟩ := bounded_subsequence complete _ _ (by grind) _
    (fun i => (b (s i)).2.1)
  obtain ⟨v,hv,c,hc⟩ := bounded_subsequence complete _ _ (by grind) _
    (fun i => (b (s (t i))).2.2)
  exact ⟨_,hs.comp (ht.comp hv),(a,b',c),ha.subseq (ht.comp hv),hb.subseq hv,hc⟩


/-- Sequential upper semicontinuity of the *labels*, not of the
directions. Closed locally finite label classes imply this directly. -/
def Stability (C : Catalog A R) :=
  ∀ f p, Lim3 f p → Tail (fun i => Local.Through C (f i) p)

theorem small_stars (complete : Complete R) (s : Root R) (C : Catalog A R)
    (stable : Stability C) : Local.Stars C := by
  intro r pos
  apply Classical.byContradiction
  intro bad
  let t := basicScale complete
  have pick (n : Nat) : ∃ x, Inside x ∧ ¬ ∃ F, Local.AtStar C x r (t.val n) F := by
    apply Classical.byContradiction
    intro no
    exact bad ⟨_,t.pos n,fun x h => Classical.byContradiction (fun k => no ⟨x,h,k⟩)⟩
  let a (n : Nat) := Classical.choose (pick n)
  obtain ⟨σ,late,x,lim⟩ := bounded_three complete a
    (fun i => (Classical.choose_spec (pick i)).1)
  have eq := Erdos188.OrderFacts.rule_inv_mul_cancel (show (16:R) ≠ 0 by grind)
  have e := congrArg (fun z : R => z*r) eq
  obtain ⟨N,after⟩ := lim.near (r:=(16:R)⁻¹*r) (by grind)
  let τ (n : Nat) := σ (N+n)
  have later : Later τ := late.comp (σ:=σ) (τ:=fun i => N+i) (fun i => Nat.le_add_left _ _)
  have violation (i : Nat) : ∃ q, Local.Ball (a (τ i)) (t.val (τ i)) q ∧
      ¬Local.Through C q x := by
    apply Classical.byContradiction
    intro no
    have z := after (N+i) (Nat.le_add_right _ _)
    have z' : 16*GridGeometry.sq x (a (τ i)) ≤ r := by unfold τ; grind
    exact (Classical.choose_spec (pick (τ i))).2 ⟨frame s x,z',
      fun q b => Classical.byContradiction (fun v => no ⟨q,b,v⟩)⟩
  let q (i : Nat) := Classical.choose (violation i)
  have moved : Lim3 (fun i => a (τ i)) x :=
    ⟨lim.x.subseq (σ:=fun i => N+i) (fun i => Nat.le_add_left _ _),
      lim.y.subseq (σ:=fun i => N+i) (fun i => Nat.le_add_left _ _),
      lim.z.subseq (σ:=fun i => N+i) (fun i => Nat.le_add_left _ _)⟩
  have qlim : Lim3 q x := by
    apply moved.transfer (t.null.subseq later)
    intro i
    have m : GridGeometry.sq (q i) (a (τ i)) < t.val (τ i) := (Classical.choose_spec (violation i)).1
    unfold GridGeometry.sq at m ⊢
    grind
  obtain ⟨i,hit⟩ := (stable _ _ qlim).pick
  exact (Classical.choose_spec (violation i)).2 hit

/-- A compact-open cut supported strictly in the eastward chart is
uniformly separated both from its carrier complement and from the
fixed tetrahedron's walls, in slope coordinates. -/
theorem chart_gap (complete : Complete R) (s : Root R)
    {S H : State R → Prop} (h : CompactOpenIn S H)
    (sub : ∀ q, H q → domain q) :
    ∃ r, 0 < r ∧ Cuts.Separated (fun p => S (encode s p)) (fun p => H (encode s p)) r ∧
      Fixed.Gap (fun p => H (encode s p)) r := by
  let Bad (q : P3 R) := Fixed.WallPoint q ∨ (S (encode s q) ∧ ¬H (encode s q))
  suffices ∃ r : R, 0 < r ∧ ∀ p q, H (encode s p) → Bad q → 4*r < GridGeometry.sq p q by
    obtain ⟨r,pos,away⟩ := this
    exact ⟨r,pos,fun p q hp hq nq => away p q hp (.inr ⟨hq,nq⟩),
      fun p q hp hq => by have a := away p q hp (.inl hq); grind⟩
  apply Classical.byContradiction
  intro bad
  let t := basicScale complete
  have pick (n : Nat) : ∃ z : P3 R × P3 R,
      H (encode s z.1) ∧ Bad z.2 ∧ GridGeometry.sq z.1 z.2 ≤ 4*t.val n := by
    apply Classical.byContradiction
    intro no
    refine bad ⟨_,t.pos n,?_⟩
    intro x y a b
    exact Classical.byContradiction (fun e => no ⟨(x,y),a,b,by grind⟩)
  let x (n : Nat) := (Classical.choose (pick n)).1
  let y (n : Nat) := (Classical.choose (pick n)).2
  have pick' (n) : H (encode s (x n)) ∧ Bad (y n) ∧ GridGeometry.sq (x n) (y n) ≤ 4*t.val n :=
    Classical.choose_spec (pick n)
  obtain ⟨σ,late,Q,hQ,lim⟩ := h.compact (fun i => encode s (x i)) (fun i => (pick' i).1)
  have xlim : Lim3 (fun i => x (σ i)) (project Q) := by
    simpa only [project_encode] using project_lim lim (sub Q hQ).1
  have small : Lim (fun i => 4*t.val (σ i)) 0 := by
    have l := (Lim.const 4).mul (t.null.subseq late)
    rw [show (4:R)*0=0 by grind] at l
    exact l
  have ylim := xlim.transfer (g:=fun i => y (σ i)) small (fun i => (pick' _).2.2)
  have unitQ : norm2 Q.2 = 1 :=
    (lim.v.square.add lim.w.square).unique ((Lim.const 1).same (fun _ => (unit _ _).2))
  have back := encode_project s (sub Q hQ).1 unitQ
  have base := ylim.encode_lim s
  rw [back] at base
  obtain ⟨n,a⟩ := ylim.interior (sub _ hQ).2
  let τ := fun i => n+i
  have left (i) : S (encode s (y (σ (τ i)))) ∧ ¬H (encode s (y (σ (τ i)))) :=
    (pick' _).2.1.resolve_left (avoids_wall (a _ (Nat.le_add_right _ _)))
  have after := base.subseq (σ:=τ) (fun i => Nat.le_add_left _ _)
  obtain ⟨i,yes⟩ := (h.rel _ _ after (fun i => (left i).1) hQ).pick
  exact (left i).2 yes


/-- Label zero is active at both ends, not just at the first one. -/
def Held (C : Pt R → Prop) (P : State R) (i : Nat) :=
  C (markAt P i) ∧ (i=0 → C (markAt P 8))

def HighState (C : Pt R → Prop) (P : State R) :=
  Coordinates.Carrier C [0,2,4,6,8] P ∨ Coordinates.Carrier C [1,3,5,7] P

def X (C : Pt R → Prop) (P : State R) := domain P ∧ HighState C P

def Actual (s : Root R) (cat : Catalog A R) (C : Pt R → Prop) :=
  ∀ p, ∀ i < 8, cat.act p i ↔ Held C (encode s p) i

variable {s : Root R} {cat : Catalog A R} {C O : Pt R → Prop}
  {scheme : Scheme U (State R)} {code : Nat → U}

theorem high_closed (closed : PointClosed C) : ClosedSet (HighState C) := by
  intro f p l h
  by_cases a : Tail fun i => Coordinates.Carrier C [0,2,4,6,8] (f i)
  · exact .inl ((carrier_closed closed _).event l a)
  · right
    have co (i : Nat) : ∃ j, i ≤ j ∧ Coordinates.Carrier C [1,3,5,7] (f j) := by
      apply Classical.byContradiction
      intro bad
      exact a ⟨i,fun j hj => (h j).resolve_right (fun k => bad ⟨j,hj,k⟩)⟩
    let σ := fun i => Classical.choose (co i)
    exact carrier_closed closed _ _ p
      (l.subseq (σ:=σ) (fun i => (Classical.choose_spec (co i)).1))
      (fun i => (Classical.choose_spec (co i)).2)

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem high_unit (h : HighState C P) : norm2 P.2=1 := h.elim And.left And.left

theorem actual_high (h : Actual s cat C) (p : P3 R) :
    Cuts.High cat.act p ↔ HighState C (encode s p) := by
  have label (i : Nat) (hi : i < 8) := h p i hi
  unfold Cuts.High
  rw [label 0 (by decide),label 1 (by decide),label 2 (by decide),label 3 (by decide),
    label 4 (by decide),label 5 (by decide),label 6 (by decide),label 7 (by decide)]
  simp [HighState,Coordinates.Carrier,Held,(unit s p).2]
  grind

theorem actual_carrier (h : Actual s cat C) (t : Tag) (p : P3 R) :
    Cuts.CarrierAt cat.act t p ↔ Coordinates.Carrier C (physical t) (encode s p) := by
  have inrange (i : Nat) (m : i ∈ t.word) : i < 8 := by
    obtain ⟨a,b,c,k,ab,bc,cc,_⟩ := t.legal
    rw [k] at m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    omega
  constructor
  · intro active
    refine ⟨(unit s p).2,?_⟩
    intro i hi
    rcases List.mem_append.mp hi with a|a
    · exact ((h p i (inrange i a)).mp (active i a)).1
    · by_cases m : 0 ∈ t.word
      · simp [m] at a
        subst i
        exact ((h p 0 (by decide)).mp (active 0 m)).2 rfl
      · simp [m] at a
  · intro held i hi
    apply (h p i (inrange i hi)).mpr
    refine ⟨held.2 _ (List.mem_append.mpr (.inl hi)),?_⟩
    intro e
    subst i
    exact held.2 _ (List.mem_append.mpr (.inr (by simp [hi])))

structure Tests (C : Pt R → Prop) (scheme : Scheme U (State R)) : Prop where
  set : ∀ u, CompactOpenIn (X C) (scheme.mem u)
  basis : ∀ P, X C P → ∀ V, StateOpen V → V P →
    ∃ u, scheme.mem u P ∧ ∀ Q, scheme.mem u Q → V Q

namespace Tests
variable (sys : Tests C scheme)

omit [IsStrictOrderedRing R] in
theorem tested (sys : Tests C scheme) (P : State R) :
    X C P ↔ ∃ t, scheme.mem t P := by
  constructor
  · intro x
    obtain ⟨t,mem,_⟩ := sys.basis _ x (fun _ => True)
      (fun _ _ _ _ => ⟨0,fun _ _ => trivial⟩) trivial
    exact ⟨t,mem⟩
  · rintro ⟨t,m⟩
    exact (sys.set t).inside _ m

def chart (sys : Tests C scheme) (closed : PointClosed C) : Chart scheme R where
  D := domain
  toLift := id
  dom := domain_open
  inj _ _ _ _ _ e := e
  closed := by
    intro f p hp seq on'
    exact ⟨hp,(sys.tested p).mp ⟨hp,high_closed closed f p seq
      (fun i => ((sys.tested _).mpr (on' i).2).2)⟩⟩
  testOpen := by
    intro u f p seq all hit
    exact ((sys.set u).rel _ _ seq (fun i => (sys.tested _).mpr (all i).2) hit.2).map
      (fun i m => ⟨(all i).1,m⟩)
  testCompact := by
    intro u _ f hf
    obtain ⟨σ,late,p,m,lim⟩ := (sys.set u).compact f (fun i => (hf i).2)
    exact ⟨σ,late,p,⟨((sys.set u).inside p m).1,m⟩,lim⟩
  basis := by
    intro p _ here V op vp
    obtain ⟨u,h,k⟩ := sys.basis p ((sys.tested _).mpr here) V op vp
    exact ⟨u,h,fun q m => ⟨q,((sys.set u).inside q m).1,k q m,rfl⟩⟩

end Tests

def pull (s : Root R) (scheme : Scheme U (State R)) (u : U) (p : P3 R) :=
  scheme.mem u (encode s p)

theorem recognizes (complete : Complete R) (sys : Tests C scheme)
    (closed : PointClosed C) (act : Actual s cat C) :
    (sys.chart closed).Recognizes C (Fixed.Cut cat.act (pull s scheme)) := by
  intro t _ u extension
  obtain ⟨H,compact,sub,support,covered⟩ := extension
  obtain ⟨r,pos,sep,gap⟩ := chart_gap complete s compact sub
  refine ⟨fun p => H (encode s p),r,pos,?_,gap,?_⟩
  · exact fun p q h k e => sep p q h ((actual_carrier act t q).mp k) e
  · intro p hi ca
    constructor
    · intro m
      exact support.2 _ ((sys.set u).inside _ m).1 ((actual_carrier act t p).mp ca) m
    · intro hm
      exact covered _ hm ⟨sub _ hm,(sys.tested _).mp ⟨sub _ hm,(actual_high act p).mp hi⟩⟩

theorem atlas (complete : Complete R) (sys : Tests C scheme)
    (closed : PointClosed C) (act : Actual s cat C) :
    Atlas scheme C (Fixed.Cut cat.act (pull s scheme)) := by
  intro P mem
  exact ⟨sys.chart closed,recognizes complete sys closed act,
    P,((sys.tested _).mpr mem).1,rfl⟩


def Neighborhood (cat : Catalog A R) (p : P3 R) (P : State R) :=
  domain P ∧ Local.Through cat (project P) p

theorem neighborhood_open (stable : Stability cat) (p : P3 R) :
    StateOpen (Neighborhood cat p) := by
  intro P valid f lim
  have inside := domain_open _ valid.1 _ lim
  have k := stable _ _ (project_lim lim valid.1.1)
  exact (inside.both k).map (fun _ h => ⟨h.1,fun a tag => valid.2 a (h.2 a tag)⟩)

def Subordinate (cat : Catalog A R) (scheme : Scheme U (State R)) (u : U) :=
  ∃ p, ∀ P, scheme.mem u P → Local.Through cat (project P) p

def Pack (cat : Catalog A R) (scheme : Scheme U (State R)) (l : List U) :=
  l.Nodup ∧ (∀ u ∈ l, ∀ v ∈ l, ∀ P, scheme.mem u P → scheme.mem v P → u=v) ∧
    ∀ u ∈ l, Subordinate cat scheme u

def Covered (scheme : Scheme U (State R)) (l : List U) (P : State R) : Prop :=
  ∃ u ∈ l, scheme.mem u P

section
omit [IsStrictOrderedRing R]

omit [Field R] [LinearOrder R] in
theorem trim (diff : scheme.Differences) (l : List U) (u : U) :
    ∃ v, ∀ P, scheme.mem v P ↔ scheme.mem u P ∧ ¬Covered scheme l P := by
  induction l with
  | nil =>
    exact ⟨u,fun _ => by simp [Covered]⟩
  | cons x l ih =>
    obtain ⟨v,prior⟩ := ih
    obtain ⟨w,k⟩ := diff v x
    refine ⟨w,?_⟩
    intro P
    have cover : Covered scheme (x::l) P ↔ scheme.mem x P ∨ Covered scheme l P := by
      simp [Covered]
    rw [k,prior,cover]
    grind

theorem grow (diff : scheme.Differences) {l : List U} (old : Pack cat scheme l)
    (u : U) (ok : Subordinate cat scheme u) :
    ∃ l', Pack cat scheme l' ∧ ∀ P,
      Covered scheme l' P ↔ scheme.mem u P ∨ Covered scheme l P := by
  obtain ⟨v,k⟩ := trim diff l u
  by_cases good : ∃ P, scheme.mem v P
  · obtain ⟨P,m⟩ := good
    have fresh : v ∉ l := fun h => ((k P).mp m).2 ⟨v,h,m⟩
    refine ⟨v::l,⟨List.nodup_cons.mpr ⟨fresh,old.1⟩,?_,?_⟩,?_⟩
    · intro a ha b hb Q x y
      rcases List.mem_cons.mp ha with rfl|ha₁ <;> rcases List.mem_cons.mp hb with rfl|hb₁
      · rfl
      · exact False.elim (((k Q).mp x).2 ⟨b,hb₁,y⟩)
      · exact False.elim (((k Q).mp y).2 ⟨a,ha₁,x⟩)
      · exact old.2.1 a ha₁ b hb₁ Q x y
    · intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · obtain ⟨p,hp⟩ := ok
        exact ⟨p,fun Q e => hp Q ((k Q).mp e).1⟩
      · exact old.2.2 a ha
    · intro Q
      have cover : Covered scheme (v::l) Q ↔ scheme.mem v Q ∨ Covered scheme l Q := by
        simp [Covered]
      rw [cover,k]
      grind
  · refine ⟨l,old,?_⟩
    intro P
    exact ⟨Or.inr,fun h => h.elim (fun t => Classical.byContradiction
      (fun z => good ⟨P,(k P).mpr ⟨t,z⟩⟩)) id⟩

theorem prefix_pack (cat : Catalog A R) (diff : scheme.Differences)
    (code : Nat → U) (n : Nat) :
    ∃ l, Pack cat scheme l ∧ ∀ i < n, Subordinate cat scheme (code i) →
      ∀ P, scheme.mem (code i) P → Covered scheme l P := by
  induction n with
  | zero => exact ⟨[],⟨by simp,by simp,by simp⟩,fun i hi => False.elim (by omega)⟩
  | succ n ih =>
    obtain ⟨l,good,previous⟩ := ih
    by_cases valid : Subordinate cat scheme (code n)
    · obtain ⟨l',pack,cover⟩ := grow diff good (code n) valid
      refine ⟨l',pack,?_⟩
      intro i hi e P h
      apply (cover P).mpr
      by_cases he : i=n
      · exact .inl (by subst i; exact h)
      · exact .inr (previous i (by omega) e P h)
    · refine ⟨l,good,?_⟩
      intro i hi e P h
      have neq : i ≠ n := by intro his; subst i; contradiction
      exact previous i (by omega) e P h

end

theorem central {p : P3 R} (n : ¬OuterSide p) : Inside p ∧ Interior p := by
  unfold OuterSide at n
  unfold Inside Interior
  grind

theorem interior_limit (m : ∀ n, ¬OuterSide (f n)) (lim : Lim3 f p) : Interior p := by
  unfold Interior
  unfold OuterSide at m
  refine ⟨?_,?_,?_,?_⟩
  · apply Classical.byContradiction
    intro bad
    obtain ⟨n,h⟩ := (lim.x.below (-1900) (by grind)).pick
    exact m n (.inl (by grind))
  · apply Classical.byContradiction
    intro bad
    obtain ⟨n,h⟩ := (lim.y.below (-1900) (by grind)).pick
    exact m n (.inr (.inl (by grind)))
  · apply Classical.byContradiction
    intro bad
    obtain ⟨n,h⟩ := (lim.z.below (-1900) (by grind)).pick
    exact m n (.inr (.inr (.inl (by grind))))
  · apply Classical.byContradiction
    intro bad
    obtain ⟨n,h⟩ := (((lim.x.add lim.y).add lim.z).above 5900 (by grind)).pick
    exact m n (.inr (.inr (.inr (by grind))))


theorem finite_core (complete : Complete R) (data : Tests C scheme)
    (sys : TestSpace scheme code) (closed : PointClosed C) (act : Actual s cat C)
    (stable : Stability cat) :
    ∃ l, Pack cat scheme l ∧ ∀ p, Cuts.High cat.act p → ¬OuterSide p →
      Covered scheme l (encode s p) := by
  apply Classical.byContradiction
  intro bad
  have pick (n) : ∃ p, Cuts.High cat.act p ∧ ¬OuterSide p ∧
      ∀ i<n, Subordinate cat scheme (code i) → ¬scheme.mem (code i) (encode s p) := by
    obtain ⟨l,h,hit⟩ := prefix_pack cat sys.diff code n
    apply Classical.byContradiction
    intro no
    refine bad ⟨l,h,?_⟩
    intro p high core
    apply Classical.byContradiction
    intro miss
    exact no ⟨p,high,core,fun i hi good e => miss (hit i hi good _ e)⟩
  let x (n : Nat) := Classical.choose (pick n)
  have prop (n) : Cuts.High cat.act (x n) ∧ ¬OuterSide (x n) ∧
      ∀ i<n, Subordinate cat scheme (code i) → ¬scheme.mem (code i) (encode s (x n)) :=
    Classical.choose_spec (pick n)
  obtain ⟨σ,late,p,seq⟩ := bounded_three complete x (fun n => (central (prop n).2.1).1)
  have all (n) : X C (encode s (x n)) :=
    ⟨(encoded_domain _ _).mpr (central (prop n).2.1).2,(actual_high act _).mp (prop n).1⟩
  have east := (encoded_domain s p).mpr (interior_limit (fun n => (prop (σ n)).2.1) seq)
  have lim := seq.encode_lim s
  have atp : X C (encode s p) :=
    ⟨east,high_closed closed _ _ lim (fun n => (all _).2)⟩
  have near : Neighborhood cat p (encode s p) := by
    refine ⟨east,?_⟩
    rw [project_encode]
    exact fun _ e => e
  obtain ⟨t,m,w⟩ := data.basis _ atp _ (neighborhood_open stable p) near
  obtain ⟨i,rfl⟩ := sys.onto t
  obtain ⟨N,k⟩ := (data.set _).rel _ _ lim (fun j => all (σ j)) m
  have index : i < σ (N+i+1) := by have := late (N+i+1); omega
  exact (prop _).2.2 i index ⟨p,fun _ e => (w _ e).2⟩ (k _ (by omega))

theorem choose_windows (complete : Complete R) (data : Tests C scheme)
    (sys : TestSpace scheme code) (closed : PointClosed C) (act : Actual s cat C)
    (stable : Stability cat) :
    ∃ l, cat.Windows (pull s scheme) l ∧ Local.Coarse cat (pull s scheme) l := by
  obtain ⟨l,⟨nd,sep,good⟩,cover⟩ := finite_core complete data sys closed act stable
  refine ⟨l,⟨nd,fun a ha b hb p x y => sep a ha b hb (encode s p) x y,?_⟩,?_⟩
  · intro p h miss
    apply Classical.byContradiction
    intro central'
    obtain ⟨u,hu,m⟩ := cover p h central'
    exact miss u hu m
  · intro u hu
    obtain ⟨p,k⟩ := good u hu
    refine ⟨p,?_⟩
    intro q x
    simpa only [project_encode] using k (encode s q) x

def cuts (cat : Catalog A R) (s : Root R) (scheme : Scheme U (State R)) :=
  Fixed.Cut cat.act (pull s scheme)

theorem east_scalar (complete : Complete R) (data : Tests C scheme)
    (sys : TestSpace scheme code) (closed : PointClosed C) (act : Actual s cat C)
    (stable : Stability cat) (paths : Local.Paths cat) :
    ∃ k : Kind, ∃ μ : U → Bool, Bridge.Scalar scheme.Join (cuts cat s scheme) k μ := by
  obtain ⟨l,windows,coarse⟩ := choose_windows complete data sys closed act stable
  obtain ⟨k,μ,h,add,zero⟩ := Local.local_to_charge (arch complete) code sys.onto
    cat _ l windows coarse (small_stars complete s cat stable) paths
  exact ⟨k,μ,h,fun a b c j => add a b c
    ⟨fun p => j.1 (encode s p),fun p => j.2 (encode s p)⟩,zero⟩

/-- No input atlas, grid, window partition, chart continuity, relative
cut separation, or affine-chain data; only local tests and a local carrier. -/
theorem east_branches (complete : Complete R) (data : Tests C scheme)
    (sys : TestSpace scheme code) (closed : PointClosed C) (env : UnitEnvelope C O)
    (act : Actual s cat C) (stable : Stability cat) (paths : Local.Paths cat) :
    (∃ μ, Bridge.Scalar scheme.Join (cuts cat s scheme) .even μ) ∨
    (∃ μ, Bridge.Scalar scheme.Join (cuts cat s scheme) .odd μ) ∨
    (∃ μ, Bridge.Scalar scheme.Join (cuts cat s scheme) .mixed μ ∧
      PerfectMixedPatch scheme C (cuts cat s scheme) μ) := by
  obtain ⟨k,μ,scalar⟩ := east_scalar complete data sys closed act stable paths
  cases k with
  | even => exact .inl ⟨μ,scalar⟩
  | odd => exact .inr (.inl ⟨μ,scalar⟩)
  | mixed => exact .inr (.inr ⟨μ,scalar,
      mixed_patch complete sys env closed (atlas complete data closed act) scalar⟩)

end East
end Erdos188

/-!
Spatial tags constructed from finite nets of the open red set.
The first net hitting a point, followed by a finite signature of
unit-distance tests, gives actual cap centers. Only sign tests at fixed
points of O are used; no regularity of the coloring on a curve is needed.
-/
namespace Erdos188
namespace Tags

open GridGeometry TagGrid Slope Charge Incidence East
open Mixed Mixed.Coordinates Mixed.Link

variable {R U : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

variable {C O : Pt R → Prop}

def Square (n : Nat) (p : Pt R) := Within (n:R) 0 p.1 ∧ Within (n:R) 0 p.2

def Tiny (p q : Pt R) := Within (1/20) p.1 q.1 ∧ Within (1/20) p.2 q.2

def Near (p q : Pt R) := Within (1/100) p.1 q.1 ∧ Within (1/100) p.2 q.2

theorem near_triangle {p q z w : Pt R} (a : Near p q) (b : Near p z)
    (c : Near z w) : Tiny q w := by
  unfold Near Within at a b c
  unfold Tiny Within
  grind

theorem near_square {p q : Pt R} {n : Nat} (a : Square n p) (b : Near p q) :
    Square (n+1) q := by
  unfold Square Within at a ⊢
  rw [Erdos188.OrderFacts.rule_natCast_succ]
  unfold Near Within at b
  grind

theorem tiny_hit {p q : Pt R} (a : Tiny p q) : sqd p q < 1 := by
  unfold Tiny Within at a
  have x := Erdos188.OrderFacts.rule_mul_pos (show 0 < p.1-q.1+1/20 by grind)
    (show 0 < q.1-p.1+1/20 by grind)
  have y := Erdos188.OrderFacts.rule_mul_pos (show 0 < p.2-q.2+1/20 by grind)
    (show 0 < q.2-p.2+1/20 by grind)
  unfold sqd
  grind

theorem hit_box {p q : Pt R} (a : sqd p q < 1) :
    Within 1 p.1 q.1 ∧ Within 1 p.2 q.2 := by
  have x := Erdos188.OrderFacts.rule_sq_nonneg (a:=p.1-q.1)
  have y := Erdos188.OrderFacts.rule_sq_nonneg (a:=p.2-q.2)
  have x₁ := Erdos188.OrderFacts.rule_sq_nonneg (a:=p.1-q.1-1)
  have x₂ := Erdos188.OrderFacts.rule_sq_nonneg (a:=p.1-q.1+1)
  have y₁ := Erdos188.OrderFacts.rule_sq_nonneg (a:=p.2-q.2-1)
  have y₂ := Erdos188.OrderFacts.rule_sq_nonneg (a:=p.2-q.2+1)
  unfold sqd at a
  unfold Within
  grind

theorem arch_square (complete : Complete R) (p : Pt R) :
    ∃ n : Nat, Square n p := by
  obtain ⟨n,h⟩ := arch complete (p.1^2+p.2^2+1)
  have x := Erdos188.OrderFacts.rule_sq_nonneg (a:=p.1)
  have y := Erdos188.OrderFacts.rule_sq_nonneg (a:=p.2)
  have x₁ := Erdos188.OrderFacts.rule_sq_nonneg (a:=p.1-1)
  have x₂ := Erdos188.OrderFacts.rule_sq_nonneg (a:=p.1+1)
  have y₁ := Erdos188.OrderFacts.rule_sq_nonneg (a:=p.2-1)
  have y₂ := Erdos188.OrderFacts.rule_sq_nonneg (a:=p.2+1)
  refine ⟨n,?_⟩
  unfold Square Within
  grind

def Net (C O : Pt R → Prop) (n : Nat) (L : List (Pt R)) := 
  (∀ o ∈ L, O o ∧ Square (n+1) o) ∧
  (∀ p, C p → Square n p → ∃ o ∈ L, Tiny p o)

theorem no_separated (complete : Complete R) (n : Nat) (x y : Nat → Pt R)
    (h : ∀ i, Square n (x i)) (k : ∀ i, Near (x i) (y i))
    (far : ∀ i j, i < j → ¬Tiny (x j) (y i)) : False := by
  have pos : 0 < (n:R) := by
    have z := (h 0).1
    unfold Within at z
    grind
  obtain ⟨σ,sl,p,lx⟩ := bounded_subsequence complete _ _ pos _ (fun i => (h i).1)
  obtain ⟨τ,tl,q,ly⟩ := bounded_subsequence complete _ _ pos _ (fun i => (h (σ i)).2)
  let ρ := fun i => σ (τ i)
  have close : Tail (fun i => Near (p,q) (x (ρ i))) :=
    ((lx.subseq tl) (1/100) (by grind)).both (ly (1/100) (by grind))
  obtain ⟨N,last⟩ := close
  let j := N + ρ N + 1
  have lt : ρ N < ρ j := by
    have a : j ≤ ρ j := (sl.comp tl) j
    unfold j at a ⊢
    omega
  exact far _ _ lt (near_triangle (last j (by unfold j; omega))
    (last N (Nat.le_refl _)) (k _))

theorem net_exists (complete : Complete R) (env : UnitEnvelope C O) (n : Nat) :
    ∃ L, Net C O n L := by
  apply Classical.byContradiction
  intro no
  let Good := fun L : List (Pt R) => ∀ o ∈ L, O o ∧ Square (n+1) o
  let Acc := {L : List (Pt R) // Good L}
  have choose (g : Acc) : ∃ p, C p ∧ Square n p ∧ ∀ o ∈ g.val, ¬Tiny p o := by
    apply Classical.byContradiction
    intro bad
    refine no ⟨g.val,g.property,?_⟩
    intro p cp sq
    exact Classical.byContradiction
      (fun m => bad ⟨p,cp,sq,fun o ho close => m ⟨o,ho,close⟩⟩)
  let a (g : Acc) := Classical.choose (choose g)
  have prop (g : Acc) : C (a g) ∧ Square n (a g) ∧ ∀ o ∈ g.val, ¬Tiny (a g) o :=
    Classical.choose_spec (choose g)
  have pick (g : Acc) : ∃ o, O o ∧ Near (a g) o := by
    obtain ⟨o,ho,x,y,u,v⟩ := env.dense _ (prop g).1 (1/100) (by grind)
    exact ⟨o,ho,⟨x,y⟩,⟨u,v⟩⟩
  let b (g : Acc) := Classical.choose (pick g)
  have out (g : Acc) : O (b g) ∧ Near (a g) (b g) := Classical.choose_spec (pick g)
  have step (g : Acc) : Good (b g::g.val) := by
    intro o ho
    rcases List.mem_cons.mp ho with e|e
    · subst o
      exact ⟨(out g).1,near_square (prop g).2.1 (out g).2⟩
    · exact g.property _ e
  let seq := Nat.rec (motive:=fun _ => Acc) ⟨[],by simp [Good]⟩
    (fun _ g => ⟨b g :: g.val,step g⟩)
  have after (i j : Nat) (lt : i < j) : b (seq i) ∈ (seq j).val := by
    induction (show i+1 ≤ j from lt) with
    | refl => exact .head _
    | step prev prior => exact .tail _ (prior prev)
  exact no_separated complete n (fun i => a (seq i)) (fun i => b (seq i))
    (fun i => (prop _).2.1) (fun i => (out _).2)
    (fun i j lt => (prop _).2.2 _ (after i j lt))


structure Family (C O : Pt R → Prop) where
  anchors : Nat → List (Pt R)
  valid : ∀ n, Net C O n (anchors n)

noncomputable def family (complete : Complete R) (env : UnitEnvelope C O) : Family C O :=
  ⟨fun n => Classical.choose (net_exists complete env n),
   fun n => Classical.choose_spec (net_exists complete env n)⟩

abbrev Key (R : Type) := Nat × (Pt R → Prop)

theorem least {P : Nat → Prop} (h : ∃ n, P n) :
    ∃ n, P n ∧ ∀ k < n, ¬P k := by
  suffices ∀ n, P n → ∃ m, P m ∧ ∀ k < m, ¬P k from
    h.elim this
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro p
    by_cases k : ∃ m < n, P m
    · obtain ⟨m,lt,e⟩ := k
      exact ih m lt e
    · exact ⟨n,p,fun m lt e => k ⟨m,lt,e⟩⟩

namespace Family
variable (N : Family C O) {p q : Pt R} {k j : Key R}

def Hit (n : Nat) (p : Pt R) := ∃ o ∈ N.anchors n, sqd p o < 1

def Mask (n : Nat) (p o : Pt R) := o ∈ N.anchors (n+3) ∧ sqd p o < 1

def Cell (k : Key R) (p : Pt R) := C p ∧ N.Hit k.1 p ∧
    (∀ m < k.1, ¬N.Hit m p) ∧ k.2 = N.Mask k.1 p

theorem cell_exists (complete : Complete R) (h : C p) : ∃ k, N.Cell k p := by
  have m : ∃ n, N.Hit n p := by
    obtain ⟨n,sq⟩ := arch_square complete p
    obtain ⟨o,ho,t⟩ := (N.valid n).2 p h sq
    exact ⟨n,o,ho,tiny_hit t⟩
  obtain ⟨n,a,b⟩ := least m
  exact ⟨(n,N.Mask n p),h,a,b,rfl⟩

omit [IsStrictOrderedRing R] in
theorem cell_unique (m : N.Cell k p) (n : N.Cell j p) : k=j := by
  have e : k.1=j.1 := by
    rcases Nat.lt_trichotomy k.1 j.1 with lt|eq|lt
    · exact False.elim (n.2.2.1 _ lt m.2.1)
    · exact eq
    · exact False.elim (m.2.2.1 _ lt n.2.1)
  exact Prod.ext e (m.2.2.2.trans ((congrArg (fun i => N.Mask i p) e).trans n.2.2.2.symm))

theorem inside (m : N.Cell k p) : Square (k.1+3) p := by
  obtain ⟨o,mem,h⟩ := m.2.1
  have bound := ((N.valid _).1 o mem).2
  have near := hit_box h
  unfold Square Within at bound ⊢
  unfold Within at near
  rw [Erdos188.OrderFacts.rule_natCast_succ] at bound
  rw [show k.1+3=(k.1+2)+1 by omega,Erdos188.OrderFacts.rule_natCast_succ,
      show k.1+2=(k.1+1)+1 by omega,Erdos188.OrderFacts.rule_natCast_succ,Erdos188.OrderFacts.rule_natCast_succ]
  grind

theorem width (hp : N.Cell k p) (hq : N.Cell k q) :
    p.1 - q.1 ≤ 11/10 ∧ p.2 - q.2 ≤ 11/10 := by
  obtain ⟨o,mem,near⟩ := (N.valid _).2 p hp.1 (N.inside hp)
  have a : N.Mask k.1 p o := ⟨mem,tiny_hit near⟩
  rw [←hp.2.2.2,hq.2.2.2] at a
  have b := hit_box a.2
  unfold Tiny Within at near
  unfold Within at b
  grind

end Family

theorem middle (complete : Complete R) (D : Pt R → Prop) (f : Pt R → R)
    (w : ∀ p q, D p → D q → f p - f q ≤ 11/10) :
    ∃ z, ∀ p, D p → -4 ≤ 5*(z-f p) ∧ 5*(z-f p) ≤ 4 := by
  by_cases h : ∃ p, D p
  · obtain ⟨q,hq⟩ := h
    let S := fun x => ∃ p, D p ∧ f p=x
    have leastbound : ∃ M, ∀ x, S x → x ≤ M := by
      refine ⟨f q+11/10,?_⟩
      rintro _ ⟨p,hp,rfl⟩
      have e := w _ _ hp hq
      grind
    obtain ⟨u,bound,lower⟩ := complete S ⟨_,q,hq,rfl⟩ leastbound
    refine ⟨u-11/20,?_⟩
    intro p hp
    have x := bound _ ⟨p,hp,rfl⟩
    have y : u ≤ f p + 11/10 := by
      apply Classical.byContradiction
      intro bad
      obtain ⟨y,⟨v,hv,rfl⟩,lt⟩ := lower (f p+11/10) (by grind)
      have k := w _ _ hv hp
      grind
    grind
  · exact ⟨0,fun p hp => False.elim (h ⟨p,hp⟩)⟩

namespace Family
variable (N : Family C O)

def Fits (k : Key R) (z : Pt R) :=
  ∀ p, N.Cell k p →
    -4 ≤ 5*(z.1-p.1) ∧ 5*(z.1-p.1) ≤ 4 ∧ -4 ≤ 5*(z.2-p.2) ∧ 5*(z.2-p.2) ≤ 4

theorem fits (complete : Complete R) (k : Key R) : ∃ z, N.Fits k z := by
  obtain ⟨x,a⟩ := middle complete (N.Cell k) Prod.fst (fun _ _ p q => (N.width p q).1)
  obtain ⟨y,b⟩ := middle complete (N.Cell k) Prod.snd (fun _ _ p q => (N.width p q).2)
  exact ⟨(x,y),fun p h => ⟨(a p h).1,(a p h).2,b p h⟩⟩

end Family


variable {f : Nat → Pt R} {p : Pt R}

structure PLim (f : Nat → Pt R) (p : Pt R) : Prop where
  x : Lim (fun i => (f i).1) p.1
  y : Lim (fun i => (f i).2) p.2

omit [IsStrictOrderedRing R] in
theorem PLim.closed (l : PLim f p) (cl : PointClosed C) :
    Tail (fun n => C (f n) → C p) := by
  by_cases ok : C p
  · exact ⟨0,fun _ _ _ => ok⟩
  · apply tail_of_no_subseq
    intro σ hs k
    exact ok (cl (fun n => f (σ n)) p (l.x.subseq hs) (l.y.subseq hs)
      (fun i => Classical.byContradiction (fun no => k i (fun hit => False.elim (no hit)))))

theorem PLim.sign (l : PLim f p) (env : UnitEnvelope C O) (cp : C p)
    (o : Pt R) (ho : O o) : Tail (fun n => sqd (f n) o < 1 ↔ sqd p o < 1) := by
  have z : Lim (fun i => sqd (f i) o) (sqd p o) :=
    ((l.x.sub (Lim.const o.1)).square).add ((l.y.sub (Lim.const o.2)).square)
  rcases Std.lt_trichotomy (sqd p o) 1 with x|x|x
  · exact (z.below _ x).map (fun _ m => iff_of_true m x)
  · exact False.elim (env.excludes _ _ cp ho x)
  · exact (z.above _ x).map (fun _ m => by grind)

theorem PLim.signs (l : PLim f p) (env : UnitEnvelope C O) (cp : C p)
    (L : List (Pt R)) (valid : ∀ o ∈ L, O o) :
    Tail (fun n => ∀ o ∈ L, sqd (f n) o < 1 ↔ sqd p o < 1) := by
  induction L with
  | nil => exact ⟨0,by simp⟩
  | cons a L ih =>
    apply ((l.sign env cp a (valid a (.head _))).both
      (ih (fun o m => valid o (.tail _ m)))).map
    intro i pair o mem
    rcases List.mem_cons.mp mem with e|e
    · exact e.symm ▸ pair.1
    · exact pair.2 o e

namespace Family
variable (N : Family C O)

theorem sign_test (l : PLim f p) (env : UnitEnvelope C O) (cp : C p) (j : Nat) :
    Tail (fun n => N.Hit j (f n) ↔ N.Hit j p) := by
  apply (l.signs env cp (N.anchors j) (fun o m => ((N.valid j).1 o m).1)).map
  intro n hn
  constructor
  · rintro ⟨o,m,e⟩
    exact ⟨o,m,(hn o m).mp e⟩
  · rintro ⟨o,m,e⟩
    exact ⟨o,m,(hn o m).mpr e⟩

theorem mask_test (l : PLim f p) (env : UnitEnvelope C O) (cp : C p) (j : Nat) :
    Tail (fun n => N.Mask j (f n) = N.Mask j p) := by
  apply (l.signs env cp (N.anchors (j+3)) (fun o m => ((N.valid (j+3)).1 o m).1)).map
  intro n hn
  funext o
  exact propext ⟨fun e => ⟨e.1,(hn o e.1).mp e.2⟩,fun e => ⟨e.1,(hn o e.1).mpr e.2⟩⟩

theorem stable_cell (l : PLim f p) (env : UnitEnvelope C O) {k : Key R} (cp : N.Cell k p) :
    Tail (fun n => C (f n) → N.Cell k (f n)) := by
  have past := tail_all (P:=fun j n => N.Hit j (f n) ↔ N.Hit j p) k.1
    (fun j _ => N.sign_test l env cp.1 j)
  apply (past.both ((N.sign_test l env cp.1 k.1).both (N.mask_test l env cp.1 k.1))).map
  rintro i ⟨a,b,d⟩ present
  exact ⟨present,b.mpr cp.2.1,
    fun j hj hit => cp.2.2.1 j hj ((a j hj).mp hit),cp.2.2.2.trans d.symm⟩

theorem stability (complete : Complete R) (cl : PointClosed C) (env : UnitEnvelope C O)
    (l : PLim f p) : Tail (fun n => ∀ k, N.Cell k (f n) → N.Cell k p) := by
  by_cases cp : C p
  · obtain ⟨k,w⟩ := N.cell_exists complete cp
    apply (N.stable_cell l env w).map
    intro n fixed k' b
    have eq := N.cell_unique b (fixed b.1)
    exact eq.symm ▸ w
  · exact (l.closed cl).map (fun _ h _ b => False.elim (cp (h b.1)))

end Family

theorem mark_lim {S : Nat → State R} {P : State R} (l : StateLim S P) (j : Nat) :
    PLim (fun n => markAt (S n) j) (markAt P j) :=
  ⟨l.x.add ((Lim.const (j:R)).mul l.v),l.y.add ((Lim.const (j:R)).mul l.w)⟩

theorem held_lim {S : Nat → State R} {P : State R} (l : StateLim S P) (cl : PointClosed C)
    (j : Nat) : Tail (fun n => Held C (S n) j → Held C P j) := by
  apply (((mark_lim l j).closed cl).both ((mark_lim l 8).closed cl)).map
  exact fun _ h z => ⟨h.1 z.1,fun e => h.2 (z.2 e)⟩


theorem frame_id (s : Root R) (F : Frame R) :
    encode s F.point = ((F.point.1,F.point.2.1),(F.u,F.v)) := by
  apply unit_inj (P:=encode s F.point) (Q:=((F.point.1,F.point.2.1),(F.u,F.v)))
    (unit _ _).1 F.east (unit _ _).2 F.unit
  rw [project_encode]
  have k := Erdos188.OrderFacts.rule_inv_mul_cancel (show F.u ≠ 0 by have := F.east; grind)
  have h := F.slope
  refine Prod.ext rfl (Prod.ext rfl ?_)
  change F.point.2.2=F.v*F.u⁻¹
  grind

abbrev Label (R : Type) := Nat × Key R

namespace Family
variable (N : Family C O) (s : Root R) (complete : Complete R)

def live (p : P3 R) (a : Label R) :=
  a.1 < 8 ∧ Held C (encode s p) a.1 ∧ N.Cell a.2 (markAt (encode s p) a.1)

noncomputable def center (a : Label R) : Pt R :=
  Classical.choose (N.fits complete a.2)

theorem estimate (F : Frame R) (a : Label R) (h : N.live s F.point a) :
    F.Spot Prod.fst (N.center complete) a := by
  have m := Classical.choose_spec (N.fits complete a.2) _ h.2.2
  change -4 ≤ 5*((N.center complete a).1-(markAt (encode s F.point) a.1).1) ∧
    5*((N.center complete a).1-(markAt (encode s F.point) a.1).1) ≤ 4 ∧
    -4 ≤ 5*((N.center complete a).2-(markAt (encode s F.point) a.1).2) ∧
    5*((N.center complete a).2-(markAt (encode s F.point) a.1).2) ≤ 4 at m
  rw [frame_id s F] at m
  simp only [markAt,window] at m
  unfold Frame.Spot
  have lt := h.1
  refine ⟨by omega,?_⟩
  grind

noncomputable def cat : Catalog (Label R) R where
  time := Prod.fst
  center := N.center complete
  live := N.live s
  unique _ a b x y e := by
    apply Prod.ext e
    have z := y.2.2
    rw [←e] at z
    exact N.cell_unique x.2.2 z
  estimate := N.estimate s complete

theorem actual : Actual s (N.cat s complete) C := by
  intro p i hi
  constructor
  · rintro ⟨a,h,rfl⟩
    exact h.2.1
  · intro m
    obtain ⟨k,hk⟩ := N.cell_exists complete m.1
    exact ⟨(i,k),⟨hi,m,hk⟩,rfl⟩

theorem stable (cl : PointClosed C) (env : UnitEnvelope C O) :
    Stability (N.cat s complete) := by
  intro f p seq
  have l := seq.encode_lim s
  have ok (j) : Tail (fun i =>
      ∀ a : Label R, a.1=j → N.live s (f i) a → N.live s p a) := by
    apply ((held_lim l cl j).both (N.stability complete cl env (mark_lim l j))).map
    intro i info a e m
    unfold live at m ⊢
    rw [e] at m ⊢
    exact ⟨m.1,info.1 m.2.1,info.2 _ m.2.2⟩
  apply (tail_all (P:=fun j i => ∀ a : Label R,
    a.1=j → N.live s (f i) a → N.live s p a) 8 (fun j _ => ok j)).map
  exact fun i t a live => t a.1 live.1 a rfl live

end Family

noncomputable def actualTags (complete : Complete R) (env : UnitEnvelope C O)
    (s : Root R) : Catalog (Label R) R :=
  (family complete env).cat s complete

variable {scheme : Scheme U (State R)} {code : Nat → U}

/-- No hypothesis on a tag partition or label stability remains. -/
theorem tagged_branches (complete : Complete R) (data : Tests C scheme)
    (sys : TestSpace scheme code) (closed : PointClosed C) (env : UnitEnvelope C O)
    (s : Root R) (paths : Local.Paths (actualTags complete env s)) :
    (∃ μ, Bridge.Scalar scheme.Join (cuts (actualTags complete env s) s scheme) .even μ) ∨
    (∃ μ, Bridge.Scalar scheme.Join (cuts (actualTags complete env s) s scheme) .odd μ) ∨
    (∃ μ, Bridge.Scalar scheme.Join (cuts (actualTags complete env s) s scheme) .mixed μ ∧
      PerfectMixedPatch scheme C (cuts (actualTags complete env s) s scheme) μ) :=
  east_branches complete data sys closed env ((family complete env).actual s complete)
    ((family complete env).stable s complete closed env) paths

end Tags
end Erdos188

/-!
Countability and compact-open test algebra on the actual high locus.
The test codes are constructed by recording membership on a finite
metric net at a sufficiently small scale, not by choosing a countable
dense family of charges.
-/
namespace Erdos188
namespace CompactTests

open TagGrid Slope Charge Incidence East Tags
open Mixed Mixed.Coordinates Mixed.Link
variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

variable {C O : Pt R → Prop} {p q : State R}

def Test (C : Pt R → Prop) := { H : State R → Prop //
  CompactOpenIn (HighState C) H ∧ ∀ p, H p → domain p }

def noContinuum (C : Pt R → Prop) :=
  ∀ p, X C p → ∀ B, Joined B → B p → (∀ q, B q → HighState C q) → ∀ q, B q → q=p

namespace Test

def empty (C : Pt R → Prop) : Test C :=
  ⟨fun _ => False,⟨fun _ a => False.elim a,fun _ a => False.elim (a 0),
    fun _ _ _ _ a => False.elim a⟩,fun _ a => False.elim a⟩

def holder (t : Test C) : State R → Prop := t.val

def system (C : Pt R → Prop) : Scheme (Test C) (State R) where
  mem := holder
  bit _ _ := false
  split _ b t := if b then empty C else t
  split_spec _ b t x := by
    cases b <;> simp [holder,empty]

omit [IsStrictOrderedRing R] in
theorem inside {t : Test C} (h : t.val p) : X C p :=
  ⟨t.property.2 _ h,t.property.1.inside _ h⟩

theorem bounded (h : X C p) : Close 11000 ((0,0),(0,0)) p := by
  have k := h.1.2
  unfold Interior project at k
  have u := high_unit h.2
  unfold norm2 at u
  have x := Erdos188.OrderFacts.rule_sq_nonneg (a:=p.2.1)
  have y := Erdos188.OrderFacts.rule_sq_nonneg (a:=p.2.2)
  have e := sq_bound (a:=p.2.1) (by grind)
  have f := sq_bound (a:=p.2.2) (by grind)
  unfold Close Within
  grind

omit [IsStrictOrderedRing R] in
theorem union_closed {S T : State R → Prop} (a : ClosedSet S) (b : ClosedSet T) :
    ClosedSet (fun p => S p ∨ T p) := by
  intro u p lim h
  by_cases s : Tail (fun i => S (u i))
  · exact .inl (a.event lim s)
  · right
    have co (i : Nat) : ∃ j, i ≤ j ∧ T (u j) := by
      apply Classical.byContradiction
      intro bad
      exact s ⟨i,fun j hj => (h j).resolve_right (fun k => bad ⟨j,hj,k⟩)⟩
    let σ := fun i => Classical.choose (co i)
    exact b _ _ (lim.subseq (σ:=σ) (fun i => (Classical.choose_spec (co i)).1))
      (fun i => (Classical.choose_spec (co i)).2)

theorem complement_closed (cl : PointClosed C) (t : Test C) :
    ClosedSet (fun p => HighState C p ∧ ¬t.val p) := by
  intro u p lim h
  refine ⟨high_closed cl u p lim (fun i => (h i).1),?_⟩
  intro yes
  obtain ⟨n,z⟩ := (t.property.1.rel u p lim (fun i => (h i).1) yes).pick
  exact (h n).2 z

theorem exclude (t : Test C) {s : Nat → State R} (l : StateLim s p) (n : ¬t.val p) :
    Tail (fun i => ¬t.val (s i)) := by
  apply tail_of_no_subseq
  intro σ late bad
  exact n (t.property.1.compact.closed _ _ (l.subseq late)
    (fun i => Classical.byContradiction (bad i)))

theorem differences : (system C).Differences := by
  intro a b
  let H := fun p => a.val p ∧ ¬ b.val p
  have m : CompactOpenIn (HighState C) H := by
    refine ⟨fun _ h => a.property.1.inside _ h.1,?_,?_⟩
    · apply a.property.1.compact.subset _ (fun _ e => e.1)
      intro u p l h
      refine ⟨a.property.1.compact.closed u p l (fun i => (h i).1),?_⟩
      intro hit
      obtain ⟨i,k⟩ := (b.property.1.rel u p l
        (fun i => a.property.1.inside _ (h i).1) hit).pick
      exact (h i).2 k
    · intro u p l h z
      exact (a.property.1.rel u p l h z.1).both (exclude b l z.2)
  exact ⟨⟨H,m,fun _ h => a.property.2 _ h.1⟩,fun _ => Iff.rfl⟩

theorem unions (complete : Complete R) (a b : Test C) :
    ∃ t, ∀ p, (system C).mem t p ↔ (system C).mem a p ∨ (system C).mem b p := by
  let H := fun p => a.val p ∨ b.val p
  have on' (p : State R) (h : H p) : X C p :=
    h.elim (inside (t:=a)) (inside (t:=b))
  have m : CompactOpenIn (HighState C) H := by
    refine ⟨fun p hp => (on' p hp).2,?_,?_⟩
    · exact compact_of_bounded complete
        (union_closed a.property.1.compact.closed b.property.1.compact.closed)
        _ _ (by grind) (fun p hp => bounded (on' p hp))
    · intro u p l h z
      rcases z with t|t
      · exact (a.property.1.rel u p l h t).map (fun _ e => .inl e)
      · exact (b.property.1.rel u p l h t).map (fun _ e => .inr e)
  exact ⟨⟨H,m,fun _ h => (on' _ h).1⟩,fun _ => Iff.rfl⟩

theorem compact_nest : (system C).CompactNest := by
  intro u h ne
  have down (n m : Nat) (l : n ≤ m) (q : State R)
      (hit : (u m).val q) : (u n).val q := by
    induction l with
    | refl => exact hit
    | step _ prior => exact prior (h _ q hit)
  let f := fun n => Classical.choose (ne n)
  have m (n) : (u n).val (f n) := Classical.choose_spec (ne n)
  obtain ⟨σ,late,p,_,lim⟩ := (u 0).property.1.compact f
    (fun i => down 0 i (Nat.zero_le _) _ (m i))
  refine ⟨p,?_⟩
  intro n
  exact (u n).property.1.compact.closed.event lim
    ⟨n,fun j hj => down n _ (Nat.le_trans hj (late j)) _ (m _)⟩

theorem tests (complete : Complete R) (cl : PointClosed C) (thin : noContinuum C) :
    Tests C (system C) := by
  refine ⟨?_,?_⟩
  · intro u
    refine ⟨fun _ => inside (t:=u),u.property.1.compact,?_⟩
    exact fun f p l k h => u.property.1.rel f p l (fun i => (k i).2) h
  · intro p hp V op vp
    have joined : StateOpen (fun q => domain q ∧ V q) :=
      fun _ h _ l => (domain_open _ h.1 _ l).both (op _ h.2 _ l)
    obtain ⟨H,a,b,k⟩ := tiny_cut complete (high_closed cl) hp.2
      (thin _ hp) joined ⟨hp.1,vp⟩
    exact ⟨⟨H,a,fun _ h => (k _ h).1⟩,b,fun _ h => (k _ h).2⟩

end Test

def pair (x y : Nat) := (x+y)*(x+y)+x

theorem pair_less {x y u v : Nat} (h : x+y < u+v) : pair x y < pair u v := by
  have sq := Nat.mul_le_mul (show x+y+1 ≤ u+v from h) (show x+y+1 ≤ u+v from h)
  rw [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul] at sq
  unfold pair
  omega

theorem pair_inj {x y u v : Nat} (e : pair x y=pair u v) : x=u ∧ y=v := by
  rcases Nat.lt_trichotomy (x+y) (u+v) with h|h|h
  · have a := pair_less h; omega
  · unfold pair at e; rw [h] at e; omega
  · have a := pair_less h; omega

namespace Test

def Net (C : Pt R → Prop) (r : R) (L : List (State R)) :=
  (∀ p ∈ L, X C p) ∧ ∀ q, X C q → ∃ p ∈ L, Close r p q

theorem net_exists (complete : Complete R) (C : Pt R → Prop) (r : R) (pos : 0 < r) :
    ∃ L, Net C r L := by
  apply Classical.byContradiction
  intro no
  let Acc := {L : List (State R) // ∀ q ∈ L, X C q}
  have pick (g : Acc) : ∃ p, X C p ∧ ∀ q ∈ g.val, ¬Close r q p := by
    apply Classical.byContradiction
    intro bad
    exact no ⟨_,g.property,fun p m => Classical.byContradiction
      (fun z => bad ⟨p,m,fun q h c => z ⟨q,h,c⟩⟩)⟩
  let a (g : Acc) := Classical.choose (pick g)
  have prop (g : Acc) : X C (a g) ∧ ∀ q ∈ g.val, ¬Close r q (a g) :=
    Classical.choose_spec (pick g)
  have step (g : Acc) : ∀ q ∈ a g :: g.val, X C q := by
    intro q hq
    rcases List.mem_cons.mp hq with e|e
    · exact e.symm ▸ (prop g).1
    · exact g.property _ e
  let seq := Nat.rec (motive:=fun _ => Acc) ⟨[],by simp⟩
    (fun _ g => ⟨a g :: g.val,step g⟩)
  have after (i j : Nat) (lt : i < j) : a (seq i) ∈ (seq j).val := by
    induction (show i+1 ≤ j from lt) with
    | refl => exact .head _
    | step prev prior => exact .tail _ (prior prev)
  have co := slice_compact (S:=fun _ => True) complete (fun _ _ _ _ => trivial)
    ((0,0),(0,0)) 11000 (by grind)
  obtain ⟨σ,late,p,_,lim⟩ := co (fun i => a (seq i))
    (fun _ => ⟨trivial,(bounded (prop _).1).box⟩)
  obtain ⟨n,h⟩ := lim.near (r/2) (by grind)
  let m := σ n+n+1
  have k : σ n < σ m := by
    have i := late m
    unfold m at i ⊢
    omega
  have near := (h n (Nat.le_refl _)).symm.step (h m (by unfold m; omega))
  exact (prop _).2 _ (after _ _ k) (near.widen (by grind))

theorem gap (complete : Complete R) (cl : PointClosed C) (a : Test C) :
    ∃ n, ∀ p q, X C p → X C q → Close ((basicScale complete).val n) p q →
      (a.val p ↔ a.val q) := by
  obtain ⟨r,rp,z⟩ := compact_gap complete a.property.1.compact (complement_closed cl a)
    (fun _ hit k => k.2 hit)
  obtain ⟨n,m⟩ := ((basicScale complete).null.below _ rp).pick
  refine ⟨n,?_⟩
  intro p q hp hq near
  have c := near.widen (show (basicScale complete).val n ≤ r by grind)
  exact ⟨fun h => Classical.byContradiction (fun miss => z p q h ⟨hq.2,miss⟩ c),
    fun h => Classical.byContradiction (fun miss => z q p h ⟨hp.2,miss⟩ c.symm)⟩

noncomputable def stamp (a : Test C) : List (State R) → Nat
  | [] => 0
  | p::L => by
    classical
    exact 2*stamp a L + if a.val p then 1 else 0

omit [IsStrictOrderedRing R] in
theorem stamp_eq {a b : Test C} {L : List (State R)} (h : stamp a L = stamp b L) :
    ∀ p ∈ L, a.val p ↔ b.val p := by
  classical
  induction L with
  | nil => simp
  | cons p L ih =>
    rw [stamp,stamp] at h
    have eq : stamp a L = stamp b L ∧ (a.val p ↔ b.val p) := by
      split at h <;> split at h <;> simp_all <;> omega
    intro q hq
    rcases List.mem_cons.mp hq with rfl|k
    · exact eq.2
    · exact ih eq.1 _ k

end Test


namespace Test

theorem countable (complete : Complete R) (cl : PointClosed C) :
    ∃ code : Nat → Test C, ∀ t, ∃ n, code n=t := by
  classical
  let scale := basicScale complete
  let n (a : Test C) := Classical.choose (gap complete cl a)
  let L (m : Nat) := Classical.choose (net_exists complete C (scale.val m) (scale.pos m))
  have agree (t : Test C) (p q : State R) (hp : X C p) (hq : X C q)
      (e : Close (scale.val (n t)) p q) : t.val p ↔ t.val q :=
    Classical.choose_spec (gap complete cl t) p q hp hq e
  have nets (m : Nat) : Net C (scale.val m) (L m) :=
    Classical.choose_spec (net_exists complete C (scale.val m) (scale.pos m))
  let id' (a : Test C) := pair (n a) (stamp a (L (n a)))
  have unique {a b : Test C} (eq : id' a = id' b) : a=b := by
    obtain ⟨same,key⟩ := pair_inj eq
    rw [←same] at key
    apply Subtype.ext
    funext p
    apply propext
    by_cases hp : X C p
    · obtain ⟨q,hq,e⟩ := (nets (n a)).2 p hp
      have xq := (nets _).1 q hq
      have e' : Close (scale.val (n b)) q p := by rw [←same]; exact e
      exact (agree a q p xq hp e).symm.trans ((stamp_eq key _ hq).trans (agree b q p xq hp e'))
    · exact ⟨fun x => False.elim (hp (inside (t:=a) x)),
       fun x => False.elim (hp (inside (t:=b) x))⟩
  let code (i : Nat) := if e : ∃ t, id' t = i then Classical.choose e else empty C
  refine ⟨code,?_⟩
  intro t
  refine ⟨id' t,?_⟩
  have e : ∃ a, id' a = id' t := ⟨t,rfl⟩
  unfold code
  rw [dite_eq_left e]
  exact unique (Classical.choose_spec e)

theorem space (complete : Complete R) (cl : PointClosed C) :
    ∃ code, TestSpace (system C) code := by
  obtain ⟨code,onto⟩ := countable complete cl
  exact ⟨code,onto,compact_nest,differences,unions complete⟩

end Test

def cut (complete : Complete R) (env : UnitEnvelope C O) (s : Root R) :=
  cuts (actualTags complete env s) s (Test.system C)

theorem branches (complete : Complete R) (cl : PointClosed C)
    (env : UnitEnvelope C O) (thin : noContinuum C)
    (s : Root R) (paths : Local.Paths (actualTags complete env s)) :
    (∃ μ, Bridge.Scalar (Test.system C).Join (cut complete env s) .even μ) ∨
    (∃ μ, Bridge.Scalar (Test.system C).Join (cut complete env s) .odd μ) ∨
    (∃ μ, Bridge.Scalar (Test.system C).Join (cut complete env s) .mixed μ ∧
      PerfectMixedPatch (Test.system C) C (cut complete env s) μ) := by
  obtain ⟨_,sys⟩ := Test.space complete cl
  exact tagged_branches complete (Test.tests complete cl thin) sys cl env s paths

end CompactTests
end Erdos188

/-! All three support types from the local path problem. -/
namespace Erdos188
namespace Perfect

open TagGrid Slope Charge Incidence East Tags CompactTests
open Mixed Mixed.Coordinates Mixed.Link
variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

variable {C O : Pt R → Prop} {p q : State R}

def pureSlots (k : Kind) : List Nat :=
  if k = .odd then [1,3,5,7] else [0,2,4,6,8]

theorem included (t : Tag) (k : Kind) (hk : k ≠ .mixed) (h : t.kind=k) :
    ∀ j ∈ physical t, j ∈ pureSlots k := by
  subst k
  cases t <;> first | exact (hk rfl).elim | decide

theorem pure_thin (complete : Complete R) (cl : PointClosed C)
    (env : UnitEnvelope C O) (inside : ∀ z, O z → C z)
    (k : Kind) (hk : k ≠ .mixed) (p : State R)
    (B : State R → Prop) (j : Joined B) (bp : B p)
    (sub : ∀ q, B q → Coordinates.Carrier C (pureSlots k) q) :
    ∀ q, B q → q=p := by
  intro q b
  apply Classical.byContradiction
  intro neq
  apply no_common_arms (p:=p) complete env cl inside k
  intro t h
  exact ⟨B,j,bp,⟨q,b,neq⟩,fun r u => (sub r u).1,
    fun r u i m => (sub r u).2 _ (included t k hk h i m)⟩

omit [IsStrictOrderedRing R] in
theorem open_outside {S : State R → Prop} (cl : ClosedSet S) :
    StateOpen (fun x => ¬S x) := by
  intro p n f l
  apply tail_of_no_subseq
  intro σ late bad
  exact n (cl _ _ (l.subseq late) (fun i => Classical.byContradiction (bad i)))

def Thin (S : State R → Prop) := ∀ p, ∀ B, Joined B → B p →
  (∀ q, B q → S q) → ∀ q, B q → q=p

theorem thin_union (complete : Complete R) {S T : State R → Prop}
    (cs : ClosedSet S) (ct : ClosedSet T) (ts : Thin S) (tt : Thin T) :
    Thin (fun p => S p ∨ T p) := by
  intro p B join bp sub
  by_cases allT : ∀ q, B q → T q
  · exact tt p B join bp allT
  by_cases allS : ∀ q, B q → S q
  · exact ts p B join bp allS
  obtain ⟨a,an⟩ := Classical.not_forall.mp allT
  obtain ⟨ba,n⟩ := Classical.not_imp.mp an
  obtain ⟨b,bn⟩ := Classical.not_forall.mp allS
  obtain ⟨bb,m⟩ := Classical.not_imp.mp bn
  obtain ⟨H,h,ha,k⟩ :=
    tiny_cut complete cs ((sub a ba).resolve_right n) (ts a) (open_outside ct) n
  have co : ClosedSet (fun x => S x ∧ ¬H x) := by
    intro f q l u
    refine ⟨cs f q l (fun i => (u i).1),?_⟩
    intro yes
    obtain ⟨i,y⟩ := (h.rel f q l (fun i => (u i).1) yes).pick
    exact (u i).2 y
  have u := open_outside (Test.union_closed co ct)
  have v := open_outside h.compact.closed
  exfalso
  refine join _ _ u v ?_ ?_ a b ba bb ?_ ?_
  · intro x _
    by_cases hx : H x
    · exact .inl (fun q => q.elim (fun f => f.2 hx) (k x hx))
    · exact .inr hx
  · intro x bx no nh
    exact no ((sub x bx).imp_left (fun hs => ⟨hs,nh⟩))
  · exact fun q => q.elim (fun f => f.2 ha) n
  · exact fun hb => m (h.inside _ hb)

theorem noContinuum_of_arms (complete : Complete R) (cl : PointClosed C)
    (env : UnitEnvelope C O) (inside : ∀ z, O z → C z) : noContinuum C := by
  intro p _
  exact thin_union complete (carrier_closed cl [0,2,4,6,8]) (carrier_closed cl [1,3,5,7])
    (pure_thin complete cl env inside .even (by decide))
    (pure_thin complete cl env inside .odd (by decide)) p


variable {A U : Type} {s : Root R} {cat : Catalog A R}
  {scheme : Scheme U (State R)}

theorem reads (complete : Complete R) (sys : Tests C scheme)
    (closed : PointClosed C) (act : Actual s cat C) :
    ∀ k : Kind, (sys.chart closed).ReadsKind C (Fixed.Cut cat.act (pull s scheme)) k := by
  intro _ t _ u extension
  obtain ⟨H,compact,sub,support,covered⟩ := extension
  obtain ⟨r,pos,sep,gap⟩ := chart_gap complete s compact sub
  refine ⟨fun p => H (encode s p),r,pos,?_,gap,?_⟩
  · exact fun p q h k e => sep p q h ((actual_carrier act t q).mp k) e
  · intro p hi ca
    constructor
    · intro m
      exact support.2 _ ((sys.set u).inside _ m).1 ((actual_carrier act t p).mp ca) m
    · intro hm
      exact covered _ hm ⟨sub _ hm,(sys.tested _).mp ⟨sub _ hm,(actual_high act p).mp hi⟩⟩

theorem fullAtlas (complete : Complete R) (sys : Tests C scheme)
    (closed : PointClosed C) (act : Actual s cat C) :
    FullAtlas scheme C (Fixed.Cut cat.act (pull s scheme)) := by
  intro P mem k
  exact ⟨sys.chart closed,reads complete sys closed act k,
    P,((sys.tested _).mpr mem).1,rfl⟩

/-- No assumption about tests, coordinates, carrier topology, partitions,
mesh construction, or nonvanishing survives.  Only §3's local paths
and the two closed/open envelope properties are used. -/
theorem path_perfect (complete : Complete R) (cl : PointClosed C)
    (env : UnitEnvelope C O) (inside : ∀ z, O z → C z)
    (s : Root R) (paths : Local.Paths (actualTags complete env s)) :
    ∃ k μ, Bridge.Scalar (Test.system C).Join (cut complete env s) k μ ∧
      PerfectPatch (Test.system C) C (cut complete env s) k μ := by
  obtain ⟨_,sys⟩ := Test.space complete cl
  have tests := Test.tests complete cl (noContinuum_of_arms complete cl env inside)
  have act := (family complete env).actual s complete
  have stable := (family complete env).stable s complete cl env
  obtain ⟨k,μ,scalar⟩ := east_scalar complete tests sys cl act stable paths
  exact ⟨k,μ,scalar,perfect_patch complete sys env cl inside
    (fullAtlas complete tests cl act) scalar⟩

end Perfect
end Erdos188

-- NoPaths.lean
namespace Erdos188
namespace Perfect

open TagGrid Slope Charge Incidence East Tags CompactTests
open Mixed Mixed.Coordinates Mixed.Link

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R] {C O : Pt R → Prop}

theorem no_paths (complete : Complete R) (cl : PointClosed C)
    (env : UnitEnvelope C O) (inside : ∀ z, O z → C z)
    (s : Root R) (paths : Local.Paths (actualTags complete env s)) : False := by
  obtain ⟨_,sys⟩ := Test.space complete cl
  have tests := Test.tests complete cl (noContinuum_of_arms complete cl env inside)
  have act := (family complete env).actual s complete
  obtain ⟨k,μ,scalar,perfect⟩ := path_perfect complete cl env inside s paths
  have kind := Pure.Angular.scalar_mixed complete sys env cl inside
    (fullAtlas complete tests cl act) scalar
  subst k
  obtain ⟨chart,read,⟨p,live⟩,_⟩ := perfect
  exact Mixed.Last.mixed_closed chart complete sys env cl read scalar p live


end Perfect
end Erdos188

-- ObstacleCompact.lean
/-!
Obstacle reduction for affine chains. The compact-space part uses
finite clopen hop classes at every positive scale. No transfinite choice,
Zorn lemma, second countability, or homology library is needed.
-/
namespace Erdos188
namespace Obstacle

open Mixed Mixed.Coordinates Mixed.Link
variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

variable {K H G : State R → Prop} {p q : State R}

/-- The four facts used about avoidance by finite chains. -/
structure Avoids (F : (State R → Prop) → Prop) : Prop where
  empty : F (fun _ => False)
  smaller : ∀ A B, (∀ x, A x → B x) → F B → F A
  thicken : ∀ A, F A → ∃ U, StateOpen U ∧ (∀ x, A x → U x) ∧ F U
  join : ∀ A B, CompactSet A → CompactSet B → (∀ x, A x → B x → False) →
    F A → F B → F (fun x => A x ∨ B x)

variable {F : (State R → Prop) → Prop} {r : R}

 
theorem union_compact (co : CompactSet K) (a : CompactSet G) (b : CompactSet H)
    (l : ∀ x, G x → K x) (m : ∀ x, H x → K x) :
    CompactSet (fun x => G x ∨ H x) :=
  co.subset (CompactTests.Test.union_closed a.closed b.closed)
    (fun x h => h.elim (l x) (m x))

theorem reach_sym (d : Reach K p r q) : Reach K q r p := by
  induction d with
  | here h => exact .here h
  | hop path e s ih => exact (Reach.hop (.here e) path.mem s.symm).join ih

def Group (K : State R → Prop) (r : R) (L : List (State R)) (x : State R) :=
  ∃ p ∈ L, Reach K p r x

theorem group_solution (a : Avoids F) (co : CompactSet K) (rp : 0 < r)
    (all : ∀ p, K p → F (Reach K p r))
    (L : List (State R)) (inK : ∀ p ∈ L, K p) :
    CompactSet (Group K r L) ∧ F (Group K r L) := by
  induction L with
  | nil =>
    refine ⟨fun _ h => ?_,a.smaller _ _ ?_ a.empty⟩
    · obtain ⟨p,k,_⟩ := h 0
      cases k
    · rintro x ⟨p,k,_⟩
      cases k
  | cons p L ih =>
    obtain ⟨cp,fp⟩ := ih (fun _ m => inK _ (.tail _ m))
    have hit : K p := inK p (.head _)
    have cr : CompactSet (Reach K p r) := Reach.compact co rp
    have g : Group K r (p::L) = fun x => Reach K p r x ∨ Group K r L x := by
      funext x
      apply propext
      constructor
      · rintro ⟨q,m,h⟩
        rcases List.mem_cons.mp m with e|e
        · exact .inl (e ▸ h)
        · exact .inr ⟨q,e,h⟩
      · rintro (h|⟨q,m,h⟩)
        · exact ⟨p,.head _,h⟩
        · exact ⟨q,.tail _ m,h⟩
    rw [g]
    refine ⟨union_compact co cr cp (fun _ h => h.mem) ?_,?_⟩
    · rintro _ ⟨_,_,h⟩
      exact h.mem
    by_cases inside : Group K r L p
    · obtain ⟨q,m,s⟩ := inside
      exact a.smaller _ _ (fun x h => h.elim (fun e => ⟨q,m,s.join e⟩) id) fp
    · apply a.join _ _ cr cp _ (all _ hit) fp
      rintro x e ⟨q,m,s⟩
      exact inside ⟨q,m,s.join (reach_sym e)⟩


def Net (K : State R → Prop) (r : R) (L : List (State R)) :=
  (∀ p ∈ L, K p) ∧ ∀ q, K q → ∃ p ∈ L, Close r p q

theorem net_exists (co : CompactSet K) (r : R) (pos : 0 < r) :
    ∃ L, Net K r L := by
  apply Classical.byContradiction
  intro no
  let Acc := {L : List (State R) // ∀ q ∈ L, K q}
  have pick (g : Acc) : ∃ p, K p ∧ ∀ q ∈ g.val, ¬Close r q p := by
    apply Classical.byContradiction
    intro bad
    exact no ⟨_,g.property,fun p m => Classical.byContradiction
      (fun z => bad ⟨p,m,fun q h c => z ⟨q,h,c⟩⟩)⟩
  let a (g : Acc) := Classical.choose (pick g)
  have prop (g : Acc) : K (a g) ∧ ∀ q ∈ g.val, ¬Close r q (a g) :=
    Classical.choose_spec (pick g)
  have step (g : Acc) : ∀ q ∈ a g :: g.val, K q := by
    intro q hq
    rcases List.mem_cons.mp hq with e|e
    · exact e.symm ▸ (prop g).1
    · exact g.property _ e
  let seq := Nat.rec (motive:=fun _ => Acc) ⟨[],by simp⟩
    (fun _ g => ⟨a g :: g.val,step g⟩)
  have after (i j : Nat) (lt : i < j) : a (seq i) ∈ (seq j).val := by
    induction (show i+1 ≤ j from lt) with
    | refl => exact .head _
    | step prev prior => exact .tail _ (prior prev)
  obtain ⟨σ,late,p,_,lim⟩ := co (fun i => a (seq i))
    (fun _ => (prop _).1)
  obtain ⟨n,h⟩ := lim.near (r/2) (by grind)
  let m := σ n+n+1
  have k : σ n < σ m := by
    have i := late m
    unfold m at i ⊢
    omega
  have near := (h n (Nat.le_refl _)).symm.step (h m (by unfold m; omega))
  exact (prop _).2 _ (after _ _ k) (near.widen (by grind))


theorem by_classes (a : Avoids F) (co : CompactSet K) (rp : 0 < r)
    (all : ∀ p, K p → F (Reach K p r)) : F K := by
  obtain ⟨L,l,net⟩ := net_exists co r rp
  refine a.smaller K (Group K r L) ?_ (group_solution a co rp all L l).2
  intro x hx
  obtain ⟨p,hp,m⟩ := net x hx
  exact ⟨p,hp,(Reach.here (l p hp)).hop hx m⟩

/-- Every obstruction contains a nonempty connected compact obstruction.
In fact an entire hop-limit component still obstructs. -/
theorem component (complete : Complete R) (a : Avoids F)
    (co : CompactSet K) (bad : ¬F K) : ∃ p, K p ∧ ¬F (ClassAt K p) := by
  let t := basicScale complete
  have pick n : ∃ p, K p ∧ ¬F (Reach K p (t.val n)) := by
    apply Classical.byContradiction
    intro no
    exact bad (by_classes a co (t.pos n)
      (fun p kp => Classical.byContradiction (fun b => no ⟨p,kp,b⟩)))
  let f := fun n => Classical.choose (pick n)
  have spec n : K (f n) ∧ ¬F (Reach K (f n) (t.val n)) := Classical.choose_spec (pick n)
  obtain ⟨σ,late,p,kp,lim⟩ := co f (fun i => (spec i).1)
  refine ⟨p,kp,?_⟩
  intro yes
  obtain ⟨U,u,sub,good⟩ := a.thicken _ yes
  obtain ⟨r,rp,low⟩ := reach_inside complete co u sub
  obtain ⟨n,d,small⟩ := ((lim.near _ rp).both
    ((t.null.subseq late).below _ rp)).pick
  apply (spec (σ n)).2
  exact a.smaller _ U (fun q h => low q
    (((Reach.here kp).hop (spec _).1 d).join (h.widen (by grind)))) good

theorem compact_obstacle (complete : Complete R) (a : Avoids F) (co : CompactSet K)
    (small : ∀ H, CompactSet H → Joined H → (∃ p, H p) →
      (∀ p, H p → K p) → F H) : F K := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨p,kp,no⟩ := component complete a co bad
  exact no (small _ (ClassAt.compact co) (ClassAt.connected complete co kp)
    ⟨p,fun _ _ => .here kp⟩ (fun _ h => h.mem))

end Obstacle
end Erdos188

-- ObstacleAffine.lean
/-!
Affine fillings.  Witnessing closed convex sets replace convex hulls:
they are preserved by subdivision and may be intersected when merging
two fillings. This handles repeated vertices and mod-two cancellation.
-/
namespace Erdos188
namespace Obstacle

open Chain Charge GridGeometry Shrink
open Mixed Mixed.Coordinates Mixed.Link
open Mixed.Coordinates (Close)


variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

variable {K H G : State R → Prop} {p q : State R}
variable {D B : P3 R → Prop} {x y z : P3 R} {r d : R} {s t : List (P3 R)}
  {k : Nat} {c u v : Chain (P3 R)}


def rep (x : P3 R) : State R := ((x.1,x.2.1),(x.2.2,0))
def xyz (p : State R) : P3 R := (p.1.1,p.1.2,p.2.1)

def blend (a : R) (x y : P3 R) := plus (times a x) (times (1-a) y)
def Convex (D : P3 R → Prop) :=
  ∀ x, D x → ∀ y, D y → ∀ a, 0 ≤ a → a ≤ 1 → D (blend a x y)

omit [IsStrictOrderedRing R] in
theorem Convex.both (h : Convex D) (g : Convex B) :
    Convex (fun x => D x ∧ B x) :=
  fun x a y b t l r => ⟨h x a.1 y b.1 t l r,g x a.2 y b.2 t l r⟩

theorem blend_mean (x : P3 R) (ne : s ≠ []) :
    mean (x::s) = blend ((s.length:R)+1)⁻¹ x (mean s) := by
  have e := Erdos188.OrderFacts.rule_inv_mul_cancel (len_nonzero (R:=R) ne)
  have h := len_pos (R:=R) ne
  have f := Erdos188.OrderFacts.rule_inv_mul_cancel (show (s.length:R)+1 ≠ 0 by grind)
  unfold blend mean
  simp only [pointsum, List.length_cons, Erdos188.OrderFacts.rule_natCast_succ,plus,times]
  have scalar : ((s.length:R)+1)⁻¹ = (1-((s.length:R)+1)⁻¹)*(s.length:R)⁻¹ := by
    have g := congrArg (fun a : R => a*(s.length:R)⁻¹) f
    grind
  apply Prod.ext
  · simp only
    grind
  · apply Prod.ext <;> simp only <;> grind

theorem Convex.mean_in (h : Convex D) (m : InList D s) (ne : s ≠ []) : D (mean s) := by
  induction s with
  | nil => contradiction
  | cons x s ih =>
    by_cases empty : s = []
    · subst s
      have eq : mean [x] = x := by
        unfold mean
        simp only [pointsum, List.length_cons, List.length_nil,plus,times,
          Erdos188.OrderFacts.rule_natCast_succ,Erdos188.OrderFacts.rule_natCast_zero]
        apply Prod.ext
        · simp only
          grind
        · apply Prod.ext <;> simp only <;> grind
      rw [eq]
      exact m x (.head _)
    · rw [blend_mean x empty]
      have p := len_pos (R:=R) empty
      have g := Erdos188.OrderFacts.rule_inv_mul_cancel (show (s.length:R)+1 ≠ 0 by grind)
      have l := Erdos188.OrderFacts.rule_inv_pos_iff.mpr (show 0 < (s.length:R)+1 by grind)
      have u := Erdos188.OrderFacts.rule_mul_nonneg (show 0 ≤ (s.length:R) by grind)
        (show 0 ≤ ((s.length:R)+1)⁻¹ by grind)
      exact h x (m _ (.head _)) _ (ih (fun y hy => m _ (.tail _ hy)) empty) _ (by grind) (by grind)

theorem Convex.flag (h : Convex D) (m : InList D s) (f : Flag mean s t) :
    InList D t := by
  intro y hy
  obtain ⟨b,i,n,rfl⟩ := f.vertex hy
  exact h.mean_in (fun _ e => m _ (i.subset e)) n

theorem Convex.refined (h : Convex D) (l : Layer k c) (m : All (InList D) c) (n : Nat) :
    All (InList D) (refineN mean k n c) := by
  induction n with
  | zero => exact m
  | succ n ih =>
    apply (All.both (l.refine mean n) ih).linear
    intro b y
    exact (sd_flag mean b k y.1).imp (fun _ f => h.flag y.2 f)


/-- Cells and their convex witnesses. The ambient domain need not be
closed; a compact obstacle is considered in the four-coordinate metric. -/
def Safe (D : P3 R → Prop) (K : State R → Prop) (k : Nat) (s : List (P3 R)) :=
  s.length=k ∧ InList D s ∧ ∃ B : State R → Prop, ClosedSet B ∧
    Convex (fun x => B (rep x)) ∧ InList (fun x => B (rep x)) s ∧ (∀ p, B p → K p → False)

omit [IsStrictOrderedRing R] in
theorem Safe.less (h : Safe D K k s) (j : ∀ p, H p → K p) : Safe D H k s := by
  obtain ⟨l,m,V,a,b,n,d⟩ := h
  exact ⟨l,m,V,a,b,n,fun p v u => d p v (j p u)⟩

omit [IsStrictOrderedRing R] in
theorem Safe.both (h : Safe D K k s) (g : Safe D H k s) :
    Safe D (fun p => K p ∨ H p) k s := by
  obtain ⟨l,m,V,a,b,n,d⟩ := h
  obtain ⟨_,_,W,A,B,N,E⟩ := g
  exact ⟨l,m,fun p => V p ∧ W p,fun f p l h =>
      ⟨a _ _ l (fun i => (h i).1),A _ _ l (fun i => (h i).2)⟩,
    b.both B,fun x z => ⟨n x z,N x z⟩,fun p v u =>
      u.elim (d p v.1) (E p v.2)⟩

omit [IsStrictOrderedRing R] in
theorem Safe.smaller (h : Safe D K k s) (sub : t.Sublist s) :
    Safe D K t.length t := by
  obtain ⟨_,m,V,a,b,n,d⟩ := h
  exact ⟨rfl,fun _ e => m _ (sub.subset e),V,a,b,fun _ e => n _ (sub.subset e),d⟩

omit [IsStrictOrderedRing R] in
theorem Safe.faces (h : Safe D K (k+1) s) : All (Safe D K k) (Chain.faces s) := by
  apply (face_control s).imp
  intro t ht
  have e := Nat.succ.inj (ht.2.symm.trans h.1)
  exact e ▸ h.smaller ht.1

theorem Safe.flag (dc : Convex D) (h : Safe D K k s) (st : Flag mean s t) :
    Safe D K k t := by
  obtain ⟨l,m,V,a,b,n,d⟩ := h
  exact ⟨st.length.trans l,dc.flag m st,V,a,b,b.flag n st,d⟩

theorem safe_refined (dc : Convex D) (u : Chain (P3 R))
    (h : All (Safe D K k) u) (n : Nat) : All (Safe D K k) (refineN mean k n u) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    apply ih.linear
    intro s hs
    exact (sd_flag mean s k hs.1).imp (fun _ flag => hs.flag dc flag)

omit [IsStrictOrderedRing R] in
theorem safe_thick (h : All (Safe D K k) c) :
    ∃ U : State R → Prop, StateOpen U ∧ (∀ p, K p → U p) ∧ All (Safe D U k) c := by
  induction c with
  | zero =>
    exact ⟨fun _ => True,fun _ _ _ _ => ⟨0,fun _ _ => trivial⟩,fun _ _ => trivial,trivial⟩
  | gen s =>
    obtain ⟨l,m,V,a,b,n,d⟩ := h
    exact ⟨fun p => ¬V p,Perfect.open_outside a,fun p u v => d p v u,l,m,V,a,b,n,
      fun _ v nv => nv v⟩
  | sum c e ih ig =>
    obtain ⟨U,o,s,j⟩ := ih h.1
    obtain ⟨V,t,u,w⟩ := ig h.2
    exact ⟨fun p => U p ∧ V p,fun p m f l => (o p m.1 f l).both (t p m.2 f l),
      fun p k => ⟨s p k,u p k⟩,
      j.imp (fun _ g => g.less (fun _ h => h.1)),w.imp (fun _ g => g.less (fun _ h => h.2))⟩


def Scores (d : R) (x : P3 R) := ∀ i : Fin 4, -d ≤ w x i ∧ w x i ≤ d

theorem point_bound (x : P3 R) : ∃ d, 0<d ∧ Scores d x := by
  have single (a : R) : ∃ d : R, 0 < d ∧ -d ≤ a ∧ a ≤ d := by
    by_cases h : 0 ≤ a
    · exact ⟨a+1,by grind⟩
    · exact ⟨1-a,by grind⟩
  obtain ⟨a,h⟩ := single (w x 0)
  obtain ⟨b,k⟩ := single (w x 1)
  obtain ⟨c,l⟩ := single (w x 2)
  obtain ⟨d,m⟩ := single (w x 3)
  refine ⟨a+b+c+d,by grind,?_⟩
  intro i
  rcases four i with rfl|rfl|rfl|rfl <;> grind

theorem Scores.up (h : Scores r x) (m : r ≤ d) : Scores d x := by
  intro i
  have := h i
  grind

theorem list_bound (s : List (P3 R)) : ∃ d, 0 < d ∧ InList (Scores d) s := by
  induction s with
  | nil => exact ⟨1,by grind,by intro p h; cases h⟩
  | cons x s ih =>
    obtain ⟨a,h,m⟩ := point_bound x
    obtain ⟨b,k,n⟩ := ih
    refine ⟨a+b,by grind,?_⟩
    intro y u
    rcases List.mem_cons.mp u with e|e
    · exact e.symm ▸ m.up (by grind : a ≤ a+b)
    · exact (n _ e).up (by grind)

theorem chain_bound (c : Chain (P3 R)) :
    ∃ d, 0 < d ∧ All (InList (Scores d)) c := by
  induction c with
  | zero => exact ⟨1,by grind,trivial⟩
  | gen s => exact list_bound s
  | sum c e ih ie =>
    obtain ⟨a,h,m⟩ := ih
    obtain ⟨b,k,n⟩ := ie
    exact ⟨a+b,by grind,m.imp (fun _ s x u => (s x u).up (by grind)),
      n.imp (fun _ s x u => (s x u).up (by grind))⟩

theorem flag_shrink {a b : R} (pos : 0 ≤ a) (e : 4*b=3*a) (h : Width a s)
    (len : s.length ≤ 4) (flag : Flag mean s t) : Width b t := by
  intro i x hx y hy
  let rel := fun p q : P3 R => w p i - w q i ≤ b ∧ w q i - w p i ≤ b
  have all (u v : List (P3 R)) (uv : u.Sublist v) (vs : v.Sublist s)
      (ne : u ≠ []) : rel (mean u) (mean v) := by
    have m := nested ne uv (Nat.le_trans vs.length_le len) pos
      (fun j p hp q hq => h j p (vs.subset hp) q (vs.subset hq)) i
    unfold rel
    grind
  exact (flag.edge rel (fun _ _ hit => ⟨hit.2,hit.1⟩) all hx hy).1

theorem shrinks (complete : Complete R) (l : Layer k c) (cap : k ≤ 4)
    (rp : 0 < r) : Eventually (fun n => All (Width r) (refineN mean k n c)) := by
  obtain ⟨d,dp,h⟩ := chain_bound c
  have bound (n) : All (Width (scale R n*d)) (refineN mean k n c) := by
    induction n with
    | zero =>
      apply h.imp
      intro s e i x a y b
      have u := e x a i
      have v := e y b i
      rw [scale]
      grind
    | succ n ih =>
      apply (All.both (l.refine mean n) ih).linear
      intro s e
      have t := Erdos188.OrderFacts.rule_mul_pos (scale_pos (R:=R) n) dp
      have m := congrArg (fun x => x*d) (scale_step (R:=R) n)
      exact (sd_flag mean s k e.1).imp (fun _ f => flag_shrink (by grind)
        (by grind) e.2 (Nat.le_trans (Nat.le_of_eq e.1) cap) f)
  apply (scale_eventual (arch complete)
    (Erdos188.OrderFacts.rule_mul_pos rp (Erdos188.OrderFacts.rule_inv_pos_iff.mpr dp))).imp
  intro n h
  have u := (Erdos188.OrderFacts.rule_lt_mul_inv_iff_mul_lt _ _ dp).mp h
  exact (bound n).imp (fun s hs i x hx y hy => by have := hs i x hx y hy; grind)


theorem band_blend {x y z a : R} (h : Band r x y) (g : Band r x z)
    (l : 0 ≤ a) (u : a ≤ 1) : Band r x (a*y+(1-a)*z) := by
  unfold Band at *
  have p := Erdos188.OrderFacts.rule_mul_nonneg l (show 0 ≤ y-(x-r) by grind)
  have q := Erdos188.OrderFacts.rule_mul_nonneg (show 0 ≤ 1-a by grind) (show 0 ≤ z-(x-r) by grind)
  have s := Erdos188.OrderFacts.rule_mul_nonneg l (show 0 ≤ x+r-y by grind)
  have t := Erdos188.OrderFacts.rule_mul_nonneg (show 0 ≤ 1-a by grind) (show 0 ≤ x+r-z by grind)
  grind

theorem box_convex (p : State R) (r : R) : Convex (fun x => InBox r p (rep x)) := by
  intro x u y v a l e
  exact ⟨band_blend u.1 v.1 l e,band_blend u.2.1 v.2.1 l e,
    band_blend u.2.2.1 v.2.2.1 l e,u.2.2.2⟩

theorem width_box (h : Width r s) (hx : x ∈ s) (hy : y ∈ s) :
    InBox (r/3) (rep x) (rep y) := by
  have a := h 1 x hx y hy
  have b := h 2 x hx y hy
  have c := h 3 x hx y hy
  have i := h 1 y hy x hx
  have j := h 2 y hy x hx
  have k := h 3 y hy x hx
  simp only [w1,w2,w3] at a b c i j k
  unfold InBox Band rep
  grind

theorem one_side (rp : 0 < r)
    (gap : ∀ p q, K p → H q → ¬Coordinates.Close r p q)
    (l : s.length=k+1) (h : Width r s) (m : InList D s) :
    All (Safe D K k) (faces s) ∨ All (Safe D H k) (faces s) := by
  obtain ⟨x,hx⟩ : ∃ x, x ∈ s := by
    cases s with
    | nil => simp at l
    | cons x s => exact ⟨x,.head _⟩
  let B := InBox (r/3) (rep x)
  have b : InList (fun y => B (rep y)) s := fun y hy => width_box h hx hy
  by_cases miss : ∀ p, B p → K p → False
  · exact .inl (Safe.faces ⟨l,m,B,box_closed _ _,box_convex _ _,b,miss⟩)
  · obtain ⟨p,u⟩ := Classical.not_forall.mp miss
    have z : B p := Classical.byContradiction fun n => u (fun m => (n m).elim)
    have v : K p := Classical.byContradiction fun n => u (fun _ m => n m)
    right
    apply Safe.faces
    refine ⟨l,m,B,box_closed _ _,box_convex _ _,b,?_⟩
    intro q y e
    apply gap p q v e
    unfold B InBox Band at z y
    unfold Coordinates.Close Within
    grind

theorem separate (complete : Complete R) (dc : Convex D) (dx : D x)
    (cap : k ≤ 2) (co : CompactSet K) (ch : ClosedSet H)
    (dis : ∀ p, K p → H p → False)
    (hu : All (Safe D K (k+1)) u) (hv : All (Safe D H (k+1)) v) :
    ∃ (p : P3 R) (m : Nat), All (fun s =>
      All (Safe D K (k+1)) (faces s) ∨ All (Safe D H (k+1)) (faces s))
      (refineN mean (k+2) m (cone p ((Chain.sum (u) (v))))) := by
  obtain ⟨r,rp,gap⟩ := compact_gap complete co ch dis
  have l : Layer (k+1) ((Chain.sum (u) (v))) := ⟨hu.imp (fun _ h => h.1),hv.imp (fun _ h => h.1)⟩
  have m : All (InList D) ((Chain.sum (u) (v))) :=
    ⟨hu.imp (fun _ h => h.2.1),hv.imp (fun _ h => h.2.1)⟩
  have i : All (InList D) (cone x ((Chain.sum (u) (v)))) := by
    apply m.cone
    intro s z y a
    rcases List.mem_cons.mp a with e|e
    · exact e.symm ▸ dx
    · exact z _ e
  obtain ⟨n,w⟩ := (shrinks complete (l.prepend x) (by omega) rp).some
  refine ⟨x,n,?_⟩
  apply (All.both ((l.prepend x).refine mean n) (All.both w (dc.refined (l.prepend x) i n))).imp
  exact fun _ h => one_side rp gap h.1 h.2.1 h.2.2


def Solution (D : P3 R → Prop) (k : Nat) (c : Chain (P3 R)) (K : State R → Prop) :=
  Fills mean k c (Safe D K (k+1))

theorem solves (complete : Complete R) (dc : Convex D) (dx : D x)
    (cap : k ≤ 2) (l : Layer k c) (m : All (InList D) c) (cycle : (Chain.Same (bd c) (zero))) :
    Avoids (Solution D k c) := by
  constructor
  · refine ⟨0,cone x c,?_,cone_fill _ cycle⟩
    apply (All.both l m).cone
    intro s h
    refine ⟨congrArg Nat.succ h.1,?_,fun _ => True,fun _ _ _ _ => trivial,
      fun _ _ _ _ _ _ _ => trivial,fun _ _ => trivial,fun _ _ e => e⟩
    intro y u
    rcases List.mem_cons.mp u with e|e
    · exact e.symm ▸ dx
    · exact h.2 _ e
  · rintro A B sub ⟨n,u,h,e⟩
    exact ⟨n,u,h.imp (fun _ a => a.less sub),e⟩
  · rintro A ⟨n,u,h,e⟩
    obtain ⟨U,o,sub,good⟩ := safe_thick h
    exact ⟨U,o,sub,n,u,good,e⟩
  · intro A B ca cb dis sa sb
    obtain ⟨n,u,h,e⟩ := merge_fillings mean k c (safe_refined dc) (safe_refined dc)
      (fun _ _ a b => separate complete dc dx cap ca cb.closed dis a b) sa sb
    exact ⟨n,u,h.imp (fun _ v => v.1.both v.2),e⟩

/-- Affine chain obstacle principle in dimension 3 for zero- and
one-cycles; all hypotheses, including optional degeneracies, are explicit. -/
theorem reduce_to_connected (complete : Complete R) (dc : Convex D) (dx : D x)
    (cap : k ≤ 2) (l : Layer k c) (m : All (InList D) c) (cycle : (Chain.Same (bd c) (zero)))
    (co : CompactSet K)
    (small : ∀ H, CompactSet H → Joined H → (∃ p, H p) →
      (∀ p, H p → K p) → Solution D k c H) : Solution D k c K :=
  compact_obstacle complete (solves complete dc dx cap l m cycle) co small

end Obstacle
end Erdos188
