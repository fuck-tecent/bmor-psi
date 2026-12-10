import Mathlib
import Conjectures.Cuts.Task3b988bfb9a3e2806b0548bb9.T08.CoreEval2

section
namespace O08DFourier
open Finset

/-! ### Part B: Fast `ZMod (2^N)` computation engine with strict `bind` & `chain7` -/

section NatEngine

def md (N x : ℕ) : ℕ := Nat.land x (Nat.sub (Nat.shiftLeft 1 N) 1)
def sb (N a b : ℕ) : ℕ := Nat.add a (Nat.sub (Nat.shiftLeft 1 N) (md N b))

theorem md_eq (N x : ℕ) : md N x = x % 2 ^ N := by
  change x &&& ((1 <<< N) - 1) = _
  rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]

theorem md_lt (N x : ℕ) : md N x < 2 ^ N := by
  rw [md_eq]; exact Nat.mod_lt _ (Nat.two_pow_pos N)

theorem pow_cast_zero {N M : ℕ} (hM : M ∣ 2 ^ N) : ((2 ^ N : ℕ) : ZMod M) = 0 :=
  (ZMod.natCast_eq_zero_iff _ _).mpr hM

theorem md_cast {N M : ℕ} (hM : M ∣ 2 ^ N) (x : ℕ) : ((md N x : ℕ) : ZMod M) = x := by
  conv_rhs => rw [← Nat.mod_add_div x (2 ^ N)]
  rw [md_eq, Nat.cast_add, Nat.cast_mul, pow_cast_zero hM, zero_mul, add_zero]

theorem sb_cast {N M : ℕ} (hM : M ∣ 2 ^ N) (a b : ℕ) : ((sb N a b : ℕ) : ZMod M) = a - b := by
  have hle : md N b ≤ 1 <<< N := by rw [Nat.one_shiftLeft]; exact (md_lt N b).le
  change ((a + ((1 <<< N) - md N b) : ℕ) : ZMod M) = _
  rw [Nat.cast_add, Nat.cast_sub hle, md_cast hM, Nat.one_shiftLeft, pow_cast_zero hM]
  ring

structure Ops (X : Type) where
  add : X → X → X
  neg : X → X
  sub : X → X → X
  mul : X → X → X
  sq : X → X
  red : X → X
  bind : {α : Type} → X → (X → α) → α

structure Good {X Y : Type} [CommRing Y] (o : Ops X) (c : X → Y) : Prop where
  add : ∀ x y, c (o.add x y) = c x + c y
  neg : ∀ x, c (o.neg x) = - c x
  sub : ∀ x y, c (o.sub x y) = c x - c y
  mul : ∀ x y, c (o.mul x y) = c x * c y
  sq : ∀ x, c (o.sq x) = c x * c x
  red : ∀ x, c (o.red x) = c x
  bind : ∀ {α : Type} (x : X) (f : X → α), o.bind x f = f x

def natOps (N : ℕ) : Ops ℕ where
  add a b := Nat.add a b
  neg a := sb N 0 a
  sub a b := sb N a b
  mul a b := md N (Nat.mul (md N a) (md N b))
  sq a := O08DLanes.bindN (md N a) fun z => md N (Nat.mul z z)
  red a := md N a
  bind x f := O08DLanes.bindN x f

def prodOps {X Y : Type} (o : Ops X) (p : Ops Y) : Ops (X × Y) where
  add x y := (o.add x.1 y.1, p.add x.2 y.2)
  neg x := (o.neg x.1, p.neg x.2)
  sub x y := (o.sub x.1 y.1, p.sub x.2 y.2)
  mul x y := (o.mul x.1 y.1, p.mul x.2 y.2)
  sq x := (o.sq x.1, p.sq x.2)
  red x := (o.red x.1, p.red x.2)
  bind x f := match x with | (x1, x2) => o.bind x1 fun a => p.bind x2 fun b => f (a, b)

def qiOps {X : Type} (o : Ops X) : Ops (X × X) where
  add x y := (o.add x.1 y.1, o.add x.2 y.2)
  neg x := (o.neg x.1, o.neg x.2)
  sub x y := (o.sub x.1 y.1, o.sub x.2 y.2)
  mul x y :=
    o.bind (o.add x.1 x.2) fun x12 =>
    o.bind (o.sub y.2 y.1) fun y21 =>
    o.bind (o.add y.1 y.2) fun y12 =>
    o.bind (o.mul y.1 x12) fun k1 =>
    o.bind (o.mul x.1 y21) fun k2 =>
    o.bind (o.mul x.2 y12) fun k3 =>
    (o.red (o.sub k1 k3), o.red (o.add k1 k2))
  sq x :=
    o.bind (o.add x.1 x.2) fun xp =>
    o.bind (o.sub x.1 x.2) fun xm =>
    o.bind (o.mul x.1 x.2) fun b =>
    (o.mul xp xm, o.red (o.add b b))
  red x := (o.red x.1, o.red x.2)
  bind x f := match x with | (x1, x2) => o.bind x1 fun a => o.bind x2 fun b => f (a, b)

def qwOps {X : Type} (o : Ops X) : Ops (X × X) where
  add x y := (o.add x.1 y.1, o.add x.2 y.2)
  neg x := (o.neg x.1, o.neg x.2)
  sub x y := (o.sub x.1 y.1, o.sub x.2 y.2)
  mul x y :=
    o.bind (o.add x.1 x.2) fun x12 =>
    o.bind (o.add y.1 y.2) fun y12 =>
    o.bind (o.mul x.1 y.1) fun p =>
    o.bind (o.mul x.2 y.2) fun q =>
    o.bind (o.mul x12 y12) fun r =>
    (o.red (o.sub p q), o.red (o.sub r (o.add p (o.add q q))))
  sq x :=
    o.bind (o.sub x.1 x.2) fun xm =>
    o.bind (o.add x.1 x.2) fun xp =>
    o.bind (o.sub (o.add x.1 x.1) x.2) fun x2m =>
    (o.mul xm xp, o.mul x.2 x2m)
  red x := (o.red x.1, o.red x.2)
  bind x f := match x with | (x1, x2) => o.bind x1 fun a => o.bind x2 fun b => f (a, b)

/-- Generic `Ops` for `QuadraticAlgebra R d 0` given `mulD : X → X` multiplying by `d`. -/
def quadOps {X : Type} (o : Ops X) (mulD : X → X) : Ops (X × X) where
  add x y := (o.add x.1 y.1, o.add x.2 y.2)
  neg x := (o.neg x.1, o.neg x.2)
  sub x y := (o.sub x.1 y.1, o.sub x.2 y.2)
  mul x y :=
    o.bind (o.add x.1 x.2) fun x12 =>
    o.bind (o.add y.1 y.2) fun y12 =>
    o.bind (o.mul x.1 y.1) fun p =>
    o.bind (o.mul x.2 y.2) fun q =>
    o.bind (o.mul x12 y12) fun r =>
    (o.red (o.add p (mulD q)), o.red (o.sub r (o.add p q)))
  sq x :=
    o.bind (o.sq x.1) fun p =>
    o.bind (o.sq x.2) fun q =>
    o.bind (o.mul x.1 x.2) fun m =>
    (o.red (o.add p (mulD q)), o.red (o.add m m))
  red x := (o.red x.1, o.red x.2)
  bind x f := match x with | (x1, x2) => o.bind x1 fun a => o.bind x2 fun b => f (a, b)

/-- Generic `Ops` for `CubicAlgebra R d` (`t^3 = d`) via Karatsuba-3 (6 muls, 6 sq/mul for sq). -/
def cubicOps {X : Type} (o : Ops X) (mulD : X → X) : Ops (X × X × X) where
  add x y := (o.add x.1 y.1, o.add x.2.1 y.2.1, o.add x.2.2 y.2.2)
  neg x := (o.neg x.1, o.neg x.2.1, o.neg x.2.2)
  sub x y := (o.sub x.1 y.1, o.sub x.2.1 y.2.1, o.sub x.2.2 y.2.2)
  mul x y :=
    o.bind (o.add x.1 x.2.1) fun x01 =>
    o.bind (o.add y.1 y.2.1) fun y01 =>
    o.bind (o.add x.1 x.2.2) fun x02 =>
    o.bind (o.add y.1 y.2.2) fun y02 =>
    o.bind (o.add x.2.1 x.2.2) fun x12 =>
    o.bind (o.add y.2.1 y.2.2) fun y12 =>
    o.bind (o.mul x.1 y.1) fun d0 =>
    o.bind (o.mul x.2.1 y.2.1) fun d1 =>
    o.bind (o.mul x.2.2 y.2.2) fun d2 =>
    o.bind (o.mul x01 y01) fun d01 =>
    o.bind (o.mul x02 y02) fun d02 =>
    o.bind (o.mul x12 y12) fun d12 =>
    (o.red (o.add d0 (mulD (o.sub d12 (o.add d1 d2)))),
     o.red (o.add (o.sub d01 (o.add d0 d1)) (mulD d2)),
     o.red (o.add (o.sub d02 (o.add d0 d2)) d1))
  sq x :=
    o.bind (o.sq x.1) fun s0 =>
    o.bind (o.sq x.2.1) fun s1 =>
    o.bind (o.sq x.2.2) fun s2 =>
    o.bind (o.mul x.1 x.2.1) fun m01 =>
    o.bind (o.mul x.1 x.2.2) fun m02 =>
    o.bind (o.mul x.2.1 x.2.2) fun m12 =>
    (o.red (o.add s0 (mulD (o.add m12 m12))),
     o.red (o.add (o.add m01 m01) (mulD s2)),
     o.red (o.add (o.add m02 m02) s1))
  red x := (o.red x.1, o.red x.2.1, o.red x.2.2)
  bind x f := match x with | (x1, x2, x3) => o.bind x1 fun a => o.bind x2 fun b => o.bind x3 fun c => f (a, b, c)

def mulI {X : Type} (o : Ops X) (x : X × X) : X × X := (o.neg x.2, x.1)
def mulW {X : Type} (o : Ops X) (x : X × X) : X × X := (o.neg x.2, o.sub x.1 x.2)
def mulZ8 {X : Type} (o : Ops X) (x : (X × X) × (X × X)) : (X × X) × (X × X) := (mulI o x.2, x.1)

abbrev X4Q (X : Type) := (X × X) × (X × X)
abbrev X8Q (X : Type) := X4Q X × X4Q X
abbrev X6C (X : Type) := (X × X) × (X × X) × (X × X)
abbrev X4T (X : Type) := X × X × X × X
abbrev X6T (X : Type) := X × X × X × X × X × X

def q8Ops {X : Type} (o : Ops X) : Ops (X4Q X) := quadOps (qiOps o) (mulI o)
def q16Ops {X : Type} (o : Ops X) : Ops (X8Q X) := quadOps (q8Ops o) (mulZ8 o)
def q9Ops {X : Type} (o : Ops X) : Ops (X6C X) := cubicOps (qwOps o) (mulW o)

/-- Karatsuba-2 product of `(a0, a1)` and `(b0, b1)` giving `(c0, c1, c2)` in 3 muls. -/
def kara2 {X : Type} (o : Ops X) (a0 a1 b0 b1 : X) : X × X × X :=
  o.bind (o.add a0 a1) fun a01 =>
  o.bind (o.add b0 b1) fun b01 =>
  o.bind (o.mul a0 b0) fun p0 =>
  o.bind (o.mul a1 b1) fun p2 =>
  o.bind (o.mul a01 b01) fun pm =>
  (p0, o.red (o.sub pm (o.add p0 p2)), p2)

/-- Karatsuba-3 product of `(a0, a1, a2)` and `(b0, b1, b2)` giving `(c0..c4)` in 6 muls. -/
def kara3 {X : Type} (o : Ops X) (a0 a1 a2 b0 b1 b2 : X) : X × X × X × X × X :=
  o.bind (o.add a0 a1) fun a01 =>
  o.bind (o.add b0 b1) fun b01 =>
  o.bind (o.add a0 a2) fun a02 =>
  o.bind (o.add b0 b2) fun b02 =>
  o.bind (o.add a1 a2) fun a12 =>
  o.bind (o.add b1 b2) fun b12 =>
  o.bind (o.mul a0 b0) fun d0 =>
  o.bind (o.mul a1 b1) fun d1 =>
  o.bind (o.mul a2 b2) fun d2 =>
  o.bind (o.mul a01 b01) fun d01 =>
  o.bind (o.mul a02 b02) fun d02 =>
  o.bind (o.mul a12 b12) fun d12 =>
  (d0,
   o.red (o.sub d01 (o.add d0 d1)),
   o.red (o.add (o.sub d02 (o.add d0 d2)) d1),
   o.red (o.sub d12 (o.add d1 d2)),
   d2)

/-- Karatsuba-4 product of `(a0..a3)` and `(b0..b3)` giving `(c0..c6)` in 9 muls (match-bound for 1x eval!). -/
def kara4 {X : Type} (o : Ops X) (a b : X4T X) : X × X × X × X × X × X × X :=
  match kara2 o a.1 a.2.1 b.1 b.2.1 with
  | (l0, l1, l2) =>
  o.bind l0 fun l0 => o.bind l1 fun l1 => o.bind l2 fun l2 =>
  match kara2 o a.2.2.1 a.2.2.2 b.2.2.1 b.2.2.2 with
  | (h0, h1, h2) =>
  o.bind h0 fun h0 => o.bind h1 fun h1 => o.bind h2 fun h2 =>
  o.bind (o.add a.1 a.2.2.1) fun am0 =>
  o.bind (o.add a.2.1 a.2.2.2) fun am1 =>
  o.bind (o.add b.1 b.2.2.1) fun bm0 =>
  o.bind (o.add b.2.1 b.2.2.2) fun bm1 =>
  match kara2 o am0 am1 bm0 bm1 with
  | (m0, m1, m2) =>
  o.bind m0 fun m0 => o.bind m1 fun m1 => o.bind m2 fun m2 =>
  (l0, l1,
   o.red (o.add l2 (o.sub m0 (o.add l0 h0))),
   o.red (o.sub m1 (o.add l1 h1)),
   o.red (o.add h0 (o.sub m2 (o.add l2 h2))),
   h1, h2)

/-- Karatsuba-6 product of `(a0..a5)` and `(b0..b5)` giving `(c0..c10)` in 18 muls (match-bound for 1x eval!). -/
def kara6 {X : Type} (o : Ops X) (a b : X6T X) :
    X × X × X × X × X × X × X × X × X × X × X :=
  match kara3 o a.1 a.2.1 a.2.2.1 b.1 b.2.1 b.2.2.1 with
  | (l0, l1, l2, l3, l4) =>
  o.bind l0 fun l0 => o.bind l1 fun l1 => o.bind l2 fun l2 =>
  o.bind l3 fun l3 => o.bind l4 fun l4 =>
  match kara3 o a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2 b.2.2.2.1 b.2.2.2.2.1 b.2.2.2.2.2 with
  | (h0, h1, h2, h3, h4) =>
  o.bind h0 fun h0 => o.bind h1 fun h1 => o.bind h2 fun h2 =>
  o.bind h3 fun h3 => o.bind h4 fun h4 =>
  o.bind (o.add a.1 a.2.2.2.1) fun am0 =>
  o.bind (o.add a.2.1 a.2.2.2.2.1) fun am1 =>
  o.bind (o.add a.2.2.1 a.2.2.2.2.2) fun am2 =>
  o.bind (o.add b.1 b.2.2.2.1) fun bm0 =>
  o.bind (o.add b.2.1 b.2.2.2.2.1) fun bm1 =>
  o.bind (o.add b.2.2.1 b.2.2.2.2.2) fun bm2 =>
  match kara3 o am0 am1 am2 bm0 bm1 bm2 with
  | (m0, m1, m2, m3, m4) =>
  o.bind m0 fun m0 => o.bind m1 fun m1 => o.bind m2 fun m2 =>
  o.bind m3 fun m3 => o.bind m4 fun m4 =>
  (l0, l1, l2,
   o.red (o.add l3 (o.sub m0 (o.add l0 h0))),
   o.red (o.add l4 (o.sub m1 (o.add l1 h1))),
   o.red (o.sub m2 (o.add l2 h2)),
   o.red (o.add h0 (o.sub m3 (o.add l3 h3))),
   o.red (o.add h1 (o.sub m4 (o.add l4 h4))),
   h2, h3, h4)

def q5Ops {X : Type} (o : Ops X) : Ops (X4T X) where
  add a b := (o.add a.1 b.1, o.add a.2.1 b.2.1, o.add a.2.2.1 b.2.2.1, o.add a.2.2.2 b.2.2.2)
  neg a := (o.neg a.1, o.neg a.2.1, o.neg a.2.2.1, o.neg a.2.2.2)
  sub a b := (o.sub a.1 b.1, o.sub a.2.1 b.2.1, o.sub a.2.2.1 b.2.2.1, o.sub a.2.2.2 b.2.2.2)
  mul a b :=
    match kara4 o a b with
    | (p0, p1, p2, p3, p4, p5, p6) =>
    o.bind p4 fun p4 =>
    (o.red (o.sub (o.add p0 p5) p4),
     o.red (o.sub (o.add p1 p6) p4),
     o.red (o.sub p2 p4),
     o.red (o.sub p3 p4))
  sq a :=
    match kara4 o a a with
    | (p0, p1, p2, p3, p4, p5, p6) =>
    o.bind p4 fun p4 =>
    (o.red (o.sub (o.add p0 p5) p4),
     o.red (o.sub (o.add p1 p6) p4),
     o.red (o.sub p2 p4),
     o.red (o.sub p3 p4))
  red a := (o.red a.1, o.red a.2.1, o.red a.2.2.1, o.red a.2.2.2)
  bind a f := match a with | (a0, a1, a2, a3) => o.bind a0 fun x0 => o.bind a1 fun x1 => o.bind a2 fun x2 => o.bind a3 fun x3 => f (x0, x1, x2, x3)

def q7Ops {X : Type} (o : Ops X) : Ops (X6T X) where
  add a b := (o.add a.1 b.1, o.add a.2.1 b.2.1, o.add a.2.2.1 b.2.2.1, o.add a.2.2.2.1 b.2.2.2.1, o.add a.2.2.2.2.1 b.2.2.2.2.1, o.add a.2.2.2.2.2 b.2.2.2.2.2)
  neg a := (o.neg a.1, o.neg a.2.1, o.neg a.2.2.1, o.neg a.2.2.2.1, o.neg a.2.2.2.2.1, o.neg a.2.2.2.2.2)
  sub a b := (o.sub a.1 b.1, o.sub a.2.1 b.2.1, o.sub a.2.2.1 b.2.2.1, o.sub a.2.2.2.1 b.2.2.2.1, o.sub a.2.2.2.2.1 b.2.2.2.2.1, o.sub a.2.2.2.2.2 b.2.2.2.2.2)
  mul a b :=
    match kara6 o a b with
    | (p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10) =>
    o.bind p6 fun p6 =>
    (o.red (o.sub (o.add p0 p7) p6),
     o.red (o.sub (o.add p1 p8) p6),
     o.red (o.sub (o.add p2 p9) p6),
     o.red (o.sub (o.add p3 p10) p6),
     o.red (o.sub p4 p6),
     o.red (o.sub p5 p6))
  sq a :=
    match kara6 o a a with
    | (p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10) =>
    o.bind p6 fun p6 =>
    (o.red (o.sub (o.add p0 p7) p6),
     o.red (o.sub (o.add p1 p8) p6),
     o.red (o.sub (o.add p2 p9) p6),
     o.red (o.sub (o.add p3 p10) p6),
     o.red (o.sub p4 p6),
     o.red (o.sub p5 p6))
  red a := (o.red a.1, o.red a.2.1, o.red a.2.2.1, o.red a.2.2.2.1, o.red a.2.2.2.2.1, o.red a.2.2.2.2.2)
  bind a f := match a with
    | (a0, a1, a2, a3, a4, a5) =>
      o.bind a0 fun x0 => o.bind a1 fun x1 => o.bind a2 fun x2 =>
      o.bind a3 fun x3 => o.bind a4 fun x4 => o.bind a5 fun x5 => f (x0, x1, x2, x3, x4, x5)

def castP {X Y X' Y' : Type} (c : X → Y) (c' : X' → Y') (x : X × X') : Y × Y' := (c x.1, c' x.2)
def castQuad {X Y : Type} [CommRing Y] {d : Y} (c : X → Y) (x : X × X) : QuadraticAlgebra Y d 0 := ⟨c x.1, c x.2⟩
def castI {X Y : Type} [CommRing Y] (c : X → Y) (x : X × X) : Qi Y := ⟨c x.1, c x.2⟩
def castW {X Y : Type} [CommRing Y] (c : X → Y) (x : X × X) : Qw Y := ⟨c x.1, c x.2⟩
def castCubic {X Y : Type} [CommRing Y] {d : Y} (c : X → Y) (x : X × X × X) : CubicAlgebra Y d := ⟨c x.1, c x.2.1, c x.2.2⟩
def ofQi {Y : Type} [CommRing Y] (a b : Qi Y) : Cyc8 Y := ⟨a.re, b.re, a.im, b.im⟩
def ofCyc8 {Y : Type} (a b : Cyc8 Y) : Cyc16 Y := ⟨a.c0, b.c0, a.c1, b.c1, a.c2, b.c2, a.c3, b.c3⟩
def cast8 {X Y : Type} [CommRing Y] (c : X → Y) (x : X4Q X) : Cyc8 Y := ofQi (castI c x.1) (castI c x.2)
def cast16 {X Y : Type} [CommRing Y] (c : X → Y) (x : X8Q X) : Cyc16 Y := ofCyc8 (cast8 c x.1) (cast8 c x.2)
def cast9 {X Y : Type} [CommRing Y] (c : X → Y) : X6C X → Cyc9 Y := castCubic (castW c)
def cast5 {X Y : Type} (c : X → Y) (x : X4T X) : Cyc5 Y := ⟨c x.1, c x.2.1, c x.2.2.1, c x.2.2.2⟩
def cast7 {X Y : Type} (c : X → Y) (x : X6T X) : Cyc7 Y := ⟨c x.1, c x.2.1, c x.2.2.1, c x.2.2.2.1, c x.2.2.2.2.1, c x.2.2.2.2.2⟩

abbrev X5T (X : Type) := X × X × X × X × X
abbrev X10T (X : Type) := X5T X × X5T X
abbrev X11T (X : Type) := X5T X × X6T X
abbrev X22T (X : Type) := X11T X × X11T X

def kara5 {X : Type} (o : Ops X) (a b : X5T X) : X × X × X × X × X × X × X × X × X :=
  match kara2 o a.1 a.2.1 b.1 b.2.1 with
  | (l0, l1, l2) =>
  o.bind l0 fun l0 => o.bind l1 fun l1 => o.bind l2 fun l2 =>
  match kara3 o a.2.2.1 a.2.2.2.1 a.2.2.2.2 b.2.2.1 b.2.2.2.1 b.2.2.2.2 with
  | (h0, h1, h2, h3, h4) =>
  o.bind h0 fun h0 => o.bind h1 fun h1 => o.bind h2 fun h2 => o.bind h3 fun h3 => o.bind h4 fun h4 =>
  o.bind (o.add a.1 a.2.2.1) fun am0 =>
  o.bind (o.add a.2.1 a.2.2.2.1) fun am1 =>
  o.bind (o.add b.1 b.2.2.1) fun bm0 =>
  o.bind (o.add b.2.1 b.2.2.2.1) fun bm1 =>
  match kara3 o am0 am1 a.2.2.2.2 bm0 bm1 b.2.2.2.2 with
  | (m0, m1, m2, m3, m4) =>
  o.bind m0 fun m0 => o.bind m1 fun m1 => o.bind m2 fun m2 => o.bind m3 fun m3 => o.bind m4 fun m4 =>
  (l0,
   l1,
   o.red (o.add l2 (o.sub m0 (o.add l0 h0))),
   o.red (o.sub m1 (o.add l1 h1)),
   o.red (o.add h0 (o.sub m2 (o.add l2 h2))),
   o.red (o.add h1 (o.sub m3 h3)),
   o.red (o.add h2 (o.sub m4 h4)),
   h3,
   h4)
def kara10 {X : Type} (o : Ops X) (a b : X10T X) : X × X × X × X × X × X × X × X × X × X × X × X × X × X × X × X × X × X × X :=
  match kara5 o (a.1.1, a.1.2.1, a.1.2.2.1, a.1.2.2.2.1, a.1.2.2.2.2) (b.1.1, b.1.2.1, b.1.2.2.1, b.1.2.2.2.1, b.1.2.2.2.2) with
  | (l0, l1, l2, l3, l4, l5, l6, l7, l8) =>
  o.bind l0 fun l0 => o.bind l1 fun l1 => o.bind l2 fun l2 => o.bind l3 fun l3 => o.bind l4 fun l4 => o.bind l5 fun l5 => o.bind l6 fun l6 => o.bind l7 fun l7 => o.bind l8 fun l8 =>
  match kara5 o (a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2.1, a.2.2.2.2.2) (b.2.1, b.2.2.1, b.2.2.2.1, b.2.2.2.2.1, b.2.2.2.2.2) with
  | (h0, h1, h2, h3, h4, h5, h6, h7, h8) =>
  o.bind h0 fun h0 => o.bind h1 fun h1 => o.bind h2 fun h2 => o.bind h3 fun h3 => o.bind h4 fun h4 => o.bind h5 fun h5 => o.bind h6 fun h6 => o.bind h7 fun h7 => o.bind h8 fun h8 =>
  o.bind (o.add a.1.1 a.2.1) fun am0 =>
  o.bind (o.add a.1.2.1 a.2.2.1) fun am1 =>
  o.bind (o.add a.1.2.2.1 a.2.2.2.1) fun am2 =>
  o.bind (o.add a.1.2.2.2.1 a.2.2.2.2.1) fun am3 =>
  o.bind (o.add a.1.2.2.2.2 a.2.2.2.2.2) fun am4 =>
  o.bind (o.add b.1.1 b.2.1) fun bm0 =>
  o.bind (o.add b.1.2.1 b.2.2.1) fun bm1 =>
  o.bind (o.add b.1.2.2.1 b.2.2.2.1) fun bm2 =>
  o.bind (o.add b.1.2.2.2.1 b.2.2.2.2.1) fun bm3 =>
  o.bind (o.add b.1.2.2.2.2 b.2.2.2.2.2) fun bm4 =>
  match kara5 o (am0, am1, am2, am3, am4) (bm0, bm1, bm2, bm3, bm4) with
  | (m0, m1, m2, m3, m4, m5, m6, m7, m8) =>
  o.bind m0 fun m0 => o.bind m1 fun m1 => o.bind m2 fun m2 => o.bind m3 fun m3 => o.bind m4 fun m4 => o.bind m5 fun m5 => o.bind m6 fun m6 => o.bind m7 fun m7 => o.bind m8 fun m8 =>
  (l0,
   l1,
   l2,
   l3,
   l4,
   o.red (o.add l5 (o.sub m0 (o.add l0 h0))),
   o.red (o.add l6 (o.sub m1 (o.add l1 h1))),
   o.red (o.add l7 (o.sub m2 (o.add l2 h2))),
   o.red (o.add l8 (o.sub m3 (o.add l3 h3))),
   o.red (o.sub m4 (o.add l4 h4)),
   o.red (o.add h0 (o.sub m5 (o.add l5 h5))),
   o.red (o.add h1 (o.sub m6 (o.add l6 h6))),
   o.red (o.add h2 (o.sub m7 (o.add l7 h7))),
   o.red (o.add h3 (o.sub m8 (o.add l8 h8))),
   h4,
   h5,
   h6,
   h7,
   h8)
def kara11 {X : Type} (o : Ops X) (a b : X11T X) : X × X × X × X × X × X × X × X × X × X × X × X × X × X × X × X × X × X × X × X × X :=
  match kara5 o (a.1.1, a.1.2.1, a.1.2.2.1, a.1.2.2.2.1, a.1.2.2.2.2) (b.1.1, b.1.2.1, b.1.2.2.1, b.1.2.2.2.1, b.1.2.2.2.2) with
  | (l0, l1, l2, l3, l4, l5, l6, l7, l8) =>
  o.bind l0 fun l0 => o.bind l1 fun l1 => o.bind l2 fun l2 => o.bind l3 fun l3 => o.bind l4 fun l4 => o.bind l5 fun l5 => o.bind l6 fun l6 => o.bind l7 fun l7 => o.bind l8 fun l8 =>
  match kara6 o (a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2.1, a.2.2.2.2.2.1, a.2.2.2.2.2.2) (b.2.1, b.2.2.1, b.2.2.2.1, b.2.2.2.2.1, b.2.2.2.2.2.1, b.2.2.2.2.2.2) with
  | (h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10) =>
  o.bind h0 fun h0 => o.bind h1 fun h1 => o.bind h2 fun h2 => o.bind h3 fun h3 => o.bind h4 fun h4 => o.bind h5 fun h5 => o.bind h6 fun h6 => o.bind h7 fun h7 => o.bind h8 fun h8 => o.bind h9 fun h9 => o.bind h10 fun h10 =>
  o.bind (o.add a.1.1 a.2.1) fun am0 =>
  o.bind (o.add a.1.2.1 a.2.2.1) fun am1 =>
  o.bind (o.add a.1.2.2.1 a.2.2.2.1) fun am2 =>
  o.bind (o.add a.1.2.2.2.1 a.2.2.2.2.1) fun am3 =>
  o.bind (o.add a.1.2.2.2.2 a.2.2.2.2.2.1) fun am4 =>
  o.bind (o.add b.1.1 b.2.1) fun bm0 =>
  o.bind (o.add b.1.2.1 b.2.2.1) fun bm1 =>
  o.bind (o.add b.1.2.2.1 b.2.2.2.1) fun bm2 =>
  o.bind (o.add b.1.2.2.2.1 b.2.2.2.2.1) fun bm3 =>
  o.bind (o.add b.1.2.2.2.2 b.2.2.2.2.2.1) fun bm4 =>
  match kara6 o (am0, am1, am2, am3, am4, a.2.2.2.2.2.2) (bm0, bm1, bm2, bm3, bm4, b.2.2.2.2.2.2) with
  | (m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10) =>
  o.bind m0 fun m0 => o.bind m1 fun m1 => o.bind m2 fun m2 => o.bind m3 fun m3 => o.bind m4 fun m4 => o.bind m5 fun m5 => o.bind m6 fun m6 => o.bind m7 fun m7 => o.bind m8 fun m8 => o.bind m9 fun m9 => o.bind m10 fun m10 =>
  (l0,
   l1,
   l2,
   l3,
   l4,
   o.red (o.add l5 (o.sub m0 (o.add l0 h0))),
   o.red (o.add l6 (o.sub m1 (o.add l1 h1))),
   o.red (o.add l7 (o.sub m2 (o.add l2 h2))),
   o.red (o.add l8 (o.sub m3 (o.add l3 h3))),
   o.red (o.sub m4 (o.add l4 h4)),
   o.red (o.add h0 (o.sub m5 (o.add l5 h5))),
   o.red (o.add h1 (o.sub m6 (o.add l6 h6))),
   o.red (o.add h2 (o.sub m7 (o.add l7 h7))),
   o.red (o.add h3 (o.sub m8 (o.add l8 h8))),
   o.red (o.add h4 (o.sub m9 h9)),
   o.red (o.add h5 (o.sub m10 h10)),
   h6,
   h7,
   h8,
   h9,
   h10)
def kara22 {X : Type} (o : Ops X) (a b : X22T X) : X × X × X × X × X × X × X × X × X × X × X × X × X × X × X × X × X × X × X × X × X × X × X × X × X × X × X × X × X × X × X × X × X × X × X × X × X × X × X × X × X × X × X :=
  match kara11 o ((a.1.1.1, a.1.1.2.1, a.1.1.2.2.1, a.1.1.2.2.2.1, a.1.1.2.2.2.2), (a.1.2.1, a.1.2.2.1, a.1.2.2.2.1, a.1.2.2.2.2.1, a.1.2.2.2.2.2.1, a.1.2.2.2.2.2.2)) ((b.1.1.1, b.1.1.2.1, b.1.1.2.2.1, b.1.1.2.2.2.1, b.1.1.2.2.2.2), (b.1.2.1, b.1.2.2.1, b.1.2.2.2.1, b.1.2.2.2.2.1, b.1.2.2.2.2.2.1, b.1.2.2.2.2.2.2)) with
  | (l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20) =>
  o.bind l0 fun l0 => o.bind l1 fun l1 => o.bind l2 fun l2 => o.bind l3 fun l3 => o.bind l4 fun l4 => o.bind l5 fun l5 => o.bind l6 fun l6 => o.bind l7 fun l7 => o.bind l8 fun l8 => o.bind l9 fun l9 => o.bind l10 fun l10 => o.bind l11 fun l11 => o.bind l12 fun l12 => o.bind l13 fun l13 => o.bind l14 fun l14 => o.bind l15 fun l15 => o.bind l16 fun l16 => o.bind l17 fun l17 => o.bind l18 fun l18 => o.bind l19 fun l19 => o.bind l20 fun l20 =>
  match kara11 o ((a.2.1.1, a.2.1.2.1, a.2.1.2.2.1, a.2.1.2.2.2.1, a.2.1.2.2.2.2), (a.2.2.1, a.2.2.2.1, a.2.2.2.2.1, a.2.2.2.2.2.1, a.2.2.2.2.2.2.1, a.2.2.2.2.2.2.2)) ((b.2.1.1, b.2.1.2.1, b.2.1.2.2.1, b.2.1.2.2.2.1, b.2.1.2.2.2.2), (b.2.2.1, b.2.2.2.1, b.2.2.2.2.1, b.2.2.2.2.2.1, b.2.2.2.2.2.2.1, b.2.2.2.2.2.2.2)) with
  | (h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20) =>
  o.bind h0 fun h0 => o.bind h1 fun h1 => o.bind h2 fun h2 => o.bind h3 fun h3 => o.bind h4 fun h4 => o.bind h5 fun h5 => o.bind h6 fun h6 => o.bind h7 fun h7 => o.bind h8 fun h8 => o.bind h9 fun h9 => o.bind h10 fun h10 => o.bind h11 fun h11 => o.bind h12 fun h12 => o.bind h13 fun h13 => o.bind h14 fun h14 => o.bind h15 fun h15 => o.bind h16 fun h16 => o.bind h17 fun h17 => o.bind h18 fun h18 => o.bind h19 fun h19 => o.bind h20 fun h20 =>
  o.bind (o.add a.1.1.1 a.2.1.1) fun am0 =>
  o.bind (o.add a.1.1.2.1 a.2.1.2.1) fun am1 =>
  o.bind (o.add a.1.1.2.2.1 a.2.1.2.2.1) fun am2 =>
  o.bind (o.add a.1.1.2.2.2.1 a.2.1.2.2.2.1) fun am3 =>
  o.bind (o.add a.1.1.2.2.2.2 a.2.1.2.2.2.2) fun am4 =>
  o.bind (o.add a.1.2.1 a.2.2.1) fun am5 =>
  o.bind (o.add a.1.2.2.1 a.2.2.2.1) fun am6 =>
  o.bind (o.add a.1.2.2.2.1 a.2.2.2.2.1) fun am7 =>
  o.bind (o.add a.1.2.2.2.2.1 a.2.2.2.2.2.1) fun am8 =>
  o.bind (o.add a.1.2.2.2.2.2.1 a.2.2.2.2.2.2.1) fun am9 =>
  o.bind (o.add a.1.2.2.2.2.2.2 a.2.2.2.2.2.2.2) fun am10 =>
  o.bind (o.add b.1.1.1 b.2.1.1) fun bm0 =>
  o.bind (o.add b.1.1.2.1 b.2.1.2.1) fun bm1 =>
  o.bind (o.add b.1.1.2.2.1 b.2.1.2.2.1) fun bm2 =>
  o.bind (o.add b.1.1.2.2.2.1 b.2.1.2.2.2.1) fun bm3 =>
  o.bind (o.add b.1.1.2.2.2.2 b.2.1.2.2.2.2) fun bm4 =>
  o.bind (o.add b.1.2.1 b.2.2.1) fun bm5 =>
  o.bind (o.add b.1.2.2.1 b.2.2.2.1) fun bm6 =>
  o.bind (o.add b.1.2.2.2.1 b.2.2.2.2.1) fun bm7 =>
  o.bind (o.add b.1.2.2.2.2.1 b.2.2.2.2.2.1) fun bm8 =>
  o.bind (o.add b.1.2.2.2.2.2.1 b.2.2.2.2.2.2.1) fun bm9 =>
  o.bind (o.add b.1.2.2.2.2.2.2 b.2.2.2.2.2.2.2) fun bm10 =>
  match kara11 o ((am0, am1, am2, am3, am4), (am5, am6, am7, am8, am9, am10)) ((bm0, bm1, bm2, bm3, bm4), (bm5, bm6, bm7, bm8, bm9, bm10)) with
  | (m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15, m16, m17, m18, m19, m20) =>
  o.bind m0 fun m0 => o.bind m1 fun m1 => o.bind m2 fun m2 => o.bind m3 fun m3 => o.bind m4 fun m4 => o.bind m5 fun m5 => o.bind m6 fun m6 => o.bind m7 fun m7 => o.bind m8 fun m8 => o.bind m9 fun m9 => o.bind m10 fun m10 => o.bind m11 fun m11 => o.bind m12 fun m12 => o.bind m13 fun m13 => o.bind m14 fun m14 => o.bind m15 fun m15 => o.bind m16 fun m16 => o.bind m17 fun m17 => o.bind m18 fun m18 => o.bind m19 fun m19 => o.bind m20 fun m20 =>
  (l0,
   l1,
   l2,
   l3,
   l4,
   l5,
   l6,
   l7,
   l8,
   l9,
   l10,
   o.red (o.add l11 (o.sub m0 (o.add l0 h0))),
   o.red (o.add l12 (o.sub m1 (o.add l1 h1))),
   o.red (o.add l13 (o.sub m2 (o.add l2 h2))),
   o.red (o.add l14 (o.sub m3 (o.add l3 h3))),
   o.red (o.add l15 (o.sub m4 (o.add l4 h4))),
   o.red (o.add l16 (o.sub m5 (o.add l5 h5))),
   o.red (o.add l17 (o.sub m6 (o.add l6 h6))),
   o.red (o.add l18 (o.sub m7 (o.add l7 h7))),
   o.red (o.add l19 (o.sub m8 (o.add l8 h8))),
   o.red (o.add l20 (o.sub m9 (o.add l9 h9))),
   o.red (o.sub m10 (o.add l10 h10)),
   o.red (o.add h0 (o.sub m11 (o.add l11 h11))),
   o.red (o.add h1 (o.sub m12 (o.add l12 h12))),
   o.red (o.add h2 (o.sub m13 (o.add l13 h13))),
   o.red (o.add h3 (o.sub m14 (o.add l14 h14))),
   o.red (o.add h4 (o.sub m15 (o.add l15 h15))),
   o.red (o.add h5 (o.sub m16 (o.add l16 h16))),
   o.red (o.add h6 (o.sub m17 (o.add l17 h17))),
   o.red (o.add h7 (o.sub m18 (o.add l18 h18))),
   o.red (o.add h8 (o.sub m19 (o.add l19 h19))),
   o.red (o.add h9 (o.sub m20 (o.add l20 h20))),
   h10,
   h11,
   h12,
   h13,
   h14,
   h15,
   h16,
   h17,
   h18,
   h19,
   h20)

private def q11Mul {X : Type} (o : Ops X) (a b : X10T X) : X10T X :=
  match kara10 o a b with
  | (p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18) =>
    o.bind p10 fun p10 =>
    ((o.red (o.sub (o.add p0 p11) p10), o.red (o.sub (o.add p1 p12) p10), o.red (o.sub (o.add p2 p13) p10), o.red (o.sub (o.add p3 p14) p10), o.red (o.sub (o.add p4 p15) p10)), (o.red (o.sub (o.add p5 p16) p10), o.red (o.sub (o.add p6 p17) p10), o.red (o.sub (o.add p7 p18) p10), o.red (o.sub p8 p10), o.red (o.sub p9 p10)))

def q11Ops {X : Type} (o : Ops X) : Ops (X10T X) where
  add a b := ((o.add a.1.1 b.1.1, o.add a.1.2.1 b.1.2.1, o.add a.1.2.2.1 b.1.2.2.1, o.add a.1.2.2.2.1 b.1.2.2.2.1, o.add a.1.2.2.2.2 b.1.2.2.2.2), (o.add a.2.1 b.2.1, o.add a.2.2.1 b.2.2.1, o.add a.2.2.2.1 b.2.2.2.1, o.add a.2.2.2.2.1 b.2.2.2.2.1, o.add a.2.2.2.2.2 b.2.2.2.2.2))
  neg a := ((o.neg a.1.1, o.neg a.1.2.1, o.neg a.1.2.2.1, o.neg a.1.2.2.2.1, o.neg a.1.2.2.2.2), (o.neg a.2.1, o.neg a.2.2.1, o.neg a.2.2.2.1, o.neg a.2.2.2.2.1, o.neg a.2.2.2.2.2))
  sub a b := ((o.sub a.1.1 b.1.1, o.sub a.1.2.1 b.1.2.1, o.sub a.1.2.2.1 b.1.2.2.1, o.sub a.1.2.2.2.1 b.1.2.2.2.1, o.sub a.1.2.2.2.2 b.1.2.2.2.2), (o.sub a.2.1 b.2.1, o.sub a.2.2.1 b.2.2.1, o.sub a.2.2.2.1 b.2.2.2.1, o.sub a.2.2.2.2.1 b.2.2.2.2.1, o.sub a.2.2.2.2.2 b.2.2.2.2.2))
  mul := q11Mul o
  sq a := q11Mul o a a
  red a := ((o.red a.1.1, o.red a.1.2.1, o.red a.1.2.2.1, o.red a.1.2.2.2.1, o.red a.1.2.2.2.2), (o.red a.2.1, o.red a.2.2.1, o.red a.2.2.2.1, o.red a.2.2.2.2.1, o.red a.2.2.2.2.2))
  bind a f :=
    match a with
    | ((a0, a1, a2, a3, a4), (a5, a6, a7, a8, a9)) =>
      o.bind a0 fun x0 => o.bind a1 fun x1 => o.bind a2 fun x2 => o.bind a3 fun x3 => o.bind a4 fun x4 => o.bind a5 fun x5 => o.bind a6 fun x6 => o.bind a7 fun x7 => o.bind a8 fun x8 => o.bind a9 fun x9 => f ((x0, x1, x2, x3, x4), (x5, x6, x7, x8, x9))


private def q23Mul {X : Type} (o : Ops X) (a b : X22T X) : X22T X :=
  match kara22 o a b with
  | (p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31, p32, p33, p34, p35, p36, p37, p38, p39, p40, p41, p42) =>
    o.bind p22 fun p22 =>
    (((o.red (o.sub (o.add p0 p23) p22), o.red (o.sub (o.add p1 p24) p22), o.red (o.sub (o.add p2 p25) p22), o.red (o.sub (o.add p3 p26) p22), o.red (o.sub (o.add p4 p27) p22)), (o.red (o.sub (o.add p5 p28) p22), o.red (o.sub (o.add p6 p29) p22), o.red (o.sub (o.add p7 p30) p22), o.red (o.sub (o.add p8 p31) p22), o.red (o.sub (o.add p9 p32) p22), o.red (o.sub (o.add p10 p33) p22))), ((o.red (o.sub (o.add p11 p34) p22), o.red (o.sub (o.add p12 p35) p22), o.red (o.sub (o.add p13 p36) p22), o.red (o.sub (o.add p14 p37) p22), o.red (o.sub (o.add p15 p38) p22)), (o.red (o.sub (o.add p16 p39) p22), o.red (o.sub (o.add p17 p40) p22), o.red (o.sub (o.add p18 p41) p22), o.red (o.sub (o.add p19 p42) p22), o.red (o.sub p20 p22), o.red (o.sub p21 p22))))

def q23Ops {X : Type} (o : Ops X) : Ops (X22T X) where
  add a b := (((o.add a.1.1.1 b.1.1.1, o.add a.1.1.2.1 b.1.1.2.1, o.add a.1.1.2.2.1 b.1.1.2.2.1, o.add a.1.1.2.2.2.1 b.1.1.2.2.2.1, o.add a.1.1.2.2.2.2 b.1.1.2.2.2.2), (o.add a.1.2.1 b.1.2.1, o.add a.1.2.2.1 b.1.2.2.1, o.add a.1.2.2.2.1 b.1.2.2.2.1, o.add a.1.2.2.2.2.1 b.1.2.2.2.2.1, o.add a.1.2.2.2.2.2.1 b.1.2.2.2.2.2.1, o.add a.1.2.2.2.2.2.2 b.1.2.2.2.2.2.2)), ((o.add a.2.1.1 b.2.1.1, o.add a.2.1.2.1 b.2.1.2.1, o.add a.2.1.2.2.1 b.2.1.2.2.1, o.add a.2.1.2.2.2.1 b.2.1.2.2.2.1, o.add a.2.1.2.2.2.2 b.2.1.2.2.2.2), (o.add a.2.2.1 b.2.2.1, o.add a.2.2.2.1 b.2.2.2.1, o.add a.2.2.2.2.1 b.2.2.2.2.1, o.add a.2.2.2.2.2.1 b.2.2.2.2.2.1, o.add a.2.2.2.2.2.2.1 b.2.2.2.2.2.2.1, o.add a.2.2.2.2.2.2.2 b.2.2.2.2.2.2.2)))
  neg a := (((o.neg a.1.1.1, o.neg a.1.1.2.1, o.neg a.1.1.2.2.1, o.neg a.1.1.2.2.2.1, o.neg a.1.1.2.2.2.2), (o.neg a.1.2.1, o.neg a.1.2.2.1, o.neg a.1.2.2.2.1, o.neg a.1.2.2.2.2.1, o.neg a.1.2.2.2.2.2.1, o.neg a.1.2.2.2.2.2.2)), ((o.neg a.2.1.1, o.neg a.2.1.2.1, o.neg a.2.1.2.2.1, o.neg a.2.1.2.2.2.1, o.neg a.2.1.2.2.2.2), (o.neg a.2.2.1, o.neg a.2.2.2.1, o.neg a.2.2.2.2.1, o.neg a.2.2.2.2.2.1, o.neg a.2.2.2.2.2.2.1, o.neg a.2.2.2.2.2.2.2)))
  sub a b := (((o.sub a.1.1.1 b.1.1.1, o.sub a.1.1.2.1 b.1.1.2.1, o.sub a.1.1.2.2.1 b.1.1.2.2.1, o.sub a.1.1.2.2.2.1 b.1.1.2.2.2.1, o.sub a.1.1.2.2.2.2 b.1.1.2.2.2.2), (o.sub a.1.2.1 b.1.2.1, o.sub a.1.2.2.1 b.1.2.2.1, o.sub a.1.2.2.2.1 b.1.2.2.2.1, o.sub a.1.2.2.2.2.1 b.1.2.2.2.2.1, o.sub a.1.2.2.2.2.2.1 b.1.2.2.2.2.2.1, o.sub a.1.2.2.2.2.2.2 b.1.2.2.2.2.2.2)), ((o.sub a.2.1.1 b.2.1.1, o.sub a.2.1.2.1 b.2.1.2.1, o.sub a.2.1.2.2.1 b.2.1.2.2.1, o.sub a.2.1.2.2.2.1 b.2.1.2.2.2.1, o.sub a.2.1.2.2.2.2 b.2.1.2.2.2.2), (o.sub a.2.2.1 b.2.2.1, o.sub a.2.2.2.1 b.2.2.2.1, o.sub a.2.2.2.2.1 b.2.2.2.2.1, o.sub a.2.2.2.2.2.1 b.2.2.2.2.2.1, o.sub a.2.2.2.2.2.2.1 b.2.2.2.2.2.2.1, o.sub a.2.2.2.2.2.2.2 b.2.2.2.2.2.2.2)))
  mul := q23Mul o
  sq a := q23Mul o a a
  red a := (((o.red a.1.1.1, o.red a.1.1.2.1, o.red a.1.1.2.2.1, o.red a.1.1.2.2.2.1, o.red a.1.1.2.2.2.2), (o.red a.1.2.1, o.red a.1.2.2.1, o.red a.1.2.2.2.1, o.red a.1.2.2.2.2.1, o.red a.1.2.2.2.2.2.1, o.red a.1.2.2.2.2.2.2)), ((o.red a.2.1.1, o.red a.2.1.2.1, o.red a.2.1.2.2.1, o.red a.2.1.2.2.2.1, o.red a.2.1.2.2.2.2), (o.red a.2.2.1, o.red a.2.2.2.1, o.red a.2.2.2.2.1, o.red a.2.2.2.2.2.1, o.red a.2.2.2.2.2.2.1, o.red a.2.2.2.2.2.2.2)))
  bind a f :=
    match a with
    | (((a0, a1, a2, a3, a4), (a5, a6, a7, a8, a9, a10)), ((a11, a12, a13, a14, a15), (a16, a17, a18, a19, a20, a21))) =>
      o.bind a0 fun x0 => o.bind a1 fun x1 => o.bind a2 fun x2 => o.bind a3 fun x3 => o.bind a4 fun x4 => o.bind a5 fun x5 => o.bind a6 fun x6 => o.bind a7 fun x7 => o.bind a8 fun x8 => o.bind a9 fun x9 => o.bind a10 fun x10 => o.bind a11 fun x11 => o.bind a12 fun x12 => o.bind a13 fun x13 => o.bind a14 fun x14 => o.bind a15 fun x15 => o.bind a16 fun x16 => o.bind a17 fun x17 => o.bind a18 fun x18 => o.bind a19 fun x19 => o.bind a20 fun x20 => o.bind a21 fun x21 => f (((x0, x1, x2, x3, x4), (x5, x6, x7, x8, x9, x10)), ((x11, x12, x13, x14, x15), (x16, x17, x18, x19, x20, x21)))


def cast11 {X Y : Type} [Zero Y] (c : X → Y) (x : X10T X) : Cyc11 Y :=
  ⟨fun i => match i.val with
    | 0 => c x.1.1 | 1 => c x.1.2.1 | 2 => c x.1.2.2.1 | 3 => c x.1.2.2.2.1 | 4 => c x.1.2.2.2.2
    | 5 => c x.2.1 | 6 => c x.2.2.1 | 7 => c x.2.2.2.1 | 8 => c x.2.2.2.2.1 | _ => c x.2.2.2.2.2⟩

def cast23 {X Y : Type} [Zero Y] (c : X → Y) (x : X22T X) : Cyc23 Y :=
  ⟨fun i => match i.val with
    | 0 => c x.1.1.1 | 1 => c x.1.1.2.1 | 2 => c x.1.1.2.2.1 | 3 => c x.1.1.2.2.2.1 | 4 => c x.1.1.2.2.2.2
    | 5 => c x.1.2.1 | 6 => c x.1.2.2.1 | 7 => c x.1.2.2.2.1 | 8 => c x.1.2.2.2.2.1 | 9 => c x.1.2.2.2.2.2.1 | 10 => c x.1.2.2.2.2.2.2
    | 11 => c x.2.1.1 | 12 => c x.2.1.2.1 | 13 => c x.2.1.2.2.1 | 14 => c x.2.1.2.2.2.1 | 15 => c x.2.1.2.2.2.2
    | 16 => c x.2.2.1 | 17 => c x.2.2.2.1 | 18 => c x.2.2.2.2.1 | 19 => c x.2.2.2.2.2.1 | 20 => c x.2.2.2.2.2.2.1 | _ => c x.2.2.2.2.2.2.2⟩


theorem natGood {N M : ℕ} (hM : M ∣ 2 ^ N) : Good (natOps N) (fun x : ℕ => (x : ZMod M)) where
  add x y := by change ((x + y : ℕ) : ZMod M) = _; simp
  neg x := by simp [natOps, sb_cast hM]
  sub x y := by simp [natOps, sb_cast hM]
  mul x y := by simp only [natOps]; change ((md N (md N x * md N y) : ℕ) : ZMod M) = _; simp [md_cast hM]
  sq x := by simp only [natOps, O08DLanes.bindN_eq]; change ((md N (md N x * md N x) : ℕ) : ZMod M) = _; simp [md_cast hM]
  red x := by simp [natOps, md_cast hM]
  bind x f := O08DLanes.bindN_eq x f

theorem prodGood {X Y X' Y' : Type} [CommRing Y] [CommRing Y'] {o : Ops X} {o' : Ops X'}
    {c : X → Y} {c' : X' → Y'} (h : Good o c) (h' : Good o' c') :
    Good (prodOps o o') (castP c c') where
  add x y := by simp [prodOps, castP, h.add, h'.add]
  neg x := by simp [prodOps, castP, h.neg, h'.neg]
  sub x y := by simp [prodOps, castP, h.sub, h'.sub]
  mul x y := by simp [prodOps, castP, h.mul, h'.mul]
  sq x := by simp [prodOps, castP, h.sq, h'.sq]
  red x := by simp [prodOps, castP, h.red, h'.red]
  bind x f := by rcases x with ⟨x1, x2⟩; simp [prodOps, h.bind, h'.bind]

theorem qiGood {X Y : Type} [CommRing Y] {o : Ops X} {c : X → Y} (h : Good o c) :
    Good (qiOps o) (castI c) where
  add x y := by ext <;> simp [qiOps, castI, h.add]
  neg x := by ext <;> simp [qiOps, castI, h.neg]
  sub x y := by ext <;> simp [qiOps, castI, h.sub]
  mul x y := by ext <;> simp [qiOps, castI, h.add, h.sub, h.mul, h.red, h.bind] <;> ring
  sq x := by ext <;> simp [qiOps, castI, h.add, h.sub, h.mul, h.red, h.bind] <;> ring
  red x := by ext <;> simp [qiOps, castI, h.red]
  bind x f := by rcases x with ⟨x1, x2⟩; simp [qiOps, h.bind]

theorem qwGood {X Y : Type} [CommRing Y] {o : Ops X} {c : X → Y} (h : Good o c) :
    Good (qwOps o) (castW c) where
  add x y := by ext <;> simp [qwOps, castW, h.add]
  neg x := by ext <;> simp [qwOps, castW, h.neg]
  sub x y := by ext <;> simp [qwOps, castW, h.sub]
  mul x y := by ext <;> simp [qwOps, castW, h.add, h.sub, h.mul, h.red, h.bind] <;> ring
  sq x := by ext <;> simp [qwOps, castW, h.add, h.sub, h.mul, h.bind] <;> ring
  red x := by ext <;> simp [qwOps, castW, h.red]
  bind x f := by rcases x with ⟨x1, x2⟩; simp [qwOps, h.bind]

theorem quadGood {X Y : Type} [CommRing Y] {d : Y} {o : Ops X} {mulD : X → X} {c : X → Y}
    (h : Good o c) (hd : ∀ x, c (mulD x) = d * c x) :
    Good (quadOps o mulD) (castQuad (d := d) c) where
  add x y := by ext <;> simp [quadOps, castQuad, h.add]
  neg x := by ext <;> simp [quadOps, castQuad, h.neg]
  sub x y := by ext <;> simp [quadOps, castQuad, h.sub]
  mul x y := by ext <;> simp [quadOps, castQuad, h.add, h.sub, h.mul, h.red, h.bind, hd] <;> ring
  sq x := by ext <;> simp [quadOps, castQuad, h.add, h.sq, h.mul, h.red, h.bind, hd] <;> ring
  red x := by ext <;> simp [quadOps, castQuad, h.red]
  bind x f := by rcases x with ⟨x1, x2⟩; simp [quadOps, h.bind]

theorem cubicGood {X Y : Type} [CommRing Y] {d : Y} {o : Ops X} {mulD : X → X} {c : X → Y}
    (h : Good o c) (hd : ∀ x, c (mulD x) = d * c x) :
    Good (cubicOps o mulD) (castCubic (d := d) c) where
  add x y := by apply CubicAlgebra.ext <;> simp [cubicOps, castCubic, h.add]
  neg x := by apply CubicAlgebra.ext <;> simp [cubicOps, castCubic, h.neg]
  sub x y := by apply CubicAlgebra.ext <;> simp [cubicOps, castCubic, h.sub]
  mul x y := by
    apply CubicAlgebra.ext <;> simp [cubicOps, castCubic, h.add, h.sub, h.mul, h.red, h.bind, hd] <;> ring
  sq x := by
    apply CubicAlgebra.ext <;> simp [cubicOps, castCubic, h.add, h.sq, h.mul, h.red, h.bind, hd] <;> ring
  red x := by apply CubicAlgebra.ext <;> simp [cubicOps, castCubic, h.red]
  bind x f := by rcases x with ⟨x1, x2, x3⟩; simp [cubicOps, h.bind]

private theorem ofQi_mul {Y : Type} [CommRing Y] (a1 b1 a2 b2 : Qi Y) :
    ofQi (a1 * a2 + (⟨0, 1⟩ : Qi Y) * (b1 * b2)) (a1 * b2 + b1 * a2) = ofQi a1 b1 * ofQi a2 b2 := by
  rw [Cyc8.mul_eq]; apply Cyc8.ext <;> simp [ofQi, Cyc8.mul, Cyc8.mulX, Cyc8.smul] <;> ring

private theorem ofCyc8_mul {Y : Type} [CommRing Y] (a1 b1 a2 b2 : Cyc8 Y) :
    ofCyc8 (a1 * a2 + (⟨0, 1, 0, 0⟩ : Cyc8 Y) * (b1 * b2)) (a1 * b2 + b1 * a2) = ofCyc8 a1 b1 * ofCyc8 a2 b2 := by
  rw [Cyc16.mul_eq]; simp only [Cyc8.mul_eq]
  apply Cyc16.ext <;> simp [ofCyc8, Cyc8.mul, Cyc8.mulX, Cyc8.smul, Cyc16.mul, Cyc16.mulX, Cyc16.smul] <;> ring

theorem q8Good {X Y : Type} [CommRing Y] {o : Ops X} {c : X → Y} (h : Good o c) :
    Good (q8Ops o) (cast8 c) := by
  have hi := qiGood h
  have hI : ∀ x, castI c (mulI o x) = (⟨0, 1⟩ : Qi Y) * castI c x := fun x => by
    ext <;> simp [mulI, castI, h.neg]
  exact
    { add := fun x y => by apply Cyc8.ext <;> simp [q8Ops, quadOps, cast8, ofQi, hi.add]
      neg := fun x => by apply Cyc8.ext <;> simp [q8Ops, quadOps, cast8, ofQi, hi.neg]
      sub := fun x y => by apply Cyc8.ext <;> simp [q8Ops, quadOps, cast8, ofQi, hi.sub]
      mul := fun x y => by
        simp only [q8Ops, quadOps, cast8, hi.bind, hi.red, hi.add, hi.sub, hi.mul, hI]
        rw [← ofQi_mul]
        congr 1; ring
      sq := fun x => by
        simp only [q8Ops, quadOps, cast8, hi.bind, hi.red, hi.add, hi.sq, hi.mul, hI]
        rw [← ofQi_mul]
        congr 1; ring
      red := fun x => by apply Cyc8.ext <;> simp [q8Ops, quadOps, cast8, ofQi, hi.red]
      bind := fun x f => by rcases x with ⟨x1, x2⟩; simp [q8Ops, quadOps, hi.bind] }

theorem q16Good {X Y : Type} [CommRing Y] {o : Ops X} {c : X → Y} (h : Good o c) :
    Good (q16Ops o) (cast16 c) := by
  have h8 := q8Good h
  have hZ : ∀ x, cast8 c (mulZ8 o x) = (⟨0, 1, 0, 0⟩ : Cyc8 Y) * cast8 c x := fun x => by
    rw [Cyc8.mul_eq]; apply Cyc8.ext <;> simp [mulZ8, mulI, cast8, ofQi, castI, h.neg, Cyc8.mul, Cyc8.mulX, Cyc8.smul]
  exact
    { add := fun x y => by apply Cyc16.ext <;> simp [q16Ops, quadOps, cast16, ofCyc8, h8.add]
      neg := fun x => by apply Cyc16.ext <;> simp [q16Ops, quadOps, cast16, ofCyc8, h8.neg]
      sub := fun x y => by apply Cyc16.ext <;> simp [q16Ops, quadOps, cast16, ofCyc8, h8.sub]
      mul := fun x y => by
        simp only [q16Ops, quadOps, cast16, h8.bind, h8.red, h8.add, h8.sub, h8.mul, hZ]
        rw [← ofCyc8_mul]
        congr 1; ring
      sq := fun x => by
        simp only [q16Ops, quadOps, cast16, h8.bind, h8.red, h8.add, h8.sq, h8.mul, hZ]
        rw [← ofCyc8_mul]
        congr 1; ring
      red := fun x => by apply Cyc16.ext <;> simp [q16Ops, quadOps, cast16, ofCyc8, h8.red]
      bind := fun x f => by rcases x with ⟨x1, x2⟩; simp [q16Ops, quadOps, h8.bind] }

theorem q9Good {X Y : Type} [CommRing Y] {o : Ops X} {c : X → Y} (h : Good o c) :
    Good (q9Ops o) (cast9 c) :=
  cubicGood (qwGood h) (fun x => by ext <;> simp [mulW, castW, h.neg, h.sub, sub_eq_add_neg])

private theorem kara2_cast {X Y : Type} [CommRing Y] {o : Ops X} {c : X → Y} (h : Good o c)
    (a0 a1 b0 b1 : X) :
    let P := kara2 o a0 a1 b0 b1
    c P.1 = c a0 * c b0 ∧
    c P.2.1 = c a0 * c b1 + c a1 * c b0 ∧
    c P.2.2 = c a1 * c b1 := by
  dsimp only [kara2]
  simp only [h.bind, h.mul, h.add, h.sub, h.red]
  refine ⟨trivial, ?_, trivial⟩; ring

private theorem kara3_cast {X Y : Type} [CommRing Y] {o : Ops X} {c : X → Y} (h : Good o c)
    (a0 a1 a2 b0 b1 b2 : X) :
    let P := kara3 o a0 a1 a2 b0 b1 b2
    c P.1 = c a0 * c b0 ∧
    c P.2.1 = c a0 * c b1 + c a1 * c b0 ∧
    c P.2.2.1 = c a0 * c b2 + c a1 * c b1 + c a2 * c b0 ∧
    c P.2.2.2.1 = c a1 * c b2 + c a2 * c b1 ∧
    c P.2.2.2.2 = c a2 * c b2 := by
  dsimp only [kara3]
  simp only [h.bind, h.mul, h.add, h.sub, h.red]
  refine ⟨trivial, ?_, ?_, ?_, trivial⟩ <;> ring

private theorem kara4_cast {X Y : Type} [CommRing Y] {o : Ops X} {c : X → Y} (h : Good o c)
    (a b : X4T X) :
    let P := kara4 o a b
    c P.1 = c a.1 * c b.1 ∧
    c P.2.1 = c a.1 * c b.2.1 + c a.2.1 * c b.1 ∧
    c P.2.2.1 = c a.1 * c b.2.2.1 + c a.2.1 * c b.2.1 + c a.2.2.1 * c b.1 ∧
    c P.2.2.2.1 = c a.1 * c b.2.2.2 + c a.2.1 * c b.2.2.1 + c a.2.2.1 * c b.2.1 + c a.2.2.2 * c b.1 ∧
    c P.2.2.2.2.1 = c a.2.1 * c b.2.2.2 + c a.2.2.1 * c b.2.2.1 + c a.2.2.2 * c b.2.1 ∧
    c P.2.2.2.2.2.1 = c a.2.2.1 * c b.2.2.2 + c a.2.2.2 * c b.2.2.1 ∧
    c P.2.2.2.2.2.2 = c a.2.2.2 * c b.2.2.2 := by
  have hL := kara2_cast h a.1 a.2.1 b.1 b.2.1
  have hH := kara2_cast h a.2.2.1 a.2.2.2 b.2.2.1 b.2.2.2
  have hM := kara2_cast h (o.add a.1 a.2.2.1) (o.add a.2.1 a.2.2.2) (o.add b.1 b.2.2.1) (o.add b.2.1 b.2.2.2)
  rcases hLeq : kara2 o a.1 a.2.1 b.1 b.2.1 with ⟨l0, l1, l2⟩
  rcases hHeq : kara2 o a.2.2.1 a.2.2.2 b.2.2.1 b.2.2.2 with ⟨h0, h1, h2⟩
  rcases hMeq : kara2 o (o.add a.1 a.2.2.1) (o.add a.2.1 a.2.2.2) (o.add b.1 b.2.2.1) (o.add b.2.1 b.2.2.2) with ⟨m0, m1, m2⟩
  rw [hLeq] at hL; rw [hHeq] at hH; rw [hMeq] at hM
  dsimp only [kara4]; simp only [h.bind]; rw [hLeq, hHeq, hMeq]
  simp only [h.add, h.sub, h.red]
  rw [hL.1, hL.2.1, hL.2.2, hH.1, hH.2.1, hH.2.2, hM.1, hM.2.1, hM.2.2]
  simp only [h.add]
  refine ⟨trivial, trivial, ?_, ?_, ?_, trivial, trivial⟩ <;> ring

private theorem kara6_cast {X Y : Type} [CommRing Y] {o : Ops X} {c : X → Y} (h : Good o c)
    (a b : X6T X) :
    let P := kara6 o a b
    c P.1 = c a.1 * c b.1 ∧
    c P.2.1 = c a.1 * c b.2.1 + c a.2.1 * c b.1 ∧
    c P.2.2.1 = c a.1 * c b.2.2.1 + c a.2.1 * c b.2.1 + c a.2.2.1 * c b.1 ∧
    c P.2.2.2.1 = c a.1 * c b.2.2.2.1 + c a.2.1 * c b.2.2.1 + c a.2.2.1 * c b.2.1 + c a.2.2.2.1 * c b.1 ∧
    c P.2.2.2.2.1 = c a.1 * c b.2.2.2.2.1 + c a.2.1 * c b.2.2.2.1 + c a.2.2.1 * c b.2.2.1 + c a.2.2.2.1 * c b.2.1 + c a.2.2.2.2.1 * c b.1 ∧
    c P.2.2.2.2.2.1 = c a.1 * c b.2.2.2.2.2 + c a.2.1 * c b.2.2.2.2.1 + c a.2.2.1 * c b.2.2.2.1 + c a.2.2.2.1 * c b.2.2.1 + c a.2.2.2.2.1 * c b.2.1 + c a.2.2.2.2.2 * c b.1 ∧
    c P.2.2.2.2.2.2.1 = c a.2.1 * c b.2.2.2.2.2 + c a.2.2.1 * c b.2.2.2.2.1 + c a.2.2.2.1 * c b.2.2.2.1 + c a.2.2.2.2.1 * c b.2.2.1 + c a.2.2.2.2.2 * c b.2.1 ∧
    c P.2.2.2.2.2.2.2.1 = c a.2.2.1 * c b.2.2.2.2.2 + c a.2.2.2.1 * c b.2.2.2.2.1 + c a.2.2.2.2.1 * c b.2.2.2.1 + c a.2.2.2.2.2 * c b.2.2.1 ∧
    c P.2.2.2.2.2.2.2.2.1 = c a.2.2.2.1 * c b.2.2.2.2.2 + c a.2.2.2.2.1 * c b.2.2.2.2.1 + c a.2.2.2.2.2 * c b.2.2.2.1 ∧
    c P.2.2.2.2.2.2.2.2.2.1 = c a.2.2.2.2.1 * c b.2.2.2.2.2 + c a.2.2.2.2.2 * c b.2.2.2.2.1 ∧
    c P.2.2.2.2.2.2.2.2.2.2 = c a.2.2.2.2.2 * c b.2.2.2.2.2 := by
  have hL := kara3_cast h a.1 a.2.1 a.2.2.1 b.1 b.2.1 b.2.2.1
  have hH := kara3_cast h a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2 b.2.2.2.1 b.2.2.2.2.1 b.2.2.2.2.2
  have hM := kara3_cast h (o.add a.1 a.2.2.2.1) (o.add a.2.1 a.2.2.2.2.1) (o.add a.2.2.1 a.2.2.2.2.2)
                          (o.add b.1 b.2.2.2.1) (o.add b.2.1 b.2.2.2.2.1) (o.add b.2.2.1 b.2.2.2.2.2)
  rcases hLeq : kara3 o a.1 a.2.1 a.2.2.1 b.1 b.2.1 b.2.2.1 with ⟨l0, l1, l2, l3, l4⟩
  rcases hHeq : kara3 o a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2 b.2.2.2.1 b.2.2.2.2.1 b.2.2.2.2.2 with ⟨h0, h1, h2, h3, h4⟩
  rcases hMeq : kara3 o (o.add a.1 a.2.2.2.1) (o.add a.2.1 a.2.2.2.2.1) (o.add a.2.2.1 a.2.2.2.2.2)
                        (o.add b.1 b.2.2.2.1) (o.add b.2.1 b.2.2.2.2.1) (o.add b.2.2.1 b.2.2.2.2.2) with ⟨m0, m1, m2, m3, m4⟩
  rw [hLeq] at hL; rw [hHeq] at hH; rw [hMeq] at hM
  dsimp only [kara6]; simp only [h.bind]; rw [hLeq, hHeq, hMeq]
  simp only [h.add, h.sub, h.red]
  rw [hL.1, hL.2.1, hL.2.2.1, hL.2.2.2.1, hL.2.2.2.2,
      hH.1, hH.2.1, hH.2.2.1, hH.2.2.2.1, hH.2.2.2.2,
      hM.1, hM.2.1, hM.2.2.1, hM.2.2.2.1, hM.2.2.2.2]
  simp only [h.add]
  refine ⟨trivial, trivial, trivial, ?_, ?_, ?_, ?_, ?_, trivial, trivial, trivial⟩ <;> ring

theorem q5Good {X Y : Type} [CommRing Y] {o : Ops X} {c : X → Y} (h : Good o c) :
    Good (q5Ops o) (cast5 c) where
  add x y := by apply Cyc5.ext <;> simp [q5Ops, cast5, h.add]
  neg x := by apply Cyc5.ext <;> simp [q5Ops, cast5, h.neg]
  sub x y := by apply Cyc5.ext <;> simp [q5Ops, cast5, h.sub]
  mul x y := by
    have hk := kara4_cast h x y
    rcases hP : kara4 o x y with ⟨p0, p1, p2, p3, p4, p5, p6⟩
    rw [hP] at hk
    dsimp only [q5Ops]; rw [hP]
    apply Cyc5.ext <;> simp only [cast5, h.bind, h.red, h.sub, h.add, Cyc5.mul_c0, Cyc5.mul_c1, Cyc5.mul_c2, Cyc5.mul_c3,
      hk.1, hk.2.1, hk.2.2.1, hk.2.2.2.1, hk.2.2.2.2.1, hk.2.2.2.2.2.1, hk.2.2.2.2.2.2]
  sq x := by
    have hk := kara4_cast h x x
    rcases hP : kara4 o x x with ⟨p0, p1, p2, p3, p4, p5, p6⟩
    rw [hP] at hk
    dsimp only [q5Ops]; rw [hP]
    apply Cyc5.ext <;> simp only [cast5, h.bind, h.red, h.sub, h.add, Cyc5.mul_c0, Cyc5.mul_c1, Cyc5.mul_c2, Cyc5.mul_c3,
      hk.1, hk.2.1, hk.2.2.1, hk.2.2.2.1, hk.2.2.2.2.1, hk.2.2.2.2.2.1, hk.2.2.2.2.2.2]
  red x := by apply Cyc5.ext <;> simp [q5Ops, cast5, h.red]
  bind x f := by rcases x with ⟨x0, x1, x2, x3⟩; simp [q5Ops, h.bind]

theorem q7Good {X Y : Type} [CommRing Y] {o : Ops X} {c : X → Y} (h : Good o c) :
    Good (q7Ops o) (cast7 c) where
  add x y := by apply Cyc7.ext <;> simp [q7Ops, cast7, h.add]
  neg x := by apply Cyc7.ext <;> simp [q7Ops, cast7, h.neg]
  sub x y := by apply Cyc7.ext <;> simp [q7Ops, cast7, h.sub]
  mul x y := by
    have hk := kara6_cast h x y
    rcases hP : kara6 o x y with ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩
    rw [hP] at hk
    dsimp only [q7Ops]; rw [hP]
    apply Cyc7.ext <;> simp only [cast7, h.bind, h.red, h.sub, h.add,
      Cyc7.mul_c0, Cyc7.mul_c1, Cyc7.mul_c2, Cyc7.mul_c3, Cyc7.mul_c4, Cyc7.mul_c5,
      hk.1, hk.2.1, hk.2.2.1, hk.2.2.2.1, hk.2.2.2.2.1, hk.2.2.2.2.2.1, hk.2.2.2.2.2.2.1,
      hk.2.2.2.2.2.2.2.1, hk.2.2.2.2.2.2.2.2.1, hk.2.2.2.2.2.2.2.2.2.1, hk.2.2.2.2.2.2.2.2.2.2]
  sq x := by
    have hk := kara6_cast h x x
    rcases hP : kara6 o x x with ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩
    rw [hP] at hk
    dsimp only [q7Ops]; rw [hP]
    apply Cyc7.ext <;> simp only [cast7, h.bind, h.red, h.sub, h.add,
      Cyc7.mul_c0, Cyc7.mul_c1, Cyc7.mul_c2, Cyc7.mul_c3, Cyc7.mul_c4, Cyc7.mul_c5,
      hk.1, hk.2.1, hk.2.2.1, hk.2.2.2.1, hk.2.2.2.2.1, hk.2.2.2.2.2.1, hk.2.2.2.2.2.2.1,
      hk.2.2.2.2.2.2.2.1, hk.2.2.2.2.2.2.2.2.1, hk.2.2.2.2.2.2.2.2.2.1, hk.2.2.2.2.2.2.2.2.2.2]
  red x := by apply Cyc7.ext <;> simp [q7Ops, cast7, h.red]
  bind x f := by rcases x with ⟨x0, x1, x2, x3, x4, x5⟩; simp [q7Ops, h.bind]

section KaraPolyProofs
open Polynomial

private noncomputable def polyOf {Y : Type} [CommRing Y] (n : ℕ) (f : ℕ → Y) : Y[X] :=
  ∑ i ∈ range n, C (f i) * X ^ i

private theorem polyOf_coeff {Y : Type} [CommRing Y] (n : ℕ) (f : ℕ → Y) (k : ℕ) :
    (polyOf n f).coeff k = if k < n then f k else 0 := by
  unfold polyOf
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hk : k < n
  · rw [ite_eq_left hk, Finset.sum_eq_single k]
    · simp
    · intro i _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (mem_range.mpr hk) h
  · rw [ite_eq_right hk, Finset.sum_eq_zero]
    intro i hi; have := mem_range.mp hi; simp [show k ≠ i by omega]

private theorem polyOf_split {Y : Type} [CommRing Y] (lo hi : ℕ) (f : ℕ → Y) :
    polyOf (lo + hi) f = polyOf lo f + X ^ lo * polyOf hi (fun i => f (lo + i)) := by
  unfold polyOf
  rw [Finset.sum_range_add, Finset.mul_sum]
  congr 1; apply sum_congr rfl; intro i _; rw [pow_add]; ring

private theorem polyOf_add {Y : Type} [CommRing Y] (n : ℕ) (f g : ℕ → Y) :
    polyOf n (fun i => f i + g i) = polyOf n f + polyOf n g := by
  unfold polyOf; rw [← Finset.sum_add_distrib]
  apply sum_congr rfl; intro i _; rw [map_add, add_mul]

private theorem kara_poly_id {Y : Type} [CommRing Y] (lo : ℕ) (aL aH bL bH : Y[X]) :
    (aL + X ^ lo * aH) * (bL + X ^ lo * bH) =
      aL * bL + X ^ lo * ((aL + aH) * (bL + bH) - (aL * bL + aH * bH)) + X ^ (2 * lo) * (aH * bH) := by
  rw [show 2 * lo = lo + lo by omega, pow_add]; ring

private theorem kara_coeff_combine {Y : Type} [CommRing Y] (lo hi : ℕ) (hlo : 0 < lo) (hle : lo ≤ hi)
    (aL aH bL bH : Y[X]) (P L H M : ℕ → Y)
    (hL : polyOf (2 * lo - 1) L = aL * bL)
    (hH : polyOf (2 * hi - 1) H = aH * bH)
    (hM : polyOf (2 * hi - 1) M = (aL + aH) * (bL + bH))
    (hL0 : ∀ k ≥ 2 * lo - 1, L k = 0)
    (hH0 : ∀ k ≥ 2 * hi - 1, H k = 0)
    (hM0 : ∀ k ≥ 2 * hi - 1, M k = 0)
    (hP : ∀ k < 2 * (lo + hi) - 1,
      P k = L k + (if lo ≤ k then M (k - lo) - (L (k - lo) + H (k - lo)) else 0) +
        (if 2 * lo ≤ k then H (k - 2 * lo) else 0)) :
    polyOf (2 * (lo + hi) - 1) P = (aL + X ^ lo * aH) * (bL + X ^ lo * bH) := by
  have cL : ∀ k, (aL * bL).coeff k = L k := fun k => by
    rw [← hL, polyOf_coeff]
    by_cases hk : k < 2 * lo - 1
    · simp [hk]
    · simp [hk, hL0 k (by omega)]
  have cH : ∀ k, (aH * bH).coeff k = H k := fun k => by
    rw [← hH, polyOf_coeff]
    by_cases hk : k < 2 * hi - 1
    · simp [hk]
    · simp [hk, hH0 k (by omega)]
  have cM : ∀ k, ((aL + aH) * (bL + bH)).coeff k = M k := fun k => by
    rw [← hM, polyOf_coeff]
    by_cases hk : k < 2 * hi - 1
    · simp [hk]
    · simp [hk, hM0 k (by omega)]
  rw [kara_poly_id]
  ext k
  rw [polyOf_coeff]
  simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow_mul', Polynomial.coeff_sub, cL, cH, cM]
  by_cases hk : k < 2 * (lo + hi) - 1
  · rw [ite_eq_left hk]; exact hP k hk
  · rw [ite_eq_right hk]
    have hlz : L k = 0 := hL0 k (by omega)
    rw [hlz, zero_add]
    have hmz : (if lo ≤ k then M (k - lo) - (L (k - lo) + H (k - lo)) else 0) = 0 := by
      split_ifs with hge
      · rw [hM0 _ (by omega), hL0 _ (by omega), hH0 _ (by omega)]; ring
      · rfl
    have hhz : (if 2 * lo ≤ k then H (k - 2 * lo) else 0) = 0 := by
      split_ifs with hge
      · exact hH0 _ (by omega)
      · rfl
    rw [hmz, hhz, add_zero]

private theorem poly_mul_eq_zero_ge {Y : Type} [CommRing Y] (m : ℕ) (f g : ℕ → Y) {k : ℕ} (hk : 2 * m - 1 ≤ k) :
    (polyOf m f * polyOf m g).coeff k = 0 := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (polyOf m f).coeff i * (polyOf m g).coeff j)]
  apply Finset.sum_eq_zero; intro i _
  simp only [polyOf_coeff]
  by_cases h1 : i < m
  · have h2 : ¬ k - i < m := by omega
    simp [h1, h2]
  · simp [h1]

private def g2 {A Y : Type} [Zero Y] (c : A → Y) (a0 a1 : A) : ℕ → Y | 0 => c a0 | 1 => c a1 | _ => 0
private def g3 {A Y : Type} [Zero Y] (c : A → Y) (a0 a1 a2 : A) : ℕ → Y | 0 => c a0 | 1 => c a1 | 2 => c a2 | _ => 0
private def g5 {A Y : Type} [Zero Y] (c : A → Y) (x : X5T A) : ℕ → Y
  | 0 => c x.1 | 1 => c x.2.1 | 2 => c x.2.2.1 | 3 => c x.2.2.2.1 | 4 => c x.2.2.2.2 | _ => 0
private def g6 {A Y : Type} [Zero Y] (c : A → Y) (x : X6T A) : ℕ → Y
  | 0 => c x.1 | 1 => c x.2.1 | 2 => c x.2.2.1 | 3 => c x.2.2.2.1 | 4 => c x.2.2.2.2.1 | 5 => c x.2.2.2.2.2 | _ => 0
private def g10 {A Y : Type} [Zero Y] (c : A → Y) (x : X10T A) (k : ℕ) : Y :=
  if k < 5 then g5 c x.1 k else g5 c x.2 (k - 5)
private def g11 {A Y : Type} [Zero Y] (c : A → Y) (x : X11T A) (k : ℕ) : Y :=
  if k < 5 then g5 c x.1 k else g6 c x.2 (k - 5)
private def g22 {A Y : Type} [Zero Y] (c : A → Y) (x : X22T A) (k : ℕ) : Y :=
  if k < 11 then g11 c x.1 k else g11 c x.2 (k - 11)

private def gp3 {A Y : Type} [Zero Y] (c : A → Y) (x : A × A × A) : ℕ → Y
  | 0 => c (x.1) | 1 => c (x.2.1) | 2 => c (x.2.2) | _ => 0
private def gp5 {A Y : Type} [Zero Y] (c : A → Y) (x : A × A × A × A × A) : ℕ → Y
  | 0 => c (x.1) | 1 => c (x.2.1) | 2 => c (x.2.2.1) | 3 => c (x.2.2.2.1) | 4 => c (x.2.2.2.2) | _ => 0
private def gp9 {A Y : Type} [Zero Y] (c : A → Y) (x : A × A × A × A × A × A × A × A × A) : ℕ → Y
  | 0 => c (x.1) | 1 => c (x.2.1) | 2 => c (x.2.2.1) | 3 => c (x.2.2.2.1) | 4 => c (x.2.2.2.2.1) | 5 => c (x.2.2.2.2.2.1) | 6 => c (x.2.2.2.2.2.2.1) | 7 => c (x.2.2.2.2.2.2.2.1) | 8 => c (x.2.2.2.2.2.2.2.2) | _ => 0
private def gp11 {A Y : Type} [Zero Y] (c : A → Y) (x : A × A × A × A × A × A × A × A × A × A × A) : ℕ → Y
  | 0 => c (x.1) | 1 => c (x.2.1) | 2 => c (x.2.2.1) | 3 => c (x.2.2.2.1) | 4 => c (x.2.2.2.2.1) | 5 => c (x.2.2.2.2.2.1) | 6 => c (x.2.2.2.2.2.2.1) | 7 => c (x.2.2.2.2.2.2.2.1) | 8 => c (x.2.2.2.2.2.2.2.2.1) | 9 => c (x.2.2.2.2.2.2.2.2.2.1) | 10 => c (x.2.2.2.2.2.2.2.2.2.2) | _ => 0
private def gp19 {A Y : Type} [Zero Y] (c : A → Y) (x : A × A × A × A × A × A × A × A × A × A × A × A × A × A × A × A × A × A × A) : ℕ → Y
  | 0 => c (x.1) | 1 => c (x.2.1) | 2 => c (x.2.2.1) | 3 => c (x.2.2.2.1) | 4 => c (x.2.2.2.2.1) | 5 => c (x.2.2.2.2.2.1) | 6 => c (x.2.2.2.2.2.2.1) | 7 => c (x.2.2.2.2.2.2.2.1) | 8 => c (x.2.2.2.2.2.2.2.2.1) | 9 => c (x.2.2.2.2.2.2.2.2.2.1) | 10 => c (x.2.2.2.2.2.2.2.2.2.2.1) | 11 => c (x.2.2.2.2.2.2.2.2.2.2.2.1) | 12 => c (x.2.2.2.2.2.2.2.2.2.2.2.2.1) | 13 => c (x.2.2.2.2.2.2.2.2.2.2.2.2.2.1) | 14 => c (x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) | 15 => c (x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) | 16 => c (x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) | 17 => c (x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) | 18 => c (x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2) | _ => 0
private def gp21 {A Y : Type} [Zero Y] (c : A → Y) (x : A × A × A × A × A × A × A × A × A × A × A × A × A × A × A × A × A × A × A × A × A) : ℕ → Y
  | 0 => c (x.1) | 1 => c (x.2.1) | 2 => c (x.2.2.1) | 3 => c (x.2.2.2.1) | 4 => c (x.2.2.2.2.1) | 5 => c (x.2.2.2.2.2.1) | 6 => c (x.2.2.2.2.2.2.1) | 7 => c (x.2.2.2.2.2.2.2.1) | 8 => c (x.2.2.2.2.2.2.2.2.1) | 9 => c (x.2.2.2.2.2.2.2.2.2.1) | 10 => c (x.2.2.2.2.2.2.2.2.2.2.1) | 11 => c (x.2.2.2.2.2.2.2.2.2.2.2.1) | 12 => c (x.2.2.2.2.2.2.2.2.2.2.2.2.1) | 13 => c (x.2.2.2.2.2.2.2.2.2.2.2.2.2.1) | 14 => c (x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) | 15 => c (x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) | 16 => c (x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) | 17 => c (x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) | 18 => c (x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) | 19 => c (x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) | 20 => c (x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2) | _ => 0
private def gp43 {A Y : Type} [Zero Y] (c : A → Y) (x : A × A × A × A × A × A × A × A × A × A × A × A × A × A × A × A × A × A × A × A × A × A × A × A × A × A × A × A × A × A × A × A × A × A × A × A × A × A × A × A × A × A × A) : ℕ → Y
  | 0 => c (x.1) | 1 => c (x.2.1) | 2 => c (x.2.2.1) | 3 => c (x.2.2.2.1) | 4 => c (x.2.2.2.2.1) | 5 => c (x.2.2.2.2.2.1) | 6 => c (x.2.2.2.2.2.2.1) | 7 => c (x.2.2.2.2.2.2.2.1) | 8 => c (x.2.2.2.2.2.2.2.2.1) | 9 => c (x.2.2.2.2.2.2.2.2.2.1) | 10 => c (x.2.2.2.2.2.2.2.2.2.2.1) | 11 => c (x.2.2.2.2.2.2.2.2.2.2.2.1) | 12 => c (x.2.2.2.2.2.2.2.2.2.2.2.2.1) | 13 => c (x.2.2.2.2.2.2.2.2.2.2.2.2.2.1) | 14 => c (x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) | 15 => c (x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) | 16 => c (x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) | 17 => c (x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) | 18 => c (x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) | 19 => c (x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) | 20 => c (x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) | 21 => c (x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) | 22 => c (x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) | 23 => c (x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) | 24 => c (x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) | 25 => c (x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) | 26 => c (x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) | 27 => c (x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) | 28 => c (x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) | 29 => c (x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) | 30 => c (x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) | 31 => c (x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) | 32 => c (x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) | 33 => c (x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) | 34 => c (x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) | 35 => c (x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) | 36 => c (x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) | 37 => c (x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) | 38 => c (x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) | 39 => c (x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) | 40 => c (x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) | 41 => c (x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) | 42 => c (x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2) | _ => 0

private theorem kara2_poly {A Y : Type} [CommRing Y] {o : Ops A} {c : A → Y} (h : Good o c)
    (a0 a1 b0 b1 : A) :
    polyOf 3 (gp3 c (kara2 o a0 a1 b0 b1)) = polyOf 2 (g2 c a0 a1) * polyOf 2 (g2 c b0 b1) := by
  have hk := kara2_cast h a0 a1 b0 b1
  rcases hP : kara2 o a0 a1 b0 b1 with ⟨p0, p1, p2⟩
  rw [hP] at hk
  ext k
  rw [polyOf_coeff, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (polyOf 2 (g2 c a0 a1)).coeff i * (polyOf 2 (g2 c b0 b1)).coeff j)]
  by_cases hlt : k < 3
  · interval_cases k <;> simp [gp3, g2, polyOf_coeff, hk.1, hk.2.1, hk.2.2, sum_range_succ]
  · rw [ite_eq_right hlt]; symm; apply Finset.sum_eq_zero; intro i _; simp only [polyOf_coeff]; split_ifs <;> first | omega | simp

private theorem kara3_poly {A Y : Type} [CommRing Y] {o : Ops A} {c : A → Y} (h : Good o c)
    (a0 a1 a2 b0 b1 b2 : A) :
    polyOf 5 (gp5 c (kara3 o a0 a1 a2 b0 b1 b2)) = polyOf 3 (g3 c a0 a1 a2) * polyOf 3 (g3 c b0 b1 b2) := by
  have hk := kara3_cast h a0 a1 a2 b0 b1 b2
  rcases hP : kara3 o a0 a1 a2 b0 b1 b2 with ⟨p0, p1, p2, p3, p4⟩
  rw [hP] at hk
  ext k
  rw [polyOf_coeff, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (polyOf 3 (g3 c a0 a1 a2)).coeff i * (polyOf 3 (g3 c b0 b1 b2)).coeff j)]
  by_cases hlt : k < 5
  · interval_cases k <;> simp [gp5, g3, polyOf_coeff, hk.1, hk.2.1, hk.2.2.1, hk.2.2.2.1, hk.2.2.2.2, sum_range_succ]
  · rw [ite_eq_right hlt]; symm; apply Finset.sum_eq_zero; intro i _; simp only [polyOf_coeff]; split_ifs <;> first | omega | simp

private theorem kara6_poly {A Y : Type} [CommRing Y] {o : Ops A} {c : A → Y} (h : Good o c)
    (a b : X6T A) :
    polyOf 11 (gp11 c (kara6 o a b)) = polyOf 6 (g6 c a) * polyOf 6 (g6 c b) := by
  have hk := kara6_cast h a b
  rcases hP : kara6 o a b with ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩
  rw [hP] at hk
  ext k
  rw [polyOf_coeff, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (polyOf 6 (g6 c a)).coeff i * (polyOf 6 (g6 c b)).coeff j)]
  by_cases hlt : k < 11
  · interval_cases k <;> simp [gp11, g6, polyOf_coeff, hk.1, hk.2.1, hk.2.2.1, hk.2.2.2.1, hk.2.2.2.2.1,
      hk.2.2.2.2.2.1, hk.2.2.2.2.2.2.1, hk.2.2.2.2.2.2.2.1, hk.2.2.2.2.2.2.2.2.1,
      hk.2.2.2.2.2.2.2.2.2.1, hk.2.2.2.2.2.2.2.2.2.2, sum_range_succ]
  · rw [ite_eq_right hlt]; symm; apply Finset.sum_eq_zero; intro i _; simp only [polyOf_coeff]; split_ifs <;> first | omega | simp

private theorem kara5_poly {A Y : Type} [CommRing Y] {o : Ops A} {c : A → Y} (h : Good o c)
    (a b : X5T A) :
    polyOf 9 (gp9 c (kara5 o a b)) = polyOf 5 (g5 c a) * polyOf 5 (g5 c b) := by
  have ha : polyOf 5 (g5 c a) = polyOf 2 (g2 c a.1 a.2.1) + X ^ 2 * polyOf 3 (g3 c a.2.2.1 a.2.2.2.1 a.2.2.2.2) := by
    rw [show (5 : ℕ) = 2 + 3 by decide, polyOf_split 2 3]
    apply congrArg₂ (· + ·)
    · apply sum_congr rfl; intro i hi; have := mem_range.mp hi; interval_cases i <;> rfl
    · apply congrArg (X ^ 2 * ·); apply sum_congr rfl; intro i hi; have := mem_range.mp hi; interval_cases i <;> rfl
  have hb : polyOf 5 (g5 c b) = polyOf 2 (g2 c b.1 b.2.1) + X ^ 2 * polyOf 3 (g3 c b.2.2.1 b.2.2.2.1 b.2.2.2.2) := by
    rw [show (5 : ℕ) = 2 + 3 by decide, polyOf_split 2 3]
    apply congrArg₂ (· + ·)
    · apply sum_congr rfl; intro i hi; have := mem_range.mp hi; interval_cases i <;> rfl
    · apply congrArg (X ^ 2 * ·); apply sum_congr rfl; intro i hi; have := mem_range.mp hi; interval_cases i <;> rfl
  have haM : polyOf 3 (g3 c (o.add a.1 a.2.2.1) (o.add a.2.1 a.2.2.2.1) a.2.2.2.2) =
      polyOf 2 (g2 c a.1 a.2.1) + polyOf 3 (g3 c a.2.2.1 a.2.2.2.1 a.2.2.2.2) := by
    ext k; simp only [Polynomial.coeff_add, polyOf_coeff]
    by_cases hk : k < 3
    · interval_cases k <;> simp [g2, g3, h.add]
    · simp [hk, show ¬ k < 2 by omega]
  have hbM : polyOf 3 (g3 c (o.add b.1 b.2.2.1) (o.add b.2.1 b.2.2.2.1) b.2.2.2.2) =
      polyOf 2 (g2 c b.1 b.2.1) + polyOf 3 (g3 c b.2.2.1 b.2.2.2.1 b.2.2.2.2) := by
    ext k; simp only [Polynomial.coeff_add, polyOf_coeff]
    by_cases hk : k < 3
    · interval_cases k <;> simp [g2, g3, h.add]
    · simp [hk, show ¬ k < 2 by omega]
  have hL := kara2_poly h a.1 a.2.1 b.1 b.2.1
  have hH := kara3_poly h a.2.2.1 a.2.2.2.1 a.2.2.2.2 b.2.2.1 b.2.2.2.1 b.2.2.2.2
  have hM := kara3_poly h (o.add a.1 a.2.2.1) (o.add a.2.1 a.2.2.2.1) a.2.2.2.2 (o.add b.1 b.2.2.1) (o.add b.2.1 b.2.2.2.1) b.2.2.2.2
  rw [haM, hbM] at hM
  rw [ha, hb]
  rcases hLeq : kara2 o a.1 a.2.1 b.1 b.2.1 with ⟨l0, l1, l2⟩
  rcases hHeq : kara3 o a.2.2.1 a.2.2.2.1 a.2.2.2.2 b.2.2.1 b.2.2.2.1 b.2.2.2.2 with ⟨h0, h1, h2, h3, h4⟩
  rcases hMeq : kara3 o (o.add a.1 a.2.2.1) (o.add a.2.1 a.2.2.2.1) a.2.2.2.2 (o.add b.1 b.2.2.1) (o.add b.2.1 b.2.2.2.1) b.2.2.2.2 with ⟨m0, m1, m2, m3, m4⟩
  rw [hLeq] at hL; rw [hHeq] at hH; rw [hMeq] at hM
  dsimp only [kara5]; simp only [h.bind]; rw [hLeq, hHeq, hMeq]
  apply kara_coeff_combine 2 3 (by decide) (by decide) _ _ _ _ _ (gp3 c (l0, l1, l2)) (gp5 c (h0, h1, h2, h3, h4)) (gp5 c (m0, m1, m2, m3, m4))
    hL hH hM
  · intro k hk; rcases Nat.exists_eq_add_of_le' hk with ⟨m, rfl⟩; rfl
  · intro k hk; rcases Nat.exists_eq_add_of_le' hk with ⟨m, rfl⟩; rfl
  · intro k hk; rcases Nat.exists_eq_add_of_le' hk with ⟨m, rfl⟩; rfl
  · intro k hk; interval_cases k <;> simp [gp9, gp3, gp5, h.red, h.add, h.sub] <;> ring

private theorem kara10_poly {A Y : Type} [CommRing Y] {o : Ops A} {c : A → Y} (h : Good o c)
    (a b : X10T A) :
    polyOf 19 (gp19 c (kara10 o a b)) = polyOf 10 (g10 c a) * polyOf 10 (g10 c b) := by
  have ha : polyOf 10 (g10 c a) = polyOf 5 (g5 c a.1) + X ^ 5 * polyOf 5 (g5 c a.2) := by
    rw [show (10 : ℕ) = 5 + 5 by decide, polyOf_split 5 5]
    apply congrArg₂ (· + ·)
    · apply sum_congr rfl; intro i hi; simp [g10, mem_range.mp hi]
    · apply congrArg (X ^ 5 * ·); apply sum_congr rfl; intro i _; simp [g10]
  have hb : polyOf 10 (g10 c b) = polyOf 5 (g5 c b.1) + X ^ 5 * polyOf 5 (g5 c b.2) := by
    rw [show (10 : ℕ) = 5 + 5 by decide, polyOf_split 5 5]
    apply congrArg₂ (· + ·)
    · apply sum_congr rfl; intro i hi; simp [g10, mem_range.mp hi]
    · apply congrArg (X ^ 5 * ·); apply sum_congr rfl; intro i _; simp [g10]
  let aM : X5T A := (o.add a.1.1 a.2.1, o.add a.1.2.1 a.2.2.1, o.add a.1.2.2.1 a.2.2.2.1, o.add a.1.2.2.2.1 a.2.2.2.2.1, o.add a.1.2.2.2.2 a.2.2.2.2.2)
  let bM : X5T A := (o.add b.1.1 b.2.1, o.add b.1.2.1 b.2.2.1, o.add b.1.2.2.1 b.2.2.2.1, o.add b.1.2.2.2.1 b.2.2.2.2.1, o.add b.1.2.2.2.2 b.2.2.2.2.2)
  have haM : polyOf 5 (g5 c aM) = polyOf 5 (g5 c a.1) + polyOf 5 (g5 c a.2) := by
    rw [← polyOf_add]; apply sum_congr rfl; intro i hi; have := mem_range.mp hi; interval_cases i <;> simp [aM, g5, h.add]
  have hbM : polyOf 5 (g5 c bM) = polyOf 5 (g5 c b.1) + polyOf 5 (g5 c b.2) := by
    rw [← polyOf_add]; apply sum_congr rfl; intro i hi; have := mem_range.mp hi; interval_cases i <;> simp [bM, g5, h.add]
  have hL := kara5_poly h a.1 b.1
  have hH := kara5_poly h a.2 b.2
  have hM := kara5_poly h aM bM
  rw [haM, hbM] at hM
  rw [ha, hb]
  rcases hLeq : kara5 o a.1 b.1 with ⟨l0, l1, l2, l3, l4, l5, l6, l7, l8⟩
  rcases hHeq : kara5 o a.2 b.2 with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
  rcases hMeq : kara5 o aM bM with ⟨m0, m1, m2, m3, m4, m5, m6, m7, m8⟩
  rw [hLeq] at hL; rw [hHeq] at hH; rw [hMeq] at hM
  dsimp only [kara10]; simp only [h.bind]; rw [hLeq, hHeq]
  change polyOf 19 (gp19 c (match kara5 o aM bM with | _ => _)) = _
  rw [hMeq]
  apply kara_coeff_combine 5 5 (by decide) (by decide) _ _ _ _ _ (gp9 c (l0, l1, l2, l3, l4, l5, l6, l7, l8))
    (gp9 c (h0, h1, h2, h3, h4, h5, h6, h7, h8)) (gp9 c (m0, m1, m2, m3, m4, m5, m6, m7, m8))
    hL hH hM
  · intro k hk; rcases Nat.exists_eq_add_of_le' hk with ⟨m, rfl⟩; rfl
  · intro k hk; rcases Nat.exists_eq_add_of_le' hk with ⟨m, rfl⟩; rfl
  · intro k hk; rcases Nat.exists_eq_add_of_le' hk with ⟨m, rfl⟩; rfl
  · intro k hk; interval_cases k <;> simp [gp19, gp9, h.red, h.add, h.sub] <;> ring

private theorem kara11_poly {A Y : Type} [CommRing Y] {o : Ops A} {c : A → Y} (h : Good o c)
    (a b : X11T A) :
    polyOf 21 (gp21 c (kara11 o a b)) = polyOf 11 (g11 c a) * polyOf 11 (g11 c b) := by
  have ha : polyOf 11 (g11 c a) = polyOf 5 (g5 c a.1) + X ^ 5 * polyOf 6 (g6 c a.2) := by
    rw [show (11 : ℕ) = 5 + 6 by decide, polyOf_split 5 6]
    apply congrArg₂ (· + ·)
    · apply sum_congr rfl; intro i hi; simp [g11, mem_range.mp hi]
    · apply congrArg (X ^ 5 * ·); apply sum_congr rfl; intro i _; simp [g11]
  have hb : polyOf 11 (g11 c b) = polyOf 5 (g5 c b.1) + X ^ 5 * polyOf 6 (g6 c b.2) := by
    rw [show (11 : ℕ) = 5 + 6 by decide, polyOf_split 5 6]
    apply congrArg₂ (· + ·)
    · apply sum_congr rfl; intro i hi; simp [g11, mem_range.mp hi]
    · apply congrArg (X ^ 5 * ·); apply sum_congr rfl; intro i _; simp [g11]
  let aM : X6T A := (o.add a.1.1 a.2.1, o.add a.1.2.1 a.2.2.1, o.add a.1.2.2.1 a.2.2.2.1, o.add a.1.2.2.2.1 a.2.2.2.2.1, o.add a.1.2.2.2.2 a.2.2.2.2.2.1, a.2.2.2.2.2.2)
  let bM : X6T A := (o.add b.1.1 b.2.1, o.add b.1.2.1 b.2.2.1, o.add b.1.2.2.1 b.2.2.2.1, o.add b.1.2.2.2.1 b.2.2.2.2.1, o.add b.1.2.2.2.2 b.2.2.2.2.2.1, b.2.2.2.2.2.2)
  have haM : polyOf 6 (g6 c aM) = polyOf 5 (g5 c a.1) + polyOf 6 (g6 c a.2) := by
    ext k; simp only [Polynomial.coeff_add, polyOf_coeff]
    by_cases hk : k < 6
    · interval_cases k <;> simp [aM, g5, g6, h.add]
    · simp [hk, show ¬ k < 5 by omega]
  have hbM : polyOf 6 (g6 c bM) = polyOf 5 (g5 c b.1) + polyOf 6 (g6 c b.2) := by
    ext k; simp only [Polynomial.coeff_add, polyOf_coeff]
    by_cases hk : k < 6
    · interval_cases k <;> simp [bM, g5, g6, h.add]
    · simp [hk, show ¬ k < 5 by omega]
  have hL := kara5_poly h a.1 b.1
  have hH := kara6_poly h a.2 b.2
  have hM := kara6_poly h aM bM
  rw [haM, hbM] at hM
  rw [ha, hb]
  rcases hLeq : kara5 o a.1 b.1 with ⟨l0, l1, l2, l3, l4, l5, l6, l7, l8⟩
  rcases hHeq : kara6 o a.2 b.2 with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  rcases hMeq : kara6 o aM bM with ⟨m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10⟩
  rw [hLeq] at hL; rw [hHeq] at hH; rw [hMeq] at hM
  dsimp only [kara11]; simp only [h.bind]; rw [hLeq, hHeq]
  change polyOf 21 (gp21 c (match kara6 o aM bM with | _ => _)) = _
  rw [hMeq]
  apply kara_coeff_combine 5 6 (by decide) (by decide) _ _ _ _ _ (gp9 c (l0, l1, l2, l3, l4, l5, l6, l7, l8))
    (gp11 c (h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10))
    (gp11 c (m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10))
    hL hH hM
  · intro k hk; rcases Nat.exists_eq_add_of_le' hk with ⟨m, rfl⟩; rfl
  · intro k hk; rcases Nat.exists_eq_add_of_le' hk with ⟨m, rfl⟩; rfl
  · intro k hk; rcases Nat.exists_eq_add_of_le' hk with ⟨m, rfl⟩; rfl
  · intro k hk; interval_cases k <;> simp [gp21, gp9, gp11, h.red, h.add, h.sub] <;> ring

set_option maxHeartbeats 800000 in
private theorem kara22_poly {A Y : Type} [CommRing Y] {o : Ops A} {c : A → Y} (h : Good o c)
    (a b : X22T A) :
    polyOf 43 (gp43 c (kara22 o a b)) = polyOf 22 (g22 c a) * polyOf 22 (g22 c b) := by
  have ha : polyOf 22 (g22 c a) = polyOf 11 (g11 c a.1) + X ^ 11 * polyOf 11 (g11 c a.2) := by
    rw [show (22 : ℕ) = 11 + 11 by decide, polyOf_split 11 11]
    apply congrArg₂ (· + ·)
    · apply sum_congr rfl; intro i hi; simp [g22, mem_range.mp hi]
    · apply congrArg (X ^ 11 * ·); apply sum_congr rfl; intro i _; simp [g22]
  have hb : polyOf 22 (g22 c b) = polyOf 11 (g11 c b.1) + X ^ 11 * polyOf 11 (g11 c b.2) := by
    rw [show (22 : ℕ) = 11 + 11 by decide, polyOf_split 11 11]
    apply congrArg₂ (· + ·)
    · apply sum_congr rfl; intro i hi; simp [g22, mem_range.mp hi]
    · apply congrArg (X ^ 11 * ·); apply sum_congr rfl; intro i _; simp [g22]
  let aM : X11T A :=
    ((o.add a.1.1.1 a.2.1.1, o.add a.1.1.2.1 a.2.1.2.1, o.add a.1.1.2.2.1 a.2.1.2.2.1,
      o.add a.1.1.2.2.2.1 a.2.1.2.2.2.1, o.add a.1.1.2.2.2.2 a.2.1.2.2.2.2),
     (o.add a.1.2.1 a.2.2.1, o.add a.1.2.2.1 a.2.2.2.1, o.add a.1.2.2.2.1 a.2.2.2.2.1,
      o.add a.1.2.2.2.2.1 a.2.2.2.2.2.1, o.add a.1.2.2.2.2.2.1 a.2.2.2.2.2.2.1, o.add a.1.2.2.2.2.2.2 a.2.2.2.2.2.2.2))
  let bM : X11T A :=
    ((o.add b.1.1.1 b.2.1.1, o.add b.1.1.2.1 b.2.1.2.1, o.add b.1.1.2.2.1 b.2.1.2.2.1,
      o.add b.1.1.2.2.2.1 b.2.1.2.2.2.1, o.add b.1.1.2.2.2.2 b.2.1.2.2.2.2),
     (o.add b.1.2.1 b.2.2.1, o.add b.1.2.2.1 b.2.2.2.1, o.add b.1.2.2.2.1 b.2.2.2.2.1,
      o.add b.1.2.2.2.2.1 b.2.2.2.2.2.1, o.add b.1.2.2.2.2.2.1 b.2.2.2.2.2.2.1, o.add b.1.2.2.2.2.2.2 b.2.2.2.2.2.2.2))
  have haM : polyOf 11 (g11 c aM) = polyOf 11 (g11 c a.1) + polyOf 11 (g11 c a.2) := by
    rw [← polyOf_add]; apply sum_congr rfl; intro i hi; have := mem_range.mp hi; interval_cases i <;> simp [aM, g11, g5, g6, h.add]
  have hbM : polyOf 11 (g11 c bM) = polyOf 11 (g11 c b.1) + polyOf 11 (g11 c b.2) := by
    rw [← polyOf_add]; apply sum_congr rfl; intro i hi; have := mem_range.mp hi; interval_cases i <;> simp [bM, g11, g5, g6, h.add]
  have hL := kara11_poly h a.1 b.1
  have hH := kara11_poly h a.2 b.2
  have hM := kara11_poly h aM bM
  rw [haM, hbM] at hM
  rw [ha, hb]
  rcases hLeq : kara11 o a.1 b.1 with ⟨l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20⟩
  rcases hHeq : kara11 o a.2 b.2 with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩
  rcases hMeq : kara11 o aM bM with ⟨m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15, m16, m17, m18, m19, m20⟩
  rw [hLeq] at hL; rw [hHeq] at hH; rw [hMeq] at hM
  dsimp only [kara22]; simp only [h.bind]; rw [hLeq, hHeq]
  change polyOf 43 (gp43 c (match kara11 o aM bM with | _ => _)) = _
  rw [hMeq]
  apply kara_coeff_combine 11 11 (by decide) (by decide) _ _ _ _ _
    (gp21 c (l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20))
    (gp21 c (h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20))
    (gp21 c (m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15, m16, m17, m18, m19, m20))
    hL hH hM
  · intro k hk; rcases Nat.exists_eq_add_of_le' hk with ⟨m, rfl⟩; rfl
  · intro k hk; rcases Nat.exists_eq_add_of_le' hk with ⟨m, rfl⟩; rfl
  · intro k hk; rcases Nat.exists_eq_add_of_le' hk with ⟨m, rfl⟩; rfl
  · intro k hk; interval_cases k <;> simp [gp43, gp21, h.red, h.add, h.sub] <;> ring

private theorem cast11_toPoly {A Y : Type} [CommRing Y] (c : A → Y) (x : X10T A) :
    (cast11 c x).toPoly = polyOf 10 (g10 c x) := by
  unfold CycP.toPoly polyOf
  apply sum_congr rfl; intro i hi; have := mem_range.mp hi
  interval_cases i <;> rfl

private theorem cast23_toPoly {A Y : Type} [CommRing Y] (c : A → Y) (x : X22T A) :
    (cast23 c x).toPoly = polyOf 22 (g22 c x) := by
  unfold CycP.toPoly polyOf
  apply sum_congr rfl; intro i hi; have := mem_range.mp hi
  interval_cases i <;> rfl

private theorem q11Mul_cast {A Y : Type} [CommRing Y] {o : Ops A} {c : A → Y} (h : Good o c) (a b : X10T A) :
    cast11 c (q11Mul o a b) = cast11 c a * cast11 c b := by
  have hk := kara10_poly h a b
  rw [← cast11_toPoly c a, ← cast11_toPoly c b] at hk
  rcases hP : kara10 o a b with ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18⟩
  rw [hP] at hk
  have hc : ∀ k, CycP.polyMul (cast11 c a) (cast11 c b) k =
      if k < 19 then gp19 c (p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18) k else 0 := fun k => by
    rw [CycP.polyMul_eq_coeff, ← hk, polyOf_coeff]
  unfold q11Mul; rw [hP]; dsimp only; rw [h.bind]
  apply CycP.ext; intro i; rw [CycP.mul_val, hc, hc, hc]
  fin_cases i <;> simp only [cast11, gp19, Nat.reduceAdd, Nat.reduceLT, ite_true, ite_false, add_zero, h.red, h.sub, h.add]

theorem q11Good {A Y : Type} [CommRing Y] {o : Ops A} {c : A → Y} (h : Good o c) :
    Good (q11Ops o) (cast11 c) where
  add a b := CycP.ext fun i => by fin_cases i <;> exact h.add _ _
  neg a := CycP.ext fun i => by fin_cases i <;> exact h.neg _
  sub a b := CycP.ext fun i => by fin_cases i <;> exact h.sub _ _
  mul a b := q11Mul_cast h a b
  sq a := q11Mul_cast h a a
  red a := CycP.ext fun i => by fin_cases i <;> exact h.red _
  bind a f := by rcases a with ⟨⟨a0, a1, a2, a3, a4⟩, ⟨a5, a6, a7, a8, a9⟩⟩; dsimp only [q11Ops]; simp only [h.bind]

private theorem q23Mul_cast {A Y : Type} [CommRing Y] {o : Ops A} {c : A → Y} (h : Good o c) (a b : X22T A) :
    cast23 c (q23Mul o a b) = cast23 c a * cast23 c b := by
  have hk := kara22_poly h a b
  rw [← cast23_toPoly c a, ← cast23_toPoly c b] at hk
  rcases hP : kara22 o a b with ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20,
    p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31, p32, p33, p34, p35, p36, p37, p38, p39, p40, p41, p42⟩
  rw [hP] at hk
  have hc : ∀ k, CycP.polyMul (cast23 c a) (cast23 c b) k =
      if k < 43 then gp43 c (p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20,
        p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31, p32, p33, p34, p35, p36, p37, p38, p39, p40, p41, p42) k else 0 := fun k => by
    rw [CycP.polyMul_eq_coeff, ← hk, polyOf_coeff]
  unfold q23Mul; rw [hP]; dsimp only; rw [h.bind]
  apply CycP.ext; intro i; rw [CycP.mul_val, hc, hc, hc]
  fin_cases i <;> simp only [cast23, gp43, Nat.reduceAdd, Nat.reduceLT, ite_true, ite_false, add_zero, h.red, h.sub, h.add]

theorem q23Good {A Y : Type} [CommRing Y] {o : Ops A} {c : A → Y} (h : Good o c) :
    Good (q23Ops o) (cast23 c) where
  add a b := CycP.ext fun i => by fin_cases i <;> exact h.add _ _
  neg a := CycP.ext fun i => by fin_cases i <;> exact h.neg _
  sub a b := CycP.ext fun i => by fin_cases i <;> exact h.sub _ _
  mul a b := q23Mul_cast h a b
  sq a := q23Mul_cast h a a
  red a := CycP.ext fun i => by fin_cases i <;> exact h.red _
  bind a f := by
    rcases a with ⟨⟨⟨a0, a1, a2, a3, a4⟩, ⟨a5, a6, a7, a8, a9, a10⟩⟩, ⟨⟨a11, a12, a13, a14, a15⟩, ⟨a16, a17, a18, a19, a20, a21⟩⟩⟩
    dsimp only [q23Ops]; simp only [h.bind]

end KaraPolyProofs


/-- Strict addition chain `k = 1..7` using `o.bind` so every intermediate power is computed once! -/
def chain7 {X α : Type} (o : ℕ → Ops X) (n : ℕ → ℕ) (t1 : X)
    (k : X → X → X → X → X → X → X → α) : α :=
  (o (n 2)).bind t1 fun t1 =>
  (o (n 1)).bind ((o (n 1)).red t1) fun t1_1 =>
  (o (n 2)).bind ((o (n 2)).sq t1) fun t2 =>
  (o (n 3)).bind ((o (n 3)).red t1) fun t1_3 =>
  (o (n 3)).bind ((o (n 3)).red t2) fun t2_3 =>
  (o (n 3)).bind ((o (n 3)).mul t1_3 t2_3) fun t3 =>
  (o (n 4)).bind ((o (n 4)).red t2) fun t2_4 =>
  (o (n 4)).bind ((o (n 4)).sq t2_4) fun t4 =>
  (o (n 5)).bind ((o (n 5)).red t2) fun t2_5 =>
  (o (n 5)).bind ((o (n 5)).red t3) fun t3_5 =>
  (o (n 5)).bind ((o (n 5)).mul t2_5 t3_5) fun t5 =>
  (o (n 6)).bind ((o (n 6)).red t3) fun t3_6 =>
  (o (n 6)).bind ((o (n 6)).sq t3_6) fun t6 =>
  (o (n 7)).bind ((o (n 7)).red t3) fun t3_7 =>
  (o (n 7)).bind ((o (n 7)).red t4) fun t4_7 =>
  (o (n 7)).bind ((o (n 7)).mul t3_7 t4_7) fun t7 =>
  k t1_1 t2 t3 t4 t5 t6 t7

def Dec7 (n : ℕ → ℕ) : Prop := n 1 ≤ n 2 ∧ n 3 ≤ n 2 ∧ n 4 ≤ n 3 ∧ n 5 ≤ n 4 ∧ n 6 ≤ n 5 ∧ n 7 ≤ n 6

theorem chain7_eval {X α : Type} (o : ℕ → Ops X) (n : ℕ → ℕ) (t1 : X)
    (k : X → X → X → X → X → X → X → α)
    (hb : ∀ N {β : Type} (x : X) (f : X → β), (o N).bind x f = f x) :
    let v1 := (o (n 1)).red t1
    let v2 := (o (n 2)).sq t1
    let v3 := (o (n 3)).mul ((o (n 3)).red t1) ((o (n 3)).red v2)
    let v4 := (o (n 4)).sq ((o (n 4)).red v2)
    let v5 := (o (n 5)).mul ((o (n 5)).red v2) ((o (n 5)).red v3)
    let v6 := (o (n 6)).sq ((o (n 6)).red v3)
    let v7 := (o (n 7)).mul ((o (n 7)).red v3) ((o (n 7)).red v4)
    chain7 o n t1 k = k v1 v2 v3 v4 v5 v6 v7 := by
  simp only [chain7, hb]

theorem chain7_cast {X : Type} {Y : ℕ → Type} [∀ M, CommRing (Y M)]
    (o : ℕ → Ops X) (c : ∀ M, X → Y M) (n : ℕ → ℕ) (hn : Dec7 n)
    (hgood : ∀ N M, M ∣ 2 ^ N → Good (o N) (c M)) (t1 : X) :
    let v1 := (o (n 1)).red t1
    let v2 := (o (n 2)).sq t1
    let v3 := (o (n 3)).mul ((o (n 3)).red t1) ((o (n 3)).red v2)
    let v4 := (o (n 4)).sq ((o (n 4)).red v2)
    let v5 := (o (n 5)).mul ((o (n 5)).red v2) ((o (n 5)).red v3)
    let v6 := (o (n 6)).sq ((o (n 6)).red v3)
    let v7 := (o (n 7)).mul ((o (n 7)).red v3) ((o (n 7)).red v4)
    c (2 ^ n 1) v1 = c (2 ^ n 1) t1 ^ 1 ∧
    c (2 ^ n 2) v2 = c (2 ^ n 2) t1 ^ 2 ∧
    c (2 ^ n 3) v3 = c (2 ^ n 3) t1 ^ 3 ∧
    c (2 ^ n 4) v4 = c (2 ^ n 4) t1 ^ 4 ∧
    c (2 ^ n 5) v5 = c (2 ^ n 5) t1 ^ 5 ∧
    c (2 ^ n 6) v6 = c (2 ^ n 6) t1 ^ 6 ∧
    c (2 ^ n 7) v7 = c (2 ^ n 7) t1 ^ 7 := by
  rcases hn with ⟨h12, h32, h43, h54, h65, h76⟩
  have gd : ∀ a b, n a ≤ n b → Good (o (n b)) (c (2 ^ n a)) := fun a b hab =>
    hgood (n b) (2 ^ n a) (Nat.pow_dvd_pow 2 hab)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [(gd 1 1 le_rfl).red, pow_one]
  · rw [(gd 2 2 le_rfl).sq]; ring
  · rw [(gd 3 3 le_rfl).mul, (gd 3 3 le_rfl).red, (gd 3 3 le_rfl).red, (gd 3 2 h32).sq]; ring
  · rw [(gd 4 4 le_rfl).sq, (gd 4 4 le_rfl).red, (gd 4 2 (by omega)).sq]; ring
  · rw [(gd 5 5 le_rfl).mul, (gd 5 5 le_rfl).red, (gd 5 5 le_rfl).red,
        (gd 5 3 (by omega)).mul, (gd 5 3 (by omega)).red, (gd 5 3 (by omega)).red, (gd 5 2 (by omega)).sq]; ring
  · rw [(gd 6 6 le_rfl).sq, (gd 6 6 le_rfl).red,
        (gd 6 3 (by omega)).mul, (gd 6 3 (by omega)).red, (gd 6 3 (by omega)).red, (gd 6 2 (by omega)).sq]; ring
  · rw [(gd 7 7 le_rfl).mul, (gd 7 7 le_rfl).red, (gd 7 7 le_rfl).red,
        (gd 7 4 (by omega)).sq, (gd 7 4 (by omega)).red,
        (gd 7 3 (by omega)).mul, (gd 7 3 (by omega)).red, (gd 7 3 (by omega)).red, (gd 7 2 (by omega)).sq]; ring

/-! ### Exact `unbias` theorem for signed polynomials in `ZMod (2^(w*n))` -/

theorem unbias_eq {w n B x : ℕ} {f : ℕ → ℤ} (hB : 0 < B) (h2B : 2 * B ≤ 2 ^ w)
    (hbound : ∀ i < n, |f i| < (B : ℤ))
    (hcast : (x : ZMod (2 ^ (w * n))) = ∑ i ∈ range n, (f i : ZMod (2 ^ (w * n))) * ((2 ^ w : ℕ) : ZMod (2 ^ (w * n))) ^ i) :
    md (w * n) (x + O08DLanes.ones w n * B) = O08DLanes.packed w n (fun i => (f i + (B : ℤ)).toNat) := by
  have hw : 0 < w := by
    by_contra h0; have : w = 0 := by omega
    subst this; omega
  let g : ℕ → ℕ := fun i => (f i + (B : ℤ)).toNat
  have hg_cast (i : ℕ) (hi : i < n) : ((g i : ℕ) : ℤ) = f i + (B : ℤ) := by
    have hb := abs_lt.mp (hbound i hi)
    exact Int.toNat_of_nonneg (by omega)
  have hg_fit : O08DLanes.Fits w n g := by
    intro i hi
    have hb := abs_lt.mp (hbound i hi)
    have h1 := hg_cast i hi
    omega
  have hpacked_lt : O08DLanes.packed w n g < 2 ^ (w * n) := O08DLanes.packed_bound g hg_fit
  have hmod_lt : md (w * n) (x + O08DLanes.ones w n * B) < 2 ^ (w * n) := md_lt _ _
  have hcast_eq : ((md (w * n) (x + O08DLanes.ones w n * B) : ℕ) : ZMod (2 ^ (w * n))) =
      ((O08DLanes.packed w n g : ℕ) : ZMod (2 ^ (w * n))) := by
    rw [md_cast dvd_rfl, Nat.cast_add, hcast, O08DLanes.constant_eq w n B hw]
    simp only [O08DLanes.packed, O08DWords.word, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have hgi := hg_cast i (mem_range.mp hi)
    have hgiZ : ((g i : ℕ) : ZMod (2 ^ (w * n))) = (f i : ZMod (2 ^ (w * n))) + (B : ZMod (2 ^ (w * n))) := by
      have := congrArg (Int.cast (R := ZMod (2 ^ (w * n)))) hgi
      simpa using this
    rw [hgiZ, add_mul]
  have hval := congrArg ZMod.val hcast_eq
  rwa [ZMod.val_natCast_of_lt hmod_lt, ZMod.val_natCast_of_lt hpacked_lt] at hval

/-! ### Forward coordinate sign tables (`{-1, 0, 1}`) for all 7 cyclic stages -/

def e2 (a j : ℕ) : ℤ := if a = 0 then 1 else if j = 0 then 1 else -1
def e3 (a j : ℕ) : ℤ := if a = 0 then 1 else if a = 1 then (if j = 0 then 1 else if j = 2 then -1 else 0) else (if j = 1 then 1 else if j = 2 then -1 else 0)
def e4 (a j : ℕ) : ℤ :=
  if a = 0 then 1 else if a = 1 then (if j % 2 = 0 then 1 else -1)
  else if a = 2 then (if j = 0 then 1 else if j = 2 then -1 else 0)
  else (if j = 1 then 1 else if j = 3 then -1 else 0)
def e5 (a j : ℕ) : ℤ := if a = 0 then 1 else if j = a - 1 then 1 else if j = 4 then -1 else 0
def e7 (a j : ℕ) : ℤ := if a = 0 then 1 else if j = a - 1 then 1 else if j = 6 then -1 else 0
def e9 (a j : ℕ) : ℤ :=
  if a = 0 then 1
  else if a = 1 then (if j % 3 = 0 then 1 else if j % 3 = 2 then -1 else 0)
  else if a = 2 then (if j % 3 = 1 then 1 else if j % 3 = 2 then -1 else 0)
  else if a = 3 then (if j = 0 then 1 else if j = 6 then -1 else 0)
  else if a = 4 then (if j = 3 then 1 else if j = 6 then -1 else 0)
  else if a = 5 then (if j = 1 then 1 else if j = 7 then -1 else 0)
  else if a = 6 then (if j = 4 then 1 else if j = 7 then -1 else 0)
  else if a = 7 then (if j = 2 then 1 else if j = 8 then -1 else 0)
  else (if j = 5 then 1 else if j = 8 then -1 else 0)
def e16 (a j : ℕ) : ℤ :=
  if a = 0 then 1
  else if a = 1 then (if j % 2 = 0 then 1 else -1)
  else if a = 2 then (if j % 4 = 0 then 1 else if j % 4 = 2 then -1 else 0)
  else if a = 3 then (if j % 4 = 1 then 1 else if j % 4 = 3 then -1 else 0)
  else if a = 4 then (if j % 8 = 0 then 1 else if j % 8 = 4 then -1 else 0)
  else if a = 5 then (if j % 8 = 2 then 1 else if j % 8 = 6 then -1 else 0)
  else if a = 6 then (if j % 8 = 1 then 1 else if j % 8 = 5 then -1 else 0)
  else if a = 7 then (if j % 8 = 3 then 1 else if j % 8 = 7 then -1 else 0)
  else if a = 8 then (if j = 0 then 1 else if j = 8 then -1 else 0)
  else if a = 9 then (if j = 4 then 1 else if j = 12 then -1 else 0)
  else if a = 10 then (if j = 2 then 1 else if j = 10 then -1 else 0)
  else if a = 11 then (if j = 6 then 1 else if j = 14 then -1 else 0)
  else if a = 12 then (if j = 1 then 1 else if j = 9 then -1 else 0)
  else if a = 13 then (if j = 5 then 1 else if j = 13 then -1 else 0)
  else if a = 14 then (if j = 3 then 1 else if j = 11 then -1 else 0)
  else (if j = 7 then 1 else if j = 15 then -1 else 0)

theorem e2_abs : ∀ a < 2, ∀ j < 2, |e2 a j| ≤ 1 := by decide
theorem e3_abs : ∀ a < 3, ∀ j < 3, |e3 a j| ≤ 1 := by decide
theorem e4_abs : ∀ a < 4, ∀ j < 4, |e4 a j| ≤ 1 := by decide
theorem e5_abs : ∀ a < 5, ∀ j < 5, |e5 a j| ≤ 1 := by decide
theorem e7_abs : ∀ a < 7, ∀ j < 7, |e7 a j| ≤ 1 := by decide
theorem e9_abs : ∀ a < 9, ∀ j < 9, |e9 a j| ≤ 1 := by decide
theorem e16_abs : ∀ a < 16, ∀ j < 16, |e16 a j| ≤ 1 := by decide

def e8 (a j : ℕ) : ℤ :=
  if a = 0 then 1
  else if a = 1 then (if j % 2 = 0 then 1 else -1)
  else if a = 2 then (if j % 4 = 0 then 1 else if j % 4 = 2 then -1 else 0)
  else if a = 3 then (if j % 4 = 1 then 1 else if j % 4 = 3 then -1 else 0)
  else if a = 4 then (if j = 0 then 1 else if j = 4 then -1 else 0)
  else if a = 5 then (if j = 2 then 1 else if j = 6 then -1 else 0)
  else if a = 6 then (if j = 1 then 1 else if j = 5 then -1 else 0)
  else (if j = 3 then 1 else if j = 7 then -1 else 0)
def e11 (a j : ℕ) : ℤ := if a = 0 then 1 else if j = a - 1 then 1 else if j = 10 then -1 else 0
def e23 (a j : ℕ) : ℤ := if a = 0 then 1 else if j = a - 1 then 1 else if j = 22 then -1 else 0

theorem e8_abs : ∀ a < 8, ∀ j < 8, |e8 a j| ≤ 1 := by decide
theorem e11_abs : ∀ a < 11, ∀ j < 11, |e11 a j| ≤ 1 := by decide
theorem e23_abs : ∀ a < 23, ∀ j < 23, |e23 a j| ≤ 1 := by decide


end NatEngine
end O08DFourier
end

section
namespace O08DRegisters
open Finset O08DScale17Edges O08DScale17Boxes O08DCenter O08DLong O08DLogShort
open scoped ArithmeticFunction.Moebius

structure Reg where
  il : ℤ
  iu : ℤ
  mass : ℤ
  ll : ℤ
  lu : ℤ
  nz : ℕ
  sumLogNz : ℕ
deriving DecidableEq

def empty : Reg := ⟨0, 0, 0, 0, 0, 0, 0⟩
def moeb (d : ℕ) : ℤ := if d.Coprime wheel then μ d else 0

def update (s : Reg) (m : ℤ) (j d : ℕ) : Reg :=
  let inv := reciprocal ((F : ℤ) * m) d
  let b := times m ⟨j, (j : ℤ) + 1⟩
  ⟨s.il + inv.lo, s.iu + inv.hi, s.mass + m, s.ll + b.lo, s.lu + b.hi,
   s.nz + (if m = 0 then 0 else 1), s.sumLogNz + (if m = 0 then 0 else j)⟩

theorem no_change (s : Reg) (j d : ℕ) : update s 0 j d = s := by
  cases s; simp [update, reciprocal, times]

noncomputable def record : ℕ → Reg
  | 0 => empty
  | n + 1 => update (record n) (moeb (n + 1)) (logBin (n + 1)) (n + 1)

def dividers (n : ℕ) := (Icc 1 n).filter (fun d => d.Coprime wheel)

noncomputable def refState (D : Finset ℕ) : Reg :=
  ⟨(invBox D).lo, (invBox D).hi, total D, (logBox D).lo, (logBox D).hi,
   (D.filter fun d => μ d ≠ 0).card, sumLogDivs (D.filter fun d => μ d ≠ 0)⟩

private theorem addTerm {d : ℕ} {D : Finset ℕ} (fresh : d ∉ D) :
    refState (insert d D) = update (refState D) (μ d) (logBin d) d := by
  have nz : d ∉ D.filter (fun e => μ e ≠ 0) := by simp [fresh]
  by_cases active : μ d = 0
  · simp [refState, update, logarithm, invBox, logBox, total, sum, sumLogDivs, fresh, filter_insert, active,
      reciprocal, times, add_comm]
  · simp [refState, update, logarithm, invBox, logBox, total, sum, sumLogDivs, fresh, filter_insert, active, nz, add_comm]

theorem record_eq (n : ℕ) : record n = refState (dividers n) := by
  induction n with
  | zero => simp [record, empty, refState, dividers, invBox, logBox, total, sum, sumLogDivs]
  | succ n ih =>
    have upto : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
      ext d; simp only [mem_Icc, mem_insert]; omega
    have fresh : n + 1 ∉ dividers n := by simp [dividers]
    rw [record, ih]
    by_cases cop : (n + 1).Coprime wheel
    · have changeD : dividers (n + 1) = insert (n + 1) (dividers n) := by
        simp [dividers, upto, filter_insert, cop]
      rw [changeD, addTerm fresh, moeb, ite_eq_left cop]
    · have changeD : dividers (n + 1) = dividers n := by simp [dividers, upto, filter_insert, cop]
      rw [changeD, moeb, ite_eq_right cop, no_change]

def centerUse (B x j jb : ℕ) (s : Reg) : Box :=
  let lx := sub ⟨j, (j : ℤ) + 1⟩ (point R0)
  let lb := sub ⟨jb, (jb : ℤ) + 1⟩ (point R0)
  sub (times x (posProd lx ⟨s.il, s.iu⟩))
    (times ((B : ℤ) * F) (add (times s.mass lb) ⟨s.ll, s.lu⟩))

theorem center_use (B x : ℕ) : centerUse B x (logBin x) (logBin B) (record (x / B)) = center B x := by
  rw [record_eq]; rfl

theorem nz_use (B x : ℕ) : (record (x / B)).nz = (allNonzeroDivs B x).card := by
  rw [record_eq]; rfl

def powK : ℕ → ℕ → ℕ × ℕ
  | 0, _ => one
  | d + 1, j =>
    if j = 0 then one else
      match powK d (j / 2) with
      | (a, b) =>
        match mul (a, b) (a, b) with
        | (sa, sb) => if j % 2 = 0 then (sa, sb) else mul (sa, sb) unit

theorem powK_covers : ∀ d j, j < 2 ^ d → Covers j (powK d j)
  | 0, j, hj => by
    have : j = 0 := by omega
    subst this; exact one_covers
  | d + 1, j, hj => by
    unfold powK
    by_cases hz : j = 0
    · rw [ite_eq_left hz]; subst hz; exact one_covers
    · rw [ite_eq_right hz]
      have ih := powK_covers d (j / 2) (by rw [pow_succ] at hj; omega)
      have hsq := mul_covers ih ih
      dsimp only
      by_cases hp : j % 2 = 0
      · rw [ite_eq_left hp]
        have e : j / 2 + j / 2 = j := by omega
        simpa [e] using hsq
      · rw [ite_eq_right hp]
        have e : j / 2 + j / 2 + 1 = j := by omega
        simpa [e] using mul_covers hsq unit_covers

def edgeAt (j : ℕ) : ℕ := up (powK 24 j).1

def binOK (j d : ℕ) : Bool :=
  exactEdge (powK 24 j) && exactEdge (powK 24 (j + 1)) && decide (edgeAt j ≤ d ∧ d < edgeAt (j + 1))

theorem bin_of_ok {j d : ℕ} (hj : j + 1 < 2 ^ 24) (ok : binOK j d = true) (hd : 0 < d) : logBin d = j := by
  simp only [binOK, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨e1, e2⟩, lo, hi⟩ := ok
  have a := (index_le (powK_covers 24 j (by omega)) e1 hd).mpr lo
  have b : ¬ j + 1 ≤ logBin d := fun h => (Nat.not_le_of_lt hi) ((index_le (powK_covers 24 (j + 1) hj) e2 hd).mp h)
  omega

def moeb560 (d : ℕ) : ℤ :=
  if d = 1 then 1 else if d.Coprime wheel then -1 else 0

theorem moeb560_eq {d : ℕ} (hd : 1 ≤ d) (h560 : d ≤ 560) : moeb560 d = moeb d := by
  unfold moeb560 moeb
  by_cases h1 : d = 1
  · subst h1; simp
  · rw [ite_eq_right h1]
    by_cases hc : d.Coprime wheel
    · rw [ite_eq_left hc, ite_eq_left hc]
      have hprime : d.Prime := by
        by_contra hnp
        have hsq := Nat.minFac_sq_le_self (by omega : 0 < d) hnp
        have hlt29 : d.minFac < 29 := by nlinarith
        have hmp : d.minFac.Prime := Nat.minFac_prime (by omega)
        have hdvd_w : d.minFac ∣ wheel := by
          have : d.minFac ≤ 28 := by omega
          interval_cases h : d.minFac <;> first | (exfalso; revert hmp; decide) | decide
        have h1' : d.minFac ∣ Nat.gcd d wheel := Nat.dvd_gcd (Nat.minFac_dvd d) hdvd_w
        rw [hc.gcd_eq_one, Nat.dvd_one] at h1'
        exact hmp.ne_one h1'
      exact (ArithmeticFunction.moebius_apply_prime hprime).symm
    · rw [ite_eq_right hc, ite_eq_right hc]

private def logsWord : ℕ := 0xca527000000000000000000000000000000000000000000000c9be00000000000000000000000000c963b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000c84e700000c82f10000000000000000000000000000000000000000000000000000000c77030000000000000000000000000c70f1000000000000000c6cda00000000000000000000000000000000000c6494000000000000000c606400000000000000000000000000000000000c57e90000000000000000000000000000000000000000000000000000000c4aeb000000000000000c468400000c444c000000000000000c3fd600000000000000000000000000000000000c36cb0000000000000000000000000c2fe8000000000000000c2b430000000000000000000000000c243700000c21d8000000000000000000000000000000000000000000000c15d300000c1363000000000000000000000000000000000000000000000c070500000000000000000000000000000000000bfce8000000000000000bf7c600000000000000000000000000000000000bed5a0000000000000000000000000be564000000000000000be0040000000000000000000000000bd7d90000000000000000000000000bcf8b00000000000000000000000000000000000bc4420000000000000000000000000bbba1000000000000000bb5cb00000bb2da000000000000000000000000000000000000000000000ba3e10000000000000000000000000b9aaf00000000000000000000000000000000000000000000000000000000000000000b848e000000000000000b7e0e00000b7ac6000000000000000b742500000000000000000000000000000000000000000000000000000000000000000b5c3f000000000000000000000000000000000000000000000b4a7800000b46d6000000000000000b3f7f0000000000000000000000000b344800000b307e0000000000000000000000000b24f10000000000000000000000000b19200000000000000000000000000b0d08000000000000000000000000000000000000000000000af83700000af3f30000000000000000000000000ae6ee000000000000000ade1000000ad993000000000000000ad0780000000000000000000000000000000000000000000000000000000ab4260000000000000000000000000000000000000000000000000000000a962c00000a9100000000000000000a867f00000a8129000000000000000000000000000000000000000000000a65a100000a5ff10000000000000000000000000a4e7c0000000000000000000000000a3c69000000000000000a30000000000000000000000000000a1ccc0000000000000000000000000a08d800000a02050000000000000000000000000000000000000000000009de73000009d70700000000000000000000000009c0190000000000000009b039000000000000000000000000000000000000000000000000000000000000000009746c000000000000000961f8000009587d000000000000000944fb0000093af100000000000000092640000000000000000000000000000000000008fa2e00000000000000000000000008d6720000000000000008bd280000000000000000000000000894b7000008867d000000000000000868cd0000000000000000000000000838c400000827b200000000000000000000000007f0ca00000000000000000000000007b346000000000000000785bc0000076d59000000000000000738ca00000000000000000000000006de33000006bc0e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def logs560 (d : ℕ) : ℕ := Nat.land (Nat.shiftRight logsWord (Nat.mul 20 d)) 1048575

def regStep : ℕ → Reg
  | 0 => empty
  | n + 1 => update (regStep n) (moeb560 (n + 1)) (logs560 (n + 1)) (n + 1)

def logsCheck560 : Bool :=
  (List.range 560).all fun i => decide (moeb560 (i + 1) = 0) || binOK (logs560 (i + 1)) (i + 1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem logs560_ok : logsCheck560 = true := by decide +kernel

theorem regStep_eq {n : ℕ} (hn : n ≤ 560) : regStep n = record n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hprev := ih (by omega)
    have hchk := List.all_eq_true.mp logs560_ok n (List.mem_range.mpr (by omega))
    have hm := moeb560_eq (d := n + 1) (by omega) (by omega)
    rw [regStep, record, hprev, hm]
    by_cases hz : moeb (n + 1) = 0
    · rw [hz, no_change, no_change]
    · have hm0 : moeb560 (n + 1) ≠ 0 := by rw [hm]; exact hz
      simp only [Bool.or_eq_true, decide_eq_true_eq, hm0, false_or] at hchk
      have hlt24 : logs560 (n + 1) + 1 < 2 ^ 24 := by
        unfold logs560
        have : Nat.land (Nat.shiftRight logsWord (Nat.mul 20 (n + 1))) 1048575 ≤ 1048575 := Nat.and_le_right
        omega
      rw [bin_of_ok hlt24 hchk (Nat.succ_pos n)]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem logBin17_B0 : logBin B0 = 2534535 :=
  bin_of_ok (by decide) (by decide +kernel) (by decide)

inductive RegTree where
  | leaf (r : Reg)
  | node (l r : RegTree)

def buildRegTreeStep : ℕ → ℕ → Reg → RegTree × Reg
  | 0, o, r =>
    let r' := if o = 0 then empty else if o ≤ 560 then update r (moeb560 o) (logs560 o) o else r
    (RegTree.leaf r', r')
  | d + 1, o, r =>
    let p1 := buildRegTreeStep d o r
    let p2 := buildRegTreeStep d (o + 2 ^ d) p1.2
    (RegTree.node p1.1 p2.1, p2.2)

def lookupRegTree : ℕ → RegTree → ℕ → Reg
  | 0, RegTree.leaf r, _ => r
  | 0, RegTree.node l _, _ => lookupRegTree 0 l 0
  | d + 1, RegTree.node l r, i =>
    let h := Nat.shiftLeft 1 d
    if i < h then lookupRegTree d l i else lookupRegTree d r (i - h)
  | _ + 1, RegTree.leaf r, _ => r

private theorem buildRegTreeStep_spec : ∀ d o r,
    (o = 0 ∨ r = regStep (min (o - 1) 560)) →
    (∀ i < 2 ^ d, o + i ≤ 560 → lookupRegTree d (buildRegTreeStep d o r).1 i = regStep (o + i)) ∧
    (buildRegTreeStep d o r).2 = regStep (min (o + 2 ^ d - 1) 560)
  | 0, o, r, hr => by
    unfold buildRegTreeStep
    dsimp only
    constructor
    · intro i hi ho
      have hi0 : i = 0 := by omega
      subst hi0
      unfold lookupRegTree
      by_cases hz : o = 0
      · subst hz; simp [regStep]
      · rw [ite_eq_right hz, ite_eq_left (by omega : o ≤ 560)]
        have hr' : r = regStep (o - 1) := by
          rcases hr with h0 | h1
          · exact absurd h0 hz
          · rw [Nat.min_eq_left (by omega)] at h1; exact h1
        rw [hr']
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hz
        simp [regStep]
    · by_cases hz : o = 0
      · subst hz; simp [regStep]
      · rw [ite_eq_right hz]
        by_cases h560 : o ≤ 560
        · rw [ite_eq_left h560]
          have hr' : r = regStep (o - 1) := by
            rcases hr with h0 | h1
            · exact absurd h0 hz
            · rw [Nat.min_eq_left (by omega)] at h1; exact h1
          rw [hr', show min (o + 2 ^ 0 - 1) 560 = o by omega]
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hz
          simp [regStep]
        · rw [ite_eq_right h560]
          rcases hr with h0 | h1
          · exact absurd h0 hz
          · rw [h1, show min (o - 1) 560 = 560 by omega, show min (o + 2 ^ 0 - 1) 560 = 560 by omega]
  | d + 1, o, r, hr => by
    unfold buildRegTreeStep
    dsimp only
    obtain ⟨ih1_l, ih1_r⟩ := buildRegTreeStep_spec d o r hr
    have hr2 : o + 2 ^ d = 0 ∨ (buildRegTreeStep d o r).2 = regStep (min (o + 2 ^ d - 1) 560) := Or.inr ih1_r
    obtain ⟨ih2_l, ih2_r⟩ := buildRegTreeStep_spec d (o + 2 ^ d) (buildRegTreeStep d o r).2 hr2
    constructor
    · intro i hi ho
      unfold lookupRegTree
      change (if i < 1 <<< d then lookupRegTree d (buildRegTreeStep d o r).1 i
        else lookupRegTree d (buildRegTreeStep d (o + 2 ^ d) (buildRegTreeStep d o r).2).1 (i - (1 <<< d))) = _
      rw [Nat.one_shiftLeft]
      by_cases hlt : i < 2 ^ d
      · rw [ite_eq_left hlt]; exact ih1_l i hlt ho
      · rw [ite_eq_right hlt]
        have h := ih2_l (i - 2 ^ d) (by rw [pow_succ] at hi; omega) (by omega)
        rwa [show o + 2 ^ d + (i - 2 ^ d) = o + i by omega] at h
    · rw [ih2_r, show o + 2 ^ d + 2 ^ d - 1 = o + 2 ^ (d + 1) - 1 by rw [pow_succ]; omega]

set_option maxRecDepth 65536 in
private def regTreePack : { t : RegTree // t = (buildRegTreeStep 10 0 empty).1 } := by
  refine ⟨?v, ?h⟩
  case h => reduce; rfl

def regFast (d : ℕ) : Reg := lookupRegTree 10 regTreePack.1 d

theorem regFast_eq {n : ℕ} (hn : n ≤ 560) : regFast n = record n := by
  unfold regFast
  rw [regTreePack.2]
  have h := (buildRegTreeStep_spec 10 0 empty (Or.inl rfl)).1 n (by omega) (by omega)
  rw [Nat.zero_add] at h
  exact h.trans (regStep_eq hn)

private theorem floor_div_nat {u : ℝ} {s : ℕ} (hu : 0 ≤ u) (hs : 0 < s) :
    ⌊u / (s : ℝ)⌋₊ = ⌊u⌋₊ / s := by
  have hsr : (0 : ℝ) < s := by exact_mod_cast hs
  apply le_antisymm
  · rw [Nat.le_div_iff_mul_le hs]
    apply Nat.le_floor
    rw [Nat.cast_mul, ← le_div_iff₀ hsr]
    exact Nat.floor_le (div_nonneg hu hsr.le)
  · apply Nat.le_floor
    rw [le_div_iff₀ hsr, ← Nat.cast_mul]
    exact (Nat.cast_le.mpr (Nat.div_mul_le_self _ s)).trans (Nat.floor_le hu)

theorem logBin17_of_18 {x : ℕ} (hx : 0 < x) :
    O08DScale17Edges.logBin x = O08DScale18Edges.logBin x / 2 := by
  have hu : 0 ≤ (262144 : ℝ) * Real.log (x : ℝ) :=
    mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast hx))
  have eq : (131072 : ℝ) * Real.log (x : ℝ) = ((262144 : ℝ) * Real.log (x : ℝ)) / (2 : ℕ) := by push_cast; ring
  unfold O08DScale17Edges.logBin O08DScale18Edges.logBin
  rw [eq, floor_div_nat hu (by decide)]

theorem logBin17_of_19 {x : ℕ} (hx : 0 < x) :
    O08DScale17Edges.logBin x = O08DScale19Edges.logBin x / 4 := by
  have hu : 0 ≤ (524288 : ℝ) * Real.log (x : ℝ) :=
    mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast hx))
  have eq : (131072 : ℝ) * Real.log (x : ℝ) = ((524288 : ℝ) * Real.log (x : ℝ)) / (4 : ℕ) := by push_cast; ring
  unfold O08DScale17Edges.logBin O08DScale19Edges.logBin
  rw [eq, floor_div_nat hu (by decide)]


theorem sumLogNz_use (B x : ℕ) : (record (x / B)).sumLogNz = sumLogDivs (allNonzeroDivs B x) := by
  rw [record_eq]; rfl

def erasePrime (q : ℕ) (s : Reg) : Reg :=
  let j := logs560 q
  let inv := reciprocal (-(F : ℤ)) q
  let b := times (-1) ⟨j, (j : ℤ) + 1⟩
  ⟨s.il - inv.lo, s.iu - inv.hi, s.mass + 1, s.ll - b.lo, s.lu - b.hi, s.nz - 1, s.sumLogNz - j⟩

theorem logs560_eq_logBin {q : ℕ} (hq1 : 1 ≤ q) (hq560 : q ≤ 560) (hm : moeb560 q ≠ 0) :
    logs560 q = logBin q := by
  have hchk := List.all_eq_true.mp logs560_ok (q - 1) (List.mem_range.mpr (by omega))
  have hqeq : q - 1 + 1 = q := by omega
  rw [hqeq] at hchk
  simp only [Bool.or_eq_true, decide_eq_true_eq, hm, false_or] at hchk
  have hlt24 : logs560 q + 1 < 2 ^ 24 := by
    unfold logs560
    have : Nat.land (Nat.shiftRight logsWord (Nat.mul 20 q)) 1048575 ≤ 1048575 := Nat.and_le_right
    omega
  exact (bin_of_ok hlt24 hchk (by omega)).symm

theorem erasePrime_eq {q n : ℕ} (hp : q.Prime) (hqw : q.Coprime wheel) (hqn : q ≤ n) (hn : n ≤ 560) :
    erasePrime q (regFast n) = refState ((dividers n).erase q) := by
  have hq1 : 1 ≤ q := hp.one_le
  have hq560 : q ≤ 560 := hqn.trans hn
  have hm560 : moeb560 q = -1 := by
    unfold moeb560; rw [ite_eq_right hp.ne_one, ite_eq_left hqw]
  have hj : logs560 q = logBin q := logs560_eq_logBin hq1 hq560 (by rw [hm560]; decide)
  have hmem : q ∈ dividers n := mem_filter.mpr ⟨mem_Icc.mpr ⟨hq1, hqn⟩, hqw⟩
  have hmu : μ q = -1 := ArithmeticFunction.moebius_apply_prime hp
  have hins : insert q ((dividers n).erase q) = dividers n := Finset.insert_erase hmem
  have hfresh : q ∉ (dividers n).erase q := Finset.notMem_erase q _
  have hadd := addTerm (d := q) (D := (dividers n).erase q) hfresh
  rw [hins, ← record_eq, ← regFast_eq hn] at hadd
  rw [hadd]
  generalize refState ((dividers n).erase q) = s
  rcases s with ⟨il, iu, mass, ll, lu, nz, sl⟩
  unfold erasePrime update
  rw [hj, hmu]
  simp only [mul_neg, mul_one, show (-1 : ℤ) ≠ 0 by decide, ite_false]
  congr 1 <;> omega

theorem centerPrime_use {q B x : ℕ} (hp : q.Prime) (hqw : q.Coprime wheel) (hqlo : q ≤ x / B) (hx : x / B ≤ 560) :
    centerUse B x (logBin x) (logBin B) (erasePrime q (regFast (x / B))) = centerOf ((divs B x).erase q) B x := by
  rw [erasePrime_eq hp hqw hqlo hx]; rfl

theorem nzPrime_use {q B x : ℕ} (hp : q.Prime) (hqw : q.Coprime wheel) (hqlo : q ≤ x / B) (hx : x / B ≤ 560) :
    (erasePrime q (regFast (x / B))).nz = ((allNonzeroDivs B x).erase q).card := by
  rw [erasePrime_eq hp hqw hqlo hx]
  simp only [refState, allNonzeroDivs, divs, dividers]
  congr 1; ext d; simp only [mem_filter, mem_erase]; tauto

theorem sumLogNzPrime_use {q B x : ℕ} (hp : q.Prime) (hqw : q.Coprime wheel) (hqlo : q ≤ x / B) (hx : x / B ≤ 560) :
    (erasePrime q (regFast (x / B))).sumLogNz = sumLogDivs ((allNonzeroDivs B x).erase q) := by
  rw [erasePrime_eq hp hqw hqlo hx]
  simp only [refState, allNonzeroDivs, divs, dividers]
  congr 1; ext d; simp only [mem_filter, mem_erase]; tauto

theorem logBin17_of_20 {x : ℕ} (hx : 0 < x) :
    O08DScale17Edges.logBin x = O08DScale20Edges.logBin x / 8 := by
  have hu : 0 ≤ (1048576 : ℝ) * Real.log (x : ℝ) :=
    mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast hx))
  have eq : (131072 : ℝ) * Real.log (x : ℝ) = ((1048576 : ℝ) * Real.log (x : ℝ)) / (8 : ℕ) := by push_cast; ring
  unfold O08DScale17Edges.logBin O08DScale20Edges.logBin
  rw [eq, floor_div_nat hu (by decide)]

theorem logBin17_of_16_edge {j x : ℕ} (hx : 131073 ≤ x)
    (hge : j ≤ O08DScale16Edges.logBin x) (hlt : ¬ j ≤ O08DScale16Edges.logBin (x - 1)) :
    O08DScale17Edges.logBin x = 2 * j := by
  have hxpos : 0 < x := by omega
  have hxm : 0 < x - 1 := by omega
  have h1 := (O08DScale16Edges.bin_le_log hxpos).1
  have h2 := (O08DScale16Edges.bin_le_log hxm).2
  have hlo : (2 * j : ℕ) ≤ O08DScale17Edges.logBin x := by
    apply Nat.le_floor
    have hjr : (j : ℝ) ≤ (O08DScale16Edges.logBin x : ℝ) := by exact_mod_cast hge
    push_cast; linarith only [h1, hjr]
  have hlt1 : O08DScale16Edges.logBin (x - 1) + 1 ≤ j := by omega
  have hlogm : Real.log ((x - 1 : ℕ) : ℝ) < (j : ℝ) / 65536 := by
    have hjr : ((O08DScale16Edges.logBin (x - 1) : ℝ) + 1) ≤ (j : ℝ) := by exact_mod_cast hlt1
    linarith only [h2, hjr]
  have hexpm : ((x - 1 : ℕ) : ℝ) < Real.exp ((j : ℝ) / 65536) :=
    (Real.log_lt_iff_lt_exp (by exact_mod_cast hxm)).mp hlogm
  have hexp1 : 1 + (1 : ℝ) / 131072 < Real.exp ((1 : ℝ) / 131072) := by
    have := Real.add_one_lt_exp (show ((1 : ℝ) / 131072) ≠ 0 by norm_num)
    linarith
  have hhi_exp : (x : ℝ) < Real.exp (((2 * j + 1 : ℕ) : ℝ) / 131072) := by
    have heq : (((2 * j + 1 : ℕ) : ℝ) / 131072) = (j : ℝ) / 65536 + (1 : ℝ) / 131072 := by push_cast; ring
    rw [heq, Real.exp_add]
    have hxm_cast : ((x - 1 : ℕ) : ℝ) = (x : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    have hx_ge : (131073 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
    have hprod := mul_lt_mul hexpm (le_of_lt hexp1) (by positivity) (Real.exp_pos _).le
    rw [hxm_cast] at hprod
    nlinarith only [hprod, hx_ge]
  have hlogx : Real.log (x : ℝ) < ((2 * j + 1 : ℕ) : ℝ) / 131072 :=
    (Real.log_lt_iff_lt_exp (by exact_mod_cast hxpos)).mpr hhi_exp
  have hhi : O08DScale17Edges.logBin x < 2 * j + 1 := by
    apply (Nat.floor_lt (mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast hxpos)))).mpr
    push_cast at hlogx ⊢; linarith only [hlogx]
  omega

end O08DRegisters
end
