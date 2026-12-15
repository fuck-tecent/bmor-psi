import Conjectures.Erdos.Oai14Beal.KleinParams
import Conjectures.Erdos.Oai14Beal.KleinPart01
import Conjectures.Erdos.Oai14Beal.Projection
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics and check certificates.
-/

/- OAI/NumberTheory/Beal/Klein/InitialScan.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Klein.Initial

def index (n k : ℕ) (q h t : ℤ) : ℕ :=
  (residue n q * n + residue n h) * k + residue k t

def bits (n k : ℕ) (xs : List (InvData ℤ)) : ℕ :=
  xs.foldr (fun d rest => (1 <<< index n k d.q d.h d.t) ||| rest) 0

structure Config where
  n : ℕ
  p : ℕ
  k : ℕ
  mask : ℕ
  left : ℕ
  right : ℕ

def c4 : Config := ⟨4, 2, 4, mask4, 0, 0⟩
def c5 : Config :=
  ⟨5, 5, 5, mask5,
   bits 5 5 (exceptions.filter (·.q == 3)),
   bits 5 5 exceptions⟩
def c9 : Config :=
  let mask := bits 9 3 (exceptions.filter (·.q != 3))
  ⟨9, 3, 3, mask9, mask, mask⟩

structure R (n : ℕ) where
  val : ℕ

variable {n : ℕ}

instance : Zero (R n) := ⟨⟨0⟩⟩
instance : One (R n) := ⟨⟨1⟩⟩
instance : NatCast (R n) := ⟨R.mk⟩
instance : Add (R n) := ⟨fun a b => ⟨a.val + b.val⟩⟩
instance : Neg (R n) := ⟨fun a => ⟨(n-1) * a.val⟩⟩
instance : Sub (R n) := ⟨fun a b => a + -b⟩
instance : Mul (R n) := ⟨fun a b => ⟨a.val * b.val⟩⟩
instance : Pow (R n) ℕ := ⟨fun a e => ⟨a.val ^ e⟩⟩

def R.res (m : ℕ) (a : R n) := a.val % m

def R.norm (a : R n) : R n := ⟨a.res n⟩

def R.zeroMod (m : ℕ) (a : R n) : Bool := a.res m == 0

def zeroVec (m : ℕ) (v : Vec (R n)) : Bool :=
  v.x.zeroMod m && v.y.zeroMod m && v.z.zeroMod m

def vectors (m : ℕ) : List (Vec (R m)) :=
  let l := List.range m
  l.flatMap fun x => l.flatMap fun y => l.map fun z => ⟨⟨x⟩, ⟨y⟩, ⟨z⟩⟩

def every {α : Type} (xs : List α) (f : α → Bool) : Bool :=
  List.rec true (fun x _ rec => f x && rec) xs

def keep {α : Type} (xs : List α) (f : α → Bool) : List α :=
  List.rec [] (fun x _ rec => bif f x then x :: rec else rec) xs

section
variable {A : Type}

def start [Zero A] (d : Vec A) : InvData A :=
  ⟨0, d.x, d.y, d.z⟩

variable [One A] [Add A] [Sub A] [Mul A] [Pow A ℕ]

def a0 (d : Vec A) := (d.x^3)^11

def b0 (d : Vec A) := (1 - a0 d * d.x^3) * d.z^11

def error (d : Vec A) := 1 - (a0 d * d.x^3 + b0 d * d.z)

end

def tensor (d : Vec (R n)) : Form (R n) :=
  (start d).mainForm (a0 d).norm (b0 d).norm

def R.third (a : R n) : R n :=
  ⟨a.val / 3 + (a.val % 3) * 7⟩

def ghat (B : Form (R n)) (v : Vec (R n)) : Vec (R n) :=
  (B.g3 v).map R.third

def that (B : Form (R n)) (v : Vec (R n)) : R n :=
  (ghat B v).dot ((B.M v).adj.mulVec (ghat B v))

namespace Config
variable (C : Config)

def relevant (d : Vec (R C.n)) : Bool :=
  (d.z^2 + d.y^3 - d.x^7).zeroMod C.n &&
  !(d.z.zeroMod C.p && d.y.zeroMod C.p) &&
  (List.range C.n).any (fun u => (d.z - (R.mk u)^2).zeroMod C.n)

def idx (B : Form (R C.n)) (v : Vec (R C.n)) : ℕ :=
  ((B.q v).res C.n * C.n + (B.h v).res C.n) * C.k + (that B v).res C.k

def survey {α : Type} (xs : List α)
    (flags : α → Bool × Bool × Bool) (test : α → α → Bool) : Bool :=
  let ls := keep xs fun x => (flags x).2.1
  let rs := keep xs fun x => (flags x).2.2
  (every xs fun x => (flags x).1) && every ls fun x => every rs (test x)

def flags (B : Form (R C.n)) (v : Vec (R C.n)) : Bool × Bool × Bool :=
  let i := C.idx B v
  let ok :=

    zeroVec C.n (B.g3 v - (ghat B v).scale 3) &&

    (zeroVec C.p v || C.mask.testBit i)
  (ok, C.left.testBit i, C.right.testBit i)

def scan (B : Form (R C.n)) : Bool :=
  survey (vectors C.n) (C.flags B) (fun v w => zeroVec C.p (v.cross w))

def check : Bool :=
  every (vectors C.n) fun d =>
    !C.relevant d || ((error d).zeroMod C.n && C.scan (tensor d))

end Config

def Checked : Prop := c4.check = true ∧ c5.check = true ∧ c9.check = true

end OAI.NumberTheory.Beal.Klein.Initial

end
end
end

/- OAI/NumberTheory/Beal/Klein/Theory.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Klein

def delta : ℝ := Real.sqrt 108

def Mat.vol (X : Mat ℝ) : ℝ := X.det / delta

namespace Phys

section
variable {R : Type} [Add R] [Sub R] [Mul R] [Pow R ℕ] [NatCast R]

def K (v : Vec R) :=
  v.x^3 * v.y + v.y^3 * v.z + v.z^3 * v.x

def h (v : Vec R) :=
  5*v.x^2*v.y^2*v.z^2 - (v.x^5*v.z + v.y^5*v.x + v.z^5*v.y)

def G (v : Vec R) : Vec R :=
  let f := fun x y z => 10*x*y^2*z^2 - (5*x^4*z + y^5)
  ⟨f v.x v.y v.z, f v.y v.z v.x, f v.z v.x v.y⟩

def C (v : Vec R) : Mat R :=
  .ofSymm (2*v.x*v.y) (v.x^2) (v.z^2) (2*v.y*v.z) (v.y^2) (2*v.z*v.x)

def D (v : Vec R) := (C v).mulVec v

def T (v : Vec R) := (G v).dot ((C v).adj.mulVec (G v))

end

def q (v : Vec ℝ) := -(K v) / 3

def t (v : Vec ℝ) := T v / 12

def k (v : Vec ℝ) := ((C v).adj.mulVec (G v)).scale (1/2)

def w (v : Vec ℝ) := ((D v).cross (G v)).scale (-delta/36)

def l (v : Vec ℝ) := ((C (D v)).mulVec (G v)).scale (1/2)

def j (v : Vec ℝ) := Mat.vol ⟨v, k v, l v⟩

def invs (v : Vec ℝ) : InvData ℝ := ⟨q v, h v, t v, j v⟩

def tensor : Form ℝ :=
  ⟨0,-1/6,0,0,0,0,0,0,0,-1/6,0,-1/6,0,0,0⟩

def mainBasis (v : Vec ℝ) (r s : ℝ) : Mat ℝ :=
  ⟨v, k v, (w v).scale r + (l v).scale s⟩

def sideBasis (v : Vec ℝ) : Mat ℝ := ⟨v, w v, l v⟩

end Phys

open Phys

def Model (X : Mat ℝ) (g : ℝ) (A : Form ℝ) : Prop :=
  (tensor.pull X).scale g = A

def IsZ (x : ℝ) : Prop := ∃ z : ℤ, x = z

def InL (L : Mat ℝ) (v : Vec ℝ) : Prop :=
  ∃ u : Vec ℤ, L.mulVec u.cast = v

def InQ (L : Mat ℝ) (v : Vec ℝ) : Prop :=
  ∃ n : ℤ, n ≠ 0 ∧ InL L (v.scale n)

def Mat.Cols (X : Mat ℝ) (p : Vec ℝ → Prop) : Prop :=
  p X.a ∧ p X.b ∧ p X.c

class PhysicalTheory : Prop where
  syzygy (v : Vec ℝ) :
    (j v)^2 = InvData.rhs (q v) (h v) (t v)
  hom (s : ℝ) (v : Vec ℝ) :
    invs (v.scale s) = ⟨s^4 * q v, s^6 * h v, s^14 * t v, s^21 * j v⟩
  upper (v : Vec ℝ) :
    |q v| ≤ 0.114 * v.sq^2 ∧ |h v| ≤ 0.27 * v.sq^3 ∧
      -(0.10 * v.sq^7) ≤ t v ∧ t v ≤ 0.06 * v.sq^7
  lower (v : Vec ℝ) :
    v.sq^2 ≤ 18 * |q v| ∨ v.sq^3 ≤ 10 * |h v| ∨ v.sq^7 ≤ 100 * |t v|
  mainVol (v : Vec ℝ) (r s : ℝ) :
    (mainBasis v r s).vol = r * (invs v).m + s * j v
  sideVol (v : Vec ℝ) :
    (sideBasis v).vol = (invs v).n
  mainModel (v : Vec ℝ) (r s : ℝ) :
    Model (mainBasis v r s) 1 ((invs v).mainForm r s)
  sideModel (v : Vec ℝ) :
    Model (sideBasis v) 1 (invs v).sideForm

  eval {X : Mat ℝ} {g} {A} (vol : X.vol ≠ 0) (m : Model X g A) (u : Vec ℝ) :
    A.q u = g * q (X.mulVec u) ∧
    A.h u = g^3 * X.vol^2 * h (X.mulVec u) ∧
    A.t9 u = 9 * g^8 * X.vol^6 * t (X.mulVec u)
  changeModel {X Y P : Mat ℝ} {r g : ℝ} {A B}
      (nr : r ≠ 0) (rel : X * P = Y.scale r)
      (m : Model X 1 A) (coeffs : (A.pull P).scale g = B.scale (r^4)) :
    Model Y g B
  frameQ {L : Mat ℝ} {A : Form ℤ} {v}
      (vol : L.vol = 1) (m : Model L 1 A.cast) (hv : InL L v) :
    InQ L (k v) ∧ InQ L (w v) ∧ InQ L (l v)
  integral_j {L : Mat ℝ} {A : Form ℤ} {v}
      (vol : L.vol = 1) (m : Model L 1 A.cast) (hv : InL L v)
      (hq : IsZ (q v)) (hh : IsZ (h v)) (ht : IsZ (t v)) :
    IsZ (j v)

def Lifted (s : Solution) (v : Vec ℝ) : Prop :=
  invs v = ⟨0, s.z, s.v, (s.u:ℝ)^2⟩ ∧ v.sq ≤ 78^2

def Test (v : Vec ℝ) : Prop := IsZ (K v) ∧ IsZ (h v) ∧ IsZ (T v)

structure Ready (L : Mat ℝ) : Prop where
  vol : L.vol = 1
  test : ∀ v, InL L v → Test v

def Gamma (L : Mat ℝ) (v : Vec ℝ) : Prop :=
  InQ L v ∧ Test v

def Blocked (X : Mat ℝ) (p : ℕ) : Prop :=
  ∀ a b c : ℕ, a < p → b < p → c < p →
    Test ((X.mulVec ⟨a, b, c⟩).scale (p:ℝ)⁻¹) →
    a = 0 ∧ b = 0 ∧ c = 0

class GeometryTheory : Prop where
  lift (s : Solution) : ∃ v, Lifted s v
  short (L : Mat ℝ) (vol : L.vol = 1) :
    ∃ U : Mat ℤ, U.det = 1 ∧
      (L.mulVec U.a.cast).sq ≤ 7.72 ∧
      (1 ≤ |q (L.mulVec U.a.cast)| → (L.mulVec U.b.cast).sq ≤ 7.72)
  good {L : Mat ℝ} {v} {p : ℕ}
      (pp : p.Prime) (p5 : 5 ≤ p) (p7 : p ≠ 7)
      (ready : Ready L) (rat : InQ L v)
      (test : IsZ (K v / p) ∧ IsZ (h v / p) ∧ IsZ (T v / p)) :
    Test (v.scale (p:ℝ)⁻¹)

  obstruction {L X : Mat ℝ} {p : ℕ} {n d : ℤ}
      (ready : Ready L) (basis : X.Cols (Gamma L))
      (pp : p.Prime) (block : Blocked X p)
      (vol : X.vol * d = n) (n0 : n ≠ 0) (pn : (p:ℤ) ∣ n) (pd : ¬(p:ℤ) ∣ d) :
    False
  coords {L X : Mat ℝ} {d : ℤ}
      (ready : Ready L) (basis : X.Cols (Gamma L))
      (vol : X.vol * d = 1) (b2 : Blocked X 2) (b3 : Blocked X 3) :
    ∃ u : Vec ℤ, X.mulVec u.cast = L.a ∧ (u.content : ℤ) ∣ d

def CandidateGoal : Prop :=
  ∀ s : Solution,
  ∃ (L : Mat ℝ) (A : Form ℤ) (v : Vec ℝ) (a : InvData ℤ),
    Ready L ∧ Lifted s L.a ∧ Model L 1 A.cast ∧
    InL L v ∧ a ∈ candidates ∧ invs v = a.cast

end OAI.NumberTheory.Beal.Klein

end
end
end

/- OAI/NumberTheory/Beal/Klein/GeometryChart.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Klein.Geo
open scoped Classical

open Phys
variable {R : Type} [CommRing R]

section

def H (b e : R) :=
  b^3 + 8*b^2 + 5*b - 1 + e * (-2*b^2 - 7*b + 1) + b*e^2

def S (b e : R) :=
  -b^8 + 228*b^7 - 42*b^6 - 1736*b^5 - 3395*b^4 - 3360*b^3 - 1666*b^2 - 236*b - 1
  + e * (6*b^7 - 854*b^6 + 294*b^5 + 4480*b^4 + 6790*b^3 + 4452*b^2 + 756*b + 2)
  + e^2 * (-15*b^6 + 1154*b^5 - 1059*b^4 - 4818*b^3 - 4324*b^2 - 824*b - 1)
  + e^3 * (20*b^5 - 618*b^4 + 1366*b^3 + 2058*b^2 + 322*b)
  + e^4 * (-15*b^4 + 50*b^3 - 560*b^2 - 18*b)
  + e^5 * (6*b^3 + 40*b^2)
  + e^6 * (-b^2)

def J (b : R) :=
  b^12 + 522*b^11 - 8955*b^10 - 37950*b^9 - 70998*b^8 - 131562*b^7
  - 253239*b^6 - 316290*b^5 - 218058*b^4 - 80090*b^3 - 14631*b^2 - 510*b + 1

def cubic (a b c r : R) := r^3 + a*r^2 + b*r + c

def Hbar (P r E : R) := cubic
  (2*P - 2*E*P^2)
  (P^2 - 15*E + 7*E^2*P)
  (1 - 3*E*P + 2*E^2*P^2) r

def Sbar (P r E : R) :=
  -P^2*r^8 + 336*P^2*r^5 - 42*P^2*r^2 + 434*P*r^6 + 56*P*r^3 - 7*P + 212*r^7 + 805*r^4 - 84*r
  + E * (-770*P^2*r^6 - 1610*P^2*r^3 + 42*P^2 + 42*P*r^7 - 6020*P*r^4 + 308*P*r - 9450*r^5 - 504*r^2)
  + E^2 * (9581*P^2*r^4 - 416*P^2*r + 6818*P*r^5 + 4296*P*r^2 - 735*r^6 + 30470*r^3 - 785)
  + E^3 * (980*P^2*r^5 - 2978*P^2*r^2 - 19446*P*r^3 + 1508*P - 20482*r^4 + 6770*r)
  + E^4 * (-3430*P^2*r^3 - 2116*P^2 - 5145*P*r^4 - 14966*P*r - 30380*r^2)
  + E^5 * (11368*P^2*r + 26068*P*r^2 + 14406*r^3 + 10192)
  + E^6 * (-2401*P^2*r^2 - 1372*P - 9604*r)

end

lemma K_chart (b z : R) : K ⟨1,b*z^3,z⟩ = z^3 * (1+b+b^3*z^7) := by
  unfold K
  dsimp
  ring

lemma h_chart (b z : R) :
    b^2 * h ⟨1,b*z^3,z⟩ = -z * H b (1+b+b^3*z^7) := by
  unfold h H
  dsimp
  ring

set_option maxHeartbeats 1000000 in
lemma T_chart (b z : R) :
    b^6 * T ⟨1,b*z^3,z⟩ = S b (1+b+b^3*z^7) := by
  simp [T, C, G, Vec.dot, Mat.adj, Mat.ofSymm, Vec.cross, Mat.transpose, Mat.mulVec, S]
  ring

set_option maxHeartbeats 1000000 in
lemma J_sq (b : R) :
    J b ^ 2 = 12^3 * b * (b+1) * H b 0 ^ 7 - S b 0 ^ 3 := by
  unfold J H S
  ring

lemma H_rescale (P r E : R) (hp : P^3 = 7) :
    H (2+P^2*r) (P^4*E) = P^6 * Hbar P r E := by
  unfold H Hbar cubic
  grind only

set_option maxHeartbeats 1000000 in
lemma S_rescale (P r E : R) (hp : P^3 = 7) :
    S (2+P^2*r) (P^4*E) = P^14 * Sbar P r E := by
  unfold S Sbar
  grind only

private def bezH (P r : R) :=
  444*P^2*r^7 - 79563*P^2*r^4 + 9120*P^2*r - 148606*P*r^5
  + 20942*P*r^2 - 95563*r^6 - 90861*r^3 + 6077
private def bezS (P r : R) :=
  124*P^2 + 683*P*r + 444*r^2

set_option maxHeartbeats 1000000 in
lemma bezout (P r : R) (hp : P^3 = 7) :
    ∃ a b, a * Hbar P r 0 + b * Sbar P r 0 = 1 := by
  refine ⟨bezH P r, bezS P r, ?_⟩
  unfold bezH bezS Hbar cubic Sbar
  grind only

end OAI.NumberTheory.Beal.Klein.Geo

end
end
end

/- OAI/NumberTheory/Beal/Klein/Lattice.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Klein
open scoped Classical

lemma delta_pos : 0 < delta := Real.sqrt_pos_of_pos (by norm_num)
lemma delta_sq : delta^2 = 108 := Real.sq_sqrt (by norm_num)

namespace Mat

lemma vol_mul (X Y : Mat ℝ) : (X * Y).vol = X.vol * Y.det := by
  rw [vol, det_mul, vol]
  ring

lemma vol_scale (s : ℝ) (X : Mat ℝ) : (X.scale s).vol = s^3 * X.vol := by
  rw [vol, det_scale, vol]
  ring

lemma vol_mul_delta (X : Mat ℝ) : X.vol * delta = X.det :=
  div_mul_cancel₀ _ delta_pos.ne'

lemma det_of_vol {X : Mat ℝ} (h : X.vol = 1) : X.det = delta := by
  rw [← vol_mul_delta, h, one_mul]

end Mat

open Vec Mat
variable {L X : Mat ℝ} {u v : Vec ℝ}

lemma IsZ.intCast (n : ℤ) : IsZ n := ⟨n, rfl⟩

lemma InL.inQ (hu : InL L u) : InQ L u :=
  ⟨1, one_ne_zero, by simpa using hu⟩

lemma InL.a (L : Mat ℝ) : InL L L.a :=
  ⟨.e1, by simpa [Vec.cast, Vec.map, e1] using mulVec_e1 L⟩

lemma InL.b (L : Mat ℝ) : InL L L.b :=
  ⟨.e2, by simpa [Vec.cast, Vec.map, e2] using mulVec_e2 L⟩

lemma InL.c (L : Mat ℝ) : InL L L.c :=
  ⟨.e3, by simpa [Vec.cast, Vec.map, e3] using mulVec_e3 L⟩

lemma InL.add (hu : InL L u) (hv : InL L v) : InL L (u + v) := by
  obtain ⟨x,rfl⟩ := hu
  obtain ⟨y,rfl⟩ := hv
  rw [← mulVec_add]
  exact ⟨x+y, congrArg L.mulVec (by (first | apply Vec.ext | apply Mat.ext <;> apply Vec.ext) <;> simp)⟩

lemma InL.scale (hu : InL L u) (n : ℤ) : InL L (u.scale (n:ℝ)) := by
  obtain ⟨x,rfl⟩ := hu
  rw [← mulVec_scale]
  exact ⟨x.scale n, congrArg L.mulVec (by (first | apply Vec.ext | apply Mat.ext <;> apply Vec.ext) <;> simp)⟩

lemma InL.mulVec (h : X.Cols (InL L)) (v : Vec ℤ) : InL L (X.mulVec v.cast) :=
  ((h.1.scale v.x).add (h.2.1.scale v.y)).add (h.2.2.scale v.z)

lemma InQ.of_scale {n : ℤ} (h : InQ L (u.scale (n:ℝ))) (hn : n ≠ 0) : InQ L u := by
  obtain ⟨m, hm, h⟩ := h
  rw [Vec.scale_scale, ← Int.cast_mul] at h
  exact ⟨m * n, mul_ne_zero hm hn, h⟩

lemma InQ.scale (hu : InQ L u) (n : ℤ) : InQ L (u.scale (n:ℝ)) := by
  obtain ⟨m, hm, hu⟩ := hu
  refine ⟨m, hm, ?_⟩
  rw [Vec.scale_scale, mul_comm, ← Vec.scale_scale]
  exact hu.scale n

lemma InQ.scale_inv (hu : InQ L u) {n : ℤ} (hn : n ≠ 0) :
    InQ L (u.scale (n:ℝ)⁻¹) := by
  refine InQ.of_scale ?_ hn
  rwa [Vec.scale_scale, mul_inv_cancel₀ (by exact_mod_cast hn), Vec.one_scale]

lemma InQ.add (hu : InQ L u) (hv : InQ L v) : InQ L (u + v) := by
  obtain ⟨m, hm, hu⟩ := hu
  obtain ⟨n, hn, hv⟩ := hv
  refine ⟨m*n, mul_ne_zero hm hn, ?_⟩
  rw [Int.cast_mul, Vec.scale_add]
  apply InL.add
  · rw [mul_comm, ← Vec.scale_scale]
    exact hu.scale n
  · rw [← Vec.scale_scale]
    exact hv.scale m

lemma InQ.mulVec (h : X.Cols (InQ L)) (v : Vec ℤ) : InQ L (X.mulVec v.cast) :=
  ((h.1.scale v.x).add (h.2.1.scale v.y)).add (h.2.2.scale v.z)

lemma Mat.vol_mul_int (X : Mat ℝ) (U : Mat ℤ) :
    (X * U.cast).vol = X.vol * U.det := by
  rw [vol_mul]
  simp [det, Vec.dot, cross]

lemma InQ.vol (h : X.Cols (InQ L)) (hvol : L.vol = 1) :
    ∃ n d : ℤ, d ≠ 0 ∧ X.vol * (d:ℝ) = n := by
  obtain ⟨⟨m, hm, x, hx⟩, ⟨n, hn, y, hy⟩, p, hp, z, hz⟩ := h
  let U : Mat ℤ := ⟨x,y,z⟩
  refine ⟨U.det, m*n*p, mul_ne_zero (mul_ne_zero hm hn) hp, ?_⟩
  have he : L * U.cast = ⟨X.a.scale (m:ℝ), X.b.scale (n:ℝ), X.c.scale (p:ℝ)⟩ :=
    Mat.ext hx hy hz
  have ht := vol_mul_int L U
  rw [he, hvol, one_mul] at ht
  rw [← ht]
  simp [Mat.vol, det, scale_cross, cross_scale, scale_dot, dot_scale]
  ring

end OAI.NumberTheory.Beal.Klein

end
end
end

/- OAI/NumberTheory/Beal/Klein/GeometryFibre.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Klein.Geo
open scoped Classical

open Phys Vec Mat

def data {R : Type} [CommRing R] (v : Vec R) : Vec R := ⟨K v, h v, T v⟩

section
variable {R R' : Type} [CommRing R] [CommRing R']

lemma K_scale (s : R) (v : Vec R) : K (v.scale s) = s^4 * K v := by
  simp [K]
  ring

lemma h_scale (s : R) (v : Vec R) : h (v.scale s) = s^6 * h v := by
  simp [h]
  ring

lemma T_scale (s : R) (v : Vec R) : T (v.scale s) = s^14 * T v := by
  have hC : C (v.scale s) = (C v).scale (s^2) := by
    (first | apply Vec.ext | apply Mat.ext <;> apply Vec.ext) <;> simp [C, ofSymm] <;> ring
  have hG : G (v.scale s) = (G v).scale (s^5) := by
    (first | apply Vec.ext | apply Mat.ext <;> apply Vec.ext) <;> simp [G] <;> ring
  simp only [T, hC, hG, adj_scale, scale_mulVec, mulVec_scale, scale_dot, dot_scale]
  ring

@[local simp] theorem simpNumberTheoryBealKleinGeometryFibremap_ofNat : OAI.fieldType (@map_ofNat) := @map_ofNat

lemma map_data (f : R →+* R') (v : Vec R) : (data v).map f = data (v.map f) := by
  simp [data, K, h, T, G, C, adj, transpose, ofSymm, Vec.dot, mulVec, cross, Vec.map]

lemma map_det (f : R →+* R') (A : Mat R) : f A.det = (A.map f).det := by
  simp [det, Vec.dot, cross]

lemma map_Hbar (f : R →+* R') (P r E : R) :
    f (Hbar P r E) = Hbar (f P) (f r) (f E) := by
  simp [Hbar, cubic]

lemma map_Sbar (f : R →+* R') (P r E : R) :
    f (Sbar P r E) = Sbar (f P) (f r) (f E) := by
  simp [Sbar]

end

lemma nonzero_coords {R : Type} [Field R] {v : Vec R} (hv : data v = 0) (hne : v ≠ 0) :
    v.x ≠ 0 ∧ v.y ≠ 0 ∧ v.z ≠ 0 := by
  have hK : K v = 0 := congrArg Vec.x hv
  have hT : T v = 0 := congrArg Vec.z hv
  rcases v with ⟨x,y,z⟩
  clear hv
  change x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0
  by_contra hc
  have h : (y=0 ∧ z=0) ∨ (x=0 ∧ z=0) ∨ (x=0 ∧ y=0) := by
    simp only [K] at hK
    by_cases hx : x=0 <;> by_cases hy : y=0 <;>
      simp_all
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    simp [T, G, C, ofSymm, adj, transpose, mulVec, Vec.dot, cross] at hT <;>
    apply hne <;> (first | apply Vec.ext | apply Mat.ext <;> apply Vec.ext) <;> simp_all

lemma line {R : Type} [Field R] (hc : (7:R) = 0) {v : Vec R}
    (hv : data v = 0) : v.z = 4 * v.x := by
  by_cases hne : v = 0
  · simp [hne]
  have ⟨hx,_,hz⟩ := nonzero_coords hv hne
  let z := v.x⁻¹ * v.z
  let b := (v.x⁻¹ * v.y)/z^3
  have hz0 : z ≠ 0 := mul_ne_zero (inv_ne_zero hx) hz
  have hv' : v.scale v.x⁻¹ = ⟨1,b*z^3,z⟩ := by
    (first | apply Vec.ext | apply Mat.ext <;> apply Vec.ext) <;> simp [b, hx, hz0]
    rfl
  have hk : K v = 0 := congrArg Vec.x hv
  have hh : h v = 0 := congrArg Vec.y hv
  have hs := K_scale v.x⁻¹ v
  rw [hk, mul_zero, hv', K_chart] at hs
  have he := (mul_eq_zero.mp hs).resolve_left (pow_ne_zero 3 hz0)
  have hc' := h_chart b z
  rw [he, ← hv', h_scale, hh, mul_zero, mul_zero] at hc'
  have hH := (mul_eq_zero.mp hc'.symm).resolve_left (neg_ne_zero.mpr hz0)
  have hb : b = 2 := by
    have : (b-2)^3 = 0 := by
      unfold H at hH
      linear_combination hH - (2*b^2-b+1)*hc
    exact sub_eq_zero.mp (by simpa using this)
  have hz4 : z = 4 := by
    rw [hb] at he
    have : (z-4)^7 = 0 := by
      clear * - hc he
      grind only
    exact sub_eq_zero.mp (by simpa using this)
  rwa [show z = v.z / v.x by simp [z, div_eq_mul_inv, mul_comm], div_eq_iff hx] at hz4

end OAI.NumberTheory.Beal.Klein.Geo

end
end
end

/- OAI/NumberTheory/Beal/Klein/GeometryLift.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Klein.Geo
open scoped Classical

open Phys

private lemma seventh (x : ℝ) : ∃ z : ℝ, z^7 = x := by
  rcases le_total 0 x with hx | hx
  · exact ⟨_, Real.rpow_inv_natCast_pow hx (by decide)⟩
  · refine ⟨-((-x)^((↑(7:ℕ):ℝ))⁻¹), ?_⟩
    rw [Odd.neg_pow (by decide), Real.rpow_inv_natCast_pow (neg_nonneg.mpr hx) (by decide), neg_neg]

private lemma arc_pos {b : ℝ} (hb : -1.06 ≤ b) (hb' : b ≤ -0.997) : 0 < H b 0 := by
  have h₃ : (-1.06:ℝ)^3 ≤ b^3 := (Odd.strictMono_pow (by decide)).monotone hb
  have h₂ : (0.997:ℝ)^2 ≤ b^2 := by nlinarith
  unfold H
  linarith

private lemma chooseB (Z U : ℝ) (hZ : Z ≠ 0) :
    ∃ b : ℝ, b < 0 ∧ 0 < b*(b+1)*H b 0^7 / Z^7 ∧
      J b^2 = 12^3 * (b*(b+1)*H b 0^7 / Z^7) * U^4 := by
  let r (b : ℝ) := b*(b+1)*H b 0^7 / Z^7
  let f (b : ℝ) := J b - Real.sqrt (12^3 * r b * U^4)
  have cf : Continuous f := by
    unfold f r J H
    fun_prop
  have hf : 0 < f (-1) := by norm_num [f, J, r]
  obtain ⟨b, hb, hr, he⟩ : ∃ b : ℝ, b < 0 ∧ 0 < r b ∧ f b = 0 := by
    rcases hZ.lt_or_gt with hZ | hZ
    · have endpoint : f (-0.997) ≤ 0 :=
        sub_nonpos.mpr ((by norm_num [J] : J (-0.997:ℝ) ≤ 0).trans (Real.sqrt_nonneg _))
      obtain ⟨b, ⟨h₁,h₂⟩, e⟩ :=
        intermediate_value_Icc' (by norm_num) cf.continuousOn ⟨endpoint, hf.le⟩
      have hn : -1 ≠ b := fun h => hf.ne' (h ▸ e)
      have hb : b < 0 := by linarith
      have hh := arc_pos (by linarith) h₂
      exact ⟨b, hb, div_pos_of_neg_of_neg (mul_neg_of_neg_of_pos
        (mul_neg_of_neg_of_pos hb (by linarith [lt_of_le_of_ne h₁ hn]))
        (pow_pos hh _)) (Odd.pow_neg (by decide) hZ), e⟩
    · have endpoint : f (-1.06) ≤ 0 :=
        sub_nonpos.mpr ((by norm_num [J] : J (-1.06:ℝ) ≤ 0).trans (Real.sqrt_nonneg _))
      obtain ⟨b, ⟨h₁,h₂⟩, e⟩ :=
        intermediate_value_Icc (by norm_num) cf.continuousOn ⟨endpoint, hf.le⟩
      have hn : b ≠ -1 := fun h => hf.ne' (h ▸ e)
      have hb : b < 0 := by linarith
      have hh := arc_pos h₁ (by linarith)
      exact ⟨b, hb, div_pos (mul_pos
        (mul_pos_of_neg_of_neg hb (by linarith [lt_of_le_of_ne h₂ hn]))
        (pow_pos hh _)) (pow_pos hZ _), e⟩
  refine ⟨b, hb, hr, ?_⟩
  have hj : J b = Real.sqrt (12^3 * r b * U^4) := sub_eq_zero.mp he
  rw [hj, Real.sq_sqrt (by positivity)]

private lemma arc_lift (Z U : ℝ) (hZ : Z ≠ 0) :
    ∃ v : Vec ℝ, q v = 0 ∧ 0 < h v / Z ∧
      t v ^ 3 = (h v / Z)^7 * (Z^7 - U^4) := by
  obtain ⟨b, hb, hr, hj⟩ := chooseB Z U hZ
  have hb0 := hb.ne
  obtain ⟨z, hz⟩ := seventh (-(b+1) / b^3)
  have he : 1+b+b^3*z^7 = 0 := by
    rw [hz, mul_div_cancel₀ _ (pow_ne_zero _ hb0)]
    ring
  let v : Vec ℝ := ⟨1,b*z^3,z⟩
  have hh : b^18 * h v^7 = b*(b+1)*H b 0^7 := calc
    _ = b^4 * (b^2 * h v)^7 := by ring
    _ = -(b^4 * z^7) * H b 0^7 := by
      rw [show b^2 * h v = _ from h_chart b z, he]
      ring
    _ = _ := by linear_combination -(b * H b 0 ^ 7) * he
  have he' : b^18 * (h v / Z)^7 = b*(b+1)*H b 0^7 / Z^7 := by
    rw [div_pow, ← mul_div_assoc, hh]
  have hv : 0 < h v / Z := Odd.pow_pos_iff (n := 7) (by decide) |>.mp <|
    pos_of_mul_pos_right (he'.symm ▸ hr) (by positivity)
  refine ⟨v, ?_, hv, ?_⟩
  · simp [q, v, K_chart, he]
  have ht : 12^3 * b^18 * t v^3 = S b 0^3 := by
    have hT : b^6 * T v = S b 0 := by simpa only [he] using T_chart b z
    rw [← hT]
    unfold t
    ring
  apply mul_left_cancel₀ (show 12^3 * b^18 ≠ 0 by positivity)
  rw [ht, mul_assoc (12^3) (b^18), ← mul_assoc (b^18), he']
  have hj' := J_sq b
  rw [hj] at hj'
  have hx := div_mul_cancel₀ (b*(b+1)*H b 0^7) (pow_ne_zero 7 hZ)
  linear_combination hj' - 12^3*hx

variable [PhysicalTheory]

private lemma scaled_lift (Z U V : ℝ) (hZ : Z ≠ 0) (he : U^4 + V^3 = Z^7) :
    ∃ v : Vec ℝ, invs v = ⟨0, Z, V, U^2⟩ := by
  obtain ⟨w,hq,hpos,ht⟩ := arc_lift Z U hZ
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a^6 = (h w / Z)⁻¹ :=
    ⟨_, Real.rpow_inv_natCast_pow (inv_pos.mpr hpos).le (by decide)⟩
  have hah : a^6 * (h w / Z) = 1 := by rw [ha, inv_mul_cancel₀ hpos.ne']
  have hh : a^6 * h w = Z := by
    rw [← mul_div_assoc, div_eq_one_iff_eq hZ] at hah
    exact hah
  have hatt : a^14 * t w = V := by
    apply (Odd.strictMono_pow (n := 3) (by decide)).injective
    change (a^14 * t w)^3 = V^3
    rw [mul_pow, ht, ← pow_mul, show (14:ℕ)*3 = 6*7 by decide, pow_mul, ← mul_assoc,
      ← mul_pow, hah, one_pow, one_mul]
    exact sub_eq_of_eq_add' he.symm
  let v := w.scale a
  have hi : invs v = ⟨0, Z, V, a^21*j w⟩ := by
    rw [PhysicalTheory.hom, hq, mul_zero, hh, hatt]
  have hqv : q v = 0 := congrArg InvData.q hi
  have hhv : h v = Z := congrArg InvData.h hi
  have htv : t v = V := congrArg InvData.t hi
  have hj : j v ^ 2 = (U^2)^2 := by
    rw [PhysicalTheory.syzygy, hqv, hhv, htv]
    unfold InvData.rhs
    linear_combination -he
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hj with hj | hj
  · exact ⟨v, by simp only [invs, hqv, hhv, htv, hj]⟩
  · refine ⟨v.scale (-1), ?_⟩
    rw [PhysicalTheory.hom, hqv, hhv, htv, hj]
    norm_num

theorem lift (s : Solution) : ∃ v, Lifted s v := by
  obtain ⟨v,hv⟩ := scaled_lift s.z s.u s.v (by exact_mod_cast s.z0) (by exact_mod_cast s.eqn)
  refine ⟨v, hv, ?_⟩
  rcases PhysicalTheory.lower v with hq | hh | ht
  · rw [show q v = 0 from congrArg InvData.q hv] at hq
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
    exact hq.trans (by norm_num)
  · rw [show h v = s.z from congrArg InvData.h hv] at hh
    apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (by positivity)
    apply hh.trans
    apply le_of_pow_le_pow_left₀ (n := 7) (by decide) (by positivity)
    have hz : |(s.z:ℝ)^7| ≤ 2^240 := by
      have hh' := (Nat.cast_le (α := ℝ)).mpr s.zb
      rw [Nat.cast_pow] at hh'
      simpa using hh'
    rw [mul_pow, ← abs_pow]
    exact (mul_le_mul_of_nonneg_left hz (by positivity)).trans (by norm_num)
  · rw [show t v = s.v from congrArg InvData.t hv] at ht
    apply le_of_pow_le_pow_left₀ (n := 7) (by decide) (by positivity)
    apply ht.trans
    apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (by positivity)
    have hv' : |(s.v:ℝ)^3| ≤ 2^240 := by
      have hh' := (Nat.cast_le (α := ℝ)).mpr s.vb
      rw [Nat.cast_pow] at hh'
      simpa using hh'
    rw [mul_pow, ← abs_pow]
    exact (mul_le_mul_of_nonneg_left hv' (by positivity)).trans (by norm_num)

end OAI.NumberTheory.Beal.Klein.Geo

end
end
end

/- OAI/NumberTheory/Beal/Klein/GeometryVal.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Klein.Geo
open scoped Classical

open IsLocalRing

variable (V : ValuationSubring ℝ)

def size (x : Vec ℝ) := max ((V.valuation) x.x) (max ((V.valuation) x.y) ((V.valuation) x.z))

lemma valCast (n : ℤ) : (V.valuation) (n:ℝ) ≤ 1 :=
  (V.valuation_le_one_iff _).mpr (intCast_mem V n)

lemma size_le {x : Vec ℝ} {s : V.ValueGroup} :
    size V x ≤ s ↔ (V.valuation) x.x ≤ s ∧ (V.valuation) x.y ≤ s ∧ (V.valuation) x.z ≤ s := by
  simp [size]

lemma size_lt {x : Vec ℝ} {s : V.ValueGroup} :
    size V x < s ↔ (V.valuation) x.x < s ∧ (V.valuation) x.y < s ∧ (V.valuation) x.z < s := by
  simp [size]

lemma size_scale (s : ℝ) (x : Vec ℝ) : size V (x.scale s) = (V.valuation) s * size V x := by
  simp [size, mul_max]

lemma size_data_scale {s : ℝ} (hs : (V.valuation) s ≤ 1) (x : Vec ℝ) :
    size V (data (x.scale s)) ≤ (V.valuation) s * size V (data x) := by
  simp only [size, data, K_scale, h_scale, T_scale, map_mul, map_pow, mul_max]
  refine max_le_max ?_ (max_le_max ?_ ?_)
  all_goals
    exact mul_le_mul_of_nonneg_right (pow_le_of_le_one zero_le hs (by decide)) zero_le

lemma size_add {x y : Vec ℝ} (hx : size V x ≤ 1) (hy : size V y ≤ 1) :
    size V (x+y) ≤ 1 := by
  rw [size_le] at *
  exact ⟨(V.valuation.map_add ..).trans (max_le hx.1 hy.1),
    (V.valuation.map_add ..).trans (max_le hx.2.1 hy.2.1),
    (V.valuation.map_add ..).trans (max_le hx.2.2 hy.2.2)⟩

lemma res_zero (a : V) :
    IsLocalRing.residue V a = 0 ↔ (V.valuation) (V.subtype a) < 1 :=
  (residue_eq_zero_iff a).trans (V.valuation_lt_one_iff a)

lemma size_in {x : Vec ℝ} :
    size V x ≤ 1 ↔ ∃ x' : Vec V, x'.map V.subtype = x := by
  rw [size_le]
  constructor
  · rintro ⟨hx,hy,hz⟩
    exact ⟨⟨⟨_, (V.valuation_le_one_iff _).mp hx⟩,
      ⟨_, (V.valuation_le_one_iff _).mp hy⟩,
      ⟨_, (V.valuation_le_one_iff _).mp hz⟩⟩, rfl⟩
  · rintro ⟨x',rfl⟩
    exact ⟨V.valuation_le_one x'.x, V.valuation_le_one x'.y, V.valuation_le_one x'.z⟩

private theorem vec_ext_iff {R : Type} {x y : Vec R} :
    x = y ↔ x.x = y.x ∧ x.y = y.y ∧ x.z = y.z := by
  cases x; cases y; simp

lemma size_res (x : Vec V) :
    x.map (IsLocalRing.residue V) = 0 ↔ size V (x.map V.subtype) < 1 := by
  simp only [vec_ext_iff, Vec.map_x, Vec.map_y, Vec.map_z, Vec.zero_x, Vec.zero_y, Vec.zero_z,
    size_lt, res_zero]

lemma size_data {x : Vec ℝ} (hx : size V x ≤ 1) : size V (data x) ≤ 1 := by
  obtain ⟨x',rfl⟩ := (size_in V).mp hx
  rw [← map_data]
  exact (size_in V).mpr ⟨data x', rfl⟩

lemma res_data (x : Vec V) :
    data (x.map (IsLocalRing.residue V)) = 0 ↔ size V (data (x.map V.subtype)) < 1 := by
  rw [← map_data, size_res, map_data]

lemma unit_coords {x : Vec ℝ} (hx : size V x = 1) (hd : size V (data x) < 1) :
    (V.valuation) x.x = 1 ∧ (V.valuation) x.y = 1 ∧ (V.valuation) x.z = 1 := by
  obtain ⟨x',rfl⟩ := (size_in V).mp hx.le
  have hn := nonzero_coords ((res_data V x').mpr hd)
    (mt (size_res V x').mp (not_lt.mpr hx.ge))
  have eq (a : V) (ha : IsLocalRing.residue V a ≠ 0) : (V.valuation) (V.subtype a) = 1 :=
    le_antisymm (V.valuation_le_one a) (le_of_not_gt (mt (res_zero V a).mpr ha))
  exact ⟨eq _ hn.1, eq _ hn.2.1, eq _ hn.2.2⟩

lemma val_cubic {a b c r : ℝ} (ha : (V.valuation) a ≤ 1) (hb : (V.valuation) b ≤ 1) (hc : (V.valuation) c ≤ 1)
    (h : (V.valuation) (cubic a b c r) ≤ 1) : (V.valuation) r ≤ 1 := by
  by_contra! hn
  have h3 : 1 < (V.valuation) r ^ 3 := one_lt_pow₀ hn (by decide)
  have h1 : (V.valuation) (a*r^2) < (V.valuation) r ^ 3 := by
    rw [map_mul, map_pow]
    exact (mul_le_of_le_one_left' ha).trans_lt (pow_lt_pow_right₀ hn (by decide))
  have h2 : (V.valuation) (b*r) < (V.valuation) r ^ 3 := by
    rw [map_mul]
    exact (mul_le_of_le_one_left' hb).trans_lt
      (by simpa only [pow_one] using pow_lt_pow_right₀ hn (by decide : 1 < 3))
  rw [cubic, add_assoc, add_assoc, V.valuation.map_add_eq_of_lt_left, map_pow] at h
  · exact h3.not_ge h
  · rw [map_pow]
    exact (V.valuation.map_add ..).trans_lt (max_lt h1
      ((V.valuation.map_add ..).trans_lt (max_lt h2 (hc.trans_lt h3))))

lemma val_P {P : ℝ} (hP : P^3 = 7) : (V.valuation) P ≤ 1 := by
  by_contra! hn
  have h := one_lt_pow₀ hn (by decide : 3 ≠ 0)
  rw [← map_pow, hP] at h
  exact h.not_ge (by simp)

lemma res_bezout {P E r : ℝ} (hP : P^3 = 7) (hE : (V.valuation) E < 1)
    (hH : (V.valuation) (Hbar P r E) < 1) (hS : (V.valuation) (Sbar P r E) < 1) : False := by
  have hp := val_P V hP
  have hp' : P ∈ V := (V.valuation_le_one_iff _).mp hp
  have he' : E ∈ V := (V.valuation_le_one_iff _).mp hE.le
  have hr : (V.valuation) r ≤ 1 := by
    unfold Hbar at hH
    refine val_cubic V ?_ ?_ ?_ hH.le
    all_goals
      rw [V.valuation_le_one_iff]
      repeat' first
        | assumption
        | apply sub_mem
        | apply add_mem
        | apply mul_mem
        | apply pow_mem
        | exact one_mem _
        | exact ofNat_mem _ _
  let p : V := ⟨P, hp'⟩
  let e : V := ⟨E, he'⟩
  let r' : V := ⟨r, (V.valuation_le_one_iff _).mp hr⟩
  let f := IsLocalRing.residue V
  have hp3 : p^3 = 7 := V.subtype_injective (by rwa [map_pow, map_ofNat])
  have he : f e = 0 := (res_zero V _).mpr hE
  obtain ⟨a, b, hab⟩ := bezout (f p) (f r') (by rw [← map_pow, hp3, map_ofNat])
  have hh : f (Hbar p r' e) = 0 :=
    (res_zero V _).mpr (by rw [map_Hbar]; exact hH)
  have hs : f (Sbar p r' e) = 0 :=
    (res_zero V _).mpr (by rw [map_Sbar]; exact hS)
  rw [map_Hbar, he] at hh
  rw [map_Sbar, he] at hs
  simp [hh, hs] at hab

end OAI.NumberTheory.Beal.Klein.Geo

end
end
end

/- OAI/NumberTheory/Beal/Klein/GeometryLocalBound.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Klein.Geo
open scoped Classical

open Phys Vec Mat

private def root : ℝ := (7:ℝ) ^ ((↑(3:ℕ):ℝ))⁻¹

private lemma root_cube : root ^ 3 = 7 :=
  Real.rpow_inv_natCast_pow (by norm_num) (by decide)

private lemma root_ne : root ≠ 0 := by unfold root; positivity

variable (V : ValuationSubring ℝ)

private lemma chart_impossible (b z : ℝ) (hb : (V.valuation) b = 1) (hz : (V.valuation) z = 1)
    (hd : size V (data ((⟨1,b*z^3,z⟩ : Vec ℝ).scale root⁻¹)) < 1) : False := by
  obtain ⟨hk,hh,ht⟩ := (size_lt V).mp hd
  dsimp only [data] at hk hh ht
  obtain ⟨E, hE⟩ : ∃ E, 1+b+b^3*z^7 = root^4*E :=
    ⟨_, (mul_div_cancel₀ _ (pow_ne_zero _ root_ne)).symm⟩
  obtain ⟨r, hr⟩ : ∃ r, b = 2+root^2*r := by
    refine ⟨(b-2)/root^2, ?_⟩
    rw [mul_div_cancel₀ _ (pow_ne_zero _ root_ne)]
    ring
  apply res_bezout V (E := E) (r := r) root_cube
  · rw [K_scale, K_chart, hE, mul_left_comm, inv_pow,
      inv_mul_cancel_left₀ (pow_ne_zero _ root_ne), map_mul, map_pow, hz, one_pow, one_mul] at hk
    exact hk
  · have hu : ∀ x : ℝ, (V.valuation) (b^2*x) = (V.valuation) x := by intro x; rw [map_mul, map_pow, hb, one_pow, one_mul]
    rw [h_scale, ← hu, mul_left_comm, h_chart, hE, hr, H_rescale _ _ _ root_cube,
      mul_left_comm, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero _ root_ne), map_mul,
      Valuation.map_neg, hz, one_mul] at hh
    exact hh
  · have hu : ∀ x : ℝ, (V.valuation) (b^6*x) = (V.valuation) x := by intro x; rw [map_mul, map_pow, hb, one_pow, one_mul]
    rw [T_scale, ← hu, mul_left_comm, T_chart, hE, hr, S_rescale _ _ _ root_cube,
      inv_pow, inv_mul_cancel_left₀ (pow_ne_zero _ root_ne)] at ht
    exact ht

private lemma stays_small {s : ℝ} (hs : (V.valuation) s ≤ 1)
    {x : Vec ℝ} (hx : size V (data x) < 1) : size V (data (x.scale s)) < 1 :=
  (size_data_scale V hs x).trans_lt ((mul_le_of_le_one_left' hs).trans_lt hx)

private lemma normalized {v : Vec ℝ} (hv : size V v = 1)
    (hd : size V (data (v.scale root⁻¹)) < 1) : False := by
  have hd' := stays_small V (val_P V root_cube) hd
  rw [Vec.scale_scale, mul_inv_cancel₀ root_ne, Vec.one_scale] at hd'
  obtain ⟨hx,hy,hz⟩ := unit_coords V hv hd'
  have hx0 : v.x ≠ 0 := (map_ne_zero (V.valuation)).mp (by rw [hx]; exact one_ne_zero)
  let z := v.x⁻¹ * v.z
  let b := (v.x⁻¹ * v.y) / z^3
  have hi : (V.valuation) (v.x⁻¹) = 1 := by rw [map_inv₀, hx, inv_one]
  have hz' : (V.valuation) z = 1 := by unfold z; rw [map_mul, hi, hz, one_mul]
  have hz0 : z ≠ 0 := (map_ne_zero (V.valuation)).mp (by rw [hz']; exact one_ne_zero)
  have hb : (V.valuation) b = 1 := by
    unfold b
    rw [map_div₀, map_pow, map_mul, hi, hy, hz', one_mul, one_pow, div_one]
  have hv' : v.scale v.x⁻¹ = ⟨1,b*z^3,z⟩ := by
    (first | apply Vec.ext | apply Mat.ext <;> apply Vec.ext) <;> simp [b, hx0, hz0]
    rfl
  apply chart_impossible V b z hb hz'
  rw [← hv', Vec.scale_scale, mul_comm, ← Vec.scale_scale]
  exact stays_small V hi.le hd

private lemma control {v : Vec ℝ} (hv : 1 ≤ size V (v.scale root)) :
    size V (v.scale root) ≤ size V (data v) := by
  by_contra! h
  obtain ⟨s, hs⟩ := V.valuation_surjective (size V (v.scale root))⁻¹
  apply normalized V (v := (v.scale root).scale s)
  · rw [size_scale, hs, inv_mul_cancel₀ (zero_lt_one.trans_le hv).ne']
  rw [Vec.scale_scale (r := root⁻¹), Vec.scale_scale, mul_comm root⁻¹, mul_assoc,
    inv_mul_cancel₀ root_ne, mul_one]
  apply (size_data_scale V (hs.le.trans (inv_le_one_of_one_le₀ hv)) _).trans_lt
  rw [hs]
  exact (inv_mul_lt_one₀ (zero_lt_one.trans_le hv)).mpr h

private lemma unit_size (h7 : (V.valuation) 7 = 1) (x : Vec ℝ) :
    size V (x.scale root) = size V x := by
  have h : (V.valuation) root = 1 := by
    apply le_antisymm (val_P V root_cube)
    by_contra! hn
    have h := pow_lt_one₀ zero_le hn (by decide : 3 ≠ 0)
    rw [← map_pow, root_cube, h7] at h
    exact lt_irrefl _ h
  rw [size_scale, h, one_mul]

lemma physical_int (h7 : (V.valuation) 7 = 1) {x : Vec ℝ}
    (hx : size V (data x) ≤ 1) : size V x ≤ 1 := by
  rw [← unit_size V h7]
  by_contra! hn
  exact hn.not_ge ((control V hn.le).trans hx)

lemma physical_small (h7 : (V.valuation) 7 = 1) {x : Vec ℝ}
    (hx : size V (data x) < 1) : size V x < 1 := by
  rw [← unit_size V h7]
  by_contra! hn
  exact hx.not_ge (hn.trans (control V hn))

lemma det_int {a b c : Vec ℝ}
    (ha : size V a ≤ 1) (hb : size V b ≤ 1) (hc : size V c ≤ 1) :
    (V.valuation) (det ⟨a,b,c⟩) ≤ 1 := by
  obtain ⟨a',rfl⟩ := (size_in V).mp ha
  obtain ⟨b',rfl⟩ := (size_in V).mp hb
  obtain ⟨c',rfl⟩ := (size_in V).mp hc
  change (V.valuation) (((⟨a',b',c'⟩ : Mat V).map V.subtype).det) ≤ 1
  rw [← map_det]
  exact V.valuation_le_one _

private lemma det_small_of_residue (A : Mat V)
    (h : (A.map (IsLocalRing.residue V)).det = 0) : (V.valuation) (A.map V.subtype).det < 1 := by
  rwa [← map_det, ← res_zero, map_det]

lemma det_small {a b c : Vec ℝ}
    (ha : size V a < 1) (hb : size V b ≤ 1) (hc : size V c ≤ 1) :
    (V.valuation) (det ⟨a,b,c⟩) < 1 := by
  obtain ⟨a',rfl⟩ := (size_in V).mp ha.le
  obtain ⟨b',rfl⟩ := (size_in V).mp hb
  obtain ⟨c',rfl⟩ := (size_in V).mp hc
  apply det_small_of_residue V ⟨a',b',c'⟩
  rw [det, map_a]
  dsimp only
  rw [(size_res V _).mpr ha, zero_dot]

private lemma at_bad (h7 : (V.valuation) 7 < 1) {x : Vec ℝ} (hx : size V (data x) ≤ 1) :
    ∃ a : Vec V, a.map V.subtype = x.scale root ∧
      data (a.map (IsLocalRing.residue V)) = 0 := by
  have hp : (V.valuation) root < 1 := by
    refine lt_of_le_of_ne (val_P V root_cube) (fun h => ?_)
    rw [← root_cube, map_pow, h, one_pow] at h7
    exact lt_irrefl _ h7
  have hs : size V (x.scale root) ≤ 1 := by
    by_contra! hn
    exact hn.not_ge ((control V hn.le).trans hx)
  obtain ⟨a, ha⟩ := (size_in V).mp hs
  refine ⟨a, ha, (res_data V a).mpr ?_⟩
  rw [ha]
  exact (size_data_scale V hp.le _).trans_lt ((mul_le_of_le_one_right zero_le hx).trans_lt hp)

private lemma det_zero {R : Type} [Field R] (h7 : (7:R) = 0) {a b c : Vec R}
    (ha : data a = 0) (hb : data b = 0) (hc : data c = 0) :
    det ⟨a,b,c⟩ = 0 := by
  simp only [det, Vec.dot, cross, line h7 ha, line h7 hb, line h7 hc]
  ring

lemma det_bad (h7 : (V.valuation) 7 < 1) {a b c : Vec ℝ}
    (ha : size V (data a) ≤ 1) (hb : size V (data b) ≤ 1) (hc : size V (data c) ≤ 1) :
    (V.valuation) (7 * det ⟨a,b,c⟩) < 1 := by
  obtain ⟨a',ea,ha'⟩ := at_bad V h7 ha
  obtain ⟨b',eb,hb'⟩ := at_bad V h7 hb
  obtain ⟨c',ec,hc'⟩ := at_bad V h7 hc
  rw [← root_cube, ← det_scale]
  change (V.valuation) (det ⟨a.scale root, b.scale root, c.scale root⟩) < 1
  rw [← ea, ← eb, ← ec]
  apply det_small_of_residue V ⟨a',b',c'⟩
  refine det_zero ?_ ha' hb' hc'
  have h := (res_zero V 7).mpr (by rwa [map_ofNat])
  rwa [map_ofNat] at h

end OAI.NumberTheory.Beal.Klein.Geo

end
end
end

/- OAI/NumberTheory/Beal/Klein/GeometryValInteger.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Klein.Geo
open scoped Classical

lemma exists_val {p : ℕ} (hp : p.Prime) :
    ∃ V : ValuationSubring ℝ, V.valuation (p:ℝ) < 1 := by
  let R := (⊥ : Subring ℝ)
  have hI : Ideal.span {(p:R)} ≠ ⊤ := by
    intro he
    obtain ⟨a, ha⟩ := isUnit_iff_exists_inv.mp (Ideal.span_singleton_eq_top.mp he)
    obtain ⟨n, hn⟩ := Subring.mem_bot.mp a.2
    have hs : (p:ℝ)*(n:ℝ) = 1 := by
      rw [hn]
      have h := congrArg R.subtype ha
      rw [map_mul, map_natCast, map_one] at h
      exact h
    exact (Nat.prime_iff_prime_int.mp hp).not_isUnit
      (isUnit_iff_exists_inv.mpr ⟨n, by exact_mod_cast hs⟩)
  obtain ⟨V, _, h⟩ := Ideal.image_subset_nonunits_valuationSubring _ hI
  exact ⟨V, V.mem_nonunits_iff.mp (h ⟨(p:R), Ideal.subset_span rfl, map_natCast ..⟩)⟩

variable (V : ValuationSubring ℝ)

lemma unit_of_coprime {p n : ℤ} (hv : (V.valuation) (p:ℝ) < 1) (hc : IsCoprime p n) : (V.valuation) (n:ℝ) = 1 := by
  obtain ⟨a,b,hab⟩ := hc
  refine le_antisymm (valCast V n) ?_
  by_contra! hn
  have ha : (V.valuation) ((a:ℝ)*(p:ℝ)) < 1 := by
    rw [map_mul]
    exact (mul_le_of_le_one_left' (valCast V a)).trans_lt hv
  have hb : (V.valuation) ((b:ℝ)*(n:ℝ)) < 1 := by
    rw [map_mul]
    exact (mul_le_of_le_one_left' (valCast V b)).trans_lt hn
  have h := (V.valuation.map_add ..).trans_lt (max_lt ha hb)
  rw [← Int.cast_mul, ← Int.cast_mul, ← Int.cast_add, hab, Int.cast_one, map_one] at h
  exact lt_irrefl _ h

lemma dvd_of_small {p : ℕ} (hp : p.Prime) (hv : (V.valuation) (p:ℝ) < 1)
    {n : ℤ} (hn : (V.valuation) (n:ℝ) < 1) : (p:ℤ) ∣ n := by
  by_contra h
  exact hn.ne (unit_of_coprime V (by simpa using hv)
    ((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr h))

lemma val_prime {p q : ℕ} (hp : p.Prime) (hv : (V.valuation) (p:ℝ) < 1)
    (hq : q.Prime) (hne : p ≠ q) : (V.valuation) (q:ℝ) = 1 := by
  by_contra h
  have hn : (V.valuation) (q:ℝ) < 1 :=
    lt_of_le_of_ne (by simp) h
  have hd := dvd_of_small V hp hv (n := (q:ℤ)) (by simpa using hn)
  exact hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp (by exact_mod_cast hd))

lemma denom_step {p : ℕ} (hp : p.Prime) {d : ℤ} (h : (p:ℤ)*d ≠ 0) :
    d.natAbs < ((p:ℤ)*d).natAbs := by
  rw [Int.natAbs_mul, Int.natAbs_natCast]
  simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt
    (Int.natAbs_pos.mpr (right_ne_zero_of_mul h))

lemma isZ {x : ℝ}
    (hq : ∃ d : ℤ, d ≠ 0 ∧ IsZ ((d:ℝ) * x))
    (hv : ∀ p : ℕ, p.Prime → ∀ W : ValuationSubring ℝ, W.valuation (p:ℝ) < 1 →
      W.valuation ((p:ℝ) * x) < 1) : IsZ x := by
  obtain ⟨d, ⟨hd, n, hn⟩, hmin⟩ :=
    (measure Int.natAbs).wf.has_min {d | d ≠ 0 ∧ IsZ ((d:ℝ) * x)} hq
  by_cases h1 : d.natAbs = 1
  · rcases Int.natAbs_eq_iff.mp h1 with rfl | rfl
    · exact ⟨n, by simpa using hn⟩
    · exact ⟨-n, by simpa using congrArg Neg.neg hn⟩
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd h1
  obtain ⟨e,rfl⟩ := Int.natCast_dvd.mpr hpd
  obtain ⟨W,hW⟩ := exists_val hp
  obtain ⟨m,rfl⟩ : (p:ℤ) ∣ n := dvd_of_small W hp hW (by
    rw [← hn, Int.cast_mul, Int.cast_natCast, mul_comm (p:ℝ), mul_assoc, map_mul]
    exact (mul_le_of_le_one_left' (valCast W e)).trans_lt (hv p hp W hW))
  rw [Int.cast_mul, Int.cast_mul, Int.cast_natCast, mul_assoc] at hn
  have hp0 : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  exact False.elim (hmin e ⟨right_ne_zero_of_mul hd, m, mul_left_cancel₀ hp0 hn⟩
    (denom_step hp hd))

lemma val_le_of_z {x : ℝ} (hx : IsZ x) : (V.valuation) x ≤ 1 := by
  obtain ⟨n,rfl⟩ := hx
  exact valCast V n

end OAI.NumberTheory.Beal.Klein.Geo

end
end
end

/- OAI/NumberTheory/Beal/Klein/GeometryCanonical.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Klein.Geo
open scoped Classical

open Phys Vec Mat

private lemma z_mul {x y : ℝ} (hx : IsZ x) (hy : IsZ y) : IsZ (x*y) := by
  obtain ⟨n,rfl⟩ := hx
  obtain ⟨m,rfl⟩ := hy
  exact ⟨n*m, (Int.cast_mul ..).symm⟩

private lemma test_val {x : Vec ℝ} (hx : Test x) (V : ValuationSubring ℝ) :
    size V (data x) ≤ 1 :=
  (size_le V).mpr ⟨val_le_of_z V hx.1, val_le_of_z V hx.2.1, val_le_of_z V hx.2.2⟩

private lemma val_delta (V : ValuationSubring ℝ) : V.valuation delta ≤ 1 := by
  by_contra! h
  have h' := one_lt_pow₀ h (by decide : 2 ≠ 0)
  rw [← map_pow, delta_sq] at h'
  exact h'.not_ge (by simp)

private lemma vol108 (A : Mat ℝ) : 108 * A.vol = delta * A.det := by
  rw [← A.vol_mul_delta, ← delta_sq]
  ring

variable {L : Mat ℝ} {x y : Vec ℝ}

lemma gamma_lattice (hL : Ready L) (hx : InL L x) : Gamma L x :=
  ⟨hx.inQ, hL.test _ hx⟩

lemma gamma_cols (hL : Ready L) : L.Cols (Gamma L) :=
  ⟨gamma_lattice hL (InL.a _), gamma_lattice hL (InL.b _), gamma_lattice hL (InL.c _)⟩

lemma gamma_vol (hL : Ready L) {A : Mat ℝ} (h : A.Cols (Gamma L)) :
    IsZ (108 * A.vol) := by
  apply isZ
  · obtain ⟨n,d,hd,e⟩ := InQ.vol (X := A) ⟨h.1.1, h.2.1.1, h.2.2.1⟩ hL.vol
    refine ⟨d, hd, 108*n, ?_⟩
    push_cast
    rw [← e]
    ring
  intro p hp V hV
  rw [vol108, mul_left_comm, map_mul]
  apply (mul_le_of_le_one_left' (val_delta V)).trans_lt
  have ha := test_val h.1.2 V
  have hb := test_val h.2.1.2 V
  have hc := test_val h.2.2.2 V
  by_cases he : p = 7
  · subst p
    norm_num only [Nat.cast_ofNat] at *
    exact det_bad V hV ha hb hc
  · have hv : V.valuation 7 = 1 := by
      simpa only [Nat.cast_ofNat] using val_prime V hp hV (by norm_num) he
    rw [map_mul]
    refine (mul_le_of_le_one_right zero_le ?_).trans_lt hV
    exact
      (det_int V (physical_int V hv ha) (physical_int V hv hb) (physical_int V hv hc))

lemma cramer {A : Mat ℝ} {v : Vec ℝ} {s : ℝ}
    (ha : IsZ (s * vol ⟨v,A.b,A.c⟩))
    (hb : IsZ (s * vol ⟨v,A.c,A.a⟩))
    (hc : IsZ (s * vol ⟨v,A.a,A.b⟩)) :
    InL A (v.scale (s*A.vol)) := by
  obtain ⟨a, ea⟩ := ha
  obtain ⟨b, eb⟩ := hb
  obtain ⟨c, ec⟩ := hc
  refine ⟨⟨a,b,c⟩, ?_⟩
  have he : (⟨a,b,c⟩ : Vec ℤ).cast = (A.adj.mulVec v).scale (s/delta) := by
    simp only [Mat.vol, det] at ea eb ec
    rw [adj, transpose_mulVec]
    (first | apply Vec.ext | apply Mat.ext <;> apply Vec.ext) <;> simp [← ea, ← eb, ← ec, Vec.dot_comm v] <;> ring
  rw [he, mulVec_scale, mulVec_mulVec, mul_adj_self, scale_mulVec, one_mulVec, Vec.scale_scale]
  rw [Mat.vol]
  congr 1
  ring

lemma gamma_coord (hL : Ready L) {A : Mat ℝ} (h : A.Cols (Gamma L)) (hx : Gamma L x) :
    InL A (x.scale (108 * A.vol)) :=
  cramer (gamma_vol hL ⟨hx,h.2.1,h.2.2⟩) (gamma_vol hL ⟨hx,h.2.2,h.1⟩)
    (gamma_vol hL ⟨hx,h.1,h.2.1⟩)

lemma gamma_iff (hL : Ready L) :
    Gamma L x ↔ InL L (x.scale (108:ℝ)) ∧
      ∀ p : ℕ, p.Prime → p ≤ 3 → ∀ V : ValuationSubring ℝ,
        V.valuation (p:ℝ) < 1 → size V x ≤ 1 := by
  constructor
  · intro hx
    constructor
    · simpa only [hL.vol, mul_one] using gamma_coord hL (gamma_cols hL) hx
    intro p hp hs V hv
    exact physical_int V (by
      simpa only [Nat.cast_ofNat] using
        val_prime V hp hv (q := 7) (by norm_num) (by omega)) (test_val hx.2 V)
  rintro ⟨hl, hs⟩
  refine ⟨⟨108, by decide, by simpa only [Int.cast_ofNat] using hl⟩, ?_⟩
  obtain ⟨hk,hh,ht⟩ := hL.test _ hl
  rw [K_scale] at hk
  rw [h_scale] at hh
  rw [T_scale] at ht
  have aux {a : ℝ} {n : ℕ} (ha : IsZ (108^n * a))
      (hval : ∀ V : ValuationSubring ℝ, size V (data x) ≤ 1 → V.valuation a ≤ 1) :
      IsZ a := by
    apply isZ ⟨108^n, pow_ne_zero _ (by decide), by simpa only [Int.cast_pow, Int.cast_ofNat]⟩
    intro p hp V hv
    rw [map_mul]
    refine (mul_le_of_le_one_right zero_le ?_).trans_lt hv
    by_cases hb : p ≤ 3
    · exact hval V (size_data V (hs p hp hb V hv))
    have hv2 := val_prime V hp hv (q := 2) (by norm_num) (by omega)
    have hv3 := val_prime V hp hv (q := 3) (by norm_num) (by omega)
    simp only [Nat.cast_ofNat] at hv2 hv3
    have h108 : V.valuation 108 = 1 := by
      rw [show (108:ℝ)=2^2*3^3 by norm_num, map_mul, map_pow, map_pow, hv2, hv3,
        one_pow, one_pow, one_mul]
    have hv' := val_le_of_z V ha
    rwa [map_mul, map_pow, h108, one_pow, one_mul] at hv'
  exact ⟨aux hk (fun V h => ((size_le V).mp h).1),
    aux hh (fun V h => ((size_le V).mp h).2.1),
    aux ht (fun V h => ((size_le V).mp h).2.2)⟩

lemma gamma_add (hL : Ready L) (hx : Gamma L x) (hy : Gamma L y) : Gamma L (x+y) := by
  obtain ⟨lx,mx⟩ := (gamma_iff hL).mp hx
  obtain ⟨ly,my⟩ := (gamma_iff hL).mp hy
  apply (gamma_iff hL).mpr
  rw [Vec.scale_add]
  exact ⟨lx.add ly, fun p hp hb V hv => size_add V (mx p hp hb V hv) (my p hp hb V hv)⟩

lemma gamma_scale (hL : Ready L) (hx : Gamma L x) (n : ℤ) : Gamma L (x.scale (n:ℝ)) := by
  obtain ⟨lx,mx⟩ := (gamma_iff hL).mp hx
  apply (gamma_iff hL).mpr
  constructor
  · rw [Vec.scale_scale, mul_comm, ← Vec.scale_scale]
    exact lx.scale n
  intro p hp hb V hv
  rw [size_scale]
  exact (mul_le_of_le_one_left zero_le (valCast V n)).trans (mx p hp hb V hv)

lemma gamma_comb (hL : Ready L) {A : Mat ℝ} (h : A.Cols (Gamma L)) (v : Vec ℤ) :
    Gamma L (A.mulVec v.cast) :=
  gamma_add hL
    (gamma_add hL (gamma_scale hL h.1 v.x) (gamma_scale hL h.2.1 v.y))
    (gamma_scale hL h.2.2 v.z)

lemma good {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hp7 : p ≠ 7)
    (hL : Ready L) (hq : InQ L x)
    (ht : IsZ (K x / p) ∧ IsZ (h x / p) ∧ IsZ (T x / p)) :
    Test (x.scale (p:ℝ)⁻¹) := by
  have hp0 : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hx : Gamma L x := by
    have aux {a : ℝ} (ha : IsZ (a/p)) : IsZ a := by
      rw [← div_mul_cancel₀ a hp0]
      exact z_mul ha ⟨(p:ℤ), by simp⟩
    exact ⟨hq, aux ht.1, aux ht.2.1, aux ht.2.2⟩
  suffices Gamma L (x.scale (p:ℝ)⁻¹) from this.2
  apply (gamma_iff hL).mpr
  constructor
  swap
  · intro q hq' hb V hv
    rw [size_scale, map_inv₀, val_prime V hq' hv hp (by omega), inv_one, one_mul]
    exact ((gamma_iff hL).mp hx).2 q hq' hb V hv
  obtain ⟨V, hv⟩ := exists_val hp
  have hv7 : V.valuation 7 = 1 := by
    simpa only [Nat.cast_ofNat] using val_prime V hp hv (by norm_num) hp7
  have hxs : size V x < 1 := by
    apply physical_small V hv7
    have aux {a : ℝ} (ha : IsZ (a/p)) : V.valuation a < 1 := by
      rw [← div_mul_cancel₀ a hp0, map_mul]
      exact (mul_le_of_le_one_left' (val_le_of_z V ha)).trans_lt hv
    exact (size_lt V).mpr ⟨aux ht.1, aux ht.2.1, aux ht.2.2⟩

  have vz {b c} (hb : Gamma L b) (hc : Gamma L c) :
      IsZ ((108 * (p:ℝ)⁻¹) * vol ⟨x,b,c⟩) := by
    obtain ⟨n,hn⟩ := gamma_vol hL (A := ⟨x,b,c⟩) ⟨hx,hb,hc⟩
    obtain ⟨m,rfl⟩ := dvd_of_small V hp hv (n := n) (by
      rw [← hn, vol108, map_mul]
      exact (mul_le_of_le_one_left' (val_delta V)).trans_lt (det_small V hxs
        (physical_int V hv7 (test_val hb.2 V)) (physical_int V hv7 (test_val hc.2 V))))
    refine ⟨m, ?_⟩
    rw [mul_comm 108, mul_assoc, hn, Int.cast_mul, Int.cast_natCast, inv_mul_cancel_left₀ hp0]
  obtain ⟨ha,hb,hc⟩ := gamma_cols hL
  have h := cramer (A := L) (vz hb hc) (vz hc ha) (vz ha hb)
  rw [hL.vol, mul_one] at h
  rwa [Vec.scale_scale]

end OAI.NumberTheory.Beal.Klein.Geo

end
end
end

/- OAI/NumberTheory/Beal/Klein/GeometrySaturation.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Klein.Geo
open scoped Classical

open Vec Mat
variable {L X : Mat ℝ} {p : ℕ}

private lemma residue_decomp (hp : 0 < p) (v : ℤ) :
    ∃ (r : ℕ) (q : ℤ), r < p ∧ (v:ℝ) = r + (p:ℝ) * q := by
  let r := (v % (p:ℤ)).toNat
  have hp' : 0 < (p:ℤ) := by exact_mod_cast hp
  have hr : (r:ℤ) = v % (p:ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hp'.ne')
  refine ⟨r, v / (p:ℤ), ?_, ?_⟩
  · have h : (r:ℤ) < p := by rw [hr]; exact Int.emod_lt_of_pos _ hp'
    exact_mod_cast h
  · have h : v = r + (p:ℤ) * (v / (p:ℤ)) := by rw [hr, Int.emod_add_mul_ediv]
    exact_mod_cast h

private lemma gamma_neg (hL : Ready L) {x} (hx : Gamma L x) : Gamma L (-x) := by
  simpa only [Int.cast_neg, Int.cast_one, neg_scale, Vec.one_scale] using gamma_scale hL hx (-1)

lemma saturate (hL : Ready L) (hX : X.Cols (Gamma L)) (hp : 0 < p)
    (hb : Blocked X p) {x} (hx : Gamma L x)
    (h : InL X (x.scale (p:ℝ))) : InL X x := by
  have hp' : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  obtain ⟨v, hv⟩ := h
  obtain ⟨a,f,ha,ea⟩ := residue_decomp hp v.x
  obtain ⟨b,g,hhb,eb⟩ := residue_decomp hp v.y
  obtain ⟨c,k,hc,ec⟩ := residue_decomp hp v.z
  let w : Vec ℤ := ⟨f,g,k⟩
  have e : v.cast = (⟨a,b,c⟩ : Vec ℝ) + w.cast.scale (p:ℝ) := Vec.ext ea eb ec
  rw [e, mulVec_add, mulVec_scale] at hv
  have eq : (X.mulVec ⟨a,b,c⟩).scale (p:ℝ)⁻¹ + X.mulVec w.cast = x := by
    have h' := congrArg (Vec.scale (p:ℝ)⁻¹) hv
    simpa only [Vec.scale_add, Vec.scale_scale, inv_mul_cancel₀ hp', Vec.one_scale] using h'
  obtain ⟨rfl,rfl,rfl⟩ := hb a b c ha hhb hc (by
    rw [eq_sub_iff_add_eq.mpr eq, sub_eq_add_neg]
    exact (gamma_add hL hx (gamma_neg hL (gamma_comb hL hX w))).2)
  simp only [Nat.cast_zero] at eq
  change (X.mulVec 0).scale _ + _ = x at eq
  exact ⟨w, by simpa using eq⟩

private def Covers (L X : Mat ℝ) (m : ℤ) : Prop :=
  ∀ x, Gamma L x → InL X (x.scale (m:ℝ))

private lemma covers_basic (hL : Ready L) (hX : X.Cols (Gamma L)) {d n : ℤ}
    (h : X.vol * d = n) : Covers L X (108*n) := by
  intro x hx
  have hx' := gamma_coord hL hX (gamma_scale hL hx d)
  rwa [Int.cast_mul, Int.cast_ofNat, ← h, ← mul_assoc, ← Vec.scale_scale]

private lemma peel (hL : Ready L) (hX : X.Cols (Gamma L)) (hp : 0 < p)
    (hb : Blocked X p) {m : ℤ}
    (h : Covers L X ((p:ℤ)*m)) : Covers L X m := by
  intro x hx
  apply saturate hL hX hp hb (gamma_scale hL hx m)
  rw [Vec.scale_scale, ← Int.cast_natCast (R := ℝ) p, ← Int.cast_mul]
  exact h x hx

private lemma basis (hL : Ready L) {m d n : ℤ} (h : Covers L X m)
    (hv : X.vol * d = n) :
    ∃ U : Mat ℤ, X * U.cast = L.scale (m:ℝ) ∧ n * U.det = m^3 * d := by
  obtain ⟨ga,gb,gc⟩ := gamma_cols hL
  obtain ⟨a,ea⟩ := h _ ga
  obtain ⟨b,eb⟩ := h _ gb
  obtain ⟨c,ec⟩ := h _ gc
  let U : Mat ℤ := ⟨a,b,c⟩
  have e : X * U.cast = L.scale (m:ℝ) := Mat.ext ea eb ec
  refine ⟨U,e,?_⟩
  have e' : (n:ℝ) * U.det = (m:ℝ)^3 * d := by
    rw [← hv, mul_right_comm, ← vol_mul_int, e, vol_scale, hL.vol, mul_one]
  exact_mod_cast e'

lemma obstruction {n d : ℤ}
    (hL : Ready L) (hX : X.Cols (Gamma L))
    (hp : p.Prime) (hb : Blocked X p)
    (hv : X.vol * d = n) (hn : n ≠ 0) (hpn : (p:ℤ) ∣ n) (hpd : ¬(p:ℤ) ∣ d) :
    False := by
  obtain ⟨m, ⟨hm,hc⟩, hmin⟩ :=
    (measure Int.natAbs).wf.has_min {m | m ≠ 0 ∧ Covers L X m}
      ⟨_, mul_ne_zero (by decide) hn, covers_basic hL hX hv⟩
  obtain ⟨U, _, hdet⟩ := basis hL hc hv
  have hdvd : (p:ℤ) ∣ m^3 * d := by rw [← hdet]; exact dvd_mul_of_dvd_left hpn _
  have hp' := Nat.prime_iff_prime_int.mp hp
  obtain ⟨k,rfl⟩ := hp'.dvd_of_dvd_pow ((hp'.dvd_or_dvd hdvd).resolve_right hpd)
  exact hmin k ⟨right_ne_zero_of_mul hm, peel hL hX hp.pos hb hc⟩ (denom_step hp hm)

private lemma content_dvd_det (U : Mat ℤ) : (U.a.content : ℤ) ∣ U.det := by
  have h : (U.a.content : ℤ) ∣ U.a.x.gcd U.a.y := by
    exact_mod_cast (Nat.gcd_dvd_left (U.a.x.gcd U.a.y) U.a.z.natAbs)
  have hz : (U.a.content : ℤ) ∣ U.a.z :=
    Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
  exact dvd_add (dvd_add
    (dvd_mul_of_dvd_left (h.trans (Int.gcd_dvd_left ..)) _)
    (dvd_mul_of_dvd_left (h.trans (Int.gcd_dvd_right ..)) _))
    (dvd_mul_of_dvd_left hz _)

lemma coords {d : ℤ}
    (hL : Ready L) (hX : X.Cols (Gamma L))
    (hv : X.vol * d = 1) (b2 : Blocked X 2) (b3 : Blocked X 3) :
    ∃ u : Vec ℤ, X.mulVec u.cast = L.a ∧ (u.content : ℤ) ∣ d := by
  have hv' : X.vol * d = ((1:ℤ):ℝ) := by simpa using hv
  have hc : Covers L X 1 := by
    iterate 2 apply peel hL hX (by decide) b2
    iterate 3 apply peel hL hX (by decide) b3
    exact covers_basic hL hX hv'
  obtain ⟨U, e, ed⟩ := basis hL hc hv'
  simp only [Int.cast_one, Mat.one_scale] at e
  rw [one_mul, one_pow, one_mul] at ed
  exact ⟨U.a, congrArg Mat.a e, ed ▸ content_dvd_det U⟩

end OAI.NumberTheory.Beal.Klein.Geo

end
end
end

/- OAI/NumberTheory/Beal/Klein/Geometry.lean -/
section
namespace OAI.NumberTheory.Beal.Klein

theorem geometryTheory [PhysicalTheory] : GeometryTheory where
  lift := Geo.lift
  short L h := by
    obtain ⟨U, hU, h1, h2⟩ := hermite L (by rw [Mat.det_of_vol h, delta_sq])
    exact ⟨U, hU, h1, fun hx => h2 (hx.trans (PhysicalTheory.upper _).1)⟩
  good := Geo.good
  obstruction := Geo.obstruction
  coords := Geo.coords

end OAI.NumberTheory.Beal.Klein

end
