import Conjectures.Erdos.Oai14Beal.KleinMainModel
import Conjectures.Erdos.Oai14Beal.KleinPairAX
import Conjectures.Erdos.Oai14Beal.KleinPairAY
import Conjectures.Erdos.Oai14Beal.KleinPairAZ
import Conjectures.Erdos.Oai14Beal.KleinPairBX
import Conjectures.Erdos.Oai14Beal.KleinPairBY
import Conjectures.Erdos.Oai14Beal.KleinPairBZ
import Conjectures.Erdos.Oai14Beal.KleinPairCX
import Conjectures.Erdos.Oai14Beal.KleinPairCY
import Conjectures.Erdos.Oai14Beal.KleinPairCZ
import Conjectures.Erdos.Oai14Beal.KleinSideModel
import Conjectures.Erdos.Oai14Beal.KleinExpressions
import Conjectures.Erdos.Oai14Beal.EdwardsPart01
import Conjectures.Erdos.Oai14Beal.KleinCertificate
import Conjectures.Erdos.Oai14Beal.KleinInitialRun
import Conjectures.Erdos.Oai14Beal.KleinParams
import Conjectures.Erdos.Oai14Beal.KleinPart01
import Conjectures.Erdos.Oai14Beal.KleinPart02
import Conjectures.Erdos.Oai14Beal.KleinSieve
import Conjectures.Erdos.Oai14Beal.KleinVerify
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics and check certificates.
-/

/- OAI/NumberTheory/Beal/Klein/HeightExclusion.lean -/
section
namespace OAI.NumberTheory.Beal.Klein

def HeightExclusion : Prop :=
  ∀ u v z : ℤ, u ^ 4 + v ^ 3 = z ^ 7 → u ≠ 0 → v ≠ 0 → z ≠ 0 →
  Int.gcd u v = 1 → (u ^ 4).natAbs ≤ 2 ^ 240 →
  (v ^ 3).natAbs ≤ 2 ^ 240 → (z ^ 7).natAbs ≤ 2 ^ 240 → False

end OAI.NumberTheory.Beal.Klein

end

/- OAI/NumberTheory/Beal/Klein/Map.lean -/
section
section

namespace OAI.NumberTheory.Beal.Klein

variable {R S : Type}

lemma Mat.map_transpose (f : R → S) (x : Mat R) : x.transpose.map f = (x.map f).transpose := rfl

variable [Zero R] [One R] [Add R] [Neg R] [Sub R] [Mul R] [Pow R ℕ] [NatCast R]
variable [Zero S] [One S] [Add S] [Neg S] [Sub S] [Mul S] [Pow S ℕ] [NatCast S]

structure IsMap (f : R → S) : Prop where
  zero : f 0 = 0
  one : f 1 = 1
  add (x y : R) : f (x+y) = f x + f y
  mul (x y : R) : f (x*y) = f x * f y
  neg (x : R) : f (-x) = -f x
  sub (x y : R) : f (x-y) = f x - f y
  pow (x : R) (k : ℕ) : f (x^k) = f x ^ k
  natCast (k : ℕ) : f k = k

namespace IsMap

lemma diff : IsMap Diff.val :=
  ⟨Diff.val_zero, Diff.val_one, Diff.val_add, Diff.val_mul, Diff.val_neg, Diff.val_sub,
   Diff.val_pow, Diff.val_natCast⟩

lemma intCast (A : Type) [CommRing A] : IsMap (Int.cast : ℤ → A) := by
  constructor <;> simp

variable {f : R → S} (H : IsMap f)
include H

lemma ofNat (n : ℕ) [n.AtLeastTwo] : f ofNat(n) = ofNat(n) := H.natCast n

lemma vec_add (x y : Vec R) : (x + y).map f = x.map f + y.map f :=
  Vec.ext (H.add _ _) (H.add _ _) (H.add _ _)

lemma vec_scale (a : R) (x : Vec R) : (x.scale a).map f = (x.map f).scale (f a) :=
  Vec.ext (H.mul _ _) (H.mul _ _) (H.mul _ _)

lemma dot (x y : Vec R) : f (x.dot y) = (x.map f).dot (y.map f) := by
  simp only [Vec.dot, Vec.map, H.add, H.mul]

lemma cross (x y : Vec R) : (x.cross y).map f = (x.map f).cross (y.map f) := by
  simp only [Vec.cross, Vec.map, H.sub, H.mul]

lemma mat_add (x y : Mat R) : (x+y).map f = x.map f + y.map f :=
  Mat.ext (H.vec_add _ _) (H.vec_add _ _) (H.vec_add _ _)

lemma mat_scale (a : R) (x : Mat R) : (x.scale a).map f = (x.map f).scale (f a) :=
  Mat.ext (H.vec_scale _ _) (H.vec_scale _ _) (H.vec_scale _ _)

lemma det (x : Mat R) : f x.det = (x.map f).det := by
  simp only [Mat.det,H.dot,H.cross,Mat.map]

lemma mat_dot (x y : Mat R) : f (x.dot y) = (x.map f).dot (y.map f) := by
  simp only [Mat.dot,H.add,H.dot,Mat.map]

lemma adj (x : Mat R) : x.adj.map f = (x.map f).adj := by
  rw [Mat.adj, Mat.map_transpose, Mat.adj]
  exact congrArg Mat.transpose (Mat.ext (H.cross _ _) (H.cross _ _) (H.cross _ _))

lemma mulVec (x : Mat R) (v : Vec R) : (x.mulVec v).map f = (x.map f).mulVec (v.map f) := by
  rw [Mat.mulVec,H.vec_add,H.vec_add,H.vec_scale,H.vec_scale,H.vec_scale]; rfl

lemma form_scale (a : R) (A : Form R) : (A.scale a).map f = (A.map f).scale (f a) := by
  apply Form.ext <;> exact H.mul _ _

lemma q (A : Form R) (v : Vec R) : f (A.q v) = (A.map f).q (v.map f) := by
  simp only [Form.q, Form.map, Vec.map, H.add, H.mul, H.ofNat]

lemma partials (A : Form R) (v : Vec R) :
    (A.partials v).map (Mat.map f) = (A.map f).partials (v.map f) := by
  simp only [Form.partials, Form.map, Vec.map, Mat.map, Mat.ofSymm, Vec.dot, H.add, H.mul, H.ofNat]

lemma pair (A : Form R) (v w : Vec R) :
    (A.pair v w).map f = (A.map f).pair (v.map f) (w.map f) := by
  simp only [Form.pair, H.mat_add, H.mat_scale, ← H.partials]
  rfl

lemma M (A : Form R) (v : Vec R) : (A.M v).map f = (A.map f).M (v.map f) :=
  H.pair A v v

lemma eval (A : Form R) (u v w x : Vec R) :
    f (A.eval u v w x) = (A.map f).eval (u.map f) (v.map f) (w.map f) (x.map f) := by
  rw [Form.eval, H.dot, H.mulVec, H.pair, Form.eval]

lemma pull (A : Form R) (m : Mat R) :
    (A.pull m).map f = (A.map f).pull (m.map f) := by
  apply Form.ext <;> first | exact H.eval _ _ _ _ _ | exact H.q _ _

lemma h (A : Form R) (v : Vec R) : f (A.h v) = (A.map f).h (v.map f) := by
  rw [Form.h, H.neg, H.det, H.M, Form.h]

lemma g3 (A : Form R) (v : Vec R) :
    (A.g3 v).map f = (A.map f).g3 (v.map f) := by
  simp only [Form.g3, ← H.partials]
  simp only [Vec.map]
  simp only [H.neg, H.mat_dot, Mat.map_transpose, H.adj, H.M]
  rfl

lemma t9 (A : Form R) (v : Vec R) : f (A.t9 v) = (A.map f).t9 (v.map f) := by
  simp only [Form.t9, H.dot, H.mulVec, H.g3, H.adj, H.M]

lemma m (d : InvData R) : f d.m = (d.map f).m := by
  simp only [InvData.m, InvData.map, H.add, H.mul, H.pow, H.ofNat]

lemma n (d : InvData R) : f d.n = (d.map f).n := by
  simp only [InvData.n, InvData.map, H.neg, H.add, H.mul, H.pow, H.ofNat]

lemma rhs (q h t : R) : f (InvData.rhs q h t) = InvData.rhs (f q) (f h) (f t) := by
  simp only [InvData.rhs, H.add, H.sub, H.mul, H.pow, H.ofNat]

open InvData

lemma mainForm (d : InvData R) (r s : R) :
    (d.mainForm r s).map f = (d.map f).mainForm (f r) (f s) := by
  simp only [InvData.mainForm, Form.map, InvData.map,
    f0000, f0001, f0003, f0011, f0013, f0022, f0023, f0033, f0111, f0112, f0113,
    f0122, f0123, f0133, f0222, f0223, f0233, f0333, f1111, f1112, f1113, f1122,
    f1123, f1133, f1222, f1223, f1233, f1333, f2222, f2223, f2233, f2333, f3333,
    H.add, H.mul, H.neg, H.sub, H.pow, H.ofNat]

lemma sideForm (d : InvData R) : d.sideForm.map f = (d.map f).sideForm := by
  simp only [InvData.sideForm, Form.map, InvData.map,
    f0000, f0003, f0022, f0023, f0033, f0222, f0223, f0233, f0333, f2222, f2223,
    f2233, f2333, f3333,
    H.zero, H.add, H.mul, H.neg, H.sub, H.pow, H.ofNat]

end IsMap

end OAI.NumberTheory.Beal.Klein

end
end

/- OAI/NumberTheory/Beal/Klein/LatticeConditions.lean -/
section
section

namespace OAI.NumberTheory.Beal.Klein.Initial

def g (A : Form ℤ) (v : Vec ℤ) : Vec ℤ :=
  (A.g3 v).map (· / 3)

def t (A : Form ℤ) (v : Vec ℤ) : ℤ :=
  (g A v).dot ((A.M v).adj.mulVec (g A v))

def Integral (A : Form ℤ) : Prop :=
  ∀ v, A.g3 v = (g A v).scale 3

def row (A : Form ℤ) (v : Vec ℤ) (j : ℤ) : InvData ℤ :=
  ⟨A.q v, A.h v, t A v, j⟩

def Primitive (v : Vec ℤ) : Prop :=
  ∃ w, v.dot w = 1

structure Legal (A : Form ℤ) : Prop where
  integral : Integral A
  ok (v : Vec ℤ) (hv : Primitive v) : allowed (A.q v) (A.h v) (t A v)
  incompatible {v w : Vec ℤ} {i j : ℤ}
      (indep : Primitive (v.cross w))
      (hv : row A v i ∈ exceptions)
      (hw : row A w j ∈ exceptions) :
    False

def initial (s : Solution) : InvData ℤ :=
  ⟨0, s.z, s.v, s.u^2⟩

def LocalGoal : Prop :=
  ∀ s : Solution, ∃ a b : ℤ, a * s.z^3 + b * s.u^2 = 1 ∧
    Legal ((initial s).mainForm a b)

end OAI.NumberTheory.Beal.Klein.Initial

end
end

/- OAI/NumberTheory/Beal/Klein/InitialLocal.lean -/
section
noncomputable section

namespace OAI.NumberTheory.Beal.Klein.Initial

section Loops
variable {α : Type}

lemma every_spec (xs : List α) (f : α → Bool) :
    every xs f = true ↔ ∀ x ∈ xs, f x = true := by
  induction xs with
  | nil => simp [every]
  | cons x xs ih => change (f x && every xs f) = _ ↔ _; simp [ih]

lemma keep_filter (xs : List α) (f : α → Bool) : keep xs f = xs.filter f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (bif f x then x :: keep xs f else keep xs f) = _
    rw [ih, List.filter_cons]
    cases f x <;> simp

lemma bits_mem {n k : ℕ} {xs : List (InvData ℤ)} {d} (mem : d ∈ xs) :
    maskTest n k (bits n k xs) d.q d.h d.t = true := by
  change (bits n k xs).testBit (index n k d.q d.h d.t) = true
  induction xs with
  | nil => simp at mem
  | cons x xs ih =>
    change (_ ||| bits n k xs).testBit _ = true
    rw [Nat.testBit_or, Bool.or_eq_true]
    rcases List.mem_cons.mp mem with rfl | tl
    · left; simp [Nat.testBit_shiftLeft]
    · right; exact ih tl

end Loops

section
variable {n m : ℕ}

def ρ (a : R n) : ZMod n := a.val

lemma map_raw (hn : 0 < n) : IsMap (@ρ n) := by
  have add (a b : R n) : ρ (a + b) = ρ a + ρ b := Nat.cast_add a.val b.val
  have neg (a : R n) : ρ (-a) = -ρ a := by
    change (↑((n - 1) * a.val) : ZMod n) = -↑a.val
    rw [Nat.cast_mul, Nat.cast_sub hn, ZMod.natCast_self]
    simp
  refine ⟨Nat.cast_zero, Nat.cast_one, add, fun a b => Nat.cast_mul _ _, neg,
    ?_, fun a e => Nat.cast_pow _ _, fun _ => rfl⟩
  intro a b
  change ρ (a + -b) = _
  rw [add, neg, sub_eq_add_neg]

lemma ρ_norm (a : R n) : ρ a.norm = ρ a := ZMod.natCast_mod a.val _

lemma res_int (hm : 0 < m) {a : R n} {x : ℤ}
    (h : (a.val : ZMod m) = x) :
    a.res m = residue m x := by
  have : NeZero m := ⟨hm.ne'⟩
  rw [R.res, ← ZMod.val_natCast, h, residue, ← ZMod.val_intCast, Int.toNat_natCast]

lemma zero_iff (a : R n) : a.zeroMod m = true ↔ (a.val : ZMod m) = 0 := by
  rw [R.zeroMod, R.res, beq_iff_eq, ← ZMod.val_natCast, ZMod.val_eq_zero]

lemma zero_iff_ρ (a : R n) : a.zeroMod n = true ↔ ρ a = 0 := zero_iff a

lemma zero_imp (dm : m ∣ n) {a : R n} {x : ℤ} (h : ρ a = x) (hz : a.zeroMod m = true) :
    (x : ZMod m) = 0 := by
  rw [← ZMod.cast_intCast dm, ← h, ρ, ZMod.cast_natCast dm]
  exact (zero_iff a).mp hz

lemma Primitive.not_zero {v : Vec ℤ} (hp : Primitive v) (hm : 1 < m) (dm : m ∣ n)
    {a : Vec (R n)} (h : a.map ρ = v.map (↑)) :
    ¬ zeroVec m a = true := by
  intro hz
  simp only [zeroVec, Bool.and_eq_true] at hz
  have zero : v.map (↑) = (0 : Vec (ZMod m)) := Vec.ext
    (zero_imp dm (congrArg Vec.x h) hz.1.1)
    (zero_imp dm (congrArg Vec.y h) hz.1.2)
    (zero_imp dm (congrArg Vec.z h) hz.2)
  have : Fact (1 < m) := ⟨hm⟩
  obtain ⟨w,hw⟩ := hp
  apply one_ne_zero (α := ZMod m)
  rw [← Int.cast_one, ← hw, (IsMap.intCast _).dot, zero, Vec.zero_dot]

lemma eq_vec (hn : 0 < n) {a b : Vec (R n)} (hz : zeroVec n (a-b) = true) :
    a.map ρ = b.map ρ := by
  simp only [zeroVec, Bool.and_eq_true, Vec.sub_x, Vec.sub_y, Vec.sub_z, zero_iff_ρ,
    (map_raw hn).sub, sub_eq_zero] at hz
  exact Vec.ext hz.1.1 hz.1.2 hz.2

def rep (k : ℕ) (x : ℤ) : R k := ⟨(x : ZMod k).val⟩

def reps (k : ℕ) (v : Vec ℤ) : Vec (R k) := v.map (rep k)

lemma rep_lt (hn : 0 < n) (x : ℤ) : (rep n x).val < n := by
  have : NeZero n := ⟨hn.ne'⟩
  exact ZMod.val_lt (x : ZMod n)

lemma ρ_rep (hn : 0 < n) (x : ℤ) : ρ (rep n x) = x := by
  have : NeZero n := ⟨hn.ne'⟩
  exact ZMod.natCast_zmod_val (x : ZMod n)

lemma reps_mem (hn : 0 < n) (v : Vec ℤ) : reps n v ∈ vectors n := by
  simp only [vectors, List.mem_flatMap, List.mem_map, List.mem_range]
  exact ⟨_, rep_lt hn v.x, _, rep_lt hn v.y, _, rep_lt hn v.z, rfl⟩

lemma reps_map (hn : 0 < n) (v : Vec ℤ) : (reps n v).map ρ = v.map (↑) :=
  Vec.ext (ρ_rep hn _) (ρ_rep hn _) (ρ_rep hn _)

end

variable {C : Config} {A : Form ℤ}

structure Valid (C : Config) : Prop where
  hn : 0 < C.n
  hp : 1 < C.p
  dp : C.p ∣ C.n
  hk : 0 < C.k
  cancel (x : ℤ) : (C.n:ℤ) ∣ 3*x → (C.k:ℤ) ∣ x

lemma Valid.third_res (h : Valid C) {a : R C.n} {x : ℤ}
    (he : 3 * ρ a = 3 * (x:ZMod C.n)) :
    a.res C.k = residue C.k x := by
  apply res_int h.hk
  rw [← Int.cast_natCast a.val, ZMod.intCast_eq_intCast_iff_dvd_sub]
  apply h.cancel
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [mul_sub, sub_eq_zero]
  exact he.symm

structure Scanned (C : Config) (A : Form ℤ) extends Valid C where
  B : Form (R C.n)
  reduction : B.map ρ = A.map (↑)
  scan : C.scan B = true

namespace Scanned
variable (h : Scanned C A)

lemma each (v : Vec ℤ) :
    (A.g3 v).map (↑) = ((ghat h.B (reps C.n v)).map ρ).scale 3 ∧
    (Primitive v → C.mask.testBit (C.idx h.B (reps C.n v)) = true) := by
  have chk := h.scan
  rw [Config.scan, Config.survey, Bool.and_eq_true, every_spec] at chk
  have good := chk.1 _ (reps_mem h.hn v)
  simp only [Config.flags, Bool.and_eq_true, Bool.or_eq_true] at good
  constructor
  · have map := map_raw h.hn
    have eq := eq_vec h.hn good.1
    rw [map.g3, reps_map h.hn, h.reduction, ← (IsMap.intCast _).g3, map.vec_scale,
      map.ofNat] at eq
    exact eq
  · intro prim
    exact good.2.resolve_left (prim.not_zero h.hp h.dp (reps_map h.hn v))

include h in
lemma integral (d : 3 ∣ C.n) : Integral A := by
  intro v
  have aux (x : ℤ) (y : ZMod C.n) (he : (x : ZMod C.n) = 3*y) : x = 3 * (x/3) := by
    symm
    apply Int.mul_ediv_cancel'
    have z : (3:ZMod 3) = 0 := by decide
    have q := congrArg (ZMod.castHom d (ZMod 3)) he
    rw [map_intCast, map_mul, map_ofNat, z, zero_mul, ZMod.intCast_zmod_eq_zero_iff_dvd] at q
    exact q
  have e := (h.each v).1
  exact Vec.ext (aux _ _ (congrArg Vec.x e))
    (aux _ _ (congrArg Vec.y e))
    (aux _ _ (congrArg Vec.z e))

lemma three_bilinear (M : Mat (ZMod C.n)) (x y : Vec (ZMod C.n))
    (he : x.scale 3 = y.scale 3) :
    3 * x.dot (M.mulVec x) = 3 * y.dot (M.mulVec y) := by
  rw [← Vec.scale_dot, he, Vec.scale_dot, ← Vec.dot_scale, ← Mat.mulVec_scale,
    he, Mat.mulVec_scale, Vec.dot_scale]

lemma idx_eq (int : Integral A) (v : Vec ℤ) :
    C.idx h.B (reps C.n v) = index C.n C.k (A.q v) (A.h v) (t A v) := by
  have m := map_raw h.hn
  have i := IsMap.intCast (ZMod C.n)
  have qeq : ρ (h.B.q (reps C.n v)) = A.q v := by
    rw [m.q, h.reduction, reps_map h.hn, i.q]
  have heq : ρ (h.B.h (reps C.n v)) = A.h v := by
    rw [m.h, h.reduction, reps_map h.hn, i.h]
  have teq : 3 * ρ (that h.B (reps C.n v)) = 3 * ↑(t A v) := by
    rw [that, m.dot, m.mulVec, m.adj, m.M, h.reduction, reps_map h.hn,
      t, i.dot, i.mulVec, i.adj, i.M]
    apply three_bilinear
    rw [← (h.each v).1, int v, i.vec_scale, i.ofNat]
  rw [Config.idx, index, res_int h.hn qeq, res_int h.hn heq, h.third_res teq]

include h

lemma ok (int : Integral A) (v : Vec ℤ) (prim : Primitive v) :
    maskTest C.n C.k C.mask (A.q v) (A.h v) (t A v) = true := by
  have m := (h.each v).2 prim
  rw [h.idx_eq int] at m
  exact m

lemma obstruction (int : Integral A) {v w : Vec ℤ} (prim : Primitive (v.cross w))
    (l : maskTest C.n C.k C.left (A.q v) (A.h v) (t A v) = true)
    (r : maskTest C.n C.k C.right (A.q w) (A.h w) (t A w) = true) :
    False := by
  have map : ((reps C.n v).cross (reps C.n w)).map ρ = (v.cross w).map (↑) := by
    rw [(map_raw h.hn).cross, reps_map h.hn, reps_map h.hn, (IsMap.intCast _).cross]
  apply prim.not_zero h.hp h.dp map
  have chk := h.scan
  simp only [Config.scan, Config.survey, Bool.and_eq_true, every_spec, keep_filter,
    List.mem_filter, Config.flags] at chk
  refine chk.2 _ ⟨reps_mem h.hn v, ?_⟩ _ ⟨reps_mem h.hn w, ?_⟩
  · rw [h.idx_eq int]; exact l
  · rw [h.idx_eq int]; exact r

end Scanned

lemma swap {v w : Vec ℤ} (p : Primitive (v.cross w)) : Primitive (w.cross v) := by
  obtain ⟨u,hu⟩ := p
  exact ⟨-u, by rw [← Vec.cross_anticomm v, Vec.neg_dot, Vec.dot_neg, hu, neg_neg]⟩

lemma legal (h4 : Scanned c4 A) (h5 : Scanned c5 A) (h9 : Scanned c9 A) : Legal A := by
  have int := h9.integral (by decide)
  refine ⟨int, fun v p => ⟨h4.ok int v p, h5.ok int v p, h9.ok int v p⟩, ?_⟩

  have ne {v w : Vec ℤ} {i j : ℤ} (p : Primitive (v.cross w))
      (hv : row A v i ∈ exceptions) (hw : row A w j ∈ exceptions) :
      (row A v i).q ≠ 3 := by
    intro q3
    refine h5.obstruction int p ?_ ?_ <;> simp only [c5]
    · exact bits_mem (d := row A v i) (List.mem_filter.mpr ⟨hv, beq_iff_eq.mpr q3⟩)
    · exact bits_mem (d := row A w j) hw

  intro v w i j p hv hw
  refine h9.obstruction int p ?_ ?_ <;> simp only [c9]
  · exact bits_mem (d := row A v i) (List.mem_filter.mpr ⟨hv, bne_iff_ne.mpr (ne p hv hw)⟩)
  · exact bits_mem (d := row A w j) (List.mem_filter.mpr ⟨hw, bne_iff_ne.mpr (ne (swap p) hw hv)⟩)

def label (s : Solution) : Vec ℤ := ⟨s.z, s.v, s.u^2⟩

lemma cop (s : Solution) : IsCoprime (s.u^2) s.v :=
  (Int.isCoprime_iff_gcd_eq_one.mpr s.gcd).pow_left

lemma bezout (s : Solution) : IsCoprime (s.z^3) (s.u^2) := by
  have h : IsCoprime (s.z^7) (s.u^2) := by
    rw [← s.eqn, show s.u^4 = s.u^2 * s.u^2 from pow_add s.u 2 2]
    exact (cop s).symm.pow_left.mul_add_left_left _
  exact h.of_isCoprime_of_dvd_left (pow_dvd_pow _ (by decide))

lemma relevant (h : Valid C) (s : Solution) :
    C.relevant (reps C.n (label s)) = true := by
  have m := map_raw h.hn
  simp only [Config.relevant, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true,
    reps, label, Vec.map]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [zero_iff_ρ, m.sub, m.add, m.pow, m.pow, m.pow, ρ_rep h.hn, ρ_rep h.hn, ρ_rep h.hn,
      sub_eq_zero, ← Int.cast_pow, ← Int.cast_pow, ← Int.cast_add, ← Int.cast_pow,
      ← pow_mul, s.eqn]
  · rw [← Bool.not_eq_true]
    intro hz
    obtain ⟨hu, hv⟩ := Bool.and_eq_true _ _ |>.mp hz
    have cp : IsCoprime (↑(s.u^2):ZMod C.p) (↑s.v) :=
      (cop s).map (Int.castRingHom (ZMod C.p))
    rw [zero_imp h.dp (ρ_rep h.hn _) hu, zero_imp h.dp (ρ_rep h.hn _) hv] at cp
    have : Fact (1 < C.p) := ⟨h.hp⟩
    exact not_isCoprime_zero_zero cp
  · refine ⟨_, List.mem_range.mpr (rep_lt h.hn s.u), ?_⟩
    change (_ - (rep _ s.u)^2).zeroMod _ = _
    rw [zero_iff_ρ, m.sub, m.pow, ρ_rep h.hn, ρ_rep h.hn, Int.cast_pow, sub_self]

def a1 (d : Vec ℤ) (r : ℤ) := a0 d + error d * r
def b1 (d : Vec ℤ) (s : ℤ) := b0 d + error d * s

lemma correct {d : Vec ℤ} {r s : ℤ} (h : r*d.x^3 + s*d.z = 1) :
    a1 d r * d.x^3 + b1 d s * d.z = 1 := by
  unfold a1 b1
  have he : error d = 1 - (a0 d * d.x^3 + b0 d * d.z) := rfl
  linear_combination error d * h + he

lemma tensor_map {n : ℕ} (hn : 0 < n) (d : Vec ℤ) (r s : ℤ)
    (hz : (error (reps n d)).zeroMod n = true) :
    (tensor (reps n d)).map ρ =
      ((start d).mainForm (a1 d r) (b1 d s)).map (↑) := by
  have m := map_raw hn
  have init : (start (reps n d)).map ρ = (start d).map (↑) := by
    simp [start, InvData.map, reps, m.zero, ρ_rep hn]
  have ha : ρ (a0 (reps n d)) = a0 d := by simp [a0, m.pow, reps, ρ_rep hn]
  have hb : ρ (b0 (reps n d)) = b0 d := by
    simp [b0, a0, m.mul, m.sub, m.one, m.pow, reps, ρ_rep hn]
  have he : ρ (error (reps n d)) = error d := by
    rw [error, m.sub, m.one, m.add, m.mul, m.mul, ha, hb, m.pow]
    simp [error, reps, ρ_rep hn]
  rw [zero_iff_ρ, he] at hz
  rw [tensor, m.mainForm, init, ρ_norm, ρ_norm, ha, hb, (IsMap.intCast _).mainForm]
  simp [a1, b1, hz]

def scanned (s : Solution) (a b : ℤ) (chk : C.check = true) (h : Valid C) :
    Scanned C ((initial s).mainForm (a1 (label s) a) (b1 (label s) b)) := by
  rw [Config.check, every_spec] at chk
  have good := chk _ (reps_mem h.hn (label s))
  rw [relevant h s, Bool.not_true, Bool.false_or, Bool.and_eq_true] at good
  exact ⟨h, _, tensor_map h.hn (label s) a b good.1, good.2⟩

theorem local_of_checked (chk : Checked) : LocalGoal := by
  intro s
  obtain ⟨a,b,bez⟩ := bezout s
  refine ⟨_, _, correct (d := label s) (r := a) (s := b) bez,
    legal (scanned _ _ _ chk.1 ?_) (scanned _ _ _ chk.2.1 ?_) (scanned _ _ _ chk.2.2 ?_)⟩
  all_goals
    refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    intro x
    dsimp only [c4,c5,c9]
    omega

end OAI.NumberTheory.Beal.Klein.Initial

end
end

/- OAI/NumberTheory/Beal/Klein/InitialGlobal.lean -/
section
namespace OAI.NumberTheory.Beal.Klein.Initial
open Phys

structure Setup (L : Mat ℝ) (A : Form ℤ) : Prop where
  vol : L.vol = 1
  model : Model L 1 A.cast
  legal : Legal A

theorem setup [PhysicalTheory] [GeometryTheory] (loc : LocalGoal) (s : Solution) :
    ∃ L A, Setup L A ∧ Lifted s L.a := by
  obtain ⟨v, lv⟩ := GeometryTheory.lift s
  obtain ⟨a,b,bez,legal⟩ := loc s
  refine ⟨mainBasis v a b, _, ⟨?_, ?_, legal⟩, lv⟩
  · rw [PhysicalTheory.mainVol]
    change _ + _ * (invs v).j = _
    rw [lv.1]
    simp only [InvData.m, mul_zero, zero_mul, add_zero]
    exact_mod_cast bez
  · have h : (initial s).map (↑) = invs v := by
      simp [lv.1, initial, InvData.map]
    rw [Form.cast, (IsMap.intCast ℝ).mainForm, h]
    exact PhysicalTheory.mainModel ..

lemma t9 {A : Form ℤ} (hA : Integral A) (v : Vec ℤ) : A.t9 v = 9 * t A v := by
  rw [Form.t9, hA, Mat.mulVec_scale, Vec.scale_dot, Vec.dot_scale, ← mul_assoc]
  rfl

lemma sift [PhysicalTheory] (sieve : SiftGoal)
    (x : Vec ℝ) (d : InvData ℤ) (hx : x.sq ≤ 7.72)
    (realize : invs x = d.cast) (sign : 0 ≤ d.j) (ok : allowed d.q d.h d.t) :
    d ∈ candidates ∨ d ∈ exceptions := by
  obtain ⟨rq,rh,rt,rj⟩ : q x = d.q ∧ h x = d.h ∧ Phys.t x = d.t ∧ j x = d.j :=
    InvData.mk.inj realize
  obtain ⟨bq,bh,bl,bu⟩ := PhysicalTheory.upper x
  rw [rq] at bq
  rw [rh] at bh
  rw [rt] at bl bu
  have nn : 0 ≤ x.sq := by simp only [Vec.sq, Vec.dot, ← pow_two]; positivity
  have bd (c : ℝ) (n : ℕ) (hc : 0 ≤ c) : c * x.sq^n ≤ c * 7.72^n :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ nn hx n) hc
  refine sieve d ?_ ?_ ?_ ?_ sign ?_ ok
  · have hr : |(d.q:ℝ)| < 7 := (bq.trans (bd _ _ (by norm_num))).trans_lt (by norm_num)
    have : |d.q| < 7 := by exact_mod_cast hr
    rw [abs_lt] at this
    omega
  · have hr : |(d.h:ℝ)| < 125 := (bh.trans (bd _ _ (by norm_num))).trans_lt (by norm_num)
    have : |d.h| < 125 := by exact_mod_cast hr
    rw [abs_lt] at this
    omega
  · have hr : (-163840:ℝ) ≤ d.t :=
      le_trans (by norm_num) ((neg_le_neg (bd _ _ (by norm_num))).trans bl)
    exact_mod_cast hr
  · have hr : (d.t:ℝ) < 98304 :=
      (bu.trans (bd _ _ (by norm_num))).trans_lt (by norm_num)
    exact_mod_cast hr
  · apply Int.cast_injective (α := ℝ)
    rw [Int.cast_pow, (IsMap.intCast ℝ).rhs, ← rj, ← rq, ← rh, ← rt]
    exact PhysicalTheory.syzygy x

namespace Setup
variable [PhysicalTheory] {L : Mat ℝ} {A : Form ℤ}
variable (s : Setup L A)
include s

lemma eval_real (v : Vec ℤ) :
    q (L.mulVec v.cast) = A.q v ∧
    h (L.mulVec v.cast) = A.h v ∧
    Phys.t (L.mulVec v.cast) = t A v := by
  have map := IsMap.intCast ℝ
  have h := PhysicalTheory.eval (s.vol ▸ by norm_num) s.model v.cast
  rw [Form.cast, Vec.cast, ← map.q, ← map.h, ← map.t9, t9 s.legal.integral] at h
  simp [s.vol] at h
  exact ⟨h.1.symm,h.2.1.symm,h.2.2.symm⟩

lemma ready : Ready L := by
  refine ⟨s.vol, ?_⟩
  rintro _ ⟨v, rfl⟩
  obtain ⟨rq,rh,rt⟩ := s.eval_real v
  unfold q at rq
  unfold Phys.t at rt
  refine ⟨⟨-3 * A.q v, ?_⟩, ⟨_,rh⟩, ⟨12 * t A v, ?_⟩⟩
  · push_cast
    linear_combination -3*rq
  · push_cast
    linear_combination 12*rt

lemma realize (v : Vec ℤ) :
    ∃ x k, InL L x ∧ 0 ≤ k ∧ invs x = (row A v k).cast ∧
      x.sq = (L.mulVec v.cast).sq := by
  obtain ⟨rq,rh,rt⟩ := s.eval_real v
  obtain ⟨k,rj⟩ := PhysicalTheory.integral_j s.vol s.model ⟨v,rfl⟩ ⟨_,rq⟩ ⟨_,rh⟩ ⟨_,rt⟩
  rcases le_total 0 k with hk|hk
  · exact ⟨_, k, ⟨v,rfl⟩, hk, InvData.ext rq rh rt rj, rfl⟩
  · refine ⟨(L.mulVec v.cast).scale (-1), -k, ⟨-v, ?_⟩, neg_nonneg.mpr hk, ?_, ?_⟩
    · have eq : ((-v).cast : Vec ℝ) = -v.cast := by apply Vec.ext <;> simp
      rw [eq, Mat.mulVec_neg, Vec.neg_scale, Vec.one_scale]
    · rw [PhysicalTheory.hom, rq,rh,rt,rj]
      norm_num [InvData.cast, InvData.map, row]
    · rw [Vec.sq_scale]; norm_num

lemma candidate [GeometryTheory] (sieve : SiftGoal) :
    ∃ x d, InL L x ∧ d ∈ candidates ∧ invs x = d.cast := by
  by_contra no
  have bad (v : Vec ℤ) (prim : Primitive v) (small : (L.mulVec v.cast).sq ≤ 7.72) :
      ∃ k, row A v k ∈ exceptions := by
    obtain ⟨x,k,mem,sign,inv,sq⟩ := s.realize v
    rcases sift sieve x _ (sq.trans_le small) inv sign (s.legal.ok v prim) with hit|exc
    · exact (no ⟨_,_,mem,hit,inv⟩).elim
    · exact ⟨_,exc⟩
  obtain ⟨U,det,short1,short2⟩ := GeometryTheory.short L s.vol
  obtain ⟨i,exc1⟩ := bad U.a ⟨_, det⟩ short1
  have exc_q (d : InvData ℤ) (e : d ∈ exceptions) : 1 ≤ |d.q| := by
    simp only [exceptions, List.mem_cons, List.not_mem_nil, or_false] at e
    rcases e with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have q1 : 1 ≤ |q (L.mulVec U.a.cast)| := by
    rw [(s.eval_real U.a).1]
    exact_mod_cast exc_q _ exc1
  rw [Mat.det, Vec.dot_cross_rotate] at det
  obtain ⟨k,exc2⟩ := bad U.b ⟨_, det⟩ (short2 q1)
  rw [Vec.dot_cross_rotate, Vec.dot_comm] at det
  exact s.legal.incompatible ⟨_,det⟩ exc1 exc2

end Setup

theorem candidate_of_local [PhysicalTheory] [GeometryTheory]
    (loc : LocalGoal) (sieve : SiftGoal) : CandidateGoal := by
  intro s
  obtain ⟨L,A,h,lift⟩ := setup loc s
  obtain ⟨x,d,hx⟩ := h.candidate sieve
  exact ⟨L,A,x,d,h.ready,lift,h.model,hx⟩

end OAI.NumberTheory.Beal.Klein.Initial

end

/- OAI/NumberTheory/Beal/Klein/PhysicalBounds.lean -/
section
noncomputable section

namespace OAI.NumberTheory.Beal.Klein.Phys

open Pack

private inductive Dir
| kp | kn | hp | hn | tp | tn

private abbrev Task := Option Dir

section
variable {R : Type} [Add R] [Sub R] [Neg R] [Mul R] [Pow R ℕ] [NatCast R]

private def high (v : Vec R) : Dir → R
  | .kp => 171 * v.sq^2 - 500 * K v
  | .kn => 171 * v.sq^2 + 500 * K v
  | .hp => 27 * v.sq^3 - 100 * h v
  | .hn => 27 * v.sq^3 + 100 * h v
  | .tp => 18 * v.sq^7 - 25 * T v
  | .tn => 6 * v.sq^7 + 5 * T v

private def low (v : Vec R) : Dir → R
  | .kp => 6 * K v - v.sq^2
  | .kn => -(6 * K v) - v.sq^2
  | .hp => 10 * h v - v.sq^3
  | .hn => -(10 * h v) - v.sq^3
  | .tp => 25 * T v - 3 * v.sq^7
  | .tn => -(25 * T v) - 3 * v.sq^7

private def poly (t : Task) (v : Vec R) (d : Dir) : R := t.elim (low v d) (high v)
end

private def Target (t : Task) (v : Vec ℝ) : Prop := ∃ d : Dir, 0 ≤ poly t v d

private def rot {R} (v : Vec R) : Vec R := ⟨v.y,v.z,v.x⟩
private def left {R} [Add R] (v : Vec R) : Vec R := ⟨v.x+v.y,v.y,v.z⟩
private def right {R} [Add R] (v : Vec R) : Vec R := ⟨v.x,v.x+v.y,v.z⟩

private inductive Cert
| leaf (d : Dir)
| cycle (c : Cert)
| fork (a b : Cert)

local instance : Add E := ⟨.add⟩
local instance : Sub E := ⟨.sub⟩
local instance : Neg E := ⟨.neg⟩
local instance : Mul E := ⟨.mul⟩
local instance : Pow E ℕ := ⟨.pow⟩
local instance : NatCast E := ⟨.num⟩

private def xyz : Vec E := ⟨.var 0,.var 1,.var 2⟩

private def verify (t : Task) : Cert → (Vec E → Vec E) → Bool
  | .leaf d, f =>
    E.check (ternary 14 128) (some 8) (.num 0) (poly t (f xyz) d)
  | .cycle c, f => verify t c (f ∘ rot)
  | .fork a b, f => verify t a (f ∘ left) && verify t b (f ∘ right)

private theorem eval_poly (t : Task) (v : Vec E) (d : Dir) (env : ℕ → ℝ) :
    (poly t v d).eval env = poly t (v.map (E.eval env)) d := by
  cases t with
  | none => cases d <;> rfl
  | some dir => cases dir <;> rfl

private theorem verify_ok {t : Task} {c : Cert} {f : Vec E → Vec E} (g : Vec ℝ → Vec ℝ)
    (hc : verify t c f = true)
    (hg : ∀ env v, (f v).map (E.eval env) = g (v.map (E.eval env)))
    (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    Target t (g ⟨x,y,z⟩) := by
  induction c generalizing x y z g f with
  | leaf d =>
    let env : ℕ → ℝ
      | 0 => x
      | 1 => y
      | _ => z
    have henv (i) : 0 ≤ env i := by unfold env; split <;> assumption
    rw [verify] at hc
    have h := E.le _ _ env henv _ _ hc
    rw [eval_poly, hg] at h
    exact ⟨d,h⟩
  | cycle _ ih =>
    rw [verify] at hc
    exact ih (g ∘ rot) hc (fun env v => hg env (rot v)) z x y hz hx hy
  | fork _ _ ih₁ ih₂ =>
    simp only [verify, Bool.and_eq_true] at hc
    rcases le_total y x with h|h
    · have := ih₁ (g ∘ left) hc.1 (fun env v => hg env (left v))
        (x-y) y z (sub_nonneg.mpr h) hy hz
      simpa [left] using this
    · have := ih₂ (g ∘ right) hc.2 (fun env v => hg env (right v))
        x (y-x) z hx (sub_nonneg.mpr h) hz
      simpa [right] using this

private lemma transfer {v w : Vec ℝ} {t : Task}
    (hs : v.sq = w.sq) (hk : K v = K w) (hh : h v = h w) (ht : T v = T w) :
    Target t w → Target t v := by
  have hi : high v = high w := by
    funext d; cases d <;> simp only [high, hs, hk, hh, ht]
  have lo : low v = low w := by
    funext d; cases d <;> simp only [low, hs, hk, hh, ht]
  simp [Target, poly, hi, lo]

private lemma of_rot {v : Vec ℝ} {t : Task} : Target t (rot v) → Target t v := by
  apply transfer
  · exact (E.equal (ternary 14 32) (env (vec v)) Quartic.d3 Quartic.d4 (by decide +kernel))
  · exact (E.equal (ternary 14 32) (env (vec v)) Quartic.d5 Quartic.d6 (by decide +kernel))
  · exact (E.equal (ternary 14 32) (env (vec v)) Quartic.d7 Quartic.d8 (by decide +kernel))
  · exact (E.equal (ternary 14 32) (env (vec v)) Quartic.d32 Quartic.d33 (by decide +kernel))

private lemma of_neg {v : Vec ℝ} {t : Task} : Target t (-v) → Target t v := by
  apply transfer
  · exact (E.equal (ternary 14 32) (env (vec v)) Quartic.d3 Quartic.d34 (by decide +kernel))
  · exact (E.equal (ternary 14 32) (env (vec v)) Quartic.d5 Quartic.d35 (by decide +kernel))
  · exact (E.equal (ternary 14 32) (env (vec v)) Quartic.d7 Quartic.d36 (by decide +kernel))
  · exact (E.equal (ternary 14 32) (env (vec v)) Quartic.d32 Quartic.d47 (by decide +kernel))

private def coneP {R} [Add R] (v : Vec R) : Vec R := ⟨v.x+v.z,v.y+v.z,v.z⟩
private def coneN {R} [Neg R] (v : Vec R) : Vec R := ⟨v.x,v.y,-v.z⟩

private def check (t : Task) (c : Cert × Cert) :=
  verify t c.1 coneP && verify t c.2 coneN

private def Sector (v : Vec ℝ) : Prop :=
  0 ≤ v.x ∧ 0 ≤ v.y ∧ v.z ≤ v.x ∧ v.z ≤ v.y

private lemma cover (v : Vec ℝ) :
    Sector v ∨ Sector (rot v) ∨ Sector (rot (rot v)) ∨
    Sector (-v) ∨ Sector (rot (-v)) ∨ Sector (rot (rot (-v))) := by
  simp [Sector, rot, show -v = Vec.mk (-v.x) (-v.y) (-v.z) from rfl]
  grind

private lemma check_ok (t : Task) (c : Cert × Cert) (hc : check t c = true)
    (v : Vec ℝ) : Target t v := by
  simp only [check, Bool.and_eq_true] at hc
  have fundamental (u : Vec ℝ) (hu : Sector u) : Target t u := by
    obtain ⟨hx,hy,hzx,hzy⟩ := hu
    rcases le_total 0 u.z with hz|hz
    · simpa [coneP] using verify_ok coneP hc.1 (fun _ _ => rfl)
        _ _ _ (sub_nonneg.mpr hzx) (sub_nonneg.mpr hzy) hz
    · simpa [coneN] using verify_ok coneN hc.2 (fun _ _ => rfl)
        _ _ _ hx hy (neg_nonneg.mpr hz)
  rcases cover v with h|h|h|h|h|h
  · exact fundamental _ h
  · exact of_rot (fundamental _ h)
  · exact of_rot (of_rot (fundamental _ h))
  · exact of_neg (fundamental _ h)
  · exact of_neg (of_rot (fundamental _ h))
  · exact of_neg (of_rot (of_rot (fundamental _ h)))

private def trees (t : Task) : Cert × Cert :=
  let A := Cert.fork
  let B := fun x y => Cert.cycle (A x y)
  let C := fun x y => Cert.cycle (B x y)
  let Kp := Cert.leaf .kp
  let Kn := Cert.leaf .kn
  let Hp := Cert.leaf .hp
  let Hn := Cert.leaf .hn
  let Tn := Cert.leaf .tn
  let U := Kp 
  match t with
  | some .kp =>
    ((A (B (B (B U U) U) (C U (C U U))) U),
     (A (B U (B (B U U) U)) U))
  | some .kn =>
    (U,
     (A (B (B U (A U (C U U))) U) (B (B (B (B (B U U) U) (C U (C U U))) U) U)))
  | some .hp =>
    (U,
     (A (B (B (B (B U (C U U)) U) (A (B U U) U)) (B U (C (B U U) U))) (B (B U (C (B U U) U)) U)))
  | some .hn =>
    ((A U (C (B U U) U)),
     (A U (B U (B (B U U) U))))
  | some .tp =>
    ((A U (C (B U U) U)),
     (A (B (B (B U U) U) (B U U)) (B (B U U) U)))
  | some .tn =>
    ((A U U),
     (A (B (B U (A U U)) U) (B (B U (C U U)) U)))
  | none =>
    ((A (B Kp (C (B Kp (C (B Kp Tn) Kp)) Kp))
        (C (B (B (B Hn Kp) Hn) (C (B Hn (C Tn Hn)) (C Kp Hn))) Kp)),
     (A (B (B (B Hp Tn) (A Hp (C Tn Kn))) (B Tn (C Hp (C (B Hp Tn) Hp))))
        (B (B (B (B Kn Tn) (C (B Kn (C Tn Kn)) Kn)) (C (B Hp Tn) Hp)) (B Tn Tn))))

private theorem checked (t : Task) : check t (trees t) = true := by
  cases t with
  | none => decide +kernel
  | some d => cases d <;> decide +kernel

theorem upper (v : Vec ℝ) :
    |q v| ≤ 0.114 * v.sq^2 ∧ |h v| ≤ 0.27 * v.sq^3 ∧
      -(0.10 * v.sq^7) ≤ t v ∧ t v ≤ 0.06 * v.sq^7 := by
  have b (d : Dir) : 0 ≤ high v d := by
    obtain ⟨_,h⟩ := check_ok _ _ (checked (some d)) v
    exact h
  simp only [high] at b
  rw [abs_le, abs_le]
  unfold q t
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩
  · linarith only [b .kp]
  · linarith only [b .kn]
  · linarith only [b .hn]
  · linarith only [b .hp]
  · linarith only [b .tn]
  · linarith only [b .tp]

theorem lower (v : Vec ℝ) :
    v.sq^2 ≤ 18 * |q v| ∨ v.sq^3 ≤ 10 * |h v| ∨ v.sq^7 ≤ 100 * |t v| := by
  obtain ⟨d,hd⟩ := check_ok _ _ (checked none) v
  unfold q t
  change 0 ≤ low v d at hd
  cases d <;> rw [low] at hd
  · left
    linarith only [hd, neg_le_abs (-(K v)/3)]
  · left
    linarith only [hd, le_abs_self (-(K v)/3)]
  · right; left
    linarith only [hd, le_abs_self (h v)]
  · right; left
    linarith only [hd, neg_le_abs (h v)]
  · right; right
    linarith only [hd, le_abs_self (T v / 12)]
  · right; right
    linarith only [hd, neg_le_abs (T v / 12)]

end OAI.NumberTheory.Beal.Klein.Phys

end
end

/- OAI/NumberTheory/Beal/Klein/PhysicalFrames.lean -/
section
noncomputable section

namespace OAI.NumberTheory.Beal.Klein.Phys

open Pack

theorem syzygy (v : Vec ℝ) :
    (j v)^2 = InvData.rhs (q v) (h v) (t v) := by
  exact (E.equal (ternary 42 80) (env (vec v)) Quartic.d58 Quartic.d61 (by decide +kernel))

theorem hom (s : ℝ) (v : Vec ℝ) :
    invs (v.scale s) = ⟨s^4 * q v, s^6 * h v, s^14 * t v, s^21 * j v⟩ := by
  exact (InvData.ext (E.equal ⟨[deg 21, deg 21, skip [1,1], skip []], 2^48⟩ (env (vec v ++ [s])) Quartic.d63 Quartic.d64 (by decide +kernel)) (E.equal ⟨[deg 21, deg 21, skip [1,1], skip []], 2^48⟩ (env (vec v ++ [s])) Quartic.d71 Quartic.d72 (by decide +kernel)) (E.equal ⟨[deg 21, deg 21, skip [1,1], skip []], 2^48⟩ (env (vec v ++ [s])) Quartic.d82 Quartic.d83 (by decide +kernel)) (E.equal ⟨[deg 21, deg 21, skip [1,1], skip []], 2^48⟩ (env (vec v ++ [s])) Quartic.d93 Quartic.d94 (by decide +kernel)))

private def mainPlan (d : ℕ) : Plan :=
  ⟨[deg d, skip [1], deg 44, deg 44, skip [3,0,1,1]], 2^80⟩

theorem mainVol (v : Vec ℝ) (r s : ℝ) :
    (mainBasis v r s).vol = r * (invs v).m + s * j v := by
  exact (E.equal (mainPlan 1) (env (r :: s :: vec v)) Quartic.d121 Quartic.d127 (by decide +kernel))

theorem sideVol (v : Vec ℝ) :
    (sideBasis v).vol = (invs v).n := by
  exact (E.equal (ternary 20 64) (env (vec v)) Quartic.d131 Quartic.d132 (by decide +kernel))

end OAI.NumberTheory.Beal.Klein.Phys

end
end

/- OAI/NumberTheory/Beal/Klein/Initial.lean -/
section
namespace OAI.NumberTheory.Beal.Klein.Initial

theorem candidateGoal [PhysicalTheory] [GeometryTheory] : SiftGoal → CandidateGoal :=
  candidate_of_local (local_of_checked checked)

end OAI.NumberTheory.Beal.Klein.Initial

end

/- OAI/NumberTheory/Beal/Klein/Box.lean -/
section
namespace OAI.NumberTheory.Beal.Klein.Box

open Phys

private def weight (b : Box) (u : Vec ℤ) : ℤ :=
  max ((18 * b.d * |b.A.q u|)^21)
    (max ((10 * b.d^2 * |b.A.h u|)^14)
      ((12 * b.d^5 * |b.A.t9 u|)^6))

private def ok (b : Box) : Bool :=
  let pair := fun s t : ℤ => decide ((78^2)^42 * (s*t) ≤ (108 * 100^2)^42)
  let x := weight b .e1
  let y := weight b .e2
  let z := weight b .e3
  decide (b.g = b.d ∧ 0 < b.d) && pair y z && pair z x && pair x y

set_option maxHeartbeats 5000000 in
private theorem all_ok : boxes.all ok = true := by decide +kernel

variable {b : Box} {Y : Mat ℝ}

private lemma eval [PhysicalTheory] (vol : Y.vol * b.d = 1)
    (m : Model Y b.d b.A.cast) (u : Vec ℤ) :
    let v := Y.mulVec u.cast
    (b.A.q u : ℝ) = b.d * q v ∧
    (b.A.h u : ℝ) = b.d * h v ∧
    (b.A.t9 u : ℝ) = 9 * (b.d : ℝ)^2 * t v := by
  have vy : Y.vol ≠ 0 := left_ne_zero_of_mul_eq_one vol
  have e₂ : (b.d : ℝ)^3 * Y.vol^2 = b.d := by
    calc
      _ = (Y.vol * b.d)^2 * b.d := by ring
      _ = _ := by rw [vol, one_pow, one_mul]
  have e₆ : 9 * (b.d : ℝ)^8 * Y.vol^6 = 9 * (b.d : ℝ)^2 := by
    calc
      _ = (Y.vol * b.d)^6 * (9 * (b.d : ℝ)^2) := by ring
      _ = _ := by rw [vol, one_pow, one_mul]
  have H := PhysicalTheory.eval vy m u.cast
  rw [e₂, e₆] at H
  dsimp only
  rw [(IsMap.intCast ℝ).q, (IsMap.intCast ℝ).h, (IsMap.intCast ℝ).t9]
  exact H

private lemma weight_bound [PhysicalTheory] (vol : Y.vol * b.d = 1)
    (m : Model Y b.d b.A.cast) (hd : (0 : ℝ) ≤ b.d) (u : Vec ℤ) :
    ((b.d : ℝ) * (Y.mulVec u.cast).sq)^42 ≤ weight b u := by
  obtain ⟨Q, H, T⟩ := eval vol m u
  unfold weight
  push_cast
  rw [Q, H, T]
  clear Q H T vol m
  generalize Y.mulVec u.cast = v
  generalize (b.d : ℝ) = d at *
  have aux {k n : ℕ} {t s : ℝ} (kn : k*n = 42)
      (hk : v.sq^k ≤ t) (hs : d^k * t ≤ s) : (d * v.sq)^42 ≤ s^n := by
    rw [← kn, pow_mul]
    refine pow_le_pow_left₀ (pow_nonneg (mul_nonneg hd v.sq_nonneg') _) ?_ _
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left hk (pow_nonneg hd _)).trans hs
  rcases PhysicalTheory.lower v with hk|hk|hk
  · refine le_max_of_le_left (aux rfl hk ?_)
    rw [abs_mul, abs_of_nonneg hd]
    exact le_of_eq (by ring)
  · refine le_max_of_le_right (le_max_of_le_left (aux rfl hk ?_))
    rw [abs_mul, abs_of_nonneg hd]
    exact le_of_eq (by ring)
  · refine le_max_of_le_right (le_max_of_le_right (aux rfl hk ?_))
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 9 * d^2)]
    linarith only [show 0 ≤ d^7 * |t v| by positivity]

private lemma coordinate {d : ℝ} (vol : Y.vol * d = 1)
    {m : ℝ} (hm : m ≤ 78^2) {u v : Vec ℝ} {s t : ℤ}
    (hs : (d * u.sq)^42 ≤ s) (ht : (d * v.sq)^42 ≤ t)
    (bound : (78^2)^42 * (s*t) ≤ (108 * 100^2)^42)
    {k : ℤ} (had : Y.det^2 * (k : ℝ)^2 ≤ m * (u.sq * v.sq)) :
    k.natAbs ≤ 100 := by
  have hu := u.sq_nonneg'
  have hv := v.sq_nonneg'
  have power : (108 * (k : ℝ)^2)^42 ≤ (108 * 100^2)^42 := by
    calc
      _ ≤ (78^2 * ((d * u.sq) * (d * v.sq)))^42 := by
        refine pow_le_pow_left₀ (by positivity) ?_ _
        calc
          108 * (k : ℝ)^2 = d^2 * (Y.det^2 * (k : ℝ)^2) := by
            have e : d * Y.det = delta := by
              rw [mul_comm, ← Y.vol_mul_delta, mul_right_comm, vol, one_mul]
            rw [← mul_assoc, ← mul_pow, e, delta_sq]
          _ ≤ d^2 * (78^2 * (u.sq * v.sq)) :=
            mul_le_mul_of_nonneg_left
              (had.trans (mul_le_mul_of_nonneg_right hm (mul_nonneg hu hv))) (sq_nonneg _)
          _ = _ := by ring
      _ ≤ (78^2)^42 * ((s : ℝ) * t) := by
        rw [mul_pow, mul_pow]
        have s0 : (0 : ℝ) ≤ s := le_trans (by positivity) hs
        exact mul_le_mul_of_nonneg_left (mul_le_mul hs ht (by positivity) s0) (by positivity)
      _ ≤ _ := by exact_mod_cast bound
  have h := le_of_pow_le_pow_left₀ (by decide) (by positivity) power
  have h := sq_le_sq.mp (le_of_mul_le_mul_left h (by norm_num))
  rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 100)] at h
  have h' : ((k.natAbs : ℤ) : ℝ) ≤ 100 := by simpa using h
  exact_mod_cast h'

theorem exclude [PhysicalTheory] [GeometryTheory] (search : BoxGoal)
    {s : Solution} {L : Mat ℝ} (ready : Ready L) (lifted : Lifted s L.a)
    (hb : b ∈ boxes) (basis : Y.Cols (Gamma L))
    (b2 : Blocked Y 2) (b3 : Blocked Y 3)
    (vol : Y.vol * b.d = 1) (m : Model Y b.g b.A.cast) : False := by
  have ok_b := List.all_eq_true.mp all_ok b hb
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at ok_b
  obtain ⟨⟨⟨⟨hg, hd⟩, bx⟩, by'⟩, bz⟩ := ok_b
  rw [hg] at m
  obtain ⟨u, hu, hc⟩ := GeometryTheory.coords ready basis vol b2 b3
  have e₁ : ((Vec.e1 : Vec ℤ).cast : Vec ℝ) = .e1 := by apply Vec.ext <;> simp
  have e₂ : ((Vec.e2 : Vec ℤ).cast : Vec ℝ) = .e2 := by apply Vec.ext <;> simp
  have e₃ : ((Vec.e3 : Vec ℤ).cast : Vec ℝ) = .e3 := by apply Vec.ext <;> simp
  have W := weight_bound vol m (by exact_mod_cast hd.le)
  have wx := W .e1
  have wy := W .e2
  have wz := W .e3
  rw [e₁, Mat.mulVec_e1] at wx
  rw [e₂, Mat.mulVec_e2] at wy
  rw [e₃, Mat.mulVec_e3] at wz
  obtain ⟨hx, hy, hz⟩ := Y.coord_bound u.cast
  have lifted' : Lifted s (Y.mulVec u.cast) := hu.symm ▸ lifted
  have value := lifted'.1
  simp only [invs, InvData.mk.injEq] at value
  obtain ⟨Q, H, T⟩ := eval vol m u
  rw [value.1, mul_zero] at Q
  rw [value.2.1] at H
  rw [value.2.2.1] at T
  apply search b hb s u
    (coordinate vol lifted'.2 wy wz bx hx)
    (coordinate vol lifted'.2 wz wx by' hy)
    (coordinate vol lifted'.2 wx wy bz hz) hc
  · exact_mod_cast Q
  · rw [hg]
    apply Int.cast_injective (α := ℝ)
    push_cast
    rw [H]
    ring
  · rw [hg]
    apply Int.cast_injective (α := ℝ)
    push_cast
    rw [T]
    ring

end OAI.NumberTheory.Beal.Klein.Box

end

/- OAI/NumberTheory/Beal/Klein/PhysicalCovariance.lean -/
section
noncomputable section

namespace OAI.NumberTheory.Beal.Klein

open Mat Pack

private def cong (X : Mat ℝ) (g : ℝ) (M : Mat ℝ) :=
  (X.transpose * M * X).scale g

private def dual (X : Mat ℝ) (g : ℝ) (w : Vec ℝ) :=
  (X.transpose.mulVec w).scale g

section
variable (X : Mat ℝ) (g t : ℝ) (M : Mat ℝ) (v w : Vec ℝ)

private lemma dual_dot :
    (dual X g v).dot w = g * v.dot (X.mulVec w) := by
  rw [dual, Vec.scale_dot, dot_mulVec]

private lemma cong_apply :
    (cong X g M).mulVec v = dual X g (M.mulVec (X.mulVec v)) := by
  simp [cong, dual, scale_mulVec, ← mulVec_mulVec]

private lemma cross_dual :
    X.mulVec ((dual X g v).cross (dual X t w)) =
      (v.cross w).scale (g*t*X.det) := by
  rw [dual, dual, Vec.scale_cross, Vec.cross_scale, mulVec_cross, adj_transpose,
    transpose_transpose, mulVec_scale, mulVec_scale, mulVec_mulVec, mul_adj_self, scale_mulVec,
    one_mulVec, Vec.scale_scale, Vec.scale_scale, mul_assoc]

private lemma sandwich :
    X * (cong X g M).adj * X.transpose =
      M.adj.scale (g^2 * X.det^2) := by
  rw [cong, adj_scale, adj_mul, adj_mul, mul_scale, scale_mul, ← mul_assoc, mul_adj_self,
    scale_mul, scale_mul, one_mul, mul_assoc, adj_mul_self, mul_scale, det_transpose,
    mul_one, scale_scale, scale_scale]
  congr 1
  ring

private lemma adj_dual :
    X.mulVec ((cong X g M).adj.mulVec (dual X t w)) =
      (M.adj.mulVec w).scale (t * (g^2 * X.det^2)) := by
  rw [dual, mulVec_scale, mulVec_scale, mulVec_mulVec, mulVec_mulVec, sandwich,
    scale_mulVec, Vec.scale_scale]

private lemma dot_left (A B C : Mat ℝ) :
    (A * B).transpose.dot C = A.transpose.dot (B * C) := by
  exact (E.equal ⟨[.slot 9, .slot 9, .slot 9], 256⟩ (env (mat A ++ mat B ++ mat C)) Quartic.d359 Quartic.d361 (by decide +kernel))

private lemma dot_right (A B C : Mat ℝ) :
    (A * B).transpose.dot C = B.transpose.dot (C * A) := by
  exact (E.equal ⟨[.slot 9, .slot 9, .slot 9], 256⟩ (env (mat A ++ mat B ++ mat C)) Quartic.d359 Quartic.d363 (by decide +kernel))

private lemma dot_scale (A B : Mat ℝ) (s : ℝ) :
    A.dot (B.scale s) = s * A.dot B := by
  simp [dot, Vec.dot_scale, mul_add]

private lemma scale_dot (A B : Mat ℝ) (s : ℝ) :
    (A.scale s).dot B = s * A.dot B := by
  simp [dot, Vec.scale_dot, mul_add]

private lemma mixed_det (N : Mat ℝ) :
    (cong X g M).adj.transpose.dot (cong X g N) =
      g^3 * X.det^2 * M.adj.transpose.dot N := by
  change (cong X g M).adj.transpose.dot ((X.transpose * N * X).scale g) = _
  rw [dot_scale, ← dot_right, ← dot_left, sandwich, transpose_scale, scale_dot]
  ring

private lemma vec_ext {a b : Vec ℝ} (h : ∀ v, a.dot v = b.dot v) : a = b := by
  apply Vec.ext
  · simpa [Vec.dot] using h .e1
  · simpa [Vec.dot] using h .e2
  · simpa [Vec.dot] using h .e3

private lemma mat_ext {A B : Mat ℝ} (h : ∀ v, A.mulVec v = B.mulVec v) : A = B := by
  apply Mat.ext
  · simpa using h .e1
  · simpa using h .e2
  · simpa using h .e3

end

namespace Form

private def changeBasis (A : Form ℝ) (X : Mat ℝ) (g : ℝ) :=
  (A.pull X).scale g

section
variable (A : Form ℝ) (X : Mat ℝ) (g : ℝ) (u v : Vec ℝ)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private lemma pair_change :
    (A.changeBasis X g).pair u v =
      cong X g (A.pair (X.mulVec u) (X.mulVec v)) :=
  Mat.ext
    (Vec.ext (pair_change_ax A X g u v) (pair_change_ay A X g u v) (pair_change_az A X g u v))
    (Vec.ext (pair_change_bx A X g u v) (pair_change_by A X g u v) (pair_change_bz A X g u v))
    (Vec.ext (pair_change_cx A X g u v) (pair_change_cy A X g u v) (pair_change_cz A X g u v))

private lemma eval_change (w x : Vec ℝ) :
    (A.changeBasis X g).eval u v w x =
      g * A.eval (X.mulVec u) (X.mulVec v) (X.mulVec w) (X.mulVec x) := by
  rw [eval, pair_change, cong_apply, dual_dot, eval]

private lemma q_eval :
    A.q u = A.eval u u u u / 2 := by
  exact (E.equal ⟨[deg 4, deg 4, skip [1,1], .slot 15], 512⟩ (env (vec u ++ form A)) Quartic.d493 Quartic.d505 (by decide +kernel))

private lemma q_change :
    (A.changeBasis X g).q u = g * A.q (X.mulVec u) := by
  rw [q_eval, q_eval, eval_change, mul_div_assoc]

private lemma pull_change (Y : Mat ℝ) :
    (A.changeBasis X g).pull Y = A.changeBasis (X*Y) g := by
  rw [pull]
  simp only [q_change, eval_change]
  rfl

private lemma pull_scalar (r : ℝ) :
    A.pull (Mat.scale r 1) = A.scale (r^4) := by
  exact (Form.ext (E.equal ⟨[.slot 15, skip []], 16⟩ (env (form A ++ [r])) Quartic.d520 Quartic.d521 (by decide +kernel)) (E.equal ⟨[.slot 15, skip []], 16⟩ (env (form A ++ [r])) Quartic.d581 Quartic.d582 (by decide +kernel)) (E.equal ⟨[.slot 15, skip []], 16⟩ (env (form A ++ [r])) Quartic.d583 Quartic.d584 (by decide +kernel)) (E.equal ⟨[.slot 15, skip []], 16⟩ (env (form A ++ [r])) Quartic.d590 Quartic.d591 (by decide +kernel)) (E.equal ⟨[.slot 15, skip []], 16⟩ (env (form A ++ [r])) Quartic.d592 Quartic.d593 (by decide +kernel)) (E.equal ⟨[.slot 15, skip []], 16⟩ (env (form A ++ [r])) Quartic.d594 Quartic.d595 (by decide +kernel)) (E.equal ⟨[.slot 15, skip []], 16⟩ (env (form A ++ [r])) Quartic.d612 Quartic.d613 (by decide +kernel)) (E.equal ⟨[.slot 15, skip []], 16⟩ (env (form A ++ [r])) Quartic.d614 Quartic.d615 (by decide +kernel)) (E.equal ⟨[.slot 15, skip []], 16⟩ (env (form A ++ [r])) Quartic.d616 Quartic.d617 (by decide +kernel)) (E.equal ⟨[.slot 15, skip []], 16⟩ (env (form A ++ [r])) Quartic.d621 Quartic.d622 (by decide +kernel)) (E.equal ⟨[.slot 15, skip []], 16⟩ (env (form A ++ [r])) Quartic.d625 Quartic.d626 (by decide +kernel)) (E.equal ⟨[.slot 15, skip []], 16⟩ (env (form A ++ [r])) Quartic.d657 Quartic.d658 (by decide +kernel)) (E.equal ⟨[.slot 15, skip []], 16⟩ (env (form A ++ [r])) Quartic.d659 Quartic.d660 (by decide +kernel)) (E.equal ⟨[.slot 15, skip []], 16⟩ (env (form A ++ [r])) Quartic.d664 Quartic.d665 (by decide +kernel)) (E.equal ⟨[.slot 15, skip []], 16⟩ (env (form A ++ [r])) Quartic.d668 Quartic.d669 (by decide +kernel)))

private lemma change_scale (r : ℝ) :
    A.changeBasis (X.scale r) g = (A.changeBasis X g).scale (r^4) := by
  simpa only [pull_scalar, mul_scale, mul_one] using
    (A.pull_change X g (Mat.scale r 1)).symm

private lemma scale_scale (r : ℝ) :
    (A.scale g).scale r = A.scale (r*g) := by
  simp [scale, map, mul_assoc]

private lemma scale_inj {r : ℝ} (hr : r ≠ 0) :
    Function.Injective (scale r) := by
  apply Function.LeftInverse.injective (g := scale r⁻¹)
  intro B
  rw [scale_scale, inv_mul_cancel₀ hr]
  simp [scale, map]

end

section
variable {R : Type} [CommRing R]

private def contractVec (A : Form R) (S : Mat R) (u : Vec R) : Vec R :=
  (A.partials u).map (fun P => -(S.dot P))

private def contract (A : Form R) (S : Mat R) : Mat R :=
  ⟨A.contractVec S .e1, A.contractVec S .e2, A.contractVec S .e3⟩

private def N (A : Form R) (u : Vec R) : Mat R :=
  A.contract (A.M u).adj.transpose

private def d (A : Form R) (u : Vec R) : Vec R := (A.M u).mulVec u

private def kCol (A : Form R) (u : Vec R) : Vec R := (A.M u).adj.mulVec (A.g3 u)

private def wCol (A : Form R) (u : Vec R) : Vec R := (A.d u).cross (A.g3 u)

private def extra (A : Form R) (u : Vec R) : Vec R := (A.N u).adj.mulVec (A.d u)

private def lCol (A : Form R) (u : Vec R) : Vec R :=
  (A.extra u).scale (-1) + u.scale (-351*A.q u*A.h u)

end

section
variable (A : Form ℝ) (X : Mat ℝ) (g : ℝ) (u : Vec ℝ)

private lemma contract_apply (S : Mat ℝ) :
    (A.contract S).mulVec u = A.contractVec S u := by
  exact (Vec.ext (E.equal ⟨[.slot 15, .slot 9, .slot 3], 512⟩ (env (form A ++ mat S ++ vec u)) Quartic.d687 Quartic.d688 (by decide +kernel)) (E.equal ⟨[.slot 15, .slot 9, .slot 3], 512⟩ (env (form A ++ mat S ++ vec u)) Quartic.d697 Quartic.d698 (by decide +kernel)) (E.equal ⟨[.slot 15, .slot 9, .slot 3], 512⟩ (env (form A ++ mat S ++ vec u)) Quartic.d701 Quartic.d702 (by decide +kernel)))

private lemma contract_dot (S : Mat ℝ) (v : Vec ℝ) :
    ((A.contract S).mulVec u).dot v = -(S.dot (A.pair u v)) := by
  exact (E.equal ⟨[.slot 15, .slot 9, .slot 3, .slot 3], 512⟩ (env (form A ++ mat S ++ vec u ++ vec v)) Quartic.d703 Quartic.d704 (by decide +kernel))

private lemma M_change :
    (A.changeBasis X g).M u = cong X g (A.M (X.mulVec u)) :=
  pair_change ..

private lemma h_change :
    (A.changeBasis X g).h u = g^3 * X.det^2 * A.h (X.mulVec u) := by
  rw [h, h, M_change, cong, det_scale, det_mul, det_mul, det_transpose]
  ring

private lemma d_change :
    (A.changeBasis X g).d u = dual X g (A.d (X.mulVec u)) := by
  rw [d, M_change, cong_apply, d]

private lemma N_change :
    (A.changeBasis X g).N u = cong X (g^3*X.det^2) (A.N (X.mulVec u)) := by
  refine mat_ext (fun v => vec_ext (fun w => ?_))
  rw [cong_apply, dual_dot, N, N, contract_dot, contract_dot,
    M_change, pair_change, mixed_det, mul_neg]

private lemma g3_eq : A.g3 u = (A.N u).mulVec u :=
  (A.contract_apply u _).symm

private lemma g3_change :
    (A.changeBasis X g).g3 u = dual X (g^3*X.det^2) (A.g3 (X.mulVec u)) := by
  rw [g3_eq, N_change, cong_apply, g3_eq]

private lemma kCol_change :
    X.mulVec ((A.changeBasis X g).kCol u) =
      (A.kCol (X.mulVec u)).scale (g^5 * X.det^4) := by
  rw [kCol, M_change, g3_change, adj_dual, kCol]
  congr 1
  ring

private lemma wCol_change :
    X.mulVec ((A.changeBasis X g).wCol u) =
      (A.wCol (X.mulVec u)).scale (g^4 * X.det^3) := by
  rw [wCol, d_change, g3_change, cross_dual, wCol]
  congr 1
  ring

private lemma extra_change :
    X.mulVec ((A.changeBasis X g).extra u) =
      (A.extra (X.mulVec u)).scale (g^7 * X.det^6) := by
  rw [extra, N_change, d_change, adj_dual, extra]
  congr 1
  ring

private lemma t9_change :
    (A.changeBasis X g).t9 u = g^8 * X.det^6 * A.t9 (X.mulVec u) := by
  have eqn (B : Form ℝ) (v : Vec ℝ) : B.t9 v = (B.g3 v).dot (B.kCol v) := rfl
  rw [eqn, eqn, g3_change, dual_dot, kCol_change, Vec.dot_scale]
  ring

end

section
variable {R S : Type} [CommRing R] [CommRing S] {f : R → S} (H : IsMap f)
  (A : Form R) (u : Vec R)
include H

private lemma d_map :
    (A.d u).map f = (A.map f).d (u.map f) := by
  simp only [d, H.mulVec, H.M]

private lemma contractVec_map (B : Mat R) :
    (A.contractVec B u).map f = (A.map f).contractVec (B.map f) (u.map f) := by
  simp only [contractVec, ← H.partials]
  simp only [Vec.map, H.neg, H.mat_dot]

private lemma N_map :
    (A.N u).map f = (A.map f).N (u.map f) := by
  unfold N contract
  rw [Mat.map]
  simp only [contractVec_map H, map_transpose, H.adj, H.M]
  simp [Vec.e1, Vec.e2, Vec.e3, Vec.map, H.zero, H.one]

private lemma kCol_map :
    (A.kCol u).map f = (A.map f).kCol (u.map f) := by
  simp only [kCol, H.mulVec, H.g3, H.adj, H.M]

private lemma wCol_map :
    (A.wCol u).map f = (A.map f).wCol (u.map f) := by
  simp only [wCol, H.cross, d_map H, H.g3]

private lemma lCol_map :
    (A.lCol u).map f = (A.map f).lCol (u.map f) := by
  simp only [lCol, extra, H.vec_add, H.vec_scale, H.mul, H.neg, H.ofNat, H.one, H.q, H.h,
    H.mulVec, H.adj, N_map H, d_map H]

end

end Form

namespace Phys

private lemma tensor_q (v : Vec ℝ) : tensor.q v = q v := by
  exact (E.equal (ternary 4 32) (env (vec v)) Quartic.d245 Quartic.d59 (by decide +kernel))

private lemma tensor_h (v : Vec ℝ) : delta^2 * tensor.h v = h v := by
  exact (E.equal (ternary 6 32) (env (vec v)) Quartic.d708 Quartic.d7 (by decide +kernel))

private lemma tensor_t (v : Vec ℝ) : delta^6 * tensor.t9 v = 9 * t v := by
  exact (E.equal (ternary 14 64) (env (vec v)) Quartic.d721 Quartic.d722 (by decide +kernel))

private lemma tensor_k (v : Vec ℝ) :
    (tensor.kCol v).scale (delta^4) = (k v).scale 3 := by
  exact (Vec.ext (E.equal (ternary 9 64) (env (vec v)) Quartic.d723 Quartic.d724 (by decide +kernel)) (E.equal (ternary 9 64) (env (vec v)) Quartic.d725 Quartic.d726 (by decide +kernel)) (E.equal (ternary 9 64) (env (vec v)) Quartic.d727 Quartic.d728 (by decide +kernel)))

private lemma tensor_w (v : Vec ℝ) :
    (tensor.wCol v).scale (delta^3) = (w v).scale 3 := by
  exact (Vec.ext (E.equal (ternary 8 64) (env (vec v)) Quartic.d729 Quartic.d730 (by decide +kernel)) (E.equal (ternary 8 64) (env (vec v)) Quartic.d731 Quartic.d732 (by decide +kernel)) (E.equal (ternary 8 64) (env (vec v)) Quartic.d733 Quartic.d734 (by decide +kernel)))

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private lemma tensor_l (v : Vec ℝ) :
    ((tensor.extra v).scale (delta^6)).scale (-1) +
      v.scale (-351 * q v * h v) = (l v).scale 9 := by
  exact (Vec.ext (E.equal (ternary 11 64) (env (vec v)) Quartic.d756 Quartic.d757 (by decide +kernel)) (E.equal (ternary 11 64) (env (vec v)) Quartic.d767 Quartic.d768 (by decide +kernel)) (E.equal (ternary 11 64) (env (vec v)) Quartic.d769 Quartic.d770 (by decide +kernel)))

theorem eval_model {X : Mat ℝ} {g} {A} (m : Model X g A) (u : Vec ℝ) :
    A.q u = g * q (X.mulVec u) ∧
    A.h u = g^3 * X.vol^2 * h (X.mulVec u) ∧
    A.t9 u = 9 * g^8 * X.vol^6 * t (X.mulVec u) := by
  change tensor.changeBasis X g = A at m
  rw [← m, Form.q_change, Form.h_change, Form.t9_change, tensor_q, ← vol_mul_delta]
  refine ⟨rfl, ?_, ?_⟩
  · rw [← tensor_h]; ring
  · calc
      _ = g^8 * X.vol^6 * (delta^6 * tensor.t9 (X.mulVec u)) := by ring
      _ = _ := by rw [tensor_t]; ring

theorem changeModel {X Y P : Mat ℝ} {r g : ℝ} {A B}
    (nr : r ≠ 0) (rel : X * P = Y.scale r)
    (m : Model X 1 A) (coeffs : (A.pull P).scale g = B.scale (r^4)) :
    Model Y g B := by
  change tensor.changeBasis X 1 = A at m
  change tensor.changeBasis Y g = B
  apply Form.scale_inj (pow_ne_zero 4 nr)
  rw [← coeffs, ← m, Form.pull_change, rel, ← Form.change_scale,
    Form.changeBasis, Form.changeBasis, Form.scale_scale, mul_one]

theorem frameQ {L : Mat ℝ} {A : Form ℤ} {v}
    (vol : L.vol = 1) (m : Model L 1 A.cast) (hv : InL L v) :
    InQ L (k v) ∧ InQ L (w v) ∧ InQ L (l v) := by
  obtain ⟨u,rfl⟩ := hv
  have det := det_of_vol vol
  have H := IsMap.intCast ℝ
  change tensor.changeBasis L 1 = A.map Int.cast at m
  refine ⟨⟨3, by decide, A.kCol u, ?_⟩, ⟨3, by decide, A.wCol u, ?_⟩,
    ⟨9, by decide, A.lCol u, ?_⟩⟩ <;> unfold Vec.cast
  · rw [Form.kCol_map H, ← m, Form.kCol_change, det]
    simp [tensor_k]
  · rw [Form.wCol_map H, ← m, Form.wCol_change, det]
    simp [tensor_w]
  · rw [Form.lCol_map H, ← m, Form.lCol, mulVec_add, mulVec_scale, mulVec_scale,
      Form.extra_change, Form.q_change, Form.h_change, det]
    simp only [one_pow, one_mul, tensor_q, tensor_h, tensor_l, Int.cast_ofNat]

end Phys
end OAI.NumberTheory.Beal.Klein

end
end

/- OAI/NumberTheory/Beal/Klein/Conclude.lean -/
section
noncomputable section
namespace OAI.NumberTheory.Beal.Klein.Elimination

open Phys

private lemma prime_ok {p : ℕ} (h : prime p = true) : p.Prime := by
  simp only [prime, decide_eq_true_eq] at h
  generalize min (p-1) 400 = k at h
  obtain ⟨hp, bound, cop⟩ := h
  have lt := (Nat.coprime_factorial_iff (by omega)).mp cop
  by_contra bad
  exact (Nat.minFac_sq_le_self (by omega) bad).not_gt
    (bound.trans_le (Nat.pow_le_pow_left lt _))

private def re (x : Diff) : ℝ := x.val

private lemma isMap : IsMap re := by
  constructor <;> simp [re, Diff.val_add, Diff.val_mul, Diff.val_neg, Diff.val_pow,
    Diff.val_zero, Diff.val_one, Diff.val_sub, Diff.val_natCast]

private lemma re_intCast (x : ℤ) : re x = x := by simp [re, Diff.val_intCast]

private lemma re_one_ne : re 1 ≠ 0 := by rw [isMap.one]; exact one_ne_zero

private lemma equal_iff (a b : Diff) : a.equal b = true ↔ re a = re b := by
  simp [re, Diff.equal_iff]

private lemma nonzero_iff (a : Diff) : nonzero a = true ↔ re a ≠ 0 := by
  simp only [nonzero, Bool.not_eq_true', ← Bool.not_eq_true, equal_iff, isMap.zero]

private lemma formEq_iff (A B : Form Diff) : formEq A B = true ↔ A.map re = B.map re := by
  simp [formEq, equal_iff, Form.map, and_assoc]

private lemma divides_iff {a b : Diff} {x : ℝ} (ha : re a ≠ 0) (eq : re b = re a * x) :
    divides a b = true ↔ IsZ x := by
  rw [divides, beq_iff_eq, ← Nat.dvd_iff_mod_eq_zero, a.mag_eq, b.mag_eq,
      Int.natAbs_dvd_natAbs]
  unfold re at *
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z, mul_left_cancel₀ ha ?_⟩
    rw [← eq, hz, Int.cast_mul]
  · rintro ⟨z, rfl⟩
    exact ⟨z, by exact_mod_cast eq⟩

variable {L X : Mat ℝ} {c : Chart}

private structure Realizes (L X : Mat ℝ) (c : Chart) : Prop where
  nz : re c.d ≠ 0
  vol : X.vol = re c.d
  model : Model X 1 (c.A.map re)
  rat : X.Cols (InQ L)

private lemma realizes_select [PhysicalTheory]
    {A : Form ℤ} {v : Vec ℝ}
    (vol : L.vol = 1) (m : Model L 1 A.cast) (hv : InL L v)
    {a : InvData Diff} (ha : a.map re = invs v)
    (nz : nonzero (select a).d = true) :
    ∃ X, Realizes L X (select a) := by
  obtain ⟨hk, hw, hl⟩ := PhysicalTheory.frameQ vol m hv
  rw [nonzero_iff] at nz
  revert nz
  unfold select
  rw [mainForm_eq]
  have hj : re a.j = j v := congrArg InvData.j ha
  simp only [Bool.cond_eq_ite]
  split
  · intro nz
    refine ⟨mainBasis v 1 0, nz, ?_, ?_, hv.inQ, hk, ?_⟩
    · simp [PhysicalTheory.mainVol, isMap.m, ha]
    · simp only [isMap.mainForm, isMap.one, isMap.zero, ha]
      exact PhysicalTheory.mainModel ..
    · simpa [mainBasis] using hw
  split
  · intro nz
    refine ⟨mainBasis v 0 1, nz, ?_, ?_, hv.inQ, hk, ?_⟩
    · simp [PhysicalTheory.mainVol, hj]
    · simp only [isMap.mainForm, isMap.one, isMap.zero, ha]
      exact PhysicalTheory.mainModel ..
    · simpa [mainBasis] using hl
  · intro nz
    refine ⟨sideBasis v, nz, ?_, ?_, hv.inQ, hw, hl⟩
    · simp [PhysicalTheory.sideVol, isMap.n, ha]
    · simp only [isMap.sideForm, ha]
      exact PhysicalTheory.sideModel ..

private def point (X : Mat ℝ) (z : Vec Diff) (r : Diff) :=
  (X.mulVec (z.map re)).scale (re r)⁻¹

namespace Realizes

variable (R : Realizes L X c)
include R

private lemma point_rat (z : Vec Diff) {r : Diff} (hr : re r ≠ 0) :
    InQ L (point X z r) :=
  (InQ.mulVec R.rat (z.map Diff.val)).scale_inv (n := r.val) (by simpa [re] using hr)

variable [PhysicalTheory]

private lemma test_iff (z : Vec Diff) {r s : Diff} (hr : re r ≠ 0) (hs : re s ≠ 0) :
    let v := point X z r
    test c z r s = true ↔
    IsZ (K v / re s) ∧ IsZ (h v / re s) ∧ IsZ (T v / re s) := by
  intro v
  have hd := R.nz
  have hx : X.vol ≠ 0 := by rwa [R.vol]
  have eq : X.mulVec (z.map re) = v.scale (re r) := by
    simp [v, point, Vec.scale_scale, hr]
  have e := PhysicalTheory.eval hx R.model (z.map re)
  rw [R.vol, eq] at e
  have hom := PhysicalTheory.hom (re r) v
  simp only [invs, InvData.mk.injEq] at hom
  rw [hom.1, hom.2.1, hom.2.2.1] at e
  obtain ⟨Q, H, T'⟩ := e
  rw [test_eq]
  simp only [testSpec, Bool.and_eq_true, and_assoc]
  refine and_congr (divides_iff ?_ ?_) (and_congr (divides_iff ?_ ?_) (divides_iff ?_ ?_))
  all_goals
    simp only [isMap.neg, isMap.mul, isMap.pow, isMap.ofNat, isMap.q, isMap.h,
      isMap.t9, Q, H, T', q, t, mul_assoc _ (re s), mul_div_cancel₀ _ hs]
    first | positivity | ring

private lemma test_one (z : Vec Diff) {r : Diff} (hr : re r ≠ 0) :
    test c z r 1 = true ↔ Test (point X z r) := by
  simpa [isMap.one, Test] using R.test_iff z hr re_one_ne

private lemma no_good [GeometryTheory] (ready : Ready L)
    {p : ℕ} {z : Vec Diff} (h : good c p z = true) : False := by
  simp only [good, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    ← Bool.not_eq_true] at h
  obtain ⟨⟨⟨hp, hp5, hp7⟩, t₁⟩, t₂⟩ := h
  have pn : re p ≠ 0 := by rw [isMap.natCast]; positivity
  have h₁ := (R.test_iff z re_one_ne pn).mp t₁
  rw [isMap.natCast] at h₁
  have h₂ := GeometryTheory.good (prime_ok hp) hp5 hp7 ready (R.point_rat z re_one_ne) h₁
  refine t₂ ((R.test_one z pn).mpr ?_)
  simpa [point, isMap.one, isMap.natCast] using h₂

private def matrix (X : Mat ℝ) (T : Triple) :=
  (X * T.P.map re).scale (re T.r)⁻¹

variable {T : Triple}

omit R [PhysicalTheory] in
private lemma relation (hr : re T.r ≠ 0) :
    X * T.P.map re = (matrix X T).scale (re T.r) := by
  rw [matrix, Mat.scale_scale, mul_inv_cancel₀ hr, Mat.one_scale]

private lemma of_basis {n d : Diff} (h : basis c T n d = true) :
    re T.r ≠ 0 ∧
    (matrix X T).Cols (Gamma L) ∧
    (matrix X T).vol * re d = re n := by
  simp only [basis, Bool.and_eq_true, nonzero_iff, equal_iff] at h
  obtain ⟨⟨⟨⟨hr, eq⟩, a⟩, b⟩, c'⟩ := h
  refine ⟨hr, ?_, ?_⟩
  · have aux (z : Vec Diff) (hz : test c z T.r 1 = true) : Gamma L (point X z T.r) :=
      ⟨R.point_rat z hr, (R.test_one z hr).mp hz⟩
    exact ⟨aux _ a, aux _ b, aux _ c'⟩
  · simp only [isMap.mul, isMap.pow, isMap.det, ← R.vol] at eq
    rw [← Mat.vol_mul, relation hr, Mat.vol_scale, mul_assoc] at eq
    exact mul_left_cancel₀ (pow_ne_zero _ hr) eq

private lemma of_blocked (hr : re T.r ≠ 0) {p : ℕ} (hp : p ≠ 0)
    (h : blocked c T p = true) : Blocked (matrix X T) p := by
  intro x y z hx hy hz test_pt
  simp only [blocked, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, and_assoc, Bool.not_eq_true', ← Bool.not_eq_true] at h
  rcases h x hx y hy z hz with h0 | fail
  · exact h0
  · exfalso
    have hn : re (T.r * p) ≠ 0 := by
      rw [isMap.mul, isMap.natCast]
      exact mul_ne_zero hr (by exact_mod_cast hp)
    apply fail
    apply (R.test_one _ hn).mpr
    rw [point, mulVec_eq, isMap.mulVec, Mat.mulVec_mulVec, isMap.mul]
    simp only [Vec.map, isMap.natCast]
    simpa only [matrix, Mat.scale_mulVec, Vec.scale_scale, mul_inv_rev] using test_pt

private lemma no_obstruction [GeometryTheory] (ready : Ready L)
    {p : ℕ} {n d : ℤ} (h : obstruction c T p n d = true) : False := by
  simp only [obstruction, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hp, hn, pn, pd⟩, test_B⟩, block⟩ := h
  obtain ⟨hr, cols, vol⟩ := R.of_basis test_B
  rw [re_intCast, re_intCast] at vol
  have pp := prime_ok hp
  exact GeometryTheory.obstruction ready cols pp (R.of_blocked hr pp.ne_zero block)
    vol hn pn pd

private lemma no_box [GeometryTheory] (search : BoxGoal) (ready : Ready L)
    {s : Solution} (lifted : Lifted s L.a)
    {b : Box} (hb : b ∈ boxes) (h : box c T b = true) : False := by
  simp only [box, Bool.and_eq_true, formEq_iff] at h
  obtain ⟨⟨⟨test_B, b₂⟩, b₃⟩, form⟩ := h
  obtain ⟨hr, cols, vol⟩ := R.of_basis test_B
  rw [re_intCast, isMap.one] at vol
  apply Box.exclude search ready lifted hb cols
    (R.of_blocked hr (by decide) b₂) (R.of_blocked hr (by decide) b₃) vol
  apply PhysicalTheory.changeModel hr (relation hr) R.model
  have eq : b.A.cast.map re = b.A.cast := by simp [Form.cast, Form.map, re_intCast]
  simpa only [pull_eq, isMap.form_scale, isMap.pull, isMap.pow, eq, re_intCast] using form

private lemma eliminate [GeometryTheory] (search : BoxGoal) (ready : Ready L)
    {s : Solution} (lifted : Lifted s L.a)
    {cert : Cert} (h : method c cert = true) : False := by
  cases cert with
  | good => exact R.no_good ready h
  | obstruction => exact R.no_obstruction ready h
  | box =>
    rw [method, Option.any_eq_true] at h
    obtain ⟨b, hb, h⟩ := h
    exact R.no_box search ready lifted (List.mem_of_getElem? hb) h

end Realizes

theorem conclude [PhysicalTheory] [GeometryTheory]
    (search : BoxGoal) (candidate : CandidateGoal) (done : Verified)
    (s : Solution) : False := by
  obtain ⟨L', A, v, a, ready, lifted, model, hv, mem, eq⟩ := candidate s
  obtain ⟨cert, check⟩ := done a mem
  simp only [verify, Bool.and_eq_true] at check
  have ha : a.cast.map re = invs v := by
    simp [eq, InvData.cast, InvData.map, re_intCast]
  obtain ⟨_, R⟩ := realizes_select ready.vol model hv ha check.1
  exact R.eliminate search ready lifted check.2

end OAI.NumberTheory.Beal.Klein.Elimination

end
end

/- OAI/NumberTheory/Beal/Klein/Physical.lean -/
section
noncomputable section

namespace OAI.NumberTheory.Beal.Klein

open Phys

private lemma integral_j {L : Mat ℝ} {A : Form ℤ} {v}
    (vol : L.vol = 1) (m : Model L 1 A.cast) (hv : InL L v)
    (hq : IsZ (q v)) (hh : IsZ (h v)) (ht : IsZ (t v)) : IsZ (j v) := by
  obtain ⟨q',hq⟩ := hq
  obtain ⟨h',hh⟩ := hh
  obtain ⟨t',ht⟩ := ht
  obtain ⟨hk,_,hl⟩ := frameQ vol m hv
  obtain ⟨n,d,hd,hn⟩ := InQ.vol (X := ⟨v,k v,l v⟩) ⟨hv.inQ,hk,hl⟩ vol
  change j v * (d : ℝ) = n at hn
  have dvd : d ∣ n := by
    rw [← Int.pow_dvd_pow_iff two_ne_zero]
    use InvData.rhs q' h' t'
    apply Int.cast_injective (α := ℝ)
    rw [Int.cast_pow, ← hn, mul_pow, syzygy, Int.cast_mul, Int.cast_pow,
      (IsMap.intCast ℝ).rhs, hq, hh, ht, mul_comm]
  obtain ⟨z,rfl⟩ := dvd
  refine ⟨z,mul_right_cancel₀ (Int.cast_ne_zero.mpr hd) ?_⟩
  rw [hn, Int.cast_mul, mul_comm]

theorem physicalTheory : PhysicalTheory where
  syzygy := syzygy
  hom := hom
  upper := upper
  lower := lower
  mainVol := mainVol
  sideVol := sideVol
  mainModel := mainModel
  sideModel := sideModel
  eval _ := eval_model
  changeModel := changeModel
  frameQ := frameQ
  integral_j := integral_j

end OAI.NumberTheory.Beal.Klein

end
end

/- OAI/NumberTheory/Beal/Klein/Signature347.lean -/
section
namespace OAI.NumberTheory.Beal.Klein

theorem finite347 : HeightExclusion := by
  have := physicalTheory
  have := geometryTheory
  intro u v z eqn hu hv hz gcd ub vb zb
  exact Elimination.conclude Sieve.boxGoal (Initial.candidateGoal Sieve.siftGoal)
    Elimination.verified ⟨u, v, z, eqn, hu, hv, hz, gcd, ub, vb, zb⟩

end OAI.NumberTheory.Beal.Klein

end
