import Mathlib
import Conjectures.Goldbach.BealFourBox.K000
import Conjectures.Goldbach.BealFourBox.K001
import Conjectures.Goldbach.BealFourBox.K002
import Conjectures.Goldbach.BealFourBox.K004
import Conjectures.Goldbach.BealFourBox.K011

/-
SPDX-License-Identifier: Apache-2.0
OpenAI/math, d8a83e95f2784780115951f4e26343f0de305676.
Adapted for v4.36.0 by cyanseek; files listed below combined,
scopes and dependencies adjusted, explicit proofs and data.
See https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/LICENSE
-/

-- OAI.NumberTheory.Beal.Klein.LatticeConditions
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

-- OAI.NumberTheory.Beal.Klein.InitialGlobal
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

-- OAI.NumberTheory.Beal.Klein.InitialScan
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

-- OAI.NumberTheory.Beal.Klein.InitialLocal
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

-- OAI.NumberTheory.Beal.Klein.InitialRun
section
namespace OAI.NumberTheory.Beal.Klein.Initial
-- A specialization of the original flag calculation to Nat. The equality
-- below checks all signs, projections, and evaluation orders definitionally.
private def smallFlags (C : Config) (A : Form (R C.n)) (v : Vec (R C.n)) :
    Bool × Bool × Bool :=
  let x := v.x.val
  let y := v.y.val
  let z := v.z.val
  let nm := Nat.sub C.n 1
  let b := Nat.mul 2 (Nat.add (Nat.mul A.xxxy.val y) (Nat.mul A.xxxz.val z))
  let c := Nat.mul 3 (Nat.add (Nat.mul (Nat.add (Nat.mul A.xxyy.val y) (Nat.mul (Nat.mul 2 A.xxyz.val) z)) y) (Nat.mul (Nat.mul A.xxzz.val z) z))
  let d := Nat.mul 2 (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul A.xyyy.val y) (Nat.mul (Nat.mul 3 A.xyyz.val) z)) y) (Nat.mul (Nat.mul (Nat.mul 3 A.xyzz.val) z) z)) y) (Nat.mul (Nat.mul (Nat.mul A.xzzz.val z) z) z))
  let e := Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul A.yyyy.val y) (Nat.mul (Nat.mul 2 A.yyyz.val) z)) y) (Nat.mul (Nat.mul (Nat.mul 3 A.yyzz.val) z) z)) y) (Nat.mul (Nat.mul (Nat.mul (Nat.mul 2 A.yzzz.val) z) z) z)) y) (Nat.mul (Nat.mul (Nat.mul (Nat.mul A.zzzz.val z) z) z) z)
  let qv := Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul A.xxxx.val x) b) x) c) x) d) x) e
  let xxx := Nat.add (Nat.add (Nat.mul x (Nat.mul 2 A.xxxx.val)) (Nat.mul y A.xxxy.val)) (Nat.mul z A.xxxz.val)
  let xxy := Nat.add (Nat.add (Nat.mul x A.xxxy.val) (Nat.mul y A.xxyy.val)) (Nat.mul z A.xxyz.val)
  let xxz := Nat.add (Nat.add (Nat.mul x A.xxxz.val) (Nat.mul y A.xxyz.val)) (Nat.mul z A.xxzz.val)
  let xyy := Nat.add (Nat.add (Nat.mul x A.xxyy.val) (Nat.mul y A.xyyy.val)) (Nat.mul z A.xyyz.val)
  let xyz := Nat.add (Nat.add (Nat.mul x A.xxyz.val) (Nat.mul y A.xyyz.val)) (Nat.mul z A.xyzz.val)
  let xzz := Nat.add (Nat.add (Nat.mul x A.xxzz.val) (Nat.mul y A.xyzz.val)) (Nat.mul z A.xzzz.val)
  let yyy := Nat.add (Nat.add (Nat.mul x A.xyyy.val) (Nat.mul y (Nat.mul 2 A.yyyy.val))) (Nat.mul z A.yyyz.val)
  let yyz := Nat.add (Nat.add (Nat.mul x A.xyyz.val) (Nat.mul y A.yyyz.val)) (Nat.mul z A.yyzz.val)
  let yzz := Nat.add (Nat.add (Nat.mul x A.xyzz.val) (Nat.mul y A.yyzz.val)) (Nat.mul z A.yzzz.val)
  let zzz := Nat.add (Nat.add (Nat.mul x A.xzzz.val) (Nat.mul y A.yzzz.val)) (Nat.mul z (Nat.mul 2 A.zzzz.val))
  let hxx := Nat.add (Nat.add (Nat.mul x xxx) (Nat.mul y xxy)) (Nat.mul z xxz)
  let hxy := Nat.add (Nat.add (Nat.mul x xxy) (Nat.mul y xyy)) (Nat.mul z xyz)
  let hxz := Nat.add (Nat.add (Nat.mul x xxz) (Nat.mul y xyz)) (Nat.mul z xzz)
  let hyy := Nat.add (Nat.add (Nat.mul x xyy) (Nat.mul y yyy)) (Nat.mul z yyz)
  let hyz := Nat.add (Nat.add (Nat.mul x xyz) (Nat.mul y yyz)) (Nat.mul z yzz)
  let hzz := Nat.add (Nat.add (Nat.mul x xzz) (Nat.mul y yzz)) (Nat.mul z zzz)
  let sxx := Nat.add (Nat.mul hyy hzz) (Nat.mul nm (Nat.mul hyz hyz))
  let sxy := Nat.add (Nat.mul hyz hxz) (Nat.mul nm (Nat.mul hxy hzz))
  let sxz := Nat.add (Nat.mul hxy hyz) (Nat.mul nm (Nat.mul hyy hxz))
  let syx := Nat.add (Nat.mul hyz hxz) (Nat.mul nm (Nat.mul hzz hxy))
  let syy := Nat.add (Nat.mul hzz hxx) (Nat.mul nm (Nat.mul hxz hxz))
  let syz := Nat.add (Nat.mul hxz hxy) (Nat.mul nm (Nat.mul hyz hxx))
  let szx := Nat.add (Nat.mul hxy hyz) (Nat.mul nm (Nat.mul hxz hyy))
  let szy := Nat.add (Nat.mul hxz hxy) (Nat.mul nm (Nat.mul hxx hyz))
  let szz := Nat.add (Nat.mul hxx hyy) (Nat.mul nm (Nat.mul hxy hxy))
  let hv := Nat.mul nm (Nat.add (Nat.add (Nat.mul hxx sxx) (Nat.mul hxy sxy)) (Nat.mul hxz sxz))
  let gx := Nat.mul nm (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul sxx xxx) (Nat.mul sxy xxy)) (Nat.mul sxz xxz)) (Nat.add (Nat.add (Nat.mul syx xxy) (Nat.mul syy xyy)) (Nat.mul syz xyz))) (Nat.add (Nat.add (Nat.mul szx xxz) (Nat.mul szy xyz)) (Nat.mul szz xzz)))
  let ax := Nat.add (Nat.div gx 3) (Nat.mul (Nat.mod gx 3) 7)
  let gy := Nat.mul nm (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul sxx xxy) (Nat.mul sxy xyy)) (Nat.mul sxz xyz)) (Nat.add (Nat.add (Nat.mul syx xyy) (Nat.mul syy yyy)) (Nat.mul syz yyz))) (Nat.add (Nat.add (Nat.mul szx xyz) (Nat.mul szy yyz)) (Nat.mul szz yzz)))
  let ay := Nat.add (Nat.div gy 3) (Nat.mul (Nat.mod gy 3) 7)
  let gz := Nat.mul nm (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul sxx xxz) (Nat.mul sxy xyz)) (Nat.mul sxz xzz)) (Nat.add (Nat.add (Nat.mul syx xyz) (Nat.mul syy yyz)) (Nat.mul syz yzz))) (Nat.add (Nat.add (Nat.mul szx xzz) (Nat.mul szy yzz)) (Nat.mul szz zzz)))
  let az := Nat.add (Nat.div gz 3) (Nat.mul (Nat.mod gz 3) 7)
  let mbx := Nat.add (Nat.add (Nat.mul ax sxx) (Nat.mul ay sxy)) (Nat.mul az sxz)
  let mby := Nat.add (Nat.add (Nat.mul ax syx) (Nat.mul ay syy)) (Nat.mul az syz)
  let mbz := Nat.add (Nat.add (Nat.mul ax szx) (Nat.mul ay szy)) (Nat.mul az szz)
  let tv := Nat.add (Nat.add (Nat.mul ax mbx) (Nat.mul ay mby)) (Nat.mul az mbz)
  let idx := Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.mod qv C.n) C.n) (Nat.mod hv C.n)) C.k) (Nat.mod tv C.k)
  let ex := Nat.mod (Nat.add gx (Nat.mul nm (Nat.mul 3 ax))) C.n
  let ey := Nat.mod (Nat.add gy (Nat.mul nm (Nat.mul 3 ay))) C.n
  let ez := Nat.mod (Nat.add gz (Nat.mul nm (Nat.mul 3 az))) C.n
  let ok :=
    (Nat.beq ex 0 && Nat.beq ey 0 && Nat.beq ez 0) &&
    (zeroVec C.p v || C.mask.testBit idx)
  (ok, C.left.testBit idx, C.right.testBit idx)
set_option maxHeartbeats 8000000 in
private theorem smallFlags_eq (C : Config) (A : Form (R C.n)) :
    smallFlags C A = C.flags A := by
  funext v
  rfl

private theorem coded_inj (n : ℕ) :
    Function.Injective (List.map (fun d : Vec (R n) => (d.x.val, d.y.val, d.z.val))) := by
  apply List.map_injective_iff.mpr
  rintro ⟨⟨x⟩, ⟨y⟩, ⟨z⟩⟩ ⟨⟨a⟩, ⟨b⟩, ⟨c⟩⟩
  simp

private def job (C : Config) (d : Vec (R C.n)) : Bool :=
  (error d).zeroMod C.n && Config.survey (vectors C.n) (smallFlags C (tensor d))
    (fun v w => zeroVec C.p (v.cross w))

private def doneList (C : Config) : List (Vec (R C.n)) → Prop :=
  List.rec True (fun d _ rest => job C d = true ∧ rest)

private theorem cover (C : Config) (jobs : doneList C (keep (vectors C.n) C.relevant)) :
    C.check = true := by
  have go (l : List (Vec (R C.n))) (hl : doneList C l) : every l (job C) = true := by
    induction l with
    | nil => rfl
    | cons d l ih =>
      change job C d = true ∧ doneList C l at hl
      change (job C d && every l (job C)) = true
      rw [hl.1, ih hl.2]
      rfl
  have aux := go _ jobs
  rw [every_spec, keep_filter] at aux
  rw [Config.check, every_spec]
  intro d hd
  by_cases h : C.relevant d = true
  · have he := aux d (List.mem_filter.mpr ⟨hd,h⟩)
    unfold job at he
    rw [smallFlags_eq] at he
    simpa only [h, Bool.not_true, Bool.false_or, Config.scan] using he
  · simp [Bool.eq_false_iff.mpr h]
set_option maxHeartbeats 8000000 in
private theorem rows4 : keep (vectors c4.n) c4.relevant =
    [ ⟨⟨0⟩, ⟨3⟩, ⟨1⟩⟩,
      ⟨⟨1⟩, ⟨0⟩, ⟨1⟩⟩,
      ⟨⟨1⟩, ⟨1⟩, ⟨0⟩⟩,
      ⟨⟨1⟩, ⟨2⟩, ⟨1⟩⟩,
      ⟨⟨2⟩, ⟨3⟩, ⟨1⟩⟩,
      ⟨⟨3⟩, ⟨3⟩, ⟨0⟩⟩ ] := by
  apply coded_inj
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem run4_031 : job c4 ⟨⟨0⟩, ⟨3⟩, ⟨1⟩⟩ = true := by
  decide +kernel
set_option maxHeartbeats 4000000 in
private theorem run4_101 : job c4 ⟨⟨1⟩, ⟨0⟩, ⟨1⟩⟩ = true := by
  decide +kernel
set_option maxHeartbeats 4000000 in
private theorem run4_110 : job c4 ⟨⟨1⟩, ⟨1⟩, ⟨0⟩⟩ = true := by
  decide +kernel
set_option maxHeartbeats 4000000 in
private theorem run4_121 : job c4 ⟨⟨1⟩, ⟨2⟩, ⟨1⟩⟩ = true := by
  decide +kernel
set_option maxHeartbeats 4000000 in
private theorem run4_231 : job c4 ⟨⟨2⟩, ⟨3⟩, ⟨1⟩⟩ = true := by
  decide +kernel
set_option maxHeartbeats 4000000 in
private theorem run4_330 : job c4 ⟨⟨3⟩, ⟨3⟩, ⟨0⟩⟩ = true := by
  decide +kernel

private theorem checked4 : c4.check = true := by
  apply cover
  rw [rows4]
  exact ⟨run4_031,
    run4_101,
    run4_110,
    run4_121,
    run4_231,
    run4_330, True.intro⟩
set_option maxHeartbeats 8000000 in
private theorem rows5 : keep (vectors c5.n) c5.relevant =
    [ ⟨⟨0⟩, ⟨4⟩, ⟨1⟩⟩,
      ⟨⟨0⟩, ⟨4⟩, ⟨4⟩⟩,
      ⟨⟨1⟩, ⟨0⟩, ⟨1⟩⟩,
      ⟨⟨1⟩, ⟨0⟩, ⟨4⟩⟩,
      ⟨⟨1⟩, ⟨1⟩, ⟨0⟩⟩,
      ⟨⟨2⟩, ⟨2⟩, ⟨0⟩⟩,
      ⟨⟨2⟩, ⟨3⟩, ⟨1⟩⟩,
      ⟨⟨2⟩, ⟨3⟩, ⟨4⟩⟩,
      ⟨⟨3⟩, ⟨1⟩, ⟨1⟩⟩,
      ⟨⟨3⟩, ⟨1⟩, ⟨4⟩⟩,
      ⟨⟨3⟩, ⟨3⟩, ⟨0⟩⟩,
      ⟨⟨4⟩, ⟨2⟩, ⟨1⟩⟩,
      ⟨⟨4⟩, ⟨2⟩, ⟨4⟩⟩,
      ⟨⟨4⟩, ⟨4⟩, ⟨0⟩⟩ ] := by
  apply coded_inj
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem run5_041 : job c5 ⟨⟨0⟩, ⟨4⟩, ⟨1⟩⟩ = true := by
  decide +kernel
set_option maxHeartbeats 4000000 in
private theorem run5_044 : job c5 ⟨⟨0⟩, ⟨4⟩, ⟨4⟩⟩ = true := by
  decide +kernel
set_option maxHeartbeats 4000000 in
private theorem run5_101 : job c5 ⟨⟨1⟩, ⟨0⟩, ⟨1⟩⟩ = true := by
  decide +kernel
set_option maxHeartbeats 4000000 in
private theorem run5_104 : job c5 ⟨⟨1⟩, ⟨0⟩, ⟨4⟩⟩ = true := by
  decide +kernel
set_option maxHeartbeats 4000000 in
private theorem run5_110 : job c5 ⟨⟨1⟩, ⟨1⟩, ⟨0⟩⟩ = true := by
  decide +kernel
set_option maxHeartbeats 4000000 in
private theorem run5_220 : job c5 ⟨⟨2⟩, ⟨2⟩, ⟨0⟩⟩ = true := by
  decide +kernel
set_option maxHeartbeats 4000000 in
private theorem run5_231 : job c5 ⟨⟨2⟩, ⟨3⟩, ⟨1⟩⟩ = true := by
  decide +kernel
set_option maxHeartbeats 4000000 in
private theorem run5_234 : job c5 ⟨⟨2⟩, ⟨3⟩, ⟨4⟩⟩ = true := by
  decide +kernel
set_option maxHeartbeats 4000000 in
private theorem run5_311 : job c5 ⟨⟨3⟩, ⟨1⟩, ⟨1⟩⟩ = true := by
  decide +kernel
set_option maxHeartbeats 4000000 in
private theorem run5_314 : job c5 ⟨⟨3⟩, ⟨1⟩, ⟨4⟩⟩ = true := by
  decide +kernel
set_option maxHeartbeats 4000000 in
private theorem run5_330 : job c5 ⟨⟨3⟩, ⟨3⟩, ⟨0⟩⟩ = true := by
  decide +kernel
set_option maxHeartbeats 4000000 in
private theorem run5_421 : job c5 ⟨⟨4⟩, ⟨2⟩, ⟨1⟩⟩ = true := by
  decide +kernel
set_option maxHeartbeats 4000000 in
private theorem run5_424 : job c5 ⟨⟨4⟩, ⟨2⟩, ⟨4⟩⟩ = true := by
  decide +kernel
set_option maxHeartbeats 4000000 in
private theorem run5_440 : job c5 ⟨⟨4⟩, ⟨4⟩, ⟨0⟩⟩ = true := by
  decide +kernel

private theorem checked5 : c5.check = true := by
  apply cover
  rw [rows5]
  exact ⟨run5_041,
    run5_044,
    run5_101,
    run5_104,
    run5_110,
    run5_220,
    run5_231,
    run5_234,
    run5_311,
    run5_314,
    run5_330,
    run5_421,
    run5_424,
    run5_440, True.intro⟩
set_option maxHeartbeats 8000000 in
private theorem rows9 : keep (vectors c9.n) c9.relevant =
    [ ⟨⟨0⟩, ⟨2⟩, ⟨1⟩⟩,
      ⟨⟨0⟩, ⟨5⟩, ⟨1⟩⟩,
      ⟨⟨0⟩, ⟨8⟩, ⟨1⟩⟩,
      ⟨⟨1⟩, ⟨0⟩, ⟨1⟩⟩,
      ⟨⟨1⟩, ⟨1⟩, ⟨0⟩⟩,
      ⟨⟨1⟩, ⟨3⟩, ⟨1⟩⟩,
      ⟨⟨1⟩, ⟨4⟩, ⟨0⟩⟩,
      ⟨⟨1⟩, ⟨6⟩, ⟨1⟩⟩,
      ⟨⟨1⟩, ⟨7⟩, ⟨0⟩⟩,
      ⟨⟨2⟩, ⟨1⟩, ⟨1⟩⟩,
      ⟨⟨2⟩, ⟨4⟩, ⟨1⟩⟩,
      ⟨⟨2⟩, ⟨7⟩, ⟨1⟩⟩,
      ⟨⟨3⟩, ⟨2⟩, ⟨1⟩⟩,
      ⟨⟨3⟩, ⟨5⟩, ⟨1⟩⟩,
      ⟨⟨3⟩, ⟨8⟩, ⟨1⟩⟩,
      ⟨⟨4⟩, ⟨0⟩, ⟨7⟩⟩,
      ⟨⟨4⟩, ⟨3⟩, ⟨7⟩⟩,
      ⟨⟨4⟩, ⟨6⟩, ⟨7⟩⟩,
      ⟨⟨5⟩, ⟨1⟩, ⟨7⟩⟩,
      ⟨⟨5⟩, ⟨4⟩, ⟨7⟩⟩,
      ⟨⟨5⟩, ⟨7⟩, ⟨7⟩⟩,
      ⟨⟨6⟩, ⟨2⟩, ⟨1⟩⟩,
      ⟨⟨6⟩, ⟨5⟩, ⟨1⟩⟩,
      ⟨⟨6⟩, ⟨8⟩, ⟨1⟩⟩,
      ⟨⟨7⟩, ⟨0⟩, ⟨4⟩⟩,
      ⟨⟨7⟩, ⟨3⟩, ⟨4⟩⟩,
      ⟨⟨7⟩, ⟨6⟩, ⟨4⟩⟩,
      ⟨⟨8⟩, ⟨1⟩, ⟨4⟩⟩,
      ⟨⟨8⟩, ⟨2⟩, ⟨0⟩⟩,
      ⟨⟨8⟩, ⟨4⟩, ⟨4⟩⟩,
      ⟨⟨8⟩, ⟨5⟩, ⟨0⟩⟩,
      ⟨⟨8⟩, ⟨7⟩, ⟨4⟩⟩,
      ⟨⟨8⟩, ⟨8⟩, ⟨0⟩⟩ ] := by
  apply coded_inj
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem run9_021 : job c9 ⟨⟨0⟩, ⟨2⟩, ⟨1⟩⟩ = true := by
  decide +kernel
set_option maxHeartbeats 4000000 in
private theorem run9_051 : job c9 ⟨⟨0⟩, ⟨5⟩, ⟨1⟩⟩ = true := by
  decide +kernel
set_option maxHeartbeats 4000000 in
private theorem run9_081 : job c9 ⟨⟨0⟩, ⟨8⟩, ⟨1⟩⟩ = true := by
  decide +kernel
set_option maxHeartbeats 4000000 in
private theorem run9_101 : job c9 ⟨⟨1⟩, ⟨0⟩, ⟨1⟩⟩ = true := by
  decide +kernel
set_option maxHeartbeats 4000000 in
private theorem run9_110 : job c9 ⟨⟨1⟩, ⟨1⟩, ⟨0⟩⟩ = true := by
  decide +kernel
set_option maxHeartbeats 4000000 in
private theorem run9_131 : job c9 ⟨⟨1⟩, ⟨3⟩, ⟨1⟩⟩ = true := by
  decide +kernel
set_option maxHeartbeats 4000000 in
private theorem run9_140 : job c9 ⟨⟨1⟩, ⟨4⟩, ⟨0⟩⟩ = true := by
  decide +kernel
set_option maxHeartbeats 4000000 in
private theorem run9_161 : job c9 ⟨⟨1⟩, ⟨6⟩, ⟨1⟩⟩ = true := by
  decide +kernel
set_option maxHeartbeats 4000000 in
private theorem run9_170 : job c9 ⟨⟨1⟩, ⟨7⟩, ⟨0⟩⟩ = true := by
  decide +kernel
set_option maxHeartbeats 4000000 in
private theorem run9_211 : job c9 ⟨⟨2⟩, ⟨1⟩, ⟨1⟩⟩ = true := by
  decide +kernel
set_option maxHeartbeats 4000000 in
private theorem run9_241 : job c9 ⟨⟨2⟩, ⟨4⟩, ⟨1⟩⟩ = true := by
  decide +kernel
set_option maxHeartbeats 4000000 in
private theorem run9_271 : job c9 ⟨⟨2⟩, ⟨7⟩, ⟨1⟩⟩ = true := by
  decide +kernel
set_option maxHeartbeats 4000000 in
private theorem run9_321 : job c9 ⟨⟨3⟩, ⟨2⟩, ⟨1⟩⟩ = true := by
  decide +kernel
set_option maxHeartbeats 4000000 in
private theorem run9_351 : job c9 ⟨⟨3⟩, ⟨5⟩, ⟨1⟩⟩ = true := by
  decide +kernel
set_option maxHeartbeats 4000000 in
private theorem run9_381 : job c9 ⟨⟨3⟩, ⟨8⟩, ⟨1⟩⟩ = true := by
  decide +kernel
set_option maxHeartbeats 4000000 in
private theorem run9_407 : job c9 ⟨⟨4⟩, ⟨0⟩, ⟨7⟩⟩ = true := by
  decide +kernel
set_option maxHeartbeats 4000000 in
private theorem run9_437 : job c9 ⟨⟨4⟩, ⟨3⟩, ⟨7⟩⟩ = true := by
  decide +kernel
set_option maxHeartbeats 4000000 in
private theorem run9_467 : job c9 ⟨⟨4⟩, ⟨6⟩, ⟨7⟩⟩ = true := by
  decide +kernel
set_option maxHeartbeats 4000000 in
private theorem run9_517 : job c9 ⟨⟨5⟩, ⟨1⟩, ⟨7⟩⟩ = true := by
  decide +kernel
set_option maxHeartbeats 4000000 in
private theorem run9_547 : job c9 ⟨⟨5⟩, ⟨4⟩, ⟨7⟩⟩ = true := by
  decide +kernel
set_option maxHeartbeats 4000000 in
private theorem run9_577 : job c9 ⟨⟨5⟩, ⟨7⟩, ⟨7⟩⟩ = true := by
  decide +kernel
set_option maxHeartbeats 4000000 in
private theorem run9_621 : job c9 ⟨⟨6⟩, ⟨2⟩, ⟨1⟩⟩ = true := by
  decide +kernel
set_option maxHeartbeats 4000000 in
private theorem run9_651 : job c9 ⟨⟨6⟩, ⟨5⟩, ⟨1⟩⟩ = true := by
  decide +kernel
set_option maxHeartbeats 4000000 in
private theorem run9_681 : job c9 ⟨⟨6⟩, ⟨8⟩, ⟨1⟩⟩ = true := by
  decide +kernel
set_option maxHeartbeats 4000000 in
private theorem run9_704 : job c9 ⟨⟨7⟩, ⟨0⟩, ⟨4⟩⟩ = true := by
  decide +kernel
set_option maxHeartbeats 4000000 in
private theorem run9_734 : job c9 ⟨⟨7⟩, ⟨3⟩, ⟨4⟩⟩ = true := by
  decide +kernel
set_option maxHeartbeats 4000000 in
private theorem run9_764 : job c9 ⟨⟨7⟩, ⟨6⟩, ⟨4⟩⟩ = true := by
  decide +kernel
set_option maxHeartbeats 4000000 in
private theorem run9_814 : job c9 ⟨⟨8⟩, ⟨1⟩, ⟨4⟩⟩ = true := by
  decide +kernel
set_option maxHeartbeats 4000000 in
private theorem run9_820 : job c9 ⟨⟨8⟩, ⟨2⟩, ⟨0⟩⟩ = true := by
  decide +kernel
set_option maxHeartbeats 4000000 in
private theorem run9_844 : job c9 ⟨⟨8⟩, ⟨4⟩, ⟨4⟩⟩ = true := by
  decide +kernel
set_option maxHeartbeats 4000000 in
private theorem run9_850 : job c9 ⟨⟨8⟩, ⟨5⟩, ⟨0⟩⟩ = true := by
  decide +kernel
set_option maxHeartbeats 4000000 in
private theorem run9_874 : job c9 ⟨⟨8⟩, ⟨7⟩, ⟨4⟩⟩ = true := by
  decide +kernel
set_option maxHeartbeats 4000000 in
private theorem run9_880 : job c9 ⟨⟨8⟩, ⟨8⟩, ⟨0⟩⟩ = true := by
  decide +kernel

private theorem checked9 : c9.check = true := by
  apply cover
  rw [rows9]
  exact ⟨run9_021,
    run9_051,
    run9_081,
    run9_101,
    run9_110,
    run9_131,
    run9_140,
    run9_161,
    run9_170,
    run9_211,
    run9_241,
    run9_271,
    run9_321,
    run9_351,
    run9_381,
    run9_407,
    run9_437,
    run9_467,
    run9_517,
    run9_547,
    run9_577,
    run9_621,
    run9_651,
    run9_681,
    run9_704,
    run9_734,
    run9_764,
    run9_814,
    run9_820,
    run9_844,
    run9_850,
    run9_874,
    run9_880, True.intro⟩

theorem checked : Checked := ⟨checked4, checked5, checked9⟩
end OAI.NumberTheory.Beal.Klein.Initial
end

-- OAI.NumberTheory.Beal.Klein.Initial
section
namespace OAI.NumberTheory.Beal.Klein.Initial
theorem candidateGoal [PhysicalTheory] [GeometryTheory] : SiftGoal → CandidateGoal :=
  candidate_of_local (local_of_checked checked)
end OAI.NumberTheory.Beal.Klein.Initial
end
