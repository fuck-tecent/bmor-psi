import Mathlib
import Conjectures.Goldbach.BealFourBox.K000
import Conjectures.Goldbach.BealFourBox.K002

/-
SPDX-License-Identifier: Apache-2.0
OpenAI/math, d8a83e95f2784780115951f4e26343f0de305676.
Adapted for v4.36.0 by cyanseek; files listed below combined,
scopes and dependencies adjusted, explicit proofs and data.
See https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/LICENSE
-/

-- OAI.NumberTheory.Beal.Klein.Linear
-- Copyright (c) 2026 Sophie Morel. All rights reserved.
-- Authors: Sophie Morel
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Klein
open scoped Classical
variable {R S : Type}
namespace Vec
@[simp] theorem map_x (f : R → S) (v : Vec R) : (v.map f).x = f v.x := rfl
@[simp] lemma map_y (f : R → S) (v : Vec R) : (v.map f).y = f v.y := rfl
@[simp] lemma map_z (f : R → S) (v : Vec R) : (v.map f).z = f v.z := rfl
@[simp] lemma cast_x [IntCast R] (v : Vec ℤ) : (v.cast : Vec R).x = (v.x : R) := rfl
@[simp] lemma cast_y [IntCast R] (v : Vec ℤ) : (v.cast : Vec R).y = (v.y : R) := rfl
@[simp] lemma cast_z [IntCast R] (v : Vec ℤ) : (v.cast : Vec R).z = (v.z : R) := rfl
@[simp] lemma zero_x [Zero R] : (0 : Vec R).x = 0 := rfl
@[simp] lemma zero_y [Zero R] : (0 : Vec R).y = 0 := rfl
@[simp] lemma zero_z [Zero R] : (0 : Vec R).z = 0 := rfl
@[simp] lemma neg_x [Neg R] (v : Vec R) : (-v).x = -v.x := rfl
@[simp] lemma neg_y [Neg R] (v : Vec R) : (-v).y = -v.y := rfl
@[simp] lemma neg_z [Neg R] (v : Vec R) : (-v).z = -v.z := rfl
@[simp] lemma add_x [Add R] (u v : Vec R) : (u + v).x = u.x + v.x := rfl
@[simp] lemma add_y [Add R] (u v : Vec R) : (u + v).y = u.y + v.y := rfl
@[simp] lemma add_z [Add R] (u v : Vec R) : (u + v).z = u.z + v.z := rfl
@[simp] lemma sub_x [Sub R] (u v : Vec R) : (u - v).x = u.x - v.x := rfl
@[simp] lemma sub_y [Sub R] (u v : Vec R) : (u - v).y = u.y - v.y := rfl
@[simp] lemma sub_z [Sub R] (u v : Vec R) : (u - v).z = u.z - v.z := rfl
@[simp] lemma scale_x [Mul R] (r : R) (v : Vec R) : (v.scale r).x = r * v.x := rfl
@[simp] lemma scale_y [Mul R] (r : R) (v : Vec R) : (v.scale r).y = r * v.y := rfl
@[simp] lemma scale_z [Mul R] (r : R) (v : Vec R) : (v.scale r).z = r * v.z := rfl
@[simp] lemma e1_x [Zero R] [One R] : (e1 : Vec R).x = 1 := rfl
@[simp] lemma e1_y [Zero R] [One R] : (e1 : Vec R).y = 0 := rfl
@[simp] lemma e1_z [Zero R] [One R] : (e1 : Vec R).z = 0 := rfl
@[simp] lemma e2_x [Zero R] [One R] : (e2 : Vec R).x = 0 := rfl
@[simp] lemma e2_y [Zero R] [One R] : (e2 : Vec R).y = 1 := rfl
@[simp] lemma e2_z [Zero R] [One R] : (e2 : Vec R).z = 0 := rfl
@[simp] lemma e3_x [Zero R] [One R] : (e3 : Vec R).x = 0 := rfl
@[simp] lemma e3_y [Zero R] [One R] : (e3 : Vec R).y = 0 := rfl
@[simp] lemma e3_z [Zero R] [One R] : (e3 : Vec R).z = 1 := rfl
instance [AddCommGroup R] : AddCommGroup (Vec R) := by
  refine { add_assoc := ?_, add_zero := ?_, add_comm := ?_,
           zero_add := ?_, neg_add_cancel := ?_, sub_eq_add_neg := ?_,
           nsmul := nsmulRec, zsmul := zsmulRec }
  · intro a b c; apply Vec.ext <;> simp [add_assoc]
  all_goals intros; apply Vec.ext <;> simp [add_comm, sub_eq_add_neg]
variable [CommRing R]
lemma scale_scale (r s : R) (v : Vec R) : (v.scale s).scale r = v.scale (r * s) := by
  apply Vec.ext <;> simp [mul_assoc]
@[simp] lemma one_scale (v : Vec R) : v.scale 1 = v := by apply Vec.ext <;> simp
@[simp] lemma zero_scale (v : Vec R) : v.scale 0 = 0 := by apply Vec.ext <;> simp
@[simp] lemma scale_zero (r : R) : scale r 0 = 0 := by apply Vec.ext <;> simp
lemma add_scale (r s : R) (v : Vec R) : v.scale (r + s) = v.scale r + v.scale s := by
  apply Vec.ext <;> simp [add_mul]
lemma scale_add (r : R) (u v : Vec R) : (u + v).scale r = u.scale r + v.scale r := by
  apply Vec.ext <;> simp [mul_add]
lemma neg_scale (r : R) (v : Vec R) : v.scale (-r) = -(v.scale r) := by apply Vec.ext <;> simp
lemma dot_comm (u v : Vec R) : u.dot v = v.dot u := by unfold dot; ring
@[simp] lemma zero_dot (w : Vec R) : (0 : Vec R).dot w = 0 := by
  simp [dot]
lemma add_dot (u v w : Vec R) : (u + v).dot w = u.dot w + v.dot w := by
  simp [dot]
  ring
lemma scale_dot (r : R) (u w : Vec R) : (u.scale r).dot w = r * (u.dot w) := by
  simp [dot]
  ring
lemma neg_dot (u w : Vec R) : (-u).dot w = -(u.dot w) := by
  simp [dot]
  ring
@[simp] lemma dot_zero (w : Vec R) : w.dot 0 = 0 := by
  simp [dot]
lemma dot_add (u v w : Vec R) : w.dot (u + v) = w.dot u + w.dot v := by
  simp [dot]
  ring
lemma dot_scale (r : R) (u w : Vec R) : w.dot (u.scale r) = r * (w.dot u) := by
  simp [dot]
  ring
lemma dot_neg (u w : Vec R) : w.dot (-u) = -(w.dot u) := by
  simp [dot]
  ring
@[simp] lemma zero_cross (w : Vec R) : (0 : Vec R).cross w = 0 := by
  apply Vec.ext <;> simp [cross]
lemma add_cross (u v w : Vec R) : (u + v).cross w = u.cross w + v.cross w := by
  apply Vec.ext <;> simp [cross] <;> ring
lemma scale_cross (r : R) (u w : Vec R) : (u.scale r).cross w = (u.cross w).scale r := by
  apply Vec.ext <;> simp [cross] <;> ring
lemma neg_cross (u w : Vec R) : (-u).cross w = -(u.cross w) := by
  apply Vec.ext <;> simp [cross] <;> ring
@[simp] lemma cross_zero (w : Vec R) : w.cross 0 = 0 := by
  apply Vec.ext <;> simp [cross]
lemma cross_add (u v w : Vec R) : w.cross (u + v) = w.cross u + w.cross v := by
  apply Vec.ext <;> simp [cross] <;> ring
lemma cross_scale (r : R) (u w : Vec R) : w.cross (u.scale r) = (w.cross u).scale r := by
  apply Vec.ext <;> simp [cross] <;> ring
lemma cross_neg (u w : Vec R) : w.cross (-u) = -(w.cross u) := by
  apply Vec.ext <;> simp [cross] <;> ring
lemma cross_anticomm (u v : Vec R) : -(u.cross v) = v.cross u := by
  apply Vec.ext <;> simp [cross] <;> ring
@[simp] lemma cross_self (v : Vec R) : v.cross v = 0 := by
  apply Vec.ext <;> simp [cross, mul_comm]
lemma dot_cross_rotate (u v w : Vec R) : u.dot (v.cross w) = v.dot (w.cross u) := by
  simp only [dot, cross]
  ring
@[simp] lemma dot_self_cross (u v : Vec R) : u.dot (u.cross v) = 0 := by
  rw [dot_cross_rotate, dot_cross_rotate, cross_self, dot_zero]
@[simp] lemma dot_cross_self (u v : Vec R) : v.dot (u.cross v) = 0 := by
  rw [dot_cross_rotate, cross_self, dot_zero]
lemma cross_cross (u v w : Vec R) :
    u.cross (v.cross w) = v.scale (u.dot w) - w.scale (u.dot v) := by
  apply Vec.ext <;> simp [dot, cross] <;> ring
lemma sq_scale (r : R) (v : Vec R) : (v.scale r).sq = r^2 * v.sq := by
  unfold sq
  rw [scale_dot, dot_scale]
  ring
lemma sq_cross (u v : Vec R) : (u.cross v).sq = u.sq * v.sq - (u.dot v)^2 := by
  simp only [sq, dot, cross]
  ring
end Vec
namespace Mat
@[simp] lemma map_a (f : R → S) (A : Mat R) : (A.map f).a = A.a.map f := rfl
@[simp] lemma map_b (f : R → S) (A : Mat R) : (A.map f).b = A.b.map f := rfl
@[simp] lemma map_c (f : R → S) (A : Mat R) : (A.map f).c = A.c.map f := rfl
@[simp] lemma cast_a [IntCast R] (A : Mat ℤ) : (A.cast : Mat R).a = A.a.cast := rfl
@[simp] lemma cast_b [IntCast R] (A : Mat ℤ) : (A.cast : Mat R).b = A.b.cast := rfl
@[simp] lemma cast_c [IntCast R] (A : Mat ℤ) : (A.cast : Mat R).c = A.c.cast := rfl
@[simp] lemma one_a [Zero R] [One R] : (1 : Mat R).a = .e1 := rfl
@[simp] lemma one_b [Zero R] [One R] : (1 : Mat R).b = .e2 := rfl
@[simp] lemma one_c [Zero R] [One R] : (1 : Mat R).c = .e3 := rfl
@[simp] lemma add_a [Add R] (A B : Mat R) : (A + B).a = A.a + B.a := rfl
@[simp] lemma add_b [Add R] (A B : Mat R) : (A + B).b = A.b + B.b := rfl
@[simp] lemma add_c [Add R] (A B : Mat R) : (A + B).c = A.c + B.c := rfl
@[simp] lemma mul_a [Add R] [Mul R] (A B : Mat R) : (A * B).a = A.mulVec B.a := rfl
@[simp] lemma mul_b [Add R] [Mul R] (A B : Mat R) : (A * B).b = A.mulVec B.b := rfl
@[simp] lemma mul_c [Add R] [Mul R] (A B : Mat R) : (A * B).c = A.mulVec B.c := rfl
@[simp] lemma scale_a [Mul R] (r : R) (A : Mat R) : (A.scale r).a = A.a.scale r := rfl
@[simp] lemma scale_b [Mul R] (r : R) (A : Mat R) : (A.scale r).b = A.b.scale r := rfl
@[simp] lemma scale_c [Mul R] (r : R) (A : Mat R) : (A.scale r).c = A.c.scale r := rfl
@[simp] lemma transpose_transpose (A : Mat R) : A.transpose.transpose = A := rfl
lemma transpose_scale [Mul R] (r : R) (A : Mat R) :
    (A.scale r).transpose = A.transpose.scale r := rfl
@[simp] lemma transpose_one [Zero R] [One R] : (1 : Mat R).transpose = 1 := rfl
lemma adj_transpose [CommRing R] (A : Mat R) :
    A.transpose.adj = A.adj.transpose := by
  apply Mat.ext <;> apply Vec.ext <;> simp [adj, transpose, Vec.cross, mul_comm]
variable [CommRing R]
@[simp] lemma one_mulVec (v : Vec R) : (1 : Mat R).mulVec v = v := by
  apply Vec.ext <;> simp [mulVec]
@[simp] lemma mulVec_zero (A : Mat R) : A.mulVec 0 = 0 := by simp [mulVec]
@[simp] lemma mulVec_e1 (A : Mat R) : A.mulVec .e1 = A.a := by simp [mulVec]
@[simp] lemma mulVec_e2 (A : Mat R) : A.mulVec .e2 = A.b := by simp [mulVec]
@[simp] lemma mulVec_e3 (A : Mat R) : A.mulVec .e3 = A.c := by simp [mulVec]
lemma mulVec_add (A : Mat R) (u v : Vec R) : A.mulVec (u + v) = A.mulVec u + A.mulVec v := by
  apply Vec.ext <;> simp [mulVec] <;> ring
lemma add_mulVec (A B : Mat R) (v : Vec R) : (A + B).mulVec v = A.mulVec v + B.mulVec v := by
  apply Vec.ext <;> simp [mulVec] <;> ring
lemma mulVec_neg (A : Mat R) (v : Vec R) : A.mulVec (-v) = -A.mulVec v := by
  apply Vec.ext <;> simp [mulVec] <;> ring
lemma mulVec_sub (A : Mat R) (u v : Vec R) : A.mulVec (u - v) = A.mulVec u - A.mulVec v := by
  simp only [sub_eq_add_neg, mulVec_add, mulVec_neg]
lemma mulVec_scale (A : Mat R) (r : R) (v : Vec R) :
    A.mulVec (v.scale r) = (A.mulVec v).scale r := by
  apply Vec.ext <;> simp [mulVec] <;> ring
lemma scale_mulVec (A : Mat R) (r : R) (v : Vec R) :
    (A.scale r).mulVec v = (A.mulVec v).scale r := by
  apply Vec.ext <;> simp [mulVec] <;> ring
lemma mulVec_mulVec (A B : Mat R) (v : Vec R) : A.mulVec (B.mulVec v) = (A * B).mulVec v := by
  conv => lhs; rhs; rw [mulVec]
  conv => rhs; rw [mulVec]
  simp only [mulVec_add, mulVec_scale, mul_a, mul_b, mul_c]
instance : Monoid (Mat R) where
  one_mul _ := by apply Mat.ext <;> simp
  mul_one _ := by apply Mat.ext <;> simp
  mul_assoc _ _ _ := by apply Mat.ext <;> simp [mulVec_mulVec]
lemma scale_mul (A B : Mat R) (r : R) : A.scale r * B = (A * B).scale r := by
  apply Mat.ext <;> simp [scale_mulVec]
lemma mul_scale (A B : Mat R) (r : R) : A * B.scale r = (A * B).scale r := by
  apply Mat.ext <;> simp [mulVec_scale]
@[simp] lemma one_scale (A : Mat R) : A.scale 1 = A := by apply Mat.ext <;> simp
lemma scale_scale (r s : R) (A : Mat R) : (A.scale s).scale r = A.scale (r * s) := by
  apply Mat.ext <;> simp [Vec.scale_scale]
lemma dot_mulVec (A : Mat R) (u v : Vec R) :
    u.dot (A.mulVec v) = (A.transpose.mulVec u).dot v := by
  simp [Vec.dot, mulVec, transpose]
  ring
lemma transpose_mulVec (A : Mat R) (v : Vec R) :
    A.transpose.mulVec v = ⟨A.a.dot v, A.b.dot v, A.c.dot v⟩ := by
  apply Vec.ext <;> simp [Vec.dot, mulVec, transpose, mul_comm]
lemma transpose_mul (A B : Mat R) :
    (A * B).transpose = B.transpose * A.transpose := by
  apply Mat.ext <;> apply Vec.ext <;> simp [mulVec, transpose, mul_comm]
@[simp] lemma det_one : det (1 : Mat R) = 1 := by simp [det, Vec.dot, Vec.cross]
@[simp] lemma det_transpose (A : Mat R) : A.transpose.det = A.det := by
  simp only [transpose, det, Vec.dot, Vec.cross]
  ring
lemma det_scale (A : Mat R) (r : R) : (A.scale r).det = r^3 * A.det := by
  simp [det, Vec.scale_dot, Vec.dot_scale, Vec.scale_cross, Vec.cross_scale]
  ring
lemma adj_scale (A : Mat R) (r : R) : (A.scale r).adj = A.adj.scale (r^2) := by
  simp [adj, Vec.scale_cross, Vec.cross_scale, Vec.scale_scale, pow_two, ← transpose_scale]
  rfl
lemma adj_mul_self (A : Mat R) : A.adj * A = scale A.det 1 := by
  have h₁ := Vec.dot_cross_rotate A.a A.b A.c
  have h₂ := Vec.dot_cross_rotate A.c A.a A.b
  apply Mat.ext <;> apply Vec.ext <;> simp [adj, det, transpose_mulVec, Vec.dot_comm (Vec.cross _ _), ← h₁, h₂]
lemma mul_adj_self (A : Mat R) : A * A.adj = scale A.det 1 := by
  simpa only [adj_transpose, transpose_mul, transpose_transpose, det_transpose,
    transpose_scale, transpose_one] using congrArg transpose (adj_mul_self A.transpose)
set_option maxHeartbeats 600000 in
lemma mulVec_cross (A : Mat R) (u v : Vec R) :
    (A.mulVec u).cross (A.mulVec v) = A.adj.transpose.mulVec (u.cross v) := by
  apply Vec.ext <;> simp [adj, mulVec, Vec.cross] <;> ring
lemma adj_mul (A B : Mat R) : (A * B).adj = B.adj * A.adj := by
  apply Function.LeftInverse.injective transpose_transpose
  rw [transpose_mul, adj, transpose_transpose]
  conv => rhs; rhs; rw [adj, transpose_transpose]
  apply Mat.ext <;> simp [mulVec_cross]
lemma det_mul (A B : Mat R) : (A * B).det = A.det * B.det := by
  rw [det, mul_a, mul_b, mul_c, mulVec_cross, dot_mulVec, transpose_transpose, mulVec_mulVec,
    adj_mul_self, scale_mulVec, one_mulVec, Vec.scale_dot]
  rfl
end Mat
end OAI.NumberTheory.Beal.Klein
end
end
end

-- OAI.NumberTheory.Beal.Klein.Lattice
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
  exact ⟨x+y, congrArg L.mulVec (by apply Vec.ext <;> simp)⟩
lemma InL.scale (hu : InL L u) (n : ℤ) : InL L (u.scale (n:ℝ)) := by
  obtain ⟨x,rfl⟩ := hu
  rw [← mulVec_scale]
  exact ⟨x.scale n, congrArg L.mulVec (by apply Vec.ext <;> simp)⟩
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
