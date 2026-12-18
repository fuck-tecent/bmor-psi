import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.Patterns
import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.Primitive
import Mathlib.NumberTheory.FLT.Three

/-
Adapted from helpscott/erdos-672-lean d0ccc2c54899f5123578501929eca24dfcf9ae2e
(Next672 and Step672; parts adapt openai/math d8a83e95f2784780115951f4e26343f0de305676, Apache-2.0,
and herakles-dev/erdos672-four-squares-lean 68adec55180c6103ac5511a5c91c84b25a5044f9, Apache-2.0).
SPDX-License-Identifier: Apache-2.0
Changes for Goldbach: port to v4.36.0, merge modules, use the accepted Oai14Beal modules.
-/

section

noncomputable section
namespace Next672

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 100000 in
structure Anchored (q n t : ℕ) (B D : ℤ) : Prop where
  pos : 0 < B
  bound : t ≤ n
  root : ∃ z : ℤ, z ≠ 0 ∧ (indexFac n t : ℤ)*B = z^q
  along : ∀ h : ℤ, h ≠ 0 → -6 ≤ h → h ≤ 6 → -(t:ℤ) ≤ h → h ≤ (n:ℤ)-t →
    ∃ x : ℤ, x ≠ 0 ∧ 0 < h*x^q ∧ h*x^q = B+h*D

namespace AP
variable (P : AP)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 100000 in
lemma cast_at {t i : ℕ} {h : ℤ} (e : (i:ℤ) = t+h) :
    (P.term i:ℤ) = P.term t + h*P.d := by
  rw [term,term];push_cast;rw [e];ring

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 100000 in
theorem anchored {q t : ℕ} (hw : P.IsPower q) (hp : P.Pattern q t)
    (ht : t ≤ P.n) (hq : 3 ≤ q) (ho : Odd q) :
    Anchored q P.n t (P.term t) P.d := by
  have a := P.term_pos t
  refine ⟨by exact_mod_cast a,ht,?_,?_⟩
  · obtain ⟨z,hz⟩ := P.central hw hp ht
    have e : 0 < z^q := hz ▸ Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos t)
      (Nat.factorial_pos (P.n-t))) a
    have nz : z ≠ 0 := by
      intro h
      rw [h,zero_pow (by omega)] at e
      omega
    exact ⟨z,by exact_mod_cast nz,by exact_mod_cast hz⟩
  · intro h ne lo hi l r
    let i := ((t:ℤ)+h).toNat
    have eq : (i:ℤ) = t+h := Int.toNat_of_nonneg (by omega)
    have bd : i ≤ P.n := by omega
    have lt : gap i t < 2^q :=
      (show gap i t < 2^3 by unfold gap;omega).trans_le (Nat.pow_le_pow_right (by decide) hq)
    obtain ⟨y,ey⟩ := P.off_centre hw hp ht bd (by omega) lt
    have pos : (0:ℤ)<P.term i := by exact_mod_cast P.term_pos i
    have ee : (P.term i:ℤ) = (gap i t:ℤ)*(y:ℤ)^q := by exact_mod_cast ey
    have yn : (y:ℤ) ≠ 0 := by
      intro z;rw [z,zero_pow (by omega),mul_zero] at ee
      omega
    rcases lt_or_gt_of_ne ne with hn|hp
    · refine ⟨-(y:ℤ),neg_ne_zero.mpr yn,?_⟩
      rw [ho.neg_pow,mul_neg,← neg_mul,show -h=(gap i t:ℤ) by unfold gap;omega,←ee]
      exact ⟨pos,P.cast_at eq⟩
    · refine ⟨y,yn,?_⟩
      have d : (gap i t:ℤ)=h := by unfold gap;omega
      rw [d] at ee
      rw [←ee]
      exact ⟨pos,P.cast_at eq⟩

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 100000 in
theorem pure_impossible {q t : ℕ} (hw : P.IsPower q) (hp : P.Pattern q t)
    (ht : P.n < t) (hq : 0 < q) (no : NoTriple q) : False := by
  have hn := P.hn
  have root (i : ℕ) (hi : i ≤ P.n) : ∃ y : ℤ, y ≠ 0 ∧ y^q = P.term i := by
    obtain ⟨y,hy⟩ := P.all_pure hw hp ht hi
    have pos := P.term_pos i
    have e : y ≠ 0 := by
      intro bad
      rw [bad,zero_pow hq.ne'] at hy;omega
    exact ⟨y,by exact_mod_cast e,by exact_mod_cast hy.symm⟩
  obtain ⟨x,nx,hx⟩ := root 0 (by omega)
  obtain ⟨y,ny,hy⟩ := root 2 (by omega)
  obtain ⟨z,nz,hz⟩ := root 1 (by omega)
  apply no x y z nx ny nz
  · rw [hx,hy];unfold term;have := P.hd;omega
  · rw [hx,hy,hz];unfold term;push_cast;ring
end AP

namespace Anchored

variable {q n t : ℕ} {B D : ℤ}
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 100000 in
theorem reverse (a : Anchored q n t B D) (ho : Odd q) :
    Anchored q n (n-t) B (-D) := by
  have h := a.bound
  refine ⟨a.pos,by omega,?_,?_⟩
  · rw [show indexFac n (n-t) = indexFac n t by unfold indexFac;rw [Nat.sub_sub_self h,mul_comm]]
    exact a.root
  · intro i ne lo hi l r
    obtain ⟨x,nx,pos,eq⟩ := a.along (-i) (by omega) (by omega) (by omega) (by omega) (by omega)
    refine ⟨-x,neg_ne_zero.mpr nx,?_⟩
    rw [ho.neg_pow,mul_neg,←neg_mul,mul_neg,←neg_mul i D]
    exact ⟨pos,eq⟩

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 100000 in
theorem harmonic (a : Anchored q n t B D) (no : NoTriple q) :
    n-t < 6 ∧ (t < 2 ∨ n-t < 4) ∧ (t < 3 ∨ n-t < 3) := by
  have b := a.pos
  have hn := a.bound
  refine ⟨?_,?_,?_⟩
  · by_contra! e
    obtain ⟨x,hx,_,ex⟩ := a.along 2 (by decide) (by decide) (by decide) (by omega) (by omega)
    obtain ⟨y,hy,_,ey⟩ := a.along 6 (by decide) (by decide) (by decide) (by omega) (by omega)
    obtain ⟨z,hz,_,ez⟩ := a.along 3 (by decide) (by decide) (by decide) (by omega) (by omega)
    exact no x y z hx hy hz (by omega) (by omega)
  · by_contra! e
    obtain ⟨x,hx,_,ex⟩ := a.along (-2) (by decide) (by decide) (by decide) (by omega) (by omega)
    obtain ⟨y,hy,_,ey⟩ := a.along 1 (by decide) (by decide) (by decide) (by omega) (by omega)
    obtain ⟨z,hz,_,ez⟩ := a.along 4 (by decide) (by decide) (by decide) (by omega) (by omega)
    exact no x y z hx hy hz (by omega) (by omega)
  · by_contra! e
    obtain ⟨x,hx,_,ex⟩ := a.along (-3) (by decide) (by decide) (by decide) (by omega) (by omega)
    obtain ⟨y,hy,_,ey⟩ := a.along 1 (by decide) (by decide) (by decide) (by omega) (by omega)
    obtain ⟨z,hz,_,ez⟩ := a.along 3 (by decide) (by decide) (by decide) (by omega) (by omega)
    exact no x y z hx hy hz (by omega) (by omega)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 100000 in
theorem orient (a : Anchored q n t B D) (ho : Odd q) :
    ∃ t' : ℕ, ∃ D' : ℤ, 2*t' ≤ n ∧ Anchored q n t' B D' := by
  rcases le_or_gt (2*t) n with h|h
  · exact ⟨t,D,h,a⟩
  · exact ⟨n-t,-D,by omega,a.reverse ho⟩

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 100000 in
theorem short (a : Anchored q n t B D) (ho : Odd q) (no : NoTriple q) :
    n ≤ 6 := by
  obtain ⟨t',D',ht,u⟩ := a.orient ho
  have := u.harmonic no
  omega
end Anchored

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 100000 in
theorem AP.cubic_general (P : AP) (hw : P.IsPower 3) (hn : 7 ≤ P.n)
    (t : ℕ) (hp : P.Pattern 3 t) : False := by
  rcases le_or_gt t P.n with h|h
  · have := (P.anchored hw hp h (by decide) (by decide)).short (by decide) no_cube_ap
    omega
  · exact P.pure_impossible hw hp h (by decide) no_cube_ap
end Next672
end

end

section

noncomputable section
namespace Next672

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 100000 in
def No150 : Prop :=
  ∀ x y z : ℤ, x≠0 → y≠0 → z≠0 → x^3+y^3=150*z^3 → False

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 100000 in
def Coeff (n : ℕ) := n=4 ∨ n=8 ∨ n=12 ∨ n=24 ∨ n=48 ∨ n=240

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 100000 in
def NoScaled (q : ℕ) : Prop :=
  ∀ (a : ℕ), Coeff a → ∀ x y z : ℤ, 0<y^q → y^q<x^q →
      (a:ℤ)*(x^q-y^q)=z^q → False

namespace Anchored
variable {n t q : ℕ} {B D : ℤ}

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 100000 in
theorem index_options (a : Anchored q n t B D) (no : NoTriple q)
    (hn : 3 ≤ n) (h : 2*t ≤ n) :
    (indexFac n t = 6 ∧ 3 ≤ n-t) ∨
    (indexFac n t = 2 ∧ 1 ≤ t ∧ 1 ≤ n-t) ∨
    (indexFac n t = 24 ∧ 4 ≤ n-t) ∨
    (indexFac n t = 4 ∧ 2 ≤ t ∧ 1 ≤ n-t) ∨
    (indexFac n t = 12 ∧ 1 ≤ t ∧ 3 ≤ n-t) ∨
    (indexFac n t = 120 ∧ 3 ≤ n-t ∧ (n=5 ∨ n=6)) := by
  have r := a.harmonic no
  have cases : (n=3 ∧ t=0) ∨ (n=3 ∧ t=1) ∨ (n=4 ∧ t=0) ∨ (n=4 ∧ t=1) ∨
      (n=4 ∧ t=2) ∨ (n=5 ∧ t=0) ∨ (n=5 ∧ t=1) ∨ (n=5 ∧ t=2) ∨ (n=6 ∧ t=1) := by omega
  rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 100000 in
theorem cubic_end (a : Anchored 3 n t B D) (hn : 3 ≤ n)
    (h150 : n=5 ∨ n=6 → No150) : False := by
  obtain ⟨j,d,hj,b⟩ := a.orient (by decide)
  obtain ⟨u,un,eu⟩ := b.root
  rcases b.index_options no_cube_ap hn hj with
    ⟨e,h⟩|⟨e,l,h⟩|⟨e,h⟩|⟨e,l,h⟩|⟨e,l,h⟩|⟨e,h,v⟩ <;> rw [e] at eu <;> norm_num at eu
  · obtain ⟨x,nx,_,ex⟩ := b.along 1 (by decide) (by decide) (by decide) (by omega) (by omega)
    obtain ⟨y,ny,_,ey⟩ := b.along 3 (by decide) (by decide) (by decide) (by omega) (by omega)
    exact no_triple_cube (x:=3*x) (y:=-(3*y)) (by simp [nx]) (by simp [ny]) un
      (by linarith only [ex,ey,eu])
  · obtain ⟨x,nx,_,ex⟩ := b.along 1 (by decide) (by decide) (by decide) (by omega) (by omega)
    obtain ⟨y,ny,_,ey⟩ := b.along (-1) (by decide) (by decide) (by decide) (by omega) (by omega)
    exact (fermatLastTheoremFor_iff_int.mp fermatLastTheoremThree) x (-y) u nx
      (neg_ne_zero.mpr ny) un (by linarith only [ex,ey,eu])
  · obtain ⟨x,nx,px,ex⟩ := b.along 1 (by decide) (by decide) (by decide) (by omega) (by omega)
    obtain ⟨y,ny,py,ey⟩ := b.along 4 (by decide) (by decide) (by decide) (by omega) (by omega)
    exact no_cube_ap (4*x) (-(4*y)) u (by simp [nx]) (by simp [ny]) un
      (by intro eq;linarith only [eq,px,py]) (by linarith only [ex,ey,eu])
  · obtain ⟨x,nx,_,ex⟩ := b.along 1 (by decide) (by decide) (by decide) (by omega) (by omega)
    obtain ⟨y,ny,_,ey⟩ := b.along (-2) (by decide) (by decide) (by decide) (by omega) (by omega)
    exact no_triple_cube (x:=2*x) (y:=-(2*y)) (by simp [nx]) (by simp [ny]) un
      (by linarith only [ex,ey,eu])
  · obtain ⟨x,nx,_,ex⟩ := b.along 3 (by decide) (by decide) (by decide) (by omega) (by omega)
    obtain ⟨y,ny,_,ey⟩ := b.along (-1) (by decide) (by decide) (by decide) (by omega) (by omega)
    exact no_triple_cube (x:=3*x) (y:=-(3*y)) (by simp [nx]) (by simp [ny]) un
      (by linarith only [ex,ey,eu])
  · obtain ⟨x,nx,_,ex⟩ := b.along 1 (by decide) (by decide) (by decide) (by omega) (by omega)
    obtain ⟨y,ny,_,ey⟩ := b.along 3 (by decide) (by decide) (by decide) (by omega) (by omega)
    exact h150 v (30*x) (-(30*y)) u (by simp [nx]) (by simp [ny]) un
      (by linarith only [ex,ey,eu])

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 100000 in
theorem scaled_end (a : Anchored q n t B D) (hn : 3 ≤ n) (ho : Odd q)
    (nt : NoTriple q) (ns : NoScaled q) : False := by
  obtain ⟨j,d,hj,b⟩ := a.orient ho
  have z := b.index_options nt hn hj
  have ca : Coeff (2*indexFac n j) := by unfold Coeff;omega
  obtain ⟨u,_,eu⟩ := b.root
  obtain ⟨x,_,_,ex⟩ := b.along 1 (by decide) (by decide) (by decide) (by omega) (by omega)
  obtain ⟨y,_,py,ey⟩ := b.along 2 (by decide) (by decide) (by decide) (by omega) (by omega)
  have e : 2*(x^q-y^q)=B := by omega
  apply ns _ ca x y u (by omega) (by have := b.pos;omega)
  push_cast
  rw [mul_comm (2:ℤ),mul_assoc,e,eu]
end Anchored

namespace AP
variable (P : AP)

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 100000 in
theorem cubic_pattern {t : ℕ} (hw : P.IsPower 3) (hp : P.Pattern 3 t)
    (h150 : P.n=5 ∨ P.n=6 → No150) : False := by
  rcases le_or_gt t P.n with h|h
  · exact (P.anchored hw hp h (by decide) (by decide)).cubic_end P.hn h150
  · exact P.pure_impossible hw hp h (by decide) no_cube_ap

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 100000 in
theorem odd_pattern {t q : ℕ} (hw : P.IsPower q) (hp : P.Pattern q t)
    (hq : 3 ≤ q) (ho : Odd q) (nt : NoTriple q) (ns : NoScaled q) : False := by
  rcases le_or_gt t P.n with h|h
  · exact (P.anchored hw hp h hq ho).scaled_end P.hn ho nt ns
  · exact P.pure_impossible hw hp h (by omega) nt
end AP
end Next672
end

end
