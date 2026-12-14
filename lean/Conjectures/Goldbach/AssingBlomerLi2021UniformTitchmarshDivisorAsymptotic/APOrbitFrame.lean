import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APOrbitAverage

/-! The parameters for one pair of short variables and two small inclusion-exclusion divisors. -/

noncomputable section
open Dwork.Tau.Mean.Geom Finset
open scoped Classical

namespace TDAP.Complete


open Goldbach.Dyadic2k.HighModulus
open scoped SchwartzMap FourierTransform
open scoped ContDiff Topology

open Fold Filter

variable {x M N Q c n m g e f d s : ℕ} {a Δ : ℤ}


structure Frame (x M N Q c : ℕ) (a : ℤ) (n m g e f d s : ℕ) (Δ : ℤ) : Prop where
  box : Box x M N
  near : Near x Q
  tall : 100 ≤ W x
  alo : a ≠ 0
  ahi : (a.natAbs:ℝ) ≤ x * W x
  clo : 0 < c
  chi : (c:ℝ) ≤ W x
  nlo : N ≤ 10*n
  nhi : n ≤ N
  mlo : N ≤ 10*m
  mhi : m ≤ N
  diff : (n:ℤ) - m = g * Δ
  dist : n ≠ m
  common : (n.gcd m:ℝ) ≤ W x
  nunit : n.Coprime a.natAbs
  munit : m.Coprime a.natAbs
  glo : 0 < g
  ghi : (g:ℝ) ≤ W x
  elo : 0 < e
  ehi : (e:ℝ) ≤ W x
  flo : 0 < f
  fhi : (f:ℝ) ≤ W x
  split : n = d*s
  dhi : (d:ℝ) ≤ W x ^ 3
  disj : s.Coprime m
  pure : s.Coprime d

namespace Frame

def C (s Q g : ℕ) := (s:ℝ)*Q/g
def J (c d : ℕ) := c*d
def D (d m e : ℕ) := d*(m*e)
def R (c d m e : ℕ) := J c d * D d m e
def T (N Q c m g e d s : ℕ) := (R c d m e:ℝ) * C s Q g ^ 2 / (N:ℝ)^2
def U (Q g e : ℕ) := (Q:ℝ)/((g:ℝ)*e)
def F (x N : ℕ) := (N:ℝ)*W x^5
def K (x N : ℕ) := (N:ℝ)*W x^19
def X (x N : ℕ) := ⌊K x N⌋₊
def P (x : ℕ) := W x^11
def alpha (M Q g : ℕ) (h : ℤ) := (h:ℝ)*M*g/(Q:ℝ)^2
def beta (a : ℤ) (n Q g : ℕ) (h : ℤ) := (h:ℝ)*a*g/((n:ℝ)*(Q:ℝ)^2)

variable (p : Frame x M N Q c a n m g e f d s Δ)
include p

theorem pos : 0 < n ∧ 0 < m ∧ 0 < d ∧ 0 < s := by
  have hn : 0 < n := by have := p.nlo; have := p.box.hn; omega
  have hm : 0 < m := by have := p.mlo; have := p.box.hn; omega
  have h : 0 < d*s := p.split ▸ hn
  exact ⟨hn,hm,Nat.pos_of_mul_pos_right h,Nat.pos_of_mul_pos_left h⟩

theorem qpos : 0 < Q := (p.near.bounds p.box.hx).1
theorem wone : 1 ≤ W x := (by norm_num : (1:ℝ) ≤ 100).trans p.tall

theorem wzero : 0 ≤ W x := zero_le_one.trans p.wone
theorem cpos : 0 < C s Q g := by
  have := p.pos.2.2.2
  have := p.glo
  have := p.qpos
  unfold C; positivity

theorem jpos : 0 < J c d := Nat.mul_pos p.clo p.pos.2.2.1
theorem upos : 0 < U Q g e := by
  have := p.qpos
  have := p.glo
  have := p.elo
  unfold U; positivity

theorem nn : (N:ℝ) ≤ x :=
  Nat.cast_le.mpr ((Nat.le_mul_of_pos_left _ p.box.hm).trans p.box.hi)
theorem wx : W x ≤ x := (W_le p.box).trans p.nn
theorem xone : 1 ≤ (x:ℝ) := p.wone.trans p.wx

theorem qhi : (Q:ℝ) ≤ Real.sqrt x * W x :=
  p.near.2.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (one_le_L (by have := p.box.hx; omega)) (by decide : 500 ≤ 10000))
      (Real.sqrt_nonneg _))

theorem qlo : Real.sqrt x ≤ (Q:ℝ)*W x := by
  have hl := one_le_L (x:=x) (by have := p.box.hx; omega)
  exact ((div_le_iff₀ (by positivity)).mp p.near.1).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl (by decide : 500 ≤ 10000)) (by positivity))

theorem square_lo : (x:ℝ) ≤ (Q:ℝ)^2 * W x^2 := by
  rw [← mul_pow]
  exact (Real.sq_sqrt (Nat.cast_nonneg _)).symm.le.trans
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) p.qlo 2)

theorem square_hi : (Q:ℝ)^2 ≤ (x:ℝ) * W x^2 := by
  simpa only [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)] using
    pow_le_pow_left₀ (Nat.cast_nonneg _) p.qhi 2

theorem qx : (Q:ℝ) ≤ x := by
  refine p.near.2.trans ?_
  have h := p.xone
  have hp := zero_lt_one.trans_le h
  rw [Real.sqrt_eq_rpow, l_pow, ← Real.rpow_add hp]
  exact (Real.rpow_le_rpow_of_exponent_le h
    (show (1:ℝ)/2 + 0.0000000001*(500:ℕ) ≤ 1 by norm_num)).trans_eq (Real.rpow_one _)

theorem delta_eq : g*Δ.natAbs = ((n:ℤ)-m).natAbs := by
  rw [p.diff,Int.natAbs_mul,Int.natAbs_natCast]

theorem delta_le : Δ.natAbs ≤ N :=
  (Nat.le_mul_of_pos_left _ p.glo).trans (p.delta_eq.le.trans
    (by have := p.nhi; have := p.mhi; omega))

theorem delta_pos : 0 < Δ.natAbs := by
  apply Int.natAbs_pos.mpr
  intro h
  have h₁ := p.diff
  rw [h,mul_zero] at h₁
  exact p.dist (by omega)

theorem ell_bound : ((a*Δ).natAbs:ℝ) ≤ x*W x*N := by
  rw [Int.natAbs_mul,Nat.cast_mul]
  exact mul_le_mul p.ahi (Nat.cast_le.mpr p.delta_le) (by positivity) (mul_nonneg (Nat.cast_nonneg _) p.wzero)

theorem ell_pos : 0 < (a*Δ).natAbs := by
  rw [Int.natAbs_mul]; exact Nat.mul_pos (Int.natAbs_pos.mpr p.alo) p.delta_pos

theorem xp : 0 < X x N := by
  unfold X K
  change 1 ≤ ⌊(N:ℝ)*W x^19⌋₊
  apply Nat.le_floor
  rw [Nat.cast_one]
  exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast p.box.hn) (one_le_pow₀ p.wone)

theorem k_le : K x N ≤ (N:ℝ)*W x^20 :=
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ p.wone (by decide)) (by positivity)

theorem f_le : F x N ≤ K x N :=
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ p.wone (by decide)) (by positivity)

theorem xhi : (X x N:ℝ) ≤ (N:ℝ)*W x^20 :=
  (Nat.floor_le (show 0 ≤ K x N from mul_nonneg (Nat.cast_nonneg _) (pow_nonneg p.wzero 19))).trans p.k_le

end Frame

end TDAP.Complete
end
