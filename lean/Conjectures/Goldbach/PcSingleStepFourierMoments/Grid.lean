import Mathlib

open Finset
namespace PCMom

def D : ℕ := 10000000000
noncomputable def val (n : ℕ) : ℝ := (n:ℝ) / D
theorem dpos : (0:ℝ) < D := by norm_num [D]
theorem nn (n : ℕ) : 0 ≤ val n := by unfold val; positivity
theorem vp {n : ℕ} (h : 0 < n) : 0 < val n := div_pos (by positivity) dpos
theorem vle {x y : ℕ} (h : x ≤ y) : val x ≤ val y :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) dpos.le
theorem vd : val D = 1 := div_self dpos.ne'
theorem vz : val 0 = 0 := by simp [val]
theorem va (x y : ℕ) : val (x+y) = val x + val y := by simp [val,add_div]
theorem vm (x y : ℕ) : val (x*y) = (x:ℝ) * val y := by simp [val,mul_div_assoc]
theorem vs {x y : ℕ} (h : y ≤ x) : val (x-y) = val x - val y := by
  simp [val,Nat.cast_sub h,sub_div]
theorem subLo {x y : ℕ} {z : ℝ} (hz : 0 ≤ z) (h : val x - val y ≤ z) :
    val (x-y) ≤ z := by
  rcases le_total y x with ha|ha
  · rwa [vs ha]
  · rwa [Nat.sub_eq_zero_of_le ha,vz]
theorem subHi (x y : ℕ) : val x - val y ≤ val (x-y) := by
  rcases le_total y x with ha|ha
  · rw [vs ha]
  · exact (sub_nonpos.mpr (vle ha)).trans (nn _)
theorem vmin (x y : ℕ) : val (min x y) = min (val x) (val y) := by
  rcases le_total x y with h|h
  · rw [min_eq_left h,min_eq_left (vle h)]
  · rw [min_eq_right h,min_eq_right (vle h)]

def md (x y : ℕ) := x*y/D
def mu (x y : ℕ) := x*y/D+1
def dd (x y : ℕ) := x*D/y
def du (x y : ℕ) := x*D/y+1
theorem divfloor (x y : ℕ) : (((x/y:ℕ):ℝ)) * y ≤ x := by
  exact_mod_cast Nat.div_mul_le_self x y
theorem divceil (x : ℕ) {y : ℕ} (h : 0 < y) : (x:ℝ) ≤ ((↑(x/y:ℕ):ℝ)+1)*y := by
  exact_mod_cast (Nat.lt_mul_div_succ x h).le.trans_eq (mul_comm _ _)

theorem mdl (x y : ℕ) : val (md x y) ≤ val x * val y := by
  have h := divfloor (x*y) D
  rw [Nat.cast_mul] at h
  unfold md val
  have := dpos
  field_simp
  exact h
theorem muh (x y : ℕ) : val x * val y ≤ val (mu x y) := by
  have h := divceil (x*y) (by decide : 0 < D)
  rw [Nat.cast_mul] at h
  unfold mu val
  rw [Nat.cast_add,Nat.cast_one]
  have := dpos
  field_simp
  linarith only [h]
theorem ddl (x y : ℕ) : val (dd x y) * val y ≤ val x := by
  have h := divfloor (x*D) y
  rw [Nat.cast_mul] at h
  unfold dd val
  have := dpos
  field_simp
  linarith only [h]
theorem duh (x : ℕ) {y : ℕ} (hy : 0 < y) : val x ≤ val (du x y) * val y := by
  have h := divceil (x*D) hy
  rw [Nat.cast_mul] at h
  unfold du val
  rw [Nat.cast_add,Nat.cast_one]
  have := dpos
  field_simp
  linarith only [h]
theorem mulLo {x y : ℕ} {a b : ℝ} (h : val x ≤ a) (k : val y ≤ b) :
    val (md x y) ≤ a*b := (mdl _ _).trans (mul_le_mul h k (nn _) ((nn _).trans h))
theorem mulHi {x y : ℕ} {a b : ℝ} (h : a ≤ val x) (k : b ≤ val y) (hb : 0 ≤ b) :
    a*b ≤ val (mu x y) := (mul_le_mul h k hb (nn _)).trans (muh _ _)

def quotU (x y : ℕ) := if y = 0 then D else min D (du x y)
theorem quotHi {x y : ℕ} {a : ℝ} (_ha : 0 ≤ a) (ht : a ≤ 1)
    (h : a * val y ≤ val x) : a ≤ val (quotU x y) := by
  unfold quotU
  split
  · rwa [vd]
  · rename_i hne
    have hy := Nat.pos_of_ne_zero hne
    rw [vmin,vd]
    exact le_min ht (le_of_mul_le_mul_right (h.trans (duh _ hy)) (vp hy))

def total (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => total f n + f n
theorem val_total (f : ℕ → ℕ) (n : ℕ) :
    val (total f n) = ∑ i ∈ range n, val (f i) := by
  induction n with
  | zero => rw [total,vz,sum_range_zero]
  | succ n ih => rw [total,va,ih,sum_range_succ]

noncomputable def P (x : ℝ) := x ^ (7/4:ℝ)
theorem pn {x : ℝ} (h : 0 ≤ x) : 0 ≤ P x := Real.rpow_nonneg h _
theorem pm {x y : ℝ} (h : 0 ≤ x) (k : x ≤ y) : P x ≤ P y :=
  Real.rpow_le_rpow h k (by norm_num)
theorem p4 {x : ℝ} (h : 0 ≤ x) : P x ^ 4 = x ^ 7 := by
  rw [P,← Real.rpow_mul_natCast h]
  norm_num
theorem pmul {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : P (x*y) = P x * P y :=
  Real.mul_rpow hx hy
theorem young {x r : ℝ} (h : 0 ≤ x) (hr : 0 < r) :
    P x ≤ r^7/8 + 7/(8*r)*x^2 := by
  have H := Real.geom_mean_le_arith_mean2_weighted (p₁ := x^2) (p₂ := r^8)
    (by norm_num : (0:ℝ) ≤ 7/8) (by norm_num : (0:ℝ) ≤ 1/8)
    (sq_nonneg _) (by positivity) (by norm_num)
  rw [← Real.rpow_natCast_mul h,← Real.rpow_natCast_mul hr.le,
    show (↑(2:ℕ):ℝ) * (7/8) = 7/4 by norm_num,
    show (↑(8:ℕ):ℝ) * (1/8) = 1 by norm_num,Real.rpow_one] at H
  unfold P
  apply le_of_mul_le_mul_right _ hr
  field_simp
  linarith only [H]

def upd (x u : ℕ) := (3*u + x*D^3/u^3)/4
def seed (x : ℕ) :=
  if x < 10000000 then (if x < 100000 then 500000000 else 1500000000)
  else if x < 200000000 then 3000000000 else if x < 1500000000 then 5000000000 else 8500000000
def root (x : ℕ) :=
  let u := upd x (seed x)
  let v := upd x u
  let w := upd x v
  upd x (upd x w)
def tangent (x r : ℕ) := (r^8 + 7*x^2*D^6)/(8*r*D^6)+1
def powU (x : ℕ) := tangent x (root x + 1)
theorem tanHi (x : ℕ) {r : ℕ} (hr : 0 < r) :
    val r^7/8 + 7/(8*val r)*val x^2 ≤ val (tangent x r) := by
  have H := divceil (r^8 + 7*x^2*D^6) (show 0 < 8*r*D^6 by exact mul_pos (mul_pos (by decide) hr) (pow_pos (by decide : 0 < D) _))
  push_cast at H
  unfold val tangent
  rw [Nat.cast_add,Nat.cast_one]
  have := dpos
  have : (0:ℝ) < r := by positivity
  field_simp
  linarith only [H]
theorem powHi {a : ℝ} {x : ℕ} (ha : 0 ≤ a) (h : a ≤ val x) : P a ≤ val (powU x) :=
  (pm ha h).trans ((young (nn x) (vp (Nat.succ_pos (root x)))).trans (tanHi x (Nat.succ_pos _)))

def powL (x : ℕ) :=
  let r := root x + 1
  let y := x^2 / (r+1)
  if y^4 * D^3 ≤ x^7 then y else 0
theorem powLo (x : ℕ) : val (powL x) ≤ P (val x) := by
  unfold powL
  dsimp only
  split
  · rename_i h
    apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (pn (nn _))
    rw [p4 (nn _)]
    unfold val
    have := dpos
    field_simp
    exact_mod_cast h
  · rw [vz]
    exact pn (nn _)

end PCMom
