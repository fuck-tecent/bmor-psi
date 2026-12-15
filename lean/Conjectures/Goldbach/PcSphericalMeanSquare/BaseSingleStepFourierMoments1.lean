import Mathlib

namespace SphMS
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
end SphMS

namespace SphMS
namespace PCMom
open Real

theorem rising (f g : ℝ → ℝ) (h0 : f 0 = 0)
    (hd : ∀ x, HasDerivAt f (g x) x) (hg : ∀ x, 0 ≤ x → 0 ≤ g x)
    (x : ℝ) (hx : 0 ≤ x) : 0 ≤ f x := by
  have hM : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (f' := g) (convex_Ici 0)
      (fun y _ => (hd y).continuousAt.continuousWithinAt)
      (fun y _ => (hd y).hasDerivWithinAt)
      (fun y hy => hg y (interior_subset hy))
  exact h0.ge.trans (hM (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx)

theorem tr1 (x : ℝ) (hx : 0 ≤ x) : 0 ≤ (x/1) - sin x := by simpa using sub_nonneg.mpr (sin_le hx)

theorem tr2 : ∀ x : ℝ, 0 ≤ x → 0 ≤ cos x - (1 - x^2/2) := by
  refine rising (fun x => cos x - (1 - x^2/2)) _ (by norm_num) ?_ tr1
  intro x
  convert! ((Real.hasDerivAt_cos x).sub ((hasDerivAt_const x (1:ℝ)).sub (((hasDerivAt_id' x).pow 2).div_const 2))) using 1
  norm_num
  ring

theorem tr3 : ∀ x : ℝ, 0 ≤ x → 0 ≤ sin x - (x/1 - x^3/6) := by
  refine rising (fun x => sin x - (x/1 - x^3/6)) _ (by norm_num) ?_ tr2
  intro x
  convert! ((Real.hasDerivAt_sin x).sub (((hasDerivAt_id' x).div_const 1).sub (((hasDerivAt_id' x).pow 3).div_const 6))) using 1
  norm_num
  ring

theorem tr4 : ∀ x : ℝ, 0 ≤ x → 0 ≤ (1 - x^2/2 + x^4/24) - cos x := by
  refine rising (fun x => (1 - x^2/2 + x^4/24) - cos x) _ (by norm_num) ?_ tr3
  intro x
  convert! ((((hasDerivAt_const x (1:ℝ)).sub (((hasDerivAt_id' x).pow 2).div_const 2)).add (((hasDerivAt_id' x).pow 4).div_const 24)).sub (Real.hasDerivAt_cos x)) using 1
  norm_num
  ring

theorem tr5 : ∀ x : ℝ, 0 ≤ x → 0 ≤ (x/1 - x^3/6 + x^5/120) - sin x := by
  refine rising (fun x => (x/1 - x^3/6 + x^5/120) - sin x) _ (by norm_num) ?_ tr4
  intro x
  convert! (((((hasDerivAt_id' x).div_const 1).sub (((hasDerivAt_id' x).pow 3).div_const 6)).add (((hasDerivAt_id' x).pow 5).div_const 120)).sub (Real.hasDerivAt_sin x)) using 1
  norm_num
  ring

theorem tr6 : ∀ x : ℝ, 0 ≤ x → 0 ≤ cos x - (1 - x^2/2 + x^4/24 - x^6/720) := by
  refine rising (fun x => cos x - (1 - x^2/2 + x^4/24 - x^6/720)) _ (by norm_num) ?_ tr5
  intro x
  convert! ((Real.hasDerivAt_cos x).sub ((((hasDerivAt_const x (1:ℝ)).sub (((hasDerivAt_id' x).pow 2).div_const 2)).add (((hasDerivAt_id' x).pow 4).div_const 24)).sub (((hasDerivAt_id' x).pow 6).div_const 720))) using 1
  norm_num
  ring

theorem tr7 : ∀ x : ℝ, 0 ≤ x → 0 ≤ sin x - (x/1 - x^3/6 + x^5/120 - x^7/5040) := by
  refine rising (fun x => sin x - (x/1 - x^3/6 + x^5/120 - x^7/5040)) _ (by norm_num) ?_ tr6
  intro x
  convert! ((Real.hasDerivAt_sin x).sub (((((hasDerivAt_id' x).div_const 1).sub (((hasDerivAt_id' x).pow 3).div_const 6)).add (((hasDerivAt_id' x).pow 5).div_const 120)).sub (((hasDerivAt_id' x).pow 7).div_const 5040))) using 1
  norm_num
  ring

theorem tr8 : ∀ x : ℝ, 0 ≤ x → 0 ≤ (1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320) - cos x := by
  refine rising (fun x => (1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320) - cos x) _ (by norm_num) ?_ tr7
  intro x
  convert! ((((((hasDerivAt_const x (1:ℝ)).sub (((hasDerivAt_id' x).pow 2).div_const 2)).add (((hasDerivAt_id' x).pow 4).div_const 24)).sub (((hasDerivAt_id' x).pow 6).div_const 720)).add (((hasDerivAt_id' x).pow 8).div_const 40320)).sub (Real.hasDerivAt_cos x)) using 1
  norm_num
  ring

theorem tr9 : ∀ x : ℝ, 0 ≤ x → 0 ≤ (x/1 - x^3/6 + x^5/120 - x^7/5040 + x^9/362880) - sin x := by
  refine rising (fun x => (x/1 - x^3/6 + x^5/120 - x^7/5040 + x^9/362880) - sin x) _ (by norm_num) ?_ tr8
  intro x
  convert! (((((((hasDerivAt_id' x).div_const 1).sub (((hasDerivAt_id' x).pow 3).div_const 6)).add (((hasDerivAt_id' x).pow 5).div_const 120)).sub (((hasDerivAt_id' x).pow 7).div_const 5040)).add (((hasDerivAt_id' x).pow 9).div_const 362880)).sub (Real.hasDerivAt_sin x)) using 1
  norm_num
  ring

set_option maxHeartbeats 600000 in
theorem tr10 : ∀ x : ℝ, 0 ≤ x → 0 ≤ cos x - (1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320 - x^10/3628800) := by
  refine rising (fun x => cos x - (1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320 - x^10/3628800)) _ (by norm_num) ?_ tr9
  intro x
  convert! ((Real.hasDerivAt_cos x).sub ((((((hasDerivAt_const x (1:ℝ)).sub (((hasDerivAt_id' x).pow 2).div_const 2)).add (((hasDerivAt_id' x).pow 4).div_const 24)).sub (((hasDerivAt_id' x).pow 6).div_const 720)).add (((hasDerivAt_id' x).pow 8).div_const 40320)).sub (((hasDerivAt_id' x).pow 10).div_const 3628800))) using 1
  norm_num
  ring

set_option maxHeartbeats 600000 in
theorem tr11 : ∀ x : ℝ, 0 ≤ x → 0 ≤ sin x - (x/1 - x^3/6 + x^5/120 - x^7/5040 + x^9/362880 - x^11/39916800) := by
  refine rising (fun x => sin x - (x/1 - x^3/6 + x^5/120 - x^7/5040 + x^9/362880 - x^11/39916800)) _ (by norm_num) ?_ tr10
  intro x
  convert! ((Real.hasDerivAt_sin x).sub (((((((hasDerivAt_id' x).div_const 1).sub (((hasDerivAt_id' x).pow 3).div_const 6)).add (((hasDerivAt_id' x).pow 5).div_const 120)).sub (((hasDerivAt_id' x).pow 7).div_const 5040)).add (((hasDerivAt_id' x).pow 9).div_const 362880)).sub (((hasDerivAt_id' x).pow 11).div_const 39916800))) using 1
  norm_num
  ring

set_option maxHeartbeats 600000 in
theorem tr12 : ∀ x : ℝ, 0 ≤ x → 0 ≤ (1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320 - x^10/3628800 + x^12/479001600) - cos x := by
  refine rising (fun x => (1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320 - x^10/3628800 + x^12/479001600) - cos x) _ (by norm_num) ?_ tr11
  intro x
  convert! ((((((((hasDerivAt_const x (1:ℝ)).sub (((hasDerivAt_id' x).pow 2).div_const 2)).add (((hasDerivAt_id' x).pow 4).div_const 24)).sub (((hasDerivAt_id' x).pow 6).div_const 720)).add (((hasDerivAt_id' x).pow 8).div_const 40320)).sub (((hasDerivAt_id' x).pow 10).div_const 3628800)).add (((hasDerivAt_id' x).pow 12).div_const 479001600)).sub (Real.hasDerivAt_cos x)) using 1
  norm_num
  ring

set_option maxHeartbeats 600000 in
theorem tr13 : ∀ x : ℝ, 0 ≤ x → 0 ≤ (x/1 - x^3/6 + x^5/120 - x^7/5040 + x^9/362880 - x^11/39916800 + x^13/6227020800) - sin x := by
  refine rising (fun x => (x/1 - x^3/6 + x^5/120 - x^7/5040 + x^9/362880 - x^11/39916800 + x^13/6227020800) - sin x) _ (by norm_num) ?_ tr12
  intro x
  convert! (((((((((hasDerivAt_id' x).div_const 1).sub (((hasDerivAt_id' x).pow 3).div_const 6)).add (((hasDerivAt_id' x).pow 5).div_const 120)).sub (((hasDerivAt_id' x).pow 7).div_const 5040)).add (((hasDerivAt_id' x).pow 9).div_const 362880)).sub (((hasDerivAt_id' x).pow 11).div_const 39916800)).add (((hasDerivAt_id' x).pow 13).div_const 6227020800)).sub (Real.hasDerivAt_sin x)) using 1
  norm_num
  ring

def scl (l u : ℕ) : ℕ :=
  ((39916800*D^10 + 332640*l^4*D^6 + 110*l^8*D^2) - (6652800*u^2*D^8 + 7920*u^6*D^4 + 1*u^10*D^0)) / (39916800*D^9)

theorem sclReal (l u : ℕ)  {x : ℝ}
    (hl : val l ≤ x) (hu : x ≤ val u) (hx : x ≤ π/2) :
    val (scl l u) ≤ sinc x := by
  have hp := (nn l).trans hl
  have hs : 0 ≤ sinc x := (sinc_pos (by rw [abs_of_nonneg hp]; linarith [pi_pos])).le
  have H : 1 - x^2/6 + x^4/120 - x^6/5040 + x^8/362880 - x^10/39916800 ≤ sinc x := by
    by_cases he : x = 0
    · norm_num [he]
    rw [sinc_of_ne_zero he,le_div_iff₀ (hp.lt_of_ne (Ne.symm he))]
    linarith only [tr11 x hp]
  have ha := nn l
  have hb := nn u
  have hh : 1 + val l^4/120 + val l^8/362880 - (val u^2/6 + val u^6/5040 + val u^10/39916800) ≤ sinc x := by
    linarith only [H,pow_le_pow_left₀ hp hu 2, pow_le_pow_left₀ ha hl 4, pow_le_pow_left₀ hp hu 6, pow_le_pow_left₀ ha hl 8, pow_le_pow_left₀ hp hu 10]
  let A := 39916800*D^10 + 332640*l^4*D^6 + 110*l^8*D^2
  let B := 6652800*u^2*D^8 + 7920*u^6*D^4 + 1*u^10*D^0
  have hd : 0 < 39916800*D^9 := by decide
  have hd' := dpos
  have hm : (A:ℝ) - B ≤ sinc x * (39916800*(D:ℝ)^10) := by
    unfold val at hh
    dsimp only [A,B]
    push_cast
    field_simp at hh
    linarith only [hh]
  by_cases he : B ≤ A
  · have ht := divfloor (A-B) (39916800*D^9)
    rw [Nat.cast_sub he] at ht
    push_cast at ht
    change val ((A-B)/(39916800*D^9)) ≤ _
    rw [val,div_le_iff₀ hd']
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < 39916800*(D:ℝ)^9 by positivity)
    linarith only [ht,hm]
  · change val ((A-B)/(39916800*D^9)) ≤ _
    rwa [Nat.sub_eq_zero_of_le (by omega : A ≤ B),Nat.zero_div,vz]

def scu (l u : ℕ) : ℕ :=
  ((6227020800*D^12 + 51891840*u^4*D^8 + 17160*u^8*D^4 + 1*u^12*D^0) - (1037836800*l^2*D^10 + 1235520*l^6*D^6 + 156*l^10*D^2)) / (6227020800*D^11)+1

theorem scuReal (l u : ℕ)  {x : ℝ}
    (hl : val l ≤ x) (hu : x ≤ val u) (hx : x ≤ π/2) :
    sinc x ≤ val (scu l u) := by
  have hp := (nn l).trans hl
  have hs : 0 ≤ sinc x := (sinc_pos (by rw [abs_of_nonneg hp]; linarith [pi_pos])).le
  have H : sinc x ≤ 1 - x^2/6 + x^4/120 - x^6/5040 + x^8/362880 - x^10/39916800 + x^12/6227020800 := by
    by_cases he : x = 0
    · norm_num [he]
    rw [sinc_of_ne_zero he,div_le_iff₀ (hp.lt_of_ne (Ne.symm he))]
    linarith only [tr13 x hp]
  have ha := nn l
  have hb := nn u
  have hh : sinc x ≤ 1 + val u^4/120 + val u^8/362880 + val u^12/6227020800 - (val l^2/6 + val l^6/5040 + val l^10/39916800) := by
    linarith only [H,pow_le_pow_left₀ ha hl 2, pow_le_pow_left₀ hp hu 4, pow_le_pow_left₀ ha hl 6, pow_le_pow_left₀ hp hu 8, pow_le_pow_left₀ ha hl 10, pow_le_pow_left₀ hp hu 12]
  let A := 6227020800*D^12 + 51891840*u^4*D^8 + 17160*u^8*D^4 + 1*u^12*D^0
  let B := 1037836800*l^2*D^10 + 1235520*l^6*D^6 + 156*l^10*D^2
  have hd : 0 < 6227020800*D^11 := by decide
  have hd' := dpos
  have hm : sinc x * (6227020800*(D:ℝ)^12) ≤ (A:ℝ) - B := by
    unfold val at hh
    dsimp only [A,B]
    push_cast
    field_simp at hh
    linarith only [hh]
  have ht := divceil (A-B) hd
  have ht' : (A:ℝ)-B ≤ ((↑(A-B:ℕ)):ℝ) := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (show A ≤ A-B+B by omega)
  push_cast at ht
  change _ ≤ val ((A-B)/(6227020800*D^11)+1)
  rw [val,le_div_iff₀ hd',Nat.cast_add,Nat.cast_one]
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < 6227020800*(D:ℝ)^11 by positivity)
  linarith only [ht,ht',hm]

end PCMom
end SphMS

namespace SphMS
namespace PCMom
open Real

noncomputable def S (x : ℝ) := |sin (π*x)|
theorem sn (x : ℝ) : 0 ≤ S x := abs_nonneg _
theorem su (x : ℝ) : S x ≤ 1 := abs_sin_le_one _
theorem sneg (x : ℝ) : S (-x) = S x := by simp [S]
theorem speriod (x : ℝ) (k : ℤ) : S (x+k) = S x := by
  rw [S,S,mul_add,mul_comm π (k:ℝ),sin_add_int_mul_pi,abs_mul,abs_zpow]
  norm_num

def foldN (n : ℕ) := min (Nat.mod n D) (D - Nat.mod n D)
theorem foldAux (n : ℕ) : S (val n) = sin (π*val (foldN n)) ∧ val (foldN n) ≤ 1/2 := by
  let k := Nat.mod n D
  have hk : k ≤ D := (Nat.mod_lt n (by decide : 0 < D)).le
  have he : val n = val k + ((↑(n/D:ℕ):ℤ):ℝ) := by
    conv => lhs; rw [← Nat.mod_add_div n D,va,mul_comm D,vm,vd,mul_one]
    rw [Int.cast_natCast]
    rfl
  have hle := vle hk
  rw [vd] at hle
  have hnn := nn k
  rw [he,speriod,S,abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi
    (by positivity) (mul_le_of_le_one_right pi_pos.le hle))]
  change _ = sin (π*val (min k (D-k))) ∧ val (min k (D-k)) ≤ _
  rw [vmin,vs hk,vd]
  rcases le_total (val k) (1-val k) with h|h
  · rw [min_eq_left h]
    exact ⟨rfl,by linarith⟩
  · rw [min_eq_right h,mul_sub,mul_one,sin_pi_sub]
    exact ⟨rfl,by linarith⟩

def pl := 31415926535
def pu := 31415926536
theorem pl_le : val pl ≤ π := by
  norm_num [val,pl,D]
  linarith [pi_gt_d20]
theorem pu_ge : π ≤ val pu := by
  norm_num [val,pu,D]
  linarith [pi_lt_d20]

def sinL (n : ℕ) :=
  let k := foldN n
  md (md pl k) (scl (md pl k) (mu pu k))
def sinU (n : ℕ) :=
  let k := foldN n
  mu (mu pu k) (scu (md pl k) (mu pu k))

theorem smul (x : ℝ) : x * sinc x = sin x := by
  by_cases h : x = 0
  · simp [h]
  rw [sinc_of_ne_zero h,mul_div_cancel₀ _ h]

theorem sinBounds (n : ℕ) : val (sinL n) ≤ S (val n) ∧ S (val n) ≤ val (sinU n) := by
  obtain ⟨he,hf⟩ := foldAux n
  let k := foldN n
  let x := π*val k
  have hl : val (md pl k) ≤ x := mulLo pl_le le_rfl
  have hu : x ≤ val (mu pu k) := mulHi pu_ge le_rfl (nn _)
  have hp := (nn _).trans hl
  have ht : x ≤ π/2 := by unfold x k; nlinarith [pi_pos]
  have hs := sclReal _ _ hl hu ht
  rw [he,← smul]
  exact ⟨mulLo hl hs,mulHi hu (scuReal _ _ hl hu ht) ((nn _).trans hs)⟩

def errN (l u : ℕ) := mu pu (u-l)
def sLo (l u : ℕ) := sinL l - errN l u
def sHi (l u : ℕ) := min D (sinU l + errN l u)
theorem sBox {l u : ℕ} {x : ℝ} (hl : val l ≤ x) (hu : x ≤ val u) :
    val (sLo l u) ≤ S x ∧ S x ≤ val (sHi l u) := by
  have h : |S x - S (val l)| ≤ val (errN l u) := by
    refine (abs_abs_sub_abs_le _ _).trans ((abs_sin_sub_sin_le _ _).trans ?_)
    rw [← mul_sub,abs_of_nonneg (mul_nonneg pi_pos.le (sub_nonneg.mpr hl))]
    exact mulHi pu_ge ((sub_le_sub hu (le_refl (val l))).trans (subHi _ _)) (sub_nonneg.mpr hl)
  obtain ⟨h₁,h₂⟩ := sinBounds l
  rw [abs_le] at h
  unfold sLo sHi
  rw [vmin,vd,va]
  exact ⟨subLo (sn _) (by linarith),le_min (su _) (by linarith)⟩

end PCMom
end SphMS

namespace SphMS
namespace PCMom

def target (R l : ℕ) := md R (D + powL (sinL l)/5)
def topN (b m l u : ℕ) := sHi (m*l/b) (m*u/b+1)
def directTerm (b m l u : ℕ) :=
  let y := topN b m l u
  let f := quotU y (m * sinL (l/b))
  powU f + powU (y/m+1)/5+1
def centerN (b m l u : ℕ) :=
  let f := quotU (scu (md pl (m*l/b)) (mu pu (m*u/b+1))) (scl 0 (mu pu (u/b+1)))
  powU f + powU (topN b m l u/m+1)/5+1
def direct (b m l u : ℕ) :=
  centerN b m l u +
    total (fun i => directTerm b m ((i+1)*D+l) ((i+1)*D+u)) ((b-1)/2) +
    total (fun i => directTerm b m ((i+1)*D-u) ((i+1)*D-l)) (b/2)
def directOK (b m R l u : ℕ) : Bool := decide (direct b m l u ≤ target R l)

def mesh (f : ℕ → ℕ → Bool) (stop : ℕ) : ℕ → List ℕ → Bool
  | l, [] => f l stop
  | l, u::us => f l u && mesh f stop u us

theorem mesh_ok {f : ℕ → ℕ → Bool} {l stop : ℕ} {us : List ℕ} {p : ℝ → Prop}
    (hc : mesh f stop l us = true)
    (step : ∀ i j, f i j = true → ∀ x : ℝ, val i ≤ x → x ≤ val j → p x)
    (x : ℝ) (hl : val l ≤ x) (hu : x ≤ val stop) : p x := by
  induction us generalizing l with
  | nil => exact step _ _ hc x hl hu
  | cons u us ih =>
    rw [mesh,Bool.and_eq_true] at hc
    rcases le_total x (val u) with h|h
    · exact step _ _ hc.1 x hl h
    · exact ih hc.2 h

end PCMom
end SphMS

namespace SphMS
namespace PCMom

def centerF (a A l u : ℕ) := scl (md pl (md a l)) (mu pu (mu A u))
def sideF (a A l u : ℕ) := dd (sLo (md a l) (mu A u)) (mu pu (mu A u))

def otherG (a A M l u : ℕ) :=
  mu 10300000000 (sHi (md a l + 5000000000) (mu A u + 5000000000) / M + 1)

def slopeL (q : ℕ) := 7*D^2/(8*q)
def slopeU (q : ℕ) := slopeL q + 1
def capU (q : ℕ) := q^7/(8*D^6)+1
def param (q k F : ℕ) := max q (root (md k F))
def benefit (q k F : ℕ) :=
  md (slopeL q - slopeU (param q k F)) (md F F)
def fee (q k F : ℕ) := capU (param q k F)
def charge (q k F G : ℕ) :=
  fee q k F + mu 10110000000 (mu (slopeU q - slopeL (param q k F)) (mu F G))

def both (J l u : ℕ) (f : ℕ → ℕ → ℕ) :=
  total (fun i => f ((i+1)*D+l) ((i+1)*D+u)) J +
  total (fun i => f ((i+1)*D-u) ((i+1)*D-l)) J

def gainN (a A q k J l u : ℕ) :=
  benefit q k (centerF a A l u) +
  both J l u (fun i j => benefit q k (sideF a A i j))
def feeN (a A q J l u : ℕ) :=
  fee q D (centerF a A l u) +
  both J l u (fun i j => fee q D (sideF a A i j))
def payN (a A M q k J l u : ℕ) :=
  charge q k (centerF a A l u) (otherG a A M l u) +
  both J l u (fun i j => charge q k (sideF a A i j) (otherG a A M i j))

def tCost (q J r d : ℕ) :=
  2*(r^2+1-J)*capU q + (d*q/(1000*r)+1)
def sCost (b B a q J r : ℕ) :=
  du (slopeU q) a + (b*powU (du D (b*a))/5+1) +
    (if r = 0 then (B-(2*J+1))*capU q else tCost q J r 431)
def vCost (B a q J r : ℕ) :=
  du (slopeU q) a +
    (if r = 0 then (B-2*(2*J+1))*capU q else 2*tCost q J r 1320)

def scalarTest (a A q J R Z l u : ℕ) : Bool :=
  decide (Z + feeN a A q J l u ≤ target R l + gainN a A q D J l u)

def vecTest (a A M q J Y Z l u k k' : ℕ) : Bool :=
  let l' := 5000000000-u
  let u' := 5000000000-l
  let L := min (gainN a A q k J l u) (gainN a A q k' J l' u')
  decide (Z + payN a A M q k J l u + payN a A M q k' J l' u' ≤ Y + M*L/(M+1))

def net (f : ℕ → ℕ → ℕ → ℕ → Bool) (stop : ℕ) :
    ℕ → List (ℕ × ℕ × ℕ) → Bool
  | l, [] => decide (stop < l)
  | l, (u,k,k')::us => f l u k k' && (decide (stop ≤ u) || net f stop u us)

theorem net_ok {f : ℕ → ℕ → ℕ → ℕ → Bool} {l stop : ℕ}
    {us : List (ℕ × ℕ × ℕ)} {p : ℝ → Prop}
    (hc : net f stop l us = true)
    (step : ∀ i j k k', f i j k k' = true → ∀ x : ℝ, val i ≤ x → x ≤ val j → p x)
    (x : ℝ) (hl : val l ≤ x) (hu : x ≤ val stop) : p x := by
  induction us generalizing l with
  | nil =>
    rw [net,decide_eq_true_eq] at hc
    have := vp (show 0 < l-stop by omega)
    rw [vs hc.le] at this
    linarith
  | cons t us ih =>
    obtain ⟨u,k,k'⟩ := t
    rw [net,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hc
    rcases le_total x (val u) with h|h
    · exact step _ _ _ _ hc.1 x hl h
    rcases hc.2 with hh|hh
    · exact step _ _ _ _ hc.1 x hl (hu.trans (vle hh))
    · exact ih hh h

end PCMom
end SphMS

namespace SphMS
namespace PCMom

def Covers (f : ℕ → ℕ → Prop) (l u : ℕ) :=
  ∀ x : ℝ, val l ≤ x → x ≤ val u → ∃ i j, f i j ∧ val i ≤ x ∧ x ≤ val j

theorem connect {f : ℕ → ℕ → Prop} {l m u : ℕ} (h : Covers f l m) (h' : Covers f m u) :
    Covers f l u := by
  intro x hx hy
  rcases le_total x (val m) with he|he
  · exact h x hx he
  · exact h' x he hy

theorem patch {f : ℕ → ℕ → Bool} {l u : ℕ} {us : List ℕ}
    (hc : mesh f u l us = true) : Covers (fun i j => f i j = true) l u :=
  mesh_ok hc (fun i j h _ h1 h2 => ⟨i,j,h,h1,h2⟩)

theorem vpatch {f : ℕ → ℕ → ℕ → ℕ → Bool} {l u : ℕ} {us : List (ℕ × ℕ × ℕ)}
    (hc : net f u l us = true) : Covers (fun i j => ∃ k t, f i j k t = true) l u :=
  net_ok hc (fun i j k t h _ h1 h2 => ⟨i,j,⟨k,t,h⟩,h1,h2⟩)

theorem half : val 5000000000 = 1/2 := by norm_num [val,D]
theorem fourth : val 2500000000 = 1/4 := by norm_num [val,D]
theorem covered {f : ℕ → ℕ → Prop} {x : ℝ} (h : Covers f 0 5000000000)
    (hx : 0 ≤ x) (hx' : x ≤ 1/2) : ∃ i j, f i j ∧ val i ≤ x ∧ x ≤ val j :=
  h x (by rwa [vz]) (by rwa [half])
theorem vcovered {f : ℕ → ℕ → Prop} {x : ℝ} (h : Covers f 0 2500000000)
    (hx : 0 ≤ x) (hx' : x ≤ 1/4) : ∃ i j, f i j ∧ val i ≤ x ∧ x ≤ val j :=
  h x (by rwa [vz]) (by rwa [fourth])

end PCMom
end SphMS

namespace SphMS
namespace PCMom

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_eq100_0 : mesh (scalarTest 10000000000 10000000000 3431372549 6 10607181496 25696972494) 4669917685 0 [250000000, 500000000, 750000000, 1000000000, 1212823204, 1376766585, 1513560760, 1631886289, 1736756484, 1831311443, 1917663958, 1997311933, 2071360758, 2140652360, 2209943962, 2271322674, 2332701386, 2388048314, 2443395242, 2493948734, 2544502226, 2591142308, 2637782390, 2681159352, 2724536314, 2765145761, 2805755208, 2846364655, 2883471565, 2920578475, 2957685385, 2991944342, 3026203299, 3060462256, 3092352409, 3124242562, 3156132715, 3186018334, 3215903953, 3245789572, 3275675191, 3303297482, 3330919773, 3358542064, 3386164355, 3411908309, 3437652263, 3463396217, 3489140171, 3513296988, 3537453805, 3561610622, 3585767439, 3609924256, 3632398136, 3654872016, 3677345896, 3699819776, 3722293656, 3743356532, 3764419408, 3785482284, 3806545160, 3827608036, 3848670912, 3868304162, 3887937412, 3907570662, 3927203912, 3946837162, 3966470412, 3984904244, 4003338076, 4021771908, 4040205740, 4058639572, 4077073404, 4095507236, 4112757460, 4130007684, 4147257908, 4164508132, 4181758356, 4199008580, 4216258804, 4233509028, 4249626421, 4265743814, 4281861207, 4297978600, 4314095993, 4330213386, 4346330779, 4362448172, 4378565565, 4393622166, 4408678767, 4423735368, 4438791969, 4453848570, 4468905171, 4483961772, 4499018373, 4514074974, 4529131575, 4543210186, 4557288797, 4571367408, 4585446019, 4599524630, 4613603241, 4627681852, 4641760463, 4655839074] = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_eq100_4669917685 : mesh (scalarTest 10000000000 10000000000 3431372549 6 10607181496 25696972494) 5000000000 4669917685 [4683996296, 4697183162, 4710370028, 4723556894, 4736743760, 4749930626, 4763117492, 4776304358, 4789491224, 4802678090, 4815864956, 4829051822, 4842238688, 4854618830, 4866998972, 4879379114, 4891759256, 4904139398, 4916519540, 4928899682, 4941279824, 4953659966, 4966040108, 4978420250, 4990800392] = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_eq205_0 : mesh (scalarTest 10000000000 10000000000 3431372549 6 10705093119 25804397869) 4746899201 0 [250000000, 500000000, 750000000, 1000000000, 1208112833, 1369720709, 1505012822, 1622357373, 1726596051, 1820771811, 1906936777, 1986548272, 2060683093, 2130162171, 2199641249, 2261376178, 2323111107, 2378937073, 2434763039, 2485889221, 2537015403, 2584301723, 2631588043, 2675670239, 2719752435, 2761115178, 2802477921, 2843840664, 2881760209, 2919679754, 2957599299, 2992715396, 3027831493, 3062947590, 3095728583, 3128509576, 3161290569, 3192092557, 3222894545, 3253696533, 3284498521, 3313062660, 3341626799, 3370190938, 3398755077, 3425457420, 3452159763, 3478862106, 3505564449, 3532266792, 3557019653, 3581772514, 3606525375, 3631278236, 3656031097, 3679167789, 3702304481, 3725441173, 3748577865, 3771714557, 3794851249, 3816364576, 3837877903, 3859391230, 3880904557, 3902417884, 3923931211, 3944091954, 3964252697, 3984413440, 4004574183, 4024734926, 4044895669, 4065056412, 4083888449, 4102720486, 4121552523, 4140384560, 4159216597, 4178048634, 4196880671, 4215712708, 4233276525, 4250840342, 4268404159, 4285967976, 4303531793, 4321095610, 4338659427, 4356223244, 4372725469, 4389227694, 4405729919, 4422232144, 4438734369, 4455236594, 4471738819, 4488241044, 4504743269, 4520233997, 4535724725, 4551215453, 4566706181, 4582196909, 4597687637, 4613178365, 4628669093, 4644159821, 4659650549, 4674191991, 4688733433, 4703274875, 4717816317, 4732357759] = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_eq205_4746899201 : mesh (scalarTest 10000000000 10000000000 3431372549 6 10705093119 25804397869) 5000000000 4746899201 [4761440643, 4775982085, 4790523527, 4805064969, 4819606411, 4833266599, 4846926787, 4860586975, 4874247163, 4887907351, 4901567539, 4915227727, 4928887915, 4942548103, 4956208291, 4969868479, 4983528667, 4997188855] = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_multiA00_0 : mesh (scalarTest 9950000000 10000000000 3301886792 6 11120040472 26876601309) 5000000000 0 [250000000, 500000000, 750000000, 1000000000, 1250000000, 1500000000, 1750000000, 1945332635, 2113642734, 2262443306, 2396502341, 2518937413, 2631914764, 2737008501, 2835403258, 2933798015, 3021023921, 3108249827, 3186890289, 3265530751, 3337277771, 3409024791, 3475077511, 3541130231, 3602375444, 3663620657, 3720736596, 3777852535, 3831372210, 3884891885, 3938411560, 3987246814, 4036082068, 4084917322, 4129816777, 4174716232, 4219615687, 4261150770, 4302685853, 4344220936, 4382841291, 4421461646, 4460082001, 4496149574, 4532217147, 4568284720, 4602096323, 4635907926, 4669719529, 4703531132, 4734687123, 4765843114, 4796999105, 4828155096, 4857014821, 4885874546, 4914734271, 4943593996, 4970449624, 4997305252] = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_multiA01_0 : mesh (scalarTest 9910000000 9950000000 3301886792 6 11120040472 26984129473) 5000000000 0 [250000000, 500000000, 750000000, 1000000000, 1250000000, 1500000000, 1717006825, 1899674578, 2060004155, 2204149559, 2335930765, 2457885427, 2571792528, 2685699629, 2786699097, 2887698565, 2979167435, 3070636305, 3154612976, 3238589647, 3316439976, 3394290305, 3466980322, 3539670339, 3607913314, 3676156289, 3744399264, 3806874773, 3869350282, 3931825791, 3989440096, 4047054401, 4104668706, 4158088423, 4211508140, 4264927857, 4314668900, 4364409943, 4414150986, 4460627328, 4507103670, 4553580012, 4597133385, 4640686758, 4684240131, 4725158915, 4766077699, 4806996483, 4847915267, 4885671404, 4923427541, 4961183678, 4998939815] = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_multiA1_0 : mesh (scalarTest 9840000000 9910000000 3070175439 6 11120040472 29160896545) 4471353583 0 [250000000, 500000000, 750000000, 1000000000, 1221538768, 1389517586, 1528942743, 1649050910, 1755215577, 1850766854, 1937926962, 2018264036, 2092924135, 2162773029, 2232621923, 2294491072, 2356360221, 2412160289, 2467960357, 2518930845, 2569901333, 2616914168, 2663927003, 2707621060, 2751315117, 2792173933, 2833032749, 2871432050, 2909831351, 2948230652, 2983435880, 3018641108, 3053846336, 3086371384, 3118896432, 3151421480, 3181649874, 3211878268, 3242106662, 3270335256, 3298563850, 3326792444, 3353256715, 3379720986, 3406185257, 3432649528, 3457031075, 3481412622, 3505794169, 3530175716, 3552745192, 3575314668, 3597884144, 3620453620, 3641425272, 3662396924, 3683368576, 3704340228, 3723888096, 3743435964, 3762983832, 3782531700, 3800799975, 3819068250, 3837336525, 3855604800, 3872714950, 3889825100, 3906935250, 3924045400, 3940101218, 3956157036, 3972212854, 3988268672, 4003359935, 4018451198, 4033542461, 4048633724, 4063724987, 4077711606, 4091698225, 4105684844, 4119671463, 4133658082, 4146646808, 4159635534, 4172624260, 4185612986, 4198601712, 4210684766, 4222767820, 4234850874, 4246933928, 4259016982, 4270274842, 4281532702, 4292790562, 4304048422, 4315306282, 4325809756, 4336313230, 4346816704, 4357320178, 4367823652, 4377635475, 4387447298, 4397259121, 4407070944, 4416882767, 4426058847, 4435234927, 4444411007, 4453587087, 4462763167] = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_multiA1_4471353583 : mesh (scalarTest 9840000000 9910000000 3070175439 6 11120040472 29160896545) 5000000000 4471353583 [4479943999, 4488534415, 4497124831, 4505715247, 4513765049, 4521814851, 4529864653, 4537914455, 4545964257, 4553514124, 4561063991, 4568613858, 4576163725, 4583713592, 4590800382, 4597887172, 4604973962, 4612060752, 4619147542, 4625804744, 4632461946, 4639119148, 4645776350, 4652433552, 4659090754, 4665269605, 4671448456, 4677627307, 4683806158, 4689985009, 4696163860, 4701904286, 4707644712, 4713385138, 4719125564, 4724865990, 4730606416, 4735944332, 4741282248, 4746620164, 4751958080, 4757295996, 4762633912, 4767601702, 4772569492, 4777537282, 4782505072, 4787472862, 4792440652, 4797067590, 4801694528, 4806321466, 4810948404, 4815575342, 4820202280, 4824514892, 4828827504, 4833140116, 4837452728, 4841765340, 4846077952, 4850100329, 4854122706, 4858145083, 4862167460, 4866189837, 4870212214, 4873966276, 4877720338, 4881474400, 4885228462, 4888982524, 4892736586, 4896242318, 4899748050, 4903253782, 4906759514, 4910265246, 4913770978, 4917046637, 4920322296, 4923597955, 4926873614, 4930149273, 4933424932, 4936487226, 4939549520, 4942611814, 4945674108, 4948736402, 4951798696, 4954662928, 4957527160, 4960391392, 4963255624, 4966119856, 4968984088, 4971664306, 4974344524, 4977024742, 4979704960, 4982385178, 4985065396, 4987574506, 4990083616, 4992592726, 4995101836, 4997610946] = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_multiA2_0 : mesh (scalarTest 9790000000 9840000000 3070175439 6 11120040472 29308856811) 5000000000 0 [250000000, 500000000, 750000000, 1000000000, 1167825774, 1308534260, 1430333144, 1538910860, 1637640786, 1728724300, 1813693655, 1898663010, 1974127389, 2049591768, 2118373663, 2187155558, 2250914461, 2314673364, 2374495142, 2434316920, 2494138698, 2549335954, 2604533210, 2659730466, 2711396280, 2763062094, 2814727908, 2866393722, 2914339129, 2962284536, 3010229943, 3058175350, 3103138072, 3148100794, 3193063516, 3238026238, 3282988960, 3324803693, 3366618426, 3408433159, 3450247892, 3492062625, 3531135303, 3570207981, 3609280659, 3648353337, 3687426015, 3724001807, 3760577599, 3797153391, 3833729183, 3870304975, 3904549393, 3938793811, 3973038229, 4007282647, 4041527065, 4073568068, 4105609071, 4137650074, 4169691077, 4201732080, 4231682347, 4261632614, 4291582881, 4321533148, 4351483415, 4379451345, 4407419275, 4435387205, 4463355135, 4491323065, 4517417350, 4543511635, 4569605920, 4595700205, 4621794490, 4646125151, 4670455812, 4694786473, 4719117134, 4743447795, 4766125434, 4788803073, 4811480712, 4834158351, 4856835990, 4877970352, 4899104714, 4920239076, 4941373438, 4962507800, 4982206255] = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_multiA3_0 : mesh (scalarTest 9750000000 9790000000 3070175439 6 11120040472 29428317541) 5000000000 0 [250000000, 500000000, 750000000, 917692793, 1056252094, 1175051542, 1280597082, 1376539607, 1465205727, 1548188014, 1631170301, 1705582862, 1779995423, 1848626698, 1917257973, 1981715979, 2046173985, 2110631991, 2170592297, 2230552603, 2290512909, 2350473215, 2406472001, 2462470787, 2518469573, 2574468359, 2630467145, 2686465931, 2738684232, 2790902533, 2843120834, 2895339135, 2947557436, 2999775737, 3051994038, 3104212339, 3152960458, 3201708577, 3250456696, 3299204815, 3347952934, 3396701053, 3445449172, 3494197291, 3539751041, 3585304791, 3630858541, 3676412291, 3721966041, 3767519791, 3813073541, 3855608102, 3898142663, 3940677224, 3983211785, 4025746346, 4068280907, 4108035682, 4147790457, 4187545232, 4227300007, 4267054782, 4304414795, 4341774808, 4379134821, 4416494834, 4453854847, 4488795426, 4523736005, 4558676584, 4593617163, 4628557742, 4661107025, 4693656308, 4726205591, 4758754874, 4791304157, 4821534845, 4851765533, 4881996221, 4912226909, 4942457597, 4970475782, 4998493967] = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_multiA4_0 : mesh (scalarTest 9715000000 9750000000 3070175439 6 11120040472 29533652940) 5000000000 0 [250000000, 500000000, 650508795, 777734530, 885492627, 980735698, 1066967122, 1146498943, 1220886503, 1295274063, 1362062386, 1428850709, 1490681690, 1552512671, 1614343652, 1671349038, 1728354424, 1785359810, 1842365196, 1895727808, 1949090420, 2002453032, 2055815644, 2109178256, 2162540868, 2215903480, 2269266092, 2322628704, 2375991316, 2426084787, 2476178258, 2526271729, 2576365200, 2626458671, 2676552142, 2726645613, 2776739084, 2826832555, 2876926026, 2927019497, 2977112968, 3027206439, 3077299910, 3127393381, 3177486852, 3227580323, 3277673794, 3327767265, 3377860736, 3427954207, 3478047678, 3528141149, 3578234620, 3625063546, 3671892472, 3718721398, 3765550324, 3812379250, 3859208176, 3906037102, 3952866028, 3996860988, 4040855948, 4084850908, 4128845868, 4172840828, 4216835788, 4258140117, 4299444446, 4340748775, 4382053104, 4423357433, 4464661762, 4502970390, 4541279018, 4579587646, 4617896274, 4656204902, 4691932298, 4727659694, 4763387090, 4799114486, 4834841882, 4867993910, 4901145938, 4934297966, 4967449994] = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_multiB0_0 : mesh (scalarTest 9690000000 9715000000 2651515152 12 11120040472 34184174597) 3532291691 0 [225625000, 361997827, 483598925, 586589055, 676718733, 757862253, 832414437, 901902828, 971391219, 1033405642, 1095420065, 1152741995, 1210063925, 1267385855, 1320174997, 1372964139, 1425753281, 1478542423, 1528009513, 1577476603, 1626943693, 1676410783, 1725877873, 1775344963, 1824812053, 1874279143, 1923746233, 1973213323, 2022680413, 2072147503, 2121614593, 2171081683, 2220548773, 2270015863, 2319482953, 2368950043, 2418417133, 2467884223, 2517351313, 2566818403, 2616285493, 2665752583, 2715219673, 2764686763, 2814153853, 2863620943, 2913088033, 2962555123, 3012022213, 3061489303, 3110956393, 3160423483, 3206907009, 3253390535, 3299874061, 3346357587, 3392841113, 3439324639, 3485808165] = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_multiB0_3532291691 : mesh (scalarTest 9690000000 9715000000 2651515152 12 11120040472 34184174597) 5000000000 3532291691 [3578775217, 3625258743, 3671742269, 3718225795, 3764709321, 3808160529, 3851611737, 3895062945, 3938514153, 3981965361, 4025416569, 4068867777, 4112318985, 4152777751, 4193236517, 4233695283, 4274154049, 4314612815, 4355071581, 4392961345, 4430851109, 4468740873, 4506630637, 4544520401, 4582410165, 4617595848, 4652781531, 4687967214, 4723152897, 4758338580, 4791271436, 4824204292, 4857137148, 4890070004, 4923002860, 4953729898, 4984456936] = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_multiB1_0 : mesh (scalarTest 9670000000 9690000000 2651515152 12 11120040472 34254625635) 3114008907 0 [127669736, 225546125, 316618896, 400231738, 477427936, 548752219, 614880531, 676956088, 739031645, 795146848, 851262051, 903515002, 955767953, 1008020904, 1056445455, 1104870006, 1153294557, 1201719108, 1250143659, 1295603787, 1341063915, 1386524043, 1431984171, 1477444299, 1522904427, 1568364555, 1613824683, 1659284811, 1704744939, 1750205067, 1795665195, 1841125323, 1886585451, 1932045579, 1977505707, 2022965835, 2068425963, 2113886091, 2159346219, 2204806347, 2250266475, 2295726603, 2341186731, 2386646859, 2432106987, 2477567115, 2523027243, 2568487371, 2613947499, 2659407627, 2704867755, 2750327883, 2795788011, 2841248139, 2886708267, 2932168395, 2977628523, 3023088651, 3068548779] = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_multiB1_3114008907 : mesh (scalarTest 9670000000 9690000000 2651515152 12 11120040472 34254625635) 5000000000 3114008907 [3159469035, 3204929163, 3250389291, 3295849419, 3341309547, 3386769675, 3432229803, 3477689931, 3523150059, 3568610187, 3614070315, 3659530443, 3704990571, 3750450699, 3795910827, 3841370955, 3886831083, 3932291211, 3977751339, 4023211467, 4068671595, 4114131723, 4159591851, 4205051979, 4250512107, 4295972235, 4338377168, 4380782101, 4423187034, 4465591967, 4507996900, 4550401833, 4589802038, 4629202243, 4668602448, 4708002653, 4747402858, 4784230059, 4821057260, 4857884461, 4894711662, 4931538863, 4965812793] = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_multiB2_0 : mesh (scalarTest 9655000000 9670000000 2651515152 12 11120040472 34307655214) 2763696147 0 [58703373, 111156882, 163610391, 216063900, 268517409, 320970918, 373424427, 425877936, 478331445, 530784954, 579290636, 627796318, 676302000, 721514021, 766726042, 811938063, 857150084, 902362105, 944747276, 987132447, 1029517618, 1071902789, 1114287960, 1156673131, 1199058302, 1241443473, 1283828644, 1326213815, 1368598986, 1410984157, 1453369328, 1495754499, 1538139670, 1580524841, 1622910012, 1665295183, 1707680354, 1750065525, 1792450696, 1834835867, 1877221038, 1919606209, 1961991380, 2004376551, 2051521203, 2098665855, 2145810507, 2192955159, 2240099811, 2287244463, 2334389115, 2381533767, 2428678419, 2475823071, 2522967723, 2570112375, 2617257027, 2664401679, 2711546331] = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_multiB2_2763696147 : mesh (scalarTest 9655000000 9670000000 2651515152 12 11120040472 34307655214) 5000000000 2763696147 [2815845963, 2867995779, 2920145595, 2972295411, 3024445227, 3076595043, 3128744859, 3180894675, 3233044491, 3285194307, 3337344123, 3389493939, 3441643755, 3493793571, 3545943387, 3598093203, 3650243019, 3702392835, 3754542651, 3806692467, 3858842283, 3910992099, 3963141915, 4015291731, 4067441547, 4116258442, 4165075337, 4213892232, 4262709127, 4311526022, 4360342917, 4406077769, 4451812621, 4497547473, 4543282325, 4589017177, 4631907990, 4674798803, 4717689616, 4760580429, 4803471242, 4843416523, 4883361804, 4923307085, 4963252366] = true := by decide +kernel


end PCMom
end SphMS

namespace SphMS
namespace PCMom

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_multiB30_0 : mesh (scalarTest 9648000000 9655000000 2364864865 16 11120040472 38442443745) 2505917667 0 [105569570, 191154342, 276739114, 354663040, 432586966, 502622562, 572658158, 635036372, 697414586, 754847604, 812280622, 869713640, 922304716, 974895792, 1027486868, 1080077944, 1129244831, 1178411718, 1227578605, 1276745492, 1325912379, 1375079266, 1424246153, 1473413040, 1522579927, 1571746814, 1620913701, 1670080588, 1719247475, 1768414362, 1817581249, 1866748136, 1915915023, 1965081910, 2014248797, 2063415684, 2112582571, 2161749458, 2210916345, 2260083232, 2309250119, 2358417006, 2407583893, 2456750780] = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_multiB30_2505917667 : mesh (scalarTest 9648000000 9655000000 2364864865 16 11120040472 38442443745) 4673124962 2505917667 [2555084554, 2604251441, 2653418328, 2702585215, 2751752102, 2800918989, 2850085876, 2899252763, 2948419650, 2997586537, 3046753424, 3095920311, 3145087198, 3194254085, 3243420972, 3292587859, 3341754746, 3390921633, 3440088520, 3489255407, 3538422294, 3587589181, 3636756068, 3685922955, 3735089842, 3784256729, 3833423616, 3882590503, 3931757390, 3980924277, 4030091164, 4079258051, 4128424938, 4177591825, 4226758712, 4272565645, 4318372578, 4364179511, 4409986444, 4455793377, 4501600310, 4544481473, 4587362636, 4630243799] = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_multiB30_4673124962 : mesh (scalarTest 9648000000 9655000000 2364864865 16 11120040472 38442443745) 5000000000 4673124962 [4716006125, 4756303824, 4796601523, 4836899222, 4877196921, 4917494620, 4955173088, 4992851556] = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_multiB31_0 : mesh (scalarTest 9642000000 9648000000 2364864865 16 11120040472 38466312037) 2357936429 0 [85731942, 159112514, 232493086, 301452256, 370411426, 439370596, 502044465, 564718334, 622022387, 679326440, 733010559, 786694678, 840378797, 890400872, 940422947, 990445022, 1040467097, 1090489172, 1137431663, 1184374154, 1231316645, 1278259136, 1325201627, 1372144118, 1419086609, 1466029100, 1512971591, 1559914082, 1606856573, 1653799064, 1700741555, 1747684046, 1794626537, 1841569028, 1888511519, 1935454010, 1982396501, 2029338992, 2076281483, 2123223974, 2170166465, 2217108956, 2264051447, 2310993938] = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_multiB31_2357936429 : mesh (scalarTest 9642000000 9648000000 2364864865 16 11120040472 38466312037) 4588685396 2357936429 [2404878920, 2451821411, 2498763902, 2545706393, 2592648884, 2639591375, 2686533866, 2733476357, 2780418848, 2832333100, 2884247352, 2936161604, 2988075856, 3039990108, 3091904360, 3143818612, 3195732864, 3247647116, 3299561368, 3351475620, 3403389872, 3455304124, 3507218376, 3559132628, 3611046880, 3662961132, 3714875384, 3766789636, 3818703888, 3870618140, 3922532392, 3974446644, 4023128546, 4071810448, 4120492350, 4169174252, 4217856154, 4266538056, 4315219958, 4360797531, 4406375104, 4451952677, 4497530250, 4543107823] = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_multiB31_4588685396 : mesh (scalarTest 9642000000 9648000000 2364864865 16 11120040472 38466312037) 5000000000 4588685396 [4631203350, 4673721304, 4716239258, 4758757212, 4801275166, 4841131373, 4880987580, 4920843787, 4960699994] = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_multiC0_0 : mesh (scalarTest 9632000000 9642000000 2215189873 20 11120040472 41086011568) 1321517910 0 [36305023, 72610046, 108915069, 145220092, 181525115, 217830138, 254135161, 290440184, 326745207, 366946263, 407147319, 447348375, 487549431, 527750487, 567951543, 605525100, 643098657, 680672214, 718245771, 755819328, 793392885, 828601220, 863809555, 899017890, 934226225, 969434560, 1004642895, 1039851230, 1075059565, 1110267900, 1145476235, 1180684570, 1215892905, 1251101240, 1286309575] = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_multiC0_1321517910 : mesh (scalarTest 9632000000 9642000000 2215189873 20 11120040472 41086011568) 2627970950 1321517910 [1356726245, 1391934580, 1427142915, 1462351250, 1497559585, 1532767920, 1567976255, 1603184590, 1638392925, 1673601260, 1708809595, 1744017930, 1779226265, 1814434600, 1849642935, 1884851270, 1920059605, 1955267940, 1990476275, 2025684610, 2060892945, 2096101280, 2131309615, 2166517950, 2201726285, 2236934620, 2276038253, 2315141886, 2354245519, 2393349152, 2432452785, 2471556418, 2510660051, 2549763684, 2588867317] = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_multiC0_2627970950 : mesh (scalarTest 9632000000 9642000000 2215189873 20 11120040472 41086011568) 4035701738 2627970950 [2667074583, 2706178216, 2745281849, 2784385482, 2823489115, 2862592748, 2901696381, 2940800014, 2979903647, 3019007280, 3058110913, 3097214546, 3136318179, 3175421812, 3214525445, 3253629078, 3292732711, 3331836344, 3370939977, 3410043610, 3449147243, 3488250876, 3527354509, 3566458142, 3605561775, 3644665408, 3683769041, 3722872674, 3761976307, 3801079940, 3840183573, 3879287206, 3918390839, 3957494472, 3996598105] = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_multiC0_4035701738 : mesh (scalarTest 9632000000 9642000000 2215189873 20 11120040472 41086011568) 5000000000 4035701738 [4074805371, 4113909004, 4153012637, 4192116270, 4231219903, 4270323536, 4309427169, 4346062337, 4382697505, 4419332673, 4455967841, 4492603009, 4529238177, 4565873345, 4600101310, 4634329275, 4668557240, 4702785205, 4737013170, 4771241135, 4803315064, 4835388993, 4867462922, 4899536851, 4931610780, 4963684709, 4993599455] = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_multiC1_0 : mesh (scalarTest 9624000000 9632000000 2215189873 20 11120040472 41120107026) 1070505575 0 [21274126, 42548252, 63822378, 85096504, 106370630, 127644756, 151295805, 174946854, 198597903, 225260319, 251922735, 278585151, 308758872, 338932593, 369106314, 399280035, 432841312, 466402589, 499963866, 533525143, 567086420, 600647697, 634208974, 667770251, 701331528, 734892805, 768454082, 802015359, 835576636, 869137913, 902699190, 936260467, 969821744, 1003383021, 1036944298] = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_multiC1_1070505575 : mesh (scalarTest 9624000000 9632000000 2215189873 20 11120040472 41120107026) 2327866861 1070505575 [1104066852, 1137628129, 1171189406, 1204750683, 1238311960, 1271873237, 1305434514, 1338995791, 1372557068, 1406118345, 1439679622, 1473240899, 1506802176, 1540363453, 1573924730, 1607486007, 1641047284, 1674608561, 1708169838, 1741731115, 1775292392, 1808853669, 1842414946, 1879757401, 1917099856, 1954442311, 1991784766, 2029127221, 2066469676, 2103812131, 2141154586, 2178497041, 2215839496, 2253181951, 2290524406] = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_multiC1_2327866861 : mesh (scalarTest 9624000000 9632000000 2215189873 20 11120040472 41120107026) 3807746965 2327866861 [2365209316, 2402551771, 2439894226, 2481344309, 2522794392, 2564244475, 2605694558, 2647144641, 2688594724, 2730044807, 2771494890, 2812944973, 2854395056, 2895845139, 2937295222, 2978745305, 3020195388, 3061645471, 3103095554, 3144545637, 3185995720, 3227445803, 3268895886, 3310345969, 3351796052, 3393246135, 3434696218, 3476146301, 3517596384, 3559046467, 3600496550, 3641946633, 3683396716, 3724846799, 3766296882] = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_multiC1_3807746965 : mesh (scalarTest 9624000000 9632000000 2215189873 20 11120040472 41120107026) 5000000000 3807746965 [3849197048, 3890647131, 3932097214, 3973547297, 4014997380, 4056447463, 4097897546, 4139347629, 4180797712, 4222247795, 4263697878, 4302401089, 4341104300, 4379807511, 4418510722, 4457213933, 4495917144, 4534620355, 4570796506, 4606972657, 4643148808, 4679324959, 4715501110, 4751677261, 4785557828, 4819438395, 4853318962, 4887199529, 4921080096, 4954960663, 4986521884] = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_multiC2_0 : mesh (scalarTest 9618000000 9624000000 2215189873 20 11120040472 41145715834) 859643431 0 [14175065, 28350130, 42525195, 56700260, 70875325, 85050390, 101101812, 117153234, 133204656, 151413071, 169621486, 187829901, 208874174, 229918447, 253202463, 276486479, 299770495, 326632199, 353493903, 380355607, 410311096, 440266585, 470222074, 500177563, 530133052, 560088541, 590044030, 619999519, 649955008, 679910497, 709865986, 739821475, 769776964, 799732453, 829687942] = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_multiC2_859643431 : mesh (scalarTest 9618000000 9624000000 2215189873 20 11120040472 41145715834) 2064273265 859643431 [889598920, 919554409, 949509898, 979465387, 1009420876, 1039376365, 1069331854, 1099287343, 1129242832, 1159198321, 1192412822, 1225627323, 1258841824, 1292056325, 1325270826, 1358485327, 1391699828, 1424914329, 1458128830, 1491343331, 1524557832, 1557772333, 1590986834, 1624201335, 1657415836, 1694402875, 1731389914, 1768376953, 1805363992, 1842351031, 1879338070, 1916325109, 1953312148, 1990299187, 2027286226] = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_multiC2_2064273265 : mesh (scalarTest 9618000000 9624000000 2215189873 20 11120040472 41145715834) 3580033122 2064273265 [2101260304, 2138247343, 2179235427, 2220223511, 2261211595, 2302199679, 2343187763, 2384175847, 2425163931, 2466152015, 2507140099, 2548128183, 2589116267, 2630104351, 2671092435, 2712080519, 2753068603, 2794056687, 2835044771, 2876032855, 2917020939, 2958009023, 2998997107, 3039985191, 3080973275, 3126342352, 3171711429, 3217080506, 3262449583, 3307818660, 3353187737, 3398556814, 3443925891, 3489294968, 3534664045] = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_multiC2_3580033122 : mesh (scalarTest 9618000000 9624000000 2215189873 20 11120040472 41145715834) 5000000000 3580033122 [3625402199, 3670771276, 3716140353, 3761509430, 3806878507, 3852247584, 3897616661, 3942985738, 3988354815, 4030974094, 4073593373, 4116212652, 4158831931, 4201451210, 4244070489, 4286689768, 4329309047, 4369207414, 4409105781, 4449004148, 4488902515, 4528800882, 4568699249, 4608597616, 4645727362, 4682857108, 4719986854, 4757116600, 4794246346, 4831376092, 4866021703, 4900667314, 4935312925, 4969958536] = true := by decide +kernel


end PCMom
end SphMS

namespace SphMS
namespace PCMom

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_multiC3_0 : mesh (scalarTest 9613000000 9618000000 2215189873 20 11120040472 41167080123) 341130724 0 [4430877, 8861754, 13292631, 17723508, 22154385, 26585262, 31536975, 36488688, 41440401, 46392114, 52006377, 57620640, 63234903, 69577110, 75919317, 82261524, 89558089, 96854654, 104952388, 113050122, 122093034, 131135946, 141284704, 151433462, 162866932, 174300402, 187213862, 200127322, 214727573, 229327824, 245823503, 262319182, 280903598, 299488014, 320309369] = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_multiC3_341130724 : mesh (scalarTest 9613000000 9618000000 2215189873 20 11120040472 41167080123) 1350701118 341130724 [364234759, 387338794, 410442829, 436236219, 462029609, 487822999, 513616389, 539409779, 565203169, 590996559, 616789949, 642583339, 668376729, 696949244, 725521759, 754094274, 782666789, 811239304, 839811819, 868384334, 896956849, 925529364, 954101879, 982674394, 1011246909, 1039819424, 1068391939, 1096964454, 1128681537, 1160398620, 1192115703, 1223832786, 1255549869, 1287266952, 1318984035] = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_multiC3_1350701118 : mesh (scalarTest 9613000000 9618000000 2215189873 20 11120040472 41167080123) 2712918742 1350701118 [1382418201, 1414135284, 1445852367, 1477569450, 1512671004, 1547772558, 1582874112, 1617975666, 1653077220, 1688178774, 1723280328, 1758381882, 1793483436, 1828584990, 1863686544, 1902513286, 1941340028, 1980166770, 2018993512, 2057820254, 2096646996, 2135473738, 2174300480, 2213127222, 2251953964, 2290780706, 2329607448, 2368434190, 2411494759, 2454555328, 2497615897, 2540676466, 2583737035, 2626797604, 2669858173] = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_multiC3_2712918742 : mesh (scalarTest 9613000000 9618000000 2215189873 20 11120040472 41167080123) 4263099226 2712918742 [2755979311, 2799039880, 2842100449, 2885161018, 2928221587, 2971282156, 3014342725, 3057403294, 3100463863, 3143524432, 3186585001, 3229645570, 3272706139, 3315766708, 3358827277, 3401887846, 3444948415, 3488008984, 3531069553, 3574130122, 3617190691, 3660251260, 3703311829, 3746372398, 3789432967, 3832493536, 3875554105, 3918614674, 3961675243, 4004735812, 4047796381, 4090856950, 4133917519, 4176978088, 4220038657] = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_multiC3_4263099226 : mesh (scalarTest 9613000000 9618000000 2215189873 20 11120040472 41167080123) 5000000000 4263099226 [4306159795, 4349220364, 4392280933, 4432380048, 4472479163, 4512578278, 4552677393, 4592776508, 4632875623, 4670515689, 4708155755, 4745795821, 4783435887, 4821075953, 4858716019, 4893792846, 4928869673, 4963946500, 4999023327] = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_multiC40_0 : mesh (scalarTest 9611000000 9613000000 2187500000 20 11120040472 41693211565) 975913749 0 [17494232, 34988464, 52482696, 69976928, 87471160, 104965392, 124577484, 144189576, 163801668, 185990808, 208179948, 230369088, 255843946, 281318804, 306793662, 335952283, 365110904, 394269525, 426583093, 458896661, 491210229, 523523797, 555837365, 588150933, 620464501, 652778069, 685091637, 717405205, 749718773, 782032341, 814345909, 846659477, 878973045, 911286613, 943600181] = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_multiC40_975913749 : mesh (scalarTest 9611000000 9613000000 2187500000 20 11120040472 41693211565) 2335556668 975913749 [1008227317, 1040540885, 1072854453, 1105168021, 1137481589, 1173343980, 1209206371, 1245068762, 1280931153, 1316793544, 1352655935, 1388518326, 1424380717, 1460243108, 1496105499, 1531967890, 1567830281, 1603692672, 1639555063, 1679449740, 1719344417, 1759239094, 1799133771, 1839028448, 1878923125, 1918817802, 1958712479, 1998607156, 2038501833, 2078396510, 2118291187, 2158185864, 2202528565, 2246871266, 2291213967] = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_multiC40_2335556668 : mesh (scalarTest 9611000000 9613000000 2187500000 20 11120040472 41693211565) 3931893904 2335556668 [2379899369, 2424242070, 2468584771, 2512927472, 2557270173, 2601612874, 2645955575, 2690298276, 2734640977, 2778983678, 2823326379, 2867669080, 2912011781, 2956354482, 3000697183, 3045039884, 3089382585, 3133725286, 3178067987, 3222410688, 3266753389, 3311096090, 3355438791, 3399781492, 3444124193, 3488466894, 3532809595, 3577152296, 3621494997, 3665837698, 3710180399, 3754523100, 3798865801, 3843208502, 3887551203] = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_multiC40_3931893904 : mesh (scalarTest 9611000000 9613000000 2187500000 20 11120040472 41693211565) 5000000000 3931893904 [3976236605, 4020579306, 4064922007, 4109264708, 4153607409, 4197950110, 4242292811, 4286635512, 4330978213, 4375320914, 4419663615, 4464006316, 4505547827, 4547089338, 4588630849, 4630172360, 4671713871, 4713255382, 4752085014, 4790914646, 4829744278, 4868573910, 4907403542, 4946233174, 4982276320] = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_multiC41_0 : mesh (scalarTest 9609000000 9611000000 2187500000 20 11120040472 41701875664) 762357269 0 [11346759, 22693518, 34040277, 45387036, 56733795, 68080554, 80893596, 93706638, 106519680, 120961348, 135403016, 149844684, 166501744, 183158804, 201648155, 220137506, 240718307, 261299108, 284186071, 307073034, 332400848, 357728662, 383056476, 411748717, 440440958, 469133199, 497825440, 526517681, 555209922, 583902163, 612594404, 641286645, 669978886, 698671127, 730514198] = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_multiC41_762357269 : mesh (scalarTest 9609000000 9611000000 2187500000 20 11120040472 41701875664) 2023626839 762357269 [794200340, 826043411, 857886482, 889729553, 921572624, 953415695, 985258766, 1017101837, 1048944908, 1080787979, 1112631050, 1144474121, 1176317192, 1208160263, 1243482461, 1278804659, 1314126857, 1349449055, 1384771253, 1420093451, 1455415649, 1490737847, 1526060045, 1561382243, 1596704441, 1632026639, 1671186659, 1710346679, 1749506699, 1788666719, 1827826739, 1866986759, 1906146779, 1945306799, 1984466819] = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_multiC41_2023626839 : mesh (scalarTest 9609000000 9611000000 2187500000 20 11120040472 41701875664) 3649675403 2023626839 [2062786859, 2101946879, 2145408605, 2188870331, 2232332057, 2275793783, 2319255509, 2362717235, 2406178961, 2449640687, 2493102413, 2536564139, 2580025865, 2623487591, 2666949317, 2710411043, 2753872769, 2797334495, 2840796221, 2884257947, 2927719673, 2975850055, 3023980437, 3072110819, 3120241201, 3168371583, 3216501965, 3264632347, 3312762729, 3360893111, 3409023493, 3457153875, 3505284257, 3553414639, 3601545021] = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_multiC41_3649675403 : mesh (scalarTest 9609000000 9611000000 2187500000 20 11120040472 41701875664) 5000000000 3649675403 [3697805785, 3745936167, 3794066549, 3842196931, 3890327313, 3938457695, 3986588077, 4034718459, 4079953882, 4125189305, 4170424728, 4215660151, 4260895574, 4306130997, 4351366420, 4396601843, 4438728356, 4480854869, 4522981382, 4565107895, 4607234408, 4649360921, 4688834035, 4728307149, 4767780263, 4807253377, 4846726491, 4886199605, 4922906437, 4959613269, 4996320101] = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_multiD0_0 : mesh (scalarTest 9606000000 9609000000 1804123711 43 11120040472 50532784605) 258000001 0 [10856466, 21712932, 32569398, 43425864, 54282330, 65138796, 75995262, 86851728, 99093332, 111334936, 123576540, 135818144, 149647154, 163476164, 177305174, 192701435, 208097696, 223493957, 240746979] = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_multiD0_258000001 : mesh (scalarTest 9606000000 9609000000 1804123711 43 11120040472 50532784605) 707039416 258000001 [275253023, 294601254, 313949485, 333297716, 354868459, 376439202, 398009945, 419580688, 443535582, 467490476, 491445370, 515400264, 539355158, 563310052, 587264946, 611219840, 635174734, 659129628, 683084522] = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_multiD0_707039416 : mesh (scalarTest 9606000000 9609000000 1804123711 43 11120040472 50532784605) 1206474160 707039416 [730994310, 754949204, 778904098, 802858992, 826813886, 850768780, 874723674, 898678568, 922633462, 946588356, 970543250, 994498144, 1020995146, 1047492148, 1073989150, 1100486152, 1126983154, 1153480156, 1179977158] = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_multiD0_1206474160 : mesh (scalarTest 9606000000 9609000000 1804123711 43 11120040472 50532784605) 1765108680 1206474160 [1232971162, 1259468164, 1285965166, 1312462168, 1338959170, 1365456172, 1391953174, 1418450176, 1444947178, 1471444180, 1500810630, 1530177080, 1559543530, 1588909980, 1618276430, 1647642880, 1677009330, 1706375780, 1735742230] = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_multiD0_1765108680 : mesh (scalarTest 9606000000 9609000000 1804123711 43 11120040472 50532784605) 2399133415 1765108680 [1794475130, 1823841580, 1853208030, 1882574480, 1911940930, 1944420429, 1976899928, 2009379427, 2041858926, 2074338425, 2106817924, 2139297423, 2171776922, 2204256421, 2236735920, 2269215419, 2301694918, 2334174417, 2366653916] = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_multiD0_2399133415 : mesh (scalarTest 9606000000 9609000000 1804123711 43 11120040472 50532784605) 3105973123 2399133415 [2431612914, 2464092413, 2496571912, 2529051411, 2565109018, 2601166625, 2637224232, 2673281839, 2709339446, 2745397053, 2781454660, 2817512267, 2853569874, 2889627481, 2925685088, 2961742695, 2997800302, 3033857909, 3069915516] = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_multiD0_3105973123 : mesh (scalarTest 9606000000 9609000000 1804123711 43 11120040472 50532784605) 3827125263 3105973123 [3142030730, 3178088337, 3214145944, 3250203551, 3286261158, 3322318765, 3358376372, 3394433979, 3430491586, 3466549193, 3502606800, 3538664407, 3574722014, 3610779621, 3646837228, 3682894835, 3718952442, 3755010049, 3791067656] = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_multiD0_3827125263 : mesh (scalarTest 9606000000 9609000000 1804123711 43 11120040472 50532784605) 4528313531 3827125263 [3863182870, 3899240477, 3935298084, 3971355691, 4007413298, 4043470905, 4079528512, 4115586119, 4151643726, 4187701333, 4223758940, 4257598339, 4291437738, 4325277137, 4359116536, 4392955935, 4426795334, 4460634733, 4494474132] = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_multiD0_4528313531 : mesh (scalarTest 9606000000 9609000000 1804123711 43 11120040472 50532784605) 5000000000 4528313531 [4559865716, 4591417901, 4622970086, 4654522271, 4686074456, 4717626641, 4749178826, 4778821035, 4808463244, 4838105453, 4867747662, 4897389871, 4927032080, 4956674289, 4984372401] = true := by decide +kernel


end PCMom
end SphMS

namespace SphMS
namespace PCMom

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_multiD1_0 : mesh (scalarTest 9604000000 9606000000 1804123711 43 11120040472 50543300423) 335514651 0 [14152401, 28304802, 42457203, 56609604, 70762005, 84914406, 99066807, 113219208, 129129372, 145039536, 160949700, 176859864, 194875039, 212890214, 230905389, 250925251, 270945113, 290964975, 313239813] = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_multiD1_335514651 : mesh (scalarTest 9604000000 9606000000 1804123711 43 11120040472 50543300423) 834515853 335514651 [357789489, 380064327, 405311634, 430558941, 455806248, 481053555, 506300862, 531548169, 556795476, 582042783, 607290090, 632537397, 657784704, 683032011, 708279318, 733526625, 758773932, 784021239, 809268546] = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_multiD1_834515853 : mesh (scalarTest 9604000000 9606000000 1804123711 43 11120040472 50543300423) 1377486133 834515853 [859763160, 885010467, 910257774, 935505081, 960752388, 985999695, 1013963012, 1041926329, 1069889646, 1097852963, 1125816280, 1153779597, 1181742914, 1209706231, 1237669548, 1265632865, 1293596182, 1321559499, 1349522816] = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_multiD1_1377486133 : mesh (scalarTest 9604000000 9606000000 1804123711 43 11120040472 50543300423) 1982944703 1377486133 [1405449450, 1433412767, 1461376084, 1489339401, 1517302718, 1548345517, 1579388316, 1610431115, 1641473914, 1672516713, 1703559512, 1734602311, 1765645110, 1796687909, 1827730708, 1858773507, 1889816306, 1920859105, 1951901904] = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_multiD1_1982944703 : mesh (scalarTest 9604000000 9606000000 1804123711 43 11120040472 50543300423) 2668979860 1982944703 [2013987502, 2048460784, 2082934066, 2117407348, 2151880630, 2186353912, 2220827194, 2255300476, 2289773758, 2324247040, 2358720322, 2393193604, 2427666886, 2462140168, 2496613450, 2531086732, 2565560014, 2600033296, 2634506578] = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_multiD1_2668979860 : mesh (scalarTest 9604000000 9606000000 1804123711 43 11120040472 50543300423) 3421277041 2668979860 [2703453142, 2737926424, 2772399706, 2810568961, 2848738216, 2886907471, 2925076726, 2963245981, 3001415236, 3039584491, 3077753746, 3115923001, 3154092256, 3192261511, 3230430766, 3268600021, 3306769276, 3344938531, 3383107786] = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_multiD1_3421277041 : mesh (scalarTest 9604000000 9606000000 1804123711 43 11120040472 50543300423) 4179663713 3421277041 [3459446296, 3497615551, 3535784806, 3573954061, 3612123316, 3650292571, 3688461826, 3726631081, 3764800336, 3802969591, 3841138846, 3879308101, 3917477356, 3955646611, 3993815866, 4031985121, 4070154376, 4108323631, 4143993672] = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_multiD1_4179663713 : mesh (scalarTest 9604000000 9606000000 1804123711 43 11120040472 50543300423) 4851930789 4179663713 [4215333754, 4251003795, 4286673836, 4322343877, 4358013918, 4393683959, 4429354000, 4462734238, 4496114476, 4529494714, 4562874952, 4596255190, 4629635428, 4663015666, 4696395904, 4727502881, 4758609858, 4789716835, 4820823812] = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_multiD1_4851930789 : mesh (scalarTest 9604000000 9606000000 1804123711 43 11120040472 50543300423) 5000000000 4851930789 [4883037766, 4914144743, 4943203847, 4972262951] = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_multiD2_0 : mesh (scalarTest 9602000000 9604000000 1804123711 43 11120040472 50553820622) 240194001 0 [10113170, 20226340, 30339510, 40452680, 50565850, 60679020, 70792190, 80905360, 92305841, 103706322, 115106803, 126507284, 139370651, 152234018, 165097385, 179417963, 193738541, 208059119, 224126560] = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_multiD2_240194001 : mesh (scalarTest 9602000000 9604000000 1804123711 43 11120040472 50553820622) 671050254 240194001 [256261442, 274337303, 292413164, 310489025, 330767202, 351045379, 371323556, 393828075, 416332594, 438837113, 461341632, 483846151, 506350670, 528855189, 551359708, 573864227, 596368746, 621262582, 646156418] = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_multiD2_671050254 : mesh (scalarTest 9602000000 9604000000 1804123711 43 11120040472 50553820622) 1176959162 671050254 [695944090, 720837926, 745731762, 770625598, 795519434, 820413270, 845307106, 870200942, 895094778, 919988614, 944882450, 969776286, 994670122, 1019563958, 1044457794, 1069351630, 1094245466, 1121816698, 1149387930] = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_multiD2_1176959162 : mesh (scalarTest 9602000000 9604000000 1804123711 43 11120040472 50553820622) 1749664803 1176959162 [1204530394, 1232101626, 1259672858, 1287244090, 1314815322, 1342386554, 1369957786, 1397529018, 1425100250, 1452671482, 1480242714, 1507813946, 1535385178, 1565996553, 1596607928, 1627219303, 1657830678, 1688442053, 1719053428] = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_multiD2_1749664803 : mesh (scalarTest 9602000000 9604000000 1804123711 43 11120040472 50553820622) 2402269603 1749664803 [1780276178, 1810887553, 1841498928, 1872110303, 1902721678, 1933333053, 1963944428, 1994555803, 2028531953, 2062508103, 2096484253, 2130460403, 2164436553, 2198412703, 2232388853, 2266365003, 2300341153, 2334317303, 2368293453] = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_multiD2_2402269603 : mesh (scalarTest 9602000000 9604000000 1804123711 43 11120040472 50553820622) 3125920287 2402269603 [2436245753, 2470221903, 2504198053, 2538174203, 2572150353, 2606126503, 2640102653, 2674078803, 2711732260, 2749385717, 2787039174, 2824692631, 2862346088, 2899999545, 2937653002, 2975306459, 3012959916, 3050613373, 3088266830] = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_multiD2_3125920287 : mesh (scalarTest 9602000000 9604000000 1804123711 43 11120040472 50553820622) 3878989427 3125920287 [3163573744, 3201227201, 3238880658, 3276534115, 3314187572, 3351841029, 3389494486, 3427147943, 3464801400, 3502454857, 3540108314, 3577761771, 3615415228, 3653068685, 3690722142, 3728375599, 3766029056, 3803682513, 3841335970] = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_multiD2_3878989427 : mesh (scalarTest 9602000000 9604000000 1804123711 43 11120040472 50553820622) 4593111899 3878989427 [3916642884, 3954296341, 3991949798, 4029603255, 4067256712, 4104910169, 4142563626, 4177932671, 4213301716, 4248670761, 4284039806, 4319408851, 4354777896, 4390146941, 4425515986, 4460885031, 4493941748, 4526998465, 4560055182] = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_multiD2_4593111899 : mesh (scalarTest 9602000000 9604000000 1804123711 43 11120040472 50553820622) 5000000000 4593111899 [4626168616, 4659225333, 4692282050, 4725338767, 4756119273, 4786899779, 4817680285, 4848460791, 4879241297, 4910021803, 4940802309, 4969542647, 4998282985] = true := by decide +kernel


end PCMom
end SphMS

namespace SphMS
namespace PCMom

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_multiD3_0 : mesh (scalarTest 9601000000 9602000000 1804123711 43 11120040472 50559082365) 365806873 0 [15463303, 30926606, 46389909, 61853212, 77316515, 92779818, 108243121, 123706424, 141057973, 158409522, 175761071, 193112620, 212761216, 232409812, 252058408, 273861721, 295665034, 317468347, 341637610] = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_multiD3_365806873 : mesh (scalarTest 9601000000 9602000000 1804123711 43 11120040472 50559082365) 898295845 365806873 [389976136, 414145399, 441042646, 467939893, 494837140, 521734387, 548631634, 575528881, 602426128, 629323375, 656220622, 683117869, 710015116, 736912363, 763809610, 790706857, 817604104, 844501351, 871398598] = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_multiD3_898295845 : mesh (scalarTest 9601000000 9602000000 1804123711 43 11120040472 50559082365) 1466292085 898295845 [925193092, 952090339, 978987586, 1005884833, 1032782080, 1059679327, 1086576574, 1113473821, 1140371068, 1167268315, 1197170692, 1227073069, 1256975446, 1286877823, 1316780200, 1346682577, 1376584954, 1406487331, 1436389708] = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_multiD3_1466292085 : mesh (scalarTest 9601000000 9602000000 1804123711 43 11120040472 50559082365) 2107939376 1466292085 [1496194462, 1526096839, 1555999216, 1585901593, 1615803970, 1645706347, 1675608724, 1708864928, 1742121132, 1775377336, 1808633540, 1841889744, 1875145948, 1908402152, 1941658356, 1974914560, 2008170764, 2041426968, 2074683172] = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_multiD3_2107939376 : mesh (scalarTest 9601000000 9602000000 1804123711 43 11120040472 50559082365) 2833471409 2107939376 [2141195580, 2174451784, 2207707988, 2244517601, 2281327214, 2318136827, 2354946440, 2391756053, 2428565666, 2465375279, 2502184892, 2538994505, 2575804118, 2612613731, 2649423344, 2686232957, 2723042570, 2759852183, 2796661796] = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_multiD3_2833471409 : mesh (scalarTest 9601000000 9602000000 1804123711 43 11120040472 50559082365) 3569663669 2833471409 [2870281022, 2907090635, 2943900248, 2980709861, 3017519474, 3054329087, 3091138700, 3127948313, 3164757926, 3201567539, 3238377152, 3275186765, 3311996378, 3348805991, 3385615604, 3422425217, 3459234830, 3496044443, 3532854056] = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_multiD3_3569663669 : mesh (scalarTest 9601000000 9602000000 1804123711 43 11120040472 50559082365) 4305855929 3569663669 [3606473282, 3643282895, 3680092508, 3716902121, 3753711734, 3790521347, 3827330960, 3864140573, 3900950186, 3937759799, 3974569412, 4011379025, 4048188638, 4084998251, 4121807864, 4158617477, 4195427090, 4232236703, 4269046316] = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_multiD3_4305855929 : mesh (scalarTest 9601000000 9602000000 1804123711 43 11120040472 50559082365) 4976847450 4305855929 [4342665542, 4379475155, 4416284768, 4450772621, 4485260474, 4519748327, 4554236180, 4588724033, 4623211886, 4657699739, 4692187592, 4724294438, 4756401284, 4788508130, 4820614976, 4852721822, 4884828668, 4916935514, 4946891482] = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_multiD3_4976847450 : mesh (scalarTest 9601000000 9602000000 1804123711 43 11120040472 50559082365) 5000000000 4976847450 [] = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_multiD4_0 : mesh (scalarTest 9600000000 9601000000 1804123711 43 11120040472 50564345203) 319828017 0 [13465395, 26930790, 40396185, 53861580, 67326975, 80792370, 94257765, 107723160, 122879214, 138035268, 153191322, 168347376, 185515161, 202682946, 219850731, 238957827, 258064923, 277172019, 298500018] = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_multiD4_319828017 : mesh (scalarTest 9600000000 9601000000 1804123711 43 11120040472 50564345203) 827163200 319828017 [341156016, 364841910, 388527804, 412213698, 435899592, 459585486, 485841037, 512096588, 538352139, 564607690, 590863241, 617118792, 643374343, 669629894, 695885445, 722140996, 748396547, 774652098, 800907649] = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_multiD4_827163200 : mesh (scalarTest 9600000000 9601000000 1804123711 43 11120040472 50564345203) 1378533736 827163200 [853418751, 879674302, 905929853, 932185404, 958440955, 984696506, 1010952057, 1037207608, 1063463159, 1089718710, 1115974261, 1145147536, 1174320811, 1203494086, 1232667361, 1261840636, 1291013911, 1320187186, 1349360461] = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_multiD4_1378533736 : mesh (scalarTest 9600000000 9601000000 1804123711 43 11120040472 50564345203) 2002960338 1378533736 [1407707011, 1436880286, 1466053561, 1495226836, 1524400111, 1553573386, 1582746661, 1615070790, 1647394919, 1679719048, 1712043177, 1744367306, 1776691435, 1809015564, 1841339693, 1873663822, 1905987951, 1938312080, 1970636209] = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_multiD4_2002960338 : mesh (scalarTest 9600000000 9601000000 1804123711 43 11120040472 50564345203) 2711563294 2002960338 [2035284467, 2067608596, 2103383857, 2139159118, 2174934379, 2210709640, 2246484901, 2282260162, 2318035423, 2353810684, 2389585945, 2425361206, 2461136467, 2496911728, 2532686989, 2568462250, 2604237511, 2640012772, 2675788033] = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_multiD4_2711563294 : mesh (scalarTest 9600000000 9601000000 1804123711 43 11120040472 50564345203) 3480135710 2711563294 [2747338555, 2783113816, 2818889077, 2854664338, 2890439599, 2926214860, 2965780635, 3005346410, 3044912185, 3084477960, 3124043735, 3163609510, 3203175285, 3242741060, 3282306835, 3321872610, 3361438385, 3401004160, 3440569935] = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_multiD4_3480135710 : mesh (scalarTest 9600000000 9601000000 1804123711 43 11120040472 50564345203) 4256844678 3480135710 [3519701485, 3559267260, 3598833035, 3638398810, 3677964585, 3717530360, 3757096135, 3796661910, 3836227685, 3875793460, 3915359235, 3954925010, 3994490785, 4034056560, 4071187913, 4108319266, 4145450619, 4182581972, 4219713325] = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_multiD4_4256844678 : mesh (scalarTest 9600000000 9601000000 1804123711 43 11120040472 50564345203) 4934984228 4256844678 [4293976031, 4331107384, 4368238737, 4403069469, 4437900201, 4472730933, 4507561665, 4542392397, 4577223129, 4612053861, 4646884593, 4679371300, 4711858007, 4744344714, 4776831421, 4809318128, 4841804835, 4874291542, 4904637885] = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_multiD4_4934984228 : mesh (scalarTest 9600000000 9601000000 1804123711 43 11120040472 50564345203) 5000000000 4934984228 [4965330571, 4995676914] = true := by decide +kernel


end PCMom
end SphMS

namespace SphMS
namespace PCMom

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_one100_0 : mesh (scalarTest 9900000000 9914529915 3431372549 6 10607181496 25894758204) 3614166086 0 [250000000, 500000000, 750000000, 899656492, 1018659389, 1117070553, 1201687378, 1276301327, 1343307641, 1404309392, 1460438653, 1512532486, 1561224993, 1609917500, 1653010452, 1696103404, 1734999589, 1773895774, 1809509912, 1845124050, 1878099186, 1911074322, 1941881048, 1972687774, 2003494500, 2031649306, 2059804112, 2087958918, 2114040080, 2140121242, 2166202404, 2190617445, 2215032486, 2239447527, 2263862568, 2286493741, 2309124914, 2331756087, 2354387260, 2375619037, 2396850814, 2418082591, 2439314368, 2460546145, 2480397893, 2500249641, 2520101389, 2539953137, 2559804885, 2579656633, 2598239779, 2616822925, 2635406071, 2653989217, 2672572363, 2691155509, 2709738655, 2728321801, 2745652265, 2762982729, 2780313193, 2797643657, 2814974121, 2832304585, 2849635049, 2866965513, 2884295977, 2901626441, 2917846431, 2934066421, 2950286411, 2966506401, 2982726391, 2998946381, 3015166371, 3031386361, 3047606351, 3063826341, 3080046331, 3096266321, 3112486311, 3127703843, 3142921375, 3158138907, 3173356439, 3188573971, 3203791503, 3219009035, 3234226567, 3249444099, 3264661631, 3279879163, 3295096695, 3310314227, 3325531759, 3340749291, 3355966823, 3371184355, 3385477398, 3399770441, 3414063484, 3428356527, 3442649570, 3456942613, 3471235656, 3485528699, 3499821742, 3514114785, 3528407828, 3542700871, 3556993914, 3571286957, 3585580000, 3599873043] = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_one100_3614166086 : mesh (scalarTest 9900000000 9914529915 3431372549 6 10607181496 25894758204) 4931357902 3614166086 [3628459129, 3642752172, 3657045215, 3670475308, 3683905401, 3697335494, 3710765587, 3724195680, 3737625773, 3751055866, 3764485959, 3777916052, 3791346145, 3804776238, 3818206331, 3831636424, 3845066517, 3858496610, 3871926703, 3885356796, 3898786889, 3912216982, 3925647075, 3938260956, 3950874837, 3963488718, 3976102599, 3988716480, 4001330361, 4013944242, 4026558123, 4039172004, 4051785885, 4064399766, 4077013647, 4089627528, 4102241409, 4114855290, 4127469171, 4140083052, 4152696933, 4164549961, 4176402989, 4188256017, 4200109045, 4211962073, 4223815101, 4235668129, 4247521157, 4259374185, 4271227213, 4283080241, 4294933269, 4306786297, 4318639325, 4330492353, 4342345381, 4354198409, 4365299892, 4376401375, 4387502858, 4398604341, 4409705824, 4420807307, 4431908790, 4443010273, 4454111756, 4465213239, 4476314722, 4487416205, 4498517688, 4509619171, 4520720654, 4531143589, 4541566524, 4551989459, 4562412394, 4572835329, 4583258264, 4593681199, 4604104134, 4614527069, 4624950004, 4635372939, 4645795874, 4656218809, 4666641744, 4676429558, 4686217372, 4696005186, 4705793000, 4715580814, 4725368628, 4735156442, 4744944256, 4754732070, 4764519884, 4774307698, 4784095512, 4793883326, 4803671140, 4812831989, 4821992838, 4831153687, 4840314536, 4849475385, 4858636234, 4867797083, 4876957932, 4886118781, 4895279630, 4904440479, 4913601328, 4922762177] = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_one100_4931357902 : mesh (scalarTest 9900000000 9914529915 3431372549 6 10607181496 25894758204) 5000000000 4931357902 [4939953627, 4948549352, 4957145077, 4965740802, 4974336527, 4982932252, 4991527977] = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_one118_0 : mesh (scalarTest 9915254237 9928571429 3431372549 6 10629677531 25863567114) 4253223926 0 [250000000, 500000000, 750000000, 945464201, 1090454197, 1209066088, 1310341235, 1399364368, 1479214686, 1551917446, 1618875200, 1681107530, 1739380318, 1797653106, 1849457477, 1901261848, 1948247051, 1995232254, 2038457633, 2081683012, 2121888682, 2162094352, 2199819210, 2237544068, 2275268926, 2309959691, 2344650456, 2379341221, 2411652014, 2443962807, 2476273600, 2508584393, 2538387342, 2568190291, 2597993240, 2627796189, 2655653120, 2683510051, 2711366982, 2739223913, 2767080844, 2793022153, 2818963462, 2844904771, 2870846080, 2896787389, 2922728698, 2946892334, 2971055970, 2995219606, 3019383242, 3043546878, 3067710514, 3091874150, 3114436008, 3136997866, 3159559724, 3182121582, 3204683440, 3227245298, 3249807156, 3272369014, 3293496723, 3314624432, 3335752141, 3356879850, 3378007559, 3399135268, 3420262977, 3441390686, 3462518395, 3482345529, 3502172663, 3521999797, 3541826931, 3561654065, 3581481199, 3601308333, 3621135467, 3640962601, 3660789735, 3679405550, 3698021365, 3716637180, 3735252995, 3753868810, 3772484625, 3791100440, 3809716255, 3828332070, 3846947885, 3865563700, 3883013971, 3900464242, 3917914513, 3935364784, 3952815055, 3970265326, 3987715597, 4005165868, 4022616139, 4040066410, 4057516681, 4073908127, 4090299573, 4106691019, 4123082465, 4139473911, 4155865357, 4172256803, 4188648249, 4205039695, 4221431141, 4237822587] = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_one118_4253223926 : mesh (scalarTest 9915254237 9928571429 3431372549 6 10629677531 25863567114) 5000000000 4253223926 [4268625265, 4284026604, 4299427943, 4314829282, 4330230621, 4345631960, 4361033299, 4376434638, 4391835977, 4407237316, 4421700126, 4436162936, 4450625746, 4465088556, 4479551366, 4494014176, 4508476986, 4522939796, 4537402606, 4551865416, 4566328226, 4579897888, 4593467550, 4607037212, 4620606874, 4634176536, 4647746198, 4661315860, 4674885522, 4688455184, 4702024846, 4715594508, 4728315504, 4741036500, 4753757496, 4766478492, 4779199488, 4791920484, 4804641480, 4817362476, 4830083472, 4842804468, 4855525464, 4867443434, 4879361404, 4891279374, 4903197344, 4915115314, 4927033284, 4938951254, 4950869224, 4962787194, 4974705164, 4986623134, 4997785186] = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_one141_0 : mesh (scalarTest 9929078014 9941860466 3431372549 6 10653934063 25842956166) 4601011826 0 [250000000, 500000000, 750000000, 983052064, 1146802235, 1279992140, 1393202760, 1492494119, 1581462222, 1662435242, 1737014373, 1806349693, 1871297914, 1936246135, 1994037937, 2051829739, 2104291275, 2156752811, 2205051954, 2253351097, 2298301087, 2343251077, 2385442471, 2427633865, 2469825259, 2508628975, 2547432691, 2586236407, 2622365475, 2658494543, 2694623611, 2728576540, 2762529469, 2796482398, 2830435327, 2862016354, 2893597381, 2925178408, 2956759435, 2986429419, 3016099403, 3045769387, 3075439371, 3105109355, 3132825264, 3160541173, 3188257082, 3215972991, 3243688900, 3271404809, 3297224460, 3323044111, 3348863762, 3374683413, 3400503064, 3426322715, 3450589909, 3474857103, 3499124297, 3523391491, 3547658685, 3571925879, 3596193073, 3618933952, 3641674831, 3664415710, 3687156589, 3709897468, 3732638347, 3755379226, 3778120105, 3799374177, 3820628249, 3841882321, 3863136393, 3884390465, 3905644537, 3926898609, 3948152681, 3968113697, 3988074713, 4008035729, 4027996745, 4047957761, 4067918777, 4087879793, 4107840809, 4127801825, 4146465202, 4165128579, 4183791956, 4202455333, 4221118710, 4239782087, 4258445464, 4277108841, 4295772218, 4313265350, 4330758482, 4348251614, 4365744746, 4383237878, 4400731010, 4418224142, 4435717274, 4453210406, 4469632786, 4486055166, 4502477546, 4518899926, 4535322306, 4551744686, 4568167066, 4584589446] = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_one141_4601011826 : mesh (scalarTest 9929078014 9941860466 3431372549 6 10653934063 25842956166) 5000000000 4601011826 [4616446409, 4631880992, 4647315575, 4662750158, 4678184741, 4693619324, 4709053907, 4724488490, 4739923073, 4755357656, 4769776328, 4784195000, 4798613672, 4813032344, 4827451016, 4841869688, 4856288360, 4870707032, 4885125704, 4899544376, 4913028322, 4926512268, 4939996214, 4953480160, 4966964106, 4980448052, 4993931998] = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_one173_0 : mesh (scalarTest 9942196531 9955156951 3431372549 6 10681862667 25837640119) 4718047481 0 [250000000, 500000000, 750000000, 1000000000, 1178524999, 1322065617, 1443443507, 1549537006, 1644373562, 1730530824, 1809763615, 1883326128, 1952149059, 2020971990, 2082063547, 2143155104, 2198487049, 2253818994, 2304648437, 2355477880, 2402678375, 2449878870, 2494083935, 2538289000, 2582494065, 2623007400, 2663520735, 2704034070, 2741620554, 2779207038, 2816793522, 2851988253, 2887182984, 2922377715, 2957572446, 2990145436, 3022718426, 3055291416, 3087864406, 3118313205, 3148762004, 3179210803, 3209659602, 3240108401, 3268372275, 3296636149, 3324900023, 3353163897, 3381427771, 3407896884, 3434365997, 3460835110, 3487304223, 3513773336, 3540242449, 3564906921, 3589571393, 3614235865, 3638900337, 3663564809, 3688229281, 3711373029, 3734516777, 3757660525, 3780804273, 3803948021, 3827091769, 3850235517, 3871853223, 3893470929, 3915088635, 3936706341, 3958324047, 3979941753, 4001559459, 4021854525, 4042149591, 4062444657, 4082739723, 4103034789, 4123329855, 4143624921, 4163919987, 4182882019, 4201844051, 4220806083, 4239768115, 4258730147, 4277692179, 4296654211, 4315616243, 4333396728, 4351177213, 4368957698, 4386738183, 4404518668, 4422299153, 4440079638, 4457860123, 4475640608, 4492228963, 4508817318, 4525405673, 4541994028, 4558582383, 4575170738, 4591759093, 4608347448, 4624935803, 4640454416, 4655973029, 4671491642, 4687010255, 4702528868] = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_one173_4718047481 : mesh (scalarTest 9942196531 9955156951 3431372549 6 10681862667 25837640119) 5000000000 4718047481 [4733566094, 4749084707, 4764603320, 4779154282, 4793705244, 4808256206, 4822807168, 4837358130, 4851909092, 4866460054, 4881011016, 4895561978, 4909233026, 4922904074, 4936575122, 4950246170, 4963917218, 4977588266, 4991259314] = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_one224_0 : mesh (scalarTest 9955357142 9967637541 3431372549 6 10717245387 25856404789) 4685500202 0 [250000000, 500000000, 750000000, 1000000000, 1187050856, 1335689759, 1460878051, 1569972306, 1667260573, 1755463656, 1836426872, 1911465469, 1981553492, 2047434577, 2113315662, 2172213494, 2231111326, 2284685956, 2338260586, 2387604682, 2436948778, 2482838413, 2528728048, 2571735872, 2614743696, 2657751520, 2697169970, 2736588420, 2776006870, 2812548709, 2849090548, 2885632387, 2919803985, 2953975583, 2988147181, 3022318779, 3053872643, 3085426507, 3116980371, 3148534235, 3177954238, 3207374241, 3236794244, 3266214247, 3293849522, 3321484797, 3349120072, 3376755347, 3404390622, 3430141839, 3455893056, 3481644273, 3507395490, 3533146707, 3557315346, 3581483985, 3605652624, 3629821263, 3653989902, 3678158541, 3700709443, 3723260345, 3745811247, 3768362149, 3790913051, 3813463953, 3834635941, 3855807929, 3876979917, 3898151905, 3919323893, 3940495881, 3961667869, 3981448142, 4001228415, 4021008688, 4040788961, 4060569234, 4080349507, 4100129780, 4118702704, 4137275628, 4155848552, 4174421476, 4192994400, 4211567324, 4230140248, 4248713172, 4266073289, 4283433406, 4300793523, 4318153640, 4335513757, 4352873874, 4370233991, 4387594108, 4403886011, 4420177914, 4436469817, 4452761720, 4469053623, 4485345526, 4501637429, 4517929332, 4534221235, 4549444202, 4564667169, 4579890136, 4595113103, 4610336070, 4625559037, 4640782004, 4656004971, 4671227938] = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_one224_4685500202 : mesh (scalarTest 9955357142 9967637541 3431372549 6 10717245387 25856404789) 5000000000 4685500202 [4699772466, 4714044730, 4728316994, 4742589258, 4756861522, 4771133786, 4785406050, 4799678314, 4813950578, 4827277339, 4840604100, 4853930861, 4867257622, 4880584383, 4893911144, 4907237905, 4920564666, 4933891427, 4947218188, 4959700634, 4972183080, 4984665526, 4997147972] = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_one310_0 : mesh (scalarTest 9967741935 9977220957 3431372549 6 10761911830 25908009162) 4542626191 0 [250000000, 500000000, 750000000, 1000000000, 1181016297, 1325826308, 1447974367, 1554500877, 1649514986, 1735639153, 1814659843, 1887854826, 1956173129, 2020341046, 2084508963, 2141772682, 2199036401, 2251027178, 2303017955, 2350812898, 2398607841, 2442973834, 2487339827, 2528843983, 2570348139, 2611852295, 2649790109, 2687727923, 2725665737, 2760747032, 2795828327, 2830909622, 2863640012, 2896370402, 2929100792, 2959856459, 2990612126, 3021367793, 3052123460, 3080662109, 3109200758, 3137739407, 3166278056, 3192981864, 3219685672, 3246389480, 3273093288, 3299797096, 3324583874, 3349370652, 3374157430, 3398944208, 3423730986, 3446926725, 3470122464, 3493318203, 3516513942, 3539709681, 3562905420, 3584495136, 3606084852, 3627674568, 3649264284, 3670854000, 3692443716, 3712683288, 3732922860, 3753162432, 3773402004, 3793641576, 3813881148, 3834120720, 3853016602, 3871912484, 3890808366, 3909704248, 3928600130, 3947496012, 3966391894, 3984138547, 4001885200, 4019631853, 4037378506, 4055125159, 4072871812, 4090618465, 4108365118, 4124972834, 4141580550, 4158188266, 4174795982, 4191403698, 4208011414, 4224619130, 4241226846, 4257834562, 4273332163, 4288829764, 4304327365, 4319824966, 4335322567, 4350820168, 4366317769, 4381815370, 4397312971, 4411844293, 4426375615, 4440906937, 4455438259, 4469969581, 4484500903, 4499032225, 4513563547, 4528094869] = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_one310_4542626191 : mesh (scalarTest 9967741935 9977220957 3431372549 6 10761911830 25908009162) 5000000000 4542626191 [4556212244, 4569798297, 4583384350, 4596970403, 4610556456, 4624142509, 4637728562, 4651314615, 4664900668, 4678486721, 4691238799, 4703990877, 4716742955, 4729495033, 4742247111, 4754999189, 4767751267, 4780503345, 4793255423, 4806007501, 4818759579, 4830696069, 4842632559, 4854569049, 4866505539, 4878442029, 4890378519, 4902315009, 4914251499, 4926187989, 4938124479, 4950060969, 4961272614, 4972484259, 4983695904, 4994907549] = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_one440_0 : mesh (scalarTest 9977272727 9984709481 3070175439 6 10810261365 28791842022) 5000000000 0 [250000000, 500000000, 750000000, 1000000000, 1250000000, 1425975276, 1573962069, 1702379212, 1816576550, 1919874451, 2014500900, 2102032625, 2183631903, 2260183434, 2336734965, 2404879080, 2473023195, 2534732279, 2596441363, 2653015070, 2709588777, 2761952144, 2814315511, 2863153232, 2911990953, 2957825786, 3003660619, 3049495452, 3091511859, 3133528266, 3175544673, 3214435545, 3253326417, 3292217289, 3328491556, 3364765823, 3401040090, 3435086014, 3469131938, 3503177862, 3537223786, 3568736059, 3600248332, 3631760605, 3663272878, 3692664992, 3722057106, 3751449220, 3780841334, 3808427780, 3836014226, 3863600672, 3891187118, 3918773564, 3944429179, 3970084794, 3995740409, 4021396024, 4047051639, 4071073616, 4095095593, 4119117570, 4143139547, 4167161524, 4191183501, 4213534826, 4235886151, 4258237476, 4280588801, 4302940126, 4325291451, 4346227873, 4367164295, 4388100717, 4409037139, 4429973561, 4450909983, 4471846405, 4491373561, 4510900717, 4530427873, 4549955029, 4569482185, 4589009341, 4608536497, 4626864615, 4645192733, 4663520851, 4681848969, 4700177087, 4718505205, 4736833323, 4755161441, 4772314622, 4789467803, 4806620984, 4823774165, 4840927346, 4858080527, 4875233708, 4892386889, 4909540070, 4925568156, 4941596242, 4957624328, 4973652414, 4989680500] = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_one655_0 : mesh (scalarTest 9984732824 10000000000 3431372549 6 10865454278 25821961318) 5000000000 0 [250000000, 500000000, 750000000, 1000000000, 1250000000, 1478512073, 1661055922, 1816793745, 1953817058, 2076945435, 2189271345, 2292911439, 2389385545, 2479826193, 2570266841, 2650772667, 2731278493, 2804265931, 2877253369, 2944278899, 3011304429, 3073457366, 3135610303, 3193686361, 3251762419, 3309838477, 3362805813, 3415773149, 3468740485, 3517578303, 3566416121, 3615253939, 3660658400, 3706062861, 3751467322, 3793956789, 3836446256, 3878935723, 3921425190, 3960599961, 3999774732, 4038949503, 4078124274, 4114518068, 4150911862, 4187305656, 4223699450, 4257714725, 4291730000, 4325745275, 4359760550, 4391710810, 4423661070, 4455611330, 4487561590, 4519511850, 4549211921, 4578911992, 4608612063, 4638312134, 4668012205, 4695772065, 4723531925, 4751291785, 4779051645, 4806811505, 4832878093, 4858944681, 4885011269, 4911077857, 4937144445, 4963211033, 4987497976] = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_two115_0 : mesh (scalarTest 9826086956 9830508475 3301886792 7 10626174227 27082845229) 1657329173 0 [250000000, 342008651, 427639079, 493272929, 547939127, 594869342, 636085599, 672875575, 706128836, 736512673, 764518485, 790518091, 814800238, 837594031, 860387824, 880649378, 900910932, 919199494, 937488056, 954183865, 970879674, 986269040, 1001658406, 1015960948, 1030263490, 1043648616, 1057033742, 1070418868, 1082652388, 1094885908, 1107119428, 1118430141, 1129740854, 1141051567, 1151607720, 1162163873, 1172720026, 1183276179, 1193013054, 1202749929, 1212486804, 1222223679, 1231312820, 1240401961, 1249491102, 1258580243, 1267669384, 1276122946, 1284576508, 1293030070, 1301483632, 1309937194, 1318390756, 1326278709, 1334166662, 1342054615, 1349942568, 1357830521, 1365718474, 1373606427, 1381494380, 1388865469, 1396236558, 1403607647, 1410978736, 1418349825, 1425720914, 1433092003, 1440463092, 1447834181, 1455205270, 1462576359, 1469947448, 1477318537, 1484242023, 1491165509, 1498088995, 1505012481, 1511935967, 1518859453, 1525782939, 1532706425, 1539629911, 1546553397, 1553476883, 1560400369, 1567323855, 1574247341, 1581170827, 1588094313, 1595017799, 1601941285, 1608864771, 1615788257, 1622711743, 1629635229, 1636558715, 1643482201, 1650405687] = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_two115_1657329173 : mesh (scalarTest 9826086956 9830508475 3301886792 7 10626174227 27082845229) 2608388346 1657329173 [1664252659, 1671176145, 1678099631, 1685023117, 1691946603, 1698870089, 1705793575, 1712717061, 1719640547, 1726564033, 1733487519, 1740411005, 1747334491, 1754257977, 1761181463, 1768104949, 1775028435, 1781951921, 1788875407, 1795798893, 1802722379, 1809645865, 1816569351, 1824249858, 1831930365, 1839610872, 1847291379, 1854971886, 1862652393, 1870332900, 1878013407, 1885693914, 1893374421, 1901054928, 1908735435, 1916415942, 1924096449, 1931776956, 1940276149, 1948775342, 1957274535, 1965773728, 1974272921, 1982772114, 1991271307, 1999770500, 2008269693, 2016768886, 2025268079, 2033767272, 2042266465, 2051722139, 2061177813, 2070633487, 2080089161, 2089544835, 2099000509, 2108456183, 2117911857, 2127367531, 2136823205, 2146278879, 2156744862, 2167210845, 2177676828, 2188142811, 2198608794, 2209074777, 2219540760, 2230006743, 2240472726, 2250938709, 2261404692, 2273075661, 2284746630, 2296417599, 2308088568, 2319759537, 2331430506, 2343101475, 2354772444, 2366443413, 2378114382, 2391064871, 2404015360, 2416965849, 2429916338, 2442866827, 2455817316, 2468767805, 2481718294, 2494668783, 2507619272, 2522014854, 2536410436, 2550806018, 2565201600, 2579597182, 2593992764] = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_two115_2608388346 : mesh (scalarTest 9826086956 9830508475 3301886792 7 10626174227 27082845229) 4637702140 2608388346 [2622783928, 2637179510, 2651575092, 2667559414, 2683543736, 2699528058, 2715512380, 2731496702, 2747481024, 2763465346, 2779449668, 2795433990, 2811418312, 2827402634, 2845236253, 2863069872, 2880903491, 2898737110, 2916570729, 2934404348, 2952237967, 2970071586, 2987905205, 3005738824, 3023572443, 3041406062, 3061262439, 3081118816, 3100975193, 3120831570, 3140687947, 3160544324, 3180400701, 3200257078, 3220113455, 3239969832, 3259826209, 3279682586, 3299538963, 3319395340, 3341367120, 3363338900, 3385310680, 3407282460, 3429254240, 3451226020, 3473197800, 3495169580, 3517141360, 3539113140, 3561084920, 3583056700, 3605028480, 3627000260, 3648972040, 3670943820, 3692915600, 3714887380, 3736859160, 3758830940, 3780802720, 3802774500, 3824746280, 3846718060, 3868689840, 3890661620, 3912633400, 3934605180, 3956576960, 3978548740, 4000520520, 4022492300, 4044464080, 4066435860, 4088407640, 4110379420, 4132351200, 4154322980, 4176294760, 4198266540, 4220238320, 4242210100, 4264181880, 4286153660, 4308125440, 4330097220, 4352069000, 4374040780, 4396012560, 4417984340, 4439956120, 4461927900, 4483899680, 4505871460, 4527843240, 4549815020, 4571786800, 4593758580, 4615730360] = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem test_two115_4637702140 : mesh (scalarTest 9826086956 9830508475 3301886792 7 10626174227 27082845229) 5000000000 4637702140 [4659673920, 4681645700, 4703617480, 4725589260, 4747561040, 4769532820, 4791504600, 4813476380, 4835448160, 4857419940, 4879391720, 4901363500, 4921976086, 4942588672, 4963201258, 4983813844] = true := by decide +kernel


end PCMom
end SphMS
