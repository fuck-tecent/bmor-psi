import Mathlib

namespace AquilaSpline
namespace NodeCert

def normUnit : ℕ := 36028797018963968
def posUnit : ℕ := 4194304
def rowUnit : ℕ := 1099511627776

def ceilDiv (a b : ℕ) := (a+(b-1))/b

def upperPower (k a b t : ℕ) := if t^k*b < a then t+1 else t

def sqrtUp (a b : ℕ) :=
  let z := a*normUnit^2
  upperPower 2 z b (Nat.sqrt (z/b))

def quartUp (a b : ℕ) :=
  let z := a*normUnit^4
  upperPower 4 z b (Nat.sqrt (Nat.sqrt (z/b)))

def rootTick (num den : ℤ) := sqrtUp num.toNat den.toNat

def displayTick (n : ℕ) := ceilDiv (n*rowUnit) normUnit

def curvatureBoundTick := ceilDiv (1023081*normUnit) 1000000

def deltaTick (h : ℤ) := ceilDiv normUnit 500 + 20*quartUp (h.toNat^3) ((5000*posUnit)^3)

def gaugeTick (t e d : ℕ) := sqrtUp (t^2*normUnit+d*e^2) (normUnit^3)

def curvatureTick (l : ℤ) (projectedCurvature : ℕ) :=
  projectedCurvature + ceilDiv (26834*curvatureBoundTick) 1000000 +
  ceilDiv (64430*sqrtUp l.toNat (32*posUnit)) 16384

def shortTickCalc (l h : ℤ) (projectedCurvature : ℕ) :=
  displayTick (gaugeTick (curvatureTick l projectedCurvature) curvatureBoundTick (deltaTick h))

def smoothTick (l : ℤ) (raw curvature projected : ℕ) :=
  projected + ceilDiv (26834*raw) 1000000 + ceilDiv (l.toNat^2*curvature) (posUnit^2*2048)

def doubleCap (s v : ℤ) (n : ℕ) := ceilDiv (s.toNat*v.toNat*n) (posUnit^2)

def sizeTick (l h s v : ℤ) (mode : ℕ) (raw curvature projected cappedCurvature : ℕ) :=
  if (mode=1 ∨ mode=2) ∧ v=0 then 0 else
    let t := smoothTick l raw curvature projected
    let u := if mode=2 then min t (doubleCap s v cappedCurvature) else t
    let e := if mode=2 then min raw (doubleCap s v curvatureBoundTick) else raw
    gaugeTick u e (deltaTick h)

noncomputable section

def tickValue (n : ℕ) : ℝ := (n:ℝ)/normUnit

def rowValue (n : ℕ) : ℝ := (n:ℝ)/rowUnit

def position (n : ℤ) : ℝ := (n:ℝ)/posUnit

theorem normUnit_pos : 0 < normUnit := by decide

theorem posUnit_pos : 0 < posUnit := by decide

theorem rowUnit_pos : 0 < rowUnit := by decide

theorem tickValue_nonneg (n : ℕ) : 0 ≤ tickValue n := by unfold tickValue normUnit; positivity

theorem tickValue_zero : tickValue 0 = 0 := by simp [tickValue]

theorem tickValue_add (a b : ℕ) : tickValue (a+b) = tickValue a+tickValue b := by simp [tickValue,add_div]

theorem tickValue_mul (a b : ℕ) : tickValue (a*b) = (a:ℝ)*tickValue b := by simp [tickValue,mul_div_assoc]

theorem tickValue_min (a b : ℕ) : tickValue (min a b) = min (tickValue a) (tickValue b) := by
  rw [tickValue,tickValue,tickValue,Nat.cast_min,min_div_div_right (by exact_mod_cast normUnit_pos.le)]

theorem ceilDiv_upper (a : ℕ) {b : ℕ} (hb : 0 < b) : a ≤ ceilDiv a b*b := by
  have ht := (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self ((a+(b-1))/b))
  rw [Nat.succ_mul] at ht
  unfold ceilDiv
  omega

theorem upperPower_proves (k a b t : ℕ) (ht : a ≤ (t+1)^k*b) : a ≤ (upperPower k a b t)^k*b := by
  by_cases h : t^k*b < a
  · simpa [upperPower,h] using ht
  · simpa [upperPower,h] using le_of_not_gt h

theorem sqrtUp_proves (a : ℕ) {b : ℕ} (hb : 0 < b) : a*normUnit^2 ≤ sqrtUp a b^2*b := by
  unfold sqrtUp
  apply upperPower_proves
  exact ((Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_sqrt' _)).le

theorem quartUp_proves (a : ℕ) {b : ℕ} (hb : 0 < b) : a*normUnit^4 ≤ quartUp a b^4*b := by
  let z := a*normUnit^4/b
  have h := Nat.sqrt_lt'.mp (Nat.lt_succ_sqrt' z.sqrt)
  unfold quartUp
  apply upperPower_proves
  refine ((Nat.div_lt_iff_lt_mul hb).mp ?_).le
  simpa only [← pow_mul,show 2*2=4 by decide] using h

theorem ceilValue (a : ℕ) {b : ℕ} (hb : 0 < b) : (a:ℝ)/b ≤ (ceilDiv a b : ℕ) := by
  apply (div_le_iff₀ (Nat.cast_pos.mpr hb)).mpr
  exact_mod_cast ceilDiv_upper a hb

theorem tick_ratio (a n : ℕ) {b : ℕ} (hb : 0 < b) : (a:ℝ)/b*tickValue n ≤ tickValue (ceilDiv (a*n) b) := by
  have h := ceilValue (a*n) hb
  push_cast at h
  unfold tickValue
  calc
    _ = ((a:ℝ)*n/b)/normUnit := by ring
    _ ≤ _ := div_le_div_of_nonneg_right h (by exact_mod_cast normUnit_pos.le)

theorem tick_sqrt_sq (a : ℕ) {b : ℕ} (hb : 0 < b) : (a:ℝ)/b ≤ tickValue (sqrtUp a b)^2 := by
  rw [tickValue,div_pow]
  apply (div_le_div_iff₀ (Nat.cast_pos.mpr hb) (pow_pos (Nat.cast_pos.mpr normUnit_pos) 2)).mpr
  exact_mod_cast sqrtUp_proves a hb

theorem tick_quart_pow (a : ℕ) {b : ℕ} (hb : 0 < b) : (a:ℝ)/b ≤ tickValue (quartUp a b)^4 := by
  rw [tickValue,div_pow]
  apply (div_le_div_iff₀ (Nat.cast_pos.mpr hb) (pow_pos (Nat.cast_pos.mpr normUnit_pos) 4)).mpr
  exact_mod_cast quartUp_proves a hb

theorem value_le_rootTick {x : ℝ} {n d : ℤ} (hx : 0 ≤ x) (hd : 0 < d) (he : x^2=(n:ℝ)/d) : x ≤ tickValue (rootTick n d) := by
  have hd' : (0:ℝ) < d := Int.cast_pos.mpr hd
  have hn' : (0:ℝ) ≤ n := by
    by_contra! h
    linarith only [div_neg_of_neg_of_pos h hd',he,sq_nonneg x]
  have hn : 0 ≤ n := by exact_mod_cast hn'
  have hnd : (0:ℕ) < d.toNat := by omega
  have hi := tick_sqrt_sq n.toNat hnd
  have hcn : (n.toNat:ℝ)=(n:ℝ) := by exact_mod_cast Int.toNat_of_nonneg hn
  have hcd : (d.toNat:ℝ)=(d:ℝ) := by exact_mod_cast Int.toNat_of_nonneg hd.le
  rw [hcn,hcd,← he] at hi
  exact (sq_le_sq₀ hx (tickValue_nonneg _)).mp hi

theorem displayTick_bound (n : ℕ) : tickValue n ≤ rowValue (displayTick n) := by
  have H := ceilValue (n*rowUnit) normUnit_pos
  push_cast at H
  unfold tickValue rowValue displayTick
  apply (le_div_iff₀ (Nat.cast_pos.mpr rowUnit_pos)).mpr
  convert H using 1; ring

end
end NodeCert
end AquilaSpline
