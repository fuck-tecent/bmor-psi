import Conjectures.Goldbach.BealFourHeight.Parameters

namespace Conjectures.Goldbach.BealFourHeightAux
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective Real

private theorem reciprocal (a : ℕ) (h : 2 ≤ a) :
    (1 : ℝ) / a = 1/2 ∨ (1 : ℝ) / a = 1/3 ∨ (1 : ℝ) / a = 1/4 ∨
    (1 : ℝ) / a = 1/5 ∨ (1 : ℝ) / a = 1/6 ∨ (1 : ℝ) / a ≤ 1/7 := by
  by_cases h7 : 7 ≤ a
  · right; right; right; right; right
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h7)
  interval_cases a <;> norm_num

set_option maxHeartbeats 3000000 in
private theorem saving (a b c : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (h : b*c + a*c + a*b < a*b*c) :
    (1 : ℝ)/a + 1/b + 1/c ≤ 1 - 1/42 := by
  have hp : (0:ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  have hq : (0:ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hr : (0:ℝ) < c := by exact_mod_cast (by omega : 0 < c)
  have hl : (1:ℝ)/a + 1/b + 1/c < 1 := by
    field_simp
    have h' : (b:ℝ)*c + a*c + a*b < a*b*c := by exact_mod_cast h
    linarith only [h']
  have h1 := reciprocal a ha
  have h2 := reciprocal b hb
  have h3 := reciprocal c hc
  clear h
  have hstep (r : ℝ) (e : r = 1/2 ∨ r = 1/3 ∨ r = 1/4 ∨ r = 1/5 ∨ r = 1/6 ∨ r ≤ 1/7) :
      420*r = 210 ∨ 420*r = 140 ∨ 420*r = 105 ∨ 420*r = 84 ∨ 420*r = 70 ∨ 420*r ≤ 60 := by
    rcases e with h|h|h|h|h|h <;> first | rw [h]; norm_num | right; right; right; right; right; linarith
  have hdisc (u v w : ℝ) (hu : u = 210 ∨ u = 140 ∨ u = 105 ∨ u = 84 ∨ u = 70 ∨ u ≤ 60)
      (hv : v = 210 ∨ v = 140 ∨ v = 105 ∨ v = 84 ∨ v = 70 ∨ v ≤ 60)
      (hw : w = 210 ∨ w = 140 ∨ w = 105 ∨ w = 84 ∨ w = 70 ∨ w ≤ 60)
      (hs : u+v+w < 420) (hu0 : 0 < u) (hv0 : 0 < v) (hw0 : 0 < w) : u+v+w ≤ 410 := by
    clear * - hu hv hw hs hu0 hv0 hw0
    grind (splits := 32)
  have hsave := hdisc _ _ _ (hstep _ h1) (hstep _ h2) (hstep _ h3) (by linarith only [hl])
    (by positivity) (by positivity) (by positivity)
  linarith only [hsave]

private theorem tripleExp (m t : ℕ) (h : m * 50 + 3 ≤ t) :
    2 * 2 ^ ((2 ^ ((2 ^ m : ℕ) ^ 50) : ℕ) ^ 3) ≤
      (2:ℕ) ^ (2 ^ (2 ^ t : ℕ) : ℕ) := by
  rw [← pow_mul, ← pow_mul, ← pow_succ']
  apply Nat.pow_le_pow_right (by decide)
  refine le_trans (show 2 ^ (2 ^ (m*50) * 3) + 1 ≤ (2:ℕ) ^ (2 ^ (m*50) * 3 + 1) from
    Nat.lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self _)) le_rfl) ?_
  apply Nat.pow_le_pow_right (by decide)
  have hp : 0 < (2:ℕ)^(m*50) := by positivity
  calc
    _ ≤ 2 ^ (m*50) * 4 := by omega
    _ = 2 ^ (m*50 + 2) := by rw [pow_add]; rfl
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

private theorem towerAux (z n : ℕ) (hn : 500000007 ≤ n) (hz : Real.log z < (heightThreshold (1/42) : ℝ)) :
    z ≤ (fun u : ℕ => 2^u)^[4] n := by
  let v : ℕ := 2 ^ (2 ^ (2 ^ n : ℕ) : ℕ)
  have h : 2 * heightThreshold (1/42) ≤ v := by
    apply tripleExp
    have hm : ⌈(64000:ℝ) / (1/42)⌉₊ ≤ 2688000 := Nat.ceil_le.mpr (by norm_num)
    change ⌈(64000:ℝ) / (1/42)⌉₊ * 50 + 3 ≤ n
    omega
  have haux (u w k : ℕ) (h1 : 2*k ≤ w) (h2 : Real.log u < k) : u ≤ 2^w := by
    by_contra! he
    have he' : ((2:ℝ)^w) ≤ u := by exact_mod_cast he.le
    have h3 := Real.log_le_log (by positivity) he'
    rw [Real.log_pow] at h3
    have h4 : 2*(k:ℝ) ≤ w := by exact_mod_cast h1
    nlinarith only [h2,h3,h4, mul_le_mul_of_nonneg_left
      (show (1:ℝ)/2 ≤ Real.log 2 by linarith only [Real.log_two_gt_d9]) (Nat.cast_nonneg (α := ℝ) w)]
  change z ≤ 2 ^ v
  exact haux z v _ h hz

private theorem logpart (x a n : ℕ) (hx : 0 < x) (ha : 2 ≤ a) (h : x^a ≤ n) :
    Real.log x ≤ (1 : ℝ)/a * Real.log n := by
  have hp : (0:ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  have hk := Real.log_le_log (by positivity : 0 < (x:ℝ)^a) (show (x:ℝ)^a ≤ n by exact_mod_cast h)
  rw [Real.log_pow] at hk
  rw [one_div, le_inv_mul_iff₀ hp]
  exact hk

theorem height (bound : LogRadicalBound)
    (x y z a b c : ℕ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (hs : b*c + a*c + a*b < a*b*c) (hp : Nat.Coprime (x^a) (y^b))
    (he : x^a+y^b = z^c) : z^c ≤ (fun u : ℕ => 2^u)^[4] 500000007 := by
  apply towerAux _ _ le_rfl
  by_contra! hh
  have hrad := bound (1/42) (by norm_num) (by norm_num) _ _ _
    (pow_pos hx a) (pow_pos hy b) he hp hh
  have hpf : (x^a*y^b*z^c).primeFactors = (x*y*z).primeFactors := by
    simp only [Nat.primeFactors_mul (by positivity : x^a*y^b ≠ 0) (by positivity : z^c ≠ 0),
      Nat.primeFactors_mul (by positivity : x^a ≠ 0) (by positivity : y^b ≠ 0),
      Nat.primeFactors_mul (by positivity : x*y ≠ 0) hz.ne', Nat.primeFactors_mul hx.ne' hy.ne',
      Nat.primeFactors_pow x (by omega : a ≠ 0), Nat.primeFactors_pow y (by omega : b ≠ 0),
      Nat.primeFactors_pow z (by omega : c ≠ 0)]
  have hr : radical (x^a*y^b*z^c) ≤ x*y*z := by
    unfold radical
    rw [hpf]
    exact Nat.le_of_dvd (by positivity) (Nat.prod_primeFactors_dvd _)
  have hh' := hrad.trans_le (Real.log_le_log
    (Nat.cast_pos.mpr (OAI.NumberTheory.ABC.Rational.Probes.radical_pos _)) (Nat.cast_le.mpr hr))
  rw [Nat.cast_mul,Nat.cast_mul, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)] at hh'
  have hsave := mul_le_mul_of_nonneg_right (saving a b c ha hb hc hs)
    (Real.log_natCast_nonneg (z^c))
  linarith only [hh', hsave, logpart x a (z^c) hx ha (by omega),
    logpart y b (z^c) hy hb (by omega), logpart z c (z^c) hz hc le_rfl]

end Conjectures.Goldbach.BealFourHeightAux
