import Conjectures.TwinPrimes.JointQuadraticPriceForTwoPairsWithLiveColumnWeights.Basics

namespace Joint
open Finset
noncomputable section
open scoped Classical

theorem jed_quad {s b R h C : ℝ} (P : Params s b R h C) (X Y : ℝ) :
    F0 R h C X Y - (1-b)*E0 R h C X Y + (1-b)^2*D0 h X Y =
      ((1-R)+(1-b)^2-R*(1-b))*(Y-s*(X+Y))^2 := by
  have he := P.equal
  unfold basic row at he
  unfold F0 E0 D0 con
  linear_combination (X+Y)^2*he + (X+Y)*(Y-s*(X+Y))*P.stat1

theorem jed_linear {s b R h C p q : ℝ} (P : Params s b R h C)
    (hp : s*p = (2*b-1)*(2-2*h)) (hq : (1-s)*q = R+C-2*b) (X Y : ℝ) :
    2*(1-b)*D0 h X Y - E0 R h C X Y = (Y-s*(X+Y))*(p*X+q*Y) := by
  have ht : 0 < s*(1-s) := mul_pos (by linarith only [P.sb.1]) (by linarith only [P.sb.2])
  have hv : 2*(1-b)*(2-2*h)-(4-2*R-2*h-C) = (1-s)*p-s*q := by
    apply mul_left_cancel₀ ht.ne'
    linear_combination -P.stat2 - (1-s)^2*hp + s^2*hq
  unfold D0 E0
  linear_combination X^2*hp + X*Y*hv - Y^2*hq

theorem jed_tilt {s b R h C t : ℝ} (P : Params s b R h C)
    (ht : (1-s)*t = 2-R-C) (X Y : ℝ) :
    (2-R-C)*Y - tilt s R C*X = (Y-s*(X+Y))*t := by
  have hs : 0 < 1-s := by linarith only [P.sb.2]
  have he : tilt s R C = s*t := by
    unfold tilt
    apply (div_eq_iff hs.ne').mpr
    linear_combination -s*ht
  rw [he]
  linear_combination -Y*ht

theorem jed_factor {s b R h C p q t : ℝ} (P : Params s b R h C)
    (hp : s*p = (2*b-1)*(2-2*h)) (hq : (1-s)*q = R+C-2*b) (ht : (1-s)*t = 2-R-C)
    (X Y : ℝ) :
    core s R h C X Y = (Y-s*(X+Y))^2 *
      ((4*((1-R)+(1-b)^2-R*(1-b))-t^2)*D0 h X Y - (p*X+q*Y)^2) := by
  calc
    _ = 4*D0 h X Y*(F0 R h C X Y-(1-b)*E0 R h C X Y+(1-b)^2*D0 h X Y) -
        (2*(1-b)*D0 h X Y - E0 R h C X Y)^2 -
        D0 h X Y*((2-R-C)*Y-tilt s R C*X)^2 := by unfold core; ring
    _ = _ := by
      rw [jed_quad P, jed_linear P hp hq, jed_tilt P ht]
      ring

theorem jed_lower {h X Y A p q : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (hh : 1 ≤ 2-2*h)
    (ha : 1 ≤ A) (hp : 0 ≤ p ∧ p ≤ 0.7) (hq : 0 ≤ q ∧ q ≤ 0.7) :
    0.01*(X+Y)^2 ≤ A*D0 h X Y - (p*X+q*Y)^2 := by
  have hd : 0.5*(X+Y)^2 ≤ D0 h X Y := by
    unfold D0
    linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg X),
      mul_le_mul_of_nonneg_right hh (mul_nonneg hx hy), sq_nonneg X, sq_nonneg Y]
  have hda := mul_le_mul ha hd (by positivity) (by linarith only [ha])
  have hl : p*X+q*Y ≤ 0.7*(X+Y) := by
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right hp.2 hx) (mul_le_mul_of_nonneg_right hq.2 hy)
  have hn := add_nonneg (mul_nonneg hp.1 hx) (mul_nonneg hq.1 hy)
  linarith only [hda, pow_le_pow_left₀ hn hl 2]

theorem jed_const {s b R h C t : ℝ} (P : Params s b R h C)
    (ht : (1-s)*t = 2-R-C) :
    1 ≤ 4*((1-R)+(1-b)^2-R*(1-b))-t^2 := by
  have hs : (0.5:ℝ) ≤ 1-s := by linarith only [P.sb.2]
  have hs' : 0 < 1-s := by linarith only [hs]
  have ht0 : 0 ≤ t := nonneg_of_mul_nonneg_right
    (by rw [ht]; linarith only [P.rb.2,P.cb.2]) hs'
  have ht1 : t ≤ 1.31 := by
    apply le_of_mul_le_mul_left _ hs'
    rw [ht]
    linarith only [P.rb.1,P.cb.1,hs]
  have hb : (0.49:ℝ) ≤ 1-b := by linarith only [P.bb.2]
  have hr : R*(1-b) ≤ 0.36*0.5 :=
    mul_le_mul (by linarith only [P.rb.2]) (by linarith only [P.bb.1])
      (by linarith only [hb]) (by norm_num)
  linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.49) hb 2,
    pow_le_pow_left₀ ht0 ht1 2, P.rb.2, hr]

theorem edge {s b R h C X Y : ℝ} (P : Params s b R h C) (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    0 ≤ core s R h C X Y ∧ (core s R h C X Y = 0 → Y = s*(X+Y)) := by
  have hs : 0 < s := by linarith only [P.sb.1]
  have hs' : 0 < 1-s := by linarith only [P.sb.2]
  have hh : 1 ≤ 2-2*h := by linarith only [P.hb.2]
  let p := (2*b-1)*(2-2*h)/s
  let q := (R+C-2*b)/(1-s)
  let t := (2-R-C)/(1-s)
  have ep : s*p = (2*b-1)*(2-2*h) := mul_div_cancel₀ _ hs.ne'
  have eq : (1-s)*q = R+C-2*b := mul_div_cancel₀ _ hs'.ne'
  have et : (1-s)*t = 2-R-C := mul_div_cancel₀ _ hs'.ne'
  have hp : 0 ≤ p ∧ p ≤ 0.7 := by
    constructor
    · exact div_nonneg (mul_nonneg (by linarith only [P.bb.1]) (by linarith only [hh])) hs.le
    · apply (div_le_iff₀ hs).mpr
      have hu : (2*b-1)*(2-2*h) ≤ 0.01*2 :=
        mul_le_mul (by linarith only [P.bb.2]) (by linarith only [P.hb.1])
          (by linarith only [hh]) (by norm_num)
      linarith only [P.sb.1,hu]
  have hq : 0 ≤ q ∧ q ≤ 0.7 := by
    constructor
    · exact div_nonneg (by linarith only [P.rb.1,P.cb.1,P.bb.2]) hs'.le
    · apply (div_le_iff₀ hs').mpr
      linarith only [P.rb.2,P.cb.2,P.bb.1,P.sb.2]
  have hl := jed_lower hx hy hh (jed_const P et) hp hq
  rw [jed_factor P ep eq et]
  refine ⟨mul_nonneg (sq_nonneg _) (le_trans (by positivity) hl), ?_⟩
  intro hz
  rcases mul_eq_zero.mp hz with hd|hd
  · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hd)
  · rw [hd] at hl
    have hxy : X+Y = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith only [hl]) (sq_nonneg _))
    rw [hxy, mul_zero]
    linarith only [hx,hy,hxy]

end
end Joint
