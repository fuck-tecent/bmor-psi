import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Nat.Totient
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.GCongr
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/- Adapted from AlpogeRouteRatiosSqrtMellinTotalExterior at 7040784bc0bc66df.
   The two scalar estimates below use the shorter height 30 log(2q)+60. -/
namespace ShortCutDecay

theorem bound (R : ℝ) (hR : 1 ≤ R) :
    Real.exp (-(5/4 : ℝ)*(30*Real.log R+60)) ≤ 1/((2:ℝ)^108*R^37) := by
  have hp : 0 < R := by linarith
  have hn (x : ℝ) (hx : 0<x) (n : ℕ) : Real.exp ((n:ℝ)*Real.log x) = x^n := by
    rw [Real.exp_nat_mul,Real.exp_log hx]
  calc
    _ ≤ Real.exp (-(108*Real.log 2+37*Real.log R)) := Real.exp_le_exp.mpr (by
      linarith only [Real.log_two_lt_d9,Real.log_nonneg hR])
    _ = _ := by
      rw [Real.exp_neg, Real.exp_add, show Real.exp (108*Real.log 2)=(2:ℝ)^108 from hn 2 (by norm_num) 108,
        show Real.exp (37*Real.log R)=R^37 from hn R hp 37,one_div]

end ShortCutDecay


namespace ShortCutActual

noncomputable def tailA (k a b x : ℝ) : ℝ :=
  a / k + (5*a+b)*(x/k+1/k^2) +
    (4*a+5*b)*(x^2/k+2*x/k^2+2/k^3) +
    4*b*(x^3/k+3*x^2/k^2+6*x/k^3+6/k^4)

private theorem tailA_le {a b U x : ℝ}
    (ha : 0 ≤ a) (_hb : 0 ≤ b) (hU : 0 ≤ U) (hx : 0 ≤ x)
    (haU : a ≤ 11*U) (hbU : b ≤ U) :
    tailA (5/4) a b x ≤ 256*(x+1)^3*U := by
  have h0 : a/(5/4 : ℝ) ≤ 11*U := (div_le_self ha (by norm_num)).trans haU
  have h1 : x/(5/4 : ℝ)+1/(5/4 : ℝ)^2 ≤ x+1 := by
    norm_num
    linarith
  have h2 : x^2/(5/4 : ℝ)+2*x/(5/4 : ℝ)^2+2/(5/4 : ℝ)^3 ≤ x^2+2*x+2 := by
    norm_num
    nlinarith [sq_nonneg x]
  have h3 : x^3/(5/4 : ℝ)+3*x^2/(5/4 : ℝ)^2+6*x/(5/4 : ℝ)^3+6/(5/4 : ℝ)^4 ≤
      x^3+3*x^2+6*x+6 := by
    norm_num
    nlinarith [sq_nonneg x, pow_nonneg hx 3]
  have hc1 : 5*a+b ≤ 56*U := by linarith
  have hc2 : 4*a+5*b ≤ 49*U := by linarith
  have hc3 : 4*b ≤ 4*U := by linarith
  calc
    tailA (5/4) a b x ≤
        11*U+56*U*(x+1)+49*U*(x^2+2*x+2)+4*U*(x^3+3*x^2+6*x+6) := by
      unfold tailA
      exact add_le_add (add_le_add (add_le_add h0
        (mul_le_mul hc1 h1 (by positivity) (by positivity)))
        (mul_le_mul hc2 h2 (by positivity) (by positivity)))
        (mul_le_mul hc3 h3 (by positivity) (by positivity))
    _ = (11+56*(x+1)+49*(x^2+2*x+2)+4*(x^3+3*x^2+6*x+6))*U := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hU
      nlinarith [sq_nonneg x, pow_nonneg hx 3]

theorem bound (q η : ℝ) (hq : 3 ≤ q) (hη : 0 < η) (hη' : η ≤ 1/16) :
    let L := Real.log (2*q)
    let m := 3/(2*η)-1
    let a := 2+5*(3/2-η)+m*(4+L/2)
    let b := m/4
    let k : ℝ := 5/4
    8*Real.exp 20*(20:ℝ)^(-2-2*η)*q*Real.exp (-k*(30*L+60))*
      tailA k a b 0*tailA k a b (30*L+60) ≤ 1 / ((2:ℝ)^100 * q^2 * η^2) := by
  intro L m a b k
  let R := 2*q
  have hqp : 0 < q := by linarith
  have hRp : 0 < R := by dsimp [R]; positivity
  have hqR : q ≤ R := by dsimp [R]; linarith
  have hR4 : 4 ≤ R := by dsimp [R]; linarith
  have hL : 1 ≤ L := (Real.le_log_iff_exp_le hRp).2 (Real.exp_one_lt_three.le.trans (by
    dsimp [R]
    linarith))
  have hL0 : 0 ≤ L := by linarith
  have hLR : L ≤ R := Real.log_le_self hRp.le
  have hmη : m * η = 3/2-η := by
    dsimp [m]
    field_simp [hη.ne']
  have hm : 0 ≤ m := by
    apply nonneg_of_mul_nonneg_left _ hη
    rw [hmη]
    linarith
  have ha : 0 ≤ a := by
    dsimp only [a]
    have : 0 ≤ (3:ℝ)/2-η := by linarith
    positivity
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  have haU : a ≤ 11*(R/η) := by
    have h1 : (2+5*(3/2-η))*η ≤ 10*(1/16 : ℝ) :=
      mul_le_mul (by linarith) hη' hη.le (by norm_num)
    have h2 : (3/2-η)*(4+L/2) ≤ (3/2 : ℝ)*(4+L/2) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    rw [← mul_div_assoc, le_div_iff₀ hη]
    calc
      a*η = (2+5*(3/2-η))*η + (3/2-η)*(4+L/2) := by
        dsimp only [a]
        rw [add_mul, mul_right_comm m, hmη]
      _ ≤ _ := by linarith
  have hbU : b ≤ R/η := by
    rw [le_div_iff₀ hη]
    dsimp only [b]
    rw [div_mul_eq_mul_div, hmη]
    linarith
  have hA0 : tailA k a b 0 ≤ (2:ℝ)^8 * (R/η) := by
    have h := tailA_le ha hb (div_nonneg hRp.le hη.le) (by norm_num : 0 ≤ (0:ℝ)) haU hbU
    norm_num at h ⊢
    exact h
  have hAT : tailA k a b (30*L+60) ≤ (2:ℝ)^29 * R^3 * (R/η) := by
    have hT0 : 0 ≤ 30*L+60 := by positivity
    have h := tailA_le ha hb (div_nonneg hRp.le hη.le) hT0 haU hbU
    refine h.trans ?_
    have hT : 30*L+60+1 ≤ 128*R := by linarith only [hLR,hR4]
    have hp := pow_le_pow_left₀ (show 0 ≤ 30*L+60+1 by positivity) hT 3
    calc
      256*(30*L+60+1)^3*(R/η) ≤ 256*(128*R)^3*(R/η) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by norm_num)) (by positivity)
      _ = _ := by ring
  have hAT0 : 0 ≤ tailA k a b (30*L+60) := by
    unfold tailA
    dsimp only [k]
    positivity
  have hA00 : 0 ≤ tailA k a b 0 := by
    unfold tailA
    dsimp only [k]
    positivity
  have hExp : Real.exp 20 ≤ (2:ℝ)^32 := by
    rw [show (20:ℝ) = (20:ℕ)*1 by norm_num, Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le 20).trans (by norm_num)
  have hTwenty : (20:ℝ)^(-2-2*η) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  have hR6 : (6:ℝ) ≤ R := by dsimp [R]; linarith
  have hDecay := ShortCutDecay.bound R (by linarith only [hR6])
  change Real.exp (-k*(30*L+60)) ≤ 1/((2:ℝ)^108*R^37) at hDecay
  calc
    _ ≤ 8*(2:ℝ)^32*1*R*(1/((2:ℝ)^108*R^37))*((2:ℝ)^8*(R/η))*((2:ℝ)^29*R^3*(R/η)) := by
      gcongr
    _ = (2:ℝ)^72*R^6 / ((2:ℝ)^108*R^37*η^2) := by ring
    _ ≤ _ := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      have hb : (2:ℝ)^64 ≤ R^29 := (by norm_num : (2:ℝ)^64 ≤ (6:ℝ)^29).trans
        (pow_le_pow_left₀ (by norm_num) hR6 29)
      have hc := mul_le_mul hb (pow_le_pow_left₀ hqp.le hqR 2) (sq_nonneg q) (pow_nonneg hRp.le 29)
      calc
        _ = ((2:ℝ)^108*R^6*η^2)*((2:ℝ)^64*q^2) := by ring
        _ ≤ ((2:ℝ)^108*R^6*η^2)*(R^29*R^2) := mul_le_mul_of_nonneg_left hc (by positivity)
        _ = _ := by ring

end ShortCutActual



namespace ShortCutReflected

noncomputable def A (x : ℝ) : ℝ :=
  (1+x)^2/(5/4)+2*(1+x)/(5/4)^2+2/(5/4)^3

private theorem A_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ A x := by
  unfold A
  positivity

private theorem A_le {x : ℝ} (hx : 0 ≤ x) : A x ≤ 4 * (1+x)^2 := by
  unfold A
  norm_num
  nlinarith only [hx, sq_nonneg x]

theorem conductor_power {q η : ℝ} (hq : 3 ≤ q) (hη : 0 < η) (hη' : η ≤ 1/16) :
    (q / Real.pi) ^ (-2 * η) ≤ 2 := by
  have hbase : (1/2 : ℝ) ≤ q / Real.pi :=
    (le_div_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_lt_four])
  calc
    _ ≤ (1/2 : ℝ) ^ (-2*η) := Real.rpow_le_rpow_of_nonpos (by norm_num) hbase (by linarith)
    _ = (2 : ℝ) ^ (2*η) := by
      rw [show -2*η = -(2*η) by ring, Real.rpow_neg_eq_inv_rpow]
      norm_num
    _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = _ := Real.rpow_one _

private theorem power_comparison {q η : ℝ} (hq : 3 ≤ q) (hη : 0 < η) :
    (2 : ℝ)^83*q^7/((2:ℝ)^108*(2*q)^37)/η^2 ≤ (2 : ℝ)^(-95:ℝ)/(q^2*η^2) := by
  have hq0 : 0 < q := by linarith
  have hp : (2:ℝ)^33 ≤ q^28 := (by norm_num : (2:ℝ)^33 ≤ (3:ℝ)^28).trans
    (pow_le_pow_left₀ (by norm_num) hq 28)
  have hn : (2:ℝ)^(-95:ℝ) = 1/(2:ℝ)^95 := by norm_num [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
  rw [hn]
  simp only [div_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  calc
    _ = ((2:ℝ)^145*q^9*η^2)*(2:ℝ)^33 := by ring
    _ ≤ ((2:ℝ)^145*q^9*η^2)*q^28 := mul_le_mul_of_nonneg_left hp (by positivity)
    _ = _ := by ring


theorem bound {q η m B : ℝ} (hq : 3 ≤ q) (hη : 0 < η) (hη' : η ≤ 1/16)
    (hm0 : 0 ≤ m) (hm : m ≤ q) (hB0 : 0 ≤ B) (hB : B ≤ 20*q^4) :
    let T := 30 * Real.log (2*q)+60
    128 * Real.pi * Real.exp 24 * (20 : ℝ)^(-2-2*η) *
      (q/Real.pi)^(-2*η) * m * B * (1+1/(2*η))*(1/(2*η)+8/7) *
      Real.exp (-(5/4 : ℝ)*T) * A 0 * A T ≤
      (2 : ℝ)^(-95 : ℝ)/(q^2*η^2) := by
  dsimp only
  let T := 30 * Real.log (2*q)+60
  have hq0 : 0 < q := by linarith
  have hT0 : 0 ≤ T := by
    unfold T
    have hlog : 0 ≤ Real.log (2*q) := Real.log_nonneg (by linarith)
    linarith
  have hT : 1 + T ≤ 256*q := by
    have hh := Real.log_le_sub_one_of_pos (show 0 < 2*q by positivity)
    unfold T
    linarith
  have hAT : A T ≤ 4*(256*q)^2 := (A_le hT0).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hT 2) (by norm_num))
  have hA0 : A 0 ≤ 4 := by simpa using (A_le (x := 0) le_rfl)
  have hApos := A_nonneg hT0
  have hA0pos := A_nonneg (x := 0) le_rfl
  have h24 : Real.exp 24 ≤ (4 : ℝ)^(24 : ℕ) := by
    have he : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_three]
    have hp := pow_le_pow_left₀ (Real.exp_pos 1).le he 24
    rwa [← Real.exp_nat_mul, mul_one] at hp
  have h20 : (20 : ℝ)^(-2-2*η) ≤ 1 := by
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 20)
        (show -2 - 2*η ≤ 0 by linarith)
  have hqp := conductor_power hq hη hη'
  have hd₁ : 1+1/(2*η) ≤ 1/η := by
    have hh : 1+1/(2*η) = (η+1/2)/η := by field_simp
    rw [hh]
    exact div_le_div_of_nonneg_right (by linarith) hη.le
  have hd₂ : 1/(2*η)+8/7 ≤ 1/η := by
    have hh : 1/(2*η)+8/7 = (1/2+(8/7)*η)/η := by field_simp
    rw [hh]
    exact div_le_div_of_nonneg_right (by linarith) hη.le
  have hdec := ShortCutDecay.bound (2*q) (by linarith)
  change Real.exp (-(5/4:ℝ)*T) ≤ 1/((2:ℝ)^108*(2*q)^37) at hdec
  have hB' : B ≤ 32*q^4 := hB.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  change 128 * Real.pi * Real.exp 24 * (20 : ℝ)^(-2-2*η) *
    (q/Real.pi)^(-2*η) * m * B * (1+1/(2*η))*(1/(2*η)+8/7) *
    Real.exp (-(5/4 : ℝ)*T) * A 0 * A T ≤ (2 : ℝ)^(-95 : ℝ)/(q^2*η^2)
  calc
    _ ≤ 128 * 4 * (4 : ℝ)^(24 : ℕ) * 1 * 2 * q * (32*q^4) *
        (1/η) * (1/η) * (1/((2:ℝ)^108*(2*q)^37)) * 4 * (4*(256*q)^2) := by
      gcongr
      exact Real.pi_lt_four.le
    _ = (2 : ℝ)^(83 : ℕ) * q^7 / ((2:ℝ)^108*(2*q)^37) / η^2 := by ring
    _ ≤ _ := power_comparison hq hη

end ShortCutReflected
