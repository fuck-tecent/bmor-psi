import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicDedekindMellin

/-!
# Meromorphic & Holomorphic Continuation of `ζ_K` and Even Ray-Class `L`-Functions

Using the 3D Hecke theta bounds and dual transformation from `CubicDedekindMellin`,
this module folds the unit-group orbit (`rayThetaNZ_mellin_eq_rayHeckeL`) and proves:
1. `exists_meromorphic_ext_dedekindZetaCubic`: `(s - 1) * ζ_K(s)` extends holomorphically to `{Re(s) > 0}`.
2. `exists_holomorphic_ext_rayHeckeL_even`: `L(s, χ)` extends holomorphically to `{Re(s) > 0}`
   for every nontrivial unit-invariant even ray-class character `χ`.
-/

namespace HeathBrown2001

open Complex MeasureTheory Filter Topology BigOperators
open scoped Classical

private instance : Countable CubicInt :=
  Function.Injective.countable (f := fun z : CubicInt => (z.a, z.b, z.c)) (by
    intro z1 z2 h
    rcases z1 with ⟨a1, b1, c1⟩; rcases z2 with ⟨a2, b2, c2⟩
    injection h with ha hbc; injection hbc with hb hc; subst_vars; rfl)

/-! ## Section 5: Unit-Orbit Folding and Meromorphic / Holomorphic Continuation -/

/-- When `χ(fundUnit) = 1` and `χ(-1) = 1`, `rayGrossenchar χ 0 0 z = χ.val z` for `z ≠ 0`. -/
lemma rayGrossenchar_zero_zero_eq_val {M : ℕ} {χ : RayChar M}
    (hfu : χ.val CubicInt.fundUnit = 1) (hneg : χ.val (-1) = 1) {z : CubicInt} (hz : z ≠ 0) :
    rayGrossenchar χ 0 0 z = χ.val z := by
  have ht0 : thetaOf χ = 0 := by
    unfold thetaOf; rw [hfu, Complex.arg_one]; simp
  have hd0 : deltaOf χ = false := by
    unfold deltaOf; rw [hneg]; norm_num
  unfold rayGrossenchar
  rw [ht0, hd0, Int.cast_zero, zero_add]
  have hg1 : grossencharReal 0 0 false z = 1 := by
    unfold grossencharReal
    simp [hz]
  rw [hg1, mul_one]

/-- When `χ(fundUnit) = 1`, `χ(fundUnitZPow n) = 1` for all `n : ℤ`. -/
lemma rayChar_fundUnitZPow_eq_one {M : ℕ} {χ : RayChar M}
    (hfu : χ.val CubicInt.fundUnit = 1) (n : ℤ) :
    χ.val (fundUnitZPow n) = 1 := by
  have hinv : χ.val CubicInt.fundUnitInv = 1 := by
    have hmul : CubicInt.fundUnit * CubicInt.fundUnitInv = 1 := CubicInt.fundUnit_mul_inv
    have h1 := congrArg χ.val hmul
    rw [χ.map_mul, χ.map_one, hfu, one_mul] at h1
    exact h1
  cases n with
  | ofNat k =>
    show χ.val (CubicInt.fundUnit ^ k) = 1
    induction k with
    | zero => exact χ.map_one
    | succ k ih => rw [pow_succ, χ.map_mul, ih, hfu, mul_one]
  | negSucc k =>
    show χ.val (CubicInt.fundUnitInv ^ (k + 1)) = 1
    induction k with
    | zero => rw [pow_one]; exact hinv
    | succ k ih => rw [pow_succ, χ.map_mul, ih, hinv, mul_one]

/-- Every nonzero `z : CubicInt` has a unique representation `(if b then 1 else -1) * fundUnitZPow n * z0`
    with `b : Bool`, `n : ℤ`, and `inFundDomain z0`. -/
lemma cubicInt_unit_orbit_bij (z : CubicInt) (hz : z ≠ 0) :
    ∃! t : Bool × ℤ × {z0 : CubicInt // inFundDomain z0},
      (if t.1 then (1 : CubicInt) else -1) * fundUnitZPow t.2.1 * t.2.2.1 = z := by
  obtain ⟨z0, ⟨hassoc, hdom⟩, huniq⟩ := existsUnique_associated_inFundDomain z hz
  obtain ⟨u, hu⟩ := hassoc
  obtain ⟨n, hn | hn⟩ := (isUnit_iff_eq_pm_fundUnitZPow u.val).mp u.isUnit
  · refine ⟨(true, n, ⟨z0, hdom⟩), ?_, ?_⟩
    · simp only [↓reduceIte, one_mul]; rw [mul_comm, ← hn]; exact hu
    · rintro ⟨b, m, ⟨w0, hw0⟩⟩ heq
      dsimp only at heq
      have hw_assoc : Associated w0 z := by
        have hu' : IsUnit ((if b then (1 : CubicInt) else -1) * fundUnitZPow m) := by
          apply IsUnit.mul _ (isUnit_fundUnitZPow m)
          cases b <;> simp [isUnit_one]
        exact ⟨hu'.unit, by rw [mul_comm]; exact heq⟩
      have hw_eq : w0 = z0 := huniq w0 ⟨hw_assoc, hw0⟩
      subst hw_eq
      have hunit_eq : (if b then (1 : CubicInt) else -1) * fundUnitZPow m = fundUnitZPow n := by
        have h1 : (if b then (1 : CubicInt) else -1) * fundUnitZPow m * w0 = fundUnitZPow n * w0 := by
          rw [heq, mul_comm, ← hn]; exact hu.symm
        exact mul_right_cancel₀ (ne_zero_of_inFundDomain hw0) h1
      have hsig := congrArg sigmaReal hunit_eq
      rw [map_mul, sigma0_fundUnitZPow, sigma0_fundUnitZPow] at hsig
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, map_neg, map_one, neg_mul, one_mul] at hsig
        linarith [zpow_pos eps0_pos m, zpow_pos eps0_pos n]
      | true =>
        simp only [↓reduceIte, map_one, one_mul] at hsig
        have hmn : m = n := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact (zpow_lt_zpow_right₀ eps0_gt_one hlt).ne hsig
          · exact (zpow_lt_zpow_right₀ eps0_gt_one hgt).ne hsig.symm
        subst hmn; rfl
  · refine ⟨(false, n, ⟨z0, hdom⟩), ?_, ?_⟩
    · simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul]; rw [mul_comm, ← hn]; exact hu
    · rintro ⟨b, m, ⟨w0, hw0⟩⟩ heq
      dsimp only at heq
      have hw_assoc : Associated w0 z := by
        have hu' : IsUnit ((if b then (1 : CubicInt) else -1) * fundUnitZPow m) := by
          apply IsUnit.mul _ (isUnit_fundUnitZPow m)
          cases b <;> simp [isUnit_one]
        exact ⟨hu'.unit, by rw [mul_comm]; exact heq⟩
      have hw_eq : w0 = z0 := huniq w0 ⟨hw_assoc, hw0⟩
      subst hw_eq
      have hunit_eq : (if b then (1 : CubicInt) else -1) * fundUnitZPow m = -fundUnitZPow n := by
        have h1 : (if b then (1 : CubicInt) else -1) * fundUnitZPow m * w0 = (-fundUnitZPow n) * w0 := by
          rw [heq, mul_comm, ← hn]; exact hu.symm
        exact mul_right_cancel₀ (ne_zero_of_inFundDomain hw0) h1
      have hsig := congrArg sigmaReal hunit_eq
      rw [map_mul, map_neg, sigma0_fundUnitZPow, sigma0_fundUnitZPow] at hsig
      cases b with
      | true =>
        simp only [↓reduceIte, map_one, one_mul] at hsig
        linarith [zpow_pos eps0_pos m, zpow_pos eps0_pos n]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, map_neg, map_one, neg_mul, one_mul, neg_inj] at hsig
        have hmn : m = n := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact (zpow_lt_zpow_right₀ eps0_gt_one hlt).ne hsig
          · exact (zpow_lt_zpow_right₀ eps0_gt_one hgt).ne hsig.symm
        subst hmn; rfl

/-- Unit action on `cubicHeckeQuad`: multiplying `z0` by `± fundUnitZPow n` shifts `w ↦ w - n * log eps0`. -/
lemma cubicHeckeQuad_mul_unit (b : Bool) (n : ℤ) (z0 : CubicInt) (x w : ℝ) :
    cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w))
        (((if b then (1 : CubicInt) else -1) * fundUnitZPow n * z0).a : ℝ)
        (((if b then (1 : CubicInt) else -1) * fundUnitZPow n * z0).b : ℝ)
        (((if b then (1 : CubicInt) else -1) * fundUnitZPow n * z0).c : ℝ) =
      cubicHeckeQuad (Real.exp (x - 2 * (w - (n : ℝ) * Real.log eps0)))
        (Real.exp (x + (w - (n : ℝ) * Real.log eps0))) (z0.a : ℝ) (z0.b : ℝ) (z0.c : ℝ) := by
  unfold cubicHeckeQuad
  rw [sigma0R_eq_sigma0, sigma1NormSqR_eq_sigma1NormSq, sigma0R_eq_sigma0, sigma1NormSqR_eq_sigma1NormSq]
  have hs0 : sigmaReal ((if b then (1 : CubicInt) else -1) * fundUnitZPow n * z0) ^ 2 =
      eps0 ^ (2 * n) * sigmaReal z0 ^ 2 := by
    rw [map_mul, map_mul, sigma0_fundUnitZPow]
    have hpm : sigmaReal (if b then (1 : CubicInt) else -1) ^ 2 = 1 := by
      cases b <;> simp
    rw [mul_pow, mul_pow, hpm, one_mul, ← zpow_natCast (eps0 ^ n) 2, ← zpow_mul, show n * (2 : ℕ) = 2 * n by ring]
  have hs1 : sigma1NormSq ((if b then (1 : CubicInt) else -1) * fundUnitZPow n * z0) =
      eps0 ^ (-n) * sigma1NormSq z0 := by
    rw [sigma1NormSq_mul, sigma1NormSq_mul, sigma1NormSq_fundUnitZPow]
    have hpm : sigma1NormSq (if b then (1 : CubicInt) else -1) = 1 := by
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, sigma1NormSq, map_neg, map_one, Complex.normSq_neg]
      · simp only [↓reduceIte, sigma1NormSq, map_one]
    rw [hpm, one_mul]
  have he1 : Real.exp (x - 2 * w) * eps0 ^ (2 * n) = Real.exp (x - 2 * (w - (n : ℝ) * Real.log eps0)) := by
    have hzp : eps0 ^ (2 * n) = Real.exp ((2 * (n : ℝ)) * Real.log eps0) := by
      have : (2 * (n : ℝ)) * Real.log eps0 = Real.log eps0 * ((2 * n : ℤ) : ℝ) := by push_cast; ring
      rw [this, ← Real.rpow_def_of_pos eps0_pos, Real.rpow_intCast]
    rw [hzp, ← Real.exp_add]; congr 1; ring
  have he2 : Real.exp (x + w) * eps0 ^ (-n) = Real.exp (x + (w - (n : ℝ) * Real.log eps0)) := by
    have hzp : eps0 ^ (-n) = Real.exp ((-(n : ℝ)) * Real.log eps0) := by
      have : (-(n : ℝ)) * Real.log eps0 = ((-n : ℤ) : ℝ) * Real.log eps0 := by push_cast; ring
      rw [this, mul_comm, ← Real.rpow_def_of_pos eps0_pos, Real.rpow_intCast]
    rw [hzp, ← Real.exp_add]; congr 1; ring
  rw [hs0, hs1]
  calc Real.exp (x - 2 * w) * (eps0 ^ (2 * n) * sigmaReal z0 ^ 2) +
        2 * Real.exp (x + w) * (eps0 ^ (-n) * sigma1NormSq z0)
      = (Real.exp (x - 2 * w) * eps0 ^ (2 * n)) * sigmaReal z0 ^ 2 +
        2 * (Real.exp (x + w) * eps0 ^ (-n)) * sigma1NormSq z0 := by ring
    _ = _ := by rw [he1, he2]

/-- Single-ideal Gamma-exponential identity: for `z0` in the fundamental domain,
    `(π * σ₀(z0)^2)^(-s/2) * (2π * |σ₁(z0)|^2)^(-s) = 2^(-s) * π^(-3*s/2) * |N(z0)|^(-s)`. -/
lemma cubic_cpow_norm_identity {z0 : CubicInt} (hz0 : inFundDomain z0) (s : ℂ) :
    ((Real.pi * sigmaReal z0 ^ 2 : ℝ) : ℂ) ^ (-(s / 2)) *
      ((2 * Real.pi * sigma1NormSq z0 : ℝ) : ℂ) ^ (-s) =
    (2 : ℂ) ^ (-s) * (Real.pi : ℂ) ^ (-(3 * s / 2)) * ((z0.norm.natAbs : ℕ) : ℂ) ^ (-s) := by
  have hs0 : 0 < sigmaReal z0 := hz0.1
  have hs1 : 0 < sigma1NormSq z0 := sigma1NormSq_pos_of_ne_zero (ne_zero_of_inFundDomain hz0)
  have hnorm_eq : (z0.norm.natAbs : ℝ) = sigmaReal z0 * sigma1NormSq z0 := by
    have hpos := norm_pos_of_inFundDomain hz0
    have h1z : (z0.norm.natAbs : ℤ) = z0.norm := Int.natAbs_of_nonneg hpos.le
    have h1 : (z0.norm.natAbs : ℝ) = (z0.norm : ℝ) := by rw [← Int.cast_natCast, h1z]
    rw [h1, norm_eq_sigma0_mul_sigma1NormSq]
  have hcpow_pos : ∀ {a b : ℝ} (_ha : 0 < a) (_hb : 0 < b) (w : ℂ),
      ((a * b : ℝ) : ℂ) ^ w = (a : ℂ) ^ w * (b : ℂ) ^ w := fun {a b} ha hb w => by
    rw [Complex.ofReal_mul]
    exact Complex.mul_cpow_ofReal_nonneg ha.le hb.le w
  have hsq : ((sigmaReal z0 ^ 2 : ℝ) : ℂ) ^ (-(s / 2)) = (sigmaReal z0 : ℂ) ^ (-s) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (sq_pos_of_pos hs0).ne'),
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hs0.ne')]
    rw [← Complex.ofReal_log (sq_pos_of_pos hs0).le, ← Complex.ofReal_log hs0.le,
        Real.log_pow, Nat.cast_ofNat]
    congr 1; push_cast; ring
  have hpi : (Real.pi : ℂ) ^ (-(s / 2)) * (Real.pi : ℂ) ^ (-s) = (Real.pi : ℂ) ^ (-(3 * s / 2)) := by
    rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')]
    congr 1; ring
  rw [hcpow_pos Real.pi_pos (sq_pos_of_pos hs0), hsq,
      hcpow_pos (by positivity : (0 : ℝ) < 2 * Real.pi) hs1,
      hcpow_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos,
      show ((z0.norm.natAbs : ℕ) : ℂ) = ((z0.norm.natAbs : ℝ) : ℂ) by push_cast; rfl,
      hnorm_eq, hcpow_pos hs0 hs1]
  calc (Real.pi : ℂ) ^ (-(s / 2)) * (sigmaReal z0 : ℂ) ^ (-s) *
        (((2 : ℝ) : ℂ) ^ (-s) * (Real.pi : ℂ) ^ (-s) * (sigma1NormSq z0 : ℂ) ^ (-s))
      = (2 : ℂ) ^ (-s) * ((Real.pi : ℂ) ^ (-(s / 2)) * (Real.pi : ℂ) ^ (-s)) *
        ((sigmaReal z0 : ℂ) ^ (-s) * (sigma1NormSq z0 : ℂ) ^ (-s)) := by push_cast; ring
    _ = _ := by rw [hpi]

private lemma integrable_cubicHeckeQuad_w (x : ℝ) (z0 : {z : CubicInt // inFundDomain z}) :
    Integrable (fun w : ℝ =>
      (Real.exp (-Real.pi * cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w))
        (z0.1.a : ℝ) (z0.1.b : ℝ) (z0.1.c : ℝ)) : ℂ)) volume := by
  set a : ℝ := Real.pi * Real.exp x * sigmaReal z0.1 ^ 2
  set b : ℝ := 2 * Real.pi * Real.exp x * sigma1NormSq z0.1
  have ha : 0 < a := mul_pos (mul_pos Real.pi_pos (Real.exp_pos x)) (sq_pos_of_pos z0.2.1)
  have hb : 0 < b := mul_pos (mul_pos (by positivity) (Real.exp_pos x))
    (sigma1NormSq_pos_of_ne_zero (ne_zero_of_inFundDomain z0.2))
  have hdom : Integrable (fun w : ℝ => Real.exp (-a * Real.exp (-2 * w)) * Real.exp (-b * Real.exp w)) volume := by
    have hpos_int : IntegrableOn (fun w : ℝ => Real.exp (-a * Real.exp (-2 * w)) * Real.exp (-b * Real.exp w))
        (Set.Ioi 0) volume := by
      have h1 : IntegrableOn (fun w : ℝ => Real.exp (-b * Real.exp w)) (Set.Ioi 0) volume := by
        have hle : ∀ w ∈ Set.Ioi (0 : ℝ), Real.exp (-b * Real.exp w) ≤ Real.exp (-b * w) := fun w _ =>
          Real.exp_le_exp.mpr (by nlinarith [Real.add_one_le_exp w])
        exact (integrableOn_exp_mul_Ioi (by linarith : -b < 0) 0).mono'
          (by fun_prop) (ae_restrict_of_forall_mem measurableSet_Ioi fun w hw => by
            rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hle w hw)
      refine h1.mono' (by fun_prop) (ae_restrict_of_forall_mem measurableSet_Ioi fun w _ => ?_)
      rw [Real.norm_eq_abs, abs_of_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _))]
      calc Real.exp (-a * Real.exp (-2 * w)) * Real.exp (-b * Real.exp w)
          ≤ 1 * Real.exp (-b * Real.exp w) :=
            mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (by nlinarith [Real.exp_pos (-2 * w)]))
              (Real.exp_pos _).le
        _ = _ := one_mul _
    have hneg_int : IntegrableOn (fun w : ℝ => Real.exp (-a * Real.exp (-2 * w)) * Real.exp (-b * Real.exp w))
        (Set.Iic 0) volume := by
      have h1 : IntegrableOn (fun w : ℝ => Real.exp (-a * Real.exp (-2 * w))) (Set.Iic 0) volume := by
        have hle : ∀ w ∈ Set.Iic (0 : ℝ), Real.exp (-a * Real.exp (-2 * w)) ≤ Real.exp (2 * a * w) := fun w _ =>
          Real.exp_le_exp.mpr (by nlinarith [Real.add_one_le_exp (-2 * w)])
        exact (integrableOn_exp_mul_Iic (by linarith : 0 < 2 * a) 0).mono'
          (by fun_prop) (ae_restrict_of_forall_mem measurableSet_Iic fun w hw => by
            rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hle w hw)
      refine h1.mono' (by fun_prop) (ae_restrict_of_forall_mem measurableSet_Iic fun w _ => ?_)
      rw [Real.norm_eq_abs, abs_of_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _))]
      calc Real.exp (-a * Real.exp (-2 * w)) * Real.exp (-b * Real.exp w)
          ≤ Real.exp (-a * Real.exp (-2 * w)) * 1 :=
            mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by nlinarith [Real.exp_pos w]))
              (Real.exp_pos _).le
        _ = _ := mul_one _
    rw [← integrableOn_univ, show (Set.univ : Set ℝ) = Set.Iic 0 ∪ Set.Ioi 0 by ext y; simp]
    exact hneg_int.union hpos_int
  refine hdom.mono' (Continuous.aestronglyMeasurable (by unfold cubicHeckeQuad; fun_prop)) (Eventually.of_forall fun w => ?_)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  apply le_of_eq; congr 1
  unfold cubicHeckeQuad
  rw [sigma0R_eq_sigma0, sigma1NormSqR_eq_sigma1NormSq,
      show x - 2 * w = x + (-2 * w) by ring, Real.exp_add, Real.exp_add]
  dsimp only [a, b]; ring

private lemma rayThetaNZ_swap_w {M : ℕ} (χ : RayChar M) (x : ℝ) :
    (∫ w in Set.Ioc 0 (Real.log eps0), rayThetaNZ χ x w) =
      ∑' z : CubicInt, ∫ w in Set.Ioc 0 (Real.log eps0),
        (if z = 0 then (0 : ℂ) else
          χ.val z * (Real.exp (-Real.pi * cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w))
            (z.a : ℝ) (z.b : ℝ) (z.c : ℝ)) : ℂ)) := by
  have hL : 0 < Real.log eps0 := log_eps0_pos
  set tmin : ℝ := min (Real.exp (x - 2 * Real.log eps0)) (Real.exp x)
  have htmin : 0 < tmin := lt_min (Real.exp_pos _) (Real.exp_pos _)
  have hterm_le : ∀ (z : CubicInt) (w : ℝ), w ∈ Set.Ioc 0 (Real.log eps0) →
      ‖if z = 0 then (0 : ℂ) else
        χ.val z * (Real.exp (-Real.pi * cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w))
          (z.a : ℝ) (z.b : ℝ) (z.c : ℝ)) : ℂ)‖ ≤
      Real.exp (-Real.pi * cubicHeckeQuad tmin tmin (z.a : ℝ) (z.b : ℝ) (z.c : ℝ)) := by
    intro z w hw
    split_ifs with hz
    · rw [norm_zero]; exact (Real.exp_pos _).le
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have hchi : ‖χ.val z‖ ≤ 1 := by
        by_cases hcop : Nat.Coprime z.norm.natAbs M
        · rw [χ.norm_eq_one_of_coprime z hcop]
        · rw [χ.eq_zero_of_not_coprime z hcop, norm_zero]; norm_num
      have h1 : tmin ≤ Real.exp (x - 2 * w) :=
        le_trans (min_le_left _ _) (Real.exp_le_exp.mpr (by linarith [hw.2]))
      have h2 : tmin ≤ Real.exp (x + w) :=
        le_trans (min_le_right _ _) (Real.exp_le_exp.mpr (by linarith [hw.1]))
      have hq := cubicHeckeQuad_mono h1 h2 (x1 := (z.a : ℝ)) (x2 := (z.b : ℝ)) (x3 := (z.c : ℝ))
      calc ‖χ.val z‖ * Real.exp (-Real.pi * cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w))
              (z.a : ℝ) (z.b : ℝ) (z.c : ℝ))
          ≤ 1 * Real.exp (-Real.pi * cubicHeckeQuad tmin tmin (z.a : ℝ) (z.b : ℝ) (z.c : ℝ)) :=
            mul_le_mul hchi (Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos]))
              (Real.exp_pos _).le zero_le_one
        _ = _ := one_mul _
  unfold rayThetaNZ
  refine MeasureTheory.integral_tsum (fun z => ?_) ?_
  · split_ifs with hz
    · exact aestronglyMeasurable_const
    · exact (Continuous.aestronglyMeasurable (by unfold cubicHeckeQuad; fun_prop))
  · have hle_sum : (∑' z : CubicInt, ∫⁻ w in Set.Ioc 0 (Real.log eps0),
        ‖if z = 0 then (0 : ℂ) else
          χ.val z * (Real.exp (-Real.pi * cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w))
            (z.a : ℝ) (z.b : ℝ) (z.c : ℝ)) : ℂ)‖ₑ) ≤
        ∑' z : CubicInt, ENNReal.ofReal (Real.log eps0 * Real.exp (-Real.pi * cubicHeckeQuad tmin tmin (z.a : ℝ) (z.b : ℝ) (z.c : ℝ))) := by
      refine tsum_le_tsum fun z => ?_
      have hle_ae : ∀ᵐ w ∂(volume.restrict (Set.Ioc 0 (Real.log eps0))),
          ‖if z = 0 then (0 : ℂ) else
            χ.val z * (Real.exp (-Real.pi * cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w))
              (z.a : ℝ) (z.b : ℝ) (z.c : ℝ)) : ℂ)‖ₑ ≤
          ENNReal.ofReal (Real.exp (-Real.pi * cubicHeckeQuad tmin tmin (z.a : ℝ) (z.b : ℝ) (z.c : ℝ))) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with w hw
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hterm_le z w hw)
      calc ∫⁻ w in Set.Ioc 0 (Real.log eps0), _
          ≤ ∫⁻ _w in Set.Ioc 0 (Real.log eps0),
              ENNReal.ofReal (Real.exp (-Real.pi * cubicHeckeQuad tmin tmin (z.a : ℝ) (z.b : ℝ) (z.c : ℝ))) :=
            lintegral_mono_ae hle_ae
        _ = ENNReal.ofReal (Real.exp (-Real.pi * cubicHeckeQuad tmin tmin (z.a : ℝ) (z.b : ℝ) (z.c : ℝ))) *
              volume (Set.Ioc 0 (Real.log eps0)) := setLIntegral_const _ _
        _ = ENNReal.ofReal (Real.log eps0 * Real.exp (-Real.pi * cubicHeckeQuad tmin tmin (z.a : ℝ) (z.b : ℝ) (z.c : ℝ))) := by
            rw [Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]
    refine ne_of_lt (lt_of_le_of_lt hle_sum ?_)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => mul_nonneg hL.le (Real.exp_pos _).le)
      ((summable_rexp_cubicHeckeQuad Real.pi_pos htmin htmin).mul_left (Real.log eps0))]
    exact ENNReal.ofReal_lt_top

/-- Folding the `w`-integral of `rayThetaNZ` over `(0, log eps0]` into the full-line integral over
    fundamental-domain ideal generators. -/
private lemma rayThetaNZ_fold_w {M : ℕ} (χ : RayChar M)
    (hfu : χ.val CubicInt.fundUnit = 1) (hneg : χ.val (-1) = 1) (x : ℝ) :
    (∫ w in Set.Ioc 0 (Real.log eps0), rayThetaNZ χ x w) =
    ∑' z0 : {z : CubicInt // inFundDomain z},
      (2 : ℂ) * χ.val z0.1 *
        ∫ w : ℝ, (Real.exp (-Real.pi * cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w))
          (z0.1.a : ℝ) (z0.1.b : ℝ) (z0.1.c : ℝ)) : ℂ) := by
    have hL : 0 < Real.log eps0 := log_eps0_pos
    set tmin : ℝ := min (Real.exp (x - 2 * Real.log eps0)) (Real.exp x)
    have htmin : 0 < tmin := lt_min (Real.exp_pos _) (Real.exp_pos _)
    rw [rayThetaNZ_swap_w χ x]
    let Ψ : (Bool × ℤ × {z0 : CubicInt // inFundDomain z0}) → CubicInt :=
      fun t => (if t.1 then (1 : CubicInt) else -1) * fundUnitZPow t.2.1 * t.2.2.1
    have hΨ_ne0 : ∀ t, Ψ t ≠ 0 := fun t => by
      dsimp only [Ψ]
      apply mul_ne_zero (mul_ne_zero _ (isUnit_fundUnitZPow t.2.1).ne_zero) (ne_zero_of_inFundDomain t.2.2.2)
      cases t.1 <;> decide
    have hΨ_inj : Function.Injective Ψ := fun t1 t2 h =>
      (cubicInt_unit_orbit_bij (Ψ t1) (hΨ_ne0 t1)).unique rfl h.symm
    let Fz : CubicInt → ℂ := fun z => ∫ w in Set.Ioc 0 (Real.log eps0),
      (if z = 0 then (0 : ℂ) else
        χ.val z * (Real.exp (-Real.pi * cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w))
          (z.a : ℝ) (z.b : ℝ) (z.c : ℝ)) : ℂ))
    let Gt : (Bool × ℤ × {z0 : CubicInt // inFundDomain z0}) → ℂ := fun t =>
      χ.val t.2.2.1 * ∫ w in Set.Ioc 0 (Real.log eps0),
        (Real.exp (-Real.pi * cubicHeckeQuad (Real.exp (x - 2 * (w - (t.2.1 : ℝ) * Real.log eps0)))
          (Real.exp (x + (w - (t.2.1 : ℝ) * Real.log eps0)))
          (t.2.2.1.a : ℝ) (t.2.2.1.b : ℝ) (t.2.2.1.c : ℝ)) : ℂ)
    have hFz_Ψ : ∀ t, Fz (Ψ t) = Gt t := fun t => by
      dsimp only [Fz, Gt]
      have hchi_t : χ.val (Ψ t) = χ.val t.2.2.1 := by
        dsimp only [Ψ]
        rw [χ.map_mul, χ.map_mul, rayChar_fundUnitZPow_eq_one hfu]
        have hpm : χ.val (if t.1 then (1 : CubicInt) else -1) = 1 := by
          cases t.1
          · exact hneg
          · exact χ.map_one
        rw [hpm, one_mul, one_mul]
      have hne_t : Ψ t ≠ 0 := hΨ_ne0 t
      have h1 : (∫ w in Set.Ioc 0 (Real.log eps0),
          (if Ψ t = 0 then (0 : ℂ) else
            χ.val (Ψ t) * (Real.exp (-Real.pi * cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w))
              ((Ψ t).a : ℝ) ((Ψ t).b : ℝ) ((Ψ t).c : ℝ)) : ℂ))) =
          ∫ w in Set.Ioc 0 (Real.log eps0),
            χ.val t.2.2.1 * (Real.exp (-Real.pi * cubicHeckeQuad (Real.exp (x - 2 * (w - (t.2.1 : ℝ) * Real.log eps0)))
              (Real.exp (x + (w - (t.2.1 : ℝ) * Real.log eps0)))
              (t.2.2.1.a : ℝ) (t.2.2.1.b : ℝ) (t.2.2.1.c : ℝ)) : ℂ) := by
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun w _ => ?_
        simp only [hne_t, ↓reduceIte, hchi_t]
        rw [cubicHeckeQuad_mul_unit t.1 t.2.1 t.2.2.1 x w]
      rw [h1, MeasureTheory.integral_const_mul]
    have htsum_bij : (∑' z : CubicInt, Fz z) = ∑' t : Bool × ℤ × {z0 : CubicInt // inFundDomain z0}, Gt t := by
      refine tsum_eq_tsum_of_ne_zero_bij (i := fun t => Ψ t.1) ?_ ?_ ?_
      · intro ⟨t1, _⟩ ⟨t2, _⟩ h; exact Subtype.ext (hΨ_inj h)
      · intro z hz
        simp only [Function.mem_support, ne_eq] at hz
        have hz0 : z ≠ 0 := by intro h0; subst h0; apply hz; dsimp only [Fz]; simp
        obtain ⟨t, ht, _⟩ := cubicInt_unit_orbit_bij z hz0
        refine ⟨⟨t, ?_⟩, ht⟩
        simp only [Function.mem_support, ne_eq]
        intro h0
        apply hz
        rw [← ht, hFz_Ψ t]
        exact h0
      · intro ⟨t, _⟩
        exact hFz_Ψ t
    change (∑' z : CubicInt, Fz z) = _
    rw [htsum_bij]
    have hsum_t : Summable Gt := by
      rw [← summable_norm_iff]
      have hbase : Summable (fun t : Bool × ℤ × {z0 : CubicInt // inFundDomain z0} =>
          Real.log eps0 * Real.exp (-Real.pi * cubicHeckeQuad tmin tmin ((Ψ t).a : ℝ) ((Ψ t).b : ℝ) ((Ψ t).c : ℝ))) :=
        (((summable_rexp_cubicHeckeQuad Real.pi_pos htmin htmin).mul_left (Real.log eps0)).comp_injective hΨ_inj).congr fun _ => rfl
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun t => ?_) hbase
      dsimp only [Gt]
      have hchi : ‖χ.val t.2.2.1‖ ≤ 1 := by
        by_cases hcop : Nat.Coprime t.2.2.1.norm.natAbs M
        · rw [χ.norm_eq_one_of_coprime _ hcop]
        · rw [χ.eq_zero_of_not_coprime _ hcop, norm_zero]; norm_num
      have hint_le : ‖∫ w in Set.Ioc 0 (Real.log eps0),
            (Real.exp (-Real.pi * cubicHeckeQuad (Real.exp (x - 2 * (w - (t.2.1 : ℝ) * Real.log eps0)))
              (Real.exp (x + (w - (t.2.1 : ℝ) * Real.log eps0)))
              (t.2.2.1.a : ℝ) (t.2.2.1.b : ℝ) (t.2.2.1.c : ℝ)) : ℂ)‖ ≤
          Real.log eps0 * Real.exp (-Real.pi * cubicHeckeQuad tmin tmin ((Ψ t).a : ℝ) ((Ψ t).b : ℝ) ((Ψ t).c : ℝ)) := by
        refine (MeasureTheory.norm_integral_le_of_norm_le_const
          (C := Real.exp (-Real.pi * cubicHeckeQuad tmin tmin ((Ψ t).a : ℝ) ((Ψ t).b : ℝ) ((Ψ t).c : ℝ)))
          (ae_restrict_of_forall_mem measurableSet_Ioc fun w hw => by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
                ← cubicHeckeQuad_mul_unit t.1 t.2.1 t.2.2.1 x w]
            have h1 : tmin ≤ Real.exp (x - 2 * w) :=
              le_trans (min_le_left _ _) (Real.exp_le_exp.mpr (by linarith [hw.2]))
            have h2 : tmin ≤ Real.exp (x + w) :=
              le_trans (min_le_right _ _) (Real.exp_le_exp.mpr (by linarith [hw.1]))
            have hq := cubicHeckeQuad_mono h1 h2 (x1 := ((Ψ t).a : ℝ)) (x2 := ((Ψ t).b : ℝ)) (x3 := ((Ψ t).c : ℝ))
            exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos, hq]))).trans_eq ?_
        rw [Measure.real_def, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hL.le, mul_comm]
      rw [norm_mul]
      calc ‖χ.val t.2.2.1‖ * _ ≤ 1 * _ := mul_le_mul hchi hint_le (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
    rw [hsum_t.tsum_prod, tsum_fintype, Fintype.sum_bool]
    have hGt_eq : ∀ p : ℤ × {z0 : CubicInt // inFundDomain z0}, Gt (false, p) = Gt (true, p) := fun _ => rfl
    simp_rw [hGt_eq]
    have hsum_nz : Summable (fun p : ℤ × {z0 : CubicInt // inFundDomain z0} => Gt (true, p)) :=
      (hsum_t.comp_injective (i := fun p : ℤ × {z0 : CubicInt // inFundDomain z0} => (true, p))
        (fun p1 p2 h => (Prod.mk.inj h).2)).congr fun _ => rfl
    have hsum_zn : Summable (fun p : {z0 : CubicInt // inFundDomain z0} × ℤ => Gt (true, (p.2, p.1))) :=
      (hsum_nz.comp_injective (i := fun p : {z0 : CubicInt // inFundDomain z0} × ℤ => (p.2, p.1))
        (fun a b h => Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)).congr fun _ => rfl
    have hcomm : (∑' p : ℤ × {z0 : CubicInt // inFundDomain z0}, Gt (true, p)) =
        ∑' z0 : {z0 : CubicInt // inFundDomain z0}, ∑' n : ℤ, Gt (true, (n, z0)) := by
      have h1 : (∑' p : ℤ × {z0 : CubicInt // inFundDomain z0}, Gt (true, p)) =
          ∑' p : {z0 : CubicInt // inFundDomain z0} × ℤ, Gt (true, (p.2, p.1)) := by
        rw [← Equiv.tsum_eq (Equiv.prodComm {z0 : CubicInt // inFundDomain z0} ℤ)]
        exact tsum_congr fun _ => rfl
      rw [h1]
      exact hsum_zn.tsum_prod
    rw [← two_mul, hcomm, ← tsum_mul_left]
    refine tsum_congr fun z0 => ?_
    dsimp only [Gt]
    rw [tsum_mul_left, ← mul_assoc]
    congr 1
    have hneg_equiv : (∑' n : ℤ, ∫ w in Set.Ioc 0 (Real.log eps0),
        (Real.exp (-Real.pi * cubicHeckeQuad (Real.exp (x - 2 * (w - (n : ℝ) * Real.log eps0)))
          (Real.exp (x + (w - (n : ℝ) * Real.log eps0)))
          (z0.1.a : ℝ) (z0.1.b : ℝ) (z0.1.c : ℝ)) : ℂ)) =
        ∑' n : ℤ, ∫ w in Set.Ioc 0 (Real.log eps0),
          (Real.exp (-Real.pi * cubicHeckeQuad (Real.exp (x - 2 * (w + (n : ℝ) * Real.log eps0)))
            (Real.exp (x + (w + (n : ℝ) * Real.log eps0)))
            (z0.1.a : ℝ) (z0.1.b : ℝ) (z0.1.c : ℝ)) : ℂ) := by
      rw [← Equiv.tsum_eq (Equiv.neg ℤ)]
      refine tsum_congr fun n => ?_
      simp only [Equiv.neg_apply, Int.cast_neg, neg_mul, sub_neg_eq_add]
    rw [hneg_equiv, ← tsum_int_integral_Ioc_eq_integral hL (integrable_cubicHeckeQuad_w x z0)]

/-- Mellin integral of `rayThetaNZ χ` on `Re(s) > 1` equals the Gamma-completed `rayHeckeL χ 0 0 s`. -/
theorem rayThetaNZ_mellin_eq_rayHeckeL {M : ℕ} (χ : RayChar M)
    (hfu : χ.val CubicInt.fundUnit = 1) (hneg : χ.val (-1) = 1)
    {s : ℂ} (hs : 1 < s.re) :
    ∫ x : ℝ, (∫ w in Set.Ioc 0 (Real.log eps0), rayThetaNZ χ x w) * Complex.exp ((3 * s / 2) * (x : ℂ)) =
      (2 / 3 : ℂ) * (2 : ℂ) ^ (-s) * (Real.pi : ℂ) ^ (-(3 * s / 2)) *
        Complex.Gamma (s / 2) * Complex.Gamma s * rayHeckeL χ 0 0 s := by
  have hs0 : 0 < s.re := by linarith
  simp_rw [rayThetaNZ_fold_w χ hfu hneg]
  have heval_z0 : ∀ (z0 : {z : CubicInt // inFundDomain z}) (w_s : ℂ), 0 < w_s.re →
      (∫ x : ℝ, (∫ w : ℝ, (Real.exp (-Real.pi * cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w))
          (z0.1.a : ℝ) (z0.1.b : ℝ) (z0.1.c : ℝ)) : ℂ)) * Complex.exp ((3 * w_s / 2) * (x : ℂ))) =
        ((1 / 3 : ℝ) : ℂ) * (2 : ℂ) ^ (-w_s) * (Real.pi : ℂ) ^ (-(3 * w_s / 2)) *
          Complex.Gamma (w_s / 2) * Complex.Gamma w_s * ((z0.1.norm.natAbs : ℕ) : ℂ) ^ (-w_s) := by
    intro z0 w_s hw_s
    have ha : 0 < Real.pi * sigmaReal z0.1 ^ 2 := mul_pos Real.pi_pos (sq_pos_of_pos z0.2.1)
    have hb : 0 < 2 * Real.pi * sigma1NormSq z0.1 :=
      mul_pos (by positivity) (sigma1NormSq_pos_of_ne_zero (ne_zero_of_inFundDomain z0.2))
    have hfold := integral_unitFold_cubic ha hb (le_refl 0) hw_s
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, add_zero] at hfold
    have hcongr : (∫ x : ℝ, (∫ w : ℝ, (Real.exp (-Real.pi * cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w))
          (z0.1.a : ℝ) (z0.1.b : ℝ) (z0.1.c : ℝ)) : ℂ)) * Complex.exp ((3 * w_s / 2) * (x : ℂ))) =
        ∫ x : ℝ, (∫ w : ℝ, (Real.exp (-(Real.pi * sigmaReal z0.1 ^ 2 * Real.exp (x - 2 * w) +
          2 * Real.pi * sigma1NormSq z0.1 * Real.exp (x + w))) : ℂ)) * Complex.exp ((3 * w_s / 2) * (x : ℂ)) := by
      refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun x => ?_)
      refine congrArg (· * Complex.exp ((3 * w_s / 2) * (x : ℂ))) ?_
      refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun w => ?_)
      refine congrArg (fun r : ℝ => (Real.exp r : ℂ)) ?_
      unfold cubicHeckeQuad
      rw [sigma0R_eq_sigma0, sigma1NormSqR_eq_sigma1NormSq]; ring
    rw [hcongr, hfold]
    calc ((1 / 3 : ℝ) : ℂ) * ((Real.pi * sigmaReal z0.1 ^ 2 : ℝ) : ℂ) ^ (-(w_s / 2)) *
          ((2 * Real.pi * sigma1NormSq z0.1 : ℝ) : ℂ) ^ (-w_s) * Complex.Gamma (w_s / 2) * Complex.Gamma w_s
        = ((1 / 3 : ℝ) : ℂ) * (((Real.pi * sigmaReal z0.1 ^ 2 : ℝ) : ℂ) ^ (-(w_s / 2)) *
            ((2 * Real.pi * sigma1NormSq z0.1 : ℝ) : ℂ) ^ (-w_s)) * Complex.Gamma (w_s / 2) * Complex.Gamma w_s := by ring
      _ = _ := by rw [cubic_cpow_norm_identity z0.2 w_s]; push_cast; ring
  have hnorm_sum_z0 : Summable (fun z0 : {z : CubicInt // inFundDomain z} =>
      ((z0.1.norm.natAbs : ℕ) : ℝ) ^ (-s.re)) := by
    have hbase := summable_rayHeckeL (RayChar.trivial 1) 0 0 hs
    rw [← summable_norm_iff] at hbase
    have hbase_real : Summable (fun n : ℕ => (idealNormCount n : ℝ) * (n : ℝ) ^ (-s.re)) := by
      refine hbase.congr fun n => ?_
      by_cases hn : n = 0
      · subst hn; simp [rayIdealCoeff_zero]
      · have hcoeff : rayIdealCoeff (RayChar.trivial 1) 0 0 n = (idealNormCount n : ℂ) := by
          unfold rayIdealCoeff idealNormCount
          have h1 : ∀ z ∈ idealNormFinset n, rayGrossenchar (RayChar.trivial 1) 0 0 z = 1 := fun z hz => by
            have hdom : inFundDomain z := (mem_fundDomainFinset.mp (Finset.mem_filter.mp hz).1).1
            rw [rayGrossenchar_zero_zero_eq_val (by unfold RayChar.trivial; simp)
              (by unfold RayChar.trivial; simp) (ne_zero_of_inFundDomain hdom)]
            unfold RayChar.trivial; simp
          rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [hcoeff, norm_mul, Complex.norm_natCast, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
            Complex.neg_re]
    let eSig : {z : CubicInt // inFundDomain z} → (n : ℕ) × {z : CubicInt // z ∈ idealNormFinset n} :=
      fun z0 => ⟨z0.1.norm.natAbs, ⟨z0.1, by
        unfold idealNormFinset
        rw [Finset.mem_filter]
        refine ⟨mem_fundDomainFinset.mpr ⟨z0.2, ?_⟩, rfl⟩
        have hpos := norm_pos_of_inFundDomain z0.2
        have h1z : (z0.1.norm.natAbs : ℤ) = z0.1.norm := Int.natAbs_of_nonneg hpos.le
        have hnat : (z0.1.norm.natAbs : ℝ) = (z0.1.norm : ℝ) := by rw [← Int.cast_natCast, h1z]
        rw [hnat]⟩⟩
    have heSig_inj : Function.Injective eSig := fun z1 z2 h => by
      have hval : z1.1 = z2.1 :=
        congrArg (fun p : (n : ℕ) × {z : CubicInt // z ∈ idealNormFinset n} => p.2.1) h
      exact Subtype.ext hval
    have hsig_sum : Summable (fun p : (n : ℕ) × {z : CubicInt // z ∈ idealNormFinset n} =>
        (p.1 : ℝ) ^ (-s.re)) := by
      refine (summable_sigma_of_nonneg (fun p => Real.rpow_nonneg (Nat.cast_nonneg _) _)).mpr ⟨?_, ?_⟩
      · intro n; exact (hasSum_fintype _).summable
      · refine hbase_real.congr fun n => ?_
        simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
        rfl
    exact (hsig_sum.comp_injective heSig_inj).congr fun _ => rfl
  have hpull : ∀ x : ℝ,
      (∑' z0 : {z : CubicInt // inFundDomain z},
        (2 : ℂ) * χ.val z0.1 *
          ∫ w : ℝ, (Real.exp (-Real.pi * cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w))
            (z0.1.a : ℝ) (z0.1.b : ℝ) (z0.1.c : ℝ)) : ℂ)) * Complex.exp ((3 * s / 2) * (x : ℂ)) =
      ∑' z0 : {z : CubicInt // inFundDomain z},
        (2 : ℂ) * χ.val z0.1 *
          ((∫ w : ℝ, (Real.exp (-Real.pi * cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w))
            (z0.1.a : ℝ) (z0.1.b : ℝ) (z0.1.c : ℝ)) : ℂ)) * Complex.exp ((3 * s / 2) * (x : ℂ))) := fun x => by
    rw [← tsum_mul_right]
    refine tsum_congr fun z0 => by ring
  simp_rw [hpull]
  have hswap_x : (∫ x : ℝ, ∑' z0 : {z : CubicInt // inFundDomain z},
        (2 : ℂ) * χ.val z0.1 *
          ((∫ w : ℝ, (Real.exp (-Real.pi * cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w))
            (z0.1.a : ℝ) (z0.1.b : ℝ) (z0.1.c : ℝ)) : ℂ)) * Complex.exp ((3 * s / 2) * (x : ℂ)))) =
      ∑' z0 : {z : CubicInt // inFundDomain z},
        (2 : ℂ) * χ.val z0.1 *
          ∫ x : ℝ, (∫ w : ℝ, (Real.exp (-Real.pi * cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w))
            (z0.1.a : ℝ) (z0.1.b : ℝ) (z0.1.c : ℝ)) : ℂ)) * Complex.exp ((3 * s / 2) * (x : ℂ)) := by
    have h1 := MeasureTheory.integral_tsum (μ := volume)
      (f := fun (z0 : {z : CubicInt // inFundDomain z}) (x : ℝ) =>
        (2 : ℂ) * χ.val z0.1 *
          ((∫ w : ℝ, (Real.exp (-Real.pi * cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w))
            (z0.1.a : ℝ) (z0.1.b : ℝ) (z0.1.c : ℝ)) : ℂ)) * Complex.exp ((3 * s / 2) * (x : ℂ))))
      (fun z0 => by
        refine Measurable.aestronglyMeasurable ?_
        refine measurable_const.mul (Measurable.mul ?_ (by fun_prop))
        exact MeasureTheory.StronglyMeasurable.measurable
          (StronglyMeasurable.integral_prod_right
            (Continuous.stronglyMeasurable (by unfold cubicHeckeQuad; fun_prop))))
      ?_
    · rw [h1]
      refine tsum_congr fun z0 => MeasureTheory.integral_const_mul _ _
    · set Cγ : ℝ := 2 * (1 / 3 : ℝ) * (2 : ℝ) ^ (-s.re) * Real.pi ^ (-(3 * s.re / 2)) *
          Real.Gamma (s.re / 2) * Real.Gamma s.re
      have hCγ_nn : 0 ≤ Cγ := by
        have hG1 : 0 < Real.Gamma (s.re / 2) := Real.Gamma_pos_of_pos (by linarith)
        have hG2 : 0 < Real.Gamma s.re := Real.Gamma_pos_of_pos hs0
        positivity
      have hle_sum : (∑' z0 : {z : CubicInt // inFundDomain z}, ∫⁻ x : ℝ,
          ‖(2 : ℂ) * χ.val z0.1 *
            ((∫ w : ℝ, (Real.exp (-Real.pi * cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w))
              (z0.1.a : ℝ) (z0.1.b : ℝ) (z0.1.c : ℝ)) : ℂ)) * Complex.exp ((3 * s / 2) * (x : ℂ)))‖ₑ) ≤
          ∑' z0 : {z : CubicInt // inFundDomain z}, ENNReal.ofReal (Cγ * ((z0.1.norm.natAbs : ℕ) : ℝ) ^ (-s.re)) := by
        refine tsum_le_tsum fun z0 => ?_
        have hchi : ‖χ.val z0.1‖ ≤ 1 := by
          by_cases hcop : Nat.Coprime z0.1.norm.natAbs M
          · rw [χ.norm_eq_one_of_coprime _ hcop]
          · rw [χ.eq_zero_of_not_coprime _ hcop, norm_zero]; norm_num
        have hre_eval := heval_z0 z0 (s.re : ℂ) (by simpa using hs0)
        have hnonneg_x : ∀ x : ℝ, 0 ≤ (∫ w : ℝ, Real.exp (-Real.pi * cubicHeckeQuad (Real.exp (x - 2 * w))
            (Real.exp (x + w)) (z0.1.a : ℝ) (z0.1.b : ℝ) (z0.1.c : ℝ))) * Real.exp ((3 * s.re / 2) * x) :=
          fun x => mul_nonneg (MeasureTheory.integral_nonneg fun _ => (Real.exp_pos _).le) (Real.exp_pos _).le
        have hnorm_le : ∀ x : ℝ,
            ‖(2 : ℂ) * χ.val z0.1 *
              ((∫ w : ℝ, (Real.exp (-Real.pi * cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w))
                (z0.1.a : ℝ) (z0.1.b : ℝ) (z0.1.c : ℝ)) : ℂ)) * Complex.exp ((3 * s / 2) * (x : ℂ)))‖ ≤
            2 * ((∫ w : ℝ, Real.exp (-Real.pi * cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w))
                (z0.1.a : ℝ) (z0.1.b : ℝ) (z0.1.c : ℝ))) * Real.exp ((3 * s.re / 2) * x)) := by
          intro x
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_exp]
          have hre_exp : ((3 * s / 2) * (x : ℂ)).re = (3 * s.re / 2) * x := by
            simp [Complex.mul_re]
          have hnorm_w : ‖∫ w : ℝ, (Real.exp (-Real.pi * cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w))
              (z0.1.a : ℝ) (z0.1.b : ℝ) (z0.1.c : ℝ)) : ℂ)‖ ≤
              ∫ w : ℝ, Real.exp (-Real.pi * cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w))
                (z0.1.a : ℝ) (z0.1.b : ℝ) (z0.1.c : ℝ)) := by
            refine (MeasureTheory.norm_integral_le_integral_norm _).trans_eq ?_
            refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun w => ?_)
            dsimp only
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          rw [hre_exp]
          calc 2 * ‖χ.val z0.1‖ * (‖∫ w : ℝ, _‖ * Real.exp ((3 * s.re / 2) * x))
              ≤ 2 * 1 * ((∫ w : ℝ, _) * Real.exp ((3 * s.re / 2) * x)) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hchi (by norm_num))
                  (mul_le_mul_of_nonneg_right hnorm_w (Real.exp_pos _).le)
                  (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) (by norm_num)
            _ = _ := by ring
        have hint_real_eq : (∫ x : ℝ, (∫ w : ℝ, Real.exp (-Real.pi * cubicHeckeQuad (Real.exp (x - 2 * w))
            (Real.exp (x + w)) (z0.1.a : ℝ) (z0.1.b : ℝ) (z0.1.c : ℝ))) * Real.exp ((3 * s.re / 2) * x)) =
            (1 / 3 : ℝ) * (2 : ℝ) ^ (-s.re) * Real.pi ^ (-(3 * s.re / 2)) *
              Real.Gamma (s.re / 2) * Real.Gamma s.re * ((z0.1.norm.natAbs : ℕ) : ℝ) ^ (-s.re) := by
          have hcast := congrArg Complex.re hre_eval
          have hlhs : ((∫ x : ℝ, (∫ w : ℝ, (Real.exp (-Real.pi * cubicHeckeQuad (Real.exp (x - 2 * w))
              (Real.exp (x + w)) (z0.1.a : ℝ) (z0.1.b : ℝ) (z0.1.c : ℝ)) : ℂ)) *
              Complex.exp ((3 * (s.re : ℂ) / 2) * (x : ℂ)))).re =
              ∫ x : ℝ, (∫ w : ℝ, Real.exp (-Real.pi * cubicHeckeQuad (Real.exp (x - 2 * w))
                (Real.exp (x + w)) (z0.1.a : ℝ) (z0.1.b : ℝ) (z0.1.c : ℝ))) * Real.exp ((3 * s.re / 2) * x) := by
            have hfun : (fun x : ℝ => (∫ w : ℝ, (Real.exp (-Real.pi * cubicHeckeQuad (Real.exp (x - 2 * w))
                (Real.exp (x + w)) (z0.1.a : ℝ) (z0.1.b : ℝ) (z0.1.c : ℝ)) : ℂ)) *
                Complex.exp ((3 * (s.re : ℂ) / 2) * (x : ℂ))) =
                (fun x : ℝ => (((∫ w : ℝ, Real.exp (-Real.pi * cubicHeckeQuad (Real.exp (x - 2 * w))
                  (Real.exp (x + w)) (z0.1.a : ℝ) (z0.1.b : ℝ) (z0.1.c : ℝ))) * Real.exp ((3 * s.re / 2) * x) : ℝ) : ℂ)) := by
              ext x
              have hw_ofReal : (∫ w : ℝ, (Real.exp (-Real.pi * cubicHeckeQuad (Real.exp (x - 2 * w))
                  (Real.exp (x + w)) (z0.1.a : ℝ) (z0.1.b : ℝ) (z0.1.c : ℝ)) : ℂ)) =
                  ((∫ w : ℝ, Real.exp (-Real.pi * cubicHeckeQuad (Real.exp (x - 2 * w))
                    (Real.exp (x + w)) (z0.1.a : ℝ) (z0.1.b : ℝ) (z0.1.c : ℝ)) : ℝ) : ℂ) := by
                exact integral_ofReal (𝕜 := ℂ)
              rw [hw_ofReal, Complex.ofReal_mul, Complex.ofReal_exp]
              congr 2; push_cast; ring
            rw [hfun]
            have hx_ofReal : (∫ x : ℝ, (((∫ w : ℝ, Real.exp (-Real.pi * cubicHeckeQuad (Real.exp (x - 2 * w))
                (Real.exp (x + w)) (z0.1.a : ℝ) (z0.1.b : ℝ) (z0.1.c : ℝ))) * Real.exp ((3 * s.re / 2) * x) : ℝ) : ℂ)) =
                ((∫ x : ℝ, (∫ w : ℝ, Real.exp (-Real.pi * cubicHeckeQuad (Real.exp (x - 2 * w))
                  (Real.exp (x + w)) (z0.1.a : ℝ) (z0.1.b : ℝ) (z0.1.c : ℝ))) * Real.exp ((3 * s.re / 2) * x) : ℝ) : ℂ) := by
              exact integral_ofReal (𝕜 := ℂ)
            rw [hx_ofReal, Complex.ofReal_re]
          have hrhs : (((1 / 3 : ℝ) : ℂ) * (2 : ℂ) ^ (-(s.re : ℂ)) * (Real.pi : ℂ) ^ (-(3 * (s.re : ℂ) / 2)) *
              Complex.Gamma ((s.re : ℂ) / 2) * Complex.Gamma (s.re : ℂ) *
              ((z0.1.norm.natAbs : ℕ) : ℂ) ^ (-(s.re : ℂ))).re =
              (1 / 3 : ℝ) * (2 : ℝ) ^ (-s.re) * Real.pi ^ (-(3 * s.re / 2)) *
                Real.Gamma (s.re / 2) * Real.Gamma s.re * ((z0.1.norm.natAbs : ℕ) : ℝ) ^ (-s.re) := by
            have h2 : (2 : ℂ) ^ (-(s.re : ℂ)) = (((2 : ℝ) ^ (-s.re) : ℝ) : ℂ) := by
              rw [← Complex.ofReal_ofNat, ← Complex.ofReal_neg, Complex.ofReal_cpow (by norm_num)]
            have hpi : (Real.pi : ℂ) ^ (-(3 * (s.re : ℂ) / 2)) = ((Real.pi ^ (-(3 * s.re / 2)) : ℝ) : ℂ) := by
              rw [show -(3 * (s.re : ℂ) / 2) = ((-(3 * s.re / 2) : ℝ) : ℂ) by push_cast; ring,
                  Complex.ofReal_cpow Real.pi_pos.le]
            have hG1 : Complex.Gamma ((s.re : ℂ) / 2) = (Real.Gamma (s.re / 2) : ℂ) := by
              rw [show (s.re : ℂ) / 2 = ((s.re / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.Gamma_ofReal]
            have hG2 : Complex.Gamma (s.re : ℂ) = (Real.Gamma s.re : ℂ) := Complex.Gamma_ofReal s.re
            have hn : ((z0.1.norm.natAbs : ℕ) : ℂ) ^ (-(s.re : ℂ)) =
                ((((z0.1.norm.natAbs : ℕ) : ℝ) ^ (-s.re) : ℝ) : ℂ) := by
              rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg, Complex.ofReal_cpow (Nat.cast_nonneg _)]
            rw [h2, hpi, hG1, hG2, hn]
            simp only [← Complex.ofReal_mul, Complex.ofReal_re]
          linarith
        have hint_real_integrable : Integrable (fun x : ℝ =>
            (∫ w : ℝ, Real.exp (-Real.pi * cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w))
              (z0.1.a : ℝ) (z0.1.b : ℝ) (z0.1.c : ℝ))) * Real.exp ((3 * s.re / 2) * x)) volume := by
          have hpos_rhs : 0 < (1 / 3 : ℝ) * (2 : ℝ) ^ (-s.re) * Real.pi ^ (-(3 * s.re / 2)) *
              Real.Gamma (s.re / 2) * Real.Gamma s.re * ((z0.1.norm.natAbs : ℕ) : ℝ) ^ (-s.re) := by
            have hG1 : 0 < Real.Gamma (s.re / 2) := Real.Gamma_pos_of_pos (by linarith)
            have hG2 : 0 < Real.Gamma s.re := Real.Gamma_pos_of_pos hs0
            have hn : 0 < ((z0.1.norm.natAbs : ℕ) : ℝ) := by
              exact_mod_cast Int.natAbs_pos.mpr (norm_pos_of_inFundDomain z0.2).ne'
            positivity
          have hne0 : (∫ x : ℝ, (∫ w : ℝ, Real.exp (-Real.pi * cubicHeckeQuad (Real.exp (x - 2 * w))
              (Real.exp (x + w)) (z0.1.a : ℝ) (z0.1.b : ℝ) (z0.1.c : ℝ))) * Real.exp ((3 * s.re / 2) * x)) ≠ 0 := by
            rw [hint_real_eq]; exact hpos_rhs.ne'
          by_contra hnot
          exact hne0 (MeasureTheory.integral_undef hnot)
        calc ∫⁻ x : ℝ, ‖_‖ₑ
            ≤ ∫⁻ x : ℝ, ENNReal.ofReal (2 * ((∫ w : ℝ, Real.exp (-Real.pi * cubicHeckeQuad (Real.exp (x - 2 * w))
                (Real.exp (x + w)) (z0.1.a : ℝ) (z0.1.b : ℝ) (z0.1.c : ℝ))) * Real.exp ((3 * s.re / 2) * x))) :=
              lintegral_mono fun x => by
                rw [← ofReal_norm]
                exact ENNReal.ofReal_le_ofReal (hnorm_le x)
          _ = ENNReal.ofReal (∫ x : ℝ, 2 * ((∫ w : ℝ, Real.exp (-Real.pi * cubicHeckeQuad (Real.exp (x - 2 * w))
                (Real.exp (x + w)) (z0.1.a : ℝ) (z0.1.b : ℝ) (z0.1.c : ℝ))) * Real.exp ((3 * s.re / 2) * x))) :=
              (ofReal_integral_eq_lintegral_ofReal (hint_real_integrable.const_mul 2)
                (Eventually.of_forall fun x => mul_nonneg (by norm_num) (hnonneg_x x))).symm
          _ = ENNReal.ofReal (Cγ * ((z0.1.norm.natAbs : ℕ) : ℝ) ^ (-s.re)) := by
              rw [MeasureTheory.integral_const_mul, hint_real_eq]; congr 1; dsimp only [Cγ]; ring
      refine ne_of_lt (lt_of_le_of_lt hle_sum ?_)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => mul_nonneg hCγ_nn (Real.rpow_nonneg (Nat.cast_nonneg _) _))
        (hnorm_sum_z0.mul_left Cγ)]
      exact ENNReal.ofReal_lt_top
  rw [hswap_x]
  simp_rw [heval_z0 _ s hs0]
  have hfactor : (∑' z0 : {z : CubicInt // inFundDomain z},
      (2 : ℂ) * χ.val z0.1 *
        (((1 / 3 : ℝ) : ℂ) * (2 : ℂ) ^ (-s) * (Real.pi : ℂ) ^ (-(3 * s / 2)) *
          Complex.Gamma (s / 2) * Complex.Gamma s * ((z0.1.norm.natAbs : ℕ) : ℂ) ^ (-s))) =
      (2 / 3 : ℂ) * (2 : ℂ) ^ (-s) * (Real.pi : ℂ) ^ (-(3 * s / 2)) *
        Complex.Gamma (s / 2) * Complex.Gamma s *
        ∑' z0 : {z : CubicInt // inFundDomain z}, χ.val z0.1 * ((z0.1.norm.natAbs : ℕ) : ℂ) ^ (-s) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun z0 => by push_cast; ring
  rw [hfactor]
  congr 1
  unfold rayHeckeL
  let eSig : {z : CubicInt // inFundDomain z} ≃ (n : ℕ) × {z : CubicInt // z ∈ idealNormFinset n} :=
    { toFun := fun z0 => ⟨z0.1.norm.natAbs, ⟨z0.1, by
        unfold idealNormFinset; rw [Finset.mem_filter]
        refine ⟨mem_fundDomainFinset.mpr ⟨z0.2, ?_⟩, rfl⟩
        have hpos := norm_pos_of_inFundDomain z0.2
        have h1z : (z0.1.norm.natAbs : ℤ) = z0.1.norm := Int.natAbs_of_nonneg hpos.le
        have hnat : (z0.1.norm.natAbs : ℝ) = (z0.1.norm : ℝ) := by rw [← Int.cast_natCast, h1z]
        rw [hnat]⟩⟩
      invFun := fun p => ⟨p.2.1, (mem_fundDomainFinset.mp (Finset.mem_filter.mp p.2.2).1).1⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨n, ⟨z, hz⟩⟩ => by
        have hn : z.norm.natAbs = n := (Finset.mem_filter.mp hz).2
        subst hn; rfl }
  have hsum_sig : Summable (fun p : (n : ℕ) × {z : CubicInt // z ∈ idealNormFinset n} =>
      χ.val p.2.1 * ((p.1 : ℕ) : ℂ) ^ (-s)) := by
    rw [← summable_norm_iff]
    have h1 := eSig.symm.summable_iff.mpr hnorm_sum_z0
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_) h1
    dsimp only [Function.comp_apply, eSig, Equiv.coe_fn_symm_mk]
    have hdom : inFundDomain p.2.1 := (mem_fundDomainFinset.mp (Finset.mem_filter.mp p.2.2).1).1
    have hn_eq : p.2.1.norm.natAbs = p.1 := (Finset.mem_filter.mp p.2.2).2
    have hn_pos : 0 < p.1 := by rw [← hn_eq]; exact Int.natAbs_pos.mpr (norm_pos_of_inFundDomain hdom).ne'
    have hchi : ‖χ.val p.2.1‖ ≤ 1 := by
      by_cases hcop : Nat.Coprime p.2.1.norm.natAbs M
      · rw [χ.norm_eq_one_of_coprime _ hcop]
      · rw [χ.eq_zero_of_not_coprime _ hcop, norm_zero]; norm_num
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos hn_pos, Complex.neg_re, hn_eq]
    calc ‖χ.val p.2.1‖ * (p.1 : ℝ) ^ (-s.re) ≤ 1 * (p.1 : ℝ) ^ (-s.re) :=
          mul_le_mul_of_nonneg_right hchi (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ = _ := one_mul _
  have htsum_sig : (∑' z0 : {z : CubicInt // inFundDomain z}, χ.val z0.1 * ((z0.1.norm.natAbs : ℕ) : ℂ) ^ (-s)) =
      ∑' p : (n : ℕ) × {z : CubicInt // z ∈ idealNormFinset n}, χ.val p.2.1 * ((p.1 : ℕ) : ℂ) ^ (-s) := by
    rw [← Equiv.tsum_eq eSig]
    refine tsum_congr fun z0 => rfl
  rw [htsum_sig, hsum_sig.tsum_sigma']
  · refine tsum_congr fun n => ?_
    have hcoe : (∑ b : {z : CubicInt // z ∈ idealNormFinset n}, χ.val b.1) = ∑ z ∈ idealNormFinset n, χ.val z :=
      Finset.sum_coe_sort (idealNormFinset n) (fun z => χ.val z)
    rw [tsum_fintype]
    dsimp only
    rw [← Finset.sum_mul, hcoe]
    congr 1
    unfold rayIdealCoeff
    refine Finset.sum_congr rfl fun z hz => ?_
    have hdom : inFundDomain z := (mem_fundDomainFinset.mp (Finset.mem_filter.mp hz).1).1
    exact (rayGrossenchar_zero_zero_eq_val hfu hneg (ne_zero_of_inFundDomain hdom)).symm
  · intro n; exact (hasSum_fintype _).summable

/-- Elementary complex exponential integral on `(0, ∞)`: for `Re(z) > 0`,
    `∫ u in Set.Ioi 0, cexp (-z * u) = 1 / z`. -/
lemma integral_cexp_neg_mul_Ioi {z : ℂ} (hz : 0 < z.re) :
    ∫ u in Set.Ioi (0 : ℝ), Complex.exp (-z * (u : ℂ)) = 1 / z := by
  have h1 := integral_exp_mul_complex_Ioi (a := -z) (by simp; linarith) (0 : ℝ)
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div_neg_eq] at h1
  exact h1

/-- Splitting `∫ x : ℝ, F x` at `0` with `u = -x` on `(-∞, 0]`:
    for integrable `F : ℝ → ℂ`, `∫ x : ℝ, F x = (∫ x in Ioi 0, F x) + ∫ u in Ioi 0, F (-u)`. -/
lemma integral_eq_Ioi_add_Ioi_neg {F : ℝ → ℂ} (hF : Integrable F volume) :
    (∫ x : ℝ, F x) = (∫ x in Set.Ioi (0 : ℝ), F x) + ∫ u in Set.Ioi (0 : ℝ), F (-u) := by
  have hsplit : (∫ x : ℝ, F x) = (∫ x in Set.Iic (0 : ℝ), F x) + ∫ x in Set.Ioi (0 : ℝ), F x := by
    rw [← MeasureTheory.setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hF.integrableOn hF.integrableOn]
    have hu : Set.Iic (0 : ℝ) ∪ Set.Ioi (0 : ℝ) = Set.univ := by ext y; simp
    rw [hu, MeasureTheory.setIntegral_univ]
  have hneg : (∫ x in Set.Iic (0 : ℝ), F x) = ∫ u in Set.Ioi (0 : ℝ), F (-u) := by
    have hcomp := integral_neg_eq_self (fun x => (Set.Iic (0 : ℝ)).indicator F x) volume
    rw [MeasureTheory.integral_indicator measurableSet_Iic] at hcomp
    rw [← hcomp, ← MeasureTheory.integral_indicator measurableSet_Ioi]
    refine MeasureTheory.integral_congr_ae ?_
    have hae0 : ∀ᵐ u : ℝ ∂volume, u ≠ (0 : ℝ) := ae_iff.mpr (by simp)
    filter_upwards [hae0] with u hu
    by_cases hpos : 0 < u
    · have hle : -u ≤ 0 := by linarith
      simp [Set.indicator_of_mem (show u ∈ Set.Ioi (0 : ℝ) from hpos),
            Set.indicator_of_mem (show -u ∈ Set.Iic (0 : ℝ) from hle)]
    · have hlt : u < 0 := lt_of_le_of_ne (not_lt.mp hpos) hu
      have hgt : ¬ (-u ≤ 0) := by linarith
      simp [Set.indicator_of_notMem (show u ∉ Set.Ioi (0 : ℝ) from hpos),
            Set.indicator_of_notMem (show -u ∉ Set.Iic (0 : ℝ) from hgt)]
  rw [hsplit, hneg, add_comm]

/-- The Gamma-exponential prefactor `(2/3) * 2^(-s) * π^(-3*s/2) * Γ(s/2) * Γ(s)` is
    holomorphic and nonzero on `{s : ℂ | 0 < s.re}`. -/
lemma cubicGammaFactor_diff_and_ne_zero :
    DifferentiableOn ℂ (fun s : ℂ =>
      (2 / 3 : ℂ) * (2 : ℂ) ^ (-s) * (Real.pi : ℂ) ^ (-(3 * s / 2)) *
        Complex.Gamma (s / 2) * Complex.Gamma s) {s : ℂ | 0 < s.re} ∧
    ∀ s : ℂ, 0 < s.re →
      (2 / 3 : ℂ) * (2 : ℂ) ^ (-s) * (Real.pi : ℂ) ^ (-(3 * s / 2)) *
        Complex.Gamma (s / 2) * Complex.Gamma s ≠ 0 := by
  constructor
  · intro s hs
    have h2 : DifferentiableAt ℂ (fun z : ℂ => (2 : ℂ) ^ (-z)) s :=
      differentiableAt_id.neg.const_cpow (Or.inl (by norm_num))
    have hpi : DifferentiableAt ℂ (fun z : ℂ => (Real.pi : ℂ) ^ (-(3 * z / 2))) s :=
      (((differentiableAt_const (3 : ℂ)).mul differentiableAt_id).div_const 2).neg.const_cpow
        (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
    have hG1 : DifferentiableAt ℂ (fun z : ℂ => Complex.Gamma (z / 2)) s := by
      refine (Complex.differentiableAt_Gamma (s / 2) fun m hm => ?_).comp s (differentiableAt_id.div_const 2)
      have hre := congrArg Complex.re hm
      simp only [Complex.div_ofNat_re, Complex.neg_re, Complex.natCast_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) m, show (0 : ℝ) < s.re from hs]
    have hG2 : DifferentiableAt ℂ Complex.Gamma s := by
      refine Complex.differentiableAt_Gamma s fun m hm => ?_
      have hre := congrArg Complex.re hm
      simp only [Complex.neg_re, Complex.natCast_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) m, show (0 : ℝ) < s.re from hs]
    exact (((((differentiableAt_const (2 / 3 : ℂ)).mul h2).mul hpi).mul hG1).mul hG2).differentiableWithinAt
  · intro s hs
    have h2 : (2 : ℂ) ^ (-s) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero (by norm_num)]; exact Complex.exp_ne_zero _
    have hpi : (Real.pi : ℂ) ^ (-(3 * s / 2)) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')]
      exact Complex.exp_ne_zero _
    have hG1 : Complex.Gamma (s / 2) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
    have hG2 : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hs
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h2) hpi) hG1) hG2

/-- **Main Theorem 1 (Meromorphic Continuation of `ζ_K` to `{Re(s) > 0}`)**:
    There exists a holomorphic function `H : ℂ → ℂ` on `{Re(s) > 0}` satisfying
    `H s = (s - 1) * rayHeckeL (RayChar.trivial 1) 0 0 s` for all `Re(s) > 1`. -/
theorem exists_meromorphic_ext_dedekindZetaCubic :
    ∃ H : ℂ → ℂ,
      DifferentiableOn ℂ H {s : ℂ | 0 < s.re} ∧
      ∀ s : ℂ, 1 < s.re → H s = (s - 1) * rayHeckeL (RayChar.trivial 1) 0 0 s := by
  have hL : 0 < Real.log eps0 := log_eps0_pos
  let gPos : ℝ → ℂ := fun x => ∫ w in Set.Ioc 0 (Real.log eps0), rayThetaNZ (RayChar.trivial 1) x w
  let gNeg : ℝ → ℂ := fun u =>
    ((1 / Real.sqrt 108 : ℝ) : ℂ) * ∫ w in Set.Ioc 0 (Real.log eps0), dualThetaTail 1 0 u w
  let Γfac : ℂ → ℂ := fun s =>
    (2 / 3 : ℂ) * (2 : ℂ) ^ (-s) * (Real.pi : ℂ) ^ (-(3 * s / 2)) *
      Complex.Gamma (s / 2) * Complex.Gamma s
  let Num : ℂ → ℂ := fun s =>
    (s - 1) * (mellinExpTail gPos (3 * s / 2) + mellinExpTail gNeg (3 * (1 - s) / 2)) +
      ((2 * Real.log eps0 / (3 * Real.sqrt 108) : ℝ) : ℂ) -
      (s - 1) * (((2 * Real.log eps0 / 3 : ℝ) : ℂ) / s)
  have hgPos_meas : AEStronglyMeasurable gPos (volume.restrict (Set.Ioi 0)) := by
    have hmeas : StronglyMeasurable (fun p : ℝ × ℝ => rayThetaNZ (RayChar.trivial 1) p.1 p.2) := by
      unfold rayThetaNZ
      refine StronglyMeasurable.tsum fun z => ?_
      split_ifs with hz
      · exact stronglyMeasurable_const
      · exact Continuous.stronglyMeasurable (by unfold cubicHeckeQuad; fun_prop)
    exact (hmeas.integral_prod_right).aestronglyMeasurable
  have hgNeg_meas : AEStronglyMeasurable gNeg (volume.restrict (Set.Ioi 0)) := by
    have hmeas : StronglyMeasurable (fun p : ℝ × ℝ => dualThetaTail 1 0 p.1 p.2) := by
      unfold dualThetaTail
      refine StronglyMeasurable.tsum fun t => ?_
      split_ifs with ht
      · exact stronglyMeasurable_const
      · refine Continuous.stronglyMeasurable ?_
        unfold cubicDualQuad sigma0R sigma1NormSqR
        have h1 : Continuous (fun p : ℝ × ℝ => 1 / (((1 : ℕ) : ℝ) ^ 2 * Real.exp (-p.1 - 2 * p.2))) :=
          continuous_const.div (continuous_const.mul (by fun_prop))
            (fun p => mul_ne_zero (pow_ne_zero 2 (Nat.cast_ne_zero.mpr one_ne_zero)) (Real.exp_ne_zero _))
        have h2 : Continuous (fun p : ℝ × ℝ => 2 / (((1 : ℕ) : ℝ) ^ 2 * Real.exp (-p.1 + p.2))) :=
          continuous_const.div (continuous_const.mul (by fun_prop))
            (fun p => mul_ne_zero (pow_ne_zero 2 (Nat.cast_ne_zero.mpr one_ne_zero)) (Real.exp_ne_zero _))
        exact Complex.continuous_exp.comp
          ((continuous_const.mul (Complex.continuous_ofReal.comp ((h1.mul continuous_const).add (h2.mul continuous_const)))).add
            continuous_const)
    exact ((hmeas.integral_prod_right).const_mul _).aestronglyMeasurable
  obtain ⟨Cp, hCp_nn, hCp⟩ := exists_rayThetaNZ_pos_bound (RayChar.trivial 1)
  obtain ⟨Cn, hCn_nn, hCn⟩ := exists_dualThetaTail_bound (M := 1) le_rfl
  have hgPos_bd : ∀ x : ℝ, 0 < x → ‖gPos x‖ ≤ (Real.log eps0 * Cp) * Real.exp (-(3 * Real.pi / 2) * Real.exp x) := by
    intro x hx
    have hle := MeasureTheory.norm_integral_le_of_norm_le_const (μ := volume.restrict (Set.Ioc 0 (Real.log eps0)))
      (ae_restrict_of_forall_mem measurableSet_Ioc fun w hw => hCp x w hx hw)
    rw [Measure.real_def, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hL.le] at hle
    linarith
  have hgNeg_bd : ∀ u : ℝ, 0 < u →
      ‖gNeg u‖ ≤ ((1 / Real.sqrt 108) * Real.log eps0 * Cn) * Real.exp (-(Real.pi / 24) * Real.exp u) := by
    intro u hu
    dsimp only [gNeg]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hint : ‖∫ w in Set.Ioc 0 (Real.log eps0), dualThetaTail 1 0 u w‖ ≤
        Real.log eps0 * Cn * Real.exp (-(Real.pi / 24) * Real.exp u) := by
      have hle := MeasureTheory.norm_integral_le_of_norm_le_const (μ := volume.restrict (Set.Ioc 0 (Real.log eps0)))
        (ae_restrict_of_forall_mem measurableSet_Ioc fun w hw => by
          have h := hCn 0 u w hu hw
          simpa only [Nat.cast_one, one_pow, mul_one] using h)
      rw [Measure.real_def, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hL.le] at hle
      linarith
    calc (1 / Real.sqrt 108) * _ ≤ (1 / Real.sqrt 108) * _ := mul_le_mul_of_nonneg_left hint (by positivity)
      _ = _ := by ring
  refine ⟨fun s => Num s / Γfac s, ?_, ?_⟩
  · have hgPos_diff : Differentiable ℂ (mellinExpTail gPos) :=
      differentiable_mellinExpTail (mul_nonneg hL.le hCp_nn) (by positivity) hgPos_meas hgPos_bd
    have hgNeg_diff : Differentiable ℂ (mellinExpTail gNeg) :=
      differentiable_mellinExpTail (by positivity) (by positivity) hgNeg_meas hgNeg_bd
    have hnum_diff : DifferentiableOn ℂ Num {s : ℂ | 0 < s.re} := by
      intro s hs
      have hsne : s ≠ 0 := fun h0 => by
        change 0 < s.re at hs; rw [h0, Complex.zero_re] at hs; exact lt_irrefl 0 hs
      have h1 : DifferentiableAt ℂ (fun z : ℂ => mellinExpTail gPos (3 * z / 2)) s :=
        (hgPos_diff _).comp s (((differentiableAt_const (3 : ℂ)).mul differentiableAt_id).div_const 2)
      have h2 : DifferentiableAt ℂ (fun z : ℂ => mellinExpTail gNeg (3 * (1 - z) / 2)) s :=
        (hgNeg_diff _).comp s (((differentiableAt_const (3 : ℂ)).mul
          ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id)).div_const 2)
      have h3 : DifferentiableAt ℂ (fun z : ℂ => ((2 * Real.log eps0 / 3 : ℝ) : ℂ) / z) s :=
        (differentiableAt_const _).div differentiableAt_id hsne
      exact ((((differentiableAt_id.sub (differentiableAt_const 1)).mul (h1.add h2)).add
        (differentiableAt_const _)).sub
        ((differentiableAt_id.sub (differentiableAt_const 1)).mul h3)).differentiableWithinAt
    exact hnum_diff.div cubicGammaFactor_diff_and_ne_zero.1 (fun s hs => cubicGammaFactor_diff_and_ne_zero.2 s hs)
  · intro s hs
    have hs0 : 0 < s.re := by linarith
    have hs1_ne : s - 1 ≠ 0 := fun h => by
      have := congrArg Complex.re h; simp at this; linarith
    have hΓne : Γfac s ≠ 0 := cubicGammaFactor_diff_and_ne_zero.2 s hs0
    have hmellin := rayThetaNZ_mellin_eq_rayHeckeL (RayChar.trivial 1)
      (by unfold RayChar.trivial; simp) (by unfold RayChar.trivial; simp) hs
    -- Split `∫ x : ℝ` into `Ioi 0` and `u = -x ∈ Ioi 0`.
    have hneg_eval : ∀ u : ℝ, 0 < u →
        gPos (-u) * Complex.exp ((3 * s / 2) * ((-u : ℝ) : ℂ)) =
          ((Real.log eps0 / Real.sqrt 108 : ℝ) : ℂ) * Complex.exp (-(3 * (s - 1) / 2) * (u : ℂ)) -
          (Real.log eps0 : ℂ) * Complex.exp (-(3 * s / 2) * (u : ℂ)) +
          gNeg u * Complex.exp ((3 * (1 - s) / 2) * (u : ℂ)) := by
      intro u hu
      have hθ : gPos (-u) =
          ((Real.log eps0 / Real.sqrt 108 : ℝ) : ℂ) * (Real.exp (3 * u / 2) : ℂ) -
          (Real.log eps0 : ℂ) + (Real.exp (3 * u / 2) : ℂ) * gNeg u := by
        dsimp only [gPos, gNeg]
        have hcongr : (∫ w in Set.Ioc 0 (Real.log eps0), rayThetaNZ (RayChar.trivial 1) (-u) w) =
            ∫ w in Set.Ioc 0 (Real.log eps0),
              (((1 / Real.sqrt 108 : ℝ) : ℂ) * (Real.exp (3 * u / 2) : ℂ) - 1) +
              ((1 / Real.sqrt 108 : ℝ) : ℂ) * (Real.exp (3 * u / 2) : ℂ) * dualThetaTail 1 0 u w :=
          MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun w _ => rayThetaNZ_trivial_one_neg u w
        rw [hcongr]
        have hdual_int : IntegrableOn (fun w : ℝ => dualThetaTail 1 0 u w) (Set.Ioc 0 (Real.log eps0)) volume := by
          have hmeas : StronglyMeasurable (fun w : ℝ => dualThetaTail 1 0 u w) := by
            unfold dualThetaTail
            refine StronglyMeasurable.tsum fun t => ?_
            split_ifs with ht
            · exact stronglyMeasurable_const
            · refine Continuous.stronglyMeasurable ?_
              unfold cubicDualQuad sigma0R sigma1NormSqR
              have h1 : Continuous (fun w : ℝ => 1 / (((1 : ℕ) : ℝ) ^ 2 * Real.exp (-u - 2 * w))) :=
                continuous_const.div (continuous_const.mul (by fun_prop))
                  (fun w => mul_ne_zero (pow_ne_zero 2 (Nat.cast_ne_zero.mpr one_ne_zero)) (Real.exp_ne_zero _))
              have h2 : Continuous (fun w : ℝ => 2 / (((1 : ℕ) : ℝ) ^ 2 * Real.exp (-u + w))) :=
                continuous_const.div (continuous_const.mul (by fun_prop))
                  (fun w => mul_ne_zero (pow_ne_zero 2 (Nat.cast_ne_zero.mpr one_ne_zero)) (Real.exp_ne_zero _))
              exact Complex.continuous_exp.comp
                ((continuous_const.mul (Complex.continuous_ofReal.comp ((h1.mul continuous_const).add (h2.mul continuous_const)))).add
                  continuous_const)
          refine Integrable.mono' (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := Cn * Real.exp (-(Real.pi / 24) * Real.exp u)))
            hmeas.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ioc fun w hw => ?_)
          simpa only [Nat.cast_one, one_pow, mul_one] using hCn 0 u w hu hw
        rw [MeasureTheory.integral_add (integrableOn_const (hs := measure_Ioc_lt_top.ne))
            (hdual_int.const_mul _),
            MeasureTheory.setIntegral_const, Measure.real_def, Real.volume_Ioc, sub_zero,
            ENNReal.toReal_ofReal hL.le, Complex.real_smul,
            MeasureTheory.integral_const_mul]
        push_cast; ring
      rw [hθ]
      have he1 : (Real.exp (3 * u / 2) : ℂ) * Complex.exp ((3 * s / 2) * ((-u : ℝ) : ℂ)) =
          Complex.exp (-(3 * (s - 1) / 2) * (u : ℂ)) := by
        rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
      have he2 : Complex.exp ((3 * s / 2) * ((-u : ℝ) : ℂ)) = Complex.exp (-(3 * s / 2) * (u : ℂ)) := by
        congr 1; push_cast; ring
      have he3 : (Real.exp (3 * u / 2) : ℂ) * Complex.exp ((3 * s / 2) * ((-u : ℝ) : ℂ)) =
          Complex.exp ((3 * (1 - s) / 2) * (u : ℂ)) := by
        rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
      calc (((Real.log eps0 / Real.sqrt 108 : ℝ) : ℂ) * (Real.exp (3 * u / 2) : ℂ) -
              (Real.log eps0 : ℂ) + (Real.exp (3 * u / 2) : ℂ) * gNeg u) *
            Complex.exp ((3 * s / 2) * ((-u : ℝ) : ℂ))
          = ((Real.log eps0 / Real.sqrt 108 : ℝ) : ℂ) *
              ((Real.exp (3 * u / 2) : ℂ) * Complex.exp ((3 * s / 2) * ((-u : ℝ) : ℂ))) -
            (Real.log eps0 : ℂ) * Complex.exp ((3 * s / 2) * ((-u : ℝ) : ℂ)) +
            gNeg u * ((Real.exp (3 * u / 2) : ℂ) * Complex.exp ((3 * s / 2) * ((-u : ℝ) : ℂ))) := by ring
        _ = _ := by nth_rw 1 [he1]; rw [he3, he2]
    -- Show the full integrand `gPos x * cexp ((3*s/2)*x)` is integrable on `ℝ` (via `Ioi 0` and `Iic 0`).
    have hpos_int : IntegrableOn (fun x : ℝ => gPos x * Complex.exp ((3 * s / 2) * (x : ℂ))) (Set.Ioi 0) volume := by
      obtain ⟨K, _, hK⟩ := exists_exp_neg_exp_dom (by positivity : (0 : ℝ) < 3 * Real.pi / 2) (3 * s.re / 2)
      refine ((integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).const_mul (Real.log eps0 * Cp * K)).mono'
        (hgPos_meas.mul (by fun_prop)) (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => ?_)
      rw [norm_mul, Complex.norm_exp, show ((3 * s / 2) * (x : ℂ)).re = (3 * s.re / 2) * x by simp [Complex.mul_re]]
      have h1 := hgPos_bd x hx
      have h2 := (hK x hx).1
      calc ‖gPos x‖ * Real.exp ((3 * s.re / 2) * x)
          ≤ (Real.log eps0 * Cp * Real.exp (-(3 * Real.pi / 2) * Real.exp x)) * Real.exp ((3 * s.re / 2) * x) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = Real.log eps0 * Cp * Real.exp ((3 * s.re / 2) * x - (3 * Real.pi / 2) * Real.exp x) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ Real.log eps0 * Cp * (K * Real.exp (-x)) :=
            mul_le_mul_of_nonneg_left h2 (mul_nonneg hL.le (by
              have h0 := hCp 1 (Real.log eps0) one_pos ⟨hL, le_rfl⟩
              have hnn : 0 ≤ ‖rayThetaNZ (RayChar.trivial 1) 1 (Real.log eps0)‖ := norm_nonneg _
              exact nonneg_of_mul_nonneg_left (le_trans hnn h0) (Real.exp_pos _)))
        _ = Real.log eps0 * Cp * K * Real.exp (-1 * x) := by ring_nf
    have hneg_tail_int : IntegrableOn (fun u : ℝ => gNeg u * Complex.exp ((3 * (1 - s) / 2) * (u : ℂ))) (Set.Ioi 0) volume := by
      obtain ⟨K, _, hK⟩ := exists_exp_neg_exp_dom (by positivity : (0 : ℝ) < Real.pi / 24) (3 * (1 - s.re) / 2)
      refine ((integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).const_mul
        ((1 / Real.sqrt 108) * Real.log eps0 * Cn * K)).mono'
        (hgNeg_meas.mul (by fun_prop)) (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => ?_)
      rw [norm_mul, Complex.norm_exp,
          show ((3 * (1 - s) / 2) * (u : ℂ)).re = (3 * (1 - s.re) / 2) * u by simp [Complex.mul_re]]
      have h1 := hgNeg_bd u hu
      have h2 := (hK u hu).1
      have hCn_nn : 0 ≤ Cn := by
        have h0 := hCn 0 1 (Real.log eps0) one_pos ⟨hL, le_rfl⟩
        exact nonneg_of_mul_nonneg_left (le_trans (norm_nonneg _) h0) (Real.exp_pos _)
      calc ‖gNeg u‖ * Real.exp ((3 * (1 - s.re) / 2) * u)
          ≤ ((1 / Real.sqrt 108) * Real.log eps0 * Cn * Real.exp (-(Real.pi / 24) * Real.exp u)) *
              Real.exp ((3 * (1 - s.re) / 2) * u) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = (1 / Real.sqrt 108) * Real.log eps0 * Cn * Real.exp ((3 * (1 - s.re) / 2) * u - (Real.pi / 24) * Real.exp u) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ (1 / Real.sqrt 108) * Real.log eps0 * Cn * (K * Real.exp (-u)) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (1 / Real.sqrt 108) * Real.log eps0 * Cn * K * Real.exp (-1 * u) := by ring_nf
    have hcexp_int : ∀ {z : ℂ}, 0 < z.re →
        IntegrableOn (fun u : ℝ => Complex.exp (-z * (u : ℂ))) (Set.Ioi 0) volume := fun {z} hz => by
      refine (integrableOn_exp_mul_Ioi (by linarith : -z.re < 0) 0).mono' (by fun_prop)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun u _ => ?_)
      rw [Complex.norm_exp, show (-z * (u : ℂ)).re = -z.re * u by simp [Complex.mul_re]]
    have hneg_Ioi_int : IntegrableOn (fun u : ℝ => gPos (-u) * Complex.exp ((3 * s / 2) * ((-u : ℝ) : ℂ)))
        (Set.Ioi 0) volume := by
      have hsum_int : IntegrableOn (fun u : ℝ =>
          ((Real.log eps0 / Real.sqrt 108 : ℝ) : ℂ) * Complex.exp (-(3 * (s - 1) / 2) * (u : ℂ)) -
          (Real.log eps0 : ℂ) * Complex.exp (-(3 * s / 2) * (u : ℂ)) +
          gNeg u * Complex.exp ((3 * (1 - s) / 2) * (u : ℂ))) (Set.Ioi 0) volume :=
        (((hcexp_int (by simp; linarith)).const_mul _).sub ((hcexp_int (by simp; linarith)).const_mul _)).add hneg_tail_int
      exact hsum_int.congr_fun (fun u hu => (hneg_eval u hu).symm) measurableSet_Ioi
    have hfull_int : Integrable (fun x : ℝ => gPos x * Complex.exp ((3 * s / 2) * (x : ℂ))) volume := by
      have hIic_int : IntegrableOn (fun x : ℝ => gPos x * Complex.exp ((3 * s / 2) * (x : ℂ))) (Set.Iic 0) volume := by
        rw [← integrable_indicator_iff measurableSet_Iic]
        have hcomp := (integrable_indicator_iff measurableSet_Ioi).mpr hneg_Ioi_int |>.comp_neg
        refine hcomp.congr ?_
        have hae0 : ∀ᵐ x : ℝ ∂volume, x ≠ (0 : ℝ) := ae_iff.mpr (by simp)
        filter_upwards [hae0] with x hx
        by_cases hle : x ≤ 0
        · have hpos : 0 < -x := by linarith [lt_of_le_of_ne hle hx]
          simp [Set.indicator_of_mem (show x ∈ Set.Iic (0 : ℝ) from hle),
                Set.indicator_of_mem (show -x ∈ Set.Ioi (0 : ℝ) from hpos)]
        · have hnot : ¬ (0 < -x) := by linarith
          simp [Set.indicator_of_notMem (show x ∉ Set.Iic (0 : ℝ) from hle),
                Set.indicator_of_notMem (show -x ∉ Set.Ioi (0 : ℝ) from hnot)]
      rw [← integrableOn_univ, show (Set.univ : Set ℝ) = Set.Iic 0 ∪ Set.Ioi 0 by ext y; simp]
      exact hIic_int.union hpos_int
    have hsplit := integral_eq_Ioi_add_Ioi_neg hfull_int
    have hneg_val : (∫ u in Set.Ioi (0 : ℝ), gPos (-u) * Complex.exp ((3 * s / 2) * ((-u : ℝ) : ℂ))) =
        ((2 * Real.log eps0 / (3 * Real.sqrt 108) : ℝ) : ℂ) / (s - 1) -
        ((2 * Real.log eps0 / 3 : ℝ) : ℂ) / s + mellinExpTail gNeg (3 * (1 - s) / 2) := by
      have hre1 : 0 < (3 * (s - 1) / 2).re := by
        rw [Complex.div_ofNat_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.sub_re, Complex.one_re]
        linarith
      have hre2 : 0 < (3 * s / 2).re := by
        rw [Complex.div_ofNat_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat]
        linarith
      have h1_int : IntegrableOn (fun u : ℝ =>
          ((Real.log eps0 / Real.sqrt 108 : ℝ) : ℂ) * Complex.exp (-(3 * (s - 1) / 2) * (u : ℂ)))
          (Set.Ioi 0) volume := (hcexp_int hre1).const_mul _
      have h2_int : IntegrableOn (fun u : ℝ =>
          (Real.log eps0 : ℂ) * Complex.exp (-(3 * s / 2) * (u : ℂ)))
          (Set.Ioi 0) volume := (hcexp_int hre2).const_mul _
      have h12_int : IntegrableOn (fun u : ℝ =>
          ((Real.log eps0 / Real.sqrt 108 : ℝ) : ℂ) * Complex.exp (-(3 * (s - 1) / 2) * (u : ℂ)) -
          (Real.log eps0 : ℂ) * Complex.exp (-(3 * s / 2) * (u : ℂ))) (Set.Ioi 0) volume :=
        h1_int.sub h2_int
      rw [MeasureTheory.setIntegral_congr_fun (measurableSet_Ioi (a := (0 : ℝ))) (fun u hu => hneg_eval u hu),
          MeasureTheory.integral_add h12_int hneg_tail_int,
          MeasureTheory.integral_sub h1_int h2_int,
          MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
          integral_cexp_neg_mul_Ioi hre1, integral_cexp_neg_mul_Ioi hre2]
      change _ = _ + ∫ u in Set.Ioi (0 : ℝ), gNeg u * Complex.exp ((3 * (1 - s) / 2) * (u : ℂ))
      have hs0_ne : s ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hs0; exact lt_irrefl 0 hs0
      congr 1; push_cast; field_simp [hs1_ne, hs0_ne]
    have hident : Γfac s * rayHeckeL (RayChar.trivial 1) 0 0 s =
        mellinExpTail gPos (3 * s / 2) + mellinExpTail gNeg (3 * (1 - s) / 2) +
        ((2 * Real.log eps0 / (3 * Real.sqrt 108) : ℝ) : ℂ) / (s - 1) -
        ((2 * Real.log eps0 / 3 : ℝ) : ℂ) / s := by
      have h1 : Γfac s * rayHeckeL (RayChar.trivial 1) 0 0 s =
          ∫ x : ℝ, gPos x * Complex.exp ((3 * s / 2) * (x : ℂ)) := hmellin.symm
      rw [h1, hsplit, hneg_val]
      change mellinExpTail gPos (3 * s / 2) + _ = _
      ring
    rw [div_eq_iff hΓne]
    calc Num s = (s - 1) * (mellinExpTail gPos (3 * s / 2) + mellinExpTail gNeg (3 * (1 - s) / 2) +
            ((2 * Real.log eps0 / (3 * Real.sqrt 108) : ℝ) : ℂ) / (s - 1) -
            ((2 * Real.log eps0 / 3 : ℝ) : ℂ) / s) := by
          dsimp only [Num]; field_simp [hs1_ne]
      _ = (s - 1) * (Γfac s * rayHeckeL (RayChar.trivial 1) 0 0 s) := by rw [← hident]
      _ = (s - 1) * rayHeckeL (RayChar.trivial 1) 0 0 s * Γfac s := by ring

/-- **Main Theorem 2 (Holomorphic Continuation of Even Unit-Invariant `L(s, χ)` to `{Re(s) > 0}`)**:
    For any `M ≥ 1` and nontrivial `χ : RayChar M` with `χ(fundUnit) = 1` and `χ(-1) = 1`,
    there exists a holomorphic function `L : ℂ → ℂ` on `{Re(s) > 0}` agreeing with `rayHeckeL χ 0 0`
    on `{Re(s) > 1}`. -/
theorem exists_holomorphic_ext_rayHeckeL_even {M : ℕ} (hM : 1 ≤ M) {χ : RayChar M}
    (hnt : χ.isNontrivial) (hfu : χ.val CubicInt.fundUnit = 1) (hneg : χ.val (-1) = 1) :
    ∃ L : ℂ → ℂ,
      DifferentiableOn ℂ L {s : ℂ | 0 < s.re} ∧
      ∀ s : ℂ, 1 < s.re → L s = rayHeckeL χ 0 0 s := by
  have hL : 0 < Real.log eps0 := log_eps0_pos
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  let gPos : ℝ → ℂ := fun x => ∫ w in Set.Ioc 0 (Real.log eps0), rayThetaNZ χ x w
  let gNeg : ℝ → ℂ := fun u =>
    ((1 / (Real.sqrt 108 * (M : ℝ) ^ 3) : ℝ) : ℂ) *
      ∫ w in Set.Ioc 0 (Real.log eps0), ∑ r ∈ cubicUnitResidues M, χ.val r * dualThetaTail M r u w
  let Γfac : ℂ → ℂ := fun s =>
    (2 / 3 : ℂ) * (2 : ℂ) ^ (-s) * (Real.pi : ℂ) ^ (-(3 * s / 2)) *
      Complex.Gamma (s / 2) * Complex.Gamma s
  have hgPos_meas : AEStronglyMeasurable gPos (volume.restrict (Set.Ioi 0)) := by
    have hmeas : StronglyMeasurable (fun p : ℝ × ℝ => rayThetaNZ χ p.1 p.2) := by
      unfold rayThetaNZ
      refine StronglyMeasurable.tsum fun z => ?_
      split_ifs with hz
      · exact stronglyMeasurable_const
      · exact Continuous.stronglyMeasurable (by unfold cubicHeckeQuad; fun_prop)
    exact (hmeas.integral_prod_right).aestronglyMeasurable
  have hgNeg_meas : AEStronglyMeasurable gNeg (volume.restrict (Set.Ioi 0)) := by
    have hmeas : StronglyMeasurable (fun p : ℝ × ℝ =>
        ∑ r ∈ cubicUnitResidues M, χ.val r * dualThetaTail M r p.1 p.2) := by
      refine Finset.stronglyMeasurable_fun_sum _ fun r _ =>
        (StronglyMeasurable.const_mul (f := fun p : ℝ × ℝ => dualThetaTail M r p.1 p.2) ?_ (χ.val r))
      have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      unfold dualThetaTail
      refine StronglyMeasurable.tsum fun t => ?_
      split_ifs with ht
      · exact stronglyMeasurable_const
      · refine Continuous.stronglyMeasurable ?_
        unfold cubicDualQuad sigma0R sigma1NormSqR
        have h1 : Continuous (fun p : ℝ × ℝ => 1 / ((M : ℝ) ^ 2 * Real.exp (-p.1 - 2 * p.2))) :=
          continuous_const.div (continuous_const.mul (by fun_prop))
            (fun p => mul_ne_zero (pow_ne_zero 2 hMne) (Real.exp_ne_zero _))
        have h2 : Continuous (fun p : ℝ × ℝ => 2 / ((M : ℝ) ^ 2 * Real.exp (-p.1 + p.2))) :=
          continuous_const.div (continuous_const.mul (by fun_prop))
            (fun p => mul_ne_zero (pow_ne_zero 2 hMne) (Real.exp_ne_zero _))
        exact Complex.continuous_exp.comp
          ((continuous_const.mul (Complex.continuous_ofReal.comp ((h1.mul continuous_const).add (h2.mul continuous_const)))).add
            continuous_const)
    exact ((hmeas.integral_prod_right).const_mul _).aestronglyMeasurable
  obtain ⟨Cp, hCp_nn, hCp⟩ := exists_rayThetaNZ_pos_bound χ
  obtain ⟨Cn, hCn_nn, hCn⟩ := exists_dualThetaTail_bound hM
  have hgPos_bd : ∀ x : ℝ, 0 < x → ‖gPos x‖ ≤ (Real.log eps0 * Cp) * Real.exp (-(3 * Real.pi / 2) * Real.exp x) := by
    intro x hx
    have hle := MeasureTheory.norm_integral_le_of_norm_le_const (μ := volume.restrict (Set.Ioc 0 (Real.log eps0)))
      (ae_restrict_of_forall_mem measurableSet_Ioc fun w hw => hCp x w hx hw)
    rw [Measure.real_def, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hL.le] at hle
    linarith
  set Cdual : ℝ := (1 / (Real.sqrt 108 * (M : ℝ) ^ 3)) * Real.log eps0 * ((cubicUnitResidues M).card : ℝ) * Cn
  have hCdual_nn : 0 ≤ Cdual := by positivity
  have hgNeg_bd : ∀ u : ℝ, 0 < u →
      ‖gNeg u‖ ≤ Cdual * Real.exp (-(Real.pi / (24 * (M : ℝ) ^ 2)) * Real.exp u) := by
    intro u hu
    dsimp only [gNeg]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hsum_bd : ∀ w ∈ Set.Ioc 0 (Real.log eps0),
        ‖∑ r ∈ cubicUnitResidues M, χ.val r * dualThetaTail M r u w‖ ≤
        ((cubicUnitResidues M).card : ℝ) * Cn * Real.exp (-(Real.pi / (24 * (M : ℝ) ^ 2)) * Real.exp u) := by
      intro w hw
      calc ‖∑ r ∈ cubicUnitResidues M, χ.val r * dualThetaTail M r u w‖
          ≤ ∑ r ∈ cubicUnitResidues M, ‖χ.val r * dualThetaTail M r u w‖ := norm_sum_le _ _
        _ ≤ ∑ _r ∈ cubicUnitResidues M, Cn * Real.exp (-(Real.pi / (24 * (M : ℝ) ^ 2)) * Real.exp u) := by
            refine Finset.sum_le_sum fun r hr => ?_
            have hcop : Nat.Coprime r.norm.natAbs M := (Finset.mem_filter.mp hr).2
            rw [norm_mul, χ.norm_eq_one_of_coprime r hcop, one_mul]
            exact hCn r u w hu hw
        _ = ((cubicUnitResidues M).card : ℝ) * Cn * Real.exp (-(Real.pi / (24 * (M : ℝ) ^ 2)) * Real.exp u) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
    have hint : ‖∫ w in Set.Ioc 0 (Real.log eps0), ∑ r ∈ cubicUnitResidues M, χ.val r * dualThetaTail M r u w‖ ≤
        Real.log eps0 * ((cubicUnitResidues M).card : ℝ) * Cn * Real.exp (-(Real.pi / (24 * (M : ℝ) ^ 2)) * Real.exp u) := by
      have hle := MeasureTheory.norm_integral_le_of_norm_le_const (μ := volume.restrict (Set.Ioc 0 (Real.log eps0)))
        (ae_restrict_of_forall_mem measurableSet_Ioc hsum_bd)
      rw [Measure.real_def, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hL.le] at hle
      linarith
    calc (1 / (Real.sqrt 108 * (M : ℝ) ^ 3)) * _ ≤ (1 / (Real.sqrt 108 * (M : ℝ) ^ 3)) * _ :=
          mul_le_mul_of_nonneg_left hint (by positivity)
      _ = _ := by dsimp only [Cdual]; ring
  refine ⟨fun s => (mellinExpTail gPos (3 * s / 2) + mellinExpTail gNeg (3 * (1 - s) / 2)) / Γfac s, ?_, ?_⟩
  · have hgPos_diff : Differentiable ℂ (mellinExpTail gPos) :=
      differentiable_mellinExpTail (mul_nonneg hL.le hCp_nn) (by positivity) hgPos_meas hgPos_bd
    have hgNeg_diff : Differentiable ℂ (mellinExpTail gNeg) :=
      differentiable_mellinExpTail hCdual_nn (by positivity) hgNeg_meas hgNeg_bd
    have hnum_diff : DifferentiableOn ℂ (fun s : ℂ =>
        mellinExpTail gPos (3 * s / 2) + mellinExpTail gNeg (3 * (1 - s) / 2)) {s : ℂ | 0 < s.re} := by
      intro s _
      have h1 : DifferentiableAt ℂ (fun z : ℂ => mellinExpTail gPos (3 * z / 2)) s :=
        (hgPos_diff _).comp s (((differentiableAt_const (3 : ℂ)).mul differentiableAt_id).div_const 2)
      have h2 : DifferentiableAt ℂ (fun z : ℂ => mellinExpTail gNeg (3 * (1 - z) / 2)) s :=
        (hgNeg_diff _).comp s (((differentiableAt_const (3 : ℂ)).mul
          ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id)).div_const 2)
      exact (h1.add h2).differentiableWithinAt
    exact hnum_diff.div cubicGammaFactor_diff_and_ne_zero.1 (fun s hs => cubicGammaFactor_diff_and_ne_zero.2 s hs)
  · intro s hs
    have hs0 : 0 < s.re := by linarith
    have hΓne : Γfac s ≠ 0 := cubicGammaFactor_diff_and_ne_zero.2 s hs0
    have hmellin := rayThetaNZ_mellin_eq_rayHeckeL χ hfu hneg hs
    have hneg_eval : ∀ u : ℝ, 0 < u →
        gPos (-u) * Complex.exp ((3 * s / 2) * ((-u : ℝ) : ℂ)) =
          gNeg u * Complex.exp ((3 * (1 - s) / 2) * (u : ℂ)) := by
      intro u _
      have hθ : gPos (-u) = (Real.exp (3 * u / 2) : ℂ) * gNeg u := by
        dsimp only [gPos, gNeg]
        have hcongr : (∫ w in Set.Ioc 0 (Real.log eps0), rayThetaNZ χ (-u) w) =
            ∫ w in Set.Ioc 0 (Real.log eps0),
              ((1 / (Real.sqrt 108 * (M : ℝ) ^ 3) : ℝ) : ℂ) * (Real.exp (3 * u / 2) : ℂ) *
                ∑ r ∈ cubicUnitResidues M, χ.val r * dualThetaTail M r u w :=
          MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun w _ => rayThetaNZ_nontrivial_neg hM hnt u w
        rw [hcongr, MeasureTheory.integral_const_mul]; ring
      rw [hθ]
      have he3 : (Real.exp (3 * u / 2) : ℂ) * Complex.exp ((3 * s / 2) * ((-u : ℝ) : ℂ)) =
          Complex.exp ((3 * (1 - s) / 2) * (u : ℂ)) := by
        rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
      calc (Real.exp (3 * u / 2) : ℂ) * gNeg u * Complex.exp ((3 * s / 2) * ((-u : ℝ) : ℂ))
          = gNeg u * ((Real.exp (3 * u / 2) : ℂ) * Complex.exp ((3 * s / 2) * ((-u : ℝ) : ℂ))) := by ring
        _ = _ := by rw [he3]
    have hpos_int : IntegrableOn (fun x : ℝ => gPos x * Complex.exp ((3 * s / 2) * (x : ℂ))) (Set.Ioi 0) volume := by
      obtain ⟨K, _, hK⟩ := exists_exp_neg_exp_dom (by positivity : (0 : ℝ) < 3 * Real.pi / 2) (3 * s.re / 2)
      refine ((integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).const_mul (Real.log eps0 * Cp * K)).mono'
        (hgPos_meas.mul (by fun_prop)) (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => ?_)
      rw [norm_mul, Complex.norm_exp, show ((3 * s / 2) * (x : ℂ)).re = (3 * s.re / 2) * x by simp [Complex.mul_re]]
      calc ‖gPos x‖ * Real.exp ((3 * s.re / 2) * x)
          ≤ (Real.log eps0 * Cp * Real.exp (-(3 * Real.pi / 2) * Real.exp x)) * Real.exp ((3 * s.re / 2) * x) :=
            mul_le_mul_of_nonneg_right (hgPos_bd x hx) (Real.exp_pos _).le
        _ = Real.log eps0 * Cp * Real.exp ((3 * s.re / 2) * x - (3 * Real.pi / 2) * Real.exp x) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ Real.log eps0 * Cp * (K * Real.exp (-x)) :=
            mul_le_mul_of_nonneg_left (hK x hx).1 (mul_nonneg hL.le hCp_nn)
        _ = Real.log eps0 * Cp * K * Real.exp (-1 * x) := by ring_nf
    have hneg_tail_int : IntegrableOn (fun u : ℝ => gNeg u * Complex.exp ((3 * (1 - s) / 2) * (u : ℂ))) (Set.Ioi 0) volume := by
      obtain ⟨K, _, hK⟩ := exists_exp_neg_exp_dom (by positivity : (0 : ℝ) < Real.pi / (24 * (M : ℝ) ^ 2)) (3 * (1 - s.re) / 2)
      refine ((integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).const_mul (Cdual * K)).mono'
        (hgNeg_meas.mul (by fun_prop)) (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => ?_)
      rw [norm_mul, Complex.norm_exp,
          show ((3 * (1 - s) / 2) * (u : ℂ)).re = (3 * (1 - s.re) / 2) * u by simp [Complex.mul_re]]
      calc ‖gNeg u‖ * Real.exp ((3 * (1 - s.re) / 2) * u)
          ≤ (Cdual * Real.exp (-(Real.pi / (24 * (M : ℝ) ^ 2)) * Real.exp u)) *
              Real.exp ((3 * (1 - s.re) / 2) * u) := mul_le_mul_of_nonneg_right (hgNeg_bd u hu) (Real.exp_pos _).le
        _ = Cdual * Real.exp ((3 * (1 - s.re) / 2) * u - (Real.pi / (24 * (M : ℝ) ^ 2)) * Real.exp u) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ Cdual * (K * Real.exp (-u)) := mul_le_mul_of_nonneg_left (hK u hu).1 hCdual_nn
        _ = Cdual * K * Real.exp (-1 * u) := by ring_nf
    have hneg_Ioi_int : IntegrableOn (fun u : ℝ => gPos (-u) * Complex.exp ((3 * s / 2) * ((-u : ℝ) : ℂ)))
        (Set.Ioi 0) volume :=
      hneg_tail_int.congr_fun (fun u hu => (hneg_eval u hu).symm) measurableSet_Ioi
    have hfull_int : Integrable (fun x : ℝ => gPos x * Complex.exp ((3 * s / 2) * (x : ℂ))) volume := by
      have hIic_int : IntegrableOn (fun x : ℝ => gPos x * Complex.exp ((3 * s / 2) * (x : ℂ))) (Set.Iic 0) volume := by
        rw [← integrable_indicator_iff measurableSet_Iic]
        have hcomp := (integrable_indicator_iff measurableSet_Ioi).mpr hneg_Ioi_int |>.comp_neg
        refine hcomp.congr ?_
        have hae0 : ∀ᵐ x : ℝ ∂volume, x ≠ (0 : ℝ) := ae_iff.mpr (by simp)
        filter_upwards [hae0] with x hx
        by_cases hle : x ≤ 0
        · have hpos : 0 < -x := by linarith [lt_of_le_of_ne hle hx]
          simp [Set.indicator_of_mem (show x ∈ Set.Iic (0 : ℝ) from hle),
                Set.indicator_of_mem (show -x ∈ Set.Ioi (0 : ℝ) from hpos)]
        · have hnot : ¬ (0 < -x) := by linarith
          simp [Set.indicator_of_notMem (show x ∉ Set.Iic (0 : ℝ) from hle),
                Set.indicator_of_notMem (show -x ∉ Set.Ioi (0 : ℝ) from hnot)]
      rw [← integrableOn_univ, show (Set.univ : Set ℝ) = Set.Iic 0 ∪ Set.Ioi 0 by ext y; simp]
      exact hIic_int.union hpos_int
    have hsplit := integral_eq_Ioi_add_Ioi_neg hfull_int
    have hneg_val : (∫ u in Set.Ioi (0 : ℝ), gPos (-u) * Complex.exp ((3 * s / 2) * ((-u : ℝ) : ℂ))) =
        mellinExpTail gNeg (3 * (1 - s) / 2) :=
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun u hu => hneg_eval u hu)
    rw [div_eq_iff hΓne]
    calc mellinExpTail gPos (3 * s / 2) + mellinExpTail gNeg (3 * (1 - s) / 2)
        = ∫ x : ℝ, gPos x * Complex.exp ((3 * s / 2) * (x : ℂ)) := by
          rw [hsplit, hneg_val]; rfl
      _ = Γfac s * rayHeckeL χ 0 0 s := hmellin
      _ = rayHeckeL χ 0 0 s * Γfac s := mul_comm _ _

end HeathBrown2001
