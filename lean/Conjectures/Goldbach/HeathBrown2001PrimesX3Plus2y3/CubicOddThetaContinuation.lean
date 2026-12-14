import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicOddThetaTransform

namespace HeathBrown2001

open Complex Real MeasureTheory Filter Topology

/-! ### Section 3: Odd Mellin Unfolding and Holomorphic Continuation to `{Re(s) > 0}` -/

lemma cubic_cpow_norm_identity_odd {z0 : CubicInt} (hz0 : inFundDomain z0) (s : ℂ) :
    (sigmaReal z0 : ℂ) * ((Real.pi * sigmaReal z0 ^ 2 : ℝ) : ℂ) ^ (-(s / 2 + 1 / 2)) *
      ((2 * Real.pi * sigma1NormSq z0 : ℝ) : ℂ) ^ (-s) =
    (2 : ℂ) ^ (-s) * (Real.pi : ℂ) ^ (-(3 * s + 1) / 2) * ((z0.norm.natAbs : ℕ) : ℂ) ^ (-s) := by
  have hs0 : 0 < sigmaReal z0 := hz0.1
  have hs1 : 0 < sigma1NormSq z0 := sigma1NormSq_pos_of_ne_zero (ne_zero_of_inFundDomain hz0)
  have hnorm_eq : (z0.norm.natAbs : ℝ) = sigmaReal z0 * sigma1NormSq z0 := by
    have hpos := norm_pos_of_inFundDomain hz0
    have h1z : (z0.norm.natAbs : ℤ) = z0.norm := Int.natAbs_of_nonneg hpos.le
    have h1 : (z0.norm.natAbs : ℝ) = (z0.norm : ℝ) := by rw [← Int.cast_natCast, h1z]
    rw [h1, norm_eq_sigma0_mul_sigma1NormSq]
  have hcpow_pos : ∀ {a b : ℝ} (_ha : 0 < a) (_hb : 0 < b) (w : ℂ),
      ((a * b : ℝ) : ℂ) ^ w = (a : ℂ) ^ w * (b : ℂ) ^ w := fun {a b} ha hb w => by
    rw [Complex.ofReal_mul]; exact Complex.mul_cpow_ofReal_nonneg ha.le hb.le w
  have hsq : ((sigmaReal z0 ^ 2 : ℝ) : ℂ) ^ (-(s / 2 + 1 / 2)) = (sigmaReal z0 : ℂ) ^ (-(s + 1)) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (sq_pos_of_pos hs0).ne'),
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hs0.ne'),
        ← Complex.ofReal_log (sq_pos_of_pos hs0).le, ← Complex.ofReal_log hs0.le,
        Real.log_pow, Nat.cast_ofNat]
    congr 1; push_cast; ring
  have hsig_mul : (sigmaReal z0 : ℂ) * (sigmaReal z0 : ℂ) ^ (-(s + 1)) = (sigmaReal z0 : ℂ) ^ (-s) := by
    have h1 : (sigmaReal z0 : ℂ) = (sigmaReal z0 : ℂ) ^ (1 : ℂ) := (Complex.cpow_one _).symm
    conv_lhs => arg 1; rw [h1]
    rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hs0.ne')]
    congr 1; ring
  have hpi : (Real.pi : ℂ) ^ (-(s / 2 + 1 / 2)) * (Real.pi : ℂ) ^ (-s) = (Real.pi : ℂ) ^ (-(3 * s + 1) / 2) := by
    rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')]
    congr 1; ring
  rw [hcpow_pos Real.pi_pos (sq_pos_of_pos hs0), hsq,
      hcpow_pos (by positivity : (0 : ℝ) < 2 * Real.pi) hs1,
      hcpow_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos,
      show ((z0.norm.natAbs : ℕ) : ℂ) = ((z0.norm.natAbs : ℝ) : ℂ) by push_cast; rfl,
      hnorm_eq, hcpow_pos hs0 hs1]
  calc (sigmaReal z0 : ℂ) * ((Real.pi : ℂ) ^ (-(s / 2 + 1 / 2)) * (sigmaReal z0 : ℂ) ^ (-(s + 1))) *
        (((2 : ℝ) : ℂ) ^ (-s) * (Real.pi : ℂ) ^ (-s) * (sigma1NormSq z0 : ℂ) ^ (-s))
      = (2 : ℂ) ^ (-s) * ((Real.pi : ℂ) ^ (-(s / 2 + 1 / 2)) * (Real.pi : ℂ) ^ (-s)) *
        (((sigmaReal z0 : ℂ) * (sigmaReal z0 : ℂ) ^ (-(s + 1))) * (sigma1NormSq z0 : ℂ) ^ (-s)) := by
          push_cast; ring
    _ = _ := by rw [hpi, hsig_mul]

private lemma integrable_cubicHeckeQuad_odd_w (x : ℝ) (z0 : {z : CubicInt // inFundDomain z}) :
    Integrable (fun w : ℝ =>
      (Real.exp ((x - 2 * w) / 2) : ℂ) *
        (Real.exp (-Real.pi * cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w))
          (z0.1.a : ℝ) (z0.1.b : ℝ) (z0.1.c : ℝ)) : ℂ)) volume := by
  set a : ℝ := Real.pi * Real.exp x * sigmaReal z0.1 ^ 2
  set b : ℝ := 2 * Real.pi * Real.exp x * sigma1NormSq z0.1
  have ha : 0 < a := mul_pos (mul_pos Real.pi_pos (Real.exp_pos x)) (sq_pos_of_pos z0.2.1)
  have hb : 0 < b := mul_pos (mul_pos (by positivity) (Real.exp_pos x))
    (sigma1NormSq_pos_of_ne_zero (ne_zero_of_inFundDomain z0.2))
  have hdom : Integrable (fun w : ℝ =>
      Real.exp (x / 2 - w) * Real.exp (-a * Real.exp (-2 * w)) * Real.exp (-b * Real.exp w)) volume := by
    have hpos_int : IntegrableOn (fun w : ℝ =>
        Real.exp (x / 2 - w) * Real.exp (-a * Real.exp (-2 * w)) * Real.exp (-b * Real.exp w))
        (Set.Ioi 0) volume := by
      have h1 : IntegrableOn (fun w : ℝ => Real.exp (x / 2) * Real.exp (-b * w)) (Set.Ioi 0) volume :=
        (integrableOn_exp_mul_Ioi (by linarith : -b < 0) 0).const_mul _
      refine h1.mono' (by fun_prop) (ae_restrict_of_forall_mem measurableSet_Ioi fun w hw => ?_)
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
      have h1' : Real.exp (x / 2 - w) ≤ Real.exp (x / 2) := Real.exp_le_exp.mpr (by linarith [hw.out])
      have h2' : Real.exp (-a * Real.exp (-2 * w)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [Real.exp_pos (-2 * w)])
      have h3' : Real.exp (-b * Real.exp w) ≤ Real.exp (-b * w) :=
        Real.exp_le_exp.mpr (by nlinarith [Real.add_one_le_exp w])
      calc Real.exp (x / 2 - w) * Real.exp (-a * Real.exp (-2 * w)) * Real.exp (-b * Real.exp w)
          ≤ Real.exp (x / 2) * 1 * Real.exp (-b * w) := by gcongr
        _ = _ := by ring
    have hneg_int : IntegrableOn (fun w : ℝ =>
        Real.exp (x / 2 - w) * Real.exp (-a * Real.exp (-2 * w)) * Real.exp (-b * Real.exp w))
        (Set.Iic 0) volume := by
      obtain ⟨K, _, hK⟩ := exists_exp_neg_exp_dom (by positivity : (0 : ℝ) < a) (1 / 2)
      let K1 : ℝ := max K 1
      have h1 : IntegrableOn (fun w : ℝ => Real.exp (x / 2) * K1 * Real.exp (2 * w)) (Set.Iic 0) volume :=
        (integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 2) 0).const_mul _
      refine h1.mono' (by fun_prop) (ae_restrict_of_forall_mem measurableSet_Iic fun w hw => ?_)
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
      have h3' : Real.exp (-b * Real.exp w) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [Real.exp_pos w])
      have hbound_w : Real.exp (-w) * Real.exp (-a * Real.exp (-2 * w)) ≤ K1 * Real.exp (2 * w) := by
        by_cases hw0 : w = 0
        · subst hw0
          have h10 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
          simp only [neg_zero, Real.exp_zero, mul_one, one_mul, mul_zero]
          exact h10.trans (le_max_right K 1)
        · have hpos : 0 < -2 * w := by linarith [lt_of_le_of_ne hw hw0]
          have hKw := (hK (-2 * w) hpos).1
          rw [← Real.exp_add]
          have heq : -w + -a * Real.exp (-2 * w) = (1 / 2) * (-2 * w) - a * Real.exp (-2 * w) := by ring
          rw [heq]
          have hKw' : Real.exp ((1 / 2) * (-2 * w) - a * Real.exp (-2 * w)) ≤ K * Real.exp (2 * w) := by
            simpa [show -(-2 * w) = 2 * w by ring] using hKw
          exact hKw'.trans (mul_le_mul_of_nonneg_right (le_max_left K 1) (Real.exp_pos _).le)
      calc Real.exp (x / 2 - w) * Real.exp (-a * Real.exp (-2 * w)) * Real.exp (-b * Real.exp w)
          ≤ Real.exp (x / 2 - w) * Real.exp (-a * Real.exp (-2 * w)) * 1 := by gcongr
        _ = Real.exp (x / 2) * (Real.exp (-w) * Real.exp (-a * Real.exp (-2 * w))) := by
            rw [mul_one, show x / 2 - w = x / 2 + (-w) by ring, Real.exp_add]; ring
        _ ≤ Real.exp (x / 2) * (K1 * Real.exp (2 * w)) := mul_le_mul_of_nonneg_left hbound_w (Real.exp_pos _).le
        _ = _ := by ring
    rw [← integrableOn_univ, show (Set.univ : Set ℝ) = Set.Iic 0 ∪ Set.Ioi 0 by ext y; simp]
    exact hneg_int.union hpos_int
  refine hdom.mono' (Continuous.aestronglyMeasurable (by unfold cubicHeckeQuad; fun_prop)) (Eventually.of_forall fun w => ?_)
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
  apply le_of_eq
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 1
  unfold cubicHeckeQuad
  rw [sigma0R_eq_sigma0, sigma1NormSqR_eq_sigma1NormSq,
      show x - 2 * w = x + (-2 * w) by ring, Real.exp_add, Real.exp_add]
  dsimp only [a, b]; ring

private lemma rayThetaOdd_swap_w {M : ℕ} (χ : RayChar M) (x : ℝ) :
    (∫ w in Set.Ioc 0 (Real.log eps0), rayThetaOdd χ x w) =
      ∑' z : CubicInt, ∫ w in Set.Ioc 0 (Real.log eps0),
        (Real.exp ((x - 2 * w) / 2) : ℂ) * (χ.val z * (sigmaReal z : ℂ) *
          (Real.exp (-Real.pi * cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w))
            (z.a : ℝ) (z.b : ℝ) (z.c : ℝ)) : ℂ)) := by
  have hL : 0 < Real.log eps0 := log_eps0_pos
  set tmin : ℝ := min (Real.exp (x - 2 * Real.log eps0)) (Real.exp x)
  have htmin : 0 < tmin := lt_min (Real.exp_pos _) (Real.exp_pos _)
  have hcongr : (∫ w in Set.Ioc 0 (Real.log eps0), rayThetaOdd χ x w) =
      ∫ w in Set.Ioc 0 (Real.log eps0), ∑' z : CubicInt,
        (Real.exp ((x - 2 * w) / 2) : ℂ) * (χ.val z * (sigmaReal z : ℂ) *
          (Real.exp (-Real.pi * cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w))
            (z.a : ℝ) (z.b : ℝ) (z.c : ℝ)) : ℂ)) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun w _ => ?_
    unfold rayThetaOdd; exact tsum_mul_left.symm
  rw [hcongr]
  refine MeasureTheory.integral_tsum (fun z => ?_) ?_
  · exact Continuous.aestronglyMeasurable (by unfold cubicHeckeQuad; fun_prop)
  · have hle_sum : (∑' z : CubicInt, ∫⁻ w in Set.Ioc 0 (Real.log eps0),
        ‖(Real.exp ((x - 2 * w) / 2) : ℂ) * (χ.val z * (sigmaReal z : ℂ) *
          (Real.exp (-Real.pi * cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w))
            (z.a : ℝ) (z.b : ℝ) (z.c : ℝ)) : ℂ))‖ₑ) ≤
        ∑' z : CubicInt, ENNReal.ofReal (Real.log eps0 * (1 / Real.sqrt Real.pi) *
          Real.exp (-(Real.pi * tmin / 2) * ((z.a : ℝ) ^ 2 + (z.b : ℝ) ^ 2 + (z.c : ℝ) ^ 2))) := by
      refine tsum_le_tsum fun z => ?_
      have hle_ae : ∀ᵐ w ∂(volume.restrict (Set.Ioc 0 (Real.log eps0))),
          ‖(Real.exp ((x - 2 * w) / 2) : ℂ) * (χ.val z * (sigmaReal z : ℂ) *
            (Real.exp (-Real.pi * cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w))
              (z.a : ℝ) (z.b : ℝ) (z.c : ℝ)) : ℂ))‖ₑ ≤
          ENNReal.ofReal ((1 / Real.sqrt Real.pi) *
            Real.exp (-(Real.pi * tmin / 2) * ((z.a : ℝ) ^ 2 + (z.b : ℝ) ^ 2 + (z.c : ℝ) ^ 2))) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with w hw
        rw [← ofReal_norm]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
        have hchi : ‖χ.val z‖ ≤ 1 := by
          by_cases hcop : Nat.Coprime z.norm.natAbs M
          · rw [χ.norm_eq_one_of_coprime z hcop]
          · rw [χ.eq_zero_of_not_coprime z hcop, norm_zero]; norm_num
        set y : ℝ := Real.exp ((x - 2 * w) / 2) * sigmaReal z
        have hy_sq : y ^ 2 = Real.exp (x - 2 * w) * sigmaReal z ^ 2 := by
          dsimp only [y]; rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
        have habs := abs_mul_exp_neg_sq_le Real.pi_pos y
        have hQ_ge_y2 : y ^ 2 ≤ cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w))
            (z.a : ℝ) (z.b : ℝ) (z.c : ℝ) := by
          rw [hy_sq]; unfold cubicHeckeQuad
          rw [sigma0R_eq_sigma0, sigma1NormSqR_eq_sigma1NormSq]
          nlinarith [Real.exp_pos (x + w), sigma1NormSq_nonneg z]
        have hq_diag : tmin * ((z.a : ℝ) ^ 2 + (z.b : ℝ) ^ 2 + (z.c : ℝ) ^ 2) ≤
            cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w)) (z.a : ℝ) (z.b : ℝ) (z.c : ℝ) := by
          have h1 : tmin ≤ Real.exp (x - 2 * w) :=
            le_trans (min_le_left _ _) (Real.exp_le_exp.mpr (by linarith [hw.2]))
          have h2 : tmin ≤ Real.exp (x + w) :=
            le_trans (min_le_right _ _) (Real.exp_le_exp.mpr (by linarith [hw.1]))
          have hq3 := cubicHeckeQuad_diag_ge htmin h1 h2 (z.a : ℝ) (z.b : ℝ) (z.c : ℝ)
          have hS_nn : 0 ≤ (z.a : ℝ) ^ 2 + (z.b : ℝ) ^ 2 + (z.c : ℝ) ^ 2 := by positivity
          nlinarith [hq3, htmin, hS_nn]
        have hQ_split : Real.exp (-Real.pi * cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w))
              (z.a : ℝ) (z.b : ℝ) (z.c : ℝ)) =
            Real.exp (-Real.pi * y ^ 2) *
            Real.exp (-Real.pi * (cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w))
              (z.a : ℝ) (z.b : ℝ) (z.c : ℝ) - y ^ 2)) := by
          rw [← Real.exp_add]; congr 1; ring
        calc Real.exp ((x - 2 * w) / 2) * (‖χ.val z‖ * |sigmaReal z| *
                Real.exp (-Real.pi * cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w))
                  (z.a : ℝ) (z.b : ℝ) (z.c : ℝ)))
            ≤ Real.exp ((x - 2 * w) / 2) * (1 * |sigmaReal z| *
                Real.exp (-Real.pi * cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w))
                  (z.a : ℝ) (z.b : ℝ) (z.c : ℝ))) := by gcongr
          _ = (|y| * Real.exp (-Real.pi * y ^ 2)) *
                Real.exp (-Real.pi * (cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w))
                  (z.a : ℝ) (z.b : ℝ) (z.c : ℝ) - y ^ 2)) := by
              rw [one_mul, hQ_split, show |y| = Real.exp ((x - 2 * w) / 2) * |sigmaReal z| by
                dsimp only [y]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]]; ring
          _ ≤ ((1 / Real.sqrt Real.pi) * Real.exp (-(Real.pi / 2) * y ^ 2)) *
                Real.exp (-Real.pi * (cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w))
                  (z.a : ℝ) (z.b : ℝ) (z.c : ℝ) - y ^ 2)) :=
              mul_le_mul_of_nonneg_right habs (Real.exp_pos _).le
          _ = (1 / Real.sqrt Real.pi) * Real.exp (-(Real.pi / 2) *
                cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w)) (z.a : ℝ) (z.b : ℝ) (z.c : ℝ) -
                (Real.pi / 2) * (cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w))
                  (z.a : ℝ) (z.b : ℝ) (z.c : ℝ) - y ^ 2)) := by
              rw [mul_assoc, ← Real.exp_add]; congr 2; ring
          _ ≤ (1 / Real.sqrt Real.pi) * Real.exp (-(Real.pi * tmin / 2) *
                ((z.a : ℝ) ^ 2 + (z.b : ℝ) ^ 2 + (z.c : ℝ) ^ 2)) := by
              gcongr; nlinarith [Real.pi_pos, hQ_ge_y2, hq_diag]
      calc ∫⁻ w in Set.Ioc 0 (Real.log eps0), _
          ≤ ∫⁻ _w in Set.Ioc 0 (Real.log eps0),
              ENNReal.ofReal ((1 / Real.sqrt Real.pi) *
                Real.exp (-(Real.pi * tmin / 2) * ((z.a : ℝ) ^ 2 + (z.b : ℝ) ^ 2 + (z.c : ℝ) ^ 2))) :=
            lintegral_mono_ae hle_ae
        _ = ENNReal.ofReal ((1 / Real.sqrt Real.pi) *
              Real.exp (-(Real.pi * tmin / 2) * ((z.a : ℝ) ^ 2 + (z.b : ℝ) ^ 2 + (z.c : ℝ) ^ 2))) *
              volume (Set.Ioc 0 (Real.log eps0)) := setLIntegral_const _ _
        _ = ENNReal.ofReal (Real.log eps0 * (1 / Real.sqrt Real.pi) *
              Real.exp (-(Real.pi * tmin / 2) * ((z.a : ℝ) ^ 2 + (z.b : ℝ) ^ 2 + (z.c : ℝ) ^ 2))) := by
            rw [Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul (by positivity), mul_comm, mul_assoc]
    refine ne_of_lt (lt_of_le_of_lt hle_sum ?_)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
      ((summable_rexp_cubicInt_sq (by positivity : (0 : ℝ) < Real.pi * tmin / 2)).mul_left
        (Real.log eps0 * (1 / Real.sqrt Real.pi)))]
    exact ENNReal.ofReal_lt_top

private lemma rayThetaOdd_fold_w {M : ℕ} (χ : RayChar M)
    (hfu : χ.val CubicInt.fundUnit = 1) (hneg : χ.val (-1) = -1) (x : ℝ) :
    (∫ w in Set.Ioc 0 (Real.log eps0), rayThetaOdd χ x w) =
    ∑' z0 : {z : CubicInt // inFundDomain z},
      (2 : ℂ) * χ.val z0.1 * (sigmaReal z0.1 : ℂ) *
        ∫ w : ℝ, (Real.exp ((x - 2 * w) / 2) : ℂ) *
          (Real.exp (-Real.pi * cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w))
            (z0.1.a : ℝ) (z0.1.b : ℝ) (z0.1.c : ℝ)) : ℂ) := by
  have hL : 0 < Real.log eps0 := log_eps0_pos
  set tmin : ℝ := min (Real.exp (x - 2 * Real.log eps0)) (Real.exp x)
  have htmin : 0 < tmin := lt_min (Real.exp_pos _) (Real.exp_pos _)
  rw [rayThetaOdd_swap_w χ x]
  let Ψ : (Bool × ℤ × {z0 : CubicInt // inFundDomain z0}) → CubicInt :=
    fun t => (if t.1 then (1 : CubicInt) else -1) * fundUnitZPow t.2.1 * t.2.2.1
  have hΨ_ne0 : ∀ t, Ψ t ≠ 0 := fun t => by
    dsimp only [Ψ]
    apply mul_ne_zero (mul_ne_zero _ (isUnit_fundUnitZPow t.2.1).ne_zero) (ne_zero_of_inFundDomain t.2.2.2)
    cases t.1 <;> decide
  have hΨ_inj : Function.Injective Ψ := fun t1 t2 h =>
    (cubicInt_unit_orbit_bij (Ψ t1) (hΨ_ne0 t1)).unique rfl h.symm
  let Fz : CubicInt → ℂ := fun z => ∫ w in Set.Ioc 0 (Real.log eps0),
    (Real.exp ((x - 2 * w) / 2) : ℂ) * (χ.val z * (sigmaReal z : ℂ) *
      (Real.exp (-Real.pi * cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w))
        (z.a : ℝ) (z.b : ℝ) (z.c : ℝ)) : ℂ))
  let Gt : (Bool × ℤ × {z0 : CubicInt // inFundDomain z0}) → ℂ := fun t =>
    χ.val t.2.2.1 * (sigmaReal t.2.2.1 : ℂ) * ∫ w in Set.Ioc 0 (Real.log eps0),
      (Real.exp ((x - 2 * (w - (t.2.1 : ℝ) * Real.log eps0)) / 2) : ℂ) *
        (Real.exp (-Real.pi * cubicHeckeQuad (Real.exp (x - 2 * (w - (t.2.1 : ℝ) * Real.log eps0)))
          (Real.exp (x + (w - (t.2.1 : ℝ) * Real.log eps0)))
          (t.2.2.1.a : ℝ) (t.2.2.1.b : ℝ) (t.2.2.1.c : ℝ)) : ℂ)
  have hFz_Ψ : ∀ t, Fz (Ψ t) = Gt t := fun t => by
    dsimp only [Fz, Gt]
    have hchi_sig : χ.val (Ψ t) * (sigmaReal (Ψ t) : ℂ) =
        χ.val t.2.2.1 * (sigmaReal t.2.2.1 : ℂ) * (eps0 ^ t.2.1 : ℝ) := by
      dsimp only [Ψ]
      rw [χ.map_mul, χ.map_mul, rayChar_fundUnitZPow_eq_one hfu, map_mul, map_mul, sigma0_fundUnitZPow]
      have hpm : χ.val (if t.1 then (1 : CubicInt) else -1) *
          (sigmaReal (if t.1 then (1 : CubicInt) else -1) : ℂ) = 1 := by
        cases t.1
        · simp [hneg]
        · simp [χ.map_one]
      rw [Complex.ofReal_mul, Complex.ofReal_mul]
      linear_combination (χ.val t.2.2.1 * (sigmaReal t.2.2.1 : ℂ) * ((eps0 ^ t.2.1 : ℝ) : ℂ)) * hpm
    have hexp_shift : ∀ w : ℝ,
        Real.exp ((x - 2 * w) / 2) * eps0 ^ t.2.1 =
          Real.exp ((x - 2 * (w - (t.2.1 : ℝ) * Real.log eps0)) / 2) := fun w => by
      have hzp : eps0 ^ t.2.1 = Real.exp ((t.2.1 : ℝ) * Real.log eps0) := by
        rw [mul_comm, ← Real.rpow_def_of_pos eps0_pos, Real.rpow_intCast]
      rw [hzp, ← Real.exp_add]; congr 1; ring
    have h1 : (∫ w in Set.Ioc 0 (Real.log eps0),
        (Real.exp ((x - 2 * w) / 2) : ℂ) * (χ.val (Ψ t) * (sigmaReal (Ψ t) : ℂ) *
          (Real.exp (-Real.pi * cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w))
            ((Ψ t).a : ℝ) ((Ψ t).b : ℝ) ((Ψ t).c : ℝ)) : ℂ))) =
        ∫ w in Set.Ioc 0 (Real.log eps0),
          (χ.val t.2.2.1 * (sigmaReal t.2.2.1 : ℂ)) *
            ((Real.exp ((x - 2 * (w - (t.2.1 : ℝ) * Real.log eps0)) / 2) : ℂ) *
              (Real.exp (-Real.pi * cubicHeckeQuad (Real.exp (x - 2 * (w - (t.2.1 : ℝ) * Real.log eps0)))
                (Real.exp (x + (w - (t.2.1 : ℝ) * Real.log eps0)))
                (t.2.2.1.a : ℝ) (t.2.2.1.b : ℝ) (t.2.2.1.c : ℝ)) : ℂ)) := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun w _ => ?_
      rw [hchi_sig, cubicHeckeQuad_mul_unit t.1 t.2.1 t.2.2.1 x w, ← hexp_shift w, Complex.ofReal_mul]
      ring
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
      intro h0; apply hz; rw [← ht, hFz_Ψ t]; exact h0
    · intro ⟨t, _⟩; exact hFz_Ψ t
  change (∑' z : CubicInt, Fz z) = _
  rw [htsum_bij]
  have hsum_t : Summable Gt := by
    rw [← summable_norm_iff]
    have hbase : Summable (fun t : Bool × ℤ × {z0 : CubicInt // inFundDomain z0} =>
        Real.log eps0 * (1 / Real.sqrt Real.pi) *
          Real.exp (-(Real.pi * tmin / 2) * (((Ψ t).a : ℝ) ^ 2 + ((Ψ t).b : ℝ) ^ 2 + ((Ψ t).c : ℝ) ^ 2))) :=
      (((summable_rexp_cubicInt_sq (by positivity : (0 : ℝ) < Real.pi * tmin / 2)).mul_left
        (Real.log eps0 * (1 / Real.sqrt Real.pi))).comp_injective hΨ_inj).congr fun _ => rfl
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun t => ?_) hbase
    rw [← hFz_Ψ t]
    dsimp only [Fz]
    refine (MeasureTheory.norm_integral_le_of_norm_le_const (μ := volume.restrict (Set.Ioc 0 (Real.log eps0)))
      (C := (1 / Real.sqrt Real.pi) *
        Real.exp (-(Real.pi * tmin / 2) * (((Ψ t).a : ℝ) ^ 2 + ((Ψ t).b : ℝ) ^ 2 + ((Ψ t).c : ℝ) ^ 2)))
      (ae_restrict_of_forall_mem measurableSet_Ioc fun w hw => by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
        have hchi : ‖χ.val (Ψ t)‖ ≤ 1 := by
          by_cases hcop : Nat.Coprime (Ψ t).norm.natAbs M
          · rw [χ.norm_eq_one_of_coprime _ hcop]
          · rw [χ.eq_zero_of_not_coprime _ hcop, norm_zero]; norm_num
        set y : ℝ := Real.exp ((x - 2 * w) / 2) * sigmaReal (Ψ t)
        have hy_sq : y ^ 2 = Real.exp (x - 2 * w) * sigmaReal (Ψ t) ^ 2 := by
          dsimp only [y]; rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
        have habs := abs_mul_exp_neg_sq_le Real.pi_pos y
        have hQ_ge_y2 : y ^ 2 ≤ cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w))
            ((Ψ t).a : ℝ) ((Ψ t).b : ℝ) ((Ψ t).c : ℝ) := by
          rw [hy_sq]; unfold cubicHeckeQuad
          rw [sigma0R_eq_sigma0, sigma1NormSqR_eq_sigma1NormSq]
          nlinarith [Real.exp_pos (x + w), sigma1NormSq_nonneg (Ψ t)]
        have hq_diag : tmin * (((Ψ t).a : ℝ) ^ 2 + ((Ψ t).b : ℝ) ^ 2 + ((Ψ t).c : ℝ) ^ 2) ≤
            cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w)) ((Ψ t).a : ℝ) ((Ψ t).b : ℝ) ((Ψ t).c : ℝ) := by
          have h1 : tmin ≤ Real.exp (x - 2 * w) :=
            le_trans (min_le_left _ _) (Real.exp_le_exp.mpr (by linarith [hw.2]))
          have h2 : tmin ≤ Real.exp (x + w) :=
            le_trans (min_le_right _ _) (Real.exp_le_exp.mpr (by linarith [hw.1]))
          have hq3 := cubicHeckeQuad_diag_ge htmin h1 h2 ((Ψ t).a : ℝ) ((Ψ t).b : ℝ) ((Ψ t).c : ℝ)
          have hS_nn : 0 ≤ ((Ψ t).a : ℝ) ^ 2 + ((Ψ t).b : ℝ) ^ 2 + ((Ψ t).c : ℝ) ^ 2 := by positivity
          nlinarith [hq3, htmin, hS_nn]
        have hQ_split : Real.exp (-Real.pi * cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w))
              ((Ψ t).a : ℝ) ((Ψ t).b : ℝ) ((Ψ t).c : ℝ)) =
            Real.exp (-Real.pi * y ^ 2) *
            Real.exp (-Real.pi * (cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w))
              ((Ψ t).a : ℝ) ((Ψ t).b : ℝ) ((Ψ t).c : ℝ) - y ^ 2)) := by
          rw [← Real.exp_add]; congr 1; ring
        calc Real.exp ((x - 2 * w) / 2) * (‖χ.val (Ψ t)‖ * |sigmaReal (Ψ t)| *
                Real.exp (-Real.pi * cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w))
                  ((Ψ t).a : ℝ) ((Ψ t).b : ℝ) ((Ψ t).c : ℝ)))
            ≤ Real.exp ((x - 2 * w) / 2) * (1 * |sigmaReal (Ψ t)| *
                Real.exp (-Real.pi * cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w))
                  ((Ψ t).a : ℝ) ((Ψ t).b : ℝ) ((Ψ t).c : ℝ))) := by gcongr
          _ = (|y| * Real.exp (-Real.pi * y ^ 2)) *
                Real.exp (-Real.pi * (cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w))
                  ((Ψ t).a : ℝ) ((Ψ t).b : ℝ) ((Ψ t).c : ℝ) - y ^ 2)) := by
              rw [one_mul, hQ_split, show |y| = Real.exp ((x - 2 * w) / 2) * |sigmaReal (Ψ t)| by
                dsimp only [y]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]]; ring
          _ ≤ ((1 / Real.sqrt Real.pi) * Real.exp (-(Real.pi / 2) * y ^ 2)) *
                Real.exp (-Real.pi * (cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w))
                  ((Ψ t).a : ℝ) ((Ψ t).b : ℝ) ((Ψ t).c : ℝ) - y ^ 2)) :=
              mul_le_mul_of_nonneg_right habs (Real.exp_pos _).le
          _ = (1 / Real.sqrt Real.pi) * Real.exp (-(Real.pi / 2) *
                cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w)) ((Ψ t).a : ℝ) ((Ψ t).b : ℝ) ((Ψ t).c : ℝ) -
                (Real.pi / 2) * (cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w))
                  ((Ψ t).a : ℝ) ((Ψ t).b : ℝ) ((Ψ t).c : ℝ) - y ^ 2)) := by
              rw [mul_assoc, ← Real.exp_add]; congr 2; ring
          _ ≤ (1 / Real.sqrt Real.pi) * Real.exp (-(Real.pi * tmin / 2) *
                (((Ψ t).a : ℝ) ^ 2 + ((Ψ t).b : ℝ) ^ 2 + ((Ψ t).c : ℝ) ^ 2)) := by
              gcongr; nlinarith [Real.pi_pos, hQ_ge_y2, hq_diag])).trans_eq ?_
    rw [Measure.real_def, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hL.le]
    ring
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
  rw [tsum_mul_left, ← mul_assoc, ← mul_assoc]
  congr 1
  have hneg_equiv : (∑' n : ℤ, ∫ w in Set.Ioc 0 (Real.log eps0),
      (Real.exp ((x - 2 * (w - (n : ℝ) * Real.log eps0)) / 2) : ℂ) *
        (Real.exp (-Real.pi * cubicHeckeQuad (Real.exp (x - 2 * (w - (n : ℝ) * Real.log eps0)))
          (Real.exp (x + (w - (n : ℝ) * Real.log eps0)))
          (z0.1.a : ℝ) (z0.1.b : ℝ) (z0.1.c : ℝ)) : ℂ)) =
      ∑' n : ℤ, ∫ w in Set.Ioc 0 (Real.log eps0),
        (Real.exp ((x - 2 * (w + (n : ℝ) * Real.log eps0)) / 2) : ℂ) *
          (Real.exp (-Real.pi * cubicHeckeQuad (Real.exp (x - 2 * (w + (n : ℝ) * Real.log eps0)))
            (Real.exp (x + (w + (n : ℝ) * Real.log eps0)))
            (z0.1.a : ℝ) (z0.1.b : ℝ) (z0.1.c : ℝ)) : ℂ) := by
    rw [← Equiv.tsum_eq (Equiv.neg ℤ)]
    refine tsum_congr fun n => ?_
    simp only [Equiv.neg_apply, Int.cast_neg, neg_mul, sub_neg_eq_add]
  rw [hneg_equiv, ← tsum_int_integral_Ioc_eq_integral hL (integrable_cubicHeckeQuad_odd_w x z0)]

/-- Odd `rayGrossenchar` agrees with `χ.val` on `inFundDomain` even when `χ(-1) = -1`
    (because `sigmaReal z > 0` on `inFundDomain`). -/
lemma rayGrossenchar_zero_zero_eq_val_inFundDomain {M : ℕ} {χ : RayChar M}
    (hfu : χ.val CubicInt.fundUnit = 1) {z : CubicInt} (hz : inFundDomain z) :
    rayGrossenchar χ 0 0 z = χ.val z := by
  have hth : thetaOf χ = 0 := by
    unfold thetaOf; rw [hfu, Complex.arg_one]; simp
  unfold rayGrossenchar grossencharReal
  have hs0 : 0 < sigmaReal z := hz.1
  have hne : z ≠ 0 := ne_zero_of_inFundDomain hz
  simp only [hth, hne, ↓reduceIte, hs0, Int.cast_zero, zero_add, zero_mul, sub_zero, zero_div,
    Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  cases deltaOf χ <;> simp

/-- Mellin integral of `rayThetaOdd χ` on `Re(s) > 1` equals the odd Gamma-completed `rayHeckeL χ 0 0 s`. -/
theorem rayThetaOdd_mellin_eq_rayHeckeL {M : ℕ} (χ : RayChar M)
    (hfu : χ.val CubicInt.fundUnit = 1) (hneg : χ.val (-1) = -1)
    {s : ℂ} (hs : 1 < s.re) :
    ∫ x : ℝ, (∫ w in Set.Ioc 0 (Real.log eps0), rayThetaOdd χ x w) * Complex.exp ((3 * s / 2) * (x : ℂ)) =
      (2 / 3 : ℂ) * (2 : ℂ) ^ (-s) * (Real.pi : ℂ) ^ (-(3 * s + 1) / 2) *
        Complex.Gamma (s / 2 + 1 / 2) * Complex.Gamma s * rayHeckeL χ 0 0 s := by
  have hs0 : 0 < s.re := by linarith
  simp_rw [rayThetaOdd_fold_w χ hfu hneg]
  have heval_z0 : ∀ (z0 : {z : CubicInt // inFundDomain z}) (w_s : ℂ), 0 < w_s.re →
      (sigmaReal z0.1 : ℂ) *
        (∫ x : ℝ, (∫ w : ℝ, (Real.exp ((x - 2 * w) / 2) : ℂ) *
          (Real.exp (-Real.pi * cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w))
            (z0.1.a : ℝ) (z0.1.b : ℝ) (z0.1.c : ℝ)) : ℂ)) * Complex.exp ((3 * w_s / 2) * (x : ℂ))) =
        ((1 / 3 : ℝ) : ℂ) * (2 : ℂ) ^ (-w_s) * (Real.pi : ℂ) ^ (-(3 * w_s + 1) / 2) *
          Complex.Gamma (w_s / 2 + 1 / 2) * Complex.Gamma w_s * ((z0.1.norm.natAbs : ℕ) : ℂ) ^ (-w_s) := by
    intro z0 w_s hw_s
    have ha : 0 < Real.pi * sigmaReal z0.1 ^ 2 := mul_pos Real.pi_pos (sq_pos_of_pos z0.2.1)
    have hb : 0 < 2 * Real.pi * sigma1NormSq z0.1 :=
      mul_pos (by positivity) (sigma1NormSq_pos_of_ne_zero (ne_zero_of_inFundDomain z0.2))
    have hfold := integral_unitFold_cubic ha hb (by norm_num : (0 : ℝ) ≤ 1 / 2) hw_s
    have hcongr : (∫ x : ℝ, (∫ w : ℝ, (Real.exp ((x - 2 * w) / 2) : ℂ) *
          (Real.exp (-Real.pi * cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w))
            (z0.1.a : ℝ) (z0.1.b : ℝ) (z0.1.c : ℝ)) : ℂ)) * Complex.exp ((3 * w_s / 2) * (x : ℂ))) =
        ∫ x : ℝ, (∫ w : ℝ,
          (Real.exp (-(Real.pi * sigmaReal z0.1 ^ 2 * Real.exp (x - 2 * w) +
            2 * Real.pi * sigma1NormSq z0.1 * Real.exp (x + w))) : ℂ) *
          Complex.exp (((1 / 2 : ℝ) : ℂ) * ((x - 2 * w : ℝ) : ℂ))) *
          Complex.exp ((3 * w_s / 2) * (x : ℂ)) := by
      refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun x => ?_)
      refine congrArg (· * Complex.exp ((3 * w_s / 2) * (x : ℂ))) ?_
      refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun w => ?_)
      dsimp only
      rw [mul_comm]
      refine congrArg₂ (· * ·) ?_ ?_
      · refine congrArg (fun r : ℝ => (Real.exp r : ℂ)) ?_
        unfold cubicHeckeQuad; rw [sigma0R_eq_sigma0, sigma1NormSqR_eq_sigma1NormSq]; ring
      · rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    rw [hcongr, hfold]
    calc (sigmaReal z0.1 : ℂ) * (((1 / 3 : ℝ) : ℂ) * ((Real.pi * sigmaReal z0.1 ^ 2 : ℝ) : ℂ) ^ (-(w_s / 2 + ((1 / 2 : ℝ) : ℂ))) *
          ((2 * Real.pi * sigma1NormSq z0.1 : ℝ) : ℂ) ^ (-w_s) *
          Complex.Gamma (w_s / 2 + ((1 / 2 : ℝ) : ℂ)) * Complex.Gamma w_s)
        = ((1 / 3 : ℝ) : ℂ) * ((sigmaReal z0.1 : ℂ) * ((Real.pi * sigmaReal z0.1 ^ 2 : ℝ) : ℂ) ^ (-(w_s / 2 + 1 / 2)) *
            ((2 * Real.pi * sigma1NormSq z0.1 : ℝ) : ℂ) ^ (-w_s)) *
          Complex.Gamma (w_s / 2 + 1 / 2) * Complex.Gamma w_s := by push_cast; ring
      _ = _ := by rw [cubic_cpow_norm_identity_odd z0.2 w_s]; push_cast; ring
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
            rw [rayGrossenchar_zero_zero_eq_val_inFundDomain (by unfold RayChar.trivial; simp) hdom]
            unfold RayChar.trivial; simp
          rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [hcoeff, norm_mul, Complex.norm_natCast, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
            Complex.neg_re]
    let eSig : {z : CubicInt // inFundDomain z} → (n : ℕ) × {z : CubicInt // z ∈ idealNormFinset n} :=
      fun z0 => ⟨z0.1.norm.natAbs, ⟨z0.1, by
        unfold idealNormFinset; rw [Finset.mem_filter]
        refine ⟨mem_fundDomainFinset.mpr ⟨z0.2, ?_⟩, rfl⟩
        have hpos := norm_pos_of_inFundDomain z0.2
        have h1z : (z0.1.norm.natAbs : ℤ) = z0.1.norm := Int.natAbs_of_nonneg hpos.le
        have hnat : (z0.1.norm.natAbs : ℝ) = (z0.1.norm : ℝ) := by rw [← Int.cast_natCast, h1z]
        rw [hnat]⟩⟩
    have heSig_inj : Function.Injective eSig := fun z1 z2 h =>
      Subtype.ext (congrArg (fun p : (n : ℕ) × {z : CubicInt // z ∈ idealNormFinset n} => p.2.1) h)
    have hsig_sum : Summable (fun p : (n : ℕ) × {z : CubicInt // z ∈ idealNormFinset n} =>
        (p.1 : ℝ) ^ (-s.re)) := by
      refine (summable_sigma_of_nonneg (fun p => Real.rpow_nonneg (Nat.cast_nonneg _) _)).mpr ⟨?_, ?_⟩
      · intro n; exact (hasSum_fintype _).summable
      · refine hbase_real.congr fun n => ?_
        simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]; rfl
    exact (hsig_sum.comp_injective heSig_inj).congr fun _ => rfl
  have hpull : ∀ x : ℝ,
      (∑' z0 : {z : CubicInt // inFundDomain z},
        (2 : ℂ) * χ.val z0.1 * (sigmaReal z0.1 : ℂ) *
          ∫ w : ℝ, (Real.exp ((x - 2 * w) / 2) : ℂ) *
            (Real.exp (-Real.pi * cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w))
              (z0.1.a : ℝ) (z0.1.b : ℝ) (z0.1.c : ℝ)) : ℂ)) * Complex.exp ((3 * s / 2) * (x : ℂ)) =
      ∑' z0 : {z : CubicInt // inFundDomain z},
        (2 : ℂ) * χ.val z0.1 * (sigmaReal z0.1 : ℂ) *
          ((∫ w : ℝ, (Real.exp ((x - 2 * w) / 2) : ℂ) *
            (Real.exp (-Real.pi * cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w))
              (z0.1.a : ℝ) (z0.1.b : ℝ) (z0.1.c : ℝ)) : ℂ)) * Complex.exp ((3 * s / 2) * (x : ℂ))) := fun x => by
    rw [← tsum_mul_right]; refine tsum_congr fun z0 => by ring
  simp_rw [hpull]
  have hswap_x : (∫ x : ℝ, ∑' z0 : {z : CubicInt // inFundDomain z},
        (2 : ℂ) * χ.val z0.1 * (sigmaReal z0.1 : ℂ) *
          ((∫ w : ℝ, (Real.exp ((x - 2 * w) / 2) : ℂ) *
            (Real.exp (-Real.pi * cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w))
              (z0.1.a : ℝ) (z0.1.b : ℝ) (z0.1.c : ℝ)) : ℂ)) * Complex.exp ((3 * s / 2) * (x : ℂ)))) =
      ∑' z0 : {z : CubicInt // inFundDomain z},
        (2 : ℂ) * χ.val z0.1 * (sigmaReal z0.1 : ℂ) *
          ∫ x : ℝ, (∫ w : ℝ, (Real.exp ((x - 2 * w) / 2) : ℂ) *
            (Real.exp (-Real.pi * cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w))
              (z0.1.a : ℝ) (z0.1.b : ℝ) (z0.1.c : ℝ)) : ℂ)) * Complex.exp ((3 * s / 2) * (x : ℂ)) := by
    have h1 := MeasureTheory.integral_tsum (μ := volume)
      (f := fun (z0 : {z : CubicInt // inFundDomain z}) (x : ℝ) =>
        (2 : ℂ) * χ.val z0.1 * (sigmaReal z0.1 : ℂ) *
          ((∫ w : ℝ, (Real.exp ((x - 2 * w) / 2) : ℂ) *
            (Real.exp (-Real.pi * cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w))
              (z0.1.a : ℝ) (z0.1.b : ℝ) (z0.1.c : ℝ)) : ℂ)) * Complex.exp ((3 * s / 2) * (x : ℂ))))
      (fun z0 => by
        refine Measurable.aestronglyMeasurable ?_
        refine measurable_const.mul (Measurable.mul ?_ (by fun_prop))
        exact MeasureTheory.StronglyMeasurable.measurable
          (StronglyMeasurable.integral_prod_right
            (Continuous.stronglyMeasurable (by unfold cubicHeckeQuad; fun_prop))))
      ?_
    · rw [h1]; refine tsum_congr fun z0 => MeasureTheory.integral_const_mul _ _
    · set Cγ : ℝ := 2 * (1 / 3 : ℝ) * (2 : ℝ) ^ (-s.re) * Real.pi ^ (-(3 * s.re + 1) / 2) *
          Real.Gamma (s.re / 2 + 1 / 2) * Real.Gamma s.re
      have hCγ_nn : 0 ≤ Cγ := by
        have hG1 : 0 < Real.Gamma (s.re / 2 + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
        have hG2 : 0 < Real.Gamma s.re := Real.Gamma_pos_of_pos hs0
        positivity
      have hle_sum : (∑' z0 : {z : CubicInt // inFundDomain z}, ∫⁻ x : ℝ,
          ‖(2 : ℂ) * χ.val z0.1 * (sigmaReal z0.1 : ℂ) *
            ((∫ w : ℝ, (Real.exp ((x - 2 * w) / 2) : ℂ) *
              (Real.exp (-Real.pi * cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w))
                (z0.1.a : ℝ) (z0.1.b : ℝ) (z0.1.c : ℝ)) : ℂ)) * Complex.exp ((3 * s / 2) * (x : ℂ)))‖ₑ) ≤
          ∑' z0 : {z : CubicInt // inFundDomain z}, ENNReal.ofReal (Cγ * ((z0.1.norm.natAbs : ℕ) : ℝ) ^ (-s.re)) := by
        refine tsum_le_tsum fun z0 => ?_
        have hchi : ‖χ.val z0.1‖ ≤ 1 := by
          by_cases hcop : Nat.Coprime z0.1.norm.natAbs M
          · rw [χ.norm_eq_one_of_coprime _ hcop]
          · rw [χ.eq_zero_of_not_coprime _ hcop, norm_zero]; norm_num
        have hre_eval := heval_z0 z0 (s.re : ℂ) (by simpa using hs0)
        have hnonneg_x : ∀ x : ℝ, 0 ≤ sigmaReal z0.1 *
            ((∫ w : ℝ, Real.exp ((x - 2 * w) / 2) * Real.exp (-Real.pi * cubicHeckeQuad (Real.exp (x - 2 * w))
              (Real.exp (x + w)) (z0.1.a : ℝ) (z0.1.b : ℝ) (z0.1.c : ℝ))) * Real.exp ((3 * s.re / 2) * x)) :=
          fun x => mul_nonneg z0.2.1.le (mul_nonneg (MeasureTheory.integral_nonneg fun _ => by positivity) (Real.exp_pos _).le)
        have hnorm_le : ∀ x : ℝ,
            ‖(2 : ℂ) * χ.val z0.1 * (sigmaReal z0.1 : ℂ) *
              ((∫ w : ℝ, (Real.exp ((x - 2 * w) / 2) : ℂ) *
                (Real.exp (-Real.pi * cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w))
                  (z0.1.a : ℝ) (z0.1.b : ℝ) (z0.1.c : ℝ)) : ℂ)) * Complex.exp ((3 * s / 2) * (x : ℂ)))‖ ≤
            2 * (sigmaReal z0.1 * ((∫ w : ℝ, Real.exp ((x - 2 * w) / 2) *
              Real.exp (-Real.pi * cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w))
                (z0.1.a : ℝ) (z0.1.b : ℝ) (z0.1.c : ℝ))) * Real.exp ((3 * s.re / 2) * x))) := by
          intro x
          rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
              Real.norm_eq_abs, abs_of_pos z0.2.1, Complex.norm_exp]
          have hre_exp : ((3 * s / 2) * (x : ℂ)).re = (3 * s.re / 2) * x := by simp [Complex.mul_re]
          have hnorm_w : ‖∫ w : ℝ, (Real.exp ((x - 2 * w) / 2) : ℂ) *
              (Real.exp (-Real.pi * cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w))
                (z0.1.a : ℝ) (z0.1.b : ℝ) (z0.1.c : ℝ)) : ℂ)‖ ≤
              ∫ w : ℝ, Real.exp ((x - 2 * w) / 2) *
                Real.exp (-Real.pi * cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w))
                  (z0.1.a : ℝ) (z0.1.b : ℝ) (z0.1.c : ℝ)) := by
            refine (MeasureTheory.norm_integral_le_integral_norm _).trans_eq ?_
            refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun w => ?_)
            dsimp only
            rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
                abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
          rw [hre_exp]
          calc 2 * ‖χ.val z0.1‖ * sigmaReal z0.1 * (‖∫ w : ℝ, _‖ * Real.exp ((3 * s.re / 2) * x))
              ≤ 2 * 1 * sigmaReal z0.1 * ((∫ w : ℝ, _) * Real.exp ((3 * s.re / 2) * x)) :=
                mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hchi (by norm_num)) z0.2.1.le)
                  (mul_le_mul_of_nonneg_right hnorm_w (Real.exp_pos _).le)
                  (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) (by positivity [z0.2.1])
            _ = _ := by ring
        have hint_real_eq : (∫ x : ℝ, sigmaReal z0.1 * ((∫ w : ℝ, Real.exp ((x - 2 * w) / 2) *
            Real.exp (-Real.pi * cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w))
              (z0.1.a : ℝ) (z0.1.b : ℝ) (z0.1.c : ℝ))) * Real.exp ((3 * s.re / 2) * x))) =
            (1 / 3 : ℝ) * (2 : ℝ) ^ (-s.re) * Real.pi ^ (-(3 * s.re + 1) / 2) *
              Real.Gamma (s.re / 2 + 1 / 2) * Real.Gamma s.re * ((z0.1.norm.natAbs : ℕ) : ℝ) ^ (-s.re) := by
          rw [MeasureTheory.integral_const_mul]
          have hcast := congrArg Complex.re hre_eval
          have hlhs : ((sigmaReal z0.1 : ℂ) * (∫ x : ℝ, (∫ w : ℝ, (Real.exp ((x - 2 * w) / 2) : ℂ) *
              (Real.exp (-Real.pi * cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w))
                (z0.1.a : ℝ) (z0.1.b : ℝ) (z0.1.c : ℝ)) : ℂ)) *
              Complex.exp ((3 * (s.re : ℂ) / 2) * (x : ℂ)))).re =
              sigmaReal z0.1 * ∫ x : ℝ, (∫ w : ℝ, Real.exp ((x - 2 * w) / 2) *
                Real.exp (-Real.pi * cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w))
                  (z0.1.a : ℝ) (z0.1.b : ℝ) (z0.1.c : ℝ))) * Real.exp ((3 * s.re / 2) * x) := by
            have hfun : (fun x : ℝ => (∫ w : ℝ, (Real.exp ((x - 2 * w) / 2) : ℂ) *
                (Real.exp (-Real.pi * cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w))
                  (z0.1.a : ℝ) (z0.1.b : ℝ) (z0.1.c : ℝ)) : ℂ)) *
                Complex.exp ((3 * (s.re : ℂ) / 2) * (x : ℂ))) =
                (fun x : ℝ => (((∫ w : ℝ, Real.exp ((x - 2 * w) / 2) *
                  Real.exp (-Real.pi * cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w))
                    (z0.1.a : ℝ) (z0.1.b : ℝ) (z0.1.c : ℝ))) * Real.exp ((3 * s.re / 2) * x) : ℝ) : ℂ)) := by
              ext x
              have hw_ofReal : (∫ w : ℝ, (Real.exp ((x - 2 * w) / 2) : ℂ) *
                  (Real.exp (-Real.pi * cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w))
                    (z0.1.a : ℝ) (z0.1.b : ℝ) (z0.1.c : ℝ)) : ℂ)) =
                  ((∫ w : ℝ, Real.exp ((x - 2 * w) / 2) *
                    Real.exp (-Real.pi * cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w))
                      (z0.1.a : ℝ) (z0.1.b : ℝ) (z0.1.c : ℝ)) : ℝ) : ℂ) := by
                have hcast_w : (fun w : ℝ => (Real.exp ((x - 2 * w) / 2) : ℂ) *
                    (Real.exp (-Real.pi * cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w))
                      (z0.1.a : ℝ) (z0.1.b : ℝ) (z0.1.c : ℝ)) : ℂ)) =
                    (fun w : ℝ => ((Real.exp ((x - 2 * w) / 2) *
                      Real.exp (-Real.pi * cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w))
                        (z0.1.a : ℝ) (z0.1.b : ℝ) (z0.1.c : ℝ)) : ℝ) : ℂ)) := by
                  funext w; exact (Complex.ofReal_mul _ _).symm
                rw [hcast_w]; exact integral_ofReal (𝕜 := ℂ)
              rw [hw_ofReal, Complex.ofReal_mul, Complex.ofReal_exp]
              congr 2; push_cast; ring
            rw [hfun]
            have hx_ofReal : (∫ x : ℝ, (((∫ w : ℝ, Real.exp ((x - 2 * w) / 2) *
                Real.exp (-Real.pi * cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w))
                  (z0.1.a : ℝ) (z0.1.b : ℝ) (z0.1.c : ℝ))) * Real.exp ((3 * s.re / 2) * x) : ℝ) : ℂ)) =
                ((∫ x : ℝ, (∫ w : ℝ, Real.exp ((x - 2 * w) / 2) *
                  Real.exp (-Real.pi * cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w))
                    (z0.1.a : ℝ) (z0.1.b : ℝ) (z0.1.c : ℝ))) * Real.exp ((3 * s.re / 2) * x) : ℝ) : ℂ) :=
              integral_ofReal (𝕜 := ℂ)
            rw [hx_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
          have hrhs : (((1 / 3 : ℝ) : ℂ) * (2 : ℂ) ^ (-(s.re : ℂ)) * (Real.pi : ℂ) ^ (-(3 * (s.re : ℂ) + 1) / 2) *
              Complex.Gamma ((s.re : ℂ) / 2 + 1 / 2) * Complex.Gamma (s.re : ℂ) *
              ((z0.1.norm.natAbs : ℕ) : ℂ) ^ (-(s.re : ℂ))).re =
              (1 / 3 : ℝ) * (2 : ℝ) ^ (-s.re) * Real.pi ^ (-(3 * s.re + 1) / 2) *
                Real.Gamma (s.re / 2 + 1 / 2) * Real.Gamma s.re * ((z0.1.norm.natAbs : ℕ) : ℝ) ^ (-s.re) := by
            have h2 : (2 : ℂ) ^ (-(s.re : ℂ)) = (((2 : ℝ) ^ (-s.re) : ℝ) : ℂ) := by
              rw [← Complex.ofReal_ofNat, ← Complex.ofReal_neg, Complex.ofReal_cpow (by norm_num)]
            have hpi : (Real.pi : ℂ) ^ (-(3 * (s.re : ℂ) + 1) / 2) = ((Real.pi ^ (-(3 * s.re + 1) / 2) : ℝ) : ℂ) := by
              rw [show -(3 * (s.re : ℂ) + 1) / 2 = ((-(3 * s.re + 1) / 2 : ℝ) : ℂ) by push_cast; ring,
                  Complex.ofReal_cpow Real.pi_pos.le]
            have hG1 : Complex.Gamma ((s.re : ℂ) / 2 + 1 / 2) = (Real.Gamma (s.re / 2 + 1 / 2) : ℂ) := by
              rw [show (s.re : ℂ) / 2 + 1 / 2 = ((s.re / 2 + 1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.Gamma_ofReal]
            have hG2 : Complex.Gamma (s.re : ℂ) = (Real.Gamma s.re : ℂ) := Complex.Gamma_ofReal s.re
            have hn : ((z0.1.norm.natAbs : ℕ) : ℂ) ^ (-(s.re : ℂ)) =
                ((((z0.1.norm.natAbs : ℕ) : ℝ) ^ (-s.re) : ℝ) : ℂ) := by
              rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg, Complex.ofReal_cpow (Nat.cast_nonneg _)]
            rw [h2, hpi, hG1, hG2, hn]
            simp only [← Complex.ofReal_mul, Complex.ofReal_re]
          linarith
        have hint_real_integrable : Integrable (fun x : ℝ => sigmaReal z0.1 *
            ((∫ w : ℝ, Real.exp ((x - 2 * w) / 2) * Real.exp (-Real.pi * cubicHeckeQuad (Real.exp (x - 2 * w))
              (Real.exp (x + w)) (z0.1.a : ℝ) (z0.1.b : ℝ) (z0.1.c : ℝ))) * Real.exp ((3 * s.re / 2) * x))) volume := by
          have hpos_rhs : 0 < (1 / 3 : ℝ) * (2 : ℝ) ^ (-s.re) * Real.pi ^ (-(3 * s.re + 1) / 2) *
              Real.Gamma (s.re / 2 + 1 / 2) * Real.Gamma s.re * ((z0.1.norm.natAbs : ℕ) : ℝ) ^ (-s.re) := by
            have hG1 : 0 < Real.Gamma (s.re / 2 + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
            have hG2 : 0 < Real.Gamma s.re := Real.Gamma_pos_of_pos hs0
            have hn : 0 < ((z0.1.norm.natAbs : ℕ) : ℝ) := by
              exact_mod_cast Int.natAbs_pos.mpr (norm_pos_of_inFundDomain z0.2).ne'
            positivity
          have hne0 : (∫ x : ℝ, sigmaReal z0.1 * ((∫ w : ℝ, Real.exp ((x - 2 * w) / 2) *
              Real.exp (-Real.pi * cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w))
                (z0.1.a : ℝ) (z0.1.b : ℝ) (z0.1.c : ℝ))) * Real.exp ((3 * s.re / 2) * x))) ≠ 0 := by
            rw [hint_real_eq]; exact hpos_rhs.ne'
          by_contra hnot; exact hne0 (MeasureTheory.integral_undef hnot)
        calc ∫⁻ x : ℝ, ‖_‖ₑ
            ≤ ∫⁻ x : ℝ, ENNReal.ofReal (2 * (sigmaReal z0.1 * ((∫ w : ℝ, Real.exp ((x - 2 * w) / 2) *
                Real.exp (-Real.pi * cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w))
                  (z0.1.a : ℝ) (z0.1.b : ℝ) (z0.1.c : ℝ))) * Real.exp ((3 * s.re / 2) * x)))) :=
              lintegral_mono fun x => by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hnorm_le x)
          _ = ENNReal.ofReal (∫ x : ℝ, 2 * (sigmaReal z0.1 * ((∫ w : ℝ, Real.exp ((x - 2 * w) / 2) *
                Real.exp (-Real.pi * cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w))
                  (z0.1.a : ℝ) (z0.1.b : ℝ) (z0.1.c : ℝ))) * Real.exp ((3 * s.re / 2) * x)))) :=
              (ofReal_integral_eq_lintegral_ofReal (hint_real_integrable.const_mul 2)
                (Eventually.of_forall fun x => mul_nonneg (by norm_num) (hnonneg_x x))).symm
          _ = ENNReal.ofReal (Cγ * ((z0.1.norm.natAbs : ℕ) : ℝ) ^ (-s.re)) := by
              rw [MeasureTheory.integral_const_mul, hint_real_eq]; congr 1; dsimp only [Cγ]; ring
      refine ne_of_lt (lt_of_le_of_lt hle_sum ?_)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => mul_nonneg hCγ_nn (Real.rpow_nonneg (Nat.cast_nonneg _) _))
        (hnorm_sum_z0.mul_left Cγ)]
      exact ENNReal.ofReal_lt_top
  rw [hswap_x]
  have hterm_eq : ∀ z0 : {z : CubicInt // inFundDomain z},
      (2 : ℂ) * χ.val z0.1 * (sigmaReal z0.1 : ℂ) *
        (∫ x : ℝ, (∫ w : ℝ, (Real.exp ((x - 2 * w) / 2) : ℂ) *
          (Real.exp (-Real.pi * cubicHeckeQuad (Real.exp (x - 2 * w)) (Real.exp (x + w))
            (z0.1.a : ℝ) (z0.1.b : ℝ) (z0.1.c : ℝ)) : ℂ)) * Complex.exp ((3 * s / 2) * (x : ℂ))) =
      ((2 / 3 : ℂ) * (2 : ℂ) ^ (-s) * (Real.pi : ℂ) ^ (-(3 * s + 1) / 2) *
        Complex.Gamma (s / 2 + 1 / 2) * Complex.Gamma s) * (χ.val z0.1 * ((z0.1.norm.natAbs : ℕ) : ℂ) ^ (-s)) := by
    intro z0
    rw [mul_assoc ((2 : ℂ) * χ.val z0.1), heval_z0 z0 s hs0]
    push_cast; ring
  simp_rw [hterm_eq, tsum_mul_left]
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
        have hn : z.norm.natAbs = n := (Finset.mem_filter.mp hz).2; subst hn; rfl }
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
    rw [← Equiv.tsum_eq eSig]; exact tsum_congr fun _ => rfl
  rw [htsum_sig, hsum_sig.tsum_sigma']
  · refine tsum_congr fun n => ?_
    have hcoe : (∑ b : {z : CubicInt // z ∈ idealNormFinset n}, χ.val b.1) = ∑ z ∈ idealNormFinset n, χ.val z :=
      Finset.sum_coe_sort (idealNormFinset n) (fun z => χ.val z)
    rw [tsum_fintype]; dsimp only; rw [← Finset.sum_mul, hcoe]
    congr 1; unfold rayIdealCoeff
    refine Finset.sum_congr rfl fun z hz => ?_
    have hdom : inFundDomain z := (mem_fundDomainFinset.mp (Finset.mem_filter.mp hz).1).1
    exact (rayGrossenchar_zero_zero_eq_val_inFundDomain hfu hdom).symm
  · intro n; exact (hasSum_fintype _).summable

lemma cubicGammaFactorOdd_diff_and_ne_zero :
    DifferentiableOn ℂ (fun s : ℂ =>
      (2 / 3 : ℂ) * (2 : ℂ) ^ (-s) * (Real.pi : ℂ) ^ (-(3 * s + 1) / 2) *
        Complex.Gamma (s / 2 + 1 / 2) * Complex.Gamma s) {s : ℂ | 0 < s.re} ∧
    ∀ s : ℂ, 0 < s.re →
      (2 / 3 : ℂ) * (2 : ℂ) ^ (-s) * (Real.pi : ℂ) ^ (-(3 * s + 1) / 2) *
        Complex.Gamma (s / 2 + 1 / 2) * Complex.Gamma s ≠ 0 := by
  constructor
  · intro s hs
    have h2 : DifferentiableAt ℂ (fun z : ℂ => (2 : ℂ) ^ (-z)) s :=
      differentiableAt_id.neg.const_cpow (Or.inl (by norm_num))
    have hpi : DifferentiableAt ℂ (fun z : ℂ => (Real.pi : ℂ) ^ (-(3 * z + 1) / 2)) s :=
      (((((differentiableAt_const (3 : ℂ)).mul differentiableAt_id).add (differentiableAt_const 1)).neg).div_const 2).const_cpow
        (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
    have hG1 : DifferentiableAt ℂ (fun z : ℂ => Complex.Gamma (z / 2 + 1 / 2)) s := by
      have hcomp : DifferentiableAt ℂ (fun z : ℂ => z / 2 + 1 / 2) s :=
        (differentiableAt_id.div_const 2).add (differentiableAt_const (1 / 2 : ℂ))
      have hG : DifferentiableAt ℂ Complex.Gamma (s / 2 + 1 / 2) := by
        refine Complex.differentiableAt_Gamma (s / 2 + 1 / 2) fun m hm => ?_
        have hre := congrArg Complex.re hm
        simp only [Complex.add_re, Complex.div_ofNat_re, Complex.one_re, Complex.neg_re, Complex.natCast_re] at hre
        linarith [Nat.cast_nonneg (α := ℝ) m, show (0 : ℝ) < s.re from hs]
      exact hG.comp s hcomp
    have hG2 : DifferentiableAt ℂ Complex.Gamma s := by
      refine Complex.differentiableAt_Gamma s fun m hm => ?_
      have hre := congrArg Complex.re hm
      simp only [Complex.neg_re, Complex.natCast_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) m, show (0 : ℝ) < s.re from hs]
    exact (((((differentiableAt_const (2 / 3 : ℂ)).mul h2).mul hpi).mul hG1).mul hG2).differentiableWithinAt
  · intro s hs
    have h2 : (2 : ℂ) ^ (-s) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero (by norm_num)]; exact Complex.exp_ne_zero _
    have hpi : (Real.pi : ℂ) ^ (-(3 * s + 1) / 2) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')]
      exact Complex.exp_ne_zero _
    have hG1 : Complex.Gamma (s / 2 + 1 / 2) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
    have hG2 : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hs
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h2) hpi) hG1) hG2

/-- **Main Theorem (Holomorphic Continuation of Odd `L(s, χ, 0, 0)` to `{Re(s) > 0}`)**:
    For any `M ≥ 1` and odd character `χ` (`χ(fundUnit) = 1`, `χ(-1) = -1`),
    `rayHeckeL χ 0 0` extends to a holomorphic function on `{s : ℂ | 0 < s.re}`. -/
theorem exists_holomorphic_ext_rayHeckeL_odd {M : ℕ} (hM : 1 ≤ M) (χ : RayChar M)
    (hfu : χ.val CubicInt.fundUnit = 1) (hneg : χ.val (-1) = -1) :
    ∃ L : ℂ → ℂ,
      DifferentiableOn ℂ L {s : ℂ | 0 < s.re} ∧
      ∀ s : ℂ, 1 < s.re → L s = rayHeckeL χ 0 0 s := by
  have hL : 0 < Real.log eps0 := log_eps0_pos
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hMne : (M : ℝ) ≠ 0 := hMpos.ne'
  let gPos : ℝ → ℂ := fun x => ∫ w in Set.Ioc 0 (Real.log eps0), rayThetaOdd χ x w
  let gNeg : ℝ → ℂ := fun u =>
    (-Complex.I / ((Real.sqrt 108 * (M : ℝ) ^ 4 : ℝ) : ℂ)) *
      ∫ w in Set.Ioc 0 (Real.log eps0), (Real.exp (u / 2 + w) : ℂ) *
        ∑ r ∈ cubicUnitResidues M, χ.val r * dualThetaOddTail M r u w
  let Γfac : ℂ → ℂ := fun s =>
    (2 / 3 : ℂ) * (2 : ℂ) ^ (-s) * (Real.pi : ℂ) ^ (-(3 * s + 1) / 2) *
      Complex.Gamma (s / 2 + 1 / 2) * Complex.Gamma s
  have hgPos_meas : AEStronglyMeasurable gPos (volume.restrict (Set.Ioi 0)) := by
    have hmeas : StronglyMeasurable (fun p : ℝ × ℝ => rayThetaOdd χ p.1 p.2) := by
      unfold rayThetaOdd
      refine StronglyMeasurable.mul (Continuous.stronglyMeasurable (by fun_prop)) ?_
      refine StronglyMeasurable.tsum fun z => ?_
      exact Continuous.stronglyMeasurable (by unfold cubicHeckeQuad; fun_prop)
    exact (hmeas.integral_prod_right).aestronglyMeasurable
  have hgNeg_meas : AEStronglyMeasurable gNeg (volume.restrict (Set.Ioi 0)) := by
    have hmeas_sum : StronglyMeasurable (fun p : ℝ × ℝ =>
        ∑ r ∈ cubicUnitResidues M, χ.val r * dualThetaOddTail M r p.1 p.2) := by
      refine Finset.stronglyMeasurable_fun_sum _ fun r _ =>
        (StronglyMeasurable.const_mul (f := fun p : ℝ × ℝ => dualThetaOddTail M r p.1 p.2) ?_ (χ.val r))
      unfold dualThetaOddTail
      refine StronglyMeasurable.tsum fun m => ?_
      split_ifs with hm
      · exact stronglyMeasurable_const
      · refine Continuous.stronglyMeasurable ?_
        unfold cubicDualQuad sigma0R sigma1NormSqR
        have h1 : Continuous (fun p : ℝ × ℝ => 1 / ((M : ℝ) ^ 2 * Real.exp (-p.1 - 2 * p.2))) :=
          continuous_const.div (continuous_const.mul (by fun_prop))
            (fun p => mul_ne_zero (pow_ne_zero 2 hMne) (Real.exp_ne_zero _))
        have h2 : Continuous (fun p : ℝ × ℝ => 2 / ((M : ℝ) ^ 2 * Real.exp (-p.1 + p.2))) :=
          continuous_const.div (continuous_const.mul (by fun_prop))
            (fun p => mul_ne_zero (pow_ne_zero 2 hMne) (Real.exp_ne_zero _))
        exact continuous_const.mul (Complex.continuous_exp.comp
          ((continuous_const.mul (Complex.continuous_ofReal.comp ((h1.mul continuous_const).add (h2.mul continuous_const)))).add
            continuous_const))
    have hmeas : StronglyMeasurable (fun p : ℝ × ℝ =>
        (Real.exp (p.1 / 2 + p.2) : ℂ) *
          ∑ r ∈ cubicUnitResidues M, χ.val r * dualThetaOddTail M r p.1 p.2) :=
      (Continuous.stronglyMeasurable (by fun_prop)).mul hmeas_sum
    exact ((hmeas.integral_prod_right).const_mul _).aestronglyMeasurable
  obtain ⟨Cp, hCp_nn, hCp⟩ := exists_rayThetaOdd_pos_bound χ
  obtain ⟨Cn, hCn_nn, hCn⟩ := exists_dualThetaOddTail_bound hM
  have hgPos_bd : ∀ x : ℝ, 0 < x → ‖gPos x‖ ≤ (Real.log eps0 * Cp) * Real.exp (-(3 * Real.pi / 4) * Real.exp x) := by
    intro x hx
    have hle := MeasureTheory.norm_integral_le_of_norm_le_const (μ := volume.restrict (Set.Ioc 0 (Real.log eps0)))
      (ae_restrict_of_forall_mem measurableSet_Ioc fun w hw => hCp x w hx hw)
    rw [Measure.real_def, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hL.le] at hle
    linarith
  obtain ⟨K_half, hK_half_pos, hK_half⟩ := exists_exp_neg_exp_dom (by positivity : (0 : ℝ) < Real.pi / (96 * (M : ℝ) ^ 2)) (1 / 2)
  set Cdual : ℝ := (1 / (Real.sqrt 108 * (M : ℝ) ^ 4)) * Real.log eps0 * eps0 *
    ((cubicUnitResidues M).card : ℝ) * Cn * K_half
  have hCdual_nn : 0 ≤ Cdual := by have := eps0_pos; positivity
  have hgNeg_bd : ∀ u : ℝ, 0 < u →
      ‖gNeg u‖ ≤ Cdual * Real.exp (-(Real.pi / (96 * (M : ℝ) ^ 2)) * Real.exp u) := by
    intro u hu
    dsimp only [gNeg]
    rw [norm_mul, norm_div, norm_neg, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
    have hsum_bd : ∀ w ∈ Set.Ioc 0 (Real.log eps0),
        ‖(Real.exp (u / 2 + w) : ℂ) * ∑ r ∈ cubicUnitResidues M, χ.val r * dualThetaOddTail M r u w‖ ≤
        eps0 * ((cubicUnitResidues M).card : ℝ) * Cn *
          (Real.exp (u / 2) * Real.exp (-(Real.pi / (48 * (M : ℝ) ^ 2)) * Real.exp u)) := by
      intro w hw
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have hw_le : Real.exp (u / 2 + w) ≤ eps0 * Real.exp (u / 2) := by
        rw [Real.exp_add, mul_comm, ← Real.exp_log eps0_pos]
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hw.2) (Real.exp_pos _).le
      have hsum_le : ‖∑ r ∈ cubicUnitResidues M, χ.val r * dualThetaOddTail M r u w‖ ≤
          ((cubicUnitResidues M).card : ℝ) * Cn * Real.exp (-(Real.pi / (48 * (M : ℝ) ^ 2)) * Real.exp u) := by
        calc ‖∑ r ∈ cubicUnitResidues M, χ.val r * dualThetaOddTail M r u w‖
            ≤ ∑ r ∈ cubicUnitResidues M, ‖χ.val r * dualThetaOddTail M r u w‖ := norm_sum_le _ _
          _ ≤ ∑ _r ∈ cubicUnitResidues M, Cn * Real.exp (-(Real.pi / (48 * (M : ℝ) ^ 2)) * Real.exp u) := by
              refine Finset.sum_le_sum fun r hr => ?_
              have hcop : Nat.Coprime r.norm.natAbs M := (Finset.mem_filter.mp hr).2
              rw [norm_mul, χ.norm_eq_one_of_coprime r hcop, one_mul]
              exact hCn r u w hu hw
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      calc Real.exp (u / 2 + w) * ‖∑ r ∈ cubicUnitResidues M, _‖
          ≤ (eps0 * Real.exp (u / 2)) *
              (((cubicUnitResidues M).card : ℝ) * Cn * Real.exp (-(Real.pi / (48 * (M : ℝ) ^ 2)) * Real.exp u)) :=
            mul_le_mul hw_le hsum_le (norm_nonneg _) (by have := eps0_pos; positivity)
        _ = _ := by ring
    have hint := MeasureTheory.norm_integral_le_of_norm_le_const (μ := volume.restrict (Set.Ioc 0 (Real.log eps0)))
      (ae_restrict_of_forall_mem measurableSet_Ioc hsum_bd)
    rw [Measure.real_def, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hL.le] at hint
    have habs_u : Real.exp (u / 2) * Real.exp (-(Real.pi / (48 * (M : ℝ) ^ 2)) * Real.exp u) ≤
        K_half * Real.exp (-(Real.pi / (96 * (M : ℝ) ^ 2)) * Real.exp u) := by
      have hKu := (hK_half u hu).1
      have h1 : Real.exp ((1 / 2 : ℝ) * u - (Real.pi / (96 * (M : ℝ) ^ 2)) * Real.exp u) ≤ K_half :=
        hKu.trans (by
          have : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
          nlinarith [hK_half_pos])
      calc Real.exp (u / 2) * Real.exp (-(Real.pi / (48 * (M : ℝ) ^ 2)) * Real.exp u)
          = Real.exp ((1 / 2 : ℝ) * u - (Real.pi / (96 * (M : ℝ) ^ 2)) * Real.exp u) *
              Real.exp (-(Real.pi / (96 * (M : ℝ) ^ 2)) * Real.exp u) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        _ ≤ K_half * Real.exp (-(Real.pi / (96 * (M : ℝ) ^ 2)) * Real.exp u) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    have heps_nn : 0 ≤ eps0 := eps0_pos.le
    calc (1 / (Real.sqrt 108 * (M : ℝ) ^ 4)) * _
        ≤ (1 / (Real.sqrt 108 * (M : ℝ) ^ 4)) *
            (eps0 * ((cubicUnitResidues M).card : ℝ) * Cn *
              (Real.exp (u / 2) * Real.exp (-(Real.pi / (48 * (M : ℝ) ^ 2)) * Real.exp u)) * Real.log eps0) :=
          mul_le_mul_of_nonneg_left hint (by positivity)
      _ ≤ (1 / (Real.sqrt 108 * (M : ℝ) ^ 4)) *
            (eps0 * ((cubicUnitResidues M).card : ℝ) * Cn *
              (K_half * Real.exp (-(Real.pi / (96 * (M : ℝ) ^ 2)) * Real.exp u)) * Real.log eps0) := by
          gcongr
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
    exact hnum_diff.div cubicGammaFactorOdd_diff_and_ne_zero.1
      (fun s hs => cubicGammaFactorOdd_diff_and_ne_zero.2 s hs)
  · intro s hs
    have hs0 : 0 < s.re := by linarith
    have hΓne : Γfac s ≠ 0 := cubicGammaFactorOdd_diff_and_ne_zero.2 s hs0
    have hmellin := rayThetaOdd_mellin_eq_rayHeckeL χ hfu hneg hs
    have hneg_eval : ∀ u : ℝ, 0 < u →
        gPos (-u) * Complex.exp ((3 * s / 2) * ((-u : ℝ) : ℂ)) =
          gNeg u * Complex.exp ((3 * (1 - s) / 2) * (u : ℂ)) := by
      intro u _
      have hθ : gPos (-u) = (Real.exp (3 * u / 2) : ℂ) * gNeg u := by
        dsimp only [gPos, gNeg]
        have hcongr : (∫ w in Set.Ioc 0 (Real.log eps0), rayThetaOdd χ (-u) w) =
            ∫ w in Set.Ioc 0 (Real.log eps0),
              ((-Complex.I / ((Real.sqrt 108 * (M : ℝ) ^ 4 : ℝ) : ℂ)) * (Real.exp (3 * u / 2) : ℂ)) *
                ((Real.exp (u / 2 + w) : ℂ) *
                  ∑ r ∈ cubicUnitResidues M, χ.val r * dualThetaOddTail M r u w) := by
          refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun w _ => ?_
          rw [rayThetaOdd_neg hM χ u w]; ring
        rw [hcongr, MeasureTheory.integral_const_mul]; ring
      rw [hθ]
      have he3 : (Real.exp (3 * u / 2) : ℂ) * Complex.exp ((3 * s / 2) * ((-u : ℝ) : ℂ)) =
          Complex.exp ((3 * (1 - s) / 2) * (u : ℂ)) := by
        rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
      calc (Real.exp (3 * u / 2) : ℂ) * gNeg u * Complex.exp ((3 * s / 2) * ((-u : ℝ) : ℂ))
          = gNeg u * ((Real.exp (3 * u / 2) : ℂ) * Complex.exp ((3 * s / 2) * ((-u : ℝ) : ℂ))) := by ring
        _ = _ := by rw [he3]
    have hpos_int : IntegrableOn (fun x : ℝ => gPos x * Complex.exp ((3 * s / 2) * (x : ℂ))) (Set.Ioi 0) volume := by
      obtain ⟨K, _, hK⟩ := exists_exp_neg_exp_dom (by positivity : (0 : ℝ) < 3 * Real.pi / 4) (3 * s.re / 2)
      refine ((integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).const_mul (Real.log eps0 * Cp * K)).mono'
        (hgPos_meas.mul (by fun_prop)) (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => ?_)
      rw [norm_mul, Complex.norm_exp, show ((3 * s / 2) * (x : ℂ)).re = (3 * s.re / 2) * x by simp [Complex.mul_re]]
      calc ‖gPos x‖ * Real.exp ((3 * s.re / 2) * x)
          ≤ (Real.log eps0 * Cp * Real.exp (-(3 * Real.pi / 4) * Real.exp x)) * Real.exp ((3 * s.re / 2) * x) :=
            mul_le_mul_of_nonneg_right (hgPos_bd x hx) (Real.exp_pos _).le
        _ = Real.log eps0 * Cp * Real.exp ((3 * s.re / 2) * x - (3 * Real.pi / 4) * Real.exp x) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ Real.log eps0 * Cp * (K * Real.exp (-x)) :=
            mul_le_mul_of_nonneg_left (hK x hx).1 (mul_nonneg hL.le hCp_nn)
        _ = Real.log eps0 * Cp * K * Real.exp (-1 * x) := by ring_nf
    have hneg_tail_int : IntegrableOn (fun u : ℝ => gNeg u * Complex.exp ((3 * (1 - s) / 2) * (u : ℂ))) (Set.Ioi 0) volume := by
      obtain ⟨K, _, hK⟩ := exists_exp_neg_exp_dom (by positivity : (0 : ℝ) < Real.pi / (96 * (M : ℝ) ^ 2)) (3 * (1 - s.re) / 2)
      refine ((integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).const_mul (Cdual * K)).mono'
        (hgNeg_meas.mul (by fun_prop)) (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => ?_)
      rw [norm_mul, Complex.norm_exp,
          show ((3 * (1 - s) / 2) * (u : ℂ)).re = (3 * (1 - s.re) / 2) * u by simp [Complex.mul_re]]
      calc ‖gNeg u‖ * Real.exp ((3 * (1 - s.re) / 2) * u)
          ≤ (Cdual * Real.exp (-(Real.pi / (96 * (M : ℝ) ^ 2)) * Real.exp u)) *
              Real.exp ((3 * (1 - s.re) / 2) * u) := mul_le_mul_of_nonneg_right (hgNeg_bd u hu) (Real.exp_pos _).le
        _ = Cdual * Real.exp ((3 * (1 - s.re) / 2) * u - (Real.pi / (96 * (M : ℝ) ^ 2)) * Real.exp u) := by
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
      MeasureTheory.setIntegral_congr_fun (measurableSet_Ioi (a := (0 : ℝ))) (fun u hu => hneg_eval u hu)
    rw [div_eq_iff hΓne]
    calc mellinExpTail gPos (3 * s / 2) + mellinExpTail gNeg (3 * (1 - s) / 2)
        = ∫ x : ℝ, gPos x * Complex.exp ((3 * s / 2) * (x : ℂ)) := by rw [hsplit, hneg_val]; rfl
      _ = Γfac s * rayHeckeL χ 0 0 s := hmellin
      _ = rayHeckeL χ 0 0 s * Γfac s := mul_comm _ _

end HeathBrown2001
