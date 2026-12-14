import Conjectures.Goldbach.AntoQuatTwoSevenAllspaceOddprimeIffConjecture.Q27Base

-- Adapted from ji-jia, goldbach-proofs 9c332a37d, Q25Arch.
-- Apache-2.0. Adapted for simultaneous odd prime values of the norm (1,2,7,14).
-- Quadratic sums adapted from bowenzhu433-tech, goldbach-proofs 712a92994,
-- AgfQuatOneThreeMaximalAllspaceUniversalConjecture, Core and Tracks 1, 2 and 4.

open scoped BigOperators

namespace Q27MaxTrack1

open MeasureTheory Set Filter
open scoped BigOperators Interval

private theorem h1_e_add (s t : ℝ) :
    Q27MaxCore.e (s + t) = Q27MaxCore.e s * Q27MaxCore.e t := by
  unfold Q27MaxCore.e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem h1_cont_e_mul (k : ℝ) : Continuous (fun α : ℝ => Q27MaxCore.e (k * α)) := by
  unfold Q27MaxCore.e
  exact Complex.continuous_exp.comp
    ((continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))))

private theorem h1_one_sub_two_div_pi_le_integral_sinc {v : ℝ} (hv : Real.pi / 2 ≤ v) :
    1 - 2 / Real.pi ≤ ∫ x in (0 : ℝ)..v, Real.sinc x := by
  let a : ℝ := Real.pi / 2
  have ha : 0 < a := half_pos Real.pi_pos
  have hav : a ≤ v := hv
  have hfirst : 1 ≤ ∫ x in (0 : ℝ)..a, Real.sinc x := by
    have h := intervalIntegral.integral_mono_on (μ := volume) ha.le
      (intervalIntegrable_const (c := 2 / Real.pi))
      (Real.continuous_sinc.intervalIntegrable 0 a)
      (fun x hx => by
        by_cases hz : x = 0
        · subst x
          simpa only [Real.sinc_zero] using
            (div_le_iff₀ Real.pi_pos).2 (by linarith [Real.pi_gt_three] : (2 : ℝ) ≤ 1 * Real.pi)
        · rw [Real.sinc_of_ne_zero hz]
          exact (le_div_iff₀ (lt_of_le_of_ne hx.1 (Ne.symm hz))).2
            (Real.mul_le_sin hx.1 hx.2))
    rw [intervalIntegral.integral_const] at h
    simp only [sub_zero, smul_eq_mul, a] at h
    have hval : Real.pi / 2 * (2 / Real.pi) = 1 := by field_simp [Real.pi_ne_zero]
    simpa only [hval] using h
  have hnonzero : ∀ x ∈ Icc a v, x ≠ 0 := fun _ hx => (ha.trans_le hx.1).ne'
  have hi : ContinuousOn (fun x : ℝ => x⁻¹) (Icc a v) :=
    continuousOn_id.inv₀ hnonzero
  have hip : ContinuousOn (fun x : ℝ => -(x ^ 2)⁻¹) (Icc a v) :=
    ((continuousOn_id.pow 2).inv₀ (fun x hx => pow_ne_zero _ (hnonzero x hx))).neg
  have he :
      (∫ x in a..v, x⁻¹ * Real.sin x) =
        v⁻¹ * (1 - Real.cos v) - a⁻¹ * (1 - Real.cos a) -
          ∫ x in a..v, (-(x ^ 2)⁻¹) * (1 - Real.cos x) := by
    apply intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    · simpa [uIcc_of_le hav] using hi
    · exact (continuous_const.sub Real.continuous_cos).continuousOn
    · intro x hx
      rw [min_eq_left hav, max_eq_right hav] at hx
      simpa [one_div] using (hasDerivAt_inv ((ha.trans hx.1).ne'))
    · intro x _
      simpa using (Real.hasDerivAt_cos x).const_sub (1 : ℝ)
    · exact (by simpa [uIcc_of_le hav] using hip :
          ContinuousOn (fun x : ℝ => -(x ^ 2)⁻¹) [[a, v]]).intervalIntegrable
    · exact Real.continuous_sin.intervalIntegrable a v
  have hnonpos : (∫ x in a..v, (-(x ^ 2)⁻¹) * (1 - Real.cos x)) ≤ 0 := by
    have hn : 0 ≤ ∫ x in a..v, -((-(x ^ 2)⁻¹) * (1 - Real.cos x)) :=
      intervalIntegral.integral_nonneg hav fun x _ =>
        neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (inv_nonneg.mpr (sq_nonneg x))) (sub_nonneg.mpr (Real.cos_le_one x)))
    rw [intervalIntegral.integral_neg] at hn
    linarith
  have hsecond : -(2 / Real.pi) ≤ ∫ x in a..v, Real.sinc x := by
    have hv' : 0 ≤ v := ha.le.trans hav
    have hv0 : 0 ≤ v⁻¹ * (1 - Real.cos v) :=
      mul_nonneg (inv_nonneg.mpr hv') (sub_nonneg.mpr (Real.cos_le_one v))
    have hcos : Real.cos a = 0 := Real.cos_pi_div_two
    have hinv : a⁻¹ = 2 / Real.pi := by dsimp [a]; field_simp [Real.pi_ne_zero]
    rw [hcos, hinv, sub_zero, mul_one] at he
    have hc : (∫ x in a..v, Real.sinc x) = ∫ x in a..v, x⁻¹ * Real.sin x := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le hav] at hx
      rw [Real.sinc_of_ne_zero (hnonzero x hx), div_eq_mul_inv, mul_comm]
    rw [hc, he]
    linarith
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (Real.continuous_sinc.intervalIntegrable 0 a) (Real.continuous_sinc.intervalIntegrable a v)]
  linarith

private theorem h1_swap_of_cont (F : ℝ → ℝ → ℂ) {a b c d : ℝ}
    (hF : Continuous (fun p : ℝ × ℝ => F p.1 p.2)) :
    (∫ x in a..b, ∫ y in c..d, F x y) = ∫ y in c..d, ∫ x in a..b, F x y :=
  MeasureTheory.intervalIntegral_intervalIntegral_swap (F := F)
    ((hF.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc))

private theorem h1_cont_paramC (f : ℝ → ℝ → ℂ)
    (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2)) (a₀ b₀ : ℝ) :
    Continuous (fun x : ℝ => ∫ t in a₀..b₀, f x t) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := f) hf a₀ b₀

private theorem h1_cont_paramR (f : ℝ → ℝ → ℝ)
    (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2)) (a₀ b₀ : ℝ) :
    Continuous (fun x : ℝ => ∫ t in a₀..b₀, f x t) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := f) hf a₀ b₀

private theorem h1_cont_I {u v : ℝ} {g : ℝ → ℝ} (hg : Continuous g) :
    Continuous (fun β : ℝ => ∫ x in u..v, Q27MaxCore.e (β * g x)) := by
  refine h1_cont_paramC (fun β x => Q27MaxCore.e (β * g x)) ?_ u v
  unfold Q27MaxCore.e
  exact Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_fst.mul (hg.comp continuous_snd))))

private theorem h1_pull_and_swap {δ u v : ℝ} {A B : ℝ → ℂ} {g : ℝ → ℝ}
    (hA : Continuous A) (hB : Continuous B) (hg : Continuous g) :
    (∫ β in (-δ)..δ, A β * (∫ x in u..v, Q27MaxCore.e (β * g x)) * B β) =
      ∫ x in u..v, ∫ β in (-δ)..δ, (A β * Q27MaxCore.e (β * g x)) * B β := by
  have hp : ∀ β : ℝ, A β * (∫ x in u..v, Q27MaxCore.e (β * g x)) * B β =
      ∫ x in u..v, (A β * Q27MaxCore.e (β * g x)) * B β := fun β => by
    rw [← intervalIntegral.integral_const_mul (A β), ← intervalIntegral.integral_mul_const (B β)]
  simp_rw [hp]
  refine h1_swap_of_cont (fun β x => (A β * Q27MaxCore.e (β * g x)) * B β) ?_
  have he : Continuous (fun p : ℝ × ℝ => Q27MaxCore.e (p.1 * g p.2)) := by
    unfold Q27MaxCore.e
    exact Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_fst.mul (hg.comp continuous_snd))))
  exact ((hA.comp continuous_fst).mul he).mul (hB.comp continuous_fst)

private theorem h1_box_bounds (P : Q27MaxCore.QuadParams) (T : ℕ)
    (hTB : 4 * (P.b₁.natAbs + P.b₂.natAbs + P.b₃.natAbs) ≤ T)
    {x₁ x₂ x₃ : ℝ}
    (hx₁ : x₁ ∈ Icc (T : ℝ) (2 * (T : ℝ)))
    (hx₂ : x₂ ∈ Icc (T : ℝ) (2 * (T : ℝ)))
    (hx₃ : x₃ ∈ Icc (T : ℝ) (2 * (T : ℝ))) :
    (T : ℝ) ^ 2 / 4 ≤ (P.c : ℝ) + P.f P.b₁ x₁ + P.trip.f P.b₂ x₂ + P.trip4.f P.b₃ x₃ -
       (P.lo T : ℝ) ∧
    (T : ℝ) ^ 2 / 4 ≤ (P.hi T : ℝ) -
       ((P.c : ℝ) + P.f P.b₁ x₁ + P.trip.f P.b₂ x₂ + P.trip4.f P.b₃ x₃) := by
  let a : ℝ := T
  have ha : 0 ≤ a := Nat.cast_nonneg _
  have hQ (m : ℕ) (x : ℝ) (hx : x ∈ Icc a (2 * a)) :
      (m:ℝ) * a^2 ≤ (m:ℝ)*x^2 ∧ (m:ℝ)*x^2 ≤ (m:ℝ)*(4*a^2) := by
    have h1 : a^2 ≤ x^2 := pow_le_pow_left₀ ha hx.1 _
    have h2 : x^2 ≤ (2*a)^2 := pow_le_pow_left₀ (ha.trans hx.1) hx.2 _
    exact ⟨mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _),
      mul_le_mul_of_nonneg_left (by linarith only [h2]) (Nat.cast_nonneg _)⟩
  have hL (b : ℤ) (x : ℝ) (hx : x ∈ Icc a (2 * a)) :
      -((b.natAbs:ℝ) * (2*a)) ≤ (b:ℝ)*x ∧ (b:ℝ)*x ≤ (b.natAbs:ℝ) * (2*a) := by
    rw [← abs_le, abs_mul, abs_of_nonneg (ha.trans hx.1)]
    have hb : |(b:ℝ)| = (b.natAbs:ℝ) := by simp
    rw [hb]
    exact mul_le_mul_of_nonneg_left hx.2 (Nat.cast_nonneg _)
  have hw : (3:ℝ) ≤ (P.W:ℝ) := by
    exact_mod_cast (show 3 ≤ P.W by
      unfold Q27MaxCore.QuadParams.W Q27MaxCore.QuadParams.A
      have := P.hB
      have := P.hB4
      have := P.hD
      omega)
  have hw' := mul_le_mul_of_nonneg_right hw (sq_nonneg a)
  have hb : 4 * ((P.b₁.natAbs:ℝ) + P.b₂.natAbs + P.b₃.natAbs) ≤ a := by
    dsimp [a]
    exact_mod_cast hTB
  have hb' := mul_le_mul_of_nonneg_right hb ha
  have hlo : 4 * (P.lo T : ℝ) ≤ 3 * (P.W:ℝ) * a^2 := by
    dsimp [a]
    exact_mod_cast (show 4 * P.lo T ≤ 3 * P.W * T^2 by
      unfold Q27MaxCore.QuadParams.lo; omega)
  have hhi : (P.hi T : ℝ) = 5 * (P.W:ℝ) * a^2 := by
    unfold Q27MaxCore.QuadParams.hi
    push_cast
    rfl
  have hW : (P.W:ℝ) = (P.A:ℝ) + (P.B:ℝ) + (P.B4:ℝ) := by
    unfold Q27MaxCore.QuadParams.W
    push_cast
    rfl
  rw [hW] at hw' hlo hhi
  have hc : (P.c:ℝ) = 0 := by simp [Q27MaxCore.QuadParams.c]
  unfold Q27MaxCore.QuadParams.f
  rw [Q27MaxCore.QuadParams.tripA, Q27MaxCore.QuadParams.trip4A, hc]
  change a ^ 2 / 4 ≤ _ ∧ a ^ 2 / 4 ≤ _
  constructor
  · linarith only [(hQ P.A x₁ hx₁).1, (hQ P.B x₂ hx₂).1, (hQ P.B4 x₃ hx₃).1,
      (hL P.b₁ x₁ hx₁).1, (hL P.b₂ x₂ hx₂).1, (hL P.b₃ x₃ hx₃).1, hw', hb', hlo]
  · linarith only [(hQ P.A x₁ hx₁).2, (hQ P.B x₂ hx₂).2, (hQ P.B4 x₃ hx₃).2,
      (hL P.b₁ x₁ hx₁).2, (hL P.b₂ x₂ hx₂).2, (hL P.b₃ x₃ hx₃).2, hw', hb', hhi,
      sq_nonneg a]

private theorem h1_integral_e_symm_sinc (δ y : ℝ) (hδ : 0 < δ) :
    (∫ β in (-δ)..δ, Q27MaxCore.e (β * y)) =
      ((2 * δ * Real.sinc (2 * Real.pi * δ * y) : ℝ) : ℂ) := by
  by_cases hy : y = 0
  · subst hy
    have he0 : ∀ β : ℝ, Q27MaxCore.e (β * 0) = 1 := fun β => by
      unfold Q27MaxCore.e; simp
    simp_rw [he0, mul_zero, Real.sinc_zero, mul_one]
    rw [intervalIntegral.integral_const]
    simp [Complex.real_smul]
    ring
  · let ω : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (y : ℂ)
    have hω : ω ≠ 0 := by
      dsimp [ω]
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero) ?_
      · exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      · exact Complex.ofReal_ne_zero.mpr hy
    have hcont : Continuous (fun β : ℝ => Q27MaxCore.e (β * y)) := by
      simpa [mul_comm] using h1_cont_e_mul y
    have hderiv : ∀ β ∈ uIcc (-δ) δ,
        HasDerivAt (fun x : ℝ => Complex.exp (ω * (x : ℂ)) / ω)
          (Q27MaxCore.e (β * y)) β := by
      intro β _
      have h1 : HasDerivAt (fun x : ℝ => ω * (x : ℂ)) (ω * 1) β :=
        ((hasDerivAt_id β).ofReal_comp).const_mul ω
      have h2 := (h1.cexp).div_const ω
      have heq : Complex.exp (ω * (β : ℂ)) * (ω * 1) / ω = Q27MaxCore.e (β * y) := by
        rw [mul_one, mul_div_cancel_right₀ _ hω]
        unfold Q27MaxCore.e; congr 1; push_cast; ring
      rwa [heq] at h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont.intervalIntegrable (-δ) δ)]
    let u : ℝ := 2 * Real.pi * δ * y
    have hu : u ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hδ.ne') hy
    have hexp_pos : Complex.exp (ω * (δ : ℂ)) = Complex.exp ((u : ℂ) * Complex.I) := by
      dsimp [ω, u]; congr 1; push_cast; ring
    have hexp_neg : Complex.exp (ω * ((-δ : ℝ) : ℂ)) = Complex.exp ((-(u : ℝ) : ℂ) * Complex.I) := by
      dsimp [ω, u]; congr 1; push_cast; ring
    rw [hexp_pos, hexp_neg, Complex.exp_mul_I, Complex.exp_mul_I]
    simp only [Complex.cos_neg, Complex.sin_neg]
    have hdiff : (Complex.cos (u : ℂ) + Complex.sin (u : ℂ) * Complex.I -
        (Complex.cos (u : ℂ) + -Complex.sin (u : ℂ) * Complex.I)) / ω =
        (2 * Complex.I) * ((Real.sin u : ℝ) : ℂ) / ((2 * Complex.I) * ((Real.pi * y : ℝ) : ℂ)) := by
      rw [← Complex.ofReal_sin]
      dsimp [ω]
      push_cast
      ring
    rw [← sub_div, hdiff, mul_div_mul_left _ _ (mul_ne_zero two_ne_zero Complex.I_ne_zero)]
    rw [← Complex.ofReal_div, Real.sinc_of_ne_zero hu]
    congr 1
    dsimp [u]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hδ0 : δ ≠ 0 := hδ.ne'
    field_simp [hpi, hδ0, hy]

private theorem h1_kernel_lower {δ D U Φ : ℝ} (hδ : 0 < δ)
    (hv1 : Real.pi / 2 ≤ 2 * Real.pi * δ * (Φ - D))
    (hv2 : Real.pi / 2 ≤ 2 * Real.pi * δ * (U - Φ)) :
    (1 / 5 : ℝ) ≤ ∫ t in D..U, 2 * δ * Real.sinc (2 * Real.pi * δ * (Φ - t)) := by
  let c : ℝ := 2 * Real.pi * δ
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hc_ne : c ≠ 0 := hc_pos.ne'
  have hrew : (∫ t in D..U, 2 * δ * Real.sinc (2 * Real.pi * δ * (Φ - t))) =
      2 * δ * ∫ t in D..U, Real.sinc (c * Φ - c * t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    dsimp [c]; ring_nf
  rw [hrew, intervalIntegral.integral_comp_sub_mul Real.sinc hc_ne (c * Φ)]
  simp only [smul_eq_mul]
  let v1 : ℝ := c * (Φ - D)
  let v2 : ℝ := c * (U - Φ)
  have hlim : c * Φ - c * U = -v2 := by dsimp [v2]; ring
  have hstart : c * Φ - c * D = v1 := by dsimp [v1]; ring
  rw [hlim, hstart]
  have hsplit : (∫ u in (-v2)..v1, Real.sinc u) =
      (∫ u in (-v2)..(0 : ℝ), Real.sinc u) + ∫ u in (0 : ℝ)..v1, Real.sinc u :=
    (intervalIntegral.integral_add_adjacent_intervals
      (Real.continuous_sinc.intervalIntegrable (-v2) 0)
      (Real.continuous_sinc.intervalIntegrable 0 v1)).symm
  have hneg : (∫ u in (-v2)..(0 : ℝ), Real.sinc u) = ∫ u in (0 : ℝ)..v2, Real.sinc u := by
    have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := v2) Real.sinc
    simp only [Real.sinc_neg, neg_zero] at hcomp
    exact hcomp.symm
  rw [hsplit, hneg]
  have hb1 : 1 - 2 / Real.pi ≤ ∫ u in (0 : ℝ)..v1, Real.sinc u :=
    h1_one_sub_two_div_pi_le_integral_sinc hv1
  have hb2 : 1 - 2 / Real.pi ≤ ∫ u in (0 : ℝ)..v2, Real.sinc u :=
    h1_one_sub_two_div_pi_le_integral_sinc hv2
  have hcoef : 2 * δ * (c⁻¹ * ((∫ u in (0 : ℝ)..v2, Real.sinc u) + ∫ u in (0 : ℝ)..v1, Real.sinc u)) =
      Real.pi⁻¹ * ((∫ u in (0 : ℝ)..v2, Real.sinc u) + ∫ u in (0 : ℝ)..v1, Real.sinc u) := by
    dsimp [c]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hδ0 : δ ≠ 0 := hδ.ne'
    field_simp [hpi, hδ0]
  rw [hcoef]
  have hsum_le : Real.pi⁻¹ * (2 * (1 - 2 / Real.pi)) ≤
      Real.pi⁻¹ * ((∫ u in (0 : ℝ)..v2, Real.sinc u) + ∫ u in (0 : ℝ)..v1, Real.sinc u) := by
    refine mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr Real.pi_pos.le)
  have hnum : (1 / 5 : ℝ) ≤ Real.pi⁻¹ * (2 * (1 - 2 / Real.pi)) := by
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hpi_sq : 0 < Real.pi ^ 2 := sq_pos_of_pos hpi_pos
    have heq : Real.pi⁻¹ * (2 * (1 - 2 / Real.pi)) = (2 * Real.pi - 4) / Real.pi ^ 2 := by
      field_simp [Real.pi_ne_zero]; ring
    rw [heq, le_div_iff₀ hpi_sq]
    nlinarith [Real.pi_gt_three, Real.pi_lt_four]
  exact hnum.trans hsum_le

private theorem h1_exp_one_le_four : Real.exp 1 ≤ 4 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
    have := Real.add_one_le_exp (-1 / 2 : ℝ)
    linarith
  have h2 : Real.exp (1 / 2) ≤ 2 := by
    have hprod : Real.exp (-1 / 2) * Real.exp (1 / 2) = 1 := by
      rw [← Real.exp_add]; norm_num
    have hpos : 0 < Real.exp (1 / 2) := Real.exp_pos _
    nlinarith
  have hexp1 : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by
    rw [← Real.exp_add]; norm_num
  have hpos : 0 ≤ Real.exp (1 / 2) := (Real.exp_pos _).le
  rw [hexp1]
  nlinarith

private noncomputable def h1_K (δ D U y : ℝ) : ℝ :=
  ∫ t in D..U, 2 * δ * Real.sinc (2 * Real.pi * δ * (y - t))

private theorem h1_cont_K (δ D U : ℝ) : Continuous (h1_K δ D U) := by
  unfold h1_K
  refine h1_cont_paramR (fun y t => 2 * δ * Real.sinc (2 * Real.pi * δ * (y - t))) ?_ D U
  exact continuous_const.mul (Real.continuous_sinc.comp
    (continuous_const.mul (continuous_fst.sub continuous_snd)))

private noncomputable def h1_Φ (P : Q27MaxCore.QuadParams) (x₁ x₂ x₃ : ℝ) : ℝ :=
  (P.c : ℝ) + P.f P.b₁ x₁ + P.trip.f P.b₂ x₂ + P.trip4.f P.b₃ x₃

private theorem h1_archMain_eq (P : Q27MaxCore.QuadParams) (T : ℕ)
    (hδ_pos : 0 < Q27MaxCore.Δ T) :
    P.archMain T =
      ((∫ x₁ in (T : ℝ)..(2 * (T : ℝ)),
          ∫ x₂ in (T : ℝ)..(2 * (T : ℝ)),
            ∫ x₃ in (T : ℝ)..(2 * (T : ℝ)),
              h1_K (Q27MaxCore.Δ T) (P.lo T : ℝ) (P.hi T : ℝ) (h1_Φ P x₁ x₂ x₃) : ℝ) : ℂ) := by
  let δ : ℝ := Q27MaxCore.Δ T
  let a : ℝ := (T : ℝ)
  let b : ℝ := 2 * (T : ℝ)
  let D : ℝ := (P.lo T : ℝ)
  let U : ℝ := (P.hi T : ℝ)
  have hf1_cont : Continuous (P.f P.b₁) := by unfold Q27MaxCore.QuadParams.f; fun_prop
  have hf2_cont : Continuous (P.trip.f P.b₂) := by unfold Q27MaxCore.QuadParams.f; fun_prop
  have hf3_cont : Continuous (P.trip4.f P.b₃) := by unfold Q27MaxCore.QuadParams.f; fun_prop
  have hneg_cont : Continuous (fun t : ℝ => -t) := continuous_neg
  have hI2_cont : Continuous (fun β : ℝ => P.trip.Iint P.b₂ T β) := h1_cont_I hf2_cont
  have hI3_cont : Continuous (fun β : ℝ => P.trip4.Iint P.b₃ T β) := h1_cont_I hf3_cont
  have hJ_eq : ∀ β : ℝ, P.Jint T β = ∫ t in D..U, Q27MaxCore.e (β * (-t)) := fun β => by
    unfold Q27MaxCore.QuadParams.Jint
    dsimp [D,U]
    refine intervalIntegral.integral_congr fun t _ => ?_
    ring_nf
  have hJ_cont : Continuous (fun β : ℝ => P.Jint T β) := by
    simp_rw [hJ_eq]; exact h1_cont_I hneg_cont
  have hc_e : Continuous (fun β : ℝ => Q27MaxCore.e ((P.c : ℝ) * β)) := h1_cont_e_mul (P.c : ℝ)
  have hce : ∀ (k : ℝ), Continuous (fun β : ℝ => Q27MaxCore.e (β * k)) := fun k => by
    simpa [mul_comm] using h1_cont_e_mul k
  unfold Q27MaxCore.QuadParams.archMain
  change (∫ β in (-δ)..δ,
      Q27MaxCore.e ((P.c : ℝ) * β) * P.Iint P.b₁ T β *
        P.trip.Iint P.b₂ T β * P.trip4.Iint P.b₃ T β * P.Jint T β) =
      ((∫ x₁ in a..b, ∫ x₂ in a..b, ∫ x₃ in a..b, h1_K δ D U (h1_Φ P x₁ x₂ x₃) : ℝ) : ℂ)
  have hassoc1 : ∀ β : ℝ,
      Q27MaxCore.e ((P.c : ℝ) * β) * P.Iint P.b₁ T β *
        P.trip.Iint P.b₂ T β * P.trip4.Iint P.b₃ T β * P.Jint T β =
      Q27MaxCore.e ((P.c : ℝ) * β) * (∫ x₁ in a..b, Q27MaxCore.e (β * P.f P.b₁ x₁)) *
        (P.trip.Iint P.b₂ T β * P.trip4.Iint P.b₃ T β * P.Jint T β) := fun β => by
    unfold Q27MaxCore.QuadParams.Iint; dsimp [a, b]; ring
  simp_rw [hassoc1]
  have hB1 : Continuous (fun β : ℝ => P.trip.Iint P.b₂ T β * P.trip4.Iint P.b₃ T β * P.Jint T β) :=
    (hI2_cont.mul hI3_cont).mul hJ_cont
  rw [h1_pull_and_swap (A := fun β => Q27MaxCore.e ((P.c : ℝ) * β))
      (B := fun β => P.trip.Iint P.b₂ T β * P.trip4.Iint P.b₃ T β * P.Jint T β) hc_e hB1 hf1_cont]
  have hstep1 : (∫ x₁ in a..b, ∫ β in (-δ)..δ,
      (Q27MaxCore.e ((P.c : ℝ) * β) * Q27MaxCore.e (β * P.f P.b₁ x₁)) *
        (P.trip.Iint P.b₂ T β * P.trip4.Iint P.b₃ T β * P.Jint T β)) =
      ∫ x₁ in a..b, ((∫ x₂ in a..b, ∫ x₃ in a..b, h1_K δ D U (h1_Φ P x₁ x₂ x₃) : ℝ) : ℂ) := by
    refine intervalIntegral.integral_congr fun x₁ _ => ?_
    let A1 : ℝ → ℂ := fun β => Q27MaxCore.e ((P.c : ℝ) * β) * Q27MaxCore.e (β * P.f P.b₁ x₁)
    have hA1 : Continuous A1 := hc_e.mul (hce (P.f P.b₁ x₁))
    have hassoc2 : ∀ β : ℝ,
        (Q27MaxCore.e ((P.c : ℝ) * β) * Q27MaxCore.e (β * P.f P.b₁ x₁)) *
          (P.trip.Iint P.b₂ T β * P.trip4.Iint P.b₃ T β * P.Jint T β) =
        A1 β * (∫ x₂ in a..b, Q27MaxCore.e (β * P.trip.f P.b₂ x₂)) *
          (P.trip4.Iint P.b₃ T β * P.Jint T β) := fun β => by
      dsimp [A1, a, b]; unfold Q27MaxCore.QuadParams.Iint; ring
    simp_rw [hassoc2]
    have hB2 : Continuous (fun β : ℝ => P.trip4.Iint P.b₃ T β * P.Jint T β) := hI3_cont.mul hJ_cont
    rw [h1_pull_and_swap (A := A1) (B := fun β => P.trip4.Iint P.b₃ T β * P.Jint T β) hA1 hB2 hf2_cont]
    have hstep2 : (∫ x₂ in a..b, ∫ β in (-δ)..δ,
        (A1 β * Q27MaxCore.e (β * P.trip.f P.b₂ x₂)) * (P.trip4.Iint P.b₃ T β * P.Jint T β)) =
        ∫ x₂ in a..b, ((∫ x₃ in a..b, h1_K δ D U (h1_Φ P x₁ x₂ x₃) : ℝ) : ℂ) := by
      refine intervalIntegral.integral_congr fun x₂ _ => ?_
      let A2 : ℝ → ℂ := fun β => A1 β * Q27MaxCore.e (β * P.trip.f P.b₂ x₂)
      have hA2 : Continuous A2 := hA1.mul (hce (P.trip.f P.b₂ x₂))
      have hassoc3 : ∀ β : ℝ,
          (A1 β * Q27MaxCore.e (β * P.trip.f P.b₂ x₂)) * (P.trip4.Iint P.b₃ T β * P.Jint T β) =
          A2 β * (∫ x₃ in a..b, Q27MaxCore.e (β * P.trip4.f P.b₃ x₃)) * P.Jint T β := fun β => by
        dsimp [A2, a, b]; unfold Q27MaxCore.QuadParams.Iint; ring
      simp_rw [hassoc3]
      rw [h1_pull_and_swap (A := A2) (B := fun β => P.Jint T β) hA2 hJ_cont hf3_cont]
      have hstep3 : (∫ x₃ in a..b, ∫ β in (-δ)..δ,
          (A2 β * Q27MaxCore.e (β * P.trip4.f P.b₃ x₃)) * P.Jint T β) =
          ∫ x₃ in a..b, ((h1_K δ D U (h1_Φ P x₁ x₂ x₃) : ℝ) : ℂ) := by
        refine intervalIntegral.integral_congr fun x₃ _ => ?_
        let A3 : ℝ → ℂ := fun β => A2 β * Q27MaxCore.e (β * P.trip4.f P.b₃ x₃)
        have hA3 : Continuous A3 := hA2.mul (hce (P.trip4.f P.b₃ x₃))
        have hassoc4 : ∀ β : ℝ,
            (A2 β * Q27MaxCore.e (β * P.trip4.f P.b₃ x₃)) * P.Jint T β =
            A3 β * (∫ t in D..U, Q27MaxCore.e (β * (-t))) * (1 : ℂ) := fun β => by
          rw [hJ_eq β]; dsimp [A3]; ring
        simp_rw [hassoc4]
        rw [h1_pull_and_swap (A := A3) (B := fun _ => (1 : ℂ)) hA3 continuous_const hneg_cont]
        have hinner : ∀ t : ℝ,
            (∫ β in (-δ)..δ, (A3 β * Q27MaxCore.e (β * (-t))) * (1 : ℂ)) =
              ((2 * δ * Real.sinc (2 * Real.pi * δ * (h1_Φ P x₁ x₂ x₃ - t)) : ℝ) : ℂ) := by
          intro t
          have heq : ∀ β : ℝ, (A3 β * Q27MaxCore.e (β * (-t))) * (1 : ℂ) =
              Q27MaxCore.e (β * (h1_Φ P x₁ x₂ x₃ - t)) := fun β => by
            dsimp [A3, A2, A1, h1_Φ]
            rw [mul_one, ← h1_e_add, ← h1_e_add, ← h1_e_add, ← h1_e_add]
            congr 1; ring
          simp_rw [heq]
          exact h1_integral_e_symm_sinc δ (h1_Φ P x₁ x₂ x₃ - t) hδ_pos
        simp_rw [hinner]
        exact intervalIntegral.integral_ofReal
      rw [hstep3, intervalIntegral.integral_ofReal]
    rw [hstep2, intervalIntegral.integral_ofReal]
  rw [hstep1, intervalIntegral.integral_ofReal]

private noncomputable def h1_G1 (a b : ℝ) (g : ℝ → ℝ) (P : Q27MaxCore.QuadParams) (u : ℝ) : ℝ :=
  ∫ x₃ in a..b, g (u + P.trip4.f P.b₃ x₃)

private noncomputable def h1_G2 (a b : ℝ) (g : ℝ → ℝ) (P : Q27MaxCore.QuadParams) (v : ℝ) : ℝ :=
  ∫ x₂ in a..b, h1_G1 a b g P (v + P.trip.f P.b₂ x₂)

private theorem h1_triple_lower {a b c : ℝ} (hab : a ≤ b)
    {g : ℝ → ℝ} (hg : Continuous g) (P : Q27MaxCore.QuadParams)
    (hlow : ∀ x₁ ∈ Icc a b, ∀ x₂ ∈ Icc a b, ∀ x₃ ∈ Icc a b,
      c ≤ g (h1_Φ P x₁ x₂ x₃)) :
    c * (b - a) ^ 3 ≤
      ∫ x₁ in a..b, ∫ x₂ in a..b, ∫ x₃ in a..b, g (h1_Φ P x₁ x₂ x₃) := by
  have hf1 : Continuous (P.f P.b₁) := by unfold Q27MaxCore.QuadParams.f; fun_prop
  have hf2 : Continuous (P.trip.f P.b₂) := by unfold Q27MaxCore.QuadParams.f; fun_prop
  have hf3 : Continuous (P.trip4.f P.b₃) := by unfold Q27MaxCore.QuadParams.f; fun_prop
  have hG1 : Continuous (h1_G1 a b g P) := by
    unfold h1_G1
    exact h1_cont_paramR (fun u x₃ => g (u + P.trip4.f P.b₃ x₃))
      (hg.comp (continuous_fst.add (hf3.comp continuous_snd))) a b
  have hG2 : Continuous (h1_G2 a b g P) := by
    unfold h1_G2
    exact h1_cont_paramR (fun v x₂ => h1_G1 a b g P (v + P.trip.f P.b₂ x₂))
      (hG1.comp (continuous_fst.add (hf2.comp continuous_snd))) a b
  have hc1 : Continuous (fun x₁ : ℝ => ∫ x₂ in a..b, ∫ x₃ in a..b, g (h1_Φ P x₁ x₂ x₃)) := by
    have heq : (fun x₁ : ℝ => ∫ x₂ in a..b, ∫ x₃ in a..b, g (h1_Φ P x₁ x₂ x₃)) =
        fun x₁ : ℝ => h1_G2 a b g P ((P.c : ℝ) + P.f P.b₁ x₁) := by
      ext x₁; rfl
    rw [heq]
    exact hG2.comp (continuous_const.add hf1)
  have hlow3 : ∀ x₁ ∈ Icc a b, ∀ x₂ ∈ Icc a b,
      c * (b - a) ≤ ∫ x₃ in a..b, g (h1_Φ P x₁ x₂ x₃) := by
    intro x₁ hx₁ x₂ hx₂
    have hcont : Continuous (fun x₃ : ℝ => g (h1_Φ P x₁ x₂ x₃)) := by
      unfold h1_Φ
      exact hg.comp (continuous_const.add hf3)
    have hm := intervalIntegral.integral_mono_on (μ := volume) hab
      (intervalIntegrable_const (c := c))
      (hcont.intervalIntegrable a b)
      (fun x₃ hx₃ => hlow x₁ hx₁ x₂ hx₂ x₃ hx₃)
    rw [intervalIntegral.integral_const] at hm
    simp only [smul_eq_mul] at hm
    linarith
  have hlow2 : ∀ x₁ ∈ Icc a b,
      c * (b - a) ^ 2 ≤ ∫ x₂ in a..b, ∫ x₃ in a..b, g (h1_Φ P x₁ x₂ x₃) := by
    intro x₁ hx₁
    have hcont : Continuous (fun x₂ : ℝ => ∫ x₃ in a..b, g (h1_Φ P x₁ x₂ x₃)) := by
      have heq : (fun x₂ : ℝ => ∫ x₃ in a..b, g (h1_Φ P x₁ x₂ x₃)) =
          fun x₂ : ℝ => h1_G1 a b g P ((P.c : ℝ) + P.f P.b₁ x₁ + P.trip.f P.b₂ x₂) := by
        ext x₂; rfl
      rw [heq]
      exact hG1.comp (continuous_const.add hf2)
    have hm := intervalIntegral.integral_mono_on (μ := volume) hab
      (intervalIntegrable_const (c := c * (b - a)))
      (hcont.intervalIntegrable a b)
      (fun x₂ hx₂ => hlow3 x₁ hx₁ x₂ hx₂)
    rw [intervalIntegral.integral_const] at hm
    simp only [smul_eq_mul] at hm
    nlinarith
  have hm1 := intervalIntegral.integral_mono_on (μ := volume) hab
    (intervalIntegrable_const (c := c * (b - a) ^ 2))
    (hc1.intervalIntegrable a b)
    (fun x₁ hx₁ => hlow2 x₁ hx₁)
  rw [intervalIntegral.integral_const] at hm1
  simp only [smul_eq_mul] at hm1
  nlinarith

theorem archMain_real_and_lower (P : Q27MaxCore.QuadParams) :
    ∀ᶠ T : ℕ in Filter.atTop,
      (P.archMain T).im = 0 ∧ (1 / 5 : ℝ) * (T : ℝ) ^ 3 ≤ (P.archMain T).re := by
  let Bnat : ℕ := 4 * (P.b₁.natAbs + P.b₂.natAbs + P.b₃.natAbs)
  let T0 : ℕ := max 2 (Bnat)
  refine Filter.eventually_atTop.mpr ⟨T0, fun T hT => ?_⟩
  have hT2 : 2 ≤ T := (le_max_left 2 (Bnat)).trans hT
  have hTB : Bnat ≤ T := (le_max_right 2 (Bnat)).trans hT
  have hTR_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (zero_lt_two.trans_le hT2)
  have hL_ge1 : 1 ≤ Q27MaxCore.L T := by
    unfold Q27MaxCore.L
    have h4 : Real.exp 1 ≤ 2 * (T : ℝ) := by
      have h2T : (4 : ℝ) ≤ 2 * (T : ℝ) := by
        have : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT2
        linarith
      exact h1_exp_one_le_four.trans h2T
    have := Real.log_le_log (Real.exp_pos 1) h4
    rwa [Real.log_exp] at this
  have hL20_ge1 : 1 ≤ (Q27MaxCore.L T) ^ 20 := one_le_pow₀ hL_ge1
  let δ : ℝ := Q27MaxCore.Δ T
  have hδ_pos : 0 < δ := by
    dsimp [δ, Q27MaxCore.Δ]
    exact div_pos (lt_of_lt_of_le zero_lt_one hL20_ge1) (sq_pos_of_pos hTR_pos)
  let a : ℝ := (T : ℝ)
  let b : ℝ := 2 * (T : ℝ)
  have hab : a ≤ b := by dsimp [a, b]; linarith
  let D : ℝ := (P.lo T : ℝ)
  let U : ℝ := (P.hi T : ℝ)
  rw [h1_archMain_eq P T hδ_pos]
  refine ⟨Complex.ofReal_im _, ?_⟩
  rw [Complex.ofReal_re]
  have hK_low : ∀ x₁ ∈ Icc a b, ∀ x₂ ∈ Icc a b, ∀ x₃ ∈ Icc a b,
      (1 / 5 : ℝ) ≤ h1_K δ D U (h1_Φ P x₁ x₂ x₃) := by
    intro x₁ hx₁ x₂ hx₂ x₃ hx₃
    have hbnd := h1_box_bounds P T hTB hx₁ hx₂ hx₃
    have hΦ_ge : a ^ 2 / 4 ≤ h1_Φ P x₁ x₂ x₃ - D := hbnd.1
    have hU_sub_ge : a ^ 2 / 4 ≤ U - h1_Φ P x₁ x₂ x₃ := hbnd.2
    have hδa2 : 1 ≤ δ * a ^ 2 := by
      dsimp [δ, a, Q27MaxCore.Δ]
      rw [div_mul_cancel₀ _ (sq_pos_of_pos hTR_pos).ne']
      exact hL20_ge1
    have hv1 : Real.pi / 2 ≤ 2 * Real.pi * δ * (h1_Φ P x₁ x₂ x₃ - D) := by
      have h1 : δ * (a ^ 2 / 4) ≤ δ * (h1_Φ P x₁ x₂ x₃ - D) := mul_le_mul_of_nonneg_left hΦ_ge hδ_pos.le
      linarith only [mul_le_mul_of_nonneg_left hδa2 Real.pi_pos.le,
        mul_le_mul_of_nonneg_left h1 Real.pi_pos.le]
    have hv2 : Real.pi / 2 ≤ 2 * Real.pi * δ * (U - h1_Φ P x₁ x₂ x₃) := by
      have h1 : δ * (a ^ 2 / 4) ≤ δ * (U - h1_Φ P x₁ x₂ x₃) := mul_le_mul_of_nonneg_left hU_sub_ge hδ_pos.le
      linarith only [mul_le_mul_of_nonneg_left hδa2 Real.pi_pos.le,
        mul_le_mul_of_nonneg_left h1 Real.pi_pos.le]
    exact h1_kernel_lower hδ_pos hv1 hv2
  have htri := h1_triple_lower hab (h1_cont_K δ D U) P hK_low
  have hba : b - a = (T : ℝ) := by dsimp [a, b]; ring
  rw [hba] at htri
  exact htri

end Q27MaxTrack1
