import Conjectures.Tfc.Route252Part01.Regularity
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Complex.ExponentialBounds

open MeasureTheory Real Set Filter Topology
open scoped ENNReal Polynomial

namespace Route252Helpers

/-! ### Section 1: Exact Spectral-Physical Intertwining Identity for Ground States -/

lemma cf_W_eq_integral_u32 {u : X3 → ℝ} (hu32 : Integrable (fun y : X3 => |u y| ^ (3 / 2 : ℝ)))
    {W : FieldT} (hembed : ∀ x : X3, potentialFun u x = vfFun x * W (tpFun x)) (l : ℕ) :
    ((l : ℝ) + 1) * cfFun W l =
      (5 / (250 * Real.pi ^ 2)) * ∫ y : X3, vfFun y * UFun l (tpFun y) * |u y| ^ (3 / 2 : ℝ) := by
  have h1 := (integral_vf3_comp_tp (W.continuous.mul (continuous_U l))).2
  change ∫ x : X3, (vfFun x) ^ 3 * (W (tpFun x) * UFun l (tpFun x)) = 250 * Real.pi ^ 2 * cfFun W l at h1
  have hrew : (fun x : X3 => (vfFun x) ^ 3 * (W (tpFun x) * UFun l (tpFun x))) =
      fun x => (vfFun x) ^ 2 * UFun l (tpFun x) * potentialFun u x := by
    ext x; rw [hembed x]; ring
  rw [hrew] at h1
  -- Set up Fubini on F(x, y) = (vfFun x)^2 * UFun l (tpFun x) * KFun (x - y) * |u y|^(3/2)
  let F : X3 × X3 → ℝ := fun p =>
    (vfFun p.1) ^ 2 * UFun l (tpFun p.1) * KFun (p.1 - p.2) * |u p.2| ^ (3 / 2 : ℝ)
  have hF_meas : AEStronglyMeasurable F (volume.prod volume) := by
    have h1m : AEStronglyMeasurable (fun p : X3 × X3 => (vfFun p.1) ^ 2 * UFun l (tpFun p.1) * KFun (p.1 - p.2))
        (volume.prod volume) :=
      ((((continuous_vfFun.pow 2).comp continuous_fst).mul
        ((continuous_U l).comp (continuous_tpFun.comp continuous_fst))).measurable.mul
        (measurable_KFun.comp (measurable_fst.sub measurable_snd))).aestronglyMeasurable
    have h2m : AEStronglyMeasurable (fun p : X3 × X3 => |u p.2| ^ (3 / 2 : ℝ)) (volume.prod volume) :=
      hu32.aestronglyMeasurable.comp_snd
    exact h1m.mul h2m
  have hF_int : Integrable F (volume.prod volume) := by
    have hFx_meas : ∀ y : X3, Measurable (fun x : X3 => F (x, y)) := fun y =>
      ((((continuous_vfFun.pow 2).mul ((continuous_U l).comp continuous_tpFun)).measurable.mul
        (measurable_KFun.comp (measurable_id.sub (measurable_const (a := y))))).mul
        (measurable_const (a := |u y| ^ (3 / 2 : ℝ))))
    rw [integrable_prod_iff' hF_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards with y
      have hinty := (integral_K_vf2 y).1
      have hsym : Integrable (fun x : X3 => KFun (x - y) * (vfFun x) ^ 2) := by
        refine hinty.congr (Filter.Eventually.of_forall (fun x => ?_))
        dsimp only
        rw [← KFun_symm (y - x), neg_sub]
      refine ((hsym.const_mul (((l : ℝ) + 1) * |u y| ^ (3 / 2 : ℝ)))).mono' ?_ ?_
      · exact (hFx_meas y).aestronglyMeasurable
      · filter_upwards with x
        dsimp only [F]
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
          abs_of_nonneg (sq_nonneg (vfFun x)), abs_of_nonneg (KFun_nonneg _),
          abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        have hU := abs_U_le l (tpFun x)
        have hnn : 0 ≤ (vfFun x) ^ 2 * KFun (x - y) * |u y| ^ (3 / 2 : ℝ) := by
          exact mul_nonneg (mul_nonneg (sq_nonneg _) (KFun_nonneg _)) (Real.rpow_nonneg (abs_nonneg _) _)
        have hmul := mul_le_mul_of_nonneg_right hU hnn
        linarith [show |UFun l (tpFun x)| * ((vfFun x) ^ 2 * KFun (x - y) * |u y| ^ (3 / 2 : ℝ)) =
            (vfFun x) ^ 2 * |UFun l (tpFun x)| * KFun (x - y) * |u y| ^ (3 / 2 : ℝ) by ring,
          show ((l : ℝ) + 1) * ((vfFun x) ^ 2 * KFun (x - y) * |u y| ^ (3 / 2 : ℝ)) =
            ((l : ℝ) + 1) * |u y| ^ (3 / 2 : ℝ) * (KFun (x - y) * (vfFun x) ^ 2) by ring]
    · -- Integrability of y ↦ ∫ x, ‖F (x, y)‖ <= 5 * (l + 1) * |u y|^(3/2)
      have haesm_int : AEStronglyMeasurable (fun y : X3 => ∫ x : X3, ‖F (x, y)‖) volume := by
        have hG_sm : StronglyMeasurable (fun p : X3 × X3 =>
            ‖(vfFun p.1) ^ 2 * UFun l (tpFun p.1) * KFun (p.1 - p.2)‖) :=
          (((((continuous_vfFun.pow 2).comp continuous_fst).mul
            ((continuous_U l).comp (continuous_tpFun.comp continuous_fst))).measurable.mul
            (measurable_KFun.comp (measurable_fst.sub measurable_snd))).norm).stronglyMeasurable
        have hfact : (fun y : X3 => ∫ x : X3, ‖F (x, y)‖) =
            fun y => (∫ x : X3, ‖(vfFun x) ^ 2 * UFun l (tpFun x) * KFun (x - y)‖) * |u y| ^ (3 / 2 : ℝ) := by
          ext y
          have hpt_n : (fun x : X3 => ‖F (x, y)‖) =
              fun x => ‖(vfFun x) ^ 2 * UFun l (tpFun x) * KFun (x - y)‖ * |u y| ^ (3 / 2 : ℝ) := by
            ext x; dsimp only [F]
            rw [norm_mul, Real.norm_eq_abs (|u y| ^ (3 / 2 : ℝ)),
              abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
          rw [hpt_n, integral_mul_const]
        rw [hfact]
        exact hG_sm.integral_prod_left'.aestronglyMeasurable.mul hu32.aestronglyMeasurable
      refine (hu32.const_mul (5 * ((l : ℝ) + 1))).mono' haesm_int ?_
      filter_upwards with y
      have hnn_int : 0 ≤ ∫ x : X3, ‖F (x, y)‖ := integral_nonneg (fun _ => norm_nonneg _)
      rw [Real.norm_eq_abs, abs_of_nonneg hnn_int]
      have hpt : ∀ x : X3, ‖F (x, y)‖ ≤ (((l : ℝ) + 1) * |u y| ^ (3 / 2 : ℝ)) * (KFun (y - x) * (vfFun x) ^ 2) := by
        intro x
        dsimp only [F]
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
          abs_of_nonneg (sq_nonneg _), abs_of_nonneg (KFun_nonneg _),
          abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), ← KFun_symm (x - y), neg_sub]
        have hU := abs_U_le l (tpFun x)
        have hnn : 0 ≤ KFun (y - x) * (vfFun x) ^ 2 * |u y| ^ (3 / 2 : ℝ) :=
          mul_nonneg (mul_nonneg (KFun_nonneg _) (sq_nonneg _)) (Real.rpow_nonneg (abs_nonneg _) _)
        have hmul := mul_le_mul_of_nonneg_right hU hnn
        linarith [show |UFun l (tpFun x)| * (KFun (y - x) * (vfFun x) ^ 2 * |u y| ^ (3 / 2 : ℝ)) =
            (vfFun x) ^ 2 * |UFun l (tpFun x)| * KFun (y - x) * |u y| ^ (3 / 2 : ℝ) by ring,
          show ((l : ℝ) + 1) * (KFun (y - x) * (vfFun x) ^ 2 * |u y| ^ (3 / 2 : ℝ)) =
            ((l : ℝ) + 1) * |u y| ^ (3 / 2 : ℝ) * (KFun (y - x) * (vfFun x) ^ 2) by ring]
      have hint_x : Integrable (fun x : X3 => ‖F (x, y)‖) := by
        refine ((integral_K_vf2 y).1.const_mul (((l : ℝ) + 1) * |u y| ^ (3 / 2 : ℝ))).mono'
          (hFx_meas y).norm.aestronglyMeasurable ?_
        filter_upwards with x
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        exact hpt x
      calc
        ∫ x : X3, ‖F (x, y)‖
          ≤ ∫ x : X3, (((l : ℝ) + 1) * |u y| ^ (3 / 2 : ℝ)) * (KFun (y - x) * (vfFun x) ^ 2) :=
            integral_mono hint_x ((integral_K_vf2 y).1.const_mul _) hpt
        _ = (((l : ℝ) + 1) * |u y| ^ (3 / 2 : ℝ)) * (5 * vfFun y) := by
            rw [integral_const_mul, (integral_K_vf2 y).2]
        _ ≤ 5 * ((l : ℝ) + 1) * |u y| ^ (3 / 2 : ℝ) := by
            have hle1 := vfFun_le_one y
            have hnn : 0 ≤ 5 * ((l : ℝ) + 1) * |u y| ^ (3 / 2 : ℝ) :=
              mul_nonneg (by positivity) (Real.rpow_nonneg (abs_nonneg _) _)
            nlinarith [show (((l : ℝ) + 1) * |u y| ^ (3 / 2 : ℝ)) * (5 * vfFun y) =
              (5 * ((l : ℝ) + 1) * |u y| ^ (3 / 2 : ℝ)) * vfFun y by ring]
  have hpull : ∫ x : X3, (vfFun x) ^ 2 * UFun l (tpFun x) * potentialFun u x =
      ∫ x : X3, ∫ y : X3, F (x, y) := by
    refine integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
    dsimp only [potentialFun, F]
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun y => by ring))
  rw [hpull, integral_integral_swap hF_int] at h1
  -- Evaluate inner x-integral for a.e. y (y ≠ 0) via integral_K_vf2_U
  have heval_y : ∀ᵐ y : X3 ∂volume,
      ∫ x : X3, F (x, y) = (5 / ((l : ℝ) + 1)) * (vfFun y * UFun l (tpFun y) * |u y| ^ (3 / 2 : ℝ)) := by
    have hne0 : ∀ᵐ y : X3 ∂volume, y ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hne0] with y hy0
    have hrew_x : (fun x : X3 => F (x, y)) =
        fun x => (KFun (y - x) * (vfFun x) ^ 2 * UFun l (tpFun x)) * |u y| ^ (3 / 2 : ℝ) := by
      ext x; dsimp only [F]; rw [← KFun_symm (x - y), neg_sub]; ring
    rw [hrew_x, integral_mul_const, (integral_K_vf2_U l hy0).2]
    ring
  rw [integral_congr_ae heval_y, integral_const_mul] at h1
  have hl_ne : (l : ℝ) + 1 ≠ 0 := by positivity
  have hpi_ne : 250 * Real.pi ^ 2 ≠ 0 := by positivity
  have hmul : ((l : ℝ) + 1) * (250 * Real.pi ^ 2 * cfFun W l) =
      5 * ∫ y : X3, vfFun y * UFun l (tpFun y) * |u y| ^ (3 / 2 : ℝ) := by
    rw [← h1]; field_simp [hl_ne]
  calc
    ((l : ℝ) + 1) * cfFun W l
      = ((l : ℝ) + 1) * (250 * Real.pi ^ 2 * cfFun W l) / (250 * Real.pi ^ 2) := by
        field_simp [hpi_ne]
    _ = (5 * ∫ y : X3, vfFun y * UFun l (tpFun y) * |u y| ^ (3 / 2 : ℝ)) / (250 * Real.pi ^ 2) := by
        rw [hmul]
    _ = 5 / (250 * Real.pi ^ 2) * ∫ y : X3, vfFun y * UFun l (tpFun y) * |u y| ^ (3 / 2 : ℝ) := by
        ring

/-! ### Section 2: Elementary Real Holder (4/3, 4) Bound on ℝ³ -/

lemma young_3_1 {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x ^ 3 * y ≤ (3 / 4 : ℝ) * x ^ 4 + (1 / 4 : ℝ) * y ^ 4 := by
  have h : 0 ≤ (x - y) ^ 2 * (3 * x ^ 2 + 2 * x * y + y ^ 2) :=
    mul_nonneg (sq_nonneg _) (by nlinarith [sq_nonneg x, sq_nonneg y])
  nlinarith


/-! ### Section 3: Explicit Trial Function w(x) = (vfFun (lam⁻¹ • x))^4 and Upper Bound on E u -/

lemma UFun_two (t : ISet) : UFun 2 t = 4 * t.val ^ 2 - 1 := by
  dsimp only [UFun]
  have h := Polynomial.Chebyshev.U_add_two ℝ (0 : ℤ)
  have h0 : (0 : ℤ) + 2 = (2 : ℕ) := rfl
  have h1 : (0 : ℤ) + 1 = (1 : ℕ) := rfl
  rw [← h0, h, h1]
  simp [Polynomial.Chebyshev.U_zero, Polynomial.Chebyshev.U_one]
  ring

lemma UFun_succ_succ (n : ℕ) (t : ISet) :
    UFun (n + 2) t = 2 * t.val * UFun (n + 1) t - UFun n t := by
  dsimp only [UFun]
  have h := Polynomial.Chebyshev.U_add_two ℝ (n : ℤ)
  have h2 : ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 := by push_cast; ring
  have h1 : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; ring
  rw [h2, h1, h]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]

lemma UFun_three (t : ISet) : UFun 3 t = 8 * t.val ^ 3 - 4 * t.val := by
  rw [UFun_succ_succ 1, UFun_two, UFun_one]; ring

lemma UFun_four (t : ISet) : UFun 4 t = 16 * t.val ^ 4 - 12 * t.val ^ 2 + 1 := by
  rw [UFun_succ_succ 2, UFun_three, UFun_two]; ring

lemma UFun_five (t : ISet) : UFun 5 t = 32 * t.val ^ 5 - 32 * t.val ^ 3 + 6 * t.val := by
  rw [UFun_succ_succ 3, UFun_four, UFun_three]; ring

lemma UFun_six (t : ISet) : UFun 6 t = 64 * t.val ^ 6 - 80 * t.val ^ 4 + 24 * t.val ^ 2 - 1 := by
  rw [UFun_succ_succ 4, UFun_five, UFun_four]; ring

lemma UFun_seven (t : ISet) : UFun 7 t = 128 * t.val ^ 7 - 192 * t.val ^ 5 + 80 * t.val ^ 3 - 8 * t.val := by
  rw [UFun_succ_succ 5, UFun_six, UFun_five]; ring

lemma vFun_pow4_cheb (t : ISet) :
    (vFun t) ^ 4 =
      (21 / 128 : ℝ) * UFun 0 t + (3 / 16 : ℝ) * UFun 1 t + (27 / 256 : ℝ) * UFun 2 t +
      (1 / 32 : ℝ) * UFun 3 t + (1 / 256 : ℝ) * UFun 4 t := by
  rw [UFun_zero, UFun_one, UFun_two, UFun_three, UFun_four]
  dsimp only [vFun]; ring

lemma vFun_pow6_cheb (t : ISet) :
    (vFun t) ^ 6 =
      (429 / 4096 : ℝ) * UFun 0 t + (143 / 1024 : ℝ) * UFun 1 t + (429 / 4096 : ℝ) * UFun 2 t +
      (13 / 256 : ℝ) * UFun 3 t + (65 / 4096 : ℝ) * UFun 4 t + (3 / 1024 : ℝ) * UFun 5 t +
      (1 / 4096 : ℝ) * UFun 6 t := by
  rw [UFun_zero, UFun_one, UFun_two, UFun_three, UFun_four, UFun_five, UFun_six]
  dsimp only [vFun]; ring

lemma vFun_pow7_cheb (t : ISet) :
    (vFun t) ^ 7 =
      (715 / 8192 : ℝ) * UFun 0 t + (1001 / 8192 : ℝ) * UFun 1 t + (819 / 8192 : ℝ) * UFun 2 t +
      (455 / 8192 : ℝ) * UFun 3 t + (175 / 8192 : ℝ) * UFun 4 t + (45 / 8192 : ℝ) * UFun 5 t +
      (7 / 8192 : ℝ) * UFun 6 t + (1 / 16384 : ℝ) * UFun 7 t := by
  rw [UFun_zero, UFun_one, UFun_two, UFun_three, UFun_four, UFun_five, UFun_six, UFun_seven]
  dsimp only [vFun]; ring

lemma inner_cheb_poly {N : ℕ} (a b : Fin N → ℝ) :
    ∫ t, (∑ i : Fin N, a i * UFun i t) * (∑ j : Fin N, b j * UFun j t) ∂mu =
      ∑ i : Fin N, a i * b i := by
  have hrew : (fun t => (∑ i : Fin N, a i * UFun i t) * (∑ j : Fin N, b j * UFun j t)) =
      fun t => ∑ i : Fin N, ∑ j : Fin N, (a i * b j) * (UFun i t * UFun j t) := by
    ext t; rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => by ring)
  have hcont_ij : ∀ i j : Fin N, Continuous (fun t : ISet => (a i * b j) * (UFun i t * UFun j t)) :=
    fun i j => continuous_const.mul ((continuous_U i.val).mul (continuous_U j.val))
  rw [hrew, integral_finsetSum _ (fun i _ => integrable_mu_of_continuous (continuous_finsetSum _ (fun j _ => hcont_ij i j)))]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [integral_finsetSum _ (fun j _ => integrable_mu_of_continuous (hcont_ij i j))]
  have hterm : ∀ j : Fin N, ∫ t, (a i * b j) * (UFun i t * UFun j t) ∂mu =
      if j = i then a i * b i else 0 := by
    intro j
    rw [integral_const_mul]
    change (a i * b j) * cfFun (UFun i.val) j.val = _
    rw [cf_U i.val j.val]
    by_cases hji : j = i
    · subst hji; simp
    · have hne : j.val ≠ i.val := fun h => hji (Fin.ext h)
      simp [hji, hne]
  simp_rw [hterm]
  simp

lemma integral_vFun_pow5 : ∫ t, (vFun t) ^ 5 ∂mu = 33 / 256 := by
  let a : Fin 5 → ℝ := ![1 / 2, 1 / 4, 0, 0, 0]
  let b : Fin 5 → ℝ := ![21 / 128, 3 / 16, 27 / 256, 1 / 32, 1 / 256]
  have hfn : (fun t => (vFun t) ^ 5) =
      fun t => (∑ i : Fin 5, a i * UFun i t) * (∑ j : Fin 5, b j * UFun j t) := by
    ext t
    have hv1 : ∑ i : Fin 5, a i * UFun i t = vFun t := by
      rw [Fin.sum_univ_five]; dsimp only [a]; simp [vFun_eq_cheb]
    have hv4 : ∑ j : Fin 5, b j * UFun j t = (vFun t) ^ 4 := by
      rw [Fin.sum_univ_five]; dsimp only [b]; simp [vFun_pow4_cheb]
    rw [hv1, hv4]; ring
  rw [hfn, inner_cheb_poly, Fin.sum_univ_five]
  dsimp only [a, b]; norm_num

lemma integral_vFun_pow13 : ∫ t, (vFun t) ^ 13 ∂mu = 334305 / 8388608 := by
  let a : Fin 8 → ℝ := ![429 / 4096, 143 / 1024, 429 / 4096, 13 / 256, 65 / 4096, 3 / 1024, 1 / 4096, 0]
  let b : Fin 8 → ℝ := ![715 / 8192, 1001 / 8192, 819 / 8192, 455 / 8192, 175 / 8192, 45 / 8192, 7 / 8192, 1 / 16384]
  have hfn : (fun t => (vFun t) ^ 13) =
      fun t => (∑ i : Fin 8, a i * UFun i t) * (∑ j : Fin 8, b j * UFun j t) := by
    ext t
    have hv6 : ∑ i : Fin 8, a i * UFun i t = (vFun t) ^ 6 := by
      rw [Fin.sum_univ_eight]; dsimp only [a]; simp [vFun_pow6_cheb]
    have hv7 : ∑ j : Fin 8, b j * UFun j t = (vFun t) ^ 7 := by
      rw [Fin.sum_univ_eight]; dsimp only [b]; simp [vFun_pow7_cheb]
    rw [hv6, hv7]; ring
  rw [hfn, inner_cheb_poly, Fin.sum_univ_eight]
  dsimp only [a, b]; norm_num

/-- Explicit admissible trial function w(x) = (vfFun (lam⁻¹ • x))^4 with P w = 0 and
    7 * E w / (250 π^2) < 431 / 10000 < capVal. -/
theorem exists_admissible_trial_le :
    ∃ w : X3 → ℝ,
      MemLp w 2 volume ∧ MemLp w (ENNReal.ofReal 4) volume ∧
      ¬ (w =ᵐ[volume] (fun _ => 0)) ∧
      ((3 : ℝ) * ((∫ x : X3, |w x| ^ (2 : ℕ)) / 2 + (∫ x : X3, |w x| ^ (4 : ℝ)) / 4) -
        ((3 : ℝ) + 1) * (∫ x : X3, potentialFun w x * |w x| ^ (3 / 2 : ℝ)) / (2 * (3 / 2 : ℝ)) = 0) ∧
      (7 : ℝ) * (((∫ x : X3, |w x| ^ (2 : ℕ)) / 2 + (∫ x : X3, |w x| ^ (4 : ℝ)) / 4) -
        (∫ x : X3, potentialFun w x * |w x| ^ (3 / 2 : ℝ)) / (2 * (3 / 2 : ℝ))) / (250 * Real.pi ^ 2) <
        431 / 10000 := by
  let w0 : X3 → ℝ := fun x => (vfFun x) ^ 4
  -- Step 1: Compute A(w0), B(w0), potentialFun w0, D(w0)
  have hw0_A : Integrable (fun x : X3 => |w0 x| ^ (2 : ℕ)) ∧
      ∫ x : X3, |w0 x| ^ (2 : ℕ) = 250 * Real.pi ^ 2 * (33 / 256 : ℝ) := by
    have hpull := integral_vf3_comp_tp (F := fun t : ISet => (vFun t) ^ 5) (continuous_vFun.pow 5)
    have hrew : (fun x : X3 => |w0 x| ^ (2 : ℕ)) = fun x => (vfFun x) ^ 3 * (vFun (tpFun x)) ^ 5 := by
      ext x; dsimp only [w0]
      rw [abs_of_pos (pow_pos (vfFun_pos x) 4), vFun_tpFun x]; ring
    rw [hrew, hpull.2, integral_vFun_pow5]
    exact ⟨hpull.1, rfl⟩
  have hw0_B : Integrable (fun x : X3 => |w0 x| ^ (4 : ℝ)) ∧
      ∫ x : X3, |w0 x| ^ (4 : ℝ) = 250 * Real.pi ^ 2 * (334305 / 8388608 : ℝ) := by
    have hpull := integral_vf3_comp_tp (F := fun t : ISet => (vFun t) ^ 13) (continuous_vFun.pow 13)
    have hrew : (fun x : X3 => |w0 x| ^ (4 : ℝ)) = fun x => (vfFun x) ^ 3 * (vFun (tpFun x)) ^ 13 := by
      ext x; dsimp only [w0]
      rw [abs_of_pos (pow_pos (vfFun_pos x) 4), vFun_tpFun x,
        show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
    rw [hrew, hpull.2, integral_vFun_pow13]
    exact ⟨hpull.1, rfl⟩
  let c4 : Fin 5 → ℝ := ![21 / 128, 3 / 16, 27 / 256, 1 / 32, 1 / 256]
  have hw0_pot : ∀ x : X3, x ≠ 0 →
      potentialFun w0 x = vfFun x * ∑ i : Fin 5, (5 / ((i.val : ℝ) + 1) * c4 i) * UFun i (tpFun x) := by
    intro x hx
    dsimp only [potentialFun]
    have hrew : (fun y : X3 => KFun (x - y) * |w0 y| ^ (3 / 2 : ℝ)) =
        fun y => ∑ i : Fin 5, c4 i * (KFun (x - y) * (vfFun y) ^ 2 * UFun i (tpFun y)) := by
      ext y; dsimp only [w0]
      have h32 : |(vfFun y) ^ 4| ^ (3 / 2 : ℝ) = (vfFun y) ^ 6 := by
        rw [abs_of_pos (pow_pos (vfFun_pos y) 4), ← Real.rpow_natCast (vfFun y) 4,
          ← Real.rpow_mul (vfFun_pos y).le]
        norm_num
      rw [h32]
      have hv4 : (vfFun y) ^ 4 = ∑ i : Fin 5, c4 i * UFun i (tpFun y) := by
        rw [Fin.sum_univ_five, ← vFun_tpFun y]; dsimp only [c4]; simp [vFun_pow4_cheb]
      calc KFun (x - y) * (vfFun y) ^ 6
          = KFun (x - y) * (vfFun y) ^ 2 * (vfFun y) ^ 4 := by ring
        _ = KFun (x - y) * (vfFun y) ^ 2 * ∑ i : Fin 5, c4 i * UFun i (tpFun y) := by rw [hv4]
        _ = ∑ i : Fin 5, c4 i * (KFun (x - y) * (vfFun y) ^ 2 * UFun i (tpFun y)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ => by ring)
    rw [hrew, integral_finsetSum _ (fun i _ => (integral_K_vf2_U i.val hx).1.const_mul _)]
    simp_rw [integral_const_mul, (integral_K_vf2_U _ hx).2]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => by ring)
  have hw0_D : ∫ x : X3, potentialFun w0 x * |w0 x| ^ (3 / 2 : ℝ) = 250 * Real.pi ^ 2 * (3969 / 16384 : ℝ) := by
    let G : ISet → ℝ := fun t => (∑ i : Fin 5, (5 / ((i.val : ℝ) + 1) * c4 i) * UFun i t) * (∑ j : Fin 5, c4 j * UFun j t)
    have hG_cont : Continuous G :=
      (continuous_finsetSum _ (fun (i : Fin 5) _ => continuous_const.mul (continuous_U i.val))).mul
        (continuous_finsetSum _ (fun (j : Fin 5) _ => continuous_const.mul (continuous_U j.val)))
    have hpull := (integral_vf3_comp_tp hG_cont).2
    have hae : ∀ᵐ x : X3 ∂volume,
        potentialFun w0 x * |w0 x| ^ (3 / 2 : ℝ) = (vfFun x) ^ 3 * G (tpFun x) := by
      have hne0 : ∀ᵐ x : X3 ∂volume, x ≠ 0 := by rw [ae_iff]; simp
      filter_upwards [hne0] with x hx
      rw [hw0_pot x hx]
      have h32 : |w0 x| ^ (3 / 2 : ℝ) = (vfFun x) ^ 6 := by
        dsimp only [w0]
        rw [abs_of_pos (pow_pos (vfFun_pos x) 4), ← Real.rpow_natCast (vfFun x) 4,
          ← Real.rpow_mul (vfFun_pos x).le]
        norm_num
      have hv4 : (vfFun x) ^ 4 = ∑ j : Fin 5, c4 j * UFun j (tpFun x) := by
        rw [Fin.sum_univ_five, ← vFun_tpFun x]; dsimp only [c4]; simp [vFun_pow4_cheb]
      rw [h32]
      dsimp only [G]
      calc vfFun x * (∑ i : Fin 5, 5 / ((i.val : ℝ) + 1) * c4 i * UFun i (tpFun x)) * (vfFun x) ^ 6
          = (vfFun x) ^ 3 * ((∑ i : Fin 5, 5 / ((i.val : ℝ) + 1) * c4 i * UFun i (tpFun x)) * (vfFun x) ^ 4) := by ring
        _ = (vfFun x) ^ 3 * ((∑ i : Fin 5, 5 / ((i.val : ℝ) + 1) * c4 i * UFun i (tpFun x)) *
            ∑ j : Fin 5, c4 j * UFun j (tpFun x)) := by rw [hv4]
    rw [integral_congr_ae hae, hpull]
    have hG_int : ∫ t, G t ∂mu = 3969 / 16384 := by
      dsimp only [G]
      rw [inner_cheb_poly, Fin.sum_univ_five]
      dsimp only [c4]; norm_num
    rw [hG_int]
  -- Step 2: Scale w(x) = w0 (lam⁻¹ • x) with lam = 832331 / 1204224
  set lam : ℝ := 832331 / 1204224
  have hlam_pos : 0 < lam := by dsimp only [lam]; norm_num
  let w : X3 → ℝ := fun x => w0 (lam⁻¹ • x)
  have hfinrank : Module.finrank ℝ X3 = 3 := by
    simp [X3]
  have hw_A : ∫ x : X3, |w x| ^ (2 : ℕ) = lam ^ 3 * (250 * Real.pi ^ 2 * (33 / 256 : ℝ)) := by
    change ∫ x : X3, (fun z => |w0 z| ^ (2 : ℕ)) (lam⁻¹ • x) = _
    rw [Measure.integral_comp_inv_smul_of_nonneg volume (fun z => |w0 z| ^ (2 : ℕ)) hlam_pos.le,
      hfinrank, smul_eq_mul, hw0_A.2]
  have hw_B : ∫ x : X3, |w x| ^ (4 : ℝ) = lam ^ 3 * (250 * Real.pi ^ 2 * (334305 / 8388608 : ℝ)) := by
    change ∫ x : X3, (fun z => |w0 z| ^ (4 : ℝ)) (lam⁻¹ • x) = _
    rw [Measure.integral_comp_inv_smul_of_nonneg volume (fun z => |w0 z| ^ (4 : ℝ)) hlam_pos.le,
      hfinrank, smul_eq_mul, hw0_B.2]
  have hw_pot : ∀ x : X3, potentialFun w x = lam * potentialFun w0 (lam⁻¹ • x) := by
    intro x
    dsimp only [potentialFun, w]
    have hrew : (fun y : X3 => KFun (x - y) * |w0 (lam⁻¹ • y)| ^ (3 / 2 : ℝ)) =
        fun y => (fun z : X3 => lam ^ (-2 : ℝ) * (KFun (lam⁻¹ • x - z) * |w0 z| ^ (3 / 2 : ℝ))) (lam⁻¹ • y) := by
      ext y
      have hK_sc : KFun (x - y) = lam ^ (-2 : ℝ) * KFun (lam⁻¹ • x - lam⁻¹ • y) := by
        have hsub : lam⁻¹ • x - lam⁻¹ • y = lam⁻¹ • (x - y) := (smul_sub _ _ _).symm
        rw [hsub]
        by_cases hxy : x - y = 0
        · simp [hxy, KFun]
        · have hne : lam⁻¹ • (x - y) ≠ 0 := smul_ne_zero (inv_ne_zero hlam_pos.ne') hxy
          rw [KFun_eq hxy, KFun_eq hne, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hlam_pos),
            Real.rpow_neg hlam_pos.le]
          norm_cast
          field_simp [hlam_pos.ne', Real.pi_pos.ne', (norm_pos_iff.mpr hxy).ne']
      rw [hK_sc]; ring
    rw [hrew, Measure.integral_comp_inv_smul_of_nonneg volume
        (fun z : X3 => lam ^ (-2 : ℝ) * (KFun (lam⁻¹ • x - z) * |w0 z| ^ (3 / 2 : ℝ))) hlam_pos.le,
      hfinrank, smul_eq_mul, integral_const_mul, ← mul_assoc]
    congr 1
    rw [Real.rpow_neg hlam_pos.le]
    norm_cast; field_simp [hlam_pos.ne']
  have hw_D : ∫ x : X3, potentialFun w x * |w x| ^ (3 / 2 : ℝ) = lam ^ 4 * (250 * Real.pi ^ 2 * (3969 / 16384 : ℝ)) := by
    have hrew : (fun x : X3 => potentialFun w x * |w x| ^ (3 / 2 : ℝ)) =
        fun x => lam * (fun z : X3 => potentialFun w0 z * |w0 z| ^ (3 / 2 : ℝ)) (lam⁻¹ • x) := by
      ext x; rw [hw_pot x]; dsimp only [w]; ring
    rw [hrew, integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume
        (fun z : X3 => potentialFun w0 z * |w0 z| ^ (3 / 2 : ℝ)) hlam_pos.le,
      hfinrank, smul_eq_mul, hw0_D]
    ring
  -- Check MemLp w 2, MemLp w 4, w ≠ 0 a.e., P w = 0, and 7 * E w / (250 π^2) < 431 / 10000
  have hw_cont : Continuous w := (continuous_vfFun.pow 4).comp (continuous_const_smul lam⁻¹)
  have hw_mem2 : MemLp w 2 volume := by
    have hcomp : Integrable (fun x : X3 => (fun z => |w0 z| ^ (2 : ℕ)) (lam⁻¹ • x)) :=
      hw0_A.1.comp_smul (inv_ne_zero hlam_pos.ne')
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hw_cont.aestronglyMeasurable,
      ENNReal.toReal_ofNat]
    have hlt : ∫⁻ x : X3, ‖w x‖ₑ ^ (2 : ℝ) < ∞ := by
      have heq : ∫⁻ x : X3, ‖w x‖ₑ ^ (2 : ℝ) = ∫⁻ x : X3, ‖|w x| ^ (2 : ℕ)‖ₑ := by
        refine lintegral_congr (fun x => ?_)
        have hwx_nn : 0 ≤ w x := pow_nonneg (vfFun_pos _).le 4
        rw [Real.eNorm_eq_ofReal hwx_nn, ENNReal.ofReal_rpow_of_nonneg hwx_nn (by norm_num),
          Real.rpow_two, abs_of_nonneg hwx_nn, Real.eNorm_eq_ofReal (sq_nonneg _)]
      rw [heq]; exact hcomp.2
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hlt.ne
  have hw_mem4 : MemLp w (ENNReal.ofReal 4) volume := by
    have hcomp : Integrable (fun x : X3 => (fun z => |w0 z| ^ (4 : ℝ)) (lam⁻¹ • x)) :=
      hw0_B.1.comp_smul (inv_ne_zero hlam_pos.ne')
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofReal_ne_top hw_cont.aestronglyMeasurable,
      ENNReal.toReal_ofReal (by norm_num)]
    have hlt : ∫⁻ x : X3, ‖w x‖ₑ ^ (4 : ℝ) < ∞ := by
      have heq : ∫⁻ x : X3, ‖w x‖ₑ ^ (4 : ℝ) = ∫⁻ x : X3, ‖|w x| ^ (4 : ℝ)‖ₑ := by
        refine lintegral_congr (fun x => ?_)
        have hwx_nn : 0 ≤ w x := pow_nonneg (vfFun_pos _).le 4
        rw [Real.eNorm_eq_ofReal hwx_nn, ENNReal.ofReal_rpow_of_nonneg hwx_nn (by norm_num),
          abs_of_nonneg hwx_nn, Real.eNorm_eq_ofReal (Real.rpow_nonneg hwx_nn _)]
      rw [heq]; exact hcomp.2
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hlt.ne
  have hw_nz : ¬ (w =ᵐ[volume] (fun _ => 0)) := by
    intro h0
    have hA0 : ∫ x : X3, |w x| ^ (2 : ℕ) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [h0] with x hx; simp [hx]
    rw [hw_A] at hA0
    have hpos : 0 < lam ^ 3 * (250 * Real.pi ^ 2 * (33 / 256 : ℝ)) := by positivity
    linarith
  refine ⟨w, hw_mem2, hw_mem4, hw_nz, ?_, ?_⟩
  · rw [hw_A, hw_B, hw_D]
    dsimp only [lam]
    ring
  · rw [hw_A, hw_B, hw_D]
    have hpi_ne : 250 * Real.pi ^ 2 ≠ 0 := by positivity
    have hsimp : (7 : ℝ) * ((lam ^ 3 * (250 * Real.pi ^ 2 * (33 / 256 : ℝ)) / 2 +
        lam ^ 3 * (250 * Real.pi ^ 2 * (334305 / 8388608 : ℝ)) / 4) -
        lam ^ 4 * (250 * Real.pi ^ 2 * (3969 / 16384 : ℝ)) / (2 * (3 / 2 : ℝ))) / (250 * Real.pi ^ 2) =
        7 * ((lam ^ 3 * (33 / 256 : ℝ) / 2 + lam ^ 3 * (334305 / 8388608 : ℝ) / 4) -
          lam ^ 4 * (3969 / 16384 : ℝ) / (2 * (3 / 2 : ℝ))) := by
      field_simp [hpi_ne]
    rw [hsimp]
    dsimp only [lam]
    norm_num



/-! ### Section 4: Quartic Log-Ratio Lintegral Bound and Pointwise Potential Decay -/

lemma log_le_rpow_div_exp {u : ℝ} (hu : 0 < u) :
    Real.log u ≤ (16 / (3 * Real.exp 1)) * u ^ (3 / 16 : ℝ) := by
  have hpos : 0 < u ^ (3 / 16 : ℝ) / Real.exp 1 :=
    div_pos (Real.rpow_pos_of_pos hu _) (Real.exp_pos 1)
  have h1 := Real.log_le_sub_one_of_pos hpos
  rw [Real.log_div (Real.rpow_pos_of_pos hu _).ne' (Real.exp_pos 1).ne',
    Real.log_rpow hu, Real.log_exp] at h1
  have h2 : (3 / 16 : ℝ) * Real.log u ≤ u ^ (3 / 16 : ℝ) / Real.exp 1 := by linarith
  have h3 := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 16 / 3)
  have hL : (16 / 3 : ℝ) * ((3 / 16 : ℝ) * Real.log u) = Real.log u := by ring
  have hR : (16 / 3 : ℝ) * (u ^ (3 / 16 : ℝ) / Real.exp 1) =
      (16 / (3 * Real.exp 1)) * u ^ (3 / 16 : ℝ) := by ring
  linarith

lemma lintegral_log_ratio_quartic_unit :
    ∫⁻ x in Ioo (0 : ℝ) 1,
      ENNReal.ofReal (x ^ (-2 : ℝ) * (Real.log ((1 + x) / (1 - x))) ^ 4) ≤
      ENNReal.ofReal 232 := by
  let f : ℝ → ℝ≥0∞ := fun x =>
    ENNReal.ofReal (x ^ (-2 : ℝ) * (Real.log ((1 + x) / (1 - x))) ^ 4)
  have hsplit : Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) (3 / 5) ∪ Ico (3 / 5 : ℝ) 1 := by
    ext x; simp only [mem_Ioo, mem_union, mem_Ico]
    constructor
    · rintro ⟨h0, h1⟩
      rcases lt_or_ge x (3 / 5 : ℝ) with h | h
      · exact Or.inl ⟨h0, h⟩
      · exact Or.inr ⟨h, h1⟩
    · rintro (⟨h0, h⟩ | ⟨h, h1⟩)
      · exact ⟨h0, by linarith⟩
      · exact ⟨by linarith, h1⟩
  have hdisj : Disjoint (Ioo (0 : ℝ) (3 / 5)) (Ico (3 / 5 : ℝ) 1) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    linarith [hx1.2, hx2.1]
  have hsum : ∫⁻ x in Ioo (0 : ℝ) 1, f x =
      (∫⁻ x in Ioo (0 : ℝ) (3 / 5), f x) + ∫⁻ x in Ioo (3 / 5 : ℝ) 1, f x := by
    rw [hsplit, lintegral_union measurableSet_Ico hdisj,
      setLIntegral_congr Ioo_ae_eq_Ico.symm]
  -- Part 1: on Ioo 0 (3/5), log((1+x)/(1-x)) <= (7/2)*x, so f x <= (7/2)^4 * x^2
  have hpart1 : ∫⁻ x in Ioo (0 : ℝ) (3 / 5), f x ≤ ENNReal.ofReal (21609 / 2000) := by
    have hpt : ∀ x ∈ Ioo (0 : ℝ) (3 / 5),
        f x ≤ ENNReal.ofReal ((7 / 2 : ℝ) ^ 4 * x ^ 2) := by
      intro x hx
      have hx0 : 0 < x := hx.1
      have hx35 : x < 3 / 5 := hx.2
      have h1mx : 0 < 1 - x := by linarith
      have hratio_ge : 1 ≤ (1 + x) / (1 - x) := by
        rw [one_le_div h1mx]; linarith
      have hlog_nn : 0 ≤ Real.log ((1 + x) / (1 - x)) := Real.log_nonneg hratio_ge
      have hlog_le : Real.log ((1 + x) / (1 - x)) ≤ (7 / 2 : ℝ) * x := by
        have hdecomp : (1 + x) / (1 - x) = (1 + x) * (1 + x / (1 - x)) := by
          field_simp [h1mx.ne']; ring
        have h1px : 0 < 1 + x := by linarith
        have h2p : 0 < 1 + x / (1 - x) := by positivity
        rw [hdecomp, Real.log_mul h1px.ne' h2p.ne']
        have hl1 : Real.log (1 + x) ≤ x := by linarith [Real.log_le_sub_one_of_pos h1px]
        have hl2 : Real.log (1 + x / (1 - x)) ≤ x / (1 - x) := by
          linarith [Real.log_le_sub_one_of_pos h2p]
        have hfrac : x / (1 - x) ≤ (5 / 2 : ℝ) * x := by
          rw [div_le_iff₀ h1mx]; nlinarith
        linarith
      apply ENNReal.ofReal_le_ofReal
      have hx2 : x ^ (-2 : ℝ) = (x ^ 2)⁻¹ := by
        rw [Real.rpow_neg hx0.le]; norm_cast
      rw [hx2]
      have hpow4 : (Real.log ((1 + x) / (1 - x))) ^ 4 ≤ ((7 / 2 : ℝ) * x) ^ 4 :=
        pow_le_pow_left₀ hlog_nn hlog_le 4
      have hmul := mul_le_mul_of_nonneg_left hpow4 (inv_nonneg.mpr (sq_nonneg x))
      have hsimp : (x ^ 2)⁻¹ * ((7 / 2 : ℝ) * x) ^ 4 = (7 / 2 : ℝ) ^ 4 * x ^ 2 := by
        field_simp [hx0.ne']
      linarith
    calc
      ∫⁻ x in Ioo (0 : ℝ) (3 / 5), f x
        ≤ ∫⁻ x in Ioo (0 : ℝ) (3 / 5), ENNReal.ofReal ((7 / 2 : ℝ) ^ 4 * x ^ 2) :=
          setLIntegral_mono_ae (by fun_prop) (Filter.Eventually.of_forall hpt)
      _ = ∫⁻ x in Ioc (0 : ℝ) (3 / 5), ENNReal.ofReal ((7 / 2 : ℝ) ^ 4 * x ^ 2) :=
          setLIntegral_congr Ioo_ae_eq_Ioc
      _ = ENNReal.ofReal (∫ x in Ioc (0 : ℝ) (3 / 5), (7 / 2 : ℝ) ^ 4 * x ^ 2) := by
          have hint : IntegrableOn (fun x : ℝ => (7 / 2 : ℝ) ^ 4 * x ^ 2) (Ioc 0 (3 / 5)) :=
            (continuous_const.mul (continuous_pow 2)).integrableOn_Ioc
          exact (ofReal_integral_eq_lintegral_ofReal hint
            (Filter.Eventually.of_forall (fun x => by positivity))).symm
      _ = ENNReal.ofReal (21609 / 2000) := by
          rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 3 / 5),
            intervalIntegral.integral_const_mul, integral_pow]
          congr 1; norm_num
  -- Part 2: on Ioo (3/5) 1, use log((1+x)/(1-x)) <= (16/(3*e)) * (2/(1-x))^(3/16)
  have hpart2 : ∫⁻ x in Ioo (3 / 5 : ℝ) 1, f x ≤ ENNReal.ofReal 221 := by
    set C0 : ℝ := (25 / 9 : ℝ) * (16 / (3 * Real.exp 1)) ^ 4 * (2 : ℝ) ^ (3 / 4 : ℝ)
    have hC0_nn : 0 ≤ C0 := by dsimp only [C0]; positivity
    have hpt : ∀ x ∈ Ioo (3 / 5 : ℝ) 1,
        f x ≤ ENNReal.ofReal C0 * ENNReal.ofReal ((1 - x) ^ (-(3 / 4 : ℝ))) := by
      intro x hx
      have hx0 : 0 < x := by linarith [hx.1]
      have h1mx : 0 < 1 - x := by linarith [hx.2]
      have hratio_ge : 1 ≤ (1 + x) / (1 - x) := by rw [one_le_div h1mx]; linarith
      have hlog_nn : 0 ≤ Real.log ((1 + x) / (1 - x)) := Real.log_nonneg hratio_ge
      have hratio_le : (1 + x) / (1 - x) ≤ 2 / (1 - x) :=
        div_le_div_of_nonneg_right (by linarith [hx.2]) h1mx.le
      have hlog_le : Real.log ((1 + x) / (1 - x)) ≤
          (16 / (3 * Real.exp 1)) * (2 / (1 - x)) ^ (3 / 16 : ℝ) :=
        le_trans (Real.log_le_log (by positivity) hratio_le)
          (log_le_rpow_div_exp (div_pos two_pos h1mx))
      rw [← ENNReal.ofReal_mul hC0_nn]
      apply ENNReal.ofReal_le_ofReal
      have hx2 : x ^ (-2 : ℝ) ≤ 25 / 9 := by
        rw [Real.rpow_neg hx0.le]; norm_cast
        have hsq : (9 / 25 : ℝ) ≤ x ^ 2 := by nlinarith [hx.1]
        have := inv_anti₀ (by norm_num : (0 : ℝ) < 9 / 25) hsq
        linarith [show ((9 / 25 : ℝ))⁻¹ = 25 / 9 by norm_num]
      have hpow4 : (Real.log ((1 + x) / (1 - x))) ^ 4 ≤
          (16 / (3 * Real.exp 1)) ^ 4 * (2 : ℝ) ^ (3 / 4 : ℝ) * (1 - x) ^ (-(3 / 4 : ℝ)) := by
        have h1 := pow_le_pow_left₀ hlog_nn hlog_le 4
        have h2 : ((16 / (3 * Real.exp 1)) * (2 / (1 - x)) ^ (3 / 16 : ℝ)) ^ 4 =
            (16 / (3 * Real.exp 1)) ^ 4 * (2 : ℝ) ^ (3 / 4 : ℝ) * (1 - x) ^ (-(3 / 4 : ℝ)) := by
          rw [mul_pow, ← Real.rpow_natCast ((2 / (1 - x)) ^ (3 / 16 : ℝ)) 4,
            ← Real.rpow_mul (div_nonneg two_pos.le h1mx.le),
            show (3 / 16 : ℝ) * (4 : ℕ) = 3 / 4 by norm_num,
            Real.div_rpow two_pos.le h1mx.le,
            Real.rpow_neg h1mx.le, div_eq_mul_inv]
          ring
        linarith
      have hmul := mul_le_mul hx2 hpow4 (pow_nonneg hlog_nn 4) (by norm_num)
      dsimp only [C0]
      linarith [show (25 / 9 : ℝ) * ((16 / (3 * Real.exp 1)) ^ 4 * (2 : ℝ) ^ (3 / 4 : ℝ) * (1 - x) ^ (-(3 / 4 : ℝ))) =
          (25 / 9 : ℝ) * (16 / (3 * Real.exp 1)) ^ 4 * (2 : ℝ) ^ (3 / 4 : ℝ) * (1 - x) ^ (-(3 / 4 : ℝ)) by ring]
    have hint_1mx : ∫⁻ x in Ioo (3 / 5 : ℝ) 1, ENNReal.ofReal ((1 - x) ^ (-(3 / 4 : ℝ))) =
        ENNReal.ofReal (4 * (2 / 5 : ℝ) ^ (1 / 4 : ℝ)) := by
      have himg : (fun u : ℝ => 1 - u) '' Ioo (0 : ℝ) (2 / 5) = Ioo (3 / 5 : ℝ) 1 := by
        ext x; constructor
        · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩; exact ⟨by linarith, by linarith⟩
        · rintro ⟨hx0, hx1⟩; exact ⟨1 - x, ⟨by linarith, by linarith⟩, by ring⟩
      have hinj : InjOn (fun u : ℝ => 1 - u) (Ioo (0 : ℝ) (2 / 5)) := fun u _ v _ h => by linarith
      have hderiv : ∀ u ∈ Ioo (0 : ℝ) (2 / 5), HasDerivWithinAt (fun t : ℝ => 1 - t) (-1) (Ioo 0 (2 / 5)) u :=
        fun u _ => ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).hasDerivWithinAt.congr_deriv (by ring)
      rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hderiv hinj]
      have hsimp : ∫⁻ u in Ioo (0 : ℝ) (2 / 5),
          ENNReal.ofReal |(-1 : ℝ)| * ENNReal.ofReal ((1 - (1 - u)) ^ (-(3 / 4 : ℝ))) =
          ∫⁻ u in Ioc (0 : ℝ) (2 / 5), ENNReal.ofReal (u ^ (-(3 / 4 : ℝ))) := by
        rw [setLIntegral_congr Ioo_ae_eq_Ioc]
        refine setLIntegral_congr_fun measurableSet_Ioc (fun u _ => ?_)
        simp
      rw [hsimp]
      have hint_u : IntegrableOn (fun u : ℝ => u ^ (-(3 / 4 : ℝ))) (Ioc 0 (2 / 5)) := by
        have h := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 2 / 5) (by norm_num : (-1 : ℝ) < -(3 / 4 : ℝ))
        exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 2 / 5)).mp h
      rw [← ofReal_integral_eq_lintegral_ofReal hint_u
        (ae_restrict_of_forall_mem measurableSet_Ioc (fun u hu => Real.rpow_nonneg hu.1.le _)),
        ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2 / 5),
        integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(3 / 4 : ℝ)))]
      congr 1
      rw [show -(3 / 4 : ℝ) + 1 = 1 / 4 by norm_num, Real.zero_rpow (by norm_num : (1 / 4 : ℝ) ≠ 0)]
      ring
    have hconst_le : C0 * (4 * (2 / 5 : ℝ) ^ (1 / 4 : ℝ)) ≤ 221 := by
      have he : (2718 / 1000 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have h1 : 16 / (3 * Real.exp 1) ≤ 16 / (3 * (2718 / 1000 : ℝ)) :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
      have h1pow : (16 / (3 * Real.exp 1)) ^ 4 ≤ (16 / (3 * (2718 / 1000 : ℝ))) ^ 4 :=
        pow_le_pow_left₀ (by positivity) h1 4
      have h2prod : (2 : ℝ) ^ (3 / 4 : ℝ) * (2 / 5 : ℝ) ^ (1 / 4 : ℝ) = (16 / 5 : ℝ) ^ (1 / 4 : ℝ) := by
        have h23 : (2 : ℝ) ^ (3 / 4 : ℝ) = (8 : ℝ) ^ (1 / 4 : ℝ) := by
          rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          norm_num
        rw [h23, ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 8) (by norm_num : (0 : ℝ) ≤ 2 / 5)]
        norm_num
      have hr4 : (16 / 5 : ℝ) ^ (1 / 4 : ℝ) ≤ 134 / 100 := by
        by_contra hgt
        push Not at hgt
        have h4 := pow_lt_pow_left₀ hgt (by norm_num : (0 : ℝ) ≤ 134 / 100) (by norm_num : 4 ≠ 0)
        rw [← Real.rpow_natCast ((16 / 5 : ℝ) ^ (1 / 4 : ℝ)) 4,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 16 / 5),
          show (1 / 4 : ℝ) * (4 : ℕ) = 1 by norm_num, Real.rpow_one] at h4
        norm_num at h4
      have hrew : C0 * (4 * (2 / 5 : ℝ) ^ (1 / 4 : ℝ)) =
          (100 / 9 : ℝ) * (16 / (3 * Real.exp 1)) ^ 4 * ((2 : ℝ) ^ (3 / 4 : ℝ) * (2 / 5 : ℝ) ^ (1 / 4 : ℝ)) := by
        dsimp only [C0]; ring
      rw [hrew, h2prod]
      have hstep1 : (100 / 9 : ℝ) * (16 / (3 * Real.exp 1)) ^ 4 * (16 / 5 : ℝ) ^ (1 / 4 : ℝ) ≤
          (100 / 9 : ℝ) * (16 / (3 * (2718 / 1000 : ℝ))) ^ 4 * (134 / 100 : ℝ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1pow (by norm_num)) hr4 (by positivity) (by positivity)
      linarith [show (100 / 9 : ℝ) * (16 / (3 * (2718 / 1000 : ℝ))) ^ 4 * (134 / 100 : ℝ) ≤ 221 by norm_num]
    calc
      ∫⁻ x in Ioo (3 / 5 : ℝ) 1, f x
        ≤ ∫⁻ x in Ioo (3 / 5 : ℝ) 1, ENNReal.ofReal C0 * ENNReal.ofReal ((1 - x) ^ (-(3 / 4 : ℝ))) :=
          setLIntegral_mono_ae (by fun_prop) (Filter.Eventually.of_forall hpt)
      _ = ENNReal.ofReal C0 * ∫⁻ x in Ioo (3 / 5 : ℝ) 1, ENNReal.ofReal ((1 - x) ^ (-(3 / 4 : ℝ))) :=
          lintegral_const_mul _ (by fun_prop)
      _ = ENNReal.ofReal (C0 * (4 * (2 / 5 : ℝ) ^ (1 / 4 : ℝ))) := by
          rw [hint_1mx, ← ENNReal.ofReal_mul hC0_nn]
      _ ≤ ENNReal.ofReal 221 := ENNReal.ofReal_le_ofReal hconst_le
  rw [show ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (x ^ (-2 : ℝ) * (Real.log ((1 + x) / (1 - x))) ^ 4) =
      ∫⁻ x in Ioo (0 : ℝ) 1, f x from rfl, hsum]
  calc
    (∫⁻ x in Ioo (0 : ℝ) (3 / 5), f x) + ∫⁻ x in Ioo (3 / 5 : ℝ) 1, f x
      ≤ ENNReal.ofReal (21609 / 2000) + ENNReal.ofReal 221 := add_le_add hpart1 hpart2
    _ = ENNReal.ofReal (21609 / 2000 + 221) := (ENNReal.ofReal_add (by norm_num) (by norm_num)).symm
    _ ≤ ENNReal.ofReal 232 := ENNReal.ofReal_le_ofReal (by norm_num)

lemma lintegral_log_ratio_quartic {r : ℝ} (hr : 0 < r) :
    ∫⁻ s in Ioi (0 : ℝ),
      ENNReal.ofReal (s ^ (-2 : ℝ) * (Real.log |(r + s) / (r - s)|) ^ 4) ≤
      ENNReal.ofReal (464 / r) := by
  let g : ℝ → ℝ≥0∞ := fun s =>
    ENNReal.ofReal (s ^ (-2 : ℝ) * (Real.log |(r + s) / (r - s)|) ^ 4)
  have hsplit : Ioi (0 : ℝ) = Ioo 0 r ∪ Ici r := by
    ext s; simp only [mem_Ioi, mem_union, mem_Ioo, mem_Ici]
    constructor
    · intro h0
      rcases lt_or_ge s r with h | h
      · exact Or.inl ⟨h0, h⟩
      · exact Or.inr h
    · rintro (⟨h0, _⟩ | h)
      · exact h0
      · linarith
  have hdisj : Disjoint (Ioo (0 : ℝ) r) (Ici r) := by
    rw [Set.disjoint_left]; intro s h1 h2; simp only [mem_Ioo, mem_Ici] at h1 h2; linarith
  have hsum : ∫⁻ s in Ioi (0 : ℝ), g s =
      (∫⁻ s in Ioo 0 r, g s) + ∫⁻ s in Ioi r, g s := by
    rw [hsplit, lintegral_union measurableSet_Ici hdisj,
      setLIntegral_congr Ioi_ae_eq_Ici.symm]
  -- Part A: Ioo 0 r via s = r * x
  have hA : ∫⁻ s in Ioo 0 r, g s ≤ ENNReal.ofReal (232 / r) := by
    have himg : (fun x : ℝ => r * x) '' Ioo (0 : ℝ) 1 = Ioo 0 r := by
      ext s; constructor
      · rintro ⟨x, ⟨hx0, hx1⟩, rfl⟩; exact ⟨mul_pos hr hx0, by nlinarith⟩
      · rintro ⟨hs0, hsr⟩
        exact ⟨s / r, ⟨div_pos hs0 hr, (div_lt_one hr).mpr hsr⟩, mul_div_cancel₀ s hr.ne'⟩
    have hinj : InjOn (fun x : ℝ => r * x) (Ioo (0 : ℝ) 1) := fun x _ y _ h => mul_left_cancel₀ hr.ne' h
    have hderiv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt (fun t : ℝ => r * t) r (Ioo 0 1) x :=
      fun x _ => ((hasDerivAt_id x).const_mul r).hasDerivWithinAt.congr_deriv (by ring)
    rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hderiv hinj]
    have hcongr : ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal |r| * g (r * x) =
        ENNReal.ofReal (1 / r) * ∫⁻ x in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (x ^ (-2 : ℝ) * (Real.log ((1 + x) / (1 - x))) ^ 4) := by
      rw [← lintegral_const_mul _ (by fun_prop)]
      refine setLIntegral_congr_fun measurableSet_Ioo (fun x hx => ?_)
      have hx0 : 0 < x := hx.1
      have h1mx : 0 < 1 - x := by linarith [hx.2]
      dsimp only [g]
      rw [abs_of_pos hr, ← ENNReal.ofReal_mul hr.le, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hrat : |(r + r * x) / (r - r * x)| = (1 + x) / (1 - x) := by
        have h1 : (r + r * x) / (r - r * x) = (1 + x) / (1 - x) := by
          field_simp [hr.ne', h1mx.ne', (show r - r * x ≠ 0 by nlinarith)]
        rw [h1, abs_of_pos (div_pos (by linarith) h1mx)]
      have hpow : (r * x) ^ (-2 : ℝ) = r ^ (-2 : ℝ) * x ^ (-2 : ℝ) :=
        Real.mul_rpow hr.le hx0.le
      rw [hrat, hpow, Real.rpow_neg hr.le]
      norm_cast
      field_simp [hr.ne']
    rw [hcongr]
    calc
      ENNReal.ofReal (1 / r) * ∫⁻ x in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (x ^ (-2 : ℝ) * (Real.log ((1 + x) / (1 - x))) ^ 4)
        ≤ ENNReal.ofReal (1 / r) * ENNReal.ofReal 232 :=
          mul_le_mul_right lintegral_log_ratio_quartic_unit _
      _ = ENNReal.ofReal (232 / r) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  -- Part B: Ioi r via s = r / x (x in Ioo 0 1)
  have hB : ∫⁻ s in Ioi r, g s ≤ ENNReal.ofReal (232 / r) := by
    have himg : (fun x : ℝ => r / x) '' Ioo (0 : ℝ) 1 = Ioi r := by
      ext s; constructor
      · rintro ⟨x, ⟨hx0, hx1⟩, rfl⟩
        exact (lt_div_iff₀ hx0).mpr (by nlinarith)
      · intro hsr
        have hs0 : 0 < s := lt_trans hr hsr
        exact ⟨r / s, ⟨div_pos hr hs0, (div_lt_one hs0).mpr hsr⟩, by field_simp [hs0.ne', hr.ne']⟩
    have hinj : InjOn (fun x : ℝ => r / x) (Ioo (0 : ℝ) 1) := by
      intro x hx y hy h
      have hx0 : x ≠ 0 := hx.1.ne'
      have hy0 : y ≠ 0 := hy.1.ne'
      field_simp [hx0, hy0, hr.ne'] at h
      exact h.symm
    have hderiv : ∀ x ∈ Ioo (0 : ℝ) 1,
        HasDerivWithinAt (fun t : ℝ => r / t) (-(r / x ^ 2)) (Ioo 0 1) x := by
      intro x hx
      have hd := (hasDerivAt_const x r).div (hasDerivAt_id x) hx.1.ne'
      exact hd.hasDerivWithinAt.congr_deriv (by simp only [id_eq]; field_simp [hx.1.ne']; ring)
    rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hderiv hinj]
    have hle_unit : ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal |-(r / x ^ 2)| * g (r / x) ≤
        ENNReal.ofReal (1 / r) * ∫⁻ x in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (x ^ (-2 : ℝ) * (Real.log ((1 + x) / (1 - x))) ^ 4) := by
      rw [← lintegral_const_mul _ (by fun_prop)]
      refine setLIntegral_mono_ae (by fun_prop) (Filter.Eventually.of_forall (fun x hx => ?_))
      have hx0 : 0 < x := hx.1
      have h1mx : 0 < 1 - x := by linarith [hx.2]
      dsimp only [g]
      rw [abs_neg, abs_of_pos (div_pos hr (sq_pos_of_pos hx0)),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hrat : |(r + r / x) / (r - r / x)| = (1 + x) / (1 - x) := by
        have h1 : (r + r / x) / (r - r / x) = -((1 + x) / (1 - x)) := by
          have hden : r - r / x ≠ 0 := by
            intro h0
            have : r * x = r := by field_simp [hx0.ne'] at h0; linarith
            nlinarith
          have hxm1 : x - 1 ≠ 0 := by linarith
          have hnum : r + r / x = r * (x + 1) / x := by field_simp [hx0.ne']
          have hden2 : r - r / x = r * (x - 1) / x := by field_simp [hx0.ne']
          rw [hnum, hden2]
          field_simp [hr.ne', hx0.ne', h1mx.ne', hxm1]
          ring
        rw [h1, abs_neg, abs_of_pos (div_pos (by linarith) h1mx)]
      have hrx2 : (r / x) ^ (-2 : ℝ) = ((r / x) ^ 2)⁻¹ := by
        rw [Real.rpow_neg (div_pos hr hx0).le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [hrat, hrx2]
      have hsimp : r / x ^ 2 * ((r / x) ^ 2)⁻¹ = 1 / r := by
        field_simp [hr.ne', hx0.ne']
      rw [← mul_assoc, hsimp]
      have hx_inv : (1 : ℝ) ≤ x ^ (-2 : ℝ) := by
        rw [Real.rpow_neg hx0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        have hsq : x ^ 2 ≤ 1 := by nlinarith [hx.2]
        exact (one_le_inv₀ (sq_pos_of_pos hx0)).mpr hsq
      have hnn : 0 ≤ (1 / r) * (Real.log ((1 + x) / (1 - x))) ^ 4 := by positivity
      calc
        1 / r * (Real.log ((1 + x) / (1 - x))) ^ 4
          = 1 * ((1 / r) * (Real.log ((1 + x) / (1 - x))) ^ 4) := by ring
        _ ≤ x ^ (-2 : ℝ) * ((1 / r) * (Real.log ((1 + x) / (1 - x))) ^ 4) :=
            mul_le_mul_of_nonneg_right hx_inv hnn
        _ = 1 / r * (x ^ (-2 : ℝ) * (Real.log ((1 + x) / (1 - x))) ^ 4) := by ring
    calc
      ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal |-(r / x ^ 2)| * g (r / x)
        ≤ ENNReal.ofReal (1 / r) * ∫⁻ x in Ioo (0 : ℝ) 1,
            ENNReal.ofReal (x ^ (-2 : ℝ) * (Real.log ((1 + x) / (1 - x))) ^ 4) := hle_unit
      _ ≤ ENNReal.ofReal (1 / r) * ENNReal.ofReal 232 :=
          mul_le_mul_right lintegral_log_ratio_quartic_unit _
      _ = ENNReal.ofReal (232 / r) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  rw [show ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ (-2 : ℝ) * (Real.log |(r + s) / (r - s)|) ^ 4) =
      ∫⁻ s in Ioi (0 : ℝ), g s from rfl, hsum]
  calc
    (∫⁻ s in Ioo 0 r, g s) + ∫⁻ s in Ioi r, g s
      ≤ ENNReal.ofReal (232 / r) + ENNReal.ofReal (232 / r) := add_le_add hA hB
    _ = ENNReal.ofReal (232 / r + 232 / r) := (ENNReal.ofReal_add (by positivity) (by positivity)).symm
    _ = ENNReal.ofReal (464 / r) := by congr 1; ring

lemma potential_fourth_pow_le {u : X3 → ℝ} {fRad : ℝ → ℝ}
    (hfRad_meas : Measurable fRad) (hfRad_nn : ∀ s, 0 ≤ fRad s)
    (hfRad_ae : ∀ᵐ y : X3 ∂volume, |u y| ^ (3 / 2 : ℝ) = fRad ‖y‖)
    (hu2 : MemLp u 2 volume)
    (hI2_lt : (∫ x : X3, (u x) ^ 2) / (250 * Real.pi ^ 2) < 431 / 10000)
    {x : X3} (hx : x ≠ 0) :
    (potentialFun u x) ^ 4 ≤ 2890 * ‖x‖ ^ (-5 : ℝ) := by
  set r : ℝ := ‖x‖
  have hr : 0 < r := norm_pos_iff.mpr hx
  -- Step 1: Radial L^2 budget: ∫⁻ s in Ioi 0, ofReal(s^2 * fRad(s)^(4/3)) <= ofReal ((431/160)*pi)
  have hu2_int : Integrable (fun y : X3 => (u y) ^ 2) := by
    have h2 := hu2.integrable_norm_rpow (by norm_num) (by norm_num)
    refine h2.congr (Filter.Eventually.of_forall (fun y => ?_))
    simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_two, sq_abs]
  have hI2_bound : ∫ y : X3, (u y) ^ 2 ≤ 250 * Real.pi ^ 2 * (431 / 10000) := by
    have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 250 * Real.pi ^ 2)).mp hI2_lt
    linarith
  have hrad_L2 : ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ 2 * (fRad s) ^ (4 / 3 : ℝ)) ≤
      ENNReal.ofReal ((431 / 160 : ℝ) * Real.pi) := by
    have h3d : ∫⁻ y : X3, ENNReal.ofReal ((fRad ‖y‖) ^ (4 / 3 : ℝ)) =
        ENNReal.ofReal (4 * Real.pi) *
          ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ 2 * (fRad s) ^ (4 / 3 : ℝ)) := by
      have h := lintegral_radial_3d (h := fun s => ENNReal.ofReal ((fRad s) ^ (4 / 3 : ℝ)))
        ((hfRad_meas.pow_const (4 / 3 : ℝ)).ennreal_ofReal)
      rw [h]
      congr 1
      refine setLIntegral_congr_fun measurableSet_Ioi (fun s _ => ?_)
      rw [ENNReal.ofReal_mul (sq_nonneg s)]
    have hae_sq : ∀ᵐ y : X3 ∂volume, (fRad ‖y‖) ^ (4 / 3 : ℝ) = (u y) ^ 2 := by
      filter_upwards [hfRad_ae] with y hy
      rw [← hy, ← Real.rpow_mul (abs_nonneg (u y)),
        show (3 / 2 : ℝ) * (4 / 3 : ℝ) = 2 by norm_num, Real.rpow_two, sq_abs]
    have h3d_eq : ∫⁻ y : X3, ENNReal.ofReal ((fRad ‖y‖) ^ (4 / 3 : ℝ)) =
        ENNReal.ofReal (∫ y : X3, (u y) ^ 2) := by
      rw [lintegral_congr_ae (by filter_upwards [hae_sq] with y hy; rw [hy]),
        ← ofReal_integral_eq_lintegral_ofReal hu2_int (Filter.Eventually.of_forall (fun _ => sq_nonneg _))]
    have hmul_le : ENNReal.ofReal (4 * Real.pi) *
        ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ 2 * (fRad s) ^ (4 / 3 : ℝ)) ≤
        ENNReal.ofReal (4 * Real.pi) * ENNReal.ofReal ((431 / 160 : ℝ) * Real.pi) := by
      rw [← h3d, h3d_eq, ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      linarith [show 4 * Real.pi * ((431 / 160 : ℝ) * Real.pi) = 250 * Real.pi ^ 2 * (431 / 10000) by ring]
    have hc_ne0 : ENNReal.ofReal (4 * Real.pi) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    exact (ENNReal.mul_le_mul_iff_right hc_ne0 ENNReal.ofReal_ne_top).mp hmul_le
  -- Step 2: Apply Young (3/4, 1/4) to lintegral_K_radial_3d
  set A : ℝ := (431 / 160 : ℝ) * Real.pi
  set B : ℝ := 464 / r
  have hA_pos : 0 < A := by dsimp only [A]; positivity
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  set t : ℝ := (B / A) ^ (1 / 16 : ℝ)
  have ht_pos : 0 < t := Real.rpow_pos_of_pos (div_pos hB_pos hA_pos) _
  have hpot_nn : 0 ≤ potentialFun u x :=
    integral_nonneg (fun y => mul_nonneg (KFun_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _))
  have hpot_le : ENNReal.ofReal (potentialFun u x) ≤
      ENNReal.ofReal ((1 / (Real.pi * r)) * (A ^ (3 / 4 : ℝ) * B ^ (1 / 4 : ℝ))) := by
    have hpot_lint : ENNReal.ofReal (potentialFun u x) ≤
        ∫⁻ y : X3, ENNReal.ofReal (KFun (x - y)) * ENNReal.ofReal (fRad ‖y‖) := by
      have hcongr_l : ∫⁻ y : X3, ENNReal.ofReal (KFun (x - y) * |u y| ^ (3 / 2 : ℝ)) =
          ∫⁻ y : X3, ENNReal.ofReal (KFun (x - y)) * ENNReal.ofReal (fRad ‖y‖) := by
        refine lintegral_congr_ae ?_
        filter_upwards [hfRad_ae] with y hy
        rw [hy, ENNReal.ofReal_mul (KFun_nonneg _)]
      rw [← hcongr_l]
      by_cases hInt : Integrable (fun y : X3 => KFun (x - y) * |u y| ^ (3 / 2 : ℝ))
      · rw [potentialFun, ofReal_integral_eq_lintegral_ofReal hInt
          (Filter.Eventually.of_forall (fun y => mul_nonneg (KFun_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _)))]
      · rw [potentialFun, integral_undef hInt, ENNReal.ofReal_zero]
        exact bot_le
    rw [lintegral_K_radial_3d hx (g := fun s => ENNReal.ofReal (fRad s)) hfRad_meas.ennreal_ofReal] at hpot_lint
    have hpt_young : ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))),
        ENNReal.ofReal (s / (Real.pi * r) * Real.log |(r + s) / (r - s)|) * ENNReal.ofReal (fRad s) ≤
        ENNReal.ofReal (1 / (Real.pi * r)) *
          (ENNReal.ofReal ((3 / 4 : ℝ) * t ^ 4) * ENNReal.ofReal (s ^ 2 * (fRad s) ^ (4 / 3 : ℝ)) +
           ENNReal.ofReal ((1 / 4 : ℝ) * t ^ (-12 : ℝ)) *
             ENNReal.ofReal (s ^ (-2 : ℝ) * (Real.log |(r + s) / (r - s)|) ^ 4)) := by
      have hne_r : ∀ᵐ s ∂volume, s ≠ r := by rw [ae_iff]; simp
      rw [ae_restrict_iff' measurableSet_Ioi]
      filter_upwards [hne_r] with s hne hs_mem
      have hs0 : 0 < s := hs_mem
      have hlog_nn : 0 ≤ Real.log |(r + s) / (r - s)| := by
        apply Real.log_nonneg
        rw [abs_div, one_le_div (abs_pos.mpr (sub_ne_zero.mpr hne.symm)), abs_of_pos (add_pos hr hs0)]
        rcases le_total r s with h | h
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_nonneg (by linarith)]; linarith
      have h1nn : 0 ≤ s / (Real.pi * r) * Real.log |(r + s) / (r - s)| :=
        mul_nonneg (div_nonneg hs0.le (by positivity)) hlog_nn
      have h2nn : 0 ≤ (3 / 4 : ℝ) * t ^ 4 := by positivity
      have h3nn : 0 ≤ (1 / 4 : ℝ) * t ^ (-12 : ℝ) := by positivity
      have h4nn : 0 ≤ s ^ 2 * (fRad s) ^ (4 / 3 : ℝ) :=
        mul_nonneg (sq_nonneg s) (Real.rpow_nonneg (hfRad_nn s) _)
      have h5nn : 0 ≤ s ^ (-2 : ℝ) * (Real.log |(r + s) / (r - s)|) ^ 4 :=
        mul_nonneg (Real.rpow_nonneg hs0.le _) (pow_nonneg hlog_nn 4)
      rw [← ENNReal.ofReal_mul h1nn,
        ← ENNReal.ofReal_mul h2nn,
        ← ENNReal.ofReal_mul h3nn,
        ← ENNReal.ofReal_add (mul_nonneg h2nn h4nn) (mul_nonneg h3nn h5nn),
        ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 1 / (Real.pi * r))]
      apply ENNReal.ofReal_le_ofReal
      set a : ℝ := (s ^ 2 * (fRad s) ^ (4 / 3 : ℝ)) ^ (1 / 4 : ℝ)
      set b : ℝ := s ^ (-(1 / 2 : ℝ)) * Real.log |(r + s) / (r - s)|
      have ha_nn : 0 ≤ a := Real.rpow_nonneg h4nn _
      have hb_nn : 0 ≤ b := mul_nonneg (Real.rpow_nonneg hs0.le _) hlog_nn
      have hy := young_3_1 (mul_nonneg ht_pos.le ha_nn) (mul_nonneg (Real.rpow_nonneg ht_pos.le (-3 : ℝ)) hb_nn)
      have ha3 : a ^ 3 = s ^ (3 / 2 : ℝ) * fRad s := by
        dsimp only [a]
        rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul h4nn,
          show (1 / 4 : ℝ) * (3 : ℕ) = 3 / 4 by norm_num,
          Real.mul_rpow (sq_nonneg s) (Real.rpow_nonneg (hfRad_nn s) _),
          ← Real.rpow_natCast s 2, ← Real.rpow_mul hs0.le,
          ← Real.rpow_mul (hfRad_nn s)]
        norm_num
      have ha4 : a ^ 4 = s ^ 2 * (fRad s) ^ (4 / 3 : ℝ) := by
        dsimp only [a]
        rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul h4nn,
          show (1 / 4 : ℝ) * (4 : ℕ) = 1 by norm_num, Real.rpow_one]
      have hb4 : b ^ 4 = s ^ (-2 : ℝ) * (Real.log |(r + s) / (r - s)|) ^ 4 := by
        dsimp only [b]
        rw [mul_pow, ← Real.rpow_natCast (s ^ (-(1 / 2 : ℝ))) 4, ← Real.rpow_mul hs0.le]
        norm_num
      have hL : (t * a) ^ 3 * (t ^ (-3 : ℝ) * b) = s * Real.log |(r + s) / (r - s)| * fRad s := by
        have ht_can : t ^ 3 * t ^ (-3 : ℝ) = 1 := by
          rw [← Real.rpow_natCast t 3, ← Real.rpow_add ht_pos]; norm_num
        have hs_can : s ^ (3 / 2 : ℝ) * s ^ (-(1 / 2 : ℝ)) = s := by
          rw [← Real.rpow_add hs0]; norm_num
        calc
          (t * a) ^ 3 * (t ^ (-3 : ℝ) * b)
            = (t ^ 3 * t ^ (-3 : ℝ)) * (a ^ 3 * b) := by ring
          _ = 1 * ((s ^ (3 / 2 : ℝ) * fRad s) * (s ^ (-(1 / 2 : ℝ)) * Real.log |(r + s) / (r - s)|)) := by
              rw [ht_can, ha3]
          _ = (s ^ (3 / 2 : ℝ) * s ^ (-(1 / 2 : ℝ))) * Real.log |(r + s) / (r - s)| * fRad s := by ring
          _ = s * Real.log |(r + s) / (r - s)| * fRad s := by rw [hs_can]
      have hR1 : (t * a) ^ 4 = t ^ 4 * (s ^ 2 * (fRad s) ^ (4 / 3 : ℝ)) := by
        rw [mul_pow, ha4]
      have hR2 : (t ^ (-3 : ℝ) * b) ^ 4 = t ^ (-12 : ℝ) * (s ^ (-2 : ℝ) * (Real.log |(r + s) / (r - s)|) ^ 4) := by
        rw [mul_pow, hb4, ← Real.rpow_natCast (t ^ (-3 : ℝ)) 4, ← Real.rpow_mul ht_pos.le]
        norm_num
      rw [hL, hR1, hR2] at hy
      have hmul := mul_le_mul_of_nonneg_left hy (by positivity : (0 : ℝ) ≤ 1 / (Real.pi * r))
      have hL2 : s / (Real.pi * r) * Real.log |(r + s) / (r - s)| * fRad s =
          1 / (Real.pi * r) * (s * Real.log |(r + s) / (r - s)| * fRad s) := by ring
      rw [hL2]
      linarith [show (3 / 4 : ℝ) * (t ^ 4 * (s ^ 2 * (fRad s) ^ (4 / 3 : ℝ))) +
          (1 / 4 : ℝ) * (t ^ (-12 : ℝ) * (s ^ (-2 : ℝ) * (Real.log |(r + s) / (r - s)|) ^ 4)) =
          (3 / 4 : ℝ) * t ^ 4 * (s ^ 2 * (fRad s) ^ (4 / 3 : ℝ)) +
          (1 / 4 : ℝ) * t ^ (-12 : ℝ) * (s ^ (-2 : ℝ) * (Real.log |(r + s) / (r - s)|) ^ 4) by ring]
    have hcomb : (3 / 4 : ℝ) * t ^ 4 * A + (1 / 4 : ℝ) * t ^ (-12 : ℝ) * B =
        A ^ (3 / 4 : ℝ) * B ^ (1 / 4 : ℝ) := by
      have ht4 : t ^ 4 = (B / A) ^ (1 / 4 : ℝ) := by
        dsimp only [t]
        rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (div_nonneg hB_pos.le hA_pos.le)]
        norm_num
      have htm12 : t ^ (-12 : ℝ) = (B / A) ^ (-(3 / 4 : ℝ)) := by
        dsimp only [t]
        rw [← Real.rpow_mul (div_nonneg hB_pos.le hA_pos.le)]
        norm_num
      have h1 : (B / A) ^ (1 / 4 : ℝ) * A = A ^ (3 / 4 : ℝ) * B ^ (1 / 4 : ℝ) := by
        have hAeq : A = A ^ (1 / 4 : ℝ) * A ^ (3 / 4 : ℝ) := by
          rw [← Real.rpow_add hA_pos]; norm_num
        calc
          (B / A) ^ (1 / 4 : ℝ) * A
            = B ^ (1 / 4 : ℝ) / A ^ (1 / 4 : ℝ) * (A ^ (1 / 4 : ℝ) * A ^ (3 / 4 : ℝ)) := by
              rw [Real.div_rpow hB_pos.le hA_pos.le, ← hAeq]
          _ = A ^ (3 / 4 : ℝ) * B ^ (1 / 4 : ℝ) := by
              field_simp [(Real.rpow_pos_of_pos hA_pos _).ne']
      have h2 : (B / A) ^ (-(3 / 4 : ℝ)) * B = A ^ (3 / 4 : ℝ) * B ^ (1 / 4 : ℝ) := by
        have hBeq : B = B ^ (3 / 4 : ℝ) * B ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_add hB_pos]; norm_num
        calc
          (B / A) ^ (-(3 / 4 : ℝ)) * B
            = A ^ (3 / 4 : ℝ) / B ^ (3 / 4 : ℝ) * (B ^ (3 / 4 : ℝ) * B ^ (1 / 4 : ℝ)) := by
              rw [Real.rpow_neg (div_nonneg hB_pos.le hA_pos.le), Real.div_rpow hB_pos.le hA_pos.le, inv_div, ← hBeq]
          _ = A ^ (3 / 4 : ℝ) * B ^ (1 / 4 : ℝ) := by
              field_simp [(Real.rpow_pos_of_pos hB_pos _).ne']
      rw [ht4, htm12]
      linarith [show (3 / 4 : ℝ) * (B / A) ^ (1 / 4 : ℝ) * A = (3 / 4 : ℝ) * ((B / A) ^ (1 / 4 : ℝ) * A) by ring,
        show (1 / 4 : ℝ) * (B / A) ^ (-(3 / 4 : ℝ)) * B = (1 / 4 : ℝ) * ((B / A) ^ (-(3 / 4 : ℝ)) * B) by ring]
    have hm1_inner : Measurable (fun s : ℝ => ENNReal.ofReal (s ^ 2 * (fRad s) ^ (4 / 3 : ℝ))) :=
      ((measurable_id.pow_const 2).mul (hfRad_meas.pow_const (4 / 3 : ℝ))).ennreal_ofReal
    have hm1 : Measurable (fun s : ℝ => ENNReal.ofReal ((3 / 4 : ℝ) * t ^ 4) * ENNReal.ofReal (s ^ 2 * (fRad s) ^ (4 / 3 : ℝ))) :=
      measurable_const.mul hm1_inner
    have hm2 : Measurable (fun s : ℝ => ENNReal.ofReal ((1 / 4 : ℝ) * t ^ (-12 : ℝ)) *
        ENNReal.ofReal (s ^ (-2 : ℝ) * (Real.log |(r + s) / (r - s)|) ^ 4)) := by fun_prop
    have hm12 : Measurable (fun s : ℝ =>
        ENNReal.ofReal ((3 / 4 : ℝ) * t ^ 4) * ENNReal.ofReal (s ^ 2 * (fRad s) ^ (4 / 3 : ℝ)) +
        ENNReal.ofReal ((1 / 4 : ℝ) * t ^ (-12 : ℝ)) *
          ENNReal.ofReal (s ^ (-2 : ℝ) * (Real.log |(r + s) / (r - s)|) ^ 4)) := hm1.add hm2
    calc
      ENNReal.ofReal (potentialFun u x)
        ≤ ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s / (Real.pi * r) * Real.log |(r + s) / (r - s)|) * ENNReal.ofReal (fRad s) :=
          hpot_lint
      _ ≤ ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (1 / (Real.pi * r)) *
            (ENNReal.ofReal ((3 / 4 : ℝ) * t ^ 4) * ENNReal.ofReal (s ^ 2 * (fRad s) ^ (4 / 3 : ℝ)) +
             ENNReal.ofReal ((1 / 4 : ℝ) * t ^ (-12 : ℝ)) *
               ENNReal.ofReal (s ^ (-2 : ℝ) * (Real.log |(r + s) / (r - s)|) ^ 4)) :=
          lintegral_mono_ae hpt_young
      _ = ENNReal.ofReal (1 / (Real.pi * r)) *
            ((ENNReal.ofReal ((3 / 4 : ℝ) * t ^ 4) * ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ 2 * (fRad s) ^ (4 / 3 : ℝ))) +
             (ENNReal.ofReal ((1 / 4 : ℝ) * t ^ (-12 : ℝ)) *
               ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ (-2 : ℝ) * (Real.log |(r + s) / (r - s)|) ^ 4))) := by
          rw [lintegral_const_mul _ hm12, lintegral_add_left hm1,
            lintegral_const_mul _ hm1_inner,
            lintegral_const_mul _ (by fun_prop)]
      _ ≤ ENNReal.ofReal (1 / (Real.pi * r)) *
            (ENNReal.ofReal ((3 / 4 : ℝ) * t ^ 4) * ENNReal.ofReal A +
             ENNReal.ofReal ((1 / 4 : ℝ) * t ^ (-12 : ℝ)) * ENNReal.ofReal B) :=
          mul_le_mul_right (add_le_add (mul_le_mul_right hrad_L2 _) (mul_le_mul_right (lintegral_log_ratio_quartic hr) _)) _
      _ = ENNReal.ofReal ((1 / (Real.pi * r)) * (A ^ (3 / 4 : ℝ) * B ^ (1 / 4 : ℝ))) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity), hcomb]
  have hpot_real : potentialFun u x ≤ (1 / (Real.pi * r)) * (A ^ (3 / 4 : ℝ) * B ^ (1 / 4 : ℝ)) :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hpot_le
  have hpow4 := pow_le_pow_left₀ hpot_nn hpot_real 4
  have hrhs4 : ((1 / (Real.pi * r)) * (A ^ (3 / 4 : ℝ) * B ^ (1 / 4 : ℝ))) ^ 4 =
      (1 / Real.pi) * (431 / 160 : ℝ) ^ 3 * 464 * r ^ (-5 : ℝ) := by
    have hA3 : (A ^ (3 / 4 : ℝ)) ^ 4 = A ^ 3 := by
      rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hA_pos.le]; norm_num
    have hB1 : (B ^ (1 / 4 : ℝ)) ^ 4 = B := by
      rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hB_pos.le]; norm_num
    have hr5 : r ^ (-5 : ℝ) = (r ^ 5)⁻¹ := by
      rw [Real.rpow_neg hr.le]; norm_cast
    rw [mul_pow, mul_pow, hA3, hB1, hr5]
    dsimp only [A, B]
    field_simp [Real.pi_pos.ne', hr.ne']
  rw [hrhs4] at hpow4
  have hpi : (314 / 100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
  have hconst : (1 / Real.pi) * (431 / 160 : ℝ) ^ 3 * 464 ≤ 2890 := by
    have hinv : 1 / Real.pi ≤ 1 / (314 / 100 : ℝ) := one_div_le_one_div_of_le (by norm_num) hpi.le
    have hmul := mul_le_mul_of_nonneg_right hinv (by positivity : (0 : ℝ) ≤ (431 / 160 : ℝ) ^ 3 * 464)
    linarith [show (1 / Real.pi) * (431 / 160 : ℝ) ^ 3 * 464 = (1 / Real.pi) * ((431 / 160 : ℝ) ^ 3 * 464) by ring,
      show (1 / (314 / 100 : ℝ)) * ((431 / 160 : ℝ) ^ 3 * 464) ≤ 2890 by norm_num]
  exact le_trans hpow4 (mul_le_mul_of_nonneg_right hconst (Real.rpow_nonneg hr.le _))

/-! ### Section 5: Pointwise Spectral Domination and Complete Proof of Route 252 Part 01 -/

lemma pointwise_spectral_dom {u : X3 → ℝ} {fRad : ℝ → ℝ}
    (hfRad_meas : Measurable fRad) (hfRad_nn : ∀ s, 0 ≤ fRad s)
    (hfRad_ae : ∀ᵐ y : X3 ∂volume, |u y| ^ (3 / 2 : ℝ) = fRad ‖y‖)
    (hu2 : MemLp u 2 volume)
    (hI2_lt : (∫ x : X3, (u x) ^ 2) / (250 * Real.pi ^ 2) < 431 / 10000)
    (hunn : ∀ᵐ x ∂volume, 0 ≤ u x)
    (huel : ∀ᵐ x ∂volume, u x + (u x) ^ ((4 : ℝ) - 1) = potentialFun u x * (u x) ^ ((3 / 2 : ℝ) - 1)) :
    ∀ᵐ x : X3 ∂volume,
      5 * (1 + ‖x‖ ^ 2 / 100) * |u x| ^ (3 : ℝ) ≤
        (363 / 100 : ℝ) * (potentialFun u x * |u x| ^ (3 / 2 : ℝ)) := by
  have hne0 : ∀ᵐ x : X3 ∂volume, x ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [hne0, hunn, huel] with x hx0 hxnn hxel
  rw [abs_of_nonneg hxnn]
  by_cases hu0 : u x = 0
  · simp [hu0]
  · have hupos : 0 < u x := lt_of_le_of_ne hxnn (Ne.symm hu0)
    set y : ℝ := Real.sqrt (u x)
    have hypos : 0 < y := Real.sqrt_pos.mpr hupos
    have hu_eq : u x = y ^ 2 := (Real.sq_sqrt hxnn).symm
    have h4m1 : (u x) ^ ((4 : ℝ) - 1) = y ^ 6 := by
      rw [show (4 : ℝ) - 1 = (3 : ℕ) by norm_num, Real.rpow_natCast, hu_eq]; ring
    have h32m1 : (u x) ^ ((3 / 2 : ℝ) - 1) = y := by
      rw [show (3 / 2 : ℝ) - 1 = (1 / 2 : ℝ) by norm_num, ← Real.sqrt_eq_rpow]
    have h3 : (u x) ^ (3 : ℝ) = y ^ 6 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, hu_eq]; ring
    have h32 : (u x) ^ (3 / 2 : ℝ) = y ^ 3 := by
      rw [hu_eq, ← Real.rpow_natCast y 2, ← Real.rpow_mul hypos.le,
        show ((2 : ℕ) : ℝ) * (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [h4m1, h32m1, hu_eq] at hxel
    have hphi : potentialFun u x = y + y ^ 5 := by
      have h1 : (y + y ^ 5) * y = potentialFun u x * y := by linarith
      exact (mul_right_cancel₀ hypos.ne' h1).symm
    rw [h3, h32, hphi]
    set r : ℝ := ‖x‖
    have hr : 0 < r := norm_pos_iff.mpr hx0
    suffices hcore : 5 * (1 + r ^ 2 / 100) * y ^ 2 ≤ (363 / 100 : ℝ) * (1 + y ^ 4) by
      have hmul := mul_le_mul_of_nonneg_right hcore (pow_nonneg hypos.le 4)
      linarith [show 5 * (1 + r ^ 2 / 100) * y ^ 2 * y ^ 4 = 5 * (1 + r ^ 2 / 100) * y ^ 6 by ring,
        show (363 / 100 : ℝ) * (1 + y ^ 4) * y ^ 4 = (363 / 100 : ℝ) * ((y + y ^ 5) * y ^ 3) by ring]
    rcases le_or_gt r (67 / 10 : ℝ) with hr_le | hr_gt
    · have ham : 2 * y ^ 2 ≤ 1 + y ^ 4 := by nlinarith [sq_nonneg (y ^ 2 - 1)]
      have hr2 : 1 + r ^ 2 / 100 ≤ 1 + (67 / 10 : ℝ) ^ 2 / 100 := by nlinarith
      nlinarith [sq_nonneg y]
    · have hy_le_phi : y ≤ potentialFun u x := by linarith [pow_nonneg hypos.le 5]
      have hy4_le : y ^ 4 ≤ 2890 * r ^ (-5 : ℝ) :=
        le_trans (pow_le_pow_left₀ hypos.le hy_le_phi 4)
          (potential_fourth_pow_le hfRad_meas hfRad_nn hfRad_ae hu2 hI2_lt hx0)
      suffices hsmall : 5 * (1 + r ^ 2 / 100) * y ^ 2 ≤ 363 / 100 by
        nlinarith [pow_nonneg hypos.le 4]
      have hsq : (5 * (1 + r ^ 2 / 100) * y ^ 2) ^ 2 ≤ (363 / 100 : ℝ) ^ 2 := by
        have hrew : (5 * (1 + r ^ 2 / 100) * y ^ 2) ^ 2 =
            25 * (1 + r ^ 2 / 100) ^ 2 * y ^ 4 := by ring
        rw [hrew]
        have hr5 : r ^ (-5 : ℝ) = (r ^ 5)⁻¹ := by rw [Real.rpow_neg hr.le]; norm_cast
        have h1 : 25 * (1 + r ^ 2 / 100) ^ 2 * y ^ 4 ≤
            25 * (1 + r ^ 2 / 100) ^ 2 * (2890 * (r ^ 5)⁻¹) := by
          rw [← hr5]
          exact mul_le_mul_of_nonneg_left hy4_le (by positivity)
        have h2 : 25 * (1 + r ^ 2 / 100) ^ 2 * (2890 * (r ^ 5)⁻¹) =
            25 * 2890 * (1 / r) * (1 / r ^ 2 + 1 / 100) ^ 2 := by
          field_simp [hr.ne']
        have hinv1 : 1 / r ≤ 10 / 67 := by
          rw [div_le_iff₀ hr]; linarith
        have hinv2 : 1 / r ^ 2 ≤ (10 / 67 : ℝ) ^ 2 := by
          rw [div_le_iff₀ (sq_pos_of_pos hr)]; nlinarith
        have h3 : 25 * 2890 * (1 / r) * (1 / r ^ 2 + 1 / 100) ^ 2 ≤
            25 * 2890 * (10 / 67 : ℝ) * ((10 / 67 : ℝ) ^ 2 + 1 / 100) ^ 2 := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hinv1 (by positivity))
            (pow_le_pow_left₀ (by positivity) (by linarith) 2) (by positivity) (by positivity)
        linarith [show 25 * 2890 * (10 / 67 : ℝ) * ((10 / 67 : ℝ) ^ 2 + 1 / 100) ^ 2 ≤ (363 / 100 : ℝ) ^ 2 by norm_num]
      nlinarith [show 0 ≤ 5 * (1 + r ^ 2 / 100) * y ^ 2 by positivity]

set_option maxHeartbeats 400000 in
theorem route252_part01_main :
    let N : ℕ := 3
    let α : ℝ := 1
    let p : ℝ := 3 / 2
    let q : ℝ := 4
    let X := EuclideanSpace ℝ (Fin N)
    let K : X → ℝ := fun z => if z = 0 then 0 else
      Real.Gamma (((N : ℝ) - α) / 2) /
        (Real.pi ^ ((N : ℝ) / 2) * (2 : ℝ) ^ α * Real.Gamma (α / 2)) * ‖z‖ ^ (α - (N : ℝ))
    let potential : (X → ℝ) → X → ℝ := fun u x => ∫ y : X, K (x - y) * |u y| ^ p
    let D : (X → ℝ) → ℝ := fun u => ∫ x : X, potential u x * |u x| ^ p
    let C : (X → ℝ) → ℝ := fun u => (∫ x : X, |u x| ^ (2 : ℕ)) / 2 + (∫ x : X, |u x| ^ q) / q
    let E : (X → ℝ) → ℝ := fun u => C u - D u / (2 * p)
    let P : (X → ℝ) → ℝ := fun u => (N : ℝ) * C u - ((N : ℝ) + α) * D u / (2 * p)
    let admissible : (X → ℝ) → Prop := fun u =>
      MemLp u 2 volume ∧ MemLp u (ENNReal.ofReal q) volume ∧ ¬ (u =ᵐ[volume] (fun _ => 0)) ∧ P u = 0
    let ground : (X → ℝ) → Prop := fun u =>
      admissible u ∧ (∀ᵐ x ∂volume, 0 ≤ u x) ∧
      (∀ᵐ x ∂volume, u x + (u x) ^ (q - 1) = potential u x * (u x) ^ (p - 1)) ∧
      (∀ w, admissible w → E u ≤ E w)
    let dec := fun (a : X) (f : X → ℝ) =>
      ∃ g : ℝ → ℝ, AntitoneOn g (Set.Ici 0) ∧ ∀ᵐ x ∂volume, f x = g ‖x - a‖
    let cap : ℝ := 277719101830822407068413473217364339758390514616179200088 / (2 : ℝ) ^ 192
    let k := (467 / 128 : ℝ)
    ∀ u : X → ℝ, ground u → dec 0 u →
      ∃ W : FieldT, (∀ᵐ x ∂volume, potential u x = vfFun x * W (tpFun x)) ∧
        let x := cfFun W
        let s := fun l : ℕ => ((l : ℝ) + 1) * (x l) ^ 2
        Summable s ∧ Summable (fun l : ℕ => ((l : ℝ) + 1) ^ 2 * (x l) ^ 2) ∧
        D u = 50 * Real.pi ^ 2 * (∑' l : ℕ, s l) ∧ D u = 9 * E u ∧
        (∑' l : ℕ, s l) ≤ 45 * cap / 7 ∧
        (∑' l : ℕ, (((l : ℝ) + 1) - k) * s l) < 0 ∧
        ∀ j : ℕ, j = 3 ∨ j = 7 →
          let M := ∑ i ∈ Finset.range j, (k - ((i : ℝ) + 1)) * s i
          0 < M ∧ (∑' l : ℕ, s (l + j)) < M / ((j : ℝ) + 1 - k) ∧
            (∑' l : ℕ, ((l + j : ℕ) + 1 : ℝ) * s (l + j)) < ((j : ℝ) + 1) * M / ((j : ℝ) + 1 - k) := by
  intro N α p q X K potential D C E P admissible ground dec cap k u hgr hdec
  rcases hgr with ⟨⟨hu2, hu4, hunz, hPu⟩, hunn, huel, hmin⟩
  have hdec0 : ∃ g : ℝ → ℝ, AntitoneOn g (Set.Ici 0) ∧ ∀ᵐ x ∂volume, u x = g ‖x‖ := by
    obtain ⟨g, hg, hgx⟩ := hdec
    exact ⟨g, hg, by simpa only [sub_zero] using hgx⟩
  -- Step 1: Extract radial regularity fRad and continuous stereographic embedding W
  obtain ⟨fRad, M1, B2, hfRad_meas, hfRad_nn, hfRad_ae, hfRad_L1, hu32_int,
    hM1_nn, hfRad_bdd, hB2_nn, hf_boot2⟩ := ground_L1_and_bdd u hu2 hu4 hunn huel hdec0
  obtain ⟨W, hembed⟩ := potential_embed_of_radial_L1_bdd u fRad M1 B2
    hfRad_meas hfRad_nn hfRad_ae hfRad_L1 hM1_nn hfRad_bdd hB2_nn hf_boot2
  -- Step 2: Energy/Pohozaev identities: D u = 9 * E u, I2 = 7 * E u, 0 < D u, I2 / (250 pi^2) < 431/10000 < cap
  have hu2_int : Integrable (fun x : X3 => |u x| ^ (2 : ℕ)) := by
    have h2 := hu2.integrable_norm_rpow (by norm_num) (by norm_num)
    refine h2.congr (Filter.Eventually.of_forall (fun x => ?_))
    simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_two]
  have hu4_int : Integrable (fun x : X3 => |u x| ^ (4 : ℝ)) := by
    have hu4' : MemLp u (ENNReal.ofReal 4) volume := hu4
    have h4 := hu4'.integrable_norm_rpow (by norm_num) ENNReal.ofReal_ne_top
    simpa only [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 4), Real.norm_eq_abs] using h4
  have hD_ae : ∀ᵐ x : X3 ∂volume,
      potentialFun u x * |u x| ^ (3 / 2 : ℝ) = |u x| ^ (2 : ℕ) + |u x| ^ (4 : ℝ) := by
    filter_upwards [hunn, huel] with x hxnn hxel
    rw [abs_of_nonneg hxnn]
    by_cases hx0 : u x = 0
    · simp [hx0]
    · have hxpos : 0 < u x := lt_of_le_of_ne hxnn (Ne.symm hx0)
      have hxel' : u x + (u x) ^ ((4 : ℝ) - 1) = potentialFun u x * (u x) ^ ((3 / 2 : ℝ) - 1) := hxel
      have hmul := congrArg (fun z => u x * z) hxel'
      have hL : u x * (u x + (u x) ^ ((4 : ℝ) - 1)) = (u x) ^ (2 : ℕ) + (u x) ^ (4 : ℝ) := by
        rw [mul_add, ← sq]
        congr 1
        calc u x * (u x) ^ ((4 : ℝ) - 1) = (u x) ^ (1 : ℝ) * (u x) ^ ((4 : ℝ) - 1) := by rw [Real.rpow_one]
          _ = (u x) ^ (1 + ((4 : ℝ) - 1)) := by rw [← Real.rpow_add hxpos]
          _ = (u x) ^ (4 : ℝ) := by congr 1; ring
      have hR : u x * (potentialFun u x * (u x) ^ ((3 / 2 : ℝ) - 1)) =
          potentialFun u x * (u x) ^ (3 / 2 : ℝ) := by
        calc u x * (potentialFun u x * (u x) ^ ((3 / 2 : ℝ) - 1))
            = potentialFun u x * ((u x) ^ (1 : ℝ) * (u x) ^ ((3 / 2 : ℝ) - 1)) := by rw [Real.rpow_one]; ring
          _ = potentialFun u x * (u x) ^ (1 + ((3 / 2 : ℝ) - 1)) := by rw [← Real.rpow_add hxpos]
          _ = potentialFun u x * (u x) ^ (3 / 2 : ℝ) := by congr 2; ring
      rw [hL, hR] at hmul
      exact hmul.symm
  have h24_int : Integrable (fun x : X3 => |u x| ^ (2 : ℕ) + |u x| ^ (4 : ℝ)) := hu2_int.add hu4_int
  have hD_int : Integrable (fun x : X3 => potentialFun u x * |u x| ^ (3 / 2 : ℝ)) :=
    h24_int.congr (hD_ae.mono (fun _ hx => hx.symm))
  have hD_eq : D u = (∫ x : X3, |u x| ^ (2 : ℕ)) + (∫ x : X3, |u x| ^ (4 : ℝ)) := by
    change ∫ x : X3, potentialFun u x * |u x| ^ (3 / 2 : ℝ) = _
    rw [integral_congr_ae hD_ae, integral_add hu2_int hu4_int]
  have hD_eq_9E : D u = 9 * E u := by
    dsimp only [E, C, P, N, α, p, q] at hPu ⊢
    linarith [hD_eq, hPu]
  have hI2_eq_7E : (∫ x : X3, (u x) ^ 2) = 7 * E u := by
    have hsq : (∫ x : X3, (u x) ^ 2) = ∫ x : X3, |u x| ^ (2 : ℕ) :=
      integral_congr_ae (Filter.Eventually.of_forall (fun x => by dsimp only; rw [sq_abs]))
    rw [hsq]
    dsimp only [E, C, P, N, α, p, q] at hPu ⊢
    linarith [hD_eq, hPu]
  have hI2_pos : 0 < ∫ x : X3, (u x) ^ 2 := by
    have hnn : 0 ≤ ∫ x : X3, (u x) ^ 2 := integral_nonneg (fun _ => sq_nonneg _)
    refine lt_of_le_of_ne hnn (Ne.symm ?_)
    intro h0
    have hint_sq : Integrable (fun x : X3 => (u x) ^ 2) :=
      hu2_int.congr (Filter.Eventually.of_forall (fun x => by dsimp only; rw [sq_abs]))
    have hae0 := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hint_sq).mp h0
    apply hunz
    filter_upwards [hae0] with x hx
    exact sq_eq_zero_iff.mp hx
  have hD_pos : 0 < D u := by linarith [hD_eq_9E, hI2_eq_7E, hI2_pos]
  obtain ⟨w, hw2, hw4, hwnz, hwP, hwE⟩ := exists_admissible_trial_le
  have hEu_le : E u ≤ E w := hmin w ⟨hw2, hw4, hwnz, hwP⟩
  have hI2_lt : (∫ x : X3, (u x) ^ 2) / (250 * Real.pi ^ 2) < 431 / 10000 := by
    rw [hI2_eq_7E]
    have h1 : 7 * E u / (250 * Real.pi ^ 2) ≤ 7 * E w / (250 * Real.pi ^ 2) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hEu_le (by norm_num)) (by positivity)
    exact lt_of_le_of_lt h1 hwE
  have h431_le_cap : (431 / 10000 : ℝ) ≤ cap := by dsimp only [cap]; norm_num
  -- Step 3: Define stereographic source Sfun and establish S ∈ L^2(mu) and pullback identities
  let S : ISet → ℝ := fun t =>
    if t.val = -1 then 0 else 5 * fRad (10 * Real.sqrt ((1 - t.val) / (1 + t.val))) / (vFun t) ^ 2
  have hS_meas : Measurable S := by
    have hset : MeasurableSet {t : ISet | t.val = -1} :=
      isClosed_eq continuous_subtype_val continuous_const |>.measurableSet
    have hrad_m : Measurable (fun t : ISet => fRad (10 * Real.sqrt ((1 - t.val) / (1 + t.val)))) :=
      hfRad_meas.comp (by fun_prop)
    have hbody : Measurable (fun t : ISet => 5 * fRad (10 * Real.sqrt ((1 - t.val) / (1 + t.val))) / (vFun t) ^ 2) :=
      (measurable_const.mul hrad_m).div (continuous_vFun.pow 2).measurable
    exact Measurable.ite hset measurable_const hbody
  have hS_nn : ∀ t : ISet, 0 ≤ S t := by
    intro t
    dsimp only [S]
    split_ifs
    · exact le_rfl
    · exact div_nonneg (mul_nonneg (by norm_num) (hfRad_nn _)) (sq_nonneg _)
  have hS_tp : ∀ x : X3, S (tpFun x) = 5 * fRad ‖x‖ / (vfFun x) ^ 2 := by
    intro x
    have htp_gt : (-1 : ℝ) < (tpFun x).val := by
      rw [tpFun_val x]; linarith [vfFun_pos x]
    have hr_eq : 10 * Real.sqrt ((1 - (tpFun x).val) / (1 + (tpFun x).val)) = ‖x‖ := by
      rw [tpFun_val x]
      have hden : (0 : ℝ) < 1 + ‖x‖ ^ 2 / 100 := by positivity
      have hfrac : (1 - (2 * vfFun x - 1)) / (1 + (2 * vfFun x - 1)) = ‖x‖ ^ 2 / 100 := by
        dsimp only [vfFun]; field_simp [hden.ne']; ring
      rw [hfrac, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg x),
        show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10)]
      ring
    dsimp only [S]
    rw [if_neg (ne_of_gt htp_gt), hr_eq, vFun_tpFun x]
  -- Pointwise spectral domination on X3
  have hdom := pointwise_spectral_dom hfRad_meas hfRad_nn hfRad_ae hu2 hI2_lt hunn huel
  have hX_S2_ae : ∀ᵐ x : X3 ∂volume,
      (vfFun x) ^ 3 * (S (tpFun x)) ^ 2 = 25 * (1 + ‖x‖ ^ 2 / 100) * |u x| ^ (3 : ℝ) := by
    filter_upwards [hfRad_ae] with x hx
    rw [hS_tp x]
    have hf2 : (fRad ‖x‖) ^ 2 = |u x| ^ (3 : ℝ) := by
      rw [← hx, ← Real.rpow_natCast (|u x| ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul (abs_nonneg _)]
      norm_num
    have hvf_ne : vfFun x ≠ 0 := (vfFun_pos x).ne'
    have hinv : (vfFun x)⁻¹ = 1 + ‖x‖ ^ 2 / 100 := inv_inv _
    calc
      (vfFun x) ^ 3 * (5 * fRad ‖x‖ / (vfFun x) ^ 2) ^ 2
        = 25 * (vfFun x)⁻¹ * (fRad ‖x‖) ^ 2 := by field_simp [hvf_ne]; ring
      _ = 25 * (1 + ‖x‖ ^ 2 / 100) * |u x| ^ (3 : ℝ) := by rw [hinv, hf2]
  have hX_S2_int : Integrable (fun x : X3 => (vfFun x) ^ 3 * (S (tpFun x)) ^ 2) := by
    refine (hD_int.const_mul (5 * (363 / 100 : ℝ))).mono'
      (((continuous_vfFun.pow 3).measurable.mul ((hS_meas.pow_const 2).comp continuous_tpFun.measurable)).aestronglyMeasurable) ?_
    filter_upwards [hX_S2_ae, hdom] with x hxeq hxd
    have hnn : 0 ≤ (vfFun x) ^ 3 * (S (tpFun x)) ^ 2 :=
      mul_nonneg (pow_nonneg (vfFun_pos x).le 3) (sq_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn, hxeq]
    linarith
  have hS2_int_mu : Integrable (fun t : ISet => (S t) ^ 2) mu :=
    (integrable_mu_iff_vf3_comp_tp (hS_meas.pow_const 2)).mpr hX_S2_int
  have hS_mem : MemLp S 2 mu := by
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hS_meas.aestronglyMeasurable,
      ENNReal.toReal_ofNat]
    have hlt : ∫⁻ t, ‖S t‖ₑ ^ (2 : ℝ) ∂mu < ∞ := by
      have heq : ∫⁻ t, ‖S t‖ₑ ^ (2 : ℝ) ∂mu = ∫⁻ t, ‖(S t) ^ 2‖ₑ ∂mu := by
        refine lintegral_congr (fun t => ?_)
        rw [Real.eNorm_eq_ofReal (hS_nn t), ENNReal.ofReal_rpow_of_nonneg (hS_nn t) (by norm_num),
          Real.rpow_two, Real.eNorm_eq_ofReal (sq_nonneg _)]
      rw [heq]; exact hS2_int_mu.2
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hlt.ne
  have hW_mem : MemLp (fun t : ISet => W t) 2 mu := memLp_of_continuous_mu W.continuous
  -- Step 4: Pullback integrals for cfFun S l, ∫ W * S dmu, and ∫ S^2 dmu
  have hcf_S : ∀ l : ℕ, cfFun S l = ((l : ℝ) + 1) * cfFun W l := by
    intro l
    have hint_SU : Integrable (fun t : ISet => S t * UFun l t) mu := memLp_two_mu_integrable_mul_U hS_mem l
    have hpull := integral_vf3_comp_tp_of_measurable (F := fun t : ISet => S t * UFun l t)
      (hS_meas.mul (continuous_U l).measurable) hint_SU
    have hae_SU : ∀ᵐ x : X3 ∂volume,
        (vfFun x) ^ 3 * (S (tpFun x) * UFun l (tpFun x)) =
          5 * (vfFun x * UFun l (tpFun x) * |u x| ^ (3 / 2 : ℝ)) := by
      filter_upwards [hfRad_ae] with x hx
      rw [hS_tp x, ← hx]
      field_simp [(vfFun_pos x).ne']
    rw [integral_congr_ae hae_SU, integral_const_mul] at hpull
    have hcfW := cf_W_eq_integral_u32 hu32_int hembed l
    have hpi_ne : 250 * Real.pi ^ 2 ≠ 0 := by positivity
    change ∫ t, S t * UFun l t ∂mu = _
    rw [hcfW]
    have hdiv : ∫ t, S t * UFun l t ∂mu =
        (5 * ∫ y : X3, vfFun y * UFun l (tpFun y) * |u y| ^ (3 / 2 : ℝ)) / (250 * Real.pi ^ 2) := by
      field_simp [hpi_ne]; linarith
    rw [hdiv]; ring
  have hWS_eq : ∫ t, W t * S t ∂mu = D u / (50 * Real.pi ^ 2) := by
    have hint_WS : Integrable (fun t : ISet => W t * S t) mu := memLp_two_mu_integrable_mul hW_mem hS_mem
    have hpull := integral_vf3_comp_tp_of_measurable (F := fun t : ISet => W t * S t)
      (W.continuous.measurable.mul hS_meas) hint_WS
    have hae_WS : ∀ᵐ x : X3 ∂volume,
        (vfFun x) ^ 3 * (W (tpFun x) * S (tpFun x)) =
          5 * (potentialFun u x * |u x| ^ (3 / 2 : ℝ)) := by
      filter_upwards [hfRad_ae] with x hx
      rw [hS_tp x, ← hx]
      have he := hembed x
      field_simp [(vfFun_pos x).ne']
      linarith [show vfFun x * W (tpFun x) * |u x| ^ (3 / 2 : ℝ) * 5 =
        5 * (potentialFun u x * |u x| ^ (3 / 2 : ℝ)) by rw [← he]; ring]
    rw [integral_congr_ae hae_WS, integral_const_mul] at hpull
    have hpi_ne : 50 * Real.pi ^ 2 ≠ 0 := by positivity
    change _ = (∫ x : X3, potentialFun u x * |u x| ^ (3 / 2 : ℝ)) / (50 * Real.pi ^ 2)
    field_simp [hpi_ne]
    linarith
  have hS2_le : ∫ t, (S t) ^ 2 ∂mu ≤ (363 / 100 : ℝ) * (∫ t, W t * S t ∂mu) := by
    have hpull := integral_vf3_comp_tp_of_measurable (hS_meas.pow_const 2) hS2_int_mu
    have hint_lhs : ∫ x : X3, (vfFun x) ^ 3 * (S (tpFun x)) ^ 2 ≤
        ∫ x : X3, (5 * (363 / 100 : ℝ)) * (potentialFun u x * |u x| ^ (3 / 2 : ℝ)) := by
      refine integral_mono_ae hX_S2_int (hD_int.const_mul _) ?_
      filter_upwards [hX_S2_ae, hdom] with x hxeq hxd
      rw [hxeq]; linarith
    rw [hpull, integral_const_mul] at hint_lhs
    rw [hWS_eq]
    have hpi_pos : (0 : ℝ) < 250 * Real.pi ^ 2 := by positivity
    have hR : (5 * (363 / 100 : ℝ)) * D u = 250 * Real.pi ^ 2 * ((363 / 100 : ℝ) * (D u / (50 * Real.pi ^ 2))) := by
      field_simp [Real.pi_pos.ne']; ring
    have hint_lhs' : 250 * Real.pi ^ 2 * ∫ t, (S t) ^ 2 ∂mu ≤ (5 * (363 / 100 : ℝ)) * D u := hint_lhs
    rw [hR] at hint_lhs'
    exact le_of_mul_le_mul_left hint_lhs' hpi_pos
  -- Step 5: Parseval & Polarization give all summability & exact spectral identities
  obtain ⟨hS_parseval_summ, hS_parseval_eq⟩ := parseval_memLp hS_mem
  obtain ⟨hWS_pol_summ, hWS_pol_eq⟩ := polarization_memLp hW_mem hS_mem
  have hs_eq_term : (fun l : ℕ => ((l : ℝ) + 1) * (cfFun W l) ^ 2) =
      fun l => cfFun W l * cfFun S l := by
    ext l; rw [hcf_S l]; ring
  have hs2_eq_term : (fun l : ℕ => ((l : ℝ) + 1) ^ 2 * (cfFun W l) ^ 2) =
      fun l => (cfFun S l) ^ 2 := by
    ext l; rw [hcf_S l]; ring
  have hs_summ : Summable (fun l : ℕ => ((l : ℝ) + 1) * (cfFun W l) ^ 2) := by
    rw [hs_eq_term]; exact hWS_pol_summ
  have hs2_summ : Summable (fun l : ℕ => ((l : ℝ) + 1) ^ 2 * (cfFun W l) ^ 2) := by
    rw [hs2_eq_term]; exact hS_parseval_summ
  have hs_tsum : (∑' l : ℕ, ((l : ℝ) + 1) * (cfFun W l) ^ 2) = D u / (50 * Real.pi ^ 2) := by
    rw [hs_eq_term, hWS_pol_eq, hWS_eq]
  have hs2_tsum : (∑' l : ℕ, ((l : ℝ) + 1) ^ 2 * (cfFun W l) ^ 2) = ∫ t, (S t) ^ 2 ∂mu := by
    rw [hs2_eq_term, hS_parseval_eq]
  have hD_eq_50 : D u = 50 * Real.pi ^ 2 * ∑' l : ℕ, ((l : ℝ) + 1) * (cfFun W l) ^ 2 := by
    rw [hs_tsum]
    have hpi_ne : 50 * Real.pi ^ 2 ≠ 0 := by positivity
    field_simp [hpi_ne]
  have hs_le_cap : (∑' l : ℕ, ((l : ℝ) + 1) * (cfFun W l) ^ 2) ≤ 45 * cap / 7 := by
    rw [hs_tsum]
    have hI2_le_cap : (∫ x : X3, (u x) ^ 2) / (250 * Real.pi ^ 2) ≤ cap := le_trans hI2_lt.le h431_le_cap
    have hrel : D u / (50 * Real.pi ^ 2) = (45 / 7 : ℝ) * ((∫ x : X3, (u x) ^ 2) / (250 * Real.pi ^ 2)) := by
      have h97 : D u = (9 / 7 : ℝ) * ∫ x : X3, (u x) ^ 2 := by linarith [hD_eq_9E, hI2_eq_7E]
      rw [h97]; field_simp [Real.pi_pos.ne']; ring
    rw [hrel]; linarith
  -- Strict spectral inequality: ∑' (((l+1) - k) * s l) < 0
  have hspec_lt : (∑' l : ℕ, (((l : ℝ) + 1) - k) * (((l : ℝ) + 1) * (cfFun W l) ^ 2)) < 0 := by
    have hrew : (fun l : ℕ => (((l : ℝ) + 1) - k) * (((l : ℝ) + 1) * (cfFun W l) ^ 2)) =
        fun (l : ℕ) => ((l : ℝ) + 1) ^ 2 * (cfFun W l) ^ 2 - k * (((l : ℝ) + 1) * (cfFun W l) ^ 2) := by
      ext l; ring
    rw [hrew, hs2_summ.tsum_sub (hs_summ.mul_left k), tsum_mul_left, hs2_tsum, hs_tsum]
    rw [hWS_eq] at hS2_le
    have hD50_pos : 0 < D u / (50 * Real.pi ^ 2) := div_pos hD_pos (by positivity)
    dsimp only [k]
    nlinarith
  -- Step 6: Tail bounds for j = 3 or j = 7
  refine ⟨W, Filter.Eventually.of_forall hembed, hs_summ, hs2_summ, hD_eq_50, hD_eq_9E, hs_le_cap, hspec_lt, ?_⟩
  intro j hj
  set s : ℕ → ℝ := fun l => ((l : ℝ) + 1) * (cfFun W l) ^ 2
  have hs_nn : ∀ l : ℕ, 0 ≤ s l := fun l => mul_nonneg (by positivity) (sq_nonneg _)
  have hdiff_summ : Summable (fun l : ℕ => (((l : ℝ) + 1) - k) * s l) := by
    have hrew : (fun l : ℕ => (((l : ℝ) + 1) - k) * s l) =
        fun (l : ℕ) => ((l : ℝ) + 1) ^ 2 * (cfFun W l) ^ 2 - k * s l := by
      ext l; dsimp only [s]; ring
    rw [hrew]
    exact hs2_summ.sub (hs_summ.mul_left k)
  have htail_eq := hdiff_summ.sum_add_tsum_nat_add j
  set M : ℝ := ∑ i ∈ Finset.range j, (k - ((i : ℝ) + 1)) * s i
  have hM_neg : ∑ i ∈ Finset.range j, (((i : ℝ) + 1) - k) * s i = -M := by
    dsimp only [M]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun i _ => by ring)
  have htail_lt_M : (∑' l : ℕ, ((((l + j : ℕ) : ℝ) + 1) - k) * s (l + j)) < M := by
    linarith [htail_eq, hM_neg, hspec_lt]
  have hjk_pos : 0 < (j : ℝ) + 1 - k := by
    dsimp only [k]
    rcases hj with rfl | rfl <;> norm_num
  have htail_summ : Summable (fun l : ℕ => ((((l + j : ℕ) : ℝ) + 1) - k) * s (l + j)) :=
    (summable_nat_add_iff j).mpr hdiff_summ
  have hs_shift_summ : Summable (fun l : ℕ => s (l + j)) := (summable_nat_add_iff j).mpr hs_summ
  have hs2_shift_summ : Summable (fun l : ℕ => (((l + j : ℕ) : ℝ) + 1) * s (l + j)) := by
    have hrew : (fun l : ℕ => (((l + j : ℕ) : ℝ) + 1) * s (l + j)) =
        fun l => (((l + j : ℕ) : ℝ) + 1) ^ 2 * (cfFun W (l + j)) ^ 2 := by
      ext l; dsimp only [s]; ring
    rw [hrew]
    exact (summable_nat_add_iff j).mpr hs2_summ
  refine ⟨?_, ?_, ?_⟩
  · -- 0 < M
    have hnn_tail : 0 ≤ ∑' l : ℕ, ((((l + j : ℕ) : ℝ) + 1) - k) * s (l + j) := by
      refine tsum_nonneg (fun l => mul_nonneg ?_ (hs_nn (l + j)))
      push_cast; linarith
    linarith
  · -- ∑' l, s (l + j) < M / ((j : ℝ) + 1 - k)
    rw [lt_div_iff₀ hjk_pos, mul_comm, ← tsum_mul_left]
    have hle : (∑' l : ℕ, ((j : ℝ) + 1 - k) * s (l + j)) ≤
        ∑' l : ℕ, ((((l + j : ℕ) : ℝ) + 1) - k) * s (l + j) := by
      refine (hs_shift_summ.mul_left _).tsum_le_tsum (fun l => ?_) htail_summ
      refine mul_le_mul_of_nonneg_right ?_ (hs_nn (l + j))
      push_cast; linarith
    linarith
  · -- ∑' l, ((l + j : ℕ) + 1) * s (l + j) < ((j : ℝ) + 1) * M / ((j : ℝ) + 1 - k)
    rw [lt_div_iff₀ hjk_pos, mul_comm, ← tsum_mul_left]
    have hle : (∑' l : ℕ, ((j : ℝ) + 1 - k) * ((((l + j : ℕ) : ℝ) + 1) * s (l + j))) ≤
        ∑' l : ℕ, ((j : ℝ) + 1) * (((((l + j : ℕ) : ℝ) + 1) - k) * s (l + j)) := by
      refine (hs2_shift_summ.mul_left _).tsum_le_tsum (fun l => ?_) (htail_summ.mul_left _)
      have hcoef : ((j : ℝ) + 1 - k) * (((l + j : ℕ) : ℝ) + 1) ≤
          ((j : ℝ) + 1) * ((((l + j : ℕ) : ℝ) + 1) - k) := by
        push_cast
        have hk_nn : 0 ≤ k := by dsimp only [k]; norm_num
        nlinarith [Nat.cast_nonneg (α := ℝ) l]
      have hmul := mul_le_mul_of_nonneg_right hcoef (hs_nn (l + j))
      linarith [show ((j : ℝ) + 1 - k) * ((((l + j : ℕ) : ℝ) + 1) * s (l + j)) =
          ((j : ℝ) + 1 - k) * (((l + j : ℕ) : ℝ) + 1) * s (l + j) by ring,
        show ((j : ℝ) + 1) * (((((l + j : ℕ) : ℝ) + 1) - k) * s (l + j)) =
          ((j : ℝ) + 1) * ((((l + j : ℕ) : ℝ) + 1) - k) * s (l + j) by ring]
    rw [tsum_mul_left, tsum_mul_left] at hle
    rw [tsum_mul_left]
    have hstrict : ((j : ℝ) + 1) * (∑' l : ℕ, ((((l + j : ℕ) : ℝ) + 1) - k) * s (l + j)) <
        ((j : ℝ) + 1) * M :=
      mul_lt_mul_of_pos_left htail_lt_M (by positivity)
    linarith

end Route252Helpers
