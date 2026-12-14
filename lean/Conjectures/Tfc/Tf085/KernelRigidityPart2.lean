import Conjectures.Tfc.Tf085.KernelRigidityPart1

open MeasureTheory Set Metric Function Real Filter Topology
open scoped ENNReal InnerProductSpace

noncomputable section
namespace TF085.KR

/-! ### Section 4: Radial integrals, two-sided cutoffs, L2 convergence, and kernelEq -/

lemma second_diff_bound_of_local_lip {h : TF082.X → ℝ} (hh : ContDiff ℝ 1 h)
    {x z : TF082.X} {M : ℝ} (hM : 0 ≤ M)
    (hlip : ∀ t ∈ Ioo (0 : ℝ) 1,
      ‖fderiv ℝ h (x + t • z) - fderiv ℝ h (x + (-t) • z)‖ ≤ 2 * M * t * ‖z‖) :
    |h (x + z) + h (x - z) - 2 * h x| ≤ 2 * M * ‖z‖ ^ 2 := by
  let g : ℝ → ℝ := fun t => h (x + t • z)
  let g' : ℝ → ℝ := fun t => (fderiv ℝ h (x + t • z)) z
  have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ => x + s • z) z t := fun t => by
    have h1 : HasDerivAt (fun s : ℝ => s • z) ((1 : ℝ) • z) t :=
      (hasDerivAt_id' t).smul_const z
    rw [one_smul] at h1
    exact h1.const_add x
  have hg : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t => by
    have hd : HasFDerivAt h (fderiv ℝ h (x + t • z)) (x + t • z) :=
      ((hh.differentiable (by decide)).differentiableAt).hasFDerivAt
    exact hd.comp_hasDerivAt t (hline t)
  let φ : ℝ → ℝ := fun t => g t + g (-t)
  have hφ : ∀ t : ℝ, HasDerivAt φ (g' t - g' (-t)) t := fun t => by
    have hneg : HasDerivAt (fun s : ℝ => g (-s)) (g' (-t) * (-1)) t :=
      (hg (-t)).comp t (hasDerivAt_id' t).neg
    convert (hg t).add hneg using 1
    ring
  have hφc : ContinuousOn φ (Icc 0 1) := fun t _ => (hφ t).continuousAt.continuousWithinAt
  obtain ⟨c₁, hc₁, hmv₁⟩ := exists_hasDerivAt_eq_slope φ (fun t => g' t - g' (-t))
    zero_lt_one hφc (fun t _ => hφ t)
  have hφ1 : φ 1 - φ 0 = h (x + z) + h (x - z) - 2 * h x := by
    simp only [φ, g, one_smul, neg_smul, zero_smul, add_zero, ← sub_eq_add_neg, sub_zero]
    ring
  rw [sub_zero, div_one] at hmv₁
  have hval : h (x + z) + h (x - z) - 2 * h x =
      (fderiv ℝ h (x + c₁ • z) - fderiv ℝ h (x + (-c₁) • z)) z := by
    rw [← hφ1, ← hmv₁]
    simp [g']
  rw [hval]
  calc
    |(fderiv ℝ h (x + c₁ • z) - fderiv ℝ h (x + (-c₁) • z)) z|
        ≤ ‖fderiv ℝ h (x + c₁ • z) - fderiv ℝ h (x + (-c₁) • z)‖ * ‖z‖ :=
      ContinuousLinearMap.le_opNorm _ z
    _ ≤ (2 * M * c₁ * ‖z‖) * ‖z‖ :=
      mul_le_mul_of_nonneg_right (hlip c₁ hc₁) (norm_nonneg z)
    _ = c₁ * (2 * M * ‖z‖ ^ 2) := by ring
    _ ≤ 1 * (2 * M * ‖z‖ ^ 2) :=
      mul_le_mul_of_nonneg_right hc₁.2.le (by positivity)
    _ = 2 * M * ‖z‖ ^ 2 := one_mul _

lemma ball_inv_sq_int {R : ℝ} (hR : 0 < R) :
    Integrable ((Metric.closedBall (0 : TF082.X) R).indicator (fun y : TF082.X => ‖y‖ ^ (-2 : ℝ)))
      volume ∧
    (∫ y : TF082.X, (Metric.closedBall (0 : TF082.X) R).indicator
      (fun y : TF082.X => ‖y‖ ^ (-2 : ℝ)) y) = TF082.σ * R := by
  let b : ℝ → ℝ := (Ioc 0 R).indicator (fun t : ℝ => t ^ (-2 : ℝ))
  let a : ℝ → ℝ := (Ioc 0 R).indicator (fun _ : ℝ => (1 : ℝ))
  have ha : Integrable a volume :=
    (integrable_indicator_iff measurableSet_Ioc).2
      (integrableOn_const measure_Ioc_lt_top.ne)
  have he : (fun t : ℝ => t ^ (Module.finrank ℝ TF082.X - 1) • b t) = a := by
    funext t
    simp only [TF082.X, finrank_euclideanSpace_fin, Nat.reduceSub, smul_eq_mul, b, a, indicator]
    split_ifs with ht
    · have hp : 0 < t := ht.1
      rw [Real.rpow_neg hp.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      field_simp [hp.ne']
    · ring
  have ea : (∫ t : ℝ, a t) = R := by
    unfold a
    rw [integral_indicator measurableSet_Ioc, setIntegral_const, Real.volume_real_Ioc_of_le hR.le]
    simp
  have hsub : support a ⊆ Ioi (0 : ℝ) := fun t ht => by
    by_contra hnot
    have hnot' : t ∉ Ioc 0 R := fun h => hnot h.1
    simp [mem_support, a, hnot'] at ht
  have hint_b : Integrable (fun y : TF082.X => b ‖y‖) volume := by
    rw [integrable_fun_norm_addHaar volume (f := b), he]
    exact ha.integrableOn
  have hval_b : (∫ y : TF082.X, b ‖y‖) = TF082.σ * R := by
    rw [integral_fun_norm_addHaar volume b, he,
      setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun t ht => notMem_support.mp (mt (@hsub t) ht)), ea, ← TF082.sphere_factor]
    simp [TF082.X, smul_eq_mul, mul_assoc]
  have hae : (fun y : TF082.X => b ‖y‖) =ᵐ[volume]
      (Metric.closedBall (0 : TF082.X) R).indicator (fun y : TF082.X => ‖y‖ ^ (-2 : ℝ)) := by
    filter_upwards [volume.ae_ne (0 : TF082.X)] with y hy
    have hpos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    by_cases hle : ‖y‖ ≤ R
    · rw [show b ‖y‖ = ‖y‖ ^ (-2 : ℝ) from indicator_of_mem (show ‖y‖ ∈ Ioc 0 R from ⟨hpos, hle⟩) _,
        indicator_of_mem (mem_closedBall_zero_iff.mpr hle)]
    · rw [show b ‖y‖ = 0 from indicator_of_notMem (fun (h : ‖y‖ ∈ Ioc 0 R) => hle h.2) _,
        indicator_of_notMem (by simpa [mem_closedBall_zero_iff] using hle)]
  exact ⟨hint_b.congr hae, (integral_congr_ae hae.symm).trans hval_b⟩

lemma outer_inv_rpow_int {p R : ℝ} (hp : 3 < p) (hR : 0 < R) :
    Integrable ((Metric.closedBall (0 : TF082.X) R)ᶜ.indicator (fun y : TF082.X => ‖y‖ ^ (-p)))
      volume ∧
    (∫ y : TF082.X, (Metric.closedBall (0 : TF082.X) R)ᶜ.indicator
      (fun y : TF082.X => ‖y‖ ^ (-p)) y) = TF082.σ * (R ^ (3 - p) / (p - 3)) := by
  let b : ℝ → ℝ := (Ioi R).indicator (fun t : ℝ => t ^ (-p))
  let a : ℝ → ℝ := (Ioi R).indicator (fun t : ℝ => t ^ (2 - p))
  have hlt : 2 - p < -1 := by linarith
  have ha : Integrable a volume :=
    (integrable_indicator_iff measurableSet_Ioi).2 ((integrableOn_Ioi_rpow_iff hR).2 hlt)
  have he : (fun t : ℝ => t ^ (Module.finrank ℝ TF082.X - 1) • b t) = a := by
    funext t
    simp only [TF082.X, finrank_euclideanSpace_fin, Nat.reduceSub, smul_eq_mul, b, a, indicator]
    split_ifs with ht
    · have htpos : 0 < t := hR.trans ht
      rw [← Real.rpow_natCast t 2, ← Real.rpow_add htpos]
      congr 1
    · ring
  have ea : (∫ t : ℝ, a t) = R ^ (3 - p) / (p - 3) := by
    unfold a
    rw [integral_indicator measurableSet_Ioi, integral_Ioi_rpow_of_lt hlt hR]
    have h1 : 2 - p + 1 = 3 - p := by ring
    have h2 : -R ^ (3 - p) / (3 - p) = R ^ (3 - p) / (p - 3) := by
      have hne : p - 3 ≠ 0 := by linarith
      have hne' : 3 - p ≠ 0 := by linarith
      field_simp
      ring
    rw [h1, h2]
  have hsub : support a ⊆ Ioi (0 : ℝ) := fun t ht => by
    by_contra hnot
    have hnot' : t ∉ Ioi R := fun h => hnot (hR.trans h)
    simp [mem_support, a, hnot'] at ht
  have heq : (fun y : TF082.X => b ‖y‖) =
      (Metric.closedBall (0 : TF082.X) R)ᶜ.indicator (fun y : TF082.X => ‖y‖ ^ (-p)) := by
    funext y
    by_cases hgt : R < ‖y‖
    · rw [show b ‖y‖ = ‖y‖ ^ (-p) from indicator_of_mem hgt _,
        indicator_of_mem (by simpa [mem_closedBall_zero_iff] using hgt)]
    · rw [show b ‖y‖ = 0 from indicator_of_notMem hgt _,
        indicator_of_notMem (by simpa [mem_closedBall_zero_iff] using hgt)]
  rw [← heq]
  constructor
  · rw [integrable_fun_norm_addHaar volume (f := b), he]
    exact ha.integrableOn
  · rw [integral_fun_norm_addHaar volume b, he,
      setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun t ht => notMem_support.mp (mt (@hsub t) ht)), ea, ← TF082.sphere_factor]
    simp [TF082.X, smul_eq_mul, mul_assoc]

lemma ball_inv_norm_scale {r : ℝ} (hr : 0 < r) :
    (∫ z in Metric.ball (0 : TF082.X) r, ‖z‖⁻¹) =
      r ^ 2 * ∫ z in Metric.ball (0 : TF082.X) 1, ‖z‖⁻¹ := by
  have h1 : (∫ z in Metric.ball (0 : TF082.X) r, ‖z‖⁻¹) =
      ∫ z : TF082.X, (Metric.ball (0 : TF082.X) r).indicator (fun z => ‖z‖⁻¹) z :=
    (integral_indicator measurableSet_ball).symm
  have h2 : (∫ z in Metric.ball (0 : TF082.X) 1, ‖z‖⁻¹) =
      ∫ z : TF082.X, (Metric.ball (0 : TF082.X) 1).indicator (fun z => ‖z‖⁻¹) z :=
    (integral_indicator measurableSet_ball).symm
  rw [h1, h2]
  have hrew : (fun z : TF082.X =>
      (Metric.ball (0 : TF082.X) 1).indicator (fun z => ‖z‖⁻¹) z) =
      fun z => r * (Metric.ball (0 : TF082.X) r).indicator (fun w => ‖w‖⁻¹) (r • z) := by
    funext z
    by_cases hz : ‖z‖ < 1
    · have hrz : ‖r • z‖ < r := by
        rw [norm_smul, Real.norm_of_nonneg hr.le]
        exact (mul_lt_iff_lt_one_right hr).mpr hz
      rw [indicator_of_mem (mem_ball_zero_iff.mpr hz),
        indicator_of_mem (mem_ball_zero_iff.mpr hrz),
        norm_smul, Real.norm_of_nonneg hr.le, mul_inv, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
    · have hrz : ¬ ‖r • z‖ < r := by
        rw [norm_smul, Real.norm_of_nonneg hr.le]
        exact fun h => hz ((mul_lt_iff_lt_one_right hr).mp h)
      rw [indicator_of_notMem (by simpa [mem_ball_zero_iff] using hz),
        indicator_of_notMem (by simpa [mem_ball_zero_iff] using hrz), mul_zero]
  rw [hrew, integral_const_mul, TF082.swap_scale hr]
  field_simp [hr.ne']

def chi (r : ℝ) (x : TF082.X) : ℝ :=
  smoothTransition (2 - ‖x‖ ^ 2 / r ^ 2)

lemma chi_contDiff (r : ℝ) (k : ℕ) : ContDiff ℝ k (chi r) :=
  smoothTransition.contDiff.comp
    (contDiff_const.sub ((contDiff_id.norm_sq ℝ).div_const _))

lemma chi_bounds (r : ℝ) (x : TF082.X) : 0 ≤ chi r x ∧ chi r x ≤ 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

lemma chi_one {r : ℝ} (hr : 0 < r) {x : TF082.X} (hx : ‖x‖ ≤ r) : chi r x = 1 := by
  apply smoothTransition.one_of_one_le
  have h1 : ‖x‖ ^ 2 / r ^ 2 ≤ 1 := by
    rw [div_le_one (pow_pos hr 2)]
    exact pow_le_pow_left₀ (norm_nonneg x) hx 2
  linarith

lemma chi_zero {r : ℝ} (hr : 0 < r) {x : TF082.X} (hx : 2 * r ≤ ‖x‖) : chi r x = 0 := by
  apply smoothTransition.zero_of_nonpos
  have h1 : 4 * r ^ 2 ≤ ‖x‖ ^ 2 := by
    have := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * r) hx 2
    linarith [show (2 * r) ^ 2 = 4 * r ^ 2 by ring]
  have h2 : 4 ≤ ‖x‖ ^ 2 / r ^ 2 := by
    rw [le_div_iff₀ (pow_pos hr 2)]
    linarith
  linarith

lemma chi_compact {r : ℝ} (hr : 0 < r) : HasCompactSupport (chi r) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : TF082.X) (2 * r))
  intro x hx
  exact mem_closedBall_zero_iff.mpr (le_of_not_gt fun hgt => hx (chi_zero hr hgt.le))

lemma chi_scale {r : ℝ} (hr : 0 < r) (x : TF082.X) :
    chi r x = chi 1 (r⁻¹ • x) := by
  unfold chi
  congr 1
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr).le, mul_pow, inv_pow, one_pow, div_one,
    inv_mul_eq_div]

lemma chi_deriv_bounds :
    ∃ B K : ℝ, 0 ≤ B ∧ 0 ≤ K ∧
      (∀ r > 0, ∀ x : TF082.X, ‖fderiv ℝ (chi r) x‖ ≤ B * r⁻¹) ∧
      (∀ r > 0, ∀ x y : TF082.X,
        ‖fderiv ℝ (chi r) x - fderiv ℝ (chi r) y‖ ≤ K * r⁻¹ ^ 2 * ‖x - y‖) := by
  obtain ⟨K₀, hlip⟩ := fderiv_lip_of_compact (chi_contDiff 1 2) (chi_compact zero_lt_one)
  have hfderiv0 : ∀ y : TF082.X, 3 < ‖y‖ → fderiv ℝ (chi 1) y = 0 := fun y hy => by
    have hball : Metric.ball y (1 / 2) ∈ 𝓝 y := Metric.ball_mem_nhds y (by norm_num)
    have hz : chi 1 =ᶠ[𝓝 y] 0 := by
      filter_upwards [hball] with u hu
      have h1 : ‖u - y‖ < 1 / 2 := by simpa [dist_eq_norm] using hu
      have h2 : ‖y‖ - ‖u‖ ≤ ‖u - y‖ := by
        rw [norm_sub_rev]
        exact norm_sub_norm_le y u
      exact chi_zero zero_lt_one (by linarith)
    exact hz.fderiv_eq.trans (by simp)
  let e4 : TF082.X := (4 : ℝ) • PiLp.single 2 (0 : Fin 3) (1 : ℝ)
  have he4 : ‖e4‖ = 4 := by simp [e4, norm_smul]
  have hfd_e4 : fderiv ℝ (chi 1) e4 = 0 := hfderiv0 e4 (by linarith)
  have hB1 : ∀ y : TF082.X, ‖fderiv ℝ (chi 1) y‖ ≤ (K₀ : ℝ) * 7 := fun y => by
    by_cases hy : 3 < ‖y‖
    · rw [hfderiv0 y hy, norm_zero]
      positivity
    · have hle : ‖y‖ ≤ 3 := not_lt.mp hy
      have hd := hlip.dist_le_mul y e4
      rw [dist_eq_norm, dist_eq_norm, hfd_e4, sub_zero] at hd
      have hnorm : ‖y - e4‖ ≤ 7 := by
        have := norm_sub_le y e4
        linarith
      exact hd.trans (mul_le_mul_of_nonneg_left hnorm K₀.coe_nonneg)
  have hfd_scale : ∀ r > 0, ∀ x : TF082.X,
      fderiv ℝ (chi r) x = r⁻¹ • fderiv ℝ (chi 1) (r⁻¹ • x) := fun r hr x => by
    have heq : chi r = fun y => chi 1 (r⁻¹ • y) := funext (chi_scale hr)
    rw [heq]
    let T : TF082.X →L[ℝ] TF082.X := r⁻¹ • ContinuousLinearMap.id ℝ TF082.X
    have h1 : HasFDerivAt (chi 1) (fderiv ℝ (chi 1) (T x)) (T x) :=
      (((chi_contDiff 1 1).differentiable (by decide)).differentiableAt).hasFDerivAt
    have hcomp : HasFDerivAt (fun y => chi 1 (T y)) ((fderiv ℝ (chi 1) (T x)).comp T) x :=
      h1.comp x T.hasFDerivAt
    have hTeq : (fderiv ℝ (chi 1) (T x)).comp T = r⁻¹ • fderiv ℝ (chi 1) (r⁻¹ • x) := by
      ext v
      simp [T]
    rw [hTeq] at hcomp
    exact hcomp.fderiv
  refine ⟨(K₀ : ℝ) * 7, (K₀ : ℝ), by positivity, K₀.coe_nonneg, ?_, ?_⟩
  · intro r hr x
    rw [hfd_scale r hr x, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr).le, mul_comm]
    exact mul_le_mul_of_nonneg_right (hB1 _) (inv_pos.mpr hr).le
  · intro r hr x y
    rw [hfd_scale r hr x, hfd_scale r hr y, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (inv_pos.mpr hr).le]
    have hd := hlip.dist_le_mul (r⁻¹ • x) (r⁻¹ • y)
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (inv_pos.mpr hr).le] at hd
    calc
      r⁻¹ * ‖fderiv ℝ (chi 1) (r⁻¹ • x) - fderiv ℝ (chi 1) (r⁻¹ • y)‖
          ≤ r⁻¹ * ((K₀ : ℝ) * (r⁻¹ * ‖x - y‖)) :=
        mul_le_mul_of_nonneg_left hd (inv_pos.mpr hr).le
      _ = (K₀ : ℝ) * r⁻¹ ^ 2 * ‖x - y‖ := by ring

lemma shell_contDiff {ρ : ℝ} (hρ : 0 < ρ) (k : ℕ) :
    ContDiff ℝ k (Dot042.shell ρ (3 : ℝ) : TF082.X → ℝ) := by
  have hbase : ContDiff ℝ k (fun x : TF082.X => 1 + ‖x‖ ^ 2 / ρ ^ 2) :=
    contDiff_const.add ((contDiff_id.norm_sq ℝ).div_const _)
  exact hbase.rpow_const_of_ne (p := -(3 : ℝ) / 2) fun x => (show (0 : ℝ) < 1 + ‖x‖ ^ 2 / ρ ^ 2 by
    positivity).ne'

lemma shell_le_one {ρ : ℝ} (x : TF082.X) :
    Dot042.shell ρ (3 : ℝ) x ≤ 1 := by
  unfold Dot042.shell
  exact Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (by positivity)) (by norm_num)

lemma shell_le_inv_cube {ρ : ℝ} (hρ : 0 < ρ) {x : TF082.X} (hx : x ≠ 0) :
    Dot042.shell ρ (3 : ℝ) x ≤ ρ ^ 3 * ‖x‖ ^ (-3 : ℝ) := by
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  unfold Dot042.shell
  have hle : ‖x‖ ^ 2 / ρ ^ 2 ≤ 1 + ‖x‖ ^ 2 / ρ ^ 2 := by linarith
  have hpow := Real.rpow_le_rpow_of_nonpos (by positivity) hle (by norm_num : -(3 : ℝ) / 2 ≤ 0)
  refine hpow.trans_eq ?_
  rw [Real.div_rpow (sq_nonneg _) (sq_nonneg _), ← Real.rpow_natCast ‖x‖ 2,
    ← Real.rpow_natCast ρ 2, ← Real.rpow_mul hxpos.le, ← Real.rpow_mul hρ.le,
    show ((2 : ℕ) : ℝ) * (-(3 : ℝ) / 2) = -3 by norm_num, Real.rpow_neg hρ.le,
    show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_inv_eq_mul, mul_comm]

lemma shell_le_inv_sq {ρ : ℝ} (hρ : 0 < ρ) {x : TF082.X} (hx : x ≠ 0) :
    Dot042.shell ρ (3 : ℝ) x ≤ (1 + ρ ^ 3) * ‖x‖ ^ (-2 : ℝ) := by
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  by_cases h1 : ‖x‖ ≤ 1
  · have hp : (1 : ℝ) ≤ ‖x‖ ^ (-2 : ℝ) := by
      rw [Real.rpow_neg hxpos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact one_le_inv₀ (pow_pos hxpos 2) |>.mpr (by nlinarith)
    have h2 : (1 : ℝ) ≤ 1 + ρ ^ 3 := by linarith [pow_nonneg hρ.le 3]
    calc
      Dot042.shell ρ (3 : ℝ) x ≤ 1 := shell_le_one x
      _ ≤ (1 + ρ ^ 3) * ‖x‖ ^ (-2 : ℝ) := by nlinarith
  · have hgt : 1 ≤ ‖x‖ := (not_le.mp h1).le
    have hpow : ‖x‖ ^ (-3 : ℝ) ≤ ‖x‖ ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hgt (by norm_num)
    calc
      Dot042.shell ρ (3 : ℝ) x ≤ ρ ^ 3 * ‖x‖ ^ (-3 : ℝ) := shell_le_inv_cube hρ hx
      _ ≤ ρ ^ 3 * ‖x‖ ^ (-2 : ℝ) := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ ≤ (1 + ρ ^ 3) * ‖x‖ ^ (-2 : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)

lemma shell_q_compare {ρ : ℝ} (hρ : 0 < ρ) {x y : TF082.X} (hxy : ‖y - x‖ ≤ 1) :
    1 + ‖x‖ ^ 2 / ρ ^ 2 ≤ (2 + 2 / ρ ^ 2) * (1 + ‖y‖ ^ 2 / ρ ^ 2) := by
  have h1 : ‖x‖ ≤ ‖y‖ + 1 := by
    have := norm_sub_le y (y - x)
    rw [sub_sub_cancel] at this
    linarith
  have h2 : ‖x‖ ^ 2 ≤ 2 * ‖y‖ ^ 2 + 2 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg x) h1 2
    nlinarith [sq_nonneg (‖y‖ - 1)]
  have h3 : ‖x‖ ^ 2 / ρ ^ 2 ≤ 2 * (‖y‖ ^ 2 / ρ ^ 2) + 2 / ρ ^ 2 := by
    have := div_le_div_of_nonneg_right h2 (sq_nonneg ρ)
    linarith [show (2 * ‖y‖ ^ 2 + 2) / ρ ^ 2 = 2 * (‖y‖ ^ 2 / ρ ^ 2) + 2 / ρ ^ 2 by ring]
  have hnn : 0 ≤ ‖y‖ ^ 2 / ρ ^ 2 := by positivity
  have hr : 0 ≤ 2 / ρ ^ 2 := by positivity
  nlinarith

lemma hasFDerivAt_norm_sq_X (x : TF082.X) :
    HasFDerivAt (fun y : TF082.X => ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have heq : (fun h : TF082.X => ‖x + h‖ ^ 2 - ‖x‖ ^ 2 - ((2 : ℝ) • innerSL ℝ x) h) =
      fun h => ‖h‖ ^ 2 := by
    funext h
    rw [norm_add_sq_real]
    simp [innerSL_apply_apply]
    ring
  rw [heq, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds (0 : TF082.X) hc] with h hh
  have hlt : ‖h‖ < c := mem_ball_zero_iff.mp hh
  rw [Real.norm_of_nonneg (sq_nonneg _), sq]
  exact mul_le_mul_of_nonneg_right hlt.le (norm_nonneg h)

lemma shell_fderiv_eq {ρ : ℝ} (hρ : 0 < ρ) (x : TF082.X) :
    fderiv ℝ (Dot042.shell ρ (3 : ℝ) : TF082.X → ℝ) x =
      (-(3 : ℝ) / ρ ^ 2 * (1 + ‖x‖ ^ 2 / ρ ^ 2) ^ (-(5 : ℝ) / 2)) • innerSL ℝ x := by
  have hnsq := hasFDerivAt_norm_sq_X x
  have hq : HasFDerivAt (fun y : TF082.X => 1 + ‖y‖ ^ 2 / ρ ^ 2)
      ((2 / ρ ^ 2) • innerSL ℝ x) x := by
    have h1 := (hnsq.mul_const (ρ ^ 2)⁻¹).const_add (1 : ℝ)
    convert h1 using 1
    · funext y; rw [div_eq_mul_inv]
    · rw [smul_smul]; congr 1; ring
  have hqpos : 0 < 1 + ‖x‖ ^ 2 / ρ ^ 2 := by positivity
  have hrpow : HasDerivAt (fun u : ℝ => u ^ (-(3 : ℝ) / 2))
      ((-(3 : ℝ) / 2) * (1 + ‖x‖ ^ 2 / ρ ^ 2) ^ (-(3 : ℝ) / 2 - 1))
      (1 + ‖x‖ ^ 2 / ρ ^ 2) :=
    Real.hasDerivAt_rpow_const (Or.inl hqpos.ne')
  have hcomp := hrpow.comp_hasFDerivAt x hq
  have hres : (-(3 : ℝ) / 2 * (1 + ‖x‖ ^ 2 / ρ ^ 2) ^ (-(3 : ℝ) / 2 - 1)) •
      ((2 / ρ ^ 2) • innerSL ℝ x) =
      (-(3 : ℝ) / ρ ^ 2 * (1 + ‖x‖ ^ 2 / ρ ^ 2) ^ (-(5 : ℝ) / 2)) • innerSL ℝ x := by
    rw [smul_smul]
    congr 1
    rw [show -(3 : ℝ) / 2 - 1 = -(5 : ℝ) / 2 by ring]
    ring
  rw [hres] at hcomp
  exact hcomp.fderiv

lemma shell_fderiv_bounds {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ D₁ D₂ : ℝ, 0 ≤ D₁ ∧ 0 ≤ D₂ ∧
      (∀ x : TF082.X, ‖fderiv ℝ (Dot042.shell ρ (3 : ℝ) : TF082.X → ℝ) x‖ ≤
        D₁ * Dot042.shell ρ (3 : ℝ) x) ∧
      (∀ x y₁ y₂ : TF082.X, ‖y₁ - x‖ ≤ 1 → ‖y₂ - x‖ ≤ 1 →
        ‖fderiv ℝ (Dot042.shell ρ (3 : ℝ) : TF082.X → ℝ) y₁ -
          fderiv ℝ (Dot042.shell ρ (3 : ℝ) : TF082.X → ℝ) y₂‖ ≤
          D₂ * Dot042.shell ρ (3 : ℝ) x * ‖y₁ - y₂‖) := by
  let q : TF082.X → ℝ := fun y => 1 + ‖y‖ ^ 2 / ρ ^ 2
  have hq_ge1 : ∀ y, 1 ≤ q y := fun y => le_add_of_nonneg_right (by positivity)
  have hq_pos : ∀ y, 0 < q y := fun y => zero_lt_one.trans_le (hq_ge1 y)
  have hnorm_le_q : ∀ y, ‖y‖ ≤ ρ * q y ^ ((1 : ℝ) / 2) := fun y => by
    rw [← Real.sqrt_eq_rpow]
    have hsq : (‖y‖ / ρ) ^ 2 ≤ q y := by
      unfold q; rw [div_pow]; linarith
    have h1 := (Real.sqrt_sq (by positivity : 0 ≤ ‖y‖ / ρ)).symm.le.trans (Real.sqrt_le_sqrt hsq)
    rwa [div_le_iff₀ hρ, mul_comm] at h1
  have habs_neg3 : |-(3 : ℝ) / ρ ^ 2| = 3 / ρ ^ 2 := by
    rw [neg_div, abs_neg, abs_of_pos (by positivity)]
  have hD1 : ∀ y : TF082.X,
      ‖fderiv ℝ (Dot042.shell ρ (3 : ℝ) : TF082.X → ℝ) y‖ ≤
        (3 / ρ) * Dot042.shell ρ (3 : ℝ) y := fun y => by
    rw [shell_fderiv_eq hρ y, norm_smul, Real.norm_eq_abs, abs_mul, habs_neg3,
      abs_of_pos (Real.rpow_pos_of_pos (hq_pos y) _)]
    have hin : ‖innerSL ℝ y‖ ≤ ‖y‖ := by
      rw [innerSL_apply_norm]
    calc
      3 / ρ ^ 2 * q y ^ (-(5 : ℝ) / 2) * ‖innerSL ℝ y‖
          ≤ 3 / ρ ^ 2 * q y ^ (-(5 : ℝ) / 2) * (ρ * q y ^ ((1 : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left (hin.trans (hnorm_le_q y)) (by positivity)
      _ = (3 / ρ) * q y ^ (-2 : ℝ) := by
        have hmul : q y ^ (-(5 : ℝ) / 2) * q y ^ ((1 : ℝ) / 2) = q y ^ (-2 : ℝ) := by
          rw [← Real.rpow_add (hq_pos y)]; congr 1; norm_num
        calc
          3 / ρ ^ 2 * q y ^ (-(5 : ℝ) / 2) * (ρ * q y ^ ((1 : ℝ) / 2))
              = (3 / ρ ^ 2 * ρ) * (q y ^ (-(5 : ℝ) / 2) * q y ^ ((1 : ℝ) / 2)) := by ring
          _ = (3 / ρ) * q y ^ (-2 : ℝ) := by rw [hmul]; field_simp [hρ.ne']
      _ ≤ (3 / ρ) * q y ^ (-(3 : ℝ) / 2) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (hq_ge1 y) (by norm_num)) (by positivity)
  let c : TF082.X → ℝ := fun y => -(3 : ℝ) / ρ ^ 2 * q y ^ (-(5 : ℝ) / 2)
  have hc_fderiv : ∀ y : TF082.X,
      HasFDerivAt c ((15 / ρ ^ 4 * q y ^ (-(7 : ℝ) / 2)) • innerSL ℝ y) y := fun y => by
    have hnsq := hasFDerivAt_norm_sq_X y
    have hq' : HasFDerivAt q ((2 / ρ ^ 2) • innerSL ℝ y) y := by
      have h1 := (hnsq.mul_const (ρ ^ 2)⁻¹).const_add (1 : ℝ)
      convert h1 using 1
      · funext z; unfold q; rw [div_eq_mul_inv]
      · rw [smul_smul]; congr 1; ring
    have hrpow : HasDerivAt (fun u : ℝ => u ^ (-(5 : ℝ) / 2))
        ((-(5 : ℝ) / 2) * q y ^ (-(5 : ℝ) / 2 - 1)) (q y) :=
      Real.hasDerivAt_rpow_const (Or.inl (hq_pos y).ne')
    have hcomp := (hrpow.comp_hasFDerivAt y hq').const_mul (-(3 : ℝ) / ρ ^ 2)
    have hres : (-(3 : ℝ) / ρ ^ 2) •
        ((-(5 : ℝ) / 2 * q y ^ (-(5 : ℝ) / 2 - 1)) • ((2 / ρ ^ 2) • innerSL ℝ y)) =
        (15 / ρ ^ 4 * q y ^ (-(7 : ℝ) / 2)) • innerSL ℝ y := by
      rw [smul_smul, smul_smul]
      congr 1
      rw [show -(5 : ℝ) / 2 - 1 = -(7 : ℝ) / 2 by ring]
      ring
    rwa [hres] at hcomp
  let A : ℝ := 2 + 2 / ρ ^ 2
  have hA_pos : 0 < A := by unfold A; positivity
  have hq_inv : ∀ x y : TF082.X, ‖y - x‖ ≤ 1 → q x ≤ A * q y ∧ q y ≤ A * q x := fun x y hxy =>
    ⟨shell_q_compare hρ hxy, shell_q_compare hρ (by rwa [norm_sub_rev])⟩
  let D₂ : ℝ := (3 / ρ ^ 2) * A ^ ((5 : ℝ) / 2) + (15 / ρ ^ 2) * A ^ ((7 : ℝ) / 2)
  refine ⟨3 / ρ, D₂, by positivity, by unfold D₂; positivity, hD1, ?_⟩
  intro x y₁ y₂ hy₁ hy₂
  rw [shell_fderiv_eq hρ y₁, shell_fderiv_eq hρ y₂]
  have hsplit : c y₁ • innerSL ℝ y₁ - c y₂ • innerSL ℝ y₂ =
      c y₁ • innerSL ℝ (y₁ - y₂) + (c y₁ - c y₂) • innerSL ℝ y₂ := by
    rw [map_sub, smul_sub, sub_smul]
    abel
  change ‖c y₁ • innerSL ℝ y₁ - c y₂ • innerSL ℝ y₂‖ ≤ D₂ * q x ^ (-(3 : ℝ) / 2) * ‖y₁ - y₂‖
  rw [hsplit]
  have hterm1 : ‖c y₁ • innerSL ℝ (y₁ - y₂)‖ ≤
      (3 / ρ ^ 2) * A ^ ((5 : ℝ) / 2) * q x ^ (-(3 : ℝ) / 2) * ‖y₁ - y₂‖ := by
    rw [norm_smul, Real.norm_eq_abs, innerSL_apply_norm]
    have habs : |c y₁| = 3 / ρ ^ 2 * q y₁ ^ (-(5 : ℝ) / 2) := by
      unfold c
      rw [abs_mul, habs_neg3, abs_of_pos (Real.rpow_pos_of_pos (hq_pos y₁) _)]
    rw [habs]
    have hq1 : q y₁ ^ (-(5 : ℝ) / 2) ≤ A ^ ((5 : ℝ) / 2) * q x ^ (-(5 : ℝ) / 2) := by
      have hcmp := (hq_inv x y₁ hy₁).1
      have hpow := Real.rpow_le_rpow_of_nonpos (hq_pos x) hcmp (by norm_num : -(5 : ℝ) / 2 ≤ 0)
      rw [Real.mul_rpow hA_pos.le (hq_pos y₁).le] at hpow
      have hinv := mul_le_mul_of_nonneg_left hpow (Real.rpow_pos_of_pos hA_pos ((5 : ℝ) / 2)).le
      rw [← mul_assoc, ← Real.rpow_add hA_pos, show (5 : ℝ) / 2 + -(5 : ℝ) / 2 = 0 by ring,
        Real.rpow_zero, one_mul] at hinv
      exact hinv
    have hq2 : q x ^ (-(5 : ℝ) / 2) ≤ q x ^ (-(3 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le (hq_ge1 x) (by norm_num)
    calc
      3 / ρ ^ 2 * q y₁ ^ (-(5 : ℝ) / 2) * ‖y₁ - y₂‖
          ≤ 3 / ρ ^ 2 * (A ^ ((5 : ℝ) / 2) * q x ^ (-(3 : ℝ) / 2)) * ‖y₁ - y₂‖ := by
        have h12 := hq1.trans (mul_le_mul_of_nonneg_left hq2 (by positivity))
        gcongr
      _ = 3 / ρ ^ 2 * A ^ ((5 : ℝ) / 2) * q x ^ (-(3 : ℝ) / 2) * ‖y₁ - y₂‖ := by ring
  have hterm2 : ‖(c y₁ - c y₂) • innerSL ℝ y₂‖ ≤
      (15 / ρ ^ 2) * A ^ ((7 : ℝ) / 2) * q x ^ (-(3 : ℝ) / 2) * ‖y₁ - y₂‖ := by
    rw [norm_smul, Real.norm_eq_abs, innerSL_apply_norm]
    let γ : ℝ → TF082.X := fun s => y₂ + s • (y₁ - y₂)
    have hγ : ∀ s : ℝ, HasDerivAt γ (y₁ - y₂) s := fun s => by
      have h1 : HasDerivAt (fun t : ℝ => t • (y₁ - y₂)) ((1 : ℝ) • (y₁ - y₂)) s :=
        (hasDerivAt_id' s).smul_const (y₁ - y₂)
      rw [one_smul] at h1
      exact h1.const_add y₂
    have hcd : ∀ s : ℝ, HasDerivAt (c ∘ γ)
        (((15 / ρ ^ 4 * q (γ s) ^ (-(7 : ℝ) / 2)) • innerSL ℝ (γ s)) (y₁ - y₂)) s := fun s =>
      (hc_fderiv (γ s)).comp_hasDerivAt s (hγ s)
    have hcc : ContinuousOn (c ∘ γ) (Icc 0 1) := fun s _ => (hcd s).continuousAt.continuousWithinAt
    obtain ⟨s, hs, hmv⟩ := exists_hasDerivAt_eq_slope (c ∘ γ) _ zero_lt_one hcc (fun t _ => hcd t)
    have hc10 : (c ∘ γ) 1 - (c ∘ γ) 0 = c y₁ - c y₂ := by
      simp [γ]
    rw [sub_zero, div_one, hc10] at hmv
    have hγs_dist : ‖γ s - x‖ ≤ 1 := by
      have hconv : γ s - x = (1 - s) • (y₂ - x) + s • (y₁ - x) := by
        unfold γ
        module
      rw [hconv]
      have h1 := norm_add_le ((1 - s) • (y₂ - x)) (s • (y₁ - x))
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [hs.2]),
        Real.norm_of_nonneg hs.1.le] at h1
      nlinarith [hs.1, hs.2, norm_nonneg (y₁ - x), norm_nonneg (y₂ - x)]
    have hc_diff : |c y₁ - c y₂| ≤ (15 / ρ ^ 3) * A ^ (3 : ℝ) * q x ^ (-3 : ℝ) * ‖y₁ - y₂‖ := by
      rw [← hmv]
      change ‖(15 / ρ ^ 4 * q (γ s) ^ (-(7 : ℝ) / 2)) * ⟪γ s, y₁ - y₂⟫_ℝ‖ ≤ _
      rw [norm_mul, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
      have hcs : |⟪γ s, y₁ - y₂⟫_ℝ| ≤ ‖γ s‖ * ‖y₁ - y₂‖ := abs_real_inner_le_norm _ _
      have hq3 : q (γ s) ^ (-3 : ℝ) ≤ A ^ (3 : ℝ) * q x ^ (-3 : ℝ) := by
        have hcmp := (hq_inv x (γ s) hγs_dist).1
        have hpow := Real.rpow_le_rpow_of_nonpos (hq_pos x) hcmp (by norm_num : (-3 : ℝ) ≤ 0)
        rw [Real.mul_rpow hA_pos.le (hq_pos (γ s)).le] at hpow
        have hinv := mul_le_mul_of_nonneg_left hpow (Real.rpow_pos_of_pos hA_pos (3 : ℝ)).le
        rw [← mul_assoc, ← Real.rpow_add hA_pos, show (3 : ℝ) + (-3 : ℝ) = 0 by ring,
          Real.rpow_zero, one_mul] at hinv
        exact hinv
      calc
        15 / ρ ^ 4 * q (γ s) ^ (-(7 : ℝ) / 2) * |⟪γ s, y₁ - y₂⟫_ℝ|
            ≤ 15 / ρ ^ 4 * q (γ s) ^ (-(7 : ℝ) / 2) * ((ρ * q (γ s) ^ ((1 : ℝ) / 2)) * ‖y₁ - y₂‖) := by
          gcongr
          exact hcs.trans (mul_le_mul_of_nonneg_right (hnorm_le_q (γ s)) (norm_nonneg _))
        _ = (15 / ρ ^ 3) * q (γ s) ^ (-3 : ℝ) * ‖y₁ - y₂‖ := by
          have hmul : q (γ s) ^ (-(7 : ℝ) / 2) * q (γ s) ^ ((1 : ℝ) / 2) = q (γ s) ^ (-3 : ℝ) := by
            rw [← Real.rpow_add (hq_pos (γ s))]; congr 1; norm_num
          calc
            15 / ρ ^ 4 * q (γ s) ^ (-(7 : ℝ) / 2) * (ρ * q (γ s) ^ ((1 : ℝ) / 2) * ‖y₁ - y₂‖)
                = (15 / ρ ^ 4 * ρ) * (q (γ s) ^ (-(7 : ℝ) / 2) * q (γ s) ^ ((1 : ℝ) / 2)) * ‖y₁ - y₂‖ := by ring
            _ = 15 / ρ ^ 3 * q (γ s) ^ (-3 : ℝ) * ‖y₁ - y₂‖ := by rw [hmul]; field_simp [hρ.ne']
        _ ≤ 15 / ρ ^ 3 * (A ^ (3 : ℝ) * q x ^ (-3 : ℝ)) * ‖y₁ - y₂‖ := by gcongr
        _ = 15 / ρ ^ 3 * A ^ (3 : ℝ) * q x ^ (-3 : ℝ) * ‖y₁ - y₂‖ := by ring
    have hy2_bd : ‖y₂‖ ≤ ρ * A ^ ((1 : ℝ) / 2) * q x ^ ((1 : ℝ) / 2) := by
      have h1 := hnorm_le_q y₂
      have h2 := Real.rpow_le_rpow (hq_pos y₂).le (hq_inv x y₂ hy₂).2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [Real.mul_rpow hA_pos.le (hq_pos x).le] at h2
      calc
        ‖y₂‖ ≤ ρ * q y₂ ^ ((1 : ℝ) / 2) := h1
        _ ≤ ρ * (A ^ ((1 : ℝ) / 2) * q x ^ ((1 : ℝ) / 2)) := mul_le_mul_of_nonneg_left h2 hρ.le
        _ = ρ * A ^ ((1 : ℝ) / 2) * q x ^ ((1 : ℝ) / 2) := by ring
    calc
      |c y₁ - c y₂| * ‖y₂‖
          ≤ (15 / ρ ^ 3 * A ^ (3 : ℝ) * q x ^ (-3 : ℝ) * ‖y₁ - y₂‖) *
              (ρ * A ^ ((1 : ℝ) / 2) * q x ^ ((1 : ℝ) / 2)) :=
        mul_le_mul hc_diff hy2_bd (norm_nonneg y₂) (by positivity)
      _ = 15 / ρ ^ 2 * A ^ ((7 : ℝ) / 2) * q x ^ (-(5 : ℝ) / 2) * ‖y₁ - y₂‖ := by
        have ha : A ^ (3 : ℝ) * A ^ ((1 : ℝ) / 2) = A ^ ((7 : ℝ) / 2) := by
          rw [← Real.rpow_add hA_pos]; congr 1; norm_num
        have hq' : q x ^ (-3 : ℝ) * q x ^ ((1 : ℝ) / 2) = q x ^ (-(5 : ℝ) / 2) := by
          rw [← Real.rpow_add (hq_pos x)]; congr 1; norm_num
        calc
          15 / ρ ^ 3 * A ^ (3 : ℝ) * q x ^ (-3 : ℝ) * ‖y₁ - y₂‖ *
              (ρ * A ^ ((1 : ℝ) / 2) * q x ^ ((1 : ℝ) / 2))
              = (15 / ρ ^ 3 * ρ) * (A ^ (3 : ℝ) * A ^ ((1 : ℝ) / 2)) *
                  (q x ^ (-3 : ℝ) * q x ^ ((1 : ℝ) / 2)) * ‖y₁ - y₂‖ := by ring
          _ = 15 / ρ ^ 2 * A ^ ((7 : ℝ) / 2) * q x ^ (-(5 : ℝ) / 2) * ‖y₁ - y₂‖ := by
            rw [ha, hq']; field_simp [hρ.ne']
      _ ≤ 15 / ρ ^ 2 * A ^ ((7 : ℝ) / 2) * q x ^ (-(3 : ℝ) / 2) * ‖y₁ - y₂‖ := by
        have hle := Real.rpow_le_rpow_of_exponent_le (hq_ge1 x) (by norm_num : -(5 : ℝ) / 2 ≤ -(3 : ℝ) / 2)
        gcongr
  have htri := norm_add_le (c y₁ • innerSL ℝ (y₁ - y₂)) ((c y₁ - c y₂) • innerSL ℝ y₂)
  unfold D₂
  linarith

lemma L_near_shell_memLp {ρ : ℝ} (hρ : 0 < ρ) :
    (∀ x : TF082.X, IntegrableOn
      (fun z : TF082.X => ‖z‖ ^ (-3 : ℝ) *
        (Dot042.shell ρ (3 : ℝ) (x + z) + Dot042.shell ρ (3 : ℝ) (x - z) -
          2 * Dot042.shell ρ (3 : ℝ) x)) (Metric.ball 0 1) volume) ∧
    MemLp (L_near (Dot042.shell ρ (3 : ℝ) : TF082.X → ℝ)) 2 volume := by
  let w : TF082.X → ℝ := Dot042.shell ρ (3 : ℝ)
  obtain ⟨_, D₂, _, hD₂, _, hlip⟩ := shell_fderiv_bounds hρ
  have hw1 : ContDiff ℝ 1 w := shell_contDiff hρ 1
  have hsd : ∀ x z : TF082.X, ‖z‖ < 1 →
      |w (x + z) + w (x - z) - 2 * w x| ≤ 2 * (D₂ * w x) * ‖z‖ ^ 2 := fun x z hz => by
    apply second_diff_bound_of_local_lip hw1 (mul_nonneg hD₂ (Dot042.shell_pos _ _ _).le)
    intro t ht
    have h1 : ‖(x + t • z) - x‖ ≤ 1 := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le]
      nlinarith [ht.2, norm_nonneg z]
    have h2 : ‖(x + (-t) • z) - x‖ ≤ 1 := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos ht.1]
      nlinarith [ht.2, norm_nonneg z]
    have hdist : ‖(x + t • z) - (x + (-t) • z)‖ = 2 * t * ‖z‖ := by
      have hsub : (x + t • z) - (x + (-t) • z) = (2 * t) • z := by
        rw [two_mul, add_smul, neg_smul]; abel
      rw [hsub, norm_smul, Real.norm_of_nonneg (by linarith [ht.1])]
    exact (hlip x _ _ h1 h2).trans_eq (by rw [hdist]; ring)
  have hint_z : ∀ x : TF082.X, IntegrableOn
      (fun z : TF082.X => ‖z‖ ^ (-3 : ℝ) * (w (x + z) + w (x - z) - 2 * w x))
      (Metric.ball 0 1) volume := fun x => by
    have hmeas : AEStronglyMeasurable
        (fun z : TF082.X => ‖z‖ ^ (-3 : ℝ) * (w (x + z) + w (x - z) - 2 * w x))
        (volume.restrict (Metric.ball 0 1)) := by
      have hc' : Continuous (fun z : TF082.X => w (x + z) + w (x - z) - 2 * w x) :=
        ((hw1.continuous.comp (continuous_const.add continuous_id)).add
          (hw1.continuous.comp (continuous_const.sub continuous_id))).sub continuous_const
      exact (show Measurable (fun z : TF082.X => ‖z‖ ^ (-3 : ℝ)) by fun_prop).aestronglyMeasurable.mul
        hc'.aestronglyMeasurable
    refine (inv_norm_ball_integrable.const_mul (2 * (D₂ * w x))).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    rw [norm_mul, Real.norm_of_nonneg (rpow_nonneg (norm_nonneg z) _), Real.norm_eq_abs]
    rcases (norm_nonneg z).eq_or_lt with hz0 | hzpos
    · simp [← hz0]
    · refine (mul_le_mul_of_nonneg_left (hsd x z (mem_ball_zero_iff.mp hz))
        (rpow_nonneg (norm_nonneg z) _)).trans_eq ?_
      rw [Real.rpow_neg hzpos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      field_simp
  refine ⟨hint_z, ?_⟩
  let I0 : ℝ := ∫ z in Metric.ball (0 : TF082.X) 1, ‖z‖⁻¹
  have hw2 : MemLp w 2 volume := Dot042.shell_two (by decide : 1 ≤ 3) hρ
  refine (hw2.const_mul (2 * D₂ * I0)).mono' (L_near_aestronglyMeasurable hw1.continuous.measurable) ?_
  filter_upwards with x
  unfold L_near
  refine (norm_integral_le_integral_norm _).trans ?_
  have hdom : ∀ z ∈ Metric.ball (0 : TF082.X) 1,
      ‖‖z‖ ^ (-3 : ℝ) * (w (x + z) + w (x - z) - 2 * w x)‖ ≤ (2 * (D₂ * w x)) * ‖z‖⁻¹ := fun z hz => by
    rw [norm_mul, Real.norm_of_nonneg (rpow_nonneg (norm_nonneg z) _), Real.norm_eq_abs]
    rcases (norm_nonneg z).eq_or_lt with hz0 | hzpos
    · simp [← hz0]
    · refine (mul_le_mul_of_nonneg_left (hsd x z (mem_ball_zero_iff.mp hz))
        (rpow_nonneg (norm_nonneg z) _)).trans_eq ?_
      rw [Real.rpow_neg hzpos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      field_simp
  calc
    (∫ z in Metric.ball (0 : TF082.X) 1, ‖‖z‖ ^ (-3 : ℝ) * (w (x + z) + w (x - z) - 2 * w x)‖)
        ≤ ∫ z in Metric.ball (0 : TF082.X) 1, (2 * (D₂ * w x)) * ‖z‖⁻¹ :=
      setIntegral_mono_on (hint_z x).norm (inv_norm_ball_integrable.const_mul _)
        measurableSet_ball hdom
    _ = 2 * D₂ * I0 * w x := by rw [integral_const_mul]; ring

lemma L_far_shell_integrableOn {ρ : ℝ} (hρ : 0 < ρ) (x : TF082.X) :
    IntegrableOn (fun z : TF082.X => ‖z‖ ^ (-3 : ℝ) * Dot042.shell ρ (3 : ℝ) (x + z))
      (Metric.ball 0 1)ᶜ volume := by
  let w : TF082.X → ℝ := Dot042.shell ρ (3 : ℝ)
  have hw_cont : Continuous w := (shell_contDiff hρ 0).continuous
  have hw_pos : ∀ y, 0 < w y := Dot042.shell_pos ρ (3 : ℝ)
  obtain ⟨hinv4_int, _⟩ := outer_inv_rpow_int (p := 4) (R := 1) (by norm_num) zero_lt_one
  let R0 : ℝ := 2 * ‖x‖ + 2
  let D : TF082.X → ℝ := fun z =>
    (Metric.closedBall (0 : TF082.X) R0).indicator (fun _ => (1 : ℝ)) z +
    (8 * ρ ^ 3) * (Metric.closedBall (0 : TF082.X) 1)ᶜ.indicator (fun z : TF082.X => ‖z‖ ^ (-4 : ℝ)) z
  have hD_int : Integrable D volume :=
    ((integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator
      measurableSet_closedBall).add (hinv4_int.const_mul _)
  have hmeas : AEStronglyMeasurable (fun z : TF082.X => ‖z‖ ^ (-3 : ℝ) * w (x + z))
      (volume.restrict (Metric.ball 0 1)ᶜ) :=
    (show Measurable (fun z : TF082.X => ‖z‖ ^ (-3 : ℝ)) by fun_prop).aestronglyMeasurable.mul
      (hw_cont.comp (continuous_const.add continuous_id)).aestronglyMeasurable
  refine hD_int.integrableOn.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_ball.compl] with z hz
  have hz1 : 1 ≤ ‖z‖ := not_lt.mp (by simpa using hz)
  have hzpos : 0 < ‖z‖ := zero_lt_one.trans_le hz1
  rw [Real.norm_of_nonneg (mul_nonneg (rpow_nonneg (norm_nonneg z) _) (hw_pos _).le)]
  by_cases hle : ‖z‖ ≤ R0
  · have hk : ‖z‖ ^ (-3 : ℝ) ≤ 1 := by
      rw [Real.rpow_neg hzpos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ hz1)
    have h1 : ‖z‖ ^ (-3 : ℝ) * w (x + z) ≤ 1 :=
      (mul_le_mul hk (shell_le_one _) (hw_pos _).le zero_le_one).trans_eq (mul_one 1)
    have hnn : 0 ≤ (8 * ρ ^ 3) * (Metric.closedBall (0 : TF082.X) 1)ᶜ.indicator
        (fun z : TF082.X => ‖z‖ ^ (-4 : ℝ)) z :=
      mul_nonneg (by positivity) (indicator_nonneg (fun _ _ => by positivity) _)
    dsimp only [D]
    rw [indicator_of_mem (mem_closedBall_zero_iff.mpr hle)]
    linarith
  · have hgt : R0 < ‖z‖ := not_le.mp hle
    have hgt1 : 1 < ‖z‖ := by unfold R0 at hgt; linarith [norm_nonneg x]
    have hxz_ge : ‖z‖ / 2 ≤ ‖x + z‖ := by
      have := norm_sub_le (x + z) x
      rw [add_sub_cancel_left] at this
      unfold R0 at hgt
      linarith
    have hxz_ne : x + z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hxz_ge)
    have hw_bd : w (x + z) ≤ 8 * ρ ^ 3 * ‖z‖ ^ (-3 : ℝ) := by
      have h1 := shell_le_inv_cube hρ hxz_ne
      have h2 := Real.rpow_le_rpow_of_nonpos (by positivity) hxz_ge (by norm_num : (-3 : ℝ) ≤ 0)
      have h3 : (‖z‖ / 2) ^ (-3 : ℝ) = 8 * ‖z‖ ^ (-3 : ℝ) := by
        rw [Real.div_rpow hzpos.le (by norm_num : (0 : ℝ) ≤ 2),
          Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
          show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        norm_num; ring
      calc
        w (x + z) ≤ ρ ^ 3 * ‖x + z‖ ^ (-3 : ℝ) := h1
        _ ≤ ρ ^ 3 * (‖z‖ / 2) ^ (-3 : ℝ) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 8 * ρ ^ 3 * ‖z‖ ^ (-3 : ℝ) := by rw [h3]; ring
    have hpow : ‖z‖ ^ (-3 : ℝ) * ‖z‖ ^ (-3 : ℝ) ≤ ‖z‖ ^ (-4 : ℝ) := by
      rw [← Real.rpow_add hzpos]
      exact Real.rpow_le_rpow_of_exponent_le hz1 (by norm_num)
    have hnn : 0 ≤ (Metric.closedBall (0 : TF082.X) R0).indicator (fun _ => (1 : ℝ)) z :=
      indicator_nonneg (fun _ _ => zero_le_one) _
    dsimp only [D]
    rw [indicator_of_mem (show z ∈ (Metric.closedBall (0 : TF082.X) 1)ᶜ by
      simpa [mem_closedBall_zero_iff] using hgt1)]
    have hprod : ‖z‖ ^ (-3 : ℝ) * w (x + z) ≤ 8 * ρ ^ 3 * ‖z‖ ^ (-4 : ℝ) := by
      calc
        ‖z‖ ^ (-3 : ℝ) * w (x + z) ≤ ‖z‖ ^ (-3 : ℝ) * (8 * ρ ^ 3 * ‖z‖ ^ (-3 : ℝ)) :=
          mul_le_mul_of_nonneg_left hw_bd (by positivity)
        _ = 8 * ρ ^ 3 * (‖z‖ ^ (-3 : ℝ) * ‖z‖ ^ (-3 : ℝ)) := by ring
        _ ≤ 8 * ρ ^ 3 * ‖z‖ ^ (-4 : ℝ) := mul_le_mul_of_nonneg_left hpow (by positivity)
    linarith

lemma L_far_shell_bd_in {ρ : ℝ} (hρ : 0 < ρ) {x : TF082.X} (hx : ‖x‖ ≤ 2) :
    L_far (Dot042.shell ρ (3 : ℝ) : TF082.X → ℝ) x ≤
      volume.real (Metric.closedBall (0 : TF082.X) 6) + 8 * ρ ^ 3 * TF082.σ := by
  let w : TF082.X → ℝ := Dot042.shell ρ (3 : ℝ)
  have hw_pos : ∀ y, 0 < w y := Dot042.shell_pos ρ (3 : ℝ)
  obtain ⟨hinv4_int, hinv4_val⟩ := outer_inv_rpow_int (p := 4) (R := 1) (by norm_num) zero_lt_one
  have hinv4_eq : (∫ y : TF082.X, (Metric.closedBall (0 : TF082.X) 1)ᶜ.indicator
      (fun y : TF082.X => ‖y‖ ^ (-4 : ℝ)) y) = TF082.σ := by
    rw [hinv4_val]; norm_num
  let D : TF082.X → ℝ := fun z =>
    (Metric.closedBall (0 : TF082.X) 6).indicator (fun _ => (1 : ℝ)) z +
    (8 * ρ ^ 3) * (Metric.closedBall (0 : TF082.X) 1)ᶜ.indicator (fun z : TF082.X => ‖z‖ ^ (-4 : ℝ)) z
  have hD1 : Integrable ((Metric.closedBall (0 : TF082.X) 6).indicator (fun _ => (1 : ℝ))) volume :=
    (integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator measurableSet_closedBall
  have hD2 : Integrable (fun z => (8 * ρ ^ 3) * (Metric.closedBall (0 : TF082.X) 1)ᶜ.indicator
      (fun y : TF082.X => ‖y‖ ^ (-4 : ℝ)) z) volume := hinv4_int.const_mul _
  have hD_int : Integrable D volume := hD1.add hD2
  have hle : ∀ z ∈ (Metric.ball (0 : TF082.X) 1)ᶜ, ‖z‖ ^ (-3 : ℝ) * w (x + z) ≤ D z := fun z hz => by
    have hz1 : 1 ≤ ‖z‖ := not_lt.mp (by simpa using hz)
    have hzpos : 0 < ‖z‖ := zero_lt_one.trans_le hz1
    by_cases h6 : ‖z‖ ≤ 6
    · have hk : ‖z‖ ^ (-3 : ℝ) ≤ 1 := by
        rw [Real.rpow_neg hzpos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact inv_le_one_of_one_le₀ (one_le_pow₀ hz1)
      have h1 : ‖z‖ ^ (-3 : ℝ) * w (x + z) ≤ 1 :=
        (mul_le_mul hk (shell_le_one _) (hw_pos _).le zero_le_one).trans_eq (mul_one 1)
      have hnn : 0 ≤ (8 * ρ ^ 3) * (Metric.closedBall (0 : TF082.X) 1)ᶜ.indicator
          (fun z : TF082.X => ‖z‖ ^ (-4 : ℝ)) z :=
        mul_nonneg (by positivity) (indicator_nonneg (fun _ _ => by positivity) _)
      dsimp only [D]
      rw [indicator_of_mem (mem_closedBall_zero_iff.mpr h6)]
      linarith
    · have hgt : 6 < ‖z‖ := not_le.mp h6
      have hxz_ge : ‖z‖ / 2 ≤ ‖x + z‖ := by
        have := norm_sub_le (x + z) x
        rw [add_sub_cancel_left] at this
        linarith
      have hxz_ne : x + z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hxz_ge)
      have hw_bd : w (x + z) ≤ 8 * ρ ^ 3 * ‖z‖ ^ (-3 : ℝ) := by
        have h1 := shell_le_inv_cube hρ hxz_ne
        have h2 := Real.rpow_le_rpow_of_nonpos (by positivity) hxz_ge (by norm_num : (-3 : ℝ) ≤ 0)
        have h3 : (‖z‖ / 2) ^ (-3 : ℝ) = 8 * ‖z‖ ^ (-3 : ℝ) := by
          rw [Real.div_rpow hzpos.le (by norm_num : (0 : ℝ) ≤ 2),
            Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
            show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          norm_num; ring
        calc
          w (x + z) ≤ ρ ^ 3 * ‖x + z‖ ^ (-3 : ℝ) := h1
          _ ≤ ρ ^ 3 * (‖z‖ / 2) ^ (-3 : ℝ) := mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = 8 * ρ ^ 3 * ‖z‖ ^ (-3 : ℝ) := by rw [h3]; ring
      have hpow : ‖z‖ ^ (-3 : ℝ) * ‖z‖ ^ (-3 : ℝ) ≤ ‖z‖ ^ (-4 : ℝ) := by
        rw [← Real.rpow_add hzpos]
        exact Real.rpow_le_rpow_of_exponent_le hz1 (by norm_num)
      have hnn : 0 ≤ (Metric.closedBall (0 : TF082.X) 6).indicator (fun _ => (1 : ℝ)) z :=
        indicator_nonneg (fun _ _ => zero_le_one) _
      dsimp only [D]
      rw [indicator_of_mem (show z ∈ (Metric.closedBall (0 : TF082.X) 1)ᶜ by
        simpa [mem_closedBall_zero_iff] using (by linarith : (1 : ℝ) < ‖z‖))]
      have hprod : ‖z‖ ^ (-3 : ℝ) * w (x + z) ≤ 8 * ρ ^ 3 * ‖z‖ ^ (-4 : ℝ) := by
        calc
          ‖z‖ ^ (-3 : ℝ) * w (x + z) ≤ ‖z‖ ^ (-3 : ℝ) * (8 * ρ ^ 3 * ‖z‖ ^ (-3 : ℝ)) :=
            mul_le_mul_of_nonneg_left hw_bd (by positivity)
          _ = 8 * ρ ^ 3 * (‖z‖ ^ (-3 : ℝ) * ‖z‖ ^ (-3 : ℝ)) := by ring
          _ ≤ 8 * ρ ^ 3 * ‖z‖ ^ (-4 : ℝ) := mul_le_mul_of_nonneg_left hpow (by positivity)
      linarith
  have hD_nn : ∀ z, 0 ≤ D z := fun z => by
    exact add_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _)
      (mul_nonneg (by positivity) (indicator_nonneg (fun _ _ => by positivity) _))
  calc
    L_far w x ≤ ∫ z in (Metric.ball (0 : TF082.X) 1)ᶜ, D z :=
      setIntegral_mono_on (L_far_shell_integrableOn hρ x) hD_int.integrableOn
        measurableSet_ball.compl hle
    _ ≤ ∫ z, D z := setIntegral_le_integral hD_int (.of_forall hD_nn)
    _ = volume.real (Metric.closedBall (0 : TF082.X) 6) + 8 * ρ ^ 3 * TF082.σ := by
      unfold D
      rw [integral_add hD1 hD2, integral_indicator measurableSet_closedBall,
        setIntegral_const, smul_eq_mul, mul_one, integral_const_mul, hinv4_eq]

lemma L_far_shell_bd_out {ρ : ℝ} (hρ : 0 < ρ) {x : TF082.X} (hx : 2 < ‖x‖) :
    L_far (Dot042.shell ρ (3 : ℝ) : TF082.X → ℝ) x ≤
      ((4 * (1 + ρ ^ 3) + 8 * ρ ^ 3 + 32 * ρ ^ 3) * TF082.σ) * ‖x‖ ^ (-2 : ℝ) := by
  let w : TF082.X → ℝ := Dot042.shell ρ (3 : ℝ)
  have hw_pos : ∀ y, 0 < w y := Dot042.shell_pos ρ (3 : ℝ)
  have hxpos : 0 < ‖x‖ := by linarith
  obtain ⟨hinv4_int, hinv4_val⟩ := outer_inv_rpow_int (p := 4) (R := 1) (by norm_num) zero_lt_one
  have hinv4_eq : (∫ y : TF082.X, (Metric.closedBall (0 : TF082.X) 1)ᶜ.indicator
      (fun y : TF082.X => ‖y‖ ^ (-4 : ℝ)) y) = TF082.σ := by
    rw [hinv4_val]; norm_num
  obtain ⟨hb1_int, hb1_val⟩ := ball_inv_sq_int (R := ‖x‖ / 2) (by positivity)
  obtain ⟨hb2_int, hb2_val⟩ := ball_inv_sq_int (R := ‖x‖) hxpos
  let G1 : TF082.X → ℝ := fun z => (8 * (1 + ρ ^ 3) * ‖x‖ ^ (-3 : ℝ)) *
    (Metric.closedBall (0 : TF082.X) (‖x‖ / 2)).indicator (fun y => ‖y‖ ^ (-2 : ℝ)) (x + z)
  let G2 : TF082.X → ℝ := fun z => (8 * ρ ^ 3 * ‖x‖ ^ (-3 : ℝ)) *
    (Metric.closedBall (0 : TF082.X) ‖x‖).indicator (fun z => ‖z‖ ^ (-2 : ℝ)) z
  let G3 : TF082.X → ℝ := fun z => (32 * ρ ^ 3 * ‖x‖ ^ (-2 : ℝ)) *
    (Metric.closedBall (0 : TF082.X) 1)ᶜ.indicator (fun y => ‖y‖ ^ (-4 : ℝ)) (x + z)
  have hG1 : Integrable G1 volume := (hb1_int.comp_add_left x).const_mul _
  have hG2 : Integrable G2 volume := hb2_int.const_mul _
  have hG3 : Integrable G3 volume := (hinv4_int.comp_add_left x).const_mul _
  have hG_nn : ∀ z, 0 ≤ G1 z + G2 z + G3 z := fun z => by
    exact add_nonneg (add_nonneg
      (mul_nonneg (by positivity) (indicator_nonneg (fun _ _ => by positivity) _))
      (mul_nonneg (by positivity) (indicator_nonneg (fun _ _ => by positivity) _)))
      (mul_nonneg (by positivity) (indicator_nonneg (fun _ _ => by positivity) _))
  have hle_ae : ∀ᵐ z ∂(volume.restrict (Metric.ball (0 : TF082.X) 1)ᶜ),
      ‖z‖ ^ (-3 : ℝ) * w (x + z) ≤ G1 z + G2 z + G3 z := by
    have hne_xz : ∀ᵐ z ∂volume, x + z ≠ 0 := by
      filter_upwards [volume.ae_ne (-x)] with z hz
      exact fun h => hz (eq_neg_of_add_eq_zero_right h)
    filter_upwards [ae_restrict_mem measurableSet_ball.compl, ae_restrict_of_ae hne_xz] with z hz hxz
    have hz1 : 1 ≤ ‖z‖ := not_lt.mp (by simpa using hz)
    have hzpos : 0 < ‖z‖ := zero_lt_one.trans_le hz1
    have hg1_nn : 0 ≤ G1 z :=
      mul_nonneg (by positivity) (indicator_nonneg (fun _ _ => by positivity) _)
    have hg2_nn : 0 ≤ G2 z :=
      mul_nonneg (by positivity) (indicator_nonneg (fun _ _ => by positivity) _)
    have hg3_nn : 0 ≤ G3 z :=
      mul_nonneg (by positivity) (indicator_nonneg (fun _ _ => by positivity) _)
    by_cases h1 : ‖x + z‖ ≤ ‖x‖ / 2
    · have hz_ge : ‖x‖ / 2 ≤ ‖z‖ := by
        have := norm_sub_le (x + z) z
        rw [add_sub_cancel_right] at this
        linarith
      have hk : ‖z‖ ^ (-3 : ℝ) ≤ 8 * ‖x‖ ^ (-3 : ℝ) := by
        have hpow := Real.rpow_le_rpow_of_nonpos (by positivity) hz_ge (by norm_num : (-3 : ℝ) ≤ 0)
        refine hpow.trans_eq ?_
        rw [Real.div_rpow hxpos.le (by norm_num : (0 : ℝ) ≤ 2),
          Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
          show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        norm_num; ring
      have hbd : ‖z‖ ^ (-3 : ℝ) * w (x + z) ≤ G1 z := by
        unfold G1
        rw [indicator_of_mem (mem_closedBall_zero_iff.mpr h1)]
        calc
          ‖z‖ ^ (-3 : ℝ) * w (x + z)
              ≤ (8 * ‖x‖ ^ (-3 : ℝ)) * ((1 + ρ ^ 3) * ‖x + z‖ ^ (-2 : ℝ)) :=
            mul_le_mul hk (shell_le_inv_sq hρ hxz) (hw_pos _).le (by positivity)
          _ = 8 * (1 + ρ ^ 3) * ‖x‖ ^ (-3 : ℝ) * ‖x + z‖ ^ (-2 : ℝ) := by ring
      linarith
    · have hgt : ‖x‖ / 2 < ‖x + z‖ := not_le.mp h1
      by_cases h2 : ‖z‖ ≤ ‖x‖
      · have hw_bd : w (x + z) ≤ 8 * ρ ^ 3 * ‖x‖ ^ (-3 : ℝ) := by
          have hpow := Real.rpow_le_rpow_of_nonpos (by positivity) hgt.le (by norm_num : (-3 : ℝ) ≤ 0)
          have heq : (‖x‖ / 2) ^ (-3 : ℝ) = 8 * ‖x‖ ^ (-3 : ℝ) := by
            rw [Real.div_rpow hxpos.le (by norm_num : (0 : ℝ) ≤ 2),
              Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
              show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            norm_num; ring
          calc
            w (x + z) ≤ ρ ^ 3 * ‖x + z‖ ^ (-3 : ℝ) := shell_le_inv_cube hρ hxz
            _ ≤ ρ ^ 3 * (‖x‖ / 2) ^ (-3 : ℝ) := mul_le_mul_of_nonneg_left hpow (by positivity)
            _ = 8 * ρ ^ 3 * ‖x‖ ^ (-3 : ℝ) := by rw [heq]; ring
        have hk : ‖z‖ ^ (-3 : ℝ) ≤ ‖z‖ ^ (-2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hz1 (by norm_num)
        have hbd : ‖z‖ ^ (-3 : ℝ) * w (x + z) ≤ G2 z := by
          unfold G2
          rw [indicator_of_mem (mem_closedBall_zero_iff.mpr h2)]
          calc
            ‖z‖ ^ (-3 : ℝ) * w (x + z) ≤ ‖z‖ ^ (-2 : ℝ) * (8 * ρ ^ 3 * ‖x‖ ^ (-3 : ℝ)) :=
              mul_le_mul hk hw_bd (hw_pos _).le (by positivity)
            _ = 8 * ρ ^ 3 * ‖x‖ ^ (-3 : ℝ) * ‖z‖ ^ (-2 : ℝ) := by ring
        linarith
      · have hzgt : ‖x‖ < ‖z‖ := not_le.mp h2
        have hxz_pos : 0 < ‖x + z‖ := norm_pos_iff.mpr hxz
        have hz_ge : ‖x + z‖ / 2 ≤ ‖z‖ := by
          have := norm_add_le x z
          linarith
        have hk : ‖z‖ ^ (-3 : ℝ) ≤ 8 * ‖x + z‖ ^ (-3 : ℝ) := by
          have hpow := Real.rpow_le_rpow_of_nonpos (by positivity) hz_ge (by norm_num : (-3 : ℝ) ≤ 0)
          refine hpow.trans_eq ?_
          rw [Real.div_rpow hxz_pos.le (by norm_num : (0 : ℝ) ≤ 2),
            Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
            show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          norm_num; ring
        have hpow2 : ‖x + z‖ ^ (-2 : ℝ) ≤ 4 * ‖x‖ ^ (-2 : ℝ) := by
          have hpow := Real.rpow_le_rpow_of_nonpos (by positivity) hgt.le (by norm_num : (-2 : ℝ) ≤ 0)
          refine hpow.trans_eq ?_
          rw [Real.div_rpow hxpos.le (by norm_num : (0 : ℝ) ≤ 2),
            Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
            show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          norm_num; ring
        have hbd : ‖z‖ ^ (-3 : ℝ) * w (x + z) ≤ G3 z := by
          unfold G3
          rw [indicator_of_mem (show x + z ∈ (Metric.closedBall (0 : TF082.X) 1)ᶜ by
            simpa [mem_closedBall_zero_iff] using (by linarith : (1 : ℝ) < ‖x + z‖))]
          have h6 : ‖x + z‖ ^ (-3 : ℝ) * ‖x + z‖ ^ (-3 : ℝ) =
              ‖x + z‖ ^ (-2 : ℝ) * ‖x + z‖ ^ (-4 : ℝ) := by
            rw [← Real.rpow_add hxz_pos, ← Real.rpow_add hxz_pos]; congr 1; norm_num
          calc
            ‖z‖ ^ (-3 : ℝ) * w (x + z)
                ≤ (8 * ‖x + z‖ ^ (-3 : ℝ)) * (ρ ^ 3 * ‖x + z‖ ^ (-3 : ℝ)) :=
              mul_le_mul hk (shell_le_inv_cube hρ hxz) (hw_pos _).le (by positivity)
            _ = 8 * ρ ^ 3 * (‖x + z‖ ^ (-2 : ℝ) * ‖x + z‖ ^ (-4 : ℝ)) := by rw [← h6]; ring
            _ ≤ 8 * ρ ^ 3 * ((4 * ‖x‖ ^ (-2 : ℝ)) * ‖x + z‖ ^ (-4 : ℝ)) := by gcongr
            _ = 32 * ρ ^ 3 * ‖x‖ ^ (-2 : ℝ) * ‖x + z‖ ^ (-4 : ℝ) := by ring
        linarith
  have hsum_int : Integrable (fun z => G1 z + G2 z + G3 z) volume := (hG1.add hG2).add hG3
  have hG1_val : (∫ z, G1 z) = 4 * (1 + ρ ^ 3) * TF082.σ * ‖x‖ ^ (-2 : ℝ) := by
    unfold G1
    rw [integral_const_mul, integral_add_left_eq_self _ x, hb1_val]
    have hpow : ‖x‖ ^ (-3 : ℝ) * ‖x‖ = ‖x‖ ^ (-2 : ℝ) := by
      rw [show (-3 : ℝ) = -2 + (-1) by norm_num, Real.rpow_add hxpos, mul_assoc,
        Real.rpow_neg_one, inv_mul_cancel₀ hxpos.ne', mul_one]
    calc
      8 * (1 + ρ ^ 3) * ‖x‖ ^ (-3 : ℝ) * (TF082.σ * (‖x‖ / 2))
          = 4 * (1 + ρ ^ 3) * TF082.σ * (‖x‖ ^ (-3 : ℝ) * ‖x‖) := by ring
      _ = 4 * (1 + ρ ^ 3) * TF082.σ * ‖x‖ ^ (-2 : ℝ) := by rw [hpow]
  have hG2_val : (∫ z, G2 z) = 8 * ρ ^ 3 * TF082.σ * ‖x‖ ^ (-2 : ℝ) := by
    unfold G2
    rw [integral_const_mul, hb2_val]
    have hpow : ‖x‖ ^ (-3 : ℝ) * ‖x‖ = ‖x‖ ^ (-2 : ℝ) := by
      rw [show (-3 : ℝ) = -2 + (-1) by norm_num, Real.rpow_add hxpos, mul_assoc,
        Real.rpow_neg_one, inv_mul_cancel₀ hxpos.ne', mul_one]
    calc
      8 * ρ ^ 3 * ‖x‖ ^ (-3 : ℝ) * (TF082.σ * ‖x‖)
          = 8 * ρ ^ 3 * TF082.σ * (‖x‖ ^ (-3 : ℝ) * ‖x‖) := by ring
      _ = 8 * ρ ^ 3 * TF082.σ * ‖x‖ ^ (-2 : ℝ) := by rw [hpow]
  have hG3_val : (∫ z, G3 z) = 32 * ρ ^ 3 * TF082.σ * ‖x‖ ^ (-2 : ℝ) := by
    unfold G3
    rw [integral_const_mul, integral_add_left_eq_self _ x, hinv4_eq]
    ring
  calc
    L_far w x ≤ ∫ z in (Metric.ball (0 : TF082.X) 1)ᶜ, (G1 z + G2 z + G3 z) :=
      integral_mono_ae (L_far_shell_integrableOn hρ x) hsum_int.integrableOn hle_ae
    _ ≤ ∫ z, (G1 z + G2 z + G3 z) := setIntegral_le_integral hsum_int (.of_forall hG_nn)
    _ = (∫ z, G1 z) + (∫ z, G2 z) + (∫ z, G3 z) := by
      have h12 : Integrable (fun z => G1 z + G2 z) volume := hG1.add hG2
      rw [integral_add h12 hG3, integral_add hG1 hG2]
    _ = ((4 * (1 + ρ ^ 3) + 8 * ρ ^ 3 + 32 * ρ ^ 3) * TF082.σ) * ‖x‖ ^ (-2 : ℝ) := by
      rw [hG1_val, hG2_val, hG3_val]; ring

lemma L_far_shell_memLp {ρ : ℝ} (hρ : 0 < ρ) :
    (∀ x : TF082.X, IntegrableOn
      (fun z : TF082.X => ‖z‖ ^ (-3 : ℝ) * Dot042.shell ρ (3 : ℝ) (x + z))
      (Metric.ball 0 1)ᶜ volume) ∧
    MemLp (L_far (Dot042.shell ρ (3 : ℝ) : TF082.X → ℝ)) 2 volume := by
  refine ⟨L_far_shell_integrableOn hρ, ?_⟩
  let w : TF082.X → ℝ := Dot042.shell ρ (3 : ℝ)
  let C0 : ℝ := volume.real (Metric.closedBall (0 : TF082.X) 6) + 8 * ρ ^ 3 * TF082.σ
  let C1 : ℝ := (4 * (1 + ρ ^ 3) + 8 * ρ ^ 3 + 32 * ρ ^ 3) * TF082.σ
  have hLfar_nn : ∀ x, 0 ≤ L_far w x := fun x =>
    setIntegral_nonneg measurableSet_ball.compl
      (fun _ _ => mul_nonneg (by positivity) (Dot042.shell_pos ρ (3 : ℝ) _).le)
  have hmem_out : MemLp ((Metric.closedBall (0 : TF082.X) 2)ᶜ.indicator
      (fun x : TF082.X => C1 * ‖x‖ ^ (-2 : ℝ))) 2 volume := by
    have hm : AEStronglyMeasurable ((Metric.closedBall (0 : TF082.X) 2)ᶜ.indicator
        (fun x : TF082.X => C1 * ‖x‖ ^ (-2 : ℝ))) volume :=
      (show Measurable (fun x : TF082.X => C1 * ‖x‖ ^ (-2 : ℝ)) by fun_prop).aestronglyMeasurable.indicator
        measurableSet_closedBall.compl
    rw [memLp_two_iff_integrable_sq hm]
    obtain ⟨h4_2, _⟩ := outer_inv_rpow_int (p := 4) (R := 2) (by norm_num) (by norm_num)
    refine (h4_2.const_mul (C1 ^ 2)).congr (.of_forall fun x => ?_)
    by_cases hx : x ∈ (Metric.closedBall (0 : TF082.X) 2)ᶜ
    · have hxpos : 0 < ‖x‖ := by
        have : 2 < ‖x‖ := by simpa [mem_closedBall_zero_iff] using hx
        linarith
      dsimp only
      rw [indicator_of_mem hx, indicator_of_mem hx, mul_pow (a := C1),
        ← Real.rpow_natCast (‖x‖ ^ (-2 : ℝ)) 2, ← Real.rpow_mul hxpos.le]
      norm_num
    · simp [hx]
  have hB_mem : MemLp (fun x : TF082.X =>
      (Metric.closedBall (0 : TF082.X) 2).indicator (fun _ => C0) x +
      (Metric.closedBall (0 : TF082.X) 2)ᶜ.indicator (fun x => C1 * ‖x‖ ^ (-2 : ℝ)) x) 2 volume :=
    (closedBall_indicator_memLp 2 C0).add hmem_out
  refine hB_mem.mono' (L_far_aestronglyMeasurable (shell_contDiff hρ 0).continuous.measurable) ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (hLfar_nn x)]
  by_cases hx : ‖x‖ ≤ 2
  · rw [indicator_of_mem (mem_closedBall_zero_iff.mpr hx),
      indicator_of_notMem (by simpa [mem_closedBall_zero_iff] using hx), add_zero]
    exact L_far_shell_bd_in hρ hx
  · have hgt : 2 < ‖x‖ := not_le.mp hx
    rw [indicator_of_notMem (by simpa [mem_closedBall_zero_iff] using hgt),
      indicator_of_mem (by simpa [mem_closedBall_zero_iff] using hgt), zero_add]
    exact L_far_shell_bd_out hρ hgt

lemma L_op_shell_memLp {κ ρ : ℝ} (hρ : 0 < ρ) :
    MemLp (L_op κ (Dot042.shell ρ (3 : ℝ) : TF082.X → ℝ)) 2 volume := by
  unfold L_op
  exact (((Dot042.shell_two (by decide : 1 ≤ 3) hρ).const_mul κ).add
    ((L_near_shell_memLp hρ).2.const_mul _)).add ((L_far_shell_memLp hρ).2.const_mul _)

lemma inner_second_diff_bound {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ M₂ : ℝ, 0 ≤ M₂ ∧ ∀ {r : ℝ}, 0 < r → r < 1 / 8 → ∀ x z : TF082.X, ‖z‖ < r →
      |(chi r (x + z) * Dot042.shell ρ (3 : ℝ) (x + z)) +
       (chi r (x - z) * Dot042.shell ρ (3 : ℝ) (x - z)) -
       2 * (chi r x * Dot042.shell ρ (3 : ℝ) x)| ≤ 2 * (M₂ * r⁻¹ ^ 2) * ‖z‖ ^ 2 := by
  let w : TF082.X → ℝ := Dot042.shell ρ (3 : ℝ)
  obtain ⟨Bχ, Kχ, hBχ, hKχ, hχ_d1, hχ_d2⟩ := chi_deriv_bounds
  obtain ⟨D₁, D₂, hD₁, hD₂, hw_d1, hw_d2⟩ := shell_fderiv_bounds hρ
  have hw_pos : ∀ y, 0 < w y := Dot042.shell_pos ρ (3 : ℝ)
  have hw1 : ContDiff ℝ 1 w := shell_contDiff hρ 1
  let M₂ : ℝ := Kχ + 2 * D₁ * Bχ + D₂
  have hM₂ : 0 ≤ M₂ := by unfold M₂; positivity
  refine ⟨M₂, hM₂, ?_⟩
  intro r hr hr8 x z hz
  let u : TF082.X → ℝ := fun y => chi r y * w y
  have hu1 : ContDiff ℝ 1 u := (chi_contDiff r 1).mul hw1
  have hu_fderiv : ∀ y, fderiv ℝ u y =
      w y • fderiv ℝ (chi r) y + chi r y • fderiv ℝ w y := fun y => by
    have h1 : HasFDerivAt (chi r) (fderiv ℝ (chi r) y) y :=
      (((chi_contDiff r 1).differentiable (by decide)).differentiableAt).hasFDerivAt
    have h2 : HasFDerivAt w (fderiv ℝ w y) y :=
      ((hw1.differentiable (by decide)).differentiableAt).hasFDerivAt
    have hm := h1.mul h2
    convert hm.fderiv using 1
    ext v
    simp
    ring
  change |u (x + z) + u (x - z) - 2 * u x| ≤ 2 * (M₂ * r⁻¹ ^ 2) * ‖z‖ ^ 2
  apply second_diff_bound_of_local_lip hu1 (by positivity)
  intro t ht
  let y₁ := x + t • z
  let y₂ := x + (-t) • z
  have hy₁ : ‖y₁ - x‖ ≤ 1 := by
    simp only [y₁, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le]
    nlinarith [ht.2, norm_nonneg z]
  have hy₂ : ‖y₂ - x‖ ≤ 1 := by
    simp only [y₂, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos ht.1]
    nlinarith [ht.2, norm_nonneg z]
  have hdist : ‖y₁ - y₂‖ = 2 * t * ‖z‖ := by
    have hsub : y₁ - y₂ = (2 * t) • z := by
      simp only [y₁, y₂]; rw [two_mul, add_smul, neg_smul]; abel
    rw [hsub, norm_smul, Real.norm_of_nonneg (by linarith [ht.1])]
  have hchi_lip : |chi r y₁ - chi r y₂| ≤ Bχ * r⁻¹ * ‖y₁ - y₂‖ := by
    let γ : ℝ → TF082.X := fun s => y₂ + s • (y₁ - y₂)
    have hγ : ∀ s : ℝ, HasDerivAt γ (y₁ - y₂) s := fun s => by
      have h1 : HasDerivAt (fun τ : ℝ => τ • (y₁ - y₂)) ((1 : ℝ) • (y₁ - y₂)) s :=
        (hasDerivAt_id' s).smul_const (y₁ - y₂)
      rw [one_smul] at h1
      exact h1.const_add y₂
    have hd : ∀ s : ℝ, HasDerivAt (chi r ∘ γ) (fderiv ℝ (chi r) (γ s) (y₁ - y₂)) s := fun s =>
      ((((chi_contDiff r 1).differentiable (by decide)).differentiableAt).hasFDerivAt).comp_hasDerivAt
        s (hγ s)
    obtain ⟨s, _, hmv⟩ := exists_hasDerivAt_eq_slope (chi r ∘ γ) _ zero_lt_one
      (fun τ _ => (hd τ).continuousAt.continuousWithinAt) (fun τ _ => hd τ)
    have heq : (chi r ∘ γ) 1 - (chi r ∘ γ) 0 = chi r y₁ - chi r y₂ := by simp [γ]
    rw [sub_zero, div_one, heq] at hmv
    rw [← hmv]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hχ_d1 r hr (γ s)) (norm_nonneg (y₁ - y₂)))
  have hw_lip : |w y₁ - w y₂| ≤ D₁ * ‖y₁ - y₂‖ := by
    let γ : ℝ → TF082.X := fun s => y₂ + s • (y₁ - y₂)
    have hγ : ∀ s : ℝ, HasDerivAt γ (y₁ - y₂) s := fun s => by
      have h1 : HasDerivAt (fun τ : ℝ => τ • (y₁ - y₂)) ((1 : ℝ) • (y₁ - y₂)) s :=
        (hasDerivAt_id' s).smul_const (y₁ - y₂)
      rw [one_smul] at h1
      exact h1.const_add y₂
    have hd : ∀ s : ℝ, HasDerivAt (w ∘ γ) (fderiv ℝ w (γ s) (y₁ - y₂)) s := fun s =>
      ((hw1.differentiable (by decide)).differentiableAt.hasFDerivAt).comp_hasDerivAt s (hγ s)
    obtain ⟨s, _, hmv⟩ := exists_hasDerivAt_eq_slope (w ∘ γ) _ zero_lt_one
      (fun τ _ => (hd τ).continuousAt.continuousWithinAt) (fun τ _ => hd τ)
    have heq : (w ∘ γ) 1 - (w ∘ γ) 0 = w y₁ - w y₂ := by simp [γ]
    rw [sub_zero, div_one, heq] at hmv
    rw [← hmv, ← Real.norm_eq_abs]
    refine (ContinuousLinearMap.le_opNorm (fderiv ℝ w (γ s)) (y₁ - y₂)).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg (y₁ - y₂)))
    exact (hw_d1 (γ s)).trans (mul_le_of_le_one_right hD₁ (shell_le_one _))
  have hsplit : fderiv ℝ u y₁ - fderiv ℝ u y₂ =
      (w y₁ • (fderiv ℝ (chi r) y₁ - fderiv ℝ (chi r) y₂) +
        (w y₁ - w y₂) • fderiv ℝ (chi r) y₂) +
      (chi r y₁ • (fderiv ℝ w y₁ - fderiv ℝ w y₂) +
        (chi r y₁ - chi r y₂) • fderiv ℝ w y₂) := by
    rw [hu_fderiv y₁, hu_fderiv y₂, smul_sub, sub_smul, smul_sub, sub_smul]
    abel
  rw [hsplit]
  have h1 : ‖w y₁ • (fderiv ℝ (chi r) y₁ - fderiv ℝ (chi r) y₂)‖ ≤
      Kχ * r⁻¹ ^ 2 * ‖y₁ - y₂‖ := by
    rw [norm_smul, Real.norm_of_nonneg (hw_pos _).le]
    exact (mul_le_of_le_one_left (norm_nonneg _) (shell_le_one _)).trans (hχ_d2 r hr y₁ y₂)
  have h2 : ‖(w y₁ - w y₂) • fderiv ℝ (chi r) y₂‖ ≤ D₁ * Bχ * r⁻¹ * ‖y₁ - y₂‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    calc
      |w y₁ - w y₂| * ‖fderiv ℝ (chi r) y₂‖
          ≤ (D₁ * ‖y₁ - y₂‖) * (Bχ * r⁻¹) :=
        mul_le_mul hw_lip (hχ_d1 r hr y₂) (norm_nonneg _) (by positivity)
      _ = D₁ * Bχ * r⁻¹ * ‖y₁ - y₂‖ := by ring
  have h3 : ‖chi r y₁ • (fderiv ℝ w y₁ - fderiv ℝ w y₂)‖ ≤ D₂ * ‖y₁ - y₂‖ := by
    rw [norm_smul, Real.norm_of_nonneg (chi_bounds r y₁).1]
    refine (mul_le_of_le_one_left (norm_nonneg _) (chi_bounds r y₁).2).trans ?_
    exact (hw_d2 x y₁ y₂ hy₁ hy₂).trans
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hD₂ (shell_le_one x)) (norm_nonneg _))
  have h4 : ‖(chi r y₁ - chi r y₂) • fderiv ℝ w y₂‖ ≤ Bχ * D₁ * r⁻¹ * ‖y₁ - y₂‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    calc
      |chi r y₁ - chi r y₂| * ‖fderiv ℝ w y₂‖
          ≤ (Bχ * r⁻¹ * ‖y₁ - y₂‖) * D₁ :=
        mul_le_mul hchi_lip ((hw_d1 y₂).trans (mul_le_of_le_one_right hD₁ (shell_le_one _)))
          (norm_nonneg _) (by positivity)
      _ = Bχ * D₁ * r⁻¹ * ‖y₁ - y₂‖ := by ring
  have hrinv : 1 ≤ r⁻¹ := one_le_inv₀ hr |>.mpr (by linarith)
  have hrinv2 : r⁻¹ ≤ r⁻¹ ^ 2 := by nlinarith
  have h1le2 : (1 : ℝ) ≤ r⁻¹ ^ 2 := by nlinarith
  have htri1 := norm_add_le
    (w y₁ • (fderiv ℝ (chi r) y₁ - fderiv ℝ (chi r) y₂) + (w y₁ - w y₂) • fderiv ℝ (chi r) y₂)
    (chi r y₁ • (fderiv ℝ w y₁ - fderiv ℝ w y₂) + (chi r y₁ - chi r y₂) • fderiv ℝ w y₂)
  have htri2 := norm_add_le
    (w y₁ • (fderiv ℝ (chi r) y₁ - fderiv ℝ (chi r) y₂))
    ((w y₁ - w y₂) • fderiv ℝ (chi r) y₂)
  have htri3 := norm_add_le
    (chi r y₁ • (fderiv ℝ w y₁ - fderiv ℝ w y₂))
    ((chi r y₁ - chi r y₂) • fderiv ℝ w y₂)
  have hsum : Kχ * r⁻¹ ^ 2 * ‖y₁ - y₂‖ + D₁ * Bχ * r⁻¹ * ‖y₁ - y₂‖ +
      D₂ * ‖y₁ - y₂‖ + Bχ * D₁ * r⁻¹ * ‖y₁ - y₂‖ ≤ M₂ * r⁻¹ ^ 2 * ‖y₁ - y₂‖ := by
    unfold M₂
    have ha : D₁ * Bχ * r⁻¹ ≤ D₁ * Bχ * r⁻¹ ^ 2 :=
      mul_le_mul_of_nonneg_left hrinv2 (by positivity)
    have hb : D₂ ≤ D₂ * r⁻¹ ^ 2 := le_mul_of_one_le_right hD₂ h1le2
    nlinarith [norm_nonneg (y₁ - y₂)]
  have hbound : ‖(w y₁ • (fderiv ℝ (chi r) y₁ - fderiv ℝ (chi r) y₂) +
      (w y₁ - w y₂) • fderiv ℝ (chi r) y₂) +
      (chi r y₁ • (fderiv ℝ w y₁ - fderiv ℝ w y₂) +
      (chi r y₁ - chi r y₂) • fderiv ℝ w y₂)‖ ≤ M₂ * r⁻¹ ^ 2 * ‖y₁ - y₂‖ := by linarith
  rw [hdist] at hbound
  linarith

lemma L_op_inner_pt_in {κ ρ r M₂ : ℝ} (hρ : 0 < ρ) (hr : 0 < r) (hr8 : r < 1 / 8)
    (hM₂ : 0 ≤ M₂)
    (hsd : ∀ x z : TF082.X, ‖z‖ < r →
      |(chi r (x + z) * Dot042.shell ρ (3 : ℝ) (x + z)) +
       (chi r (x - z) * Dot042.shell ρ (3 : ℝ) (x - z)) -
       2 * (chi r x * Dot042.shell ρ (3 : ℝ) x)| ≤ 2 * (M₂ * r⁻¹ ^ 2) * ‖z‖ ^ 2)
    {x : TF082.X} (hx : ‖x‖ ≤ 4 * r) :
    |L_op κ (fun y => chi r y * Dot042.shell ρ (3 : ℝ) y) x| ≤
      (|κ| + (1 / (2 * TF082.σ)) * (2 * M₂ * (∫ z in Metric.ball (0 : TF082.X) 1, ‖z‖⁻¹) +
        4 * TF082.σ)) * r⁻¹ := by
  let w : TF082.X → ℝ := Dot042.shell ρ (3 : ℝ)
  let u : TF082.X → ℝ := fun y => chi r y * w y
  let I0 : ℝ := ∫ z in Metric.ball (0 : TF082.X) 1, ‖z‖⁻¹
  have hI0_nn : 0 ≤ I0 := setIntegral_nonneg measurableSet_ball (fun _ _ => by positivity)
  have hw_pos : ∀ y, 0 < w y := Dot042.shell_pos ρ (3 : ℝ)
  have hu_cont : Continuous u := (chi_contDiff r 0).continuous.mul (shell_contDiff hρ 0).continuous
  have hu_nn : ∀ y, 0 ≤ u y := fun y => mul_nonneg (chi_bounds r y).1 (hw_pos y).le
  have hu_le1 : ∀ y, u y ≤ 1 := fun y =>
    (mul_le_mul (chi_bounds r y).2 (shell_le_one y) (hw_pos y).le zero_le_one).trans_eq (mul_one 1)
  have hu_zero : ∀ y, 2 * r ≤ ‖y‖ → u y = 0 := fun y hy => by simp [u, chi_zero hr hy]
  have hfar0 : L_far u x = 0 := by
    unfold L_far
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro z hz
    have hz1 : 1 ≤ ‖z‖ := not_lt.mp (by simpa using hz)
    have hxz : 2 * r ≤ ‖x + z‖ := by
      have := norm_sub_le (x + z) x
      rw [add_sub_cancel_left] at this
      linarith
    rw [hu_zero (x + z) hxz, mul_zero]
  have hlayer_nn : ∀ z : TF082.X, 0 ≤ TF082.layer r 1 z := fun z => by
    unfold TF082.layer
    exact indicator_nonneg (fun t ht => by have : 0 < t := hr.trans_le ht.1; positivity) _
  have hnear_le : |L_near u x| ≤ (2 * M₂ * I0 + 4 * TF082.σ) * r⁻¹ := by
    unfold L_near
    refine (abs_integral_le_integral_abs).trans ?_
    let G : TF082.X → ℝ := fun z =>
      (Metric.ball (0 : TF082.X) r).indicator (fun z => (2 * M₂ * r⁻¹ ^ 2) * ‖z‖⁻¹) z +
      4 * TF082.layer r 1 z
    have hG1 : Integrable ((Metric.ball (0 : TF082.X) r).indicator
        (fun z : TF082.X => (2 * M₂ * r⁻¹ ^ 2) * ‖z‖⁻¹)) volume := by
      have hsub : Metric.ball (0 : TF082.X) r ⊆ Metric.ball 0 1 :=
        Metric.ball_subset_ball (by linarith)
      exact (integrable_indicator_iff measurableSet_ball).mpr
        ((inv_norm_ball_integrable.mono_set hsub).const_mul _)
    obtain ⟨hlay_int, hlay_val⟩ := TF082.layer_int hr (by linarith : r ≤ 1)
    have hG_int : Integrable G volume := hG1.add (hlay_int.const_mul 4)
    have hG_nn : ∀ z, 0 ≤ G z := fun z => by
      exact add_nonneg (indicator_nonneg (fun _ _ => by positivity) _)
        (mul_nonneg (by norm_num) (hlayer_nn z))
    have hdom : ∀ z ∈ Metric.ball (0 : TF082.X) 1,
        |‖z‖ ^ (-3 : ℝ) * (u (x + z) + u (x - z) - 2 * u x)| ≤ G z := fun z hz => by
      have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      rw [abs_mul, abs_of_nonneg (rpow_nonneg (norm_nonneg z) _)]
      by_cases hzr : ‖z‖ < r
      · have hsd' := hsd x z hzr
        have hnn : 0 ≤ 4 * TF082.layer r 1 z := mul_nonneg (by norm_num) (hlayer_nn z)
        dsimp only [G]
        rw [indicator_of_mem (mem_ball_zero_iff.mpr hzr)]
        rcases (norm_nonneg z).eq_or_lt with hz0 | hzpos
        · simp [← hz0, hnn]
        · have h1 : ‖z‖ ^ (-3 : ℝ) * |u (x + z) + u (x - z) - 2 * u x| ≤
              2 * M₂ * r⁻¹ ^ 2 * ‖z‖⁻¹ := by
            refine (mul_le_mul_of_nonneg_left hsd' (by positivity)).trans_eq ?_
            rw [Real.rpow_neg hzpos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            field_simp
          linarith
      · have hge : r ≤ ‖z‖ := not_lt.mp hzr
        have hzpos : 0 < ‖z‖ := hr.trans_le hge
        have h4 : |u (x + z) + u (x - z) - 2 * u x| ≤ 4 := by
          have h1 := hu_nn (x + z); have h2 := hu_le1 (x + z)
          have h3 := hu_nn (x - z); have h4' := hu_le1 (x - z)
          have h5 := hu_nn x; have h6 := hu_le1 x
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        have hlay : TF082.layer r 1 z = ‖z‖ ^ (-3 : ℝ) := by
          unfold TF082.layer
          rw [indicator_of_mem (show ‖z‖ ∈ Icc r 1 from ⟨hge, hz1.le⟩),
            Real.rpow_neg hzpos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        have hnn : 0 ≤ (Metric.ball (0 : TF082.X) r).indicator
            (fun z : TF082.X => (2 * M₂ * r⁻¹ ^ 2) * ‖z‖⁻¹) z :=
          indicator_nonneg (fun _ _ => by positivity) _
        dsimp only [G]
        rw [hlay]
        have h1 : ‖z‖ ^ (-3 : ℝ) * |u (x + z) + u (x - z) - 2 * u x| ≤ 4 * ‖z‖ ^ (-3 : ℝ) := by
          linarith [mul_le_mul_of_nonneg_left h4 (rpow_nonneg (norm_nonneg z) (-3 : ℝ))]
        linarith
    have hmeas : AEStronglyMeasurable
        (fun z : TF082.X => |‖z‖ ^ (-3 : ℝ) * (u (x + z) + u (x - z) - 2 * u x)|)
        (volume.restrict (Metric.ball 0 1)) := by
      have hc' : Continuous (fun z : TF082.X => u (x + z) + u (x - z) - 2 * u x) :=
        ((hu_cont.comp (continuous_const.add continuous_id)).add
          (hu_cont.comp (continuous_const.sub continuous_id))).sub continuous_const
      exact continuous_abs.comp_aestronglyMeasurable
        ((show Measurable (fun z : TF082.X => ‖z‖ ^ (-3 : ℝ)) by fun_prop).aestronglyMeasurable.mul
          hc'.aestronglyMeasurable)
    have hint_lhs : IntegrableOn
        (fun z : TF082.X => |‖z‖ ^ (-3 : ℝ) * (u (x + z) + u (x - z) - 2 * u x)|)
        (Metric.ball 0 1) volume :=
      hG_int.integrableOn.mono' hmeas ((ae_restrict_iff' measurableSet_ball).mpr
        (.of_forall fun z hz => by rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hdom z hz))
    have hG1_val : (∫ z, (Metric.ball (0 : TF082.X) r).indicator
        (fun z : TF082.X => (2 * M₂ * r⁻¹ ^ 2) * ‖z‖⁻¹) z) = 2 * M₂ * I0 := by
      rw [integral_indicator measurableSet_ball, integral_const_mul, ball_inv_norm_scale hr]
      change 2 * M₂ * r⁻¹ ^ 2 * (r ^ 2 * I0) = 2 * M₂ * I0
      field_simp [hr.ne']
    have hlog_le : -Real.log r ≤ r⁻¹ := by
      rw [← Real.log_inv]
      linarith [Real.log_le_sub_one_of_pos (inv_pos.mpr hr)]
    have hrinv : 1 ≤ r⁻¹ := one_le_inv₀ hr |>.mpr (by linarith)
    calc
      (∫ z in Metric.ball (0 : TF082.X) 1,
          |‖z‖ ^ (-3 : ℝ) * (u (x + z) + u (x - z) - 2 * u x)|)
          ≤ ∫ z in Metric.ball (0 : TF082.X) 1, G z :=
        setIntegral_mono_on hint_lhs hG_int.integrableOn measurableSet_ball hdom
      _ ≤ ∫ z, G z := setIntegral_le_integral hG_int (.of_forall hG_nn)
      _ = 2 * M₂ * I0 + 4 * (TF082.σ * (Real.log 1 - Real.log r)) := by
        unfold G
        rw [integral_add hG1 (hlay_int.const_mul 4), hG1_val, integral_const_mul, hlay_val]
      _ ≤ (2 * M₂ * I0 + 4 * TF082.σ) * r⁻¹ := by
        rw [Real.log_one, zero_sub]
        have h1 : 2 * M₂ * I0 ≤ 2 * M₂ * I0 * r⁻¹ :=
          le_mul_of_one_le_right (by positivity) hrinv
        have h2 : 4 * (TF082.σ * -Real.log r) ≤ 4 * TF082.σ * r⁻¹ := by
          have := mul_le_mul_of_nonneg_left hlog_le
            (by have := sigma_pos; positivity : 0 ≤ 4 * TF082.σ)
          linarith
        linarith
  have hrinv : 1 ≤ r⁻¹ := one_le_inv₀ hr |>.mpr (by linarith)
  have hku : |κ * u x| ≤ |κ| * r⁻¹ := by
    rw [abs_mul, abs_of_nonneg (hu_nn x)]
    exact (mul_le_of_le_one_right (abs_nonneg κ) (hu_le1 x)).trans
      (le_mul_of_one_le_right (abs_nonneg κ) hrinv)
  have h2 : |(1 / (2 * TF082.σ)) * L_near u x| ≤
      (1 / (2 * TF082.σ)) * ((2 * M₂ * I0 + 4 * TF082.σ) * r⁻¹) := by
    rw [abs_mul, abs_of_pos (show 0 < 1 / (2 * TF082.σ) by have := sigma_pos; positivity)]
    exact mul_le_mul_of_nonneg_left hnear_le
      (show 0 ≤ 1 / (2 * TF082.σ) by have := sigma_pos; positivity)
  have htri := abs_add_le (κ * u x) ((1 / (2 * TF082.σ)) * L_near u x)
  change |L_op κ u x| ≤ _
  unfold L_op
  rw [hfar0, mul_zero, add_zero]
  linarith

lemma L_op_inner_pt_out {κ ρ r : ℝ} (hρ : 0 < ρ) (hr : 0 < r)
    {x : TF082.X} (hx : 4 * r < ‖x‖) :
    |L_op κ (fun y => chi r y * Dot042.shell ρ (3 : ℝ) y) x| ≤
      (((1 / (2 * TF082.σ)) * 16 + (1 / TF082.σ) * 8) *
        (8 * volume.real (Metric.closedBall (0 : TF082.X) 1))) * r ^ 3 * ‖x‖ ^ (-3 : ℝ) := by
  let w : TF082.X → ℝ := Dot042.shell ρ (3 : ℝ)
  let u : TF082.X → ℝ := fun y => chi r y * w y
  let V1 : ℝ := volume.real (Metric.closedBall (0 : TF082.X) 1)
  have hw_pos : ∀ y, 0 < w y := Dot042.shell_pos ρ (3 : ℝ)
  have hu_cont : Continuous u := (chi_contDiff r 0).continuous.mul (shell_contDiff hρ 0).continuous
  have hu_comp : HasCompactSupport u := (chi_compact hr).mul_right
  have hu_nn : ∀ y, 0 ≤ u y := fun y => mul_nonneg (chi_bounds r y).1 (hw_pos y).le
  have hu_le1 : ∀ y, u y ≤ 1 := fun y =>
    (mul_le_mul (chi_bounds r y).2 (shell_le_one y) (hw_pos y).le zero_le_one).trans_eq (mul_one 1)
  have hu_zero : ∀ y, 2 * r ≤ ‖y‖ → u y = 0 := fun y hy => by simp [u, chi_zero hr hy]
  have hu_L1 : Integrable u volume ∧ (∫ y, u y) ≤ 8 * V1 * r ^ 3 := by
    have hint : Integrable u volume := hu_cont.integrable_of_hasCompactSupport hu_comp
    refine ⟨hint, ?_⟩
    have hind : Integrable ((Metric.closedBall (0 : TF082.X) (2 * r)).indicator (fun _ => (1 : ℝ)))
        volume :=
      (integrable_indicator_iff measurableSet_closedBall).mpr
        (integrableOn_const measure_closedBall_lt_top.ne)
    have hle : ∀ y, u y ≤ (Metric.closedBall (0 : TF082.X) (2 * r)).indicator (fun _ => (1 : ℝ)) y := by
      intro y
      by_cases hy : ‖y‖ ≤ 2 * r
      · rw [indicator_of_mem (mem_closedBall_zero_iff.mpr hy)]; exact hu_le1 y
      · rw [hu_zero y (not_le.mp hy).le, indicator_of_notMem (by simpa [mem_closedBall_zero_iff] using hy)]
    refine (integral_mono hint hind hle).trans_eq ?_
    rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul, mul_one,
      Measure.addHaar_real_closedBall' (r := 2 * r) volume (0 : TF082.X) (by positivity)]
    simp only [TF082.X, finrank_euclideanSpace_fin]
    change (2 * r) ^ 3 * V1 = 8 * V1 * r ^ 3
    ring
  have hxpos : 0 < ‖x‖ := by linarith
  have hux0 : u x = 0 := hu_zero x (by linarith)
  have hk_add : ∀ z : TF082.X, ‖z‖ ^ (-3 : ℝ) * u (x + z) ≤ 8 * ‖x‖ ^ (-3 : ℝ) * u (x + z) := by
    intro z
    by_cases hxz : 2 * r ≤ ‖x + z‖
    · simp [hu_zero (x + z) hxz]
    · have hz_ge : ‖x‖ / 2 ≤ ‖z‖ := by
        have := norm_sub_le (x + z) z
        rw [add_sub_cancel_right] at this
        linarith [not_le.mp hxz]
      have hpow := Real.rpow_le_rpow_of_nonpos (by positivity) hz_ge (by norm_num : (-3 : ℝ) ≤ 0)
      have heq : (‖x‖ / 2) ^ (-3 : ℝ) = 8 * ‖x‖ ^ (-3 : ℝ) := by
        rw [Real.div_rpow hxpos.le (by norm_num : (0 : ℝ) ≤ 2),
          Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
          show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        norm_num; ring
      exact mul_le_mul_of_nonneg_right (hpow.trans_eq heq) (hu_nn _)
  have hk_sub : ∀ z : TF082.X, ‖z‖ ^ (-3 : ℝ) * u (x - z) ≤ 8 * ‖x‖ ^ (-3 : ℝ) * u (x - z) := by
    intro z
    have h := hk_add (-z)
    simpa only [norm_neg, ← sub_eq_add_neg] using h
  have hnear_nn : 0 ≤ L_near u x := by
    unfold L_near
    refine setIntegral_nonneg measurableSet_ball fun z _ => ?_
    rw [hux0, mul_zero, sub_zero]
    exact mul_nonneg (by positivity) (add_nonneg (hu_nn _) (hu_nn _))
  have hnear_le : L_near u x ≤ 16 * ‖x‖ ^ (-3 : ℝ) * ∫ y, u y := by
    unfold L_near
    have hu_add : Integrable (fun z : TF082.X => u (x + z)) volume := hu_L1.1.comp_add_left x
    have hu_sub : Integrable (fun z : TF082.X => u (x - z)) volume := hu_L1.1.comp_sub_left x
    have hdom_int : Integrable (fun z : TF082.X => (8 * ‖x‖ ^ (-3 : ℝ)) * (u (x + z) + u (x - z)))
        volume := (hu_add.add hu_sub).const_mul _
    have hle : ∀ z ∈ Metric.ball (0 : TF082.X) 1,
        ‖z‖ ^ (-3 : ℝ) * (u (x + z) + u (x - z) - 2 * u x) ≤
          (8 * ‖x‖ ^ (-3 : ℝ)) * (u (x + z) + u (x - z)) := fun z _ => by
      rw [hux0, mul_zero, sub_zero, mul_add, mul_add]
      exact add_le_add (hk_add z) (hk_sub z)
    have hmeas : AEStronglyMeasurable
        (fun z : TF082.X => ‖z‖ ^ (-3 : ℝ) * (u (x + z) + u (x - z) - 2 * u x))
        (volume.restrict (Metric.ball 0 1)) := by
      have hc' : Continuous (fun z : TF082.X => u (x + z) + u (x - z) - 2 * u x) :=
        ((hu_cont.comp (continuous_const.add continuous_id)).add
          (hu_cont.comp (continuous_const.sub continuous_id))).sub continuous_const
      exact (show Measurable (fun z : TF082.X => ‖z‖ ^ (-3 : ℝ)) by fun_prop).aestronglyMeasurable.mul
        hc'.aestronglyMeasurable
    have hint_lhs : IntegrableOn
        (fun z : TF082.X => ‖z‖ ^ (-3 : ℝ) * (u (x + z) + u (x - z) - 2 * u x))
        (Metric.ball 0 1) volume :=
      hdom_int.integrableOn.mono' hmeas ((ae_restrict_iff' measurableSet_ball).mpr
        (.of_forall fun z hz => by
          rw [hux0, mul_zero, sub_zero, Real.norm_of_nonneg
            (mul_nonneg (by positivity) (add_nonneg (hu_nn _) (hu_nn _)))]
          have := hle z hz
          rwa [hux0, mul_zero, sub_zero] at this))
    calc
      (∫ z in Metric.ball (0 : TF082.X) 1,
          ‖z‖ ^ (-3 : ℝ) * (u (x + z) + u (x - z) - 2 * u x))
          ≤ ∫ z in Metric.ball (0 : TF082.X) 1,
            (8 * ‖x‖ ^ (-3 : ℝ)) * (u (x + z) + u (x - z)) :=
        setIntegral_mono_on hint_lhs hdom_int.integrableOn measurableSet_ball hle
      _ ≤ ∫ z, (8 * ‖x‖ ^ (-3 : ℝ)) * (u (x + z) + u (x - z)) :=
        setIntegral_le_integral hdom_int (.of_forall fun _ => mul_nonneg (by positivity)
          (add_nonneg (hu_nn _) (hu_nn _)))
      _ = 16 * ‖x‖ ^ (-3 : ℝ) * ∫ y, u y := by
        rw [integral_const_mul, integral_add hu_add hu_sub,
          integral_add_left_eq_self u x, integral_sub_left_eq_self u volume x]
        ring
  have hfar_nn : 0 ≤ L_far u x :=
    setIntegral_nonneg measurableSet_ball.compl (fun _ _ => mul_nonneg (by positivity) (hu_nn _))
  have hfar_le : L_far u x ≤ 8 * ‖x‖ ^ (-3 : ℝ) * ∫ y, u y := by
    unfold L_far
    have hu_add : Integrable (fun z : TF082.X => u (x + z)) volume := hu_L1.1.comp_add_left x
    have hdom_int : Integrable (fun z : TF082.X => (8 * ‖x‖ ^ (-3 : ℝ)) * u (x + z)) volume :=
      hu_add.const_mul _
    have hmeas : AEStronglyMeasurable (fun z : TF082.X => ‖z‖ ^ (-3 : ℝ) * u (x + z))
        (volume.restrict (Metric.ball 0 1)ᶜ) :=
      (show Measurable (fun z : TF082.X => ‖z‖ ^ (-3 : ℝ)) by fun_prop).aestronglyMeasurable.mul
        (hu_cont.comp (continuous_const.add continuous_id)).aestronglyMeasurable
    have hint_lhs : IntegrableOn (fun z : TF082.X => ‖z‖ ^ (-3 : ℝ) * u (x + z))
        (Metric.ball 0 1)ᶜ volume :=
      hdom_int.integrableOn.mono' hmeas ((ae_restrict_iff' measurableSet_ball.compl).mpr
        (.of_forall fun z _ => by
          rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (hu_nn _))]
          exact hk_add z))
    calc
      (∫ z in (Metric.ball (0 : TF082.X) 1)ᶜ, ‖z‖ ^ (-3 : ℝ) * u (x + z))
          ≤ ∫ z in (Metric.ball (0 : TF082.X) 1)ᶜ, (8 * ‖x‖ ^ (-3 : ℝ)) * u (x + z) :=
        setIntegral_mono_on hint_lhs hdom_int.integrableOn measurableSet_ball.compl
          (fun z _ => hk_add z)
      _ ≤ ∫ z, (8 * ‖x‖ ^ (-3 : ℝ)) * u (x + z) :=
        setIntegral_le_integral hdom_int (.of_forall fun _ => mul_nonneg (by positivity) (hu_nn _))
      _ = 8 * ‖x‖ ^ (-3 : ℝ) * ∫ y, u y := by
        rw [integral_const_mul, integral_add_left_eq_self u x]
  change |L_op κ u x| ≤ _
  unfold L_op
  rw [hux0, mul_zero, zero_add,
    abs_of_nonneg (add_nonneg (mul_nonneg (by have := sigma_pos; positivity) hnear_nn)
      (mul_nonneg (by have := sigma_pos; positivity) hfar_nn))]
  have h1 : (1 / (2 * TF082.σ)) * L_near u x + (1 / TF082.σ) * L_far u x ≤
      ((1 / (2 * TF082.σ)) * 16 + (1 / TF082.σ) * 8) * ‖x‖ ^ (-3 : ℝ) * ∫ y, u y := by
    have ha := mul_le_mul_of_nonneg_left hnear_le
      (show 0 ≤ 1 / (2 * TF082.σ) by have := sigma_pos; positivity)
    have hb := mul_le_mul_of_nonneg_left hfar_le
      (show 0 ≤ 1 / TF082.σ by have := sigma_pos; positivity)
    linarith
  calc
    (1 / (2 * TF082.σ)) * L_near u x + (1 / TF082.σ) * L_far u x
        ≤ ((1 / (2 * TF082.σ)) * 16 + (1 / TF082.σ) * 8) * ‖x‖ ^ (-3 : ℝ) * (8 * V1 * r ^ 3) :=
      h1.trans (mul_le_mul_of_nonneg_left hu_L1.2 (by have := sigma_pos; positivity))
    _ = (((1 / (2 * TF082.σ)) * 16 + (1 / TF082.σ) * 8) * (8 * V1)) * r ^ 3 * ‖x‖ ^ (-3 : ℝ) := by
      ring

lemma L_op_inner_tendsto {κ ρ : ℝ} (hρ : 0 < ρ)
    {r : ℕ → ℝ} (hr_pos : ∀ n, 0 < r n) (hr_small : ∀ n, r n < 1 / 8)
    (hr_tend : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, (L_op κ (fun y => chi (r n) y * Dot042.shell ρ (3 : ℝ) y) x) ^ 2)
      atTop (𝓝 0) := by
  let w : TF082.X → ℝ := Dot042.shell ρ (3 : ℝ)
  obtain ⟨M₂, hM₂, hsd⟩ := inner_second_diff_bound hρ
  let I0 : ℝ := ∫ z in Metric.ball (0 : TF082.X) 1, ‖z‖⁻¹
  let Cin : ℝ := |κ| + (1 / (2 * TF082.σ)) * (2 * M₂ * I0 + 4 * TF082.σ)
  let V1 : ℝ := volume.real (Metric.closedBall (0 : TF082.X) 1)
  let Cout : ℝ := ((1 / (2 * TF082.σ)) * 16 + (1 / TF082.σ) * 8) * (8 * V1)
  have hbd_n : ∀ n, ∫ x, (L_op κ (fun y => chi (r n) y * w y) x) ^ 2 ≤
      Cin ^ 2 * (64 * V1) * r n + Cout ^ 2 * (TF082.σ / 192) * (r n) ^ 3 := by
    intro n
    let rn := r n
    have hrn : 0 < rn := hr_pos n
    have hrn8 : rn < 1 / 8 := hr_small n
    let u : TF082.X → ℝ := fun y => chi rn y * w y
    have hu_diff : ContDiff ℝ 2 u := (chi_contDiff rn 2).mul (shell_contDiff hρ 2)
    have hu_comp : HasCompactSupport u := (chi_compact hrn).mul_right
    have hu_mem : MemLp (L_op κ u) 2 volume := L_op_memLp_compact hu_diff hu_comp
    obtain ⟨h6_int, h6_val⟩ := outer_inv_rpow_int (p := 6) (R := 4 * rn) (by norm_num) (by positivity)
    let B1 : TF082.X → ℝ := (Metric.closedBall (0 : TF082.X) (4 * rn)).indicator
      (fun _ => (Cin * rn⁻¹) ^ 2)
    let B2 : TF082.X → ℝ := fun x => (Cout * rn ^ 3) ^ 2 *
      (Metric.closedBall (0 : TF082.X) (4 * rn))ᶜ.indicator (fun x : TF082.X => ‖x‖ ^ (-6 : ℝ)) x
    have hB1 : Integrable B1 volume :=
      (integrable_indicator_iff measurableSet_closedBall).mpr
        (integrableOn_const measure_closedBall_lt_top.ne)
    have hB2 : Integrable B2 volume := h6_int.const_mul _
    have hdom_sq : ∀ x : TF082.X, (L_op κ u x) ^ 2 ≤ B1 x + B2 x := fun x => by
      have hB1_nn : 0 ≤ B1 x := indicator_nonneg (fun _ _ => sq_nonneg _) _
      have hB2_nn : 0 ≤ B2 x :=
        mul_nonneg (sq_nonneg _) (indicator_nonneg (fun _ _ => by positivity) _)
      by_cases hx : ‖x‖ ≤ 4 * rn
      · have hpt := L_op_inner_pt_in (κ := κ) hρ hrn hrn8 hM₂ (hsd hrn hrn8) hx
        have hsq := pow_le_pow_left₀ (abs_nonneg _) hpt 2
        rw [sq_abs] at hsq
        dsimp only [B1]
        rw [indicator_of_mem (mem_closedBall_zero_iff.mpr hx)]
        change (L_op κ u x) ^ 2 ≤ (Cin * rn⁻¹) ^ 2 at hsq
        linarith
      · have hgt : 4 * rn < ‖x‖ := not_le.mp hx
        have hxpos : 0 < ‖x‖ := by linarith
        have hpt := L_op_inner_pt_out (κ := κ) hρ hrn hgt
        have hsq := pow_le_pow_left₀ (abs_nonneg _) hpt 2
        rw [sq_abs, mul_pow, ← Real.rpow_natCast (‖x‖ ^ (-3 : ℝ)) 2, ← Real.rpow_mul hxpos.le,
          show (-3 : ℝ) * (2 : ℕ) = -6 by norm_num] at hsq
        dsimp only [B2]
        rw [indicator_of_mem (show x ∈ (Metric.closedBall (0 : TF082.X) (4 * rn))ᶜ by
          simpa [mem_closedBall_zero_iff] using hgt)]
        change (L_op κ u x) ^ 2 ≤ (Cout * rn ^ 3) ^ 2 * ‖x‖ ^ (-6 : ℝ) at hsq
        linarith
    have hB1_val : (∫ x, B1 x) = Cin ^ 2 * (64 * V1) * rn := by
      unfold B1
      rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul,
        Measure.addHaar_real_closedBall' (r := 4 * rn) volume (0 : TF082.X) (by positivity)]
      simp only [TF082.X, finrank_euclideanSpace_fin]
      change (4 * rn) ^ 3 * V1 * (Cin * rn⁻¹) ^ 2 = Cin ^ 2 * (64 * V1) * rn
      field_simp [hrn.ne']
      ring
    have hB2_val : (∫ x, B2 x) = Cout ^ 2 * (TF082.σ / 192) * rn ^ 3 := by
      unfold B2
      rw [integral_const_mul, h6_val, show (3 : ℝ) - 6 = -3 by norm_num,
        Real.rpow_neg (by positivity), show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      field_simp [hrn.ne']
      ring
    calc
      (∫ x, (L_op κ u x) ^ 2) ≤ ∫ x, (B1 x + B2 x) :=
        integral_mono hu_mem.integrable_sq (hB1.add hB2) hdom_sq
      _ = Cin ^ 2 * (64 * V1) * rn + Cout ^ 2 * (TF082.σ / 192) * rn ^ 3 := by
        rw [integral_add hB1 hB2, hB1_val, hB2_val]
  have hlim_rhs : Tendsto (fun n =>
      Cin ^ 2 * (64 * V1) * r n + Cout ^ 2 * (TF082.σ / 192) * (r n) ^ 3) atTop (𝓝 0) := by
    have h1 := hr_tend.const_mul (Cin ^ 2 * (64 * V1))
    have h2 := (hr_tend.pow 3).const_mul (Cout ^ 2 * (TF082.σ / 192))
    simpa using h1.add h2
  exact squeeze_zero (fun n => integral_nonneg fun _ => sq_nonneg _) hbd_n hlim_rhs


end TF085.KR
end
