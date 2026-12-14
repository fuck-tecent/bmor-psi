import Conjectures.Tfc.Tf049.Defs

open MeasureTheory Set Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.RadialBoundary
open scoped ENNReal

noncomputable section
namespace TF049

private lemma rpow_one_add_le_quadratic {s t : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (htlo : -(1 / 2 : ℝ) ≤ t) (hthi : t ≤ 1 / 2) :
    (1 + t) ^ (1 + s) ≤ 1 + (1 + s) * t + 2 * s * t ^ 2 := by
  let φ : ℝ → ℝ := fun x => 1 + (1 + s) * x + 2 * s * x ^ 2 - (1 + x) ^ (1 + s)
  let φ' : ℝ → ℝ := fun x => (1 + s) + 4 * s * x - (1 + s) * (1 + x) ^ s
  let φ'' : ℝ → ℝ := fun x => 4 * s - (1 + s) * s * (1 + x) ^ (s - 1)
  have hderiv1 : ∀ x : ℝ, -(1 / 2 : ℝ) ≤ x → HasDerivAt φ (φ' x) x := by
    intro x hx
    have hpos : 0 < 1 + x := by linarith
    have hlin : HasDerivAt (fun y : ℝ => 1 + (1 + s) * y) (1 + s) x := by
      simpa using ((hasDerivAt_id x).const_mul (1 + s)).const_add 1
    have hsq : HasDerivAt (fun y : ℝ => 2 * s * y ^ 2) (4 * s * x) x := by
      have h1 := ((hasDerivAt_pow 2 x).const_mul (2 * s))
      convert h1 using 1
      ring
    have hrp : HasDerivAt (fun y : ℝ => (1 + y) ^ (1 + s)) ((1 + s) * (1 + x) ^ s) x := by
      have h1 : HasDerivAt (fun y : ℝ => 1 + y) 1 x := by
        simpa using (hasDerivAt_id x).const_add 1
      have h2 := h1.rpow_const (p := 1 + s) (Or.inl hpos.ne')
      convert h2 using 1
      have hsub : 1 + s - 1 = s := by ring
      rw [hsub]
      ring
    exact (hlin.add hsq).sub hrp
  have hderiv2 : ∀ x : ℝ, -(1 / 2 : ℝ) ≤ x → HasDerivAt φ' (φ'' x) x := by
    intro x hx
    have hpos : 0 < 1 + x := by linarith
    have hlin : HasDerivAt (fun y : ℝ => (1 + s) + 4 * s * y) (4 * s) x := by
      simpa using ((hasDerivAt_id x).const_mul (4 * s)).const_add (1 + s)
    have hrp : HasDerivAt (fun y : ℝ => (1 + s) * (1 + y) ^ s)
        ((1 + s) * s * (1 + x) ^ (s - 1)) x := by
      have h1 : HasDerivAt (fun y : ℝ => 1 + y) 1 x := by
        simpa using (hasDerivAt_id x).const_add 1
      have h2 := (h1.rpow_const (p := s) (Or.inl hpos.ne')).const_mul (1 + s)
      convert h2 using 1
      ring
    exact hlin.sub hrp
  have hφ''_nn : ∀ x ∈ Icc (-(1 / 2 : ℝ)) (1 / 2), 0 ≤ φ'' x := by
    intro x hx
    have h1 : (1 / 2 : ℝ) ≤ 1 + x := by linarith [hx.1]
    have hpow1 : (1 + x) ^ (s - 1) ≤ (1 / 2 : ℝ) ^ (s - 1) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) h1 (by linarith)
    have hpow2 : (1 / 2 : ℝ) ^ (s - 1) = (2 : ℝ) ^ (1 - s) := by
      rw [one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      ring
    have hpow3 : (2 : ℝ) ^ (1 - s) ≤ 2 := by
      calc
        (2 : ℝ) ^ (1 - s) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 2 := Real.rpow_one 2
    have hpow : (1 + x) ^ (s - 1) ≤ 2 := hpow1.trans (hpow2.trans_le hpow3)
    have hpow_nn : 0 ≤ (1 + x) ^ (s - 1) := Real.rpow_nonneg (by linarith) _
    have hprod : (1 + s) * (1 + x) ^ (s - 1) ≤ 4 := by
      calc
        (1 + s) * (1 + x) ^ (s - 1) ≤ 2 * 2 :=
          mul_le_mul (by linarith) hpow hpow_nn (by norm_num)
        _ = 4 := by norm_num
    change 0 ≤ 4 * s - (1 + s) * s * (1 + x) ^ (s - 1)
    nlinarith
  have hφ'_mono : MonotoneOn φ' (Icc (-(1 / 2 : ℝ)) (1 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
    · intro x hx
      exact (hderiv2 x hx.1).continuousAt.continuousWithinAt
    · intro x hx
      exact (hderiv2 x (interior_subset hx).1).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : x ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) := interior_subset hx
      rw [(hderiv2 x hx'.1).deriv]
      exact hφ''_nn x hx'
  have hφ'0 : φ' 0 = 0 := by
    simp only [φ', mul_zero, add_zero, Real.one_rpow, mul_one, sub_self]
  have hφ0 : φ 0 = 0 := by
    simp only [φ, mul_zero, add_zero, zero_pow (by norm_num : 2 ≠ 0),
      Real.one_rpow, sub_self]
  have hφ_nn : 0 ≤ φ t := by
    by_cases ht0 : 0 ≤ t
    · have hmono : MonotoneOn φ (Icc (0 : ℝ) (1 / 2)) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
        · intro x hx
          exact (hderiv1 x (by linarith [hx.1])).continuousAt.continuousWithinAt
        · intro x hx
          exact (hderiv1 x (by linarith [(interior_subset hx).1])).differentiableAt.differentiableWithinAt
        · intro x hx
          have hx' : x ∈ Icc (0 : ℝ) (1 / 2) := interior_subset hx
          rw [(hderiv1 x (by linarith [hx'.1])).deriv, ← hφ'0]
          exact hφ'_mono ⟨by norm_num, by norm_num⟩ ⟨by linarith [hx'.1], hx'.2⟩ hx'.1
      rw [← hφ0]
      exact hmono ⟨le_rfl, by norm_num⟩ ⟨ht0, hthi⟩ ht0
    · push Not at ht0
      have hanti : AntitoneOn φ (Icc (-(1 / 2 : ℝ)) 0) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) ?_ ?_ ?_
        · intro x hx
          exact (hderiv1 x hx.1).continuousAt.continuousWithinAt
        · intro x hx
          exact (hderiv1 x (interior_subset hx).1).differentiableAt.differentiableWithinAt
        · intro x hx
          have hx' : x ∈ Icc (-(1 / 2 : ℝ)) 0 := interior_subset hx
          rw [(hderiv1 x hx'.1).deriv, ← hφ'0]
          exact hφ'_mono ⟨hx'.1, by linarith [hx'.2]⟩ ⟨by norm_num, by norm_num⟩ hx'.2
      rw [← hφ0]
      exact hanti ⟨htlo, ht0.le⟩ ⟨by norm_num, le_rfl⟩ ht0.le
  linarith [show φ t = 1 + (1 + s) * t + 2 * s * t ^ 2 - (1 + t) ^ (1 + s) from rfl]

private lemma symm_rpow_prod_le {eA eB s dm dn : ℝ}
    (heA : 0 < eA) (heB : 0 < eB) (hs0 : 0 < s) (hs1 : s < 1)
    (hsum : eA + eB = 1 + s)
    (hdm0 : 0 ≤ dm) (hdm1 : dm ≤ 1 / 2)
    (hdn0 : 0 ≤ dn) (hdn1 : dn ≤ 1 / 2) :
    (1 + dm) ^ eA * (1 + dn) ^ eB + (1 - dm) ^ eA * (1 - dn) ^ eB - 2 ≤
      8 * s * (dm ^ 2 + dn ^ 2) := by
  have hs1pos : 0 < 1 + s := by linarith
  let τ : ℝ := eA / (1 + s)
  have hτ_pos : 0 < τ := div_pos heA hs1pos
  have h1mτ_eq : 1 - τ = eB / (1 + s) := by
    unfold τ
    field_simp [hs1pos.ne']
    linarith
  have h1mτ_pos : 0 < 1 - τ := by
    rw [h1mτ_eq]
    exact div_pos heB hs1pos
  have hτ_mul : τ * (1 + s) = eA := div_mul_cancel₀ eA hs1pos.ne'
  have h1mτ_mul : (1 - τ) * (1 + s) = eB := by
    rw [h1mτ_eq]
    exact div_mul_cancel₀ eB hs1pos.ne'
  let Gp : ℝ := (1 + dm) ^ τ * (1 + dn) ^ (1 - τ)
  let Gm : ℝ := (1 - dm) ^ τ * (1 - dn) ^ (1 - τ)
  have hGp_pow : Gp ^ (1 + s) = (1 + dm) ^ eA * (1 + dn) ^ eB := by
    unfold Gp
    rw [Real.mul_rpow (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (by linarith) _),
      ← Real.rpow_mul (by linarith), ← Real.rpow_mul (by linarith), hτ_mul, h1mτ_mul]
  have hGm_pow : Gm ^ (1 + s) = (1 - dm) ^ eA * (1 - dn) ^ eB := by
    unfold Gm
    rw [Real.mul_rpow (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (by linarith) _),
      ← Real.rpow_mul (by linarith), ← Real.rpow_mul (by linarith), hτ_mul, h1mτ_mul]
  have hGp_amgm : Gp ≤ τ * (1 + dm) + (1 - τ) * (1 + dn) :=
    Real.geom_mean_le_arith_mean2_weighted hτ_pos.le h1mτ_pos.le
      (by linarith) (by linarith) (by ring)
  have hGm_amgm : Gm ≤ τ * (1 - dm) + (1 - τ) * (1 - dn) :=
    Real.geom_mean_le_arith_mean2_weighted hτ_pos.le h1mτ_pos.le
      (by linarith) (by linarith) (by ring)
  let u : ℝ := Gp - 1
  let w : ℝ := Gm - 1
  have huw_le : u + w ≤ 0 := by
    unfold u w
    linarith
  have hu_nn : 0 ≤ u := by
    have h1 : (1 : ℝ) ≤ (1 + dm) ^ τ := Real.one_le_rpow (by linarith) hτ_pos.le
    have h2 : (1 : ℝ) ≤ (1 + dn) ^ (1 - τ) := Real.one_le_rpow (by linarith) h1mτ_pos.le
    have h3 : 1 ≤ Gp := by
      unfold Gp
      nlinarith
    unfold u
    linarith
  have hu_le_sum : u ≤ dm + dn := by
    have h1 : τ * dm ≤ dm := by nlinarith
    have h2 : (1 - τ) * dn ≤ dn := by nlinarith
    unfold u
    linarith
  have hu_le_half : u ≤ 1 / 2 := by
    have h1 : τ * (1 + dm) + (1 - τ) * (1 + dn) ≤ τ * (3 / 2) + (1 - τ) * (3 / 2) := by
      nlinarith
    unfold u
    linarith
  have hw_np : w ≤ 0 := by
    have h1 : (1 - dm) ^ τ ≤ 1 := Real.rpow_le_one (by linarith) (by linarith) hτ_pos.le
    have h2 : (1 - dn) ^ (1 - τ) ≤ 1 := Real.rpow_le_one (by linarith) (by linarith) h1mτ_pos.le
    have h3 : Gm ≤ 1 := by
      unfold Gm
      have h1nn : 0 ≤ (1 - dm) ^ τ := Real.rpow_nonneg (by linarith) _
      nlinarith
    unfold w
    linarith
  have hw_ge_neg_max : -(max dm dn) ≤ w := by
    let r : ℝ := 1 - max dm dn
    have hr_pos : 0 < r := by
      unfold r
      have hmax : max dm dn ≤ 1 / 2 := max_le hdm1 hdn1
      linarith
    have hrm : r ≤ 1 - dm := by
      unfold r
      linarith [le_max_left dm dn]
    have hrn : r ≤ 1 - dn := by
      unfold r
      linarith [le_max_right dm dn]
    have h1 : r ^ τ ≤ (1 - dm) ^ τ := Real.rpow_le_rpow hr_pos.le hrm hτ_pos.le
    have h2 : r ^ (1 - τ) ≤ (1 - dn) ^ (1 - τ) := Real.rpow_le_rpow hr_pos.le hrn h1mτ_pos.le
    have h3 : r ≤ Gm := by
      calc
        r = r ^ (τ + (1 - τ)) := by rw [add_sub_cancel, Real.rpow_one]
        _ = r ^ τ * r ^ (1 - τ) := Real.rpow_add hr_pos _ _
        _ ≤ Gm := mul_le_mul h1 h2 (Real.rpow_nonneg hr_pos.le _) (Real.rpow_nonneg (by linarith) _)
    unfold w r at *
    linarith
  have hw_ge_half : -(1 / 2 : ℝ) ≤ w := by
    have hmax : max dm dn ≤ 1 / 2 := max_le hdm1 hdn1
    linarith
  have hw_ge_neg_sum : -(dm + dn) ≤ w := by
    have hmax : max dm dn ≤ dm + dn := max_le (by linarith) (by linarith)
    linarith
  have hu_sq : u ^ 2 ≤ (dm + dn) ^ 2 := by nlinarith
  have hw_sq : w ^ 2 ≤ (dm + dn) ^ 2 := by nlinarith
  have hGp_ub : Gp ^ (1 + s) ≤ 1 + (1 + s) * u + 2 * s * u ^ 2 := by
    have heq : 1 + u = Gp := by unfold u; ring
    rw [← heq]
    exact rpow_one_add_le_quadratic hs0 hs1 (by linarith) hu_le_half
  have hGm_ub : Gm ^ (1 + s) ≤ 1 + (1 + s) * w + 2 * s * w ^ 2 := by
    have heq : 1 + w = Gm := by unfold w; ring
    rw [← heq]
    exact rpow_one_add_le_quadratic hs0 hs1 hw_ge_half (by linarith)
  rw [← hGp_pow, ← hGm_pow]
  have hsum_sq : (dm + dn) ^ 2 ≤ 2 * (dm ^ 2 + dn ^ 2) := by
    nlinarith only [sq_nonneg (dm - dn)]
  have huw_term : (1 + s) * (u + w) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hs1pos.le huw_le
  have hsq_sum : u ^ 2 + w ^ 2 ≤ 4 * (dm ^ 2 + dn ^ 2) := by
    linarith only [hu_sq, hw_sq, hsum_sq]
  have hquad_term : 2 * s * (u ^ 2 + w ^ 2) ≤ 8 * s * (dm ^ 2 + dn ^ 2) := by
    nlinarith only [hs0, hsq_sum]
  linarith only [hGp_ub, hGm_ub, huw_term, hquad_term]

private lemma abs_rpow_sub_rpow_le {j x y : ℝ} (hj : 1 < j)
    (hx0 : 0 < x) (hx2 : x ≤ 2) (hy0 : 0 < y) (hy2 : y ≤ 2) :
    |x ^ j - y ^ j| ≤ j * (2 : ℝ) ^ (j - 1) * |x - y| := by
  suffices h : ∀ a b : ℝ, 0 < a → a < b → b ≤ 2 →
      b ^ j - a ^ j ≤ j * (2 : ℝ) ^ (j - 1) * (b - a) by
    rcases lt_trichotomy x y with hxy | rfl | hyx
    · have hle : x ^ j ≤ y ^ j := Real.rpow_le_rpow hx0.le hxy.le (by linarith)
      rw [abs_of_nonpos (sub_nonpos.mpr hle), abs_of_nonpos (sub_nonpos.mpr hxy.le)]
      simpa [neg_sub] using h x y hx0 hxy hy2
    · simp
    · have hle : y ^ j ≤ x ^ j := Real.rpow_le_rpow hy0.le hyx.le (by linarith)
      rw [abs_of_nonneg (sub_nonneg.mpr hle), abs_of_nonneg (sub_nonneg.mpr hyx.le)]
      exact h y x hy0 hyx hx2
  intro a b ha hab hb2
  have hf_cont : ContinuousOn (fun t : ℝ => t ^ j) (Icc a b) := by
    intro t ht
    exact (Real.continuousAt_rpow_const t j (Or.inl (by linarith [ht.1]))).continuousWithinAt
  have hf_deriv : ∀ t ∈ Ioo a b, HasDerivAt (fun t : ℝ => t ^ j) (j * t ^ (j - 1)) t := by
    intro t ht
    have ht_pos : 0 < t := by linarith [ht.1]
    have h1 := (hasDerivAt_id t).rpow_const (p := j) (Or.inl ht_pos.ne')
    simpa only [id_eq, one_mul] using h1
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => t ^ j)
    (fun t => j * t ^ (j - 1)) hab hf_cont hf_deriv
  have hc_pos : 0 < c := by linarith [hc.1]
  have hc_le : c ≤ 2 := by linarith [hc.2]
  have hpow_le : c ^ (j - 1) ≤ (2 : ℝ) ^ (j - 1) :=
    Real.rpow_le_rpow hc_pos.le hc_le (by linarith)
  have hmul_le : j * c ^ (j - 1) ≤ j * (2 : ℝ) ^ (j - 1) :=
    mul_le_mul_of_nonneg_left hpow_le (by linarith)
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hval : b ^ j - a ^ j = j * c ^ (j - 1) * (b - a) := by
    have := (eq_div_iff hba_pos.ne').mp hslope
    linarith
  rw [hval]
  exact mul_le_mul_of_nonneg_right hmul_le hba_pos.le

private lemma ball_err_le_half {N : ℕ} (hN : 2 ≤ N) {j : ℝ} (hj : 1 < j)
    {f : X N → ℝ} (hf_pos : ∀ x, 0 < f x) (hf_le : ∀ x, f x ≤ 2)
    (hf_unit : (∫ x : X N, (f x) ^ j) = 1)
    (hnear : ∀ x : X N, ‖x‖ ≤ unitRadius N - unitRadius N / (16 * (N : ℝ)) →
      |f x - 1| ≤ 1 / (16 * (j * (2 : ℝ) ^ (j - 1)))) :
    (∫ x : X N, |(f x) ^ j - ballTrial N x|) ≤ 1 / 2 := by
  have hN1 : 1 ≤ N := by omega
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hRpos : 0 < unitRadius N := unitRadius_pos N
  let δ : ℝ := unitRadius N / (16 * (N : ℝ))
  let r : ℝ := unitRadius N - δ
  have hδ_pos : 0 < δ := div_pos hRpos (by positivity)
  have hr_eq : r = unitRadius N * (1 - 1 / (16 * (N : ℝ))) := by
    unfold r δ
    field_simp [hNpos.ne']
  have hfrac_pos : 0 < 1 - 1 / (16 * (N : ℝ)) := by
    have : 1 / (16 * (N : ℝ)) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    linarith
  have hr_pos : 0 < r := by
    rw [hr_eq]
    exact mul_pos hRpos hfrac_pos
  have hr_le_R : r ≤ unitRadius N := by linarith
  let B : Set (X N) := Metric.ball (0 : X N) r
  have hB_meas : MeasurableSet B := measurableSet_ball
  have hB_sub : B ⊆ volumeOneBall N := Metric.ball_subset_ball hr_le_R
  have hB_fin : volume B ≠ ⊤ := measure_ball_lt_top.ne
  have hB_vol : volume.real B = (1 - 1 / (16 * (N : ℝ))) ^ N := by
    have hadd := Measure.addHaar_ball_of_pos (volume : Measure (X N)) (0 : X N) hr_pos
    have hreal : volume.real B = r ^ N * unitVolume N := by
      simpa only [measureReal_def, finrank_euclideanSpace_fin, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (pow_nonneg hr_pos.le _), B, unitVolume, lebesgue] using
        congrArg ENNReal.toReal hadd
    rw [hreal, hr_eq, mul_pow, mul_assoc, mul_comm ((1 - 1 / (16 * (N : ℝ))) ^ N), ← mul_assoc,
      unitRadius_root hN1]
    field_simp [(unitVolume_pos N).ne']
  have hB_ge : (15 / 16 : ℝ) ≤ volume.real B := by
    rw [hB_vol]
    have hbern := one_add_mul_le_pow (a := -(1 / (16 * (N : ℝ)))) (by
      have : 1 / (16 * (N : ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      linarith) N
    have hlhs : 1 + (N : ℝ) * (-(1 / (16 * (N : ℝ)))) = 15 / 16 := by
      field_simp [hNpos.ne']
      ring
    have hrhs : 1 + -(1 / (16 * (N : ℝ))) = 1 - 1 / (16 * (N : ℝ)) := by ring
    rw [hlhs, hrhs] at hbern
    exact hbern
  have hB_le : volume.real B ≤ 1 := by
    calc
      volume.real B ≤ volume.real (volumeOneBall N) :=
        ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono hB_sub)
      _ = 1 := volumeOneBall_real hN1
  have hL_pos : 0 < j * (2 : ℝ) ^ (j - 1) := by positivity
  have hfj_int : Integrable (fun x : X N => (f x) ^ j) volume :=
    integrable_of_integral_eq_one hf_unit
  have hχ_int : Integrable (ballTrial N) volume := ballTrial_integrable N
  have hχ_unit : (∫ x : X N, ballTrial N x) = 1 := by
    have h1 := ballTrial_localLq hN1 (r := 1) zero_lt_one
    unfold localLq at h1
    rw [ballTrial_absPow zero_lt_one] at h1
    exact h1
  have hdiff_int : Integrable (fun x : X N => |(f x) ^ j - ballTrial N x|) volume :=
    (hfj_int.sub hχ_int).abs
  have hnear_pow : ∀ x ∈ B, |(f x) ^ j - 1| ≤ 1 / 16 := by
    intro x hx
    have hnorm : ‖x‖ ≤ unitRadius N - unitRadius N / (16 * (N : ℝ)) := by
      have hx' : ‖x‖ < r := by simpa [B, Metric.mem_ball, dist_zero_right] using hx
      exact hx'.le
    have h1 := abs_rpow_sub_rpow_le hj (hf_pos x) (hf_le x) zero_lt_one (by norm_num)
    rw [Real.one_rpow] at h1
    calc
      |(f x) ^ j - 1| ≤ j * (2 : ℝ) ^ (j - 1) * |f x - 1| := h1
      _ ≤ j * (2 : ℝ) ^ (j - 1) * (1 / (16 * (j * (2 : ℝ) ^ (j - 1)))) :=
        mul_le_mul_of_nonneg_left (hnear x hnorm) hL_pos.le
      _ = 1 / 16 := by field_simp [hL_pos.ne']
  have hχ_on_B : ∀ x ∈ B, ballTrial N x = 1 := by
    intro x hx
    have hmem : x ∈ Metric.ball (0 : Space N) (unitRadius N) := hB_sub hx
    simp only [ballTrial, TfcTf000.ballIndicator, indicator_of_mem hmem]
  have h_in : (∫ x in B, |(f x) ^ j - ballTrial N x|) ≤ 1 / 16 := by
    calc
      (∫ x in B, |(f x) ^ j - ballTrial N x|) ≤ ∫ _x in B, (1 / 16 : ℝ) := by
        refine setIntegral_mono_on hdiff_int.integrableOn (integrableOn_const hB_fin) hB_meas ?_
        intro x hx
        rw [hχ_on_B x hx]
        exact hnear_pow x hx
      _ = volume.real B * (1 / 16) := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ 1 * (1 / 16) := mul_le_mul_of_nonneg_right hB_le (by norm_num)
      _ = 1 / 16 := one_mul _
  have hfj_in : (15 / 16 : ℝ) * (15 / 16) ≤ ∫ x in B, (f x) ^ j := by
    calc
      (15 / 16 : ℝ) * (15 / 16) ≤ volume.real B * (15 / 16) :=
        mul_le_mul_of_nonneg_right hB_ge (by norm_num)
      _ = ∫ _x in B, (15 / 16 : ℝ) := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ x in B, (f x) ^ j := by
        refine setIntegral_mono_on (integrableOn_const hB_fin) hfj_int.integrableOn hB_meas ?_
        intro x hx
        have h1 := (abs_le.mp (hnear_pow x hx)).1
        linarith
  have hχ_in : (15 / 16 : ℝ) ≤ ∫ x in B, ballTrial N x := by
    have heq : (∫ x in B, ballTrial N x) = ∫ _x in B, (1 : ℝ) :=
      setIntegral_congr_fun hB_meas hχ_on_B
    rw [heq, setIntegral_const, smul_eq_mul, mul_one]
    exact hB_ge
  have hfj_compl : (∫ x in Bᶜ, (f x) ^ j) ≤ 1 - (15 / 16) * (15 / 16) := by
    have hsplit := integral_add_compl hB_meas hfj_int
    linarith
  have hχ_compl : (∫ x in Bᶜ, ballTrial N x) ≤ 1 - 15 / 16 := by
    have hsplit := integral_add_compl hB_meas hχ_int
    linarith
  have h_out : (∫ x in Bᶜ, |(f x) ^ j - ballTrial N x|) ≤
      (∫ x in Bᶜ, (f x) ^ j) + (∫ x in Bᶜ, ballTrial N x) := by
    rw [← integral_add hfj_int.integrableOn hχ_int.integrableOn]
    refine setIntegral_mono_on hdiff_int.integrableOn
      (hfj_int.integrableOn.add hχ_int.integrableOn) hB_meas.compl ?_
    intro x _
    have hfnn : 0 ≤ (f x) ^ j := Real.rpow_nonneg (hf_pos x).le j
    have hχnn : 0 ≤ ballTrial N x := (ballTrial_bounds N x).1
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg hfnn, abs_of_nonneg hχnn])
  have hsplit_all := integral_add_compl hB_meas hdiff_int
  linarith

private lemma exists_small_alpha_params {N : ℕ} {p q : ℝ}
    (hN : 2 ≤ N) (hp : 1 < p) (hp2 : p < 2) (hq : 2 * p < q) :
    ∃ d₀ : ℝ, 0 < d₀ ∧ d₀ ≤ bound N p ∧
      ∀ α : ℝ, 0 < α → α < d₀ → ∀ u : X N → ℝ, actual N α p q u →
        Cval N α p q u ≤ 2 ∧
        (∀ x : X N, TF046Ann.ρ p q u x ≤ 2) ∧
        (∫ x : X N, |(TF046Ann.ρ p q u x) ^ (2 / p) - ballTrial N x|) ≤ 1 / 2 ∧
        (∫ x : X N, |(TF046Ann.ρ p q u x) ^ (q / p) - ballTrial N x|) ≤ 1 / 2 := by
  have hp0 : 0 < p := by linarith
  have hm_gt : 1 < 2 / p := (one_lt_div hp0).mpr hp2
  have hn_gt : 1 < q / p := by
    have h2 : 2 < q / p := (lt_div_iff₀ hp0).mpr hq
    linarith
  let Lm : ℝ := (2 / p) * (2 : ℝ) ^ (2 / p - 1)
  let Ln : ℝ := (q / p) * (2 : ℝ) ^ (q / p - 1)
  have hLm_pos : 0 < Lm := by unfold Lm; positivity
  have hLn_pos : 0 < Ln := by unfold Ln; positivity
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hRpos : 0 < TF046Ann.R N := R_pos N
  let δ : ℝ := TF046Ann.R N / (16 * (N : ℝ))
  have hδ_pos : 0 < δ := div_pos hRpos (by positivity)
  have hδ_lt : δ < TF046Ann.R N / 4 := by
    unfold δ
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    exact div_lt_div_of_pos_left hRpos (by norm_num) (by linarith)
  let e : ℝ := min (1 / 2 : ℝ) (min (1 / (16 * Lm)) (1 / (16 * Ln)))
  have he_pos : 0 < e := by
    unfold e
    exact lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  obtain ⟨d₁, hd₁_pos, hd₁_le, hC_est⟩ := actual_Cval_tendsto hN hp hp2 hq (e := 1) zero_lt_one
  obtain ⟨d₂, hd₂_pos, hd₂_le, hconc⟩ :=
    TF046.concentration N p q hN hp hp2 hq δ hδ_pos hδ_lt e he_pos
  refine ⟨min d₁ d₂, lt_min hd₁_pos hd₂_pos, (min_le_left _ _).trans hd₁_le, ?_⟩
  intro α hα hα_lt u hu
  have hα₁ : α < d₁ := lt_of_lt_of_le hα_lt (min_le_left _ _)
  have hα₂ : α < d₂ := lt_of_lt_of_le hα_lt (min_le_right _ _)
  have hC_le : Cval N α p q u ≤ 2 := by
    have h1 := (abs_lt.mp (hC_est α hα hα₁ u hu)).2
    linarith
  obtain ⟨hpeak, hin, -⟩ := hconc α hα hα₂ u hu
  have hpeak' : |TF046Ann.ρ p q u 0 - 1| < e := hpeak
  have hρ_le2 : ∀ x : X N, TF046Ann.ρ p q u x ≤ 2 := by
    intro x
    have hmono := actual_rho_mono hN hp hp2 hq hu (x := 0) (y := x)
      (by rw [norm_zero]; exact norm_nonneg x)
    have h0 : TF046Ann.ρ p q u 0 < 1 + e := by
      have := (abs_lt.mp hpeak').2
      linarith
    have he1 : e ≤ 1 / 2 := min_le_left _ _
    linarith
  obtain ⟨-, -, hunit_m, hunit_n⟩ := actual_scale_length_pos hN hp hp2 hq hu
  have hrad : unitRadius N - unitRadius N / (16 * (N : ℝ)) = TF046Ann.R N - δ := by
    unfold δ
    rw [TF046Ann.radius_eq N]
  have hnear_m : ∀ x : X N, ‖x‖ ≤ unitRadius N - unitRadius N / (16 * (N : ℝ)) →
      |TF046Ann.ρ p q u x - 1| ≤ 1 / (16 * Lm) := by
    intro x hx
    rw [hrad] at hx
    have h1 : |TF046Ann.ρ p q u x - 1| < e := (hin x hx).1
    have he2 : e ≤ 1 / (16 * Lm) := (min_le_right _ _).trans (min_le_left _ _)
    exact h1.le.trans he2
  have hnear_n : ∀ x : X N, ‖x‖ ≤ unitRadius N - unitRadius N / (16 * (N : ℝ)) →
      |TF046Ann.ρ p q u x - 1| ≤ 1 / (16 * Ln) := by
    intro x hx
    rw [hrad] at hx
    have h1 : |TF046Ann.ρ p q u x - 1| < e := (hin x hx).1
    have he2 : e ≤ 1 / (16 * Ln) := (min_le_right _ _).trans (min_le_right _ _)
    exact h1.le.trans he2
  exact ⟨hC_le, hρ_le2,
    ball_err_le_half hN hm_gt (actual_rho_pos hN hp hp2 hq hu) hρ_le2 hunit_m hnear_m,
    ball_err_le_half hN hn_gt (actual_rho_pos hN hp hp2 hq hu) hρ_le2 hunit_n hnear_n⟩

private lemma lattice_pointwise_identity (a b a' b' : ℝ) :
    max a b * max a' b' + min a b * min a' b' - a * a' - b * b' =
      max (a - b) 0 * max (-(a' - b')) 0 + max (-(a - b)) 0 * max (a' - b') 0 := by
  rcases le_total a b with hab | hba <;> rcases le_total a' b' with hab' | hba'
  · rw [max_eq_right hab, min_eq_left hab, max_eq_right hab', min_eq_left hab',
      max_eq_right (sub_nonpos.mpr hab), max_eq_left (by linarith : 0 ≤ -(a - b)),
      max_eq_right (sub_nonpos.mpr hab'), max_eq_left (by linarith : 0 ≤ -(a' - b'))]
    ring
  · rw [max_eq_right hab, min_eq_left hab, max_eq_left hba', min_eq_right hba',
      max_eq_right (sub_nonpos.mpr hab), max_eq_left (by linarith : 0 ≤ -(a - b)),
      max_eq_left (sub_nonneg.mpr hba'), max_eq_right (by linarith : -(a' - b') ≤ 0)]
    ring
  · rw [max_eq_left hba, min_eq_right hba, max_eq_right hab', min_eq_left hab',
      max_eq_left (sub_nonneg.mpr hba), max_eq_right (by linarith : -(a - b) ≤ 0),
      max_eq_right (sub_nonpos.mpr hab'), max_eq_left (by linarith : 0 ≤ -(a' - b'))]
    ring
  · rw [max_eq_left hba, min_eq_right hba, max_eq_left hba', min_eq_right hba',
      max_eq_left (sub_nonneg.mpr hba), max_eq_right (by linarith : -(a - b) ≤ 0),
      max_eq_left (sub_nonneg.mpr hba'), max_eq_right (by linarith : -(a' - b') ≤ 0)]
    ring

private lemma lattice_rpow_max_min {a b j : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hj : 0 ≤ j) :
    (max a b) ^ j = ((a ^ j + b ^ j) + |a ^ j - b ^ j|) / 2 ∧
    (min a b) ^ j = ((a ^ j + b ^ j) - |a ^ j - b ^ j|) / 2 := by
  rcases le_total a b with hab | hba
  · have hpow : a ^ j ≤ b ^ j := Real.rpow_le_rpow ha hab hj
    rw [max_eq_right hab, min_eq_left hab, abs_of_nonpos (sub_nonpos.mpr hpow)]
    constructor <;> ring
  · have hpow : b ^ j ≤ a ^ j := Real.rpow_le_rpow hb hba hj
    rw [max_eq_left hba, min_eq_right hba, abs_of_nonneg (sub_nonneg.mpr hpow)]
    constructor <;> ring

theorem lattice_upper_bound {N : ℕ} {p q : ℝ} (hN : 2 ≤ N) (hp : 1 < p) (hp2 : p < 2)
    (hq : 2 * p < q) :
    ∃ d₀ K₃ : ℝ, 0 < d₀ ∧ d₀ ≤ bound N p ∧ 0 < K₃ ∧
      ∀ α : ℝ, 0 < α → α < d₀ → ∀ u₁ u₂ : X N → ℝ,
        actual N α p q u₁ → actual N α p q u₂ →
        Integrable (TF046Ann.ρ p q u₁) volume → Integrable (TF046Ann.ρ p q u₂) volume →
        let v := fun x => TF046Ann.ρ p q u₁ x - TF046Ann.ρ p q u₂ x
        let vp := fun x => max (v x) 0
        let vm := fun x => max (-v x) 0
        let M := ∫ x, |v x|
        (∫⁻ x, ∫⁻ y, ENNReal.ofReal (K N α (x - y) * vm y * vp x)) ≤
          ENNReal.ofReal (K₃ * α * M ^ 2) := by
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hm_gt : 1 < 2 / p := (one_lt_div hp0).mpr hp2
  have hn_gt : 1 < q / p := by
    have h2 : 2 < q / p := (lt_div_iff₀ hp0).mpr hq
    linarith
  let Lm : ℝ := (2 / p) * (2 : ℝ) ^ (2 / p - 1)
  let Ln : ℝ := (q / p) * (2 : ℝ) ^ (q / p - 1)
  let K₃ : ℝ := (8 / (N : ℝ)) * ((Lm / 2) ^ 2 + (Ln / 2) ^ 2)
  have hK₃_pos : 0 < K₃ := by
    unfold K₃ Lm Ln
    positivity
  obtain ⟨d₀, hd₀_pos, hd₀_le, hsmall⟩ := exists_small_alpha_params hN hp hp2 hq
  refine ⟨d₀, K₃, hd₀_pos, hd₀_le, hK₃_pos, ?_⟩
  intro α hα hα_lt u₁ u₂ hu₁ hu₂ hInt₁ hInt₂
  dsimp only
  let v : X N → ℝ := fun x => TF046Ann.ρ p q u₁ x - TF046Ann.ρ p q u₂ x
  let vp : X N → ℝ := fun x => max (v x) 0
  let vm : X N → ℝ := fun x => max (-v x) 0
  let M : ℝ := ∫ x, |v x|
  let a : X N → ℝ := TF046Ann.ρ p q u₁
  let b : X N → ℝ := TF046Ann.ρ p q u₂
  let a_vee : X N → ℝ := fun x => max (a x) (b x)
  let a_wedge : X N → ℝ := fun x => min (a x) (b x)
  have hαb : α < bound N p := lt_of_lt_of_le hα_lt hd₀_le
  have hαN : α < (N : ℝ) := lt_of_lt_of_le hαb bound_le_N
  let params : Parameters := ⟨N, α, p, q⟩
  have hparams : params.IsAdmissible := admissible_of_lt_bound hN hp hq hα hαb
  have hg₁ : IsGroundState params u₁ :=
    (targetGround_iff_isGroundState hN hp hq hα hαb u₁).mp hu₁.1
  have hg₂ : IsGroundState params u₂ :=
    (targetGround_iff_isGroundState hN hp hq hα hαb u₂).mp hu₂.1
  obtain ⟨hC₁_le, ha_le2, ha_err_m, ha_err_n⟩ := hsmall α hα hα_lt u₁ hu₁
  obtain ⟨-, hb_le2, hb_err_m, hb_err_n⟩ := hsmall α hα hα_lt u₂ hu₂
  obtain ⟨hs₁, hl₁, ha_unit_m, ha_unit_n⟩ := actual_scale_length_pos hN hp hp2 hq hu₁
  obtain ⟨hs₂, hl₂, hb_unit_m, hb_unit_n⟩ := actual_scale_length_pos hN hp hp2 hq hu₂
  have ha_pos : ∀ x, 0 < a x := actual_rho_pos hN hp hp2 hq hu₁
  have hb_pos : ∀ x, 0 < b x := actual_rho_pos hN hp hp2 hq hu₂
  have ha_cont : Continuous a := actual_rho_cont hN hp hp2 hq hu₁
  have hb_cont : Continuous b := actual_rho_cont hN hp hp2 hq hu₂
  let w₁ : X N → ℝ := normalizedProfile params u₁
  let w₂ : X N → ℝ := normalizedProfile params u₂
  have hw₁_adm : AdmissibleFunction params w₁ :=
    normalizedProfile_admissible hg₁.isAdmissible
      hg₁.isPohozaevCompetitor.1 hg₁.isPohozaevCompetitor.2.1
  have hw₂_adm : AdmissibleFunction params w₂ :=
    normalizedProfile_admissible hg₂.isAdmissible
      hg₂.isPohozaevCompetitor.1 hg₂.isPohozaevCompetitor.2.1
  have hw₁_eq : ∀ x, w₁ x = TF046Ann.scale q u₁ * u₁ (TF046Ann.length q u₁ • x) :=
    TF046Ann.norm_eq hu₁.2.2.1
  have hw₂_eq : ∀ x, w₂ x = TF046Ann.scale q u₂ * u₂ (TF046Ann.length q u₂ • x) :=
    TF046Ann.norm_eq hu₂.2.2.1
  have hw₁_pos : ∀ x, 0 < w₁ x := fun x => by
    rw [hw₁_eq x]; exact mul_pos hs₁ (hu₁.2.2.1 _)
  have hw₂_pos : ∀ x, 0 < w₂ x := fun x => by
    rw [hw₂_eq x]; exact mul_pos hs₂ (hu₂.2.2.1 _)
  have hw₁_cont : Continuous w₁ := by
    have heq : w₁ = fun x => TF046Ann.scale q u₁ * u₁ (TF046Ann.length q u₁ • x) := funext hw₁_eq
    rw [heq]
    exact continuous_const.mul (hu₁.2.1.comp (continuous_const_smul _))
  have hw₂_cont : Continuous w₂ := by
    have heq : w₂ = fun x => TF046Ann.scale q u₂ * u₂ (TF046Ann.length q u₂ • x) := funext hw₂_eq
    rw [heq]
    exact continuous_const.mul (hu₂.2.1.comp (continuous_const_smul _))
  have hw₁_pow : ∀ x, (w₁ x) ^ p = a x := fun x => by
    rw [hw₁_eq x]; rfl
  have hw₂_pow : ∀ x, (w₂ x) ^ p = b x := fun x => by
    rw [hw₂_eq x]; rfl
  have habsPow_w₁ : absPow p w₁ = a := by
    funext x
    unfold absPow
    rw [abs_of_pos (hw₁_pos x), hw₁_pow x]
  have habsPow_w₂ : absPow p w₂ = b := by
    funext x
    unfold absPow
    rw [abs_of_pos (hw₂_pos x), hw₂_pow x]
  let u_vee : X N → ℝ := fun x => max (w₁ x) (w₂ x)
  let u_wedge : X N → ℝ := fun x => min (w₁ x) (w₂ x)
  have hu_vee_pos : ∀ x, 0 < u_vee x := fun x => lt_max_of_lt_left (hw₁_pos x)
  have hu_wedge_pos : ∀ x, 0 < u_wedge x := fun x => lt_min (hw₁_pos x) (hw₂_pos x)
  have hu_vee_adm : AdmissibleFunction params u_vee := by
    have hsum2 : MemLp (fun x => w₁ x + w₂ x) 2 (lebesgue N) := hw₁_adm.1.add hw₂_adm.1
    have hsumq : MemLp (fun x => w₁ x + w₂ x) (ENNReal.ofReal q) (lebesgue N) :=
      hw₁_adm.2.add hw₂_adm.2
    have hmeas : AEStronglyMeasurable u_vee (lebesgue N) :=
      (hw₁_cont.max hw₂_cont).aestronglyMeasurable
    have hdom : ∀ᵐ x ∂lebesgue N, ‖u_vee x‖ ≤ ‖w₁ x + w₂ x‖ := .of_forall fun x => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (hu_vee_pos x),
        abs_of_pos (add_pos (hw₁_pos x) (hw₂_pos x))]
      exact max_le (by linarith [hw₂_pos x]) (by linarith [hw₁_pos x])
    exact ⟨hsum2.mono hmeas hdom, hsumq.mono hmeas hdom⟩
  have hu_wedge_adm : AdmissibleFunction params u_wedge := by
    have hmeas : AEStronglyMeasurable u_wedge (lebesgue N) :=
      (hw₁_cont.min hw₂_cont).aestronglyMeasurable
    have hdom : ∀ᵐ x ∂lebesgue N, ‖u_wedge x‖ ≤ ‖w₁ x‖ := .of_forall fun x => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (hu_wedge_pos x),
        abs_of_pos (hw₁_pos x)]
      exact min_le_left _ _
    exact ⟨hw₁_adm.1.mono hmeas hdom, hw₁_adm.2.mono hmeas hdom⟩
  have habsPow_vee : absPow p u_vee = a_vee := by
    funext x
    unfold absPow u_vee a_vee
    rw [abs_of_pos (lt_max_of_lt_left (hw₁_pos x)), ← hw₁_pow x, ← hw₂_pow x]
    rcases le_total (w₁ x) (w₂ x) with h | h
    · rw [max_eq_right h, max_eq_right (Real.rpow_le_rpow (hw₁_pos x).le h hp0.le)]
    · rw [max_eq_left h, max_eq_left (Real.rpow_le_rpow (hw₂_pos x).le h hp0.le)]
  have habsPow_wedge : absPow p u_wedge = a_wedge := by
    funext x
    unfold absPow u_wedge a_wedge
    rw [abs_of_pos (lt_min (hw₁_pos x) (hw₂_pos x)), ← hw₁_pow x, ← hw₂_pow x]
    rcases le_total (w₁ x) (w₂ x) with h | h
    · rw [min_eq_left h, min_eq_left (Real.rpow_le_rpow (hw₁_pos x).le h hp0.le)]
    · rw [min_eq_right h, min_eq_right (Real.rpow_le_rpow (hw₂_pos x).le h hp0.le)]
  have hvee_pow_eq : ∀ (r : ℝ) (x : X N), (u_vee x) ^ r = (a_vee x) ^ (r / p) := by
    intro r x
    have h1 : a_vee x = (u_vee x) ^ p := by
      have := congrFun habsPow_vee x
      unfold absPow at this
      rw [abs_of_pos (hu_vee_pos x)] at this
      exact this.symm
    rw [h1, ← Real.rpow_mul (hu_vee_pos x).le, mul_div_cancel₀ r hp0.ne']
  have hwedge_pow_eq : ∀ (r : ℝ) (x : X N), (u_wedge x) ^ r = (a_wedge x) ^ (r / p) := by
    intro r x
    have h1 : a_wedge x = (u_wedge x) ^ p := by
      have := congrFun habsPow_wedge x
      unfold absPow at this
      rw [abs_of_pos (hu_wedge_pos x)] at this
      exact this.symm
    rw [h1, ← Real.rpow_mul (hu_wedge_pos x).le, mul_div_cancel₀ r hp0.ne']
  let Δm : ℝ := (1 / 2) * ∫ x : X N, |(a x) ^ (2 / p) - (b x) ^ (2 / p)|
  let Δn : ℝ := (1 / 2) * ∫ x : X N, |(a x) ^ (q / p) - (b x) ^ (q / p)|
  have ha_m_int : Integrable (fun x : X N => (a x) ^ (2 / p)) volume :=
    integrable_of_integral_eq_one ha_unit_m
  have hb_m_int : Integrable (fun x : X N => (b x) ^ (2 / p)) volume :=
    integrable_of_integral_eq_one hb_unit_m
  have ha_n_int : Integrable (fun x : X N => (a x) ^ (q / p)) volume :=
    integrable_of_integral_eq_one ha_unit_n
  have hb_n_int : Integrable (fun x : X N => (b x) ^ (q / p)) volume :=
    integrable_of_integral_eq_one hb_unit_n
  have hsum_m_int : Integrable (fun x : X N => (a x) ^ (2 / p) + (b x) ^ (2 / p)) volume :=
    ha_m_int.add hb_m_int
  have hdiff_m_int : Integrable (fun x : X N => |(a x) ^ (2 / p) - (b x) ^ (2 / p)|) volume :=
    (ha_m_int.sub hb_m_int).abs
  have hsum_n_int : Integrable (fun x : X N => (a x) ^ (q / p) + (b x) ^ (q / p)) volume :=
    ha_n_int.add hb_n_int
  have hdiff_n_int : Integrable (fun x : X N => |(a x) ^ (q / p) - (b x) ^ (q / p)|) volume :=
    (ha_n_int.sub hb_n_int).abs
  have hmass_vee : massL2 u_vee = 1 + Δm := by
    unfold massL2 lebesgue
    have hcongr : (fun x : X N => |u_vee x| ^ 2) =
        fun x : X N => (((a x) ^ (2 / p) + (b x) ^ (2 / p)) +
          |(a x) ^ (2 / p) - (b x) ^ (2 / p)|) / 2 := by
      funext x
      rw [abs_of_pos (hu_vee_pos x), ← Real.rpow_two, hvee_pow_eq 2 x]
      exact (lattice_rpow_max_min (ha_pos x).le (hb_pos x).le (by positivity)).1
    rw [hcongr, integral_div, integral_add hsum_m_int hdiff_m_int,
      integral_add ha_m_int hb_m_int, ha_unit_m, hb_unit_m]
    unfold Δm
    ring
  have hmass_wedge : massL2 u_wedge = 1 - Δm := by
    unfold massL2 lebesgue
    have hcongr : (fun x : X N => |u_wedge x| ^ 2) =
        fun x : X N => (((a x) ^ (2 / p) + (b x) ^ (2 / p)) -
          |(a x) ^ (2 / p) - (b x) ^ (2 / p)|) / 2 := by
      funext x
      rw [abs_of_pos (hu_wedge_pos x), ← Real.rpow_two, hwedge_pow_eq 2 x]
      exact (lattice_rpow_max_min (ha_pos x).le (hb_pos x).le (by positivity)).2
    rw [hcongr, integral_div, integral_sub hsum_m_int hdiff_m_int,
      integral_add ha_m_int hb_m_int, ha_unit_m, hb_unit_m]
    unfold Δm
    ring
  have hloc_vee : localLq q u_vee = 1 + Δn := by
    unfold localLq absPow lebesgue
    have hcongr : (fun x : X N => |u_vee x| ^ q) =
        fun x : X N => (((a x) ^ (q / p) + (b x) ^ (q / p)) +
          |(a x) ^ (q / p) - (b x) ^ (q / p)|) / 2 := by
      funext x
      rw [abs_of_pos (hu_vee_pos x), hvee_pow_eq q x]
      exact (lattice_rpow_max_min (ha_pos x).le (hb_pos x).le (by positivity)).1
    rw [hcongr, integral_div, integral_add hsum_n_int hdiff_n_int,
      integral_add ha_n_int hb_n_int, ha_unit_n, hb_unit_n]
    unfold Δn
    ring
  have hloc_wedge : localLq q u_wedge = 1 - Δn := by
    unfold localLq absPow lebesgue
    have hcongr : (fun x : X N => |u_wedge x| ^ q) =
        fun x : X N => (((a x) ^ (q / p) + (b x) ^ (q / p)) -
          |(a x) ^ (q / p) - (b x) ^ (q / p)|) / 2 := by
      funext x
      rw [abs_of_pos (hu_wedge_pos x), hwedge_pow_eq q x]
      exact (lattice_rpow_max_min (ha_pos x).le (hb_pos x).le (by positivity)).2
    rw [hcongr, integral_div, integral_sub hsum_n_int hdiff_n_int,
      integral_add ha_n_int hb_n_int, ha_unit_n, hb_unit_n]
    unfold Δn
    ring
  have hΔm_nn : 0 ≤ Δm :=
    mul_nonneg (by norm_num) (integral_nonneg fun x => abs_nonneg _)
  have hΔn_nn : 0 ≤ Δn :=
    mul_nonneg (by norm_num) (integral_nonneg fun x => abs_nonneg _)
  have hχ_int : Integrable (ballTrial N) volume := ballTrial_integrable N
  have hΔm_half : Δm ≤ 1 / 2 := by
    have ha_χ_int : Integrable (fun x : X N => |(a x) ^ (2 / p) - ballTrial N x|) volume :=
      (ha_m_int.sub hχ_int).abs
    have hb_χ_int : Integrable (fun x : X N => |(b x) ^ (2 / p) - ballTrial N x|) volume :=
      (hb_m_int.sub hχ_int).abs
    have htri : (∫ x : X N, |(a x) ^ (2 / p) - (b x) ^ (2 / p)|) ≤
        (∫ x : X N, |(a x) ^ (2 / p) - ballTrial N x|) +
          (∫ x : X N, |(b x) ^ (2 / p) - ballTrial N x|) := by
      rw [← integral_add ha_χ_int hb_χ_int]
      refine integral_mono hdiff_m_int (ha_χ_int.add hb_χ_int) fun x => ?_
      have := abs_sub_le ((a x) ^ (2 / p)) (ballTrial N x) ((b x) ^ (2 / p))
      simpa only [abs_sub_comm (ballTrial N x) ((b x) ^ (2 / p))] using this
    unfold Δm
    linarith only [htri, ha_err_m, hb_err_m]
  have hΔn_half : Δn ≤ 1 / 2 := by
    have ha_χ_int : Integrable (fun x : X N => |(a x) ^ (q / p) - ballTrial N x|) volume :=
      (ha_n_int.sub hχ_int).abs
    have hb_χ_int : Integrable (fun x : X N => |(b x) ^ (q / p) - ballTrial N x|) volume :=
      (hb_n_int.sub hχ_int).abs
    have htri : (∫ x : X N, |(a x) ^ (q / p) - (b x) ^ (q / p)|) ≤
        (∫ x : X N, |(a x) ^ (q / p) - ballTrial N x|) +
          (∫ x : X N, |(b x) ^ (q / p) - ballTrial N x|) := by
      rw [← integral_add ha_χ_int hb_χ_int]
      refine integral_mono hdiff_n_int (ha_χ_int.add hb_χ_int) fun x => ?_
      have := abs_sub_le ((a x) ^ (q / p)) (ballTrial N x) ((b x) ^ (q / p))
      simpa only [abs_sub_comm (ballTrial N x) ((b x) ^ (q / p))] using this
    unfold Δn
    linarith only [htri, ha_err_n, hb_err_n]
  have hv_int : Integrable (fun x : X N => |v x|) volume := (hInt₁.sub hInt₂).abs
  have hΔm_M : Δm ≤ (Lm / 2) * M := by
    have hint : (∫ x : X N, |(a x) ^ (2 / p) - (b x) ^ (2 / p)|) ≤ Lm * M := by
      unfold M
      rw [← integral_const_mul]
      exact integral_mono (ha_m_int.sub hb_m_int).abs (hv_int.const_mul Lm) fun x =>
        abs_rpow_sub_rpow_le hm_gt (ha_pos x) (ha_le2 x) (hb_pos x) (hb_le2 x)
    unfold Δm
    linarith
  have hΔn_M : Δn ≤ (Ln / 2) * M := by
    have hint : (∫ x : X N, |(a x) ^ (q / p) - (b x) ^ (q / p)|) ≤ Ln * M := by
      unfold M
      rw [← integral_const_mul]
      exact integral_mono (ha_n_int.sub hb_n_int).abs (hv_int.const_mul Ln) fun x =>
        abs_rpow_sub_rpow_le hn_gt (ha_pos x) (ha_le2 x) (hb_pos x) (hb_le2 x)
    unfold Δn
    linarith
  -- Double Coulomb integrability for all pieces dominated by a_vee
  let μ₂ : Measure (X N × X N) := volume.prod volume
  have hK_eq : rieszKernel N α = K N α := by
    funext x
    unfold rieszKernel rieszKernelWithOrigin rieszConstant K TF046.riesz
    split_ifs <;> rfl
  have hvee_coulomb : Integrable (fun z : X N × X N =>
      a_vee z.1 * (K N α (z.1 - z.2) * a_vee z.2)) μ₂ := by
    have hraw := hu_vee_adm.coulomb_integrable hparams
    simpa only [habsPow_vee, hK_eq, params, lebesgue, μ₂] using hraw
  have hK_nn : ∀ z : X N, 0 ≤ K N α z := fun z => TF046S.riesz_pos hα hαN z
  have hK_meas : Measurable (fun z : X N × X N => K N α (z.1 - z.2)) :=
    (TF046S.riesz_meas N α).comp (measurable_fst.sub measurable_snd)
  have hdom_int : ∀ {f g : X N → ℝ}, Continuous f → Continuous g →
      (∀ x, 0 ≤ f x) → (∀ x, f x ≤ a_vee x) →
      (∀ x, 0 ≤ g x) → (∀ x, g x ≤ a_vee x) →
      Integrable (fun z : X N × X N => f z.1 * (K N α (z.1 - z.2) * g z.2)) μ₂ := by
    intro f g hf hg hf0 hfa hg0 hga
    refine hvee_coulomb.mono'
      (((hf.measurable.comp measurable_fst).mul
        (hK_meas.mul (hg.measurable.comp measurable_snd))).aestronglyMeasurable) ?_
    filter_upwards with z
    have hnn : 0 ≤ f z.1 * (K N α (z.1 - z.2) * g z.2) :=
      mul_nonneg (hf0 z.1) (mul_nonneg (hK_nn _) (hg0 z.2))
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact mul_le_mul (hfa z.1)
      (mul_le_mul_of_nonneg_left (hga z.2) (hK_nn _))
      (mul_nonneg (hK_nn _) (hg0 z.2)) (lt_max_of_lt_left (ha_pos z.1)).le
  have ha_vee_cont : Continuous a_vee := ha_cont.max hb_cont
  have ha_wedge_cont : Continuous a_wedge := ha_cont.min hb_cont
  have hvp_cont : Continuous vp := (ha_cont.sub hb_cont).max continuous_const
  have hvm_cont : Continuous vm := (ha_cont.sub hb_cont).neg.max continuous_const
  have hvp_nn : ∀ x, 0 ≤ vp x := fun x => le_max_right _ _
  have hvm_nn : ∀ x, 0 ≤ vm x := fun x => le_max_right _ _
  have hvp_le : ∀ x, vp x ≤ a_vee x := fun x =>
    max_le (by linarith [hb_pos x, le_max_left (a x) (b x)])
      (lt_max_of_lt_left (ha_pos x)).le
  have hvm_le : ∀ x, vm x ≤ a_vee x := fun x =>
    max_le (by linarith [ha_pos x, le_max_right (a x) (b x)])
      (lt_max_of_lt_left (ha_pos x)).le
  have hwedge_coulomb : Integrable (fun z : X N × X N =>
      a_wedge z.1 * (K N α (z.1 - z.2) * a_wedge z.2)) μ₂ :=
    hdom_int ha_wedge_cont ha_wedge_cont
      (fun x => (lt_min (ha_pos x) (hb_pos x)).le) (fun x => (min_le_left _ _).trans (le_max_left _ _))
      (fun x => (lt_min (ha_pos x) (hb_pos x)).le) (fun x => (min_le_left _ _).trans (le_max_left _ _))
  have ha_coulomb : Integrable (fun z : X N × X N =>
      a z.1 * (K N α (z.1 - z.2) * a z.2)) μ₂ :=
    hdom_int ha_cont ha_cont (fun x => (ha_pos x).le) (fun x => le_max_left _ _)
      (fun x => (ha_pos x).le) (fun x => le_max_left _ _)
  have hb_coulomb : Integrable (fun z : X N × X N =>
      b z.1 * (K N α (z.1 - z.2) * b z.2)) μ₂ :=
    hdom_int hb_cont hb_cont (fun x => (hb_pos x).le) (fun x => le_max_right _ _)
      (fun x => (hb_pos x).le) (fun x => le_max_right _ _)
  have hvpvm_int : Integrable (fun z : X N × X N =>
      vp z.1 * (K N α (z.1 - z.2) * vm z.2)) μ₂ :=
    hdom_int hvp_cont hvm_cont hvp_nn hvp_le hvm_nn hvm_le
  have hvmvp_int : Integrable (fun z : X N × X N =>
      vm z.1 * (K N α (z.1 - z.2) * vp z.2)) μ₂ :=
    hdom_int hvm_cont hvp_cont hvm_nn hvm_le hvp_nn hvp_le
  have hI_vee : interaction params u_vee =
      ∫ z, a_vee z.1 * (K N α (z.1 - z.2) * a_vee z.2) ∂μ₂ := by
    simpa only [habsPow_vee, hK_eq, params, zeroParameters, lebesgue, μ₂] using
      hu_vee_adm.interaction_eq_coulomb hparams
  have hI_wedge : interaction params u_wedge =
      ∫ z, a_wedge z.1 * (K N α (z.1 - z.2) * a_wedge z.2) ∂μ₂ := by
    simpa only [habsPow_wedge, hK_eq, params, zeroParameters, lebesgue, μ₂] using
      hu_wedge_adm.interaction_eq_coulomb hparams
  have hI_w₁ : interaction params w₁ =
      ∫ z, a z.1 * (K N α (z.1 - z.2) * a z.2) ∂μ₂ := by
    simpa only [habsPow_w₁, hK_eq, params, zeroParameters, lebesgue, μ₂] using
      hw₁_adm.interaction_eq_coulomb hparams
  have hI_w₂ : interaction params w₂ =
      ∫ z, b z.1 * (K N α (z.1 - z.2) * b z.2) ∂μ₂ := by
    simpa only [habsPow_w₂, hK_eq, params, zeroParameters, lebesgue, μ₂] using
      hw₂_adm.interaction_eq_coulomb hparams
  have hswap : (∫ z, vm z.1 * (K N α (z.1 - z.2) * vp z.2) ∂μ₂) =
      ∫ z, vp z.1 * (K N α (z.1 - z.2) * vm z.2) ∂μ₂ := by
    rw [integral_prod _ hvmvp_int, integral_integral_swap hvmvp_int, integral_prod _ hvpvm_int]
    refine integral_congr_ae (.of_forall fun y => ?_)
    refine integral_congr_ae (.of_forall fun x => ?_)
    dsimp only
    unfold K
    rw [TF046S.riesz_sym α x y]
    ring
  have hbilin : interaction params u_vee + interaction params u_wedge -
      interaction params w₁ - interaction params w₂ =
      2 * ∫ z, K N α (z.1 - z.2) * vm z.2 * vp z.1 ∂μ₂ := by
    have hsum12 : Integrable (fun z : X N × X N =>
        a_vee z.1 * (K N α (z.1 - z.2) * a_vee z.2) +
          a_wedge z.1 * (K N α (z.1 - z.2) * a_wedge z.2)) μ₂ :=
      hvee_coulomb.add hwedge_coulomb
    have hsub1 : Integrable (fun z : X N × X N =>
        a_vee z.1 * (K N α (z.1 - z.2) * a_vee z.2) +
          a_wedge z.1 * (K N α (z.1 - z.2) * a_wedge z.2) -
          a z.1 * (K N α (z.1 - z.2) * a z.2)) μ₂ :=
      hsum12.sub ha_coulomb
    rw [hI_vee, hI_wedge, hI_w₁, hI_w₂]
    rw [← integral_add hvee_coulomb hwedge_coulomb,
      ← integral_sub hsum12 ha_coulomb,
      ← integral_sub hsub1 hb_coulomb]
    have hpt : (fun z : X N × X N =>
        a_vee z.1 * (K N α (z.1 - z.2) * a_vee z.2) +
          a_wedge z.1 * (K N α (z.1 - z.2) * a_wedge z.2) -
          a z.1 * (K N α (z.1 - z.2) * a z.2) -
          b z.1 * (K N α (z.1 - z.2) * b z.2)) =
        fun z : X N × X N =>
          vp z.1 * (K N α (z.1 - z.2) * vm z.2) +
            vm z.1 * (K N α (z.1 - z.2) * vp z.2) := by
      funext z
      have hid := lattice_pointwise_identity (a z.1) (b z.1) (a z.2) (b z.2)
      have hmul := congrArg (fun t => K N α (z.1 - z.2) * t) hid
      dsimp only [a_vee, a_wedge, vp, vm, v]
      linear_combination hmul
    rw [hpt, integral_add hvpvm_int hvmvp_int, hswap]
    have hcomm : (fun z : X N × X N => vp z.1 * (K N α (z.1 - z.2) * vm z.2)) =
        fun z : X N × X N => K N α (z.1 - z.2) * vm z.2 * vp z.1 := by
      funext z; ring
    rw [hcomm]
    ring
  let C₀ : ℝ := Cval N α p q u₁
  have hC₀_pos : 0 < C₀ := actual_Cval_pos hN hp hp2 hq hα hαb hu₁
  have hC₀_le2 : C₀ ≤ 2 := hC₁_le
  have hC₀_eq_I₁ : interaction params w₁ = C₀ :=
    (actual_Cval_eq_interaction hN hp hp2 hq hu₁).symm
  have hC₀_eq_I₂ : interaction params w₂ = C₀ :=
    (actual_Cval_eq_interaction hN hp hp2 hq hu₂).symm.trans
      (actual_Cval_eq hN hp hp2 hq hα hαb hu₁ hu₂).symm
  have hC₀_eq_Q : quotient params u₁ = C₀ :=
    (actual_Cval_eq_quotient hN hp hp2 hq hα hαb hu₁).symm
  let eA : ℝ := massExponent params
  let eB : ℝ := localExponent params
  have hbound_vee : interaction params u_vee ≤ C₀ * ((1 + Δm) ^ eA * (1 + Δn) ^ eB) := by
    have h1 := ground_quotient_bound hg₁ hu_vee_adm
    rw [hC₀_eq_Q] at h1
    simpa only [momentProduct, hmass_vee, hloc_vee, eA, eB, params, zeroParameters] using h1
  have hbound_wedge : interaction params u_wedge ≤ C₀ * ((1 - Δm) ^ eA * (1 - Δn) ^ eB) := by
    have h1 := ground_quotient_bound hg₁ hu_wedge_adm
    rw [hC₀_eq_Q] at h1
    simpa only [momentProduct, hmass_wedge, hloc_wedge, eA, eB, params, zeroParameters] using h1
  have heA_pos : 0 < eA := massExponent_pos hparams
  have heB_pos : 0 < eB := localExponent_pos hparams
  let s : ℝ := α / (N : ℝ)
  have hs0 : 0 < s := div_pos hα hNpos
  have hs1 : s < 1 := (div_lt_one hNpos).mpr hαN
  have he_sum : eA + eB = 1 + s := by
    have hd := exponents_dilation hparams
    dsimp only [eA, eB, s, params, zeroParameters] at hd ⊢
    field_simp [hNpos.ne']
    linarith
  have h2d := symm_rpow_prod_le heA_pos heB_pos hs0 hs1 he_sum hΔm_nn hΔm_half hΔn_nn hΔn_half
  have hquad_bochner : (∫ z, K N α (z.1 - z.2) * vm z.2 * vp z.1 ∂μ₂) ≤ K₃ * α * M ^ 2 := by
    have hstep1 : 2 * (∫ z, K N α (z.1 - z.2) * vm z.2 * vp z.1 ∂μ₂) ≤
        C₀ * ((1 + Δm) ^ eA * (1 + Δn) ^ eB + (1 - Δm) ^ eA * (1 - Δn) ^ eB - 2) := by
      rw [← hbilin, hC₀_eq_I₁, hC₀_eq_I₂]
      linarith only [hbound_vee, hbound_wedge]
    have hstep2 : C₀ * ((1 + Δm) ^ eA * (1 + Δn) ^ eB + (1 - Δm) ^ eA * (1 - Δn) ^ eB - 2) ≤
        2 * (8 * s * (Δm ^ 2 + Δn ^ 2)) := by
      have h8_nn : 0 ≤ 8 * s * (Δm ^ 2 + Δn ^ 2) := by positivity
      calc
        C₀ * ((1 + Δm) ^ eA * (1 + Δn) ^ eB + (1 - Δm) ^ eA * (1 - Δn) ^ eB - 2) ≤
            C₀ * (8 * s * (Δm ^ 2 + Δn ^ 2)) := mul_le_mul_of_nonneg_left h2d hC₀_pos.le
        _ ≤ 2 * (8 * s * (Δm ^ 2 + Δn ^ 2)) := mul_le_mul_of_nonneg_right hC₀_le2 h8_nn
    have hstep3 : (∫ z, K N α (z.1 - z.2) * vm z.2 * vp z.1 ∂μ₂) ≤
        8 * s * (Δm ^ 2 + Δn ^ 2) := by linarith only [hstep1, hstep2]
    have hΔsq : Δm ^ 2 + Δn ^ 2 ≤ ((Lm / 2) ^ 2 + (Ln / 2) ^ 2) * M ^ 2 := by
      have h1 : Δm ^ 2 ≤ ((Lm / 2) * M) ^ 2 := pow_le_pow_left₀ hΔm_nn hΔm_M 2
      have h2 : Δn ^ 2 ≤ ((Ln / 2) * M) ^ 2 := pow_le_pow_left₀ hΔn_nn hΔn_M 2
      have halg : ((Lm / 2) * M) ^ 2 + ((Ln / 2) * M) ^ 2 =
          ((Lm / 2) ^ 2 + (Ln / 2) ^ 2) * M ^ 2 := by ring
      linarith only [h1, h2, halg]
    calc
      (∫ z, K N α (z.1 - z.2) * vm z.2 * vp z.1 ∂μ₂) ≤ 8 * s * (Δm ^ 2 + Δn ^ 2) := hstep3
      _ ≤ 8 * s * (((Lm / 2) ^ 2 + (Ln / 2) ^ 2) * M ^ 2) :=
        mul_le_mul_of_nonneg_left hΔsq (by positivity)
      _ = K₃ * α * M ^ 2 := by
        unfold K₃ s
        ring
  have hF_int : Integrable (fun z : X N × X N => K N α (z.1 - z.2) * vm z.2 * vp z.1) μ₂ := by
    refine hvpvm_int.congr (.of_forall fun z => ?_)
    ring
  have hF_nn : ∀ z : X N × X N, 0 ≤ K N α (z.1 - z.2) * vm z.2 * vp z.1 := fun z =>
    mul_nonneg (mul_nonneg (hK_nn _) (hvm_nn z.2)) (hvp_nn z.1)
  have hF_meas : Measurable (fun z : X N × X N =>
      ENNReal.ofReal (K N α (z.1 - z.2) * vm z.2 * vp z.1)) :=
    ENNReal.measurable_ofReal.comp
      ((hK_meas.mul (hvm_cont.measurable.comp measurable_snd)).mul
        (hvp_cont.measurable.comp measurable_fst))
  calc
    (∫⁻ x, ∫⁻ y, ENNReal.ofReal (K N α (x - y) * vm y * vp x)) =
        ∫⁻ z, ENNReal.ofReal (K N α (z.1 - z.2) * vm z.2 * vp z.1) ∂μ₂ :=
      (lintegral_prod _ hF_meas.aemeasurable).symm
    _ = ENNReal.ofReal (∫ z, K N α (z.1 - z.2) * vm z.2 * vp z.1 ∂μ₂) :=
      (ofReal_integral_eq_lintegral_ofReal hF_int (.of_forall hF_nn)).symm
    _ ≤ ENNReal.ofReal (K₃ * α * M ^ 2) := ENNReal.ofReal_le_ofReal hquad_bochner

end TF049
end
