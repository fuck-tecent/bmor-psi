import Conjectures.Erdos.P1038.Part007L

section
open MeasureTheory Set
namespace Erdos1038
noncomputable section
set_option maxHeartbeats 800000 in
private theorem integral_intervalEquilibrium_log_exterior_left_minimal
    {A B d : ℝ} (hAB : A < B) (hd : d < A) :
    (1 / Real.pi) *
        (∫ theta : ℝ in 0..Real.pi,
          Real.log |d - intervalAngularDistance A B theta|) =
      Real.log (intervalExteriorD0 (A - d) (B - d)) := by
  have hA : 0 < A - d := sub_pos.mpr hd
  have hAB' : A - d < B - d := sub_lt_sub_right hAB d
  have hExt := integral_intervalEquilibrium_log_exterior hA hAB'
  rw [← hExt]
  congr 1
  apply intervalIntegral.integral_congr
  intro theta htheta
  rw [uIcc_of_le Real.pi_pos.le] at htheta
  have hJge : A ≤ intervalAngularDistance A B theta := by
    have hcos : Real.cos theta ≤ 1 := Real.cos_le_one theta
    unfold intervalAngularDistance
    nlinarith
  have htranslate :
      intervalAngularDistance (A - d) (B - d) theta =
        intervalAngularDistance A B theta - d := by
    unfold intervalAngularDistance
    ring
  change Real.log |d - intervalAngularDistance A B theta| =
    Real.log (intervalAngularDistance (A - d) (B - d) theta)
  rw [abs_of_neg (sub_neg.mpr (hd.trans_le hJge)), neg_sub, htranslate]
set_option maxHeartbeats 800000 in
private theorem integral_intervalEquilibrium_log_exterior_right_minimal
    {A B d : ℝ} (hAB : A < B) (hd : B < d) :
    (1 / Real.pi) *
        (∫ theta : ℝ in 0..Real.pi,
          Real.log |d - intervalAngularDistance A B theta|) =
      Real.log (intervalExteriorD0 (d - B) (d - A)) := by
  have hA : 0 < d - B := sub_pos.mpr hd
  have hAB' : d - B < d - A := sub_lt_sub_left hAB d
  have hExt := integral_intervalEquilibrium_log_exterior hA hAB'
  rw [← hExt]
  congr 1
  calc
    (∫ theta : ℝ in 0..Real.pi,
        Real.log |d - intervalAngularDistance A B theta|) =
        ∫ theta : ℝ in 0..Real.pi,
          Real.log |d - intervalAngularDistance A B (Real.pi - theta)| := by
      symm
      simpa only [sub_self, sub_zero] using!
        (intervalIntegral.integral_comp_sub_left
          (a := 0) (b := Real.pi)
          (fun theta : ℝ ↦
            Real.log |d - intervalAngularDistance A B theta|) Real.pi)
    _ = ∫ theta : ℝ in 0..Real.pi,
        Real.log (intervalAngularDistance (d - B) (d - A) theta) := by
      apply intervalIntegral.integral_congr
      intro theta htheta
      rw [uIcc_of_le Real.pi_pos.le] at htheta
      have hJle : intervalAngularDistance A B (Real.pi - theta) ≤ B := by
        have hcos : Real.cos theta ≤ 1 := Real.cos_le_one theta
        unfold intervalAngularDistance
        rw [Real.cos_pi_sub]
        nlinarith
      have hpos : 0 < d - intervalAngularDistance A B (Real.pi - theta) :=
        sub_pos.mpr (hJle.trans_lt hd)
      have hreflect :
          intervalAngularDistance (d - B) (d - A) theta =
            d - intervalAngularDistance A B (Real.pi - theta) := by
        unfold intervalAngularDistance
        rw [Real.cos_pi_sub]
        ring
      change Real.log |d - intervalAngularDistance A B (Real.pi - theta)| =
        Real.log (intervalAngularDistance (d - B) (d - A) theta)
      rw [abs_of_pos hpos, ← hreflect]
set_option maxHeartbeats 800000 in
private lemma platformExterior_correction_eq
    {a x : ℝ} (ha : 0 < a) (ha2 : a < 2) (hx : x < a) :
    1 - ((Real.sqrt 2 - Real.sqrt a) /
          (Real.sqrt 2 + Real.sqrt a)) * platformRho a x =
      (Real.sqrt (2 * a) + platformCrossingScale a x - x) /
        (platformCenter a - x + platformCrossingScale a x) := by
  let p : ℝ := Real.sqrt 2
  let q : ℝ := Real.sqrt a
  let S : ℝ := Real.sqrt (2 * a)
  let K : ℝ := platformCrossingScale a x
  have hp : 0 < p := Real.sqrt_pos.2 (by norm_num)
  have hq : 0 < q := Real.sqrt_pos.2 ha
  have hS : 0 < S := Real.sqrt_pos.2 (mul_pos (by norm_num) ha)
  have hK : 0 < K := platformCrossingScale_pos hx ha2
  have hp_sq : p ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hq_sq : q ^ 2 = a := Real.sq_sqrt ha.le
  have hS_eq : S = p * q := by
    dsimp only [S, p, q]
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hcenter : 0 < platformCenter a := by
    unfold platformCenter
    linarith
  have hcenterS : 0 < platformCenter a + S := add_pos hcenter hS
  have hz : 0 < platformCenter a - x := by
    have hca : a < platformCenter a := by
      unfold platformCenter
      linarith
    linarith
  have hzK : 0 < platformCenter a - x + K := add_pos hz hK
  have hcross :
      (p - q) * (platformCenter a + S) =
        platformRadius a * (p + q) := by
    rw [hS_eq]
    calc
      (p - q) * (platformCenter a + p * q) =
          (p - q) * ((p ^ 2 + q ^ 2) / 2 + p * q) := by
        rw [hp_sq, hq_sq]
        unfold platformCenter
        ring
      _ = ((p ^ 2 - q ^ 2) / 2) * (p + q) := by ring
      _ = platformRadius a * (p + q) := by
        rw [hp_sq, hq_sq]
        unfold platformRadius
        rfl
  have hqzero :
      (Real.sqrt 2 - Real.sqrt a) / (Real.sqrt 2 + Real.sqrt a) =
        platformRadius a / (platformCenter a + S) := by
    change (p - q) / (p + q) = _
    exact (div_eq_div_iff (ne_of_gt (add_pos hp hq)) hcenterS.ne').2 hcross
  have hcenter_sq :
      platformCenter a ^ 2 - platformRadius a ^ 2 = 2 * a := by
    unfold platformCenter platformRadius
    ring
  have hS_sq : S ^ 2 = 2 * a := by
    dsimp only [S]
    exact Real.sq_sqrt (mul_nonneg (by norm_num) ha.le)
  have hradius_sq :
      platformRadius a ^ 2 =
        (platformCenter a - S) * (platformCenter a + S) := by
    nlinarith
  rw [hqzero, platformRho]
  change 1 -
      (platformRadius a / (platformCenter a + S)) *
        (platformRadius a / (platformCenter a - x + K)) =
    (S + K - x) / (platformCenter a - x + K)
  field_simp [hcenterS.ne', hzK.ne']
  rw [hradius_sq]
  ring
set_option maxHeartbeats 800000 in
theorem platformExteriorCorrection_eq
    {a x : ℝ} (ha : 0 < a) (ha2 : a < 2) (hx : x < a) :
    1 - ((Real.sqrt 2 - Real.sqrt a) /
          (Real.sqrt 2 + Real.sqrt a)) * platformRho a x =
      (Real.sqrt (2 * a) + platformCrossingScale a x - x) /
        (platformCenter a - x + platformCrossingScale a x) :=
  platformExterior_correction_eq ha ha2 hx
set_option maxHeartbeats 800000 in
private lemma platformExterior_log_balance
    {a x : ℝ} (ha : 0 < a) (ha2 : a < 2)
    (hx : x < a) (hx0 : x ≠ 0) :
    Real.log |x| +
          (1 / Real.pi) *
            (∫ psi : ℝ in 0..Real.pi,
              Real.log |x⁻¹ -
                intervalAngularDistance (1 / 2 : ℝ) a⁻¹ psi|) -
        Real.log (intervalExteriorD0 (1 / 2 : ℝ) a⁻¹) =
      Real.log
          ((platformCenter a - x + platformCrossingScale a x) / 2) +
        2 * Real.log
          (1 - ((Real.sqrt 2 - Real.sqrt a) /
              (Real.sqrt 2 + Real.sqrt a)) * platformRho a x) := by
  let S : ℝ := Real.sqrt (2 * a)
  let K : ℝ := platformCrossingScale a x
  let z : ℝ := platformCenter a - x
  let C : ℝ := 1 - ((Real.sqrt 2 - Real.sqrt a) /
    (Real.sqrt 2 + Real.sqrt a)) * platformRho a x
  let D : ℝ := (z + K) / 2
  have hS : 0 < S := Real.sqrt_pos.2 (mul_pos (by norm_num) ha)
  have hK : 0 < K := platformCrossingScale_pos hx ha2
  have hz : 0 < z := by
    have hca : a < platformCenter a := by
      unfold platformCenter
      linarith
    dsimp only [z]
    linarith
  have hzK : 0 < z + K := add_pos hz hK
  have hD : 0 < D := div_pos hzK (by norm_num)
  have hS_sq : S ^ 2 = 2 * a := by
    dsimp only [S]
    exact Real.sq_sqrt (mul_nonneg (by norm_num) ha.le)
  have hK_sq : K ^ 2 = (a - x) * (2 - x) := by
    dsimp only [K]
    exact platformCrossingScale_sq hx ha2
  have hCeq : C = (S + K - x) / (z + K) := by
    dsimp only [C, S, K, z]
    exact platformExterior_correction_eq ha ha2 hx
  have hCnum : 0 < S + K - x := by
    by_cases hxneg : x < 0
    · linarith
    · have hxpos : 0 < x := lt_of_le_of_ne (le_of_not_gt hxneg) (Ne.symm hx0)
      have hKgt : x < S + K := by
        have hcross : (S + K) ^ 2 - x ^ 2 =
            4 * a - (a + 2) * x + 2 * S * K := by
          nlinarith
        have hright : 0 < 4 * a - (a + 2) * x + 2 * S * K := by
          have hax : 0 < a - x := sub_pos.mpr hx
          nlinarith [mul_pos hax (by norm_num : (0 : ℝ) < 4)]
        nlinarith [sq_nonneg (S + K + x)]
      linarith
  have hC : 0 < C := by
    rw [hCeq]
    exact div_pos hCnum hzK
  have hD0sqrt :
      Real.sqrt ((1 / 2 : ℝ) * a⁻¹) = 1 / S := by
    have honeS : 0 < 1 / S := one_div_pos.mpr hS
    have hsq : (1 / 2 : ℝ) * a⁻¹ = (1 / S) ^ 2 := by
      field_simp [ha.ne', hS.ne']
      nlinarith [hS_sq]
    rw [hsq, Real.sqrt_sq_eq_abs, abs_of_pos honeS]
  have hD0 :
      intervalExteriorD0 (1 / 2 : ℝ) a⁻¹ =
        (platformCenter a + S) / (4 * a) := by
    rw [intervalExteriorD0, hD0sqrt]
    change ((1 / 2 : ℝ) + a⁻¹ + 2 * (1 / S)) / 4 =
      (((a + 2) / 2) + S) / (4 * a)
    field_simp [ha.ne', hS.ne']
    nlinarith [hS_sq]
  have hcenterS : 0 < platformCenter a + S := by
    have hc : 0 < platformCenter a := by
      unfold platformCenter
      linarith
    exact add_pos hc hS
  have hD0pos : 0 < intervalExteriorD0 (1 / 2 : ℝ) a⁻¹ := by
    rw [hD0]
    exact div_pos hcenterS (mul_pos (by norm_num) ha)
  have hNfactor :
      4 * a - (a + 2) * x + 2 * S * K =
        (S + K - x) * (S + K + x) := by
    nlinarith
  have hbridge :
      (S + K + x) * (z + K) =
        (S + K - x) * (platformCenter a + S) := by
    dsimp only [z]
    have hc : platformCenter a = (a + 2) / 2 := rfl
    rw [hc]
    nlinarith
  have hCplus : 0 < S + K + x := by
    have hprod : 0 < (S + K + x) * (z + K) := by
      rw [hbridge]
      exact mul_pos hCnum hcenterS
    rcases (mul_pos_iff.mp hprod) with hpos | hneg
    · exact hpos.1
    · linarith [hzK]
  have hNpos : 0 < 4 * a - (a + 2) * x + 2 * S * K := by
    rw [hNfactor]
    exact mul_pos hCnum hCplus
  have hratio (E : ℝ) (hE :
      |x| * E =
        (4 * a - (a + 2) * x + 2 * S * K) / (8 * a)) :
      |x| * E / intervalExteriorD0 (1 / 2 : ℝ) a⁻¹ = D * C ^ 2 := by
    rw [hE, hD0, hCeq]
    dsimp only [D]
    rw [hNfactor]
    field_simp [ha.ne', hcenterS.ne', hzK.ne']
    nlinarith [hbridge]
  have hlogRatio (E : ℝ) (hEpos : 0 < E)
      (hratioE :
        |x| * E / intervalExteriorD0 (1 / 2 : ℝ) a⁻¹ = D * C ^ 2) :
      Real.log |x| + Real.log E -
          Real.log (intervalExteriorD0 (1 / 2 : ℝ) a⁻¹) =
        Real.log D + 2 * Real.log C := by
    rw [← Real.log_mul (abs_ne_zero.mpr hx0) hEpos.ne',
      ← Real.log_div
        (mul_ne_zero (abs_ne_zero.mpr hx0) hEpos.ne') hD0pos.ne',
      hratioE, Real.log_mul hD.ne' (pow_ne_zero 2 hC.ne'), Real.log_pow]
    norm_num
  by_cases hxneg : x < 0
  · have hxinv : x⁻¹ < (1 / 2 : ℝ) := by
      exact (inv_lt_zero'.mpr hxneg).trans (by norm_num)
    have hExt := integral_intervalEquilibrium_log_exterior_left_minimal
      (show (1 / 2 : ℝ) < a⁻¹ by
        rw [one_div, inv_lt_inv₀ (by norm_num : (0 : ℝ) < 2) ha]
        exact ha2)
      hxinv
    let E : ℝ := intervalExteriorD0
      ((1 / 2 : ℝ) - x⁻¹) (a⁻¹ - x⁻¹)
    have hEval :
        (1 / Real.pi) *
            (∫ psi : ℝ in 0..Real.pi,
              Real.log |x⁻¹ -
                intervalAngularDistance (1 / 2 : ℝ) a⁻¹ psi|) =
          Real.log E := by
      simpa only [E] using! hExt
    have hsqrtE :
        Real.sqrt (((1 / 2 : ℝ) - x⁻¹) * (a⁻¹ - x⁻¹)) =
          K / (S * (-x)) := by
      have hright : 0 < K / (S * (-x)) :=
        div_pos hK (mul_pos hS (neg_pos.mpr hxneg))
      have hsq :
          ((1 / 2 : ℝ) - x⁻¹) * (a⁻¹ - x⁻¹) =
            (K / (S * (-x))) ^ 2 := by
        field_simp [ha.ne', hx0, hS.ne']
        rw [hS_sq, hK_sq]
        ring
      rw [hsq, Real.sqrt_sq_eq_abs, abs_of_pos hright]
    have hE :
        |x| * E =
          (4 * a - (a + 2) * x + 2 * S * K) / (8 * a) := by
      rw [abs_of_neg hxneg]
      dsimp only [E]
      rw [intervalExteriorD0, hsqrtE]
      field_simp [ha.ne', hx0, hS.ne']
      linear_combination -16 * K * hS_sq
    have hratioE := hratio E hE
    have hprodE : 0 < |x| * E := by
      rw [hE]
      exact div_pos hNpos (mul_pos (by norm_num) ha)
    have hEpos : 0 < E :=
      pos_of_mul_pos_right hprodE (abs_nonneg x)
    rw [hEval]
    simpa only [D, C, z, K] using! hlogRatio E hEpos hratioE
  · have hxpos : 0 < x := lt_of_le_of_ne (le_of_not_gt hxneg) (Ne.symm hx0)
    have hxinv : a⁻¹ < x⁻¹ := (inv_lt_inv₀ ha hxpos).mpr hx
    have hExt := integral_intervalEquilibrium_log_exterior_right_minimal
      (show (1 / 2 : ℝ) < a⁻¹ by
        rw [one_div, inv_lt_inv₀ (by norm_num : (0 : ℝ) < 2) ha]
        exact ha2)
      hxinv
    let E : ℝ := intervalExteriorD0
      (x⁻¹ - a⁻¹) (x⁻¹ - (1 / 2 : ℝ))
    have hEval :
        (1 / Real.pi) *
            (∫ psi : ℝ in 0..Real.pi,
              Real.log |x⁻¹ -
                intervalAngularDistance (1 / 2 : ℝ) a⁻¹ psi|) =
          Real.log E := by
      simpa only [E] using! hExt
    have hsqrtE :
        Real.sqrt ((x⁻¹ - a⁻¹) * (x⁻¹ - (1 / 2 : ℝ))) =
          K / (S * x) := by
      have hright : 0 < K / (S * x) :=
        div_pos hK (mul_pos hS hxpos)
      have hsq :
          (x⁻¹ - a⁻¹) * (x⁻¹ - (1 / 2 : ℝ)) =
            (K / (S * x)) ^ 2 := by
        field_simp [ha.ne', hx0, hS.ne']
        rw [hS_sq, hK_sq]
        ring
      rw [hsq, Real.sqrt_sq_eq_abs, abs_of_pos hright]
    have hE :
        |x| * E =
          (4 * a - (a + 2) * x + 2 * S * K) / (8 * a) := by
      rw [abs_of_pos hxpos]
      dsimp only [E]
      rw [intervalExteriorD0, hsqrtE]
      field_simp [ha.ne', hx0, hS.ne']
      linear_combination -16 * K * hS_sq
    have hratioE := hratio E hE
    have hprodE : 0 < |x| * E := by
      rw [hE]
      exact div_pos hNpos (mul_pos (by norm_num) ha)
    have hEpos : 0 < E :=
      pos_of_mul_pos_right hprodE (abs_nonneg x)
    rw [hEval]
    simpa only [D, C, z, K] using! hlogRatio E hEpos hratioE
set_option maxHeartbeats 800000 in
private lemma integral_platformExterior_balayage_log
    {a x : ℝ} (ha : 0 < a) (ha2 : a < 2)
    (hx : x < a) (hx0 : x ≠ 0) :
    (1 / Real.pi) *
        (∫ theta : ℝ in 0..Real.pi,
          (Real.sqrt (2 * a) / platformAngularDistance a theta) *
            Real.log (platformAngularDistance a theta - x)) =
      Real.log
          ((platformCenter a - x + platformCrossingScale a x) / 2) +
        2 * Real.log
          (1 - ((Real.sqrt 2 - Real.sqrt a) /
              (Real.sqrt 2 + Real.sqrt a)) * platformRho a x) := by
  let J : ℝ → ℝ := intervalAngularDistance (1 / 2 : ℝ) a⁻¹
  have hJ : (1 / 2 : ℝ) < a⁻¹ := by
    rw [one_div, inv_lt_inv₀ (by norm_num : (0 : ℝ) < 2) ha]
    exact ha2
  have hJmem : ∀ psi ∈ Icc (0 : ℝ) Real.pi,
      J psi ∈ Icc (1 / 2 : ℝ) a⁻¹ := by
    intro psi hpsi
    rw [← intervalAngularDistance_image_Icc hJ]
    exact ⟨psi, hpsi, rfl⟩
  have hJpos : ∀ psi ∈ Icc (0 : ℝ) Real.pi, 0 < J psi := by
    intro psi hpsi
    exact (by norm_num : (0 : ℝ) < 1 / 2) |>.trans_le
      (hJmem psi hpsi).1
  have hJinvLower : ∀ psi ∈ Icc (0 : ℝ) Real.pi, a ≤ (J psi)⁻¹ := by
    intro psi hpsi
    have hinv := inv_anti₀ (hJpos psi hpsi) (hJmem psi hpsi).2
    simpa only [inv_inv] using! hinv
  have hneq : ∀ psi ∈ Icc (0 : ℝ) Real.pi,
      x⁻¹ - J psi ≠ 0 := by
    intro psi hpsi heq
    by_cases hxneg : x < 0
    · have hinvneg : x⁻¹ < 0 := inv_lt_zero'.mpr hxneg
      linarith [hJpos psi hpsi]
    · have hxpos : 0 < x := lt_of_le_of_ne (le_of_not_gt hxneg) (Ne.symm hx0)
      have hinv : a⁻¹ < x⁻¹ := (inv_lt_inv₀ ha hxpos).mpr hx
      linarith [(hJmem psi hpsi).2]
  have hJcont : ContinuousOn J (Set.uIcc (0 : ℝ) Real.pi) := by
    unfold J intervalAngularDistance
    fun_prop
  have hEqIntegrable : IntervalIntegrable
      (fun psi : ℝ ↦ Real.log |x⁻¹ - J psi|)
      volume 0 Real.pi := by
    apply ContinuousOn.intervalIntegrable
    exact (continuousOn_const.sub hJcont).abs.log fun psi hpsi ↦ by
      rw [uIcc_of_le Real.pi_pos.le] at hpsi
      exact abs_ne_zero.mpr (hneq psi hpsi)
  have hJIntegrable : IntervalIntegrable
      (fun psi : ℝ ↦ Real.log (J psi)) volume 0 Real.pi := by
    apply ContinuousOn.intervalIntegrable
    exact hJcont.log fun psi hpsi ↦ by
      rw [uIcc_of_le Real.pi_pos.le] at hpsi
      exact (hJpos psi hpsi).ne'
  have hdecomp :
      (∫ psi : ℝ in 0..Real.pi,
          Real.log ((J psi)⁻¹ - x)) =
        ∫ psi : ℝ in 0..Real.pi,
          Real.log |x| + Real.log |x⁻¹ - J psi| - Real.log (J psi) := by
    apply intervalIntegral.integral_congr
    intro psi hpsi
    rw [uIcc_of_le Real.pi_pos.le] at hpsi
    have hJp := hJpos psi hpsi
    have hdiffPos : 0 < (J psi)⁻¹ - x :=
      sub_pos.mpr (hx.trans_le (hJinvLower psi hpsi))
    have hne := hneq psi hpsi
    have hfactor : x - (J psi)⁻¹ =
        x * (J psi - x⁻¹) / J psi := by
      field_simp [hx0, hJp.ne']
    have hsub : J psi - x⁻¹ ≠ 0 :=
      sub_ne_zero.mpr (fun h ↦ hne (sub_eq_zero.mpr h.symm))
    change Real.log ((J psi)⁻¹ - x) =
      Real.log |x| + Real.log |x⁻¹ - J psi| - Real.log (J psi)
    rw [← abs_of_pos hdiffPos, abs_sub_comm, hfactor, abs_div, abs_mul,
      Real.log_div
        (mul_ne_zero (abs_ne_zero.mpr hx0) (abs_ne_zero.mpr hsub))
        (abs_ne_zero.mpr hJp.ne'),
      Real.log_mul (abs_ne_zero.mpr hx0) (abs_ne_zero.mpr hsub),
      abs_of_pos hJp, abs_sub_comm]
  have hExt := integral_intervalEquilibrium_log_exterior
    (show (0 : ℝ) < 1 / 2 by norm_num) hJ
  change (1 / Real.pi) *
      (∫ psi : ℝ in 0..Real.pi, Real.log (J psi)) =
    Real.log (intervalExteriorD0 (1 / 2 : ℝ) a⁻¹) at hExt
  have hInv := integral_platformBalayage_comp_eq_invertedInterval ha ha2
    (fun e ↦ Real.log (e - x))
  change (∫ theta : ℝ in 0..Real.pi,
      (Real.sqrt (2 * a) / platformAngularDistance a theta) *
        Real.log (platformAngularDistance a theta - x)) =
    ∫ psi : ℝ in 0..Real.pi, Real.log ((J psi)⁻¹ - x) at hInv
  have hbalance := platformExterior_log_balance ha ha2 hx hx0
  calc
    (1 / Real.pi) *
        (∫ theta : ℝ in 0..Real.pi,
          (Real.sqrt (2 * a) / platformAngularDistance a theta) *
            Real.log (platformAngularDistance a theta - x)) =
        (1 / Real.pi) *
          (∫ psi : ℝ in 0..Real.pi, Real.log ((J psi)⁻¹ - x)) := by
      rw [hInv]
    _ = (1 / Real.pi) *
        (∫ psi : ℝ in 0..Real.pi,
          Real.log |x| + Real.log |x⁻¹ - J psi| - Real.log (J psi)) := by
      rw [hdecomp]
    _ = (1 / Real.pi) *
        (Real.pi * Real.log |x| +
            (∫ psi : ℝ in 0..Real.pi, Real.log |x⁻¹ - J psi|) -
          ∫ psi : ℝ in 0..Real.pi, Real.log (J psi)) := by
      rw [intervalIntegral.integral_sub
          ((intervalIntegrable_const : IntervalIntegrable
            (fun _ : ℝ ↦ Real.log |x|) volume 0 Real.pi).add hEqIntegrable)
          hJIntegrable,
        intervalIntegral.integral_add intervalIntegrable_const hEqIntegrable,
        intervalIntegral.integral_const]
      simp only [sub_zero, smul_eq_mul]
    _ = Real.log |x| +
          (1 / Real.pi) *
            (∫ psi : ℝ in 0..Real.pi, Real.log |x⁻¹ - J psi|) -
        (1 / Real.pi) *
          (∫ psi : ℝ in 0..Real.pi, Real.log (J psi)) := by
      field_simp [Real.pi_ne_zero]
    _ = Real.log |x| +
          (1 / Real.pi) *
            (∫ psi : ℝ in 0..Real.pi, Real.log |x⁻¹ - J psi|) -
        Real.log (intervalExteriorD0 (1 / 2 : ℝ) a⁻¹) := by
      rw [hExt]
    _ = Real.log
          ((platformCenter a - x + platformCrossingScale a x) / 2) +
        2 * Real.log
          (1 - ((Real.sqrt 2 - Real.sqrt a) /
              (Real.sqrt 2 + Real.sqrt a)) * platformRho a x) := by
      simpa only [J] using! hbalance
set_option maxHeartbeats 800000 in
theorem platformExteriorW_eq_angularPotential
    {k a x : ℝ} (ha : 0 < a) (ha2 : a < 2)
    (hx : x < a) (hx0 : x ≠ 0) :
    platformExteriorW k a x =
      k * Real.log |x| +
        (1 / Real.pi) *
          ∫ theta : ℝ in 0..Real.pi,
            Real.log (platformAngularDistance a theta - x) *
              platformAngularDensity k a theta := by
  let F : ℝ → ℝ := fun theta ↦
    Real.log (platformAngularDistance a theta - x)
  let W : ℝ → ℝ := fun theta ↦
    (Real.sqrt (2 * a) / platformAngularDistance a theta) * F theta
  have hdistancePos : ∀ theta ∈ Set.uIcc (0 : ℝ) Real.pi,
      0 < platformAngularDistance a theta - x := by
    intro theta htheta
    rw [uIcc_of_le Real.pi_pos.le] at htheta
    exact sub_pos.mpr (hx.trans_le
      (platformAngularDistance_mem_Icc ha2.le htheta).1)
  have hF : IntervalIntegrable F volume 0 Real.pi := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.log
    · try dsimp only [F]
      unfold platformAngularDistance
      fun_prop
    · intro theta htheta
      exact (hdistancePos theta htheta).ne'
  have hweightContinuous : ContinuousOn
      (fun theta : ℝ ↦
        Real.sqrt (2 * a) / platformAngularDistance a theta)
      (Set.uIcc (0 : ℝ) Real.pi) := by
    apply continuousOn_const.div
    · have hD : Continuous (fun theta : ℝ =>
          platformCenter a - platformRadius a * Real.cos theta) :=
        continuous_const.sub (continuous_const.mul Real.continuous_cos)
      exact hD.continuousOn
    · intro theta htheta
      rw [uIcc_of_le Real.pi_pos.le] at htheta
      exact (platformAngularDistance_pos ha ha2.le htheta).ne'
  have hW : IntervalIntegrable W volume 0 Real.pi := by
    simpa only [W] using! hF.continuousOn_mul hweightContinuous
  have hEqBase := integral_intervalEquilibrium_log_exterior
    (sub_pos.mpr hx) (sub_lt_sub_right ha2 x)
  have htranslate : ∀ theta : ℝ,
      intervalAngularDistance (a - x) (2 - x) theta =
        platformAngularDistance a theta - x := by
    intro theta
    unfold intervalAngularDistance platformAngularDistance
      platformCenter platformRadius
    ring
  have hD : intervalExteriorD0 (a - x) (2 - x) =
      (platformCenter a - x + platformCrossingScale a x) / 2 := by
    unfold intervalExteriorD0 platformCrossingScale platformCenter
    ring
  have hEq :
      (1 / Real.pi) * (∫ theta : ℝ in 0..Real.pi, F theta) =
        Real.log
          ((platformCenter a - x + platformCrossingScale a x) / 2) := by
    change (1 / Real.pi) *
        (∫ theta : ℝ in 0..Real.pi,
          Real.log (platformAngularDistance a theta - x)) = _
    rw [← hD]
    simpa only [htranslate] using! hEqBase
  have hBal := integral_platformExterior_balayage_log ha ha2 hx hx0
  change (1 / Real.pi) * (∫ theta : ℝ in 0..Real.pi, W theta) =
      Real.log
          ((platformCenter a - x + platformCrossingScale a x) / 2) +
        2 * Real.log
          (1 - ((Real.sqrt 2 - Real.sqrt a) /
              (Real.sqrt 2 + Real.sqrt a)) * platformRho a x) at hBal
  have hDensity :
      (fun theta : ℝ ↦ F theta * platformAngularDensity k a theta) =
        fun theta ↦ (k + 1) * F theta - k * W theta := by
    funext theta
    simp only [F, W, platformAngularDensity, platformDensityCoefficient]
    ring
  have hsplit :
      (∫ theta : ℝ in 0..Real.pi,
          F theta * platformAngularDensity k a theta) =
        (k + 1) * (∫ theta : ℝ in 0..Real.pi, F theta) -
          k * (∫ theta : ℝ in 0..Real.pi, W theta) := by
    rw [hDensity,
      intervalIntegral.integral_sub (hF.const_mul (k + 1)) (hW.const_mul k),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  rw [platformExteriorW_eq]
  change k * Real.log |x| +
          Real.log
            ((platformCenter a - x + platformCrossingScale a x) / 2) -
        2 * k * Real.log
          (1 - ((Real.sqrt 2 - Real.sqrt a) /
              (Real.sqrt 2 + Real.sqrt a)) * platformRho a x) =
      k * Real.log |x| +
        (1 / Real.pi) *
          (∫ theta : ℝ in 0..Real.pi,
            F theta * platformAngularDensity k a theta)
  rw [hsplit]
  calc
    k * Real.log |x| +
          Real.log
            ((platformCenter a - x + platformCrossingScale a x) / 2) -
        2 * k * Real.log
          (1 - ((Real.sqrt 2 - Real.sqrt a) /
              (Real.sqrt 2 + Real.sqrt a)) * platformRho a x) =
        k * Real.log |x| +
          (k + 1) *
            Real.log
              ((platformCenter a - x + platformCrossingScale a x) / 2) -
          k *
            (Real.log
                ((platformCenter a - x + platformCrossingScale a x) / 2) +
              2 * Real.log
                (1 - ((Real.sqrt 2 - Real.sqrt a) /
                    (Real.sqrt 2 + Real.sqrt a)) * platformRho a x)) := by
      ring
    _ = k * Real.log |x| +
          (k + 1) * ((1 / Real.pi) *
            (∫ theta : ℝ in 0..Real.pi, F theta)) -
          k * ((1 / Real.pi) *
            (∫ theta : ℝ in 0..Real.pi, W theta)) := by
      rw [hEq, hBal]
    _ = k * Real.log |x| +
        (1 / Real.pi) *
          ((k + 1) * (∫ theta : ℝ in 0..Real.pi, F theta) -
            k * (∫ theta : ℝ in 0..Real.pi, W theta)) := by ring
end
end Erdos1038
end
section
open MeasureTheory
namespace Erdos1038
noncomputable section
def platformPoissonCosMoment (rho : ℝ) (n : ℕ) : ℝ :=
  ∫ theta in 0..Real.pi,
    platformPoissonKernel rho theta * Real.cos ((n : ℝ) * theta)
lemma intervalIntegrable_cos_nat_mul (n : ℕ) :
    IntervalIntegrable (fun theta : ℝ ↦ Real.cos ((n : ℝ) * theta))
      volume 0 Real.pi :=
  (Real.continuous_cos.comp
    (continuous_const.mul continuous_id)).intervalIntegrable 0 Real.pi
lemma integral_cos_nat_mul_zero_pi {n : ℕ} (hn : 0 < n) :
    (∫ theta in 0..Real.pi, Real.cos ((n : ℝ) * theta)) = 0 := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [intervalIntegral.integral_comp_mul_left Real.cos hn0, integral_cos]
  simp
lemma platformPoissonKernel_mul_den
    {rho theta : ℝ} (hrho0 : 0 ≤ rho) (hrho1 : rho < 1) :
    platformPoissonKernel rho theta *
        (1 - 2 * rho * Real.cos theta + rho ^ 2) =
      1 - rho ^ 2 := by
  unfold platformPoissonKernel
  exact div_mul_cancel₀ _
    (platformPoissonKernel_den_pos (θ := theta) hrho0 hrho1).ne'
lemma intervalIntegrable_platformPoissonKernel_mul_cos
    {rho : ℝ} (hrho0 : 0 ≤ rho) (hrho1 : rho < 1) (n : ℕ) :
    IntervalIntegrable
      (fun theta : ℝ ↦ platformPoissonKernel rho theta *
        Real.cos ((n : ℝ) * theta)) volume 0 Real.pi :=
  (intervalIntegrable_platformPoissonKernel hrho0 hrho1).mul_continuousOn
    (Real.continuous_cos.comp
      (continuous_const.mul continuous_id)).continuousOn
theorem platformPoissonCosMoment_zero
    {rho : ℝ} (hrho0 : 0 ≤ rho) (hrho1 : rho < 1) :
    platformPoissonCosMoment rho 0 = Real.pi := by
  unfold platformPoissonCosMoment
  simpa using! integral_platformPoissonKernel hrho0 hrho1
theorem platformPoissonCosMoment_one
    {rho : ℝ} (hrho0 : 0 ≤ rho) (hrho1 : rho < 1) :
    platformPoissonCosMoment rho 1 = Real.pi * rho := by
  by_cases hrho : rho = 0
  · subst rho
    unfold platformPoissonCosMoment platformPoissonKernel
    norm_num [integral_cos_nat_mul_zero_pi (n := 1) (by norm_num)]
  · have hrhoPos : 0 < rho := lt_of_le_of_ne hrho0 (Ne.symm hrho)
    have hP := intervalIntegrable_platformPoissonKernel hrho0 hrho1
    have hidentity :
        (fun theta : ℝ ↦
          2 * rho *
            (platformPoissonKernel rho theta * Real.cos theta)) =
        fun theta ↦
          (1 + rho ^ 2) * platformPoissonKernel rho theta -
            (1 - rho ^ 2) := by
      funext theta
      have hden := platformPoissonKernel_mul_den
        (theta := theta) hrho0 hrho1
      nlinarith
    have hintegral := intervalIntegral.integral_congr
      (μ := volume)
      (a := (0 : ℝ)) (b := Real.pi)
      (fun theta _ ↦ congrFun hidentity theta)
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (hP.const_mul _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const,
      integral_platformPoissonKernel hrho0 hrho1] at hintegral
    have hmom :
        2 * rho * platformPoissonCosMoment rho 1 =
          (1 + rho ^ 2) * Real.pi - Real.pi * (1 - rho ^ 2) := by
      simpa [platformPoissonCosMoment, smul_eq_mul] using! hintegral
    nlinarith
theorem platformPoissonCosMoment_recurrence
    {rho : ℝ} (hrho0 : 0 ≤ rho) (hrho1 : rho < 1)
    (n : ℕ) (hn : 0 < n) :
    rho * platformPoissonCosMoment rho (n + 1) =
      (1 + rho ^ 2) * platformPoissonCosMoment rho n -
        rho * platformPoissonCosMoment rho (n - 1) := by
  have hPn := intervalIntegrable_platformPoissonKernel_mul_cos
    hrho0 hrho1 n
  have hPnext := intervalIntegrable_platformPoissonKernel_mul_cos
    hrho0 hrho1 (n + 1)
  have hPprev := intervalIntegrable_platformPoissonKernel_mul_cos
    hrho0 hrho1 (n - 1)
  have hcosn := intervalIntegrable_cos_nat_mul n
  have hpoint :
      (fun theta : ℝ ↦
        rho * (platformPoissonKernel rho theta *
          Real.cos (((n + 1 : ℕ) : ℝ) * theta))) =
      fun theta ↦
        (1 + rho ^ 2) *
            (platformPoissonKernel rho theta *
              Real.cos ((n : ℝ) * theta)) -
          rho * (platformPoissonKernel rho theta *
            Real.cos (((n - 1 : ℕ) : ℝ) * theta)) -
          (1 - rho ^ 2) * Real.cos ((n : ℝ) * theta) := by
    funext theta
    have hden := platformPoissonKernel_mul_den
      (theta := theta) hrho0 hrho1
    have hncast : (((n - 1 : ℕ) : ℝ)) = (n : ℝ) - 1 := by
      exact Nat.cast_pred hn
    have hnext : (((n + 1 : ℕ) : ℝ)) * theta =
        (n : ℝ) * theta + theta := by
      push_cast
      ring
    have hprev : (((n - 1 : ℕ) : ℝ)) * theta =
        (n : ℝ) * theta - theta := by
      rw [hncast]
      ring
    have htrig := Real.two_mul_cos_mul_cos ((n : ℝ) * theta) theta
    have hcosrec :
        Real.cos (((n + 1 : ℕ) : ℝ) * theta) +
            Real.cos (((n - 1 : ℕ) : ℝ) * theta) =
          2 * Real.cos theta * Real.cos ((n : ℝ) * theta) := by
      rw [hnext, hprev]
      nlinarith
    have hdenCos := congrArg
      (fun z : ℝ ↦ z * Real.cos ((n : ℝ) * theta)) hden
    have hcosrecMul := congrArg
      (fun z : ℝ ↦ z * platformPoissonKernel rho theta * rho) hcosrec
    ring_nf at hcosrecMul hdenCos ⊢
    linarith
  have hintegral := intervalIntegral.integral_congr
    (μ := volume)
    (a := (0 : ℝ)) (b := Real.pi)
    (fun theta _ ↦ congrFun hpoint theta)
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub
      ((hPn.const_mul _).sub (hPprev.const_mul _))
      (hcosn.const_mul _),
    intervalIntegral.integral_sub (hPn.const_mul _) (hPprev.const_mul _),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    integral_cos_nat_mul_zero_pi hn] at hintegral
  simpa [platformPoissonCosMoment] using! hintegral
theorem platformPoissonCosMoment_eq
    {rho : ℝ} (hrho0 : 0 ≤ rho) (hrho1 : rho < 1) (n : ℕ) :
    platformPoissonCosMoment rho n = Real.pi * rho ^ n := by
  by_cases hrho : rho = 0
  · subst rho
    cases n with
    | zero => simpa using! platformPoissonCosMoment_zero (rho := 0) (by norm_num) (by norm_num)
    | succ n =>
        unfold platformPoissonCosMoment platformPoissonKernel
        norm_num
        simpa only [Nat.cast_add, Nat.cast_one] using!
          integral_cos_nat_mul_zero_pi (n := n + 1) (Nat.succ_pos n)
  · induction n using Nat.twoStepInduction with
    | zero =>
        simpa using! platformPoissonCosMoment_zero hrho0 hrho1
    | one =>
        simpa using! platformPoissonCosMoment_one hrho0 hrho1
    | more n ih0 ih1 =>
        have hrec := platformPoissonCosMoment_recurrence
          hrho0 hrho1 (n + 1) (Nat.succ_pos n)
        rw [show n + 1 + 1 = n + 2 by omega,
          show n + 1 - 1 = n by omega, ih0, ih1] at hrec
        apply (mul_left_cancel₀ hrho)
        rw [hrec]
        simp only [pow_add, pow_one, pow_two]
        ring
theorem one_div_pi_mul_platformPoissonCosMoment
    {rho : ℝ} (hrho0 : 0 ≤ rho) (hrho1 : rho < 1) (n : ℕ) :
    (1 / Real.pi) * platformPoissonCosMoment rho n = rho ^ n := by
  rw [platformPoissonCosMoment_eq hrho0 hrho1]
  field_simp [Real.pi_ne_zero]
end
end Erdos1038
end
section
open MeasureTheory
open scoped BigOperators
namespace Erdos1038
noncomputable section
def evenSecondKindAngularMode (m : ℕ) (theta : ℝ) : ℝ :=
  1 + ∑ l ∈ Finset.range m, 2 *
    Real.cos (((2 * (l + 1) : ℕ) : ℝ) * theta)
def oddSecondKindAngularMode (m : ℕ) (theta : ℝ) : ℝ :=
  ∑ l ∈ Finset.range m, 2 *
    Real.cos (((2 * l + 1 : ℕ) : ℝ) * theta)
lemma continuous_evenSecondKindAngularMode (m : ℕ) :
    Continuous (evenSecondKindAngularMode m) := by
  unfold evenSecondKindAngularMode
  fun_prop
lemma continuous_oddSecondKindAngularMode (m : ℕ) :
    Continuous (oddSecondKindAngularMode m) := by
  unfold oddSecondKindAngularMode
  fun_prop
lemma evenSecondKindAngularMode_succ (m : ℕ) (theta : ℝ) :
    evenSecondKindAngularMode (m + 1) theta =
      evenSecondKindAngularMode m theta +
        2 * Real.cos (((2 * (m + 1) : ℕ) : ℝ) * theta) := by
  simp [evenSecondKindAngularMode, Finset.sum_range_succ]
  ring
lemma oddSecondKindAngularMode_succ (m : ℕ) (theta : ℝ) :
    oddSecondKindAngularMode (m + 1) theta =
      oddSecondKindAngularMode m theta +
        2 * Real.cos (((2 * m + 1 : ℕ) : ℝ) * theta) := by
  simp [oddSecondKindAngularMode, Finset.sum_range_succ]
lemma even_power_sum_closed_form
    {rho : ℝ} (hrho0 : 0 ≤ rho) (hrho1 : rho < 1) (m : ℕ) :
    1 + 2 * ∑ l ∈ Finset.range m, rho ^ (2 * (l + 1)) =
      (1 + rho ^ 2 - 2 * rho ^ (2 * m + 2)) / (1 - rho ^ 2) := by
  have hden : 1 - rho ^ 2 ≠ 0 := by nlinarith
  have hshift :
      (∑ l ∈ Finset.range m, rho ^ (2 * (l + 1))) =
        rho ^ 2 * ∑ l ∈ Finset.range m, (rho ^ 2) ^ l := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l hl
    simp only [Finset.mem_range] at hl
    rw [pow_mul, pow_succ]
    ring
  have hgeom := geom_sum_mul_neg (rho ^ 2) m
  have hlast : rho ^ (2 * m + 2) = rho ^ 2 * (rho ^ 2) ^ m := by
    rw [pow_add, pow_mul]
    ring
  apply (eq_div_iff hden).2
  rw [hshift, hlast]
  calc
    (1 + 2 * (rho ^ 2 * ∑ l ∈ Finset.range m, (rho ^ 2) ^ l)) *
          (1 - rho ^ 2) =
        (1 - rho ^ 2) + 2 * rho ^ 2 *
          ((∑ l ∈ Finset.range m, (rho ^ 2) ^ l) * (1 - rho ^ 2)) := by
            ring
    _ = (1 - rho ^ 2) + 2 * rho ^ 2 * (1 - (rho ^ 2) ^ m) := by
      rw [hgeom]
    _ = 1 + rho ^ 2 - 2 * (rho ^ 2 * (rho ^ 2) ^ m) := by ring
lemma odd_power_sum_closed_form
    {rho : ℝ} (hrho0 : 0 ≤ rho) (hrho1 : rho < 1) (m : ℕ) :
    2 * ∑ l ∈ Finset.range m, rho ^ (2 * l + 1) =
      2 * rho * (1 - rho ^ (2 * m)) / (1 - rho ^ 2) := by
  have hden : 1 - rho ^ 2 ≠ 0 := by nlinarith
  have hshift :
      (∑ l ∈ Finset.range m, rho ^ (2 * l + 1)) =
        rho * ∑ l ∈ Finset.range m, (rho ^ 2) ^ l := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l hl
    simp only [Finset.mem_range] at hl
    rw [pow_add, pow_mul]
    ring
  have hgeom := geom_sum_mul_neg (rho ^ 2) m
  have hlast : rho ^ (2 * m) = (rho ^ 2) ^ m := pow_mul rho 2 m
  apply (eq_div_iff hden).2
  rw [hshift, hlast]
  calc
    (2 * (rho * ∑ l ∈ Finset.range m, (rho ^ 2) ^ l)) *
          (1 - rho ^ 2) =
        2 * rho *
          ((∑ l ∈ Finset.range m, (rho ^ 2) ^ l) * (1 - rho ^ 2)) := by
            ring
    _ = 2 * rho * (1 - (rho ^ 2) ^ m) := by rw [hgeom]
lemma integral_platformPoisson_evenSecondKind_eq_power_sum
    {rho : ℝ} (hrho0 : 0 ≤ rho) (hrho1 : rho < 1) (m : ℕ) :
    (∫ theta in 0..Real.pi,
      platformPoissonKernel rho theta * evenSecondKindAngularMode m theta) =
      Real.pi *
        (1 + 2 * ∑ l ∈ Finset.range m, rho ^ (2 * (l + 1))) := by
  induction m with
  | zero =>
      simp [evenSecondKindAngularMode,
        integral_platformPoissonKernel hrho0 hrho1]
  | succ m ih =>
      have hPmode :=
        (intervalIntegrable_platformPoissonKernel hrho0 hrho1).mul_continuousOn
          (continuous_evenSecondKindAngularMode m).continuousOn
      have hterm :=
        (intervalIntegrable_platformPoissonKernel_mul_cos
          hrho0 hrho1 (2 * (m + 1))).const_mul 2
      have hpoint :
          (fun theta : ℝ ↦ platformPoissonKernel rho theta *
            evenSecondKindAngularMode (m + 1) theta) =
          fun theta ↦
            platformPoissonKernel rho theta * evenSecondKindAngularMode m theta +
              2 * (platformPoissonKernel rho theta *
                Real.cos (((2 * (m + 1) : ℕ) : ℝ) * theta)) := by
        funext theta
        rw [evenSecondKindAngularMode_succ]
        ring
      rw [hpoint,
        intervalIntegral.integral_add hPmode hterm, ih,
        intervalIntegral.integral_const_mul]
      change Real.pi *
          (1 + 2 * ∑ l ∈ Finset.range m, rho ^ (2 * (l + 1))) +
          2 * platformPoissonCosMoment rho (2 * (m + 1)) = _
      rw [platformPoissonCosMoment_eq hrho0 hrho1,
        Finset.sum_range_succ]
      ring
lemma integral_platformPoisson_oddSecondKind_eq_power_sum
    {rho : ℝ} (hrho0 : 0 ≤ rho) (hrho1 : rho < 1) (m : ℕ) :
    (∫ theta in 0..Real.pi,
      platformPoissonKernel rho theta * oddSecondKindAngularMode m theta) =
      Real.pi * (2 * ∑ l ∈ Finset.range m, rho ^ (2 * l + 1)) := by
  induction m with
  | zero => simp [oddSecondKindAngularMode]
  | succ m ih =>
      have hPmode :=
        (intervalIntegrable_platformPoissonKernel hrho0 hrho1).mul_continuousOn
          (continuous_oddSecondKindAngularMode m).continuousOn
      have hterm :=
        (intervalIntegrable_platformPoissonKernel_mul_cos
          hrho0 hrho1 (2 * m + 1)).const_mul 2
      have hpoint :
          (fun theta : ℝ ↦ platformPoissonKernel rho theta *
            oddSecondKindAngularMode (m + 1) theta) =
          fun theta ↦
            platformPoissonKernel rho theta * oddSecondKindAngularMode m theta +
              2 * (platformPoissonKernel rho theta *
                Real.cos (((2 * m + 1 : ℕ) : ℝ) * theta)) := by
        funext theta
        rw [oddSecondKindAngularMode_succ]
        ring
      rw [hpoint,
        intervalIntegral.integral_add hPmode hterm, ih,
        intervalIntegral.integral_const_mul]
      change Real.pi * (2 * ∑ l ∈ Finset.range m, rho ^ (2 * l + 1)) +
          2 * platformPoissonCosMoment rho (2 * m + 1) = _
      rw [platformPoissonCosMoment_eq hrho0 hrho1,
        Finset.sum_range_succ]
      ring
theorem one_div_pi_mul_integral_platformPoisson_evenSecondKind
    {rho : ℝ} (hrho0 : 0 ≤ rho) (hrho1 : rho < 1) (m : ℕ) :
    (1 / Real.pi) *
        (∫ theta in 0..Real.pi,
          platformPoissonKernel rho theta * evenSecondKindAngularMode m theta) =
      (1 + rho ^ 2 - 2 * rho ^ (2 * m + 2)) / (1 - rho ^ 2) := by
  rw [integral_platformPoisson_evenSecondKind_eq_power_sum hrho0 hrho1,
    even_power_sum_closed_form hrho0 hrho1]
  field_simp [Real.pi_ne_zero]
theorem one_div_pi_mul_integral_platformPoisson_oddSecondKind
    {rho : ℝ} (hrho0 : 0 ≤ rho) (hrho1 : rho < 1) (m : ℕ) :
    (1 / Real.pi) *
        (∫ theta in 0..Real.pi,
          platformPoissonKernel rho theta * oddSecondKindAngularMode m theta) =
      2 * rho * (1 - rho ^ (2 * m)) / (1 - rho ^ 2) := by
  rw [integral_platformPoisson_oddSecondKind_eq_power_sum hrho0 hrho1,
    odd_power_sum_closed_form hrho0 hrho1]
  field_simp [Real.pi_ne_zero]
theorem one_div_pi_mul_integral_evenSecondKind (m : ℕ) :
    (1 / Real.pi) *
        (∫ theta in 0..Real.pi, evenSecondKindAngularMode m theta) = 1 := by
  have h := one_div_pi_mul_integral_platformPoisson_evenSecondKind
    (rho := 0) (by norm_num) (by norm_num) m
  simpa [platformPoissonKernel, show 2 * m + 2 ≠ 0 by omega] using! h
theorem one_div_pi_mul_integral_oddSecondKind (m : ℕ) :
    (1 / Real.pi) *
        (∫ theta in 0..Real.pi, oddSecondKindAngularMode m theta) = 0 := by
  have h := one_div_pi_mul_integral_platformPoisson_oddSecondKind
    (rho := 0) (by norm_num) (by norm_num) m
  simpa [platformPoissonKernel] using! h
end
end Erdos1038
end
section
open Polynomial
namespace Erdos1038
noncomputable section
open Polynomial.Chebyshev
def evenSecondKindIndex (m : ℕ) : ℤ := 2 * (m : ℤ)
def oddSecondKindIndex (m : ℕ) : ℤ := 2 * (m : ℤ) - 1
theorem chebyshevU_sub_two_eq_two_mul_T (n : ℤ) :
    U ℝ n - U ℝ (n - 2) = 2 * T ℝ n := by
  have hT := T_eq_U_sub_X_mul_U (R := ℝ) n
  have hU := U_eq (R := ℝ) n
  have hprev : U ℝ (n - 2) = 2 * X * U ℝ (n - 1) - U ℝ n := by
    linear_combination hU
  rw [hprev]
  calc
    U ℝ n - (2 * X * U ℝ (n - 1) - U ℝ n) =
        2 * (U ℝ n - X * U ℝ (n - 1)) := by ring
    _ = 2 * T ℝ n := by rw [← hT]
lemma chebyshevU_eval_two_step (n : ℤ) (theta : ℝ) :
    (U ℝ n).eval (Real.cos theta) =
      (U ℝ (n - 2)).eval (Real.cos theta) +
        2 * Real.cos ((n : ℝ) * theta) := by
  have h := congrArg (fun p : Polynomial ℝ ↦ p.eval (Real.cos theta))
    (chebyshevU_sub_two_eq_two_mul_T n)
  simp only [eval_sub, eval_mul, eval_ofNat, T_real_cos] at h
  linarith
theorem evenSecondKindAngularMode_eq_chebyshevU
    (m : ℕ) (theta : ℝ) :
    evenSecondKindAngularMode m theta =
      (U ℝ (evenSecondKindIndex m)).eval (Real.cos theta) := by
  induction m with
  | zero => simp [evenSecondKindAngularMode, evenSecondKindIndex]
  | succ m ih =>
      rw [evenSecondKindAngularMode_succ, ih]
      have h := (chebyshevU_eval_two_step
        (evenSecondKindIndex (m + 1)) theta).symm
      have hindex : evenSecondKindIndex (m + 1) - 2 =
          evenSecondKindIndex m := by
        simp [evenSecondKindIndex]
        ring
      rw [hindex] at h
      have hfrequency : ((evenSecondKindIndex (m + 1) : ℤ) : ℝ) =
          ((2 * (m + 1) : ℕ) : ℝ) := by
        simp [evenSecondKindIndex]
      rw [hfrequency] at h
      exact h
theorem oddSecondKindAngularMode_eq_chebyshevU
    (m : ℕ) (theta : ℝ) :
    oddSecondKindAngularMode m theta =
      (U ℝ (oddSecondKindIndex m)).eval (Real.cos theta) := by
  induction m with
  | zero => simp [oddSecondKindAngularMode, oddSecondKindIndex]
  | succ m ih =>
      rw [oddSecondKindAngularMode_succ, ih]
      have h := (chebyshevU_eval_two_step
        (oddSecondKindIndex (m + 1)) theta).symm
      have hindex : oddSecondKindIndex (m + 1) - 2 =
          oddSecondKindIndex m := by
        simp [oddSecondKindIndex]
        ring
      rw [hindex] at h
      have hfrequency : ((oddSecondKindIndex (m + 1) : ℤ) : ℝ) =
          ((2 * m + 1 : ℕ) : ℝ) := by
        simp [oddSecondKindIndex]
        ring
      rw [hfrequency] at h
      exact h
end
end Erdos1038
end
section
open MeasureTheory Polynomial
namespace Erdos1038
noncomputable section
open Polynomial.Chebyshev
def finiteHilbertKernelPolynomial : ℕ → ℝ → Polynomial ℝ
  | 0, _ => 0
  | 1, _ => 1
  | n + 2, t =>
      C (2 * t) * finiteHilbertKernelPolynomial (n + 1) t -
        finiteHilbertKernelPolynomial n t +
        C 2 * T ℝ (n + 1)
@[simp] lemma finiteHilbertKernelPolynomial_zero (t : ℝ) :
    finiteHilbertKernelPolynomial 0 t = 0 := rfl
@[simp] lemma finiteHilbertKernelPolynomial_one (t : ℝ) :
    finiteHilbertKernelPolynomial 1 t = 1 := rfl
lemma finiteHilbertKernelPolynomial_add_two (n : ℕ) (t : ℝ) :
    finiteHilbertKernelPolynomial (n + 2) t =
      C (2 * t) * finiteHilbertKernelPolynomial (n + 1) t -
        finiteHilbertKernelPolynomial n t + C 2 * T ℝ (n + 1) := rfl
theorem chebyshevT_sub_eval_eq_mul_finiteHilbertKernel
    (n : ℕ) (t : ℝ) :
    T ℝ n - C ((T ℝ n).eval t) =
      (X - C t) * finiteHilbertKernelPolynomial n t := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp [finiteHilbertKernelPolynomial]
  | more n ih0 ih1 =>
      rw [show ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 by omega,
        T_add_two, finiteHilbertKernelPolynomial_add_two]
      simp only [eval_sub, eval_mul, eval_ofNat, eval_X,
        map_sub, map_mul, map_ofNat]
      norm_num only [Nat.cast_add, Nat.cast_one] at ih1
      calc
        2 * X * T ℝ ((n : ℤ) + 1) - T ℝ n -
              (2 * C t * C ((T ℝ ((n : ℤ) + 1)).eval t) -
                C ((T ℝ n).eval t)) =
            2 * (X - C t) * T ℝ ((n : ℤ) + 1) +
              2 * C t *
                (T ℝ ((n : ℤ) + 1) -
                  C ((T ℝ ((n : ℤ) + 1)).eval t)) -
              (T ℝ n - C ((T ℝ n).eval t)) := by ring
        _ = 2 * (X - C t) * T ℝ ((n : ℤ) + 1) +
              2 * C t *
                ((X - C t) * finiteHilbertKernelPolynomial (n + 1) t) -
              (X - C t) * finiteHilbertKernelPolynomial n t := by
            rw [ih0, ih1]
        _ = (X - C t) *
              (2 * C t * finiteHilbertKernelPolynomial (n + 1) t -
                finiteHilbertKernelPolynomial n t +
                2 * T ℝ ((n : ℤ) + 1)) := by ring
def finiteHilbertRegularizedCos (n : ℕ) (theta phi : ℝ) : ℝ :=
  -(finiteHilbertKernelPolynomial n (Real.cos theta)).eval (Real.cos phi)
lemma continuous_finiteHilbertRegularizedCos (n : ℕ) (theta : ℝ) :
    Continuous (finiteHilbertRegularizedCos n theta) := by
  unfold finiteHilbertRegularizedCos
  fun_prop
lemma intervalIntegrable_finiteHilbertRegularizedCos
    (n : ℕ) (theta : ℝ) :
    IntervalIntegrable (finiteHilbertRegularizedCos n theta)
      volume 0 Real.pi :=
  (continuous_finiteHilbertRegularizedCos n theta).intervalIntegrable _ _
theorem finiteHilbertRegularizedCos_eq_div
    {n : ℕ} {theta phi : ℝ}
    (hoff : Real.cos theta ≠ Real.cos phi) :
    finiteHilbertRegularizedCos n theta phi =
      (Real.cos ((n : ℝ) * phi) - Real.cos ((n : ℝ) * theta)) /
        (Real.cos theta - Real.cos phi) := by
  have hpoly := congrArg
    (fun p : Polynomial ℝ ↦ p.eval (Real.cos phi))
    (chebyshevT_sub_eval_eq_mul_finiteHilbertKernel n (Real.cos theta))
  simp only [eval_sub, eval_mul, eval_C, eval_X, T_real_cos] at hpoly
  unfold finiteHilbertRegularizedCos
  apply (eq_div_iff (sub_ne_zero.mpr hoff)).2
  calc
    -eval (Real.cos phi)
          (finiteHilbertKernelPolynomial n (Real.cos theta)) *
        (Real.cos theta - Real.cos phi) =
      (Real.cos phi - Real.cos theta) *
        eval (Real.cos phi)
          (finiteHilbertKernelPolynomial n (Real.cos theta)) := by ring
    _ = Real.cos ((n : ℝ) * phi) - Real.cos ((n : ℝ) * theta) :=
      hpoly.symm
lemma intervalIntegrable_chebyshevT_cos (n : ℕ) :
    IntervalIntegrable
      (fun phi : ℝ ↦ (T ℝ n).eval (Real.cos phi))
      volume 0 Real.pi := by
  simpa only [T_real_cos] using! intervalIntegrable_cos_nat_mul n
lemma intervalIntegrable_finiteHilbertKernel
    (n : ℕ) (t : ℝ) :
    IntervalIntegrable
      (fun phi : ℝ ↦
        (finiteHilbertKernelPolynomial n t).eval (Real.cos phi))
      volume 0 Real.pi := by
  apply Continuous.intervalIntegrable
  fun_prop
lemma integral_chebyshevT_cos_zero_pi {n : ℕ} (hn : 0 < n) :
    (∫ phi in 0..Real.pi, (T ℝ n).eval (Real.cos phi)) = 0 := by
  simp only [T_real_cos]
  simpa using! integral_cos_nat_mul_zero_pi hn
theorem one_div_pi_mul_integral_finiteHilbertKernel
    (n : ℕ) (t : ℝ) :
    (1 / Real.pi) *
        (∫ phi in 0..Real.pi,
          (finiteHilbertKernelPolynomial n t).eval (Real.cos phi)) =
      (U ℝ ((n : ℤ) - 1)).eval t := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
      rw [show ((1 : ℕ) : ℤ) - 1 = 0 by norm_num]
      simp [finiteHilbertKernelPolynomial]
  | more n ih0 ih1 =>
      have hnext := intervalIntegrable_finiteHilbertKernel (n + 1) t
      have hprev := intervalIntegrable_finiteHilbertKernel n t
      have hT := intervalIntegrable_chebyshevT_cos (n + 1)
      norm_num only [Nat.cast_add, Nat.cast_one] at hT
      have hTint := integral_chebyshevT_cos_zero_pi
        (n := n + 1) (Nat.succ_pos n)
      norm_num only [Nat.cast_add, Nat.cast_one] at hTint
      rw [finiteHilbertKernelPolynomial_add_two]
      simp only [eval_add, eval_sub, eval_mul, eval_C]
      rw [intervalIntegral.integral_add
          ((hnext.const_mul (2 * t)).sub hprev) (hT.const_mul 2),
        intervalIntegral.integral_sub
          (hnext.const_mul (2 * t)) hprev,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul,
        hTint]
      have hnext' :
          (1 / Real.pi) *
              (∫ phi in 0..Real.pi,
                (finiteHilbertKernelPolynomial (n + 1) t).eval
                  (Real.cos phi)) =
            (U ℝ (((n + 1 : ℕ) : ℤ) - 1)).eval t := ih1
      have hprev' :
          (1 / Real.pi) *
              (∫ phi in 0..Real.pi,
                (finiteHilbertKernelPolynomial n t).eval (Real.cos phi)) =
            (U ℝ ((n : ℤ) - 1)).eval t := ih0
      have hU := congrArg (fun p : Polynomial ℝ ↦ p.eval t)
        (U_add_two (R := ℝ) ((n : ℤ) - 1))
      simp only [eval_sub, eval_mul, eval_ofNat, eval_X] at hU
      rw [show (n : ℤ) - 1 + 1 = n by ring,
        show (n : ℤ) - 1 + 2 = (n : ℤ) + 1 by ring] at hU
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp [hpi] at hnext' hprev' ⊢
      norm_num only [Nat.cast_add, Nat.cast_one] at hnext'
      rw [show (n : ℤ) + 1 - 1 = n by ring] at hnext'
      rw [show ((n + 2 : ℕ) : ℤ) - 1 = (n : ℤ) + 1 by omega]
      rw [hnext', hprev', hU]
      ring
theorem one_div_pi_mul_integral_finiteHilbertRegularizedCos
    (n : ℕ) (theta : ℝ) :
    (1 / Real.pi) *
        (∫ phi in 0..Real.pi, finiteHilbertRegularizedCos n theta phi) =
      -(U ℝ ((n : ℤ) - 1)).eval (Real.cos theta) := by
  unfold finiteHilbertRegularizedCos
  rw [intervalIntegral.integral_neg]
  calc
    (1 / Real.pi) *
        -(∫ phi in 0..Real.pi,
          (finiteHilbertKernelPolynomial n (Real.cos theta)).eval
            (Real.cos phi)) =
      -((1 / Real.pi) *
        (∫ phi in 0..Real.pi,
          (finiteHilbertKernelPolynomial n (Real.cos theta)).eval
            (Real.cos phi))) := by ring
    _ = _ := by rw [one_div_pi_mul_integral_finiteHilbertKernel]
theorem one_div_pi_mul_integral_finiteHilbertRegularizedCos_odd
    (m : ℕ) (theta : ℝ) :
    (1 / Real.pi) *
        (∫ phi in 0..Real.pi,
          finiteHilbertRegularizedCos (2 * m + 1) theta phi) =
      -evenSecondKindAngularMode m theta := by
  rw [one_div_pi_mul_integral_finiteHilbertRegularizedCos,
    evenSecondKindAngularMode_eq_chebyshevU]
  congr 2
  simp [evenSecondKindIndex]
theorem one_div_pi_mul_integral_finiteHilbertRegularizedCos_even
    (m : ℕ) (theta : ℝ) :
    (1 / Real.pi) *
        (∫ phi in 0..Real.pi,
          finiteHilbertRegularizedCos (2 * (m + 1)) theta phi) =
      -oddSecondKindAngularMode (m + 1) theta := by
  rw [one_div_pi_mul_integral_finiteHilbertRegularizedCos,
    oddSecondKindAngularMode_eq_chebyshevU]
  congr 2
end
end Erdos1038
end
section
open scoped BigOperators
namespace Erdos1038
noncomputable section
def endpointPoissonZero (rho : ℝ) : ℝ :=
  (1 + 2 * rho + rho ^ 2) / (1 - rho ^ 2)
def endpointAdjointGamma
    (r sigmaMinus sigmaPlus rhoMinus rhoPlus : ℝ) : ℝ :=
  (2 / r) *
    (sigmaMinus * rhoMinus / (1 - rhoMinus ^ 2) +
      sigmaPlus * rhoPlus / (1 - rhoPlus ^ 2))
def endpointAdjointD
    (sigmaMinus sigmaPlus rhoMinus rhoPlus : ℝ) : ℝ :=
  sigmaMinus * endpointPoissonZero rhoMinus +
    sigmaPlus * endpointPoissonZero rhoPlus
def endpointExteriorCosCoefficient
    (r sigmaMinus sigmaPlus rhoMinus rhoPlus : ℝ) (n : ℕ) : ℝ :=
  -(4 / r) *
    (sigmaMinus * rhoMinus ^ (n + 1) / (1 - rhoMinus ^ 2) +
      sigmaPlus * rhoPlus ^ (n + 1) / (1 - rhoPlus ^ 2))
def endpointAdjointEvenCosCoefficient
    (r sigmaMinus sigmaPlus rhoMinus rhoPlus : ℝ) (m : ℕ) : ℝ :=
  (2 / r) *
    (sigmaMinus *
        (2 * rhoMinus * (1 - rhoMinus ^ (2 * (m + 1))) /
          (1 - rhoMinus ^ 2)) +
      sigmaPlus *
        (2 * rhoPlus * (1 - rhoPlus ^ (2 * (m + 1))) /
          (1 - rhoPlus ^ 2)))
def endpointAdjointOddCosCoefficient
    (r sigmaMinus sigmaPlus rhoMinus rhoPlus : ℝ) (m : ℕ) : ℝ :=
  -(2 / r) *
    (endpointAdjointD sigmaMinus sigmaPlus rhoMinus rhoPlus -
      (sigmaMinus *
          ((1 + rhoMinus ^ 2 - 2 * rhoMinus ^ (2 * m + 2)) /
            (1 - rhoMinus ^ 2)) +
        sigmaPlus *
          ((1 + rhoPlus ^ 2 - 2 * rhoPlus ^ (2 * m + 2)) /
            (1 - rhoPlus ^ 2))))
theorem endpointExterior_sub_adjoint_even
    {r sigmaMinus sigmaPlus rhoMinus rhoPlus : ℝ}
    (hr : r ≠ 0) (hm : 1 - rhoMinus ^ 2 ≠ 0)
    (hp : 1 - rhoPlus ^ 2 ≠ 0) (m : ℕ) :
    endpointExteriorCosCoefficient r sigmaMinus sigmaPlus
        rhoMinus rhoPlus (2 * (m + 1)) -
      endpointAdjointEvenCosCoefficient r sigmaMinus sigmaPlus
        rhoMinus rhoPlus m =
      -2 * endpointAdjointGamma r sigmaMinus sigmaPlus rhoMinus rhoPlus := by
  unfold endpointExteriorCosCoefficient endpointAdjointEvenCosCoefficient
    endpointAdjointGamma
  simp only [pow_add, pow_one]
  field_simp [hr, hm, hp]
  ring
theorem endpointExterior_sub_adjoint_odd
    {r sigmaMinus sigmaPlus rhoMinus rhoPlus : ℝ}
    (hr : r ≠ 0) (hm : 1 - rhoMinus ^ 2 ≠ 0)
    (hp : 1 - rhoPlus ^ 2 ≠ 0) (m : ℕ) :
    endpointExteriorCosCoefficient r sigmaMinus sigmaPlus
        rhoMinus rhoPlus (2 * m + 1) -
      endpointAdjointOddCosCoefficient r sigmaMinus sigmaPlus
        rhoMinus rhoPlus m =
      2 * endpointAdjointGamma r sigmaMinus sigmaPlus rhoMinus rhoPlus := by
  unfold endpointExteriorCosCoefficient endpointAdjointOddCosCoefficient
    endpointAdjointD endpointPoissonZero endpointAdjointGamma
  simp only [pow_add, pow_one]
  field_simp [hr, hm, hp]
  ring
theorem finite_endpoint_adjoint_coefficient_identity
    {α β : Type*} [Fintype α] [Fintype β]
    {r sigmaMinus sigmaPlus rhoMinus rhoPlus : ℝ}
    (hr : r ≠ 0) (hm : 1 - rhoMinus ^ 2 ≠ 0)
    (hp : 1 - rhoPlus ^ 2 ≠ 0)
    (f0 : ℝ) (evenMode : α → ℕ) (oddMode : β → ℕ)
    (evenCoefficient : α → ℝ) (oddCoefficient : β → ℝ) :
    (-endpointAdjointGamma r sigmaMinus sigmaPlus rhoMinus rhoPlus * f0 +
          ∑ i, evenCoefficient i *
            endpointExteriorCosCoefficient r sigmaMinus sigmaPlus
              rhoMinus rhoPlus (2 * (evenMode i + 1)) +
          ∑ i, oddCoefficient i *
            endpointExteriorCosCoefficient r sigmaMinus sigmaPlus
              rhoMinus rhoPlus (2 * oddMode i + 1)) -
        ((∑ i, evenCoefficient i *
            endpointAdjointEvenCosCoefficient r sigmaMinus sigmaPlus
              rhoMinus rhoPlus (evenMode i)) +
          ∑ i, oddCoefficient i *
            endpointAdjointOddCosCoefficient r sigmaMinus sigmaPlus
              rhoMinus rhoPlus (oddMode i)) =
      -endpointAdjointGamma r sigmaMinus sigmaPlus rhoMinus rhoPlus *
        (f0 + 2 * ∑ i, evenCoefficient i -
          2 * ∑ i, oddCoefficient i) := by
  let Gamma := endpointAdjointGamma r sigmaMinus sigmaPlus rhoMinus rhoPlus
  have heven :
      (∑ i, evenCoefficient i *
          endpointExteriorCosCoefficient r sigmaMinus sigmaPlus
            rhoMinus rhoPlus (2 * (evenMode i + 1))) -
        ∑ i, evenCoefficient i *
          endpointAdjointEvenCosCoefficient r sigmaMinus sigmaPlus
            rhoMinus rhoPlus (evenMode i) =
      -2 * Gamma * ∑ i, evenCoefficient i := by
    rw [← Finset.sum_sub_distrib]
    simp_rw [← mul_sub,
      endpointExterior_sub_adjoint_even hr hm hp]
    rw [← Finset.sum_mul]
    ring
  have hodd :
      (∑ i, oddCoefficient i *
          endpointExteriorCosCoefficient r sigmaMinus sigmaPlus
            rhoMinus rhoPlus (2 * oddMode i + 1)) -
        ∑ i, oddCoefficient i *
          endpointAdjointOddCosCoefficient r sigmaMinus sigmaPlus
            rhoMinus rhoPlus (oddMode i) =
      2 * Gamma * ∑ i, oddCoefficient i := by
    rw [← Finset.sum_sub_distrib]
    simp_rw [← mul_sub,
      endpointExterior_sub_adjoint_odd hr hm hp]
    rw [← Finset.sum_mul]
    ring
  change (-Gamma * f0 + _ + _) - (_ + _) = -Gamma * _
  calc
    (-Gamma * f0 +
          ∑ i, evenCoefficient i *
            endpointExteriorCosCoefficient r sigmaMinus sigmaPlus
              rhoMinus rhoPlus (2 * (evenMode i + 1)) +
          ∑ i, oddCoefficient i *
            endpointExteriorCosCoefficient r sigmaMinus sigmaPlus
              rhoMinus rhoPlus (2 * oddMode i + 1)) -
        ((∑ i, evenCoefficient i *
            endpointAdjointEvenCosCoefficient r sigmaMinus sigmaPlus
              rhoMinus rhoPlus (evenMode i)) +
          ∑ i, oddCoefficient i *
            endpointAdjointOddCosCoefficient r sigmaMinus sigmaPlus
              rhoMinus rhoPlus (oddMode i)) =
      -Gamma * f0 +
        ((∑ i, evenCoefficient i *
            endpointExteriorCosCoefficient r sigmaMinus sigmaPlus
              rhoMinus rhoPlus (2 * (evenMode i + 1))) -
          ∑ i, evenCoefficient i *
            endpointAdjointEvenCosCoefficient r sigmaMinus sigmaPlus
              rhoMinus rhoPlus (evenMode i)) +
        ((∑ i, oddCoefficient i *
            endpointExteriorCosCoefficient r sigmaMinus sigmaPlus
              rhoMinus rhoPlus (2 * oddMode i + 1)) -
          ∑ i, oddCoefficient i *
            endpointAdjointOddCosCoefficient r sigmaMinus sigmaPlus
              rhoMinus rhoPlus (oddMode i)) := by ring
    _ = -Gamma * f0 +
        (-2 * Gamma * ∑ i, evenCoefficient i) +
        (2 * Gamma * ∑ i, oddCoefficient i) := by rw [heven, hodd]
    _ = -Gamma *
        (f0 + 2 * ∑ i, evenCoefficient i -
          2 * ∑ i, oddCoefficient i) := by ring
lemma endpointPoissonZero_eq_kernel_zero
    {rho : ℝ} (hrhoOne : rho ≠ 1) (hrhoNegOne : rho ≠ -1) :
    endpointPoissonZero rho = platformPoissonKernel rho 0 := by
  rw [platformPoissonKernel_zero hrhoOne]
  unfold endpointPoissonZero
  have hminus : 1 - rho ≠ 0 := sub_ne_zero.mpr hrhoOne.symm
  have hplus : 1 + rho ≠ 0 := by
    intro h
    apply hrhoNegOne
    linarith
  rw [show 1 - rho ^ 2 = (1 - rho) * (1 + rho) by ring]
  field_simp [hminus, hplus]
  ring
theorem endpointAdjointD_eq_adjointNormalization
    {a xMinus xPlus sigmaMinus sigmaPlus : ℝ}
    (hxMinus : xMinus < a) (hxPlus : xPlus < a) (ha2 : a < 2) :
    endpointAdjointD sigmaMinus sigmaPlus
        (platformRho a xMinus) (platformRho a xPlus) =
      adjointNormalization a xMinus xPlus sigmaMinus sigmaPlus := by
  have hrm := platformRho_mem_Ioo hxMinus ha2
  have hrp := platformRho_mem_Ioo hxPlus ha2
  rw [adjointNormalization_eq_poisson_zero hxMinus hxPlus ha2]
  unfold endpointAdjointD
  rw [endpointPoissonZero_eq_kernel_zero
      (ne_of_lt hrm.2) (by linarith [hrm.1]),
    endpointPoissonZero_eq_kernel_zero
      (ne_of_lt hrp.2) (by linarith [hrp.1])]
lemma endpointGamma_crossingTerm
    {a x sigma : ℝ} (hx : x < a) (ha2 : a < 2) :
    (2 / platformRadius a) *
        (sigma * platformRho a x / (1 - platformRho a x ^ 2)) =
      sigma / platformCrossingScale a x := by
  have hr : 0 < platformRadius a := platformRadius_pos ha2
  have hK : 0 < platformCrossingScale a x :=
    platformCrossingScale_pos hx ha2
  have hrho := platformRho_mem_Ioo hx ha2
  have hsquare : platformRho a x ^ 2 < 1 := by
    simpa [pow_two] using! mul_self_lt_mul_self hrho.1.le hrho.2
  have hden : 0 < 1 - platformRho a x ^ 2 := sub_pos.mpr hsquare
  have hid := platformRho_crossing_identity hx ha2
  field_simp [hr.ne', hK.ne', hden.ne']
  linear_combination sigma * hid
theorem endpointAdjointGamma_eq_crossingScales
    {a xMinus xPlus sigmaMinus sigmaPlus : ℝ}
    (hxMinus : xMinus < a) (hxPlus : xPlus < a) (ha2 : a < 2) :
    endpointAdjointGamma (platformRadius a) sigmaMinus sigmaPlus
        (platformRho a xMinus) (platformRho a xPlus) =
      sigmaMinus / platformCrossingScale a xMinus +
        sigmaPlus / platformCrossingScale a xPlus := by
  unfold endpointAdjointGamma
  rw [mul_add,
    endpointGamma_crossingTerm hxMinus ha2,
    endpointGamma_crossingTerm hxPlus ha2]
end
end Erdos1038
end
section
open MeasureTheory
namespace Erdos1038
noncomputable section
def endpointAdjointAngularDensity
    (sigmaMinus sigmaPlus rhoMinus rhoPlus theta : ℝ) : ℝ :=
  endpointAdjointD sigmaMinus sigmaPlus rhoMinus rhoPlus -
    sigmaMinus * platformPoissonKernel rhoMinus theta -
    sigmaPlus * platformPoissonKernel rhoPlus theta
lemma continuous_endpointAdjointAngularDensity
    {sigmaMinus sigmaPlus rhoMinus rhoPlus : ℝ}
    (hm0 : 0 ≤ rhoMinus) (hm1 : rhoMinus < 1)
    (hp0 : 0 ≤ rhoPlus) (hp1 : rhoPlus < 1) :
    Continuous (endpointAdjointAngularDensity
      sigmaMinus sigmaPlus rhoMinus rhoPlus) := by
  have hminus : Continuous (platformPoissonKernel rhoMinus) := by
    unfold platformPoissonKernel
    apply Continuous.div continuous_const
    · have hDen : Continuous (fun theta : ℝ =>
          1 - 2 * rhoMinus * Real.cos theta + rhoMinus ^ 2) :=
        (continuous_const.sub
          (continuous_const.mul Real.continuous_cos)).add continuous_const
      exact hDen
    · intro theta
      exact (platformPoissonKernel_den_pos
        (θ := theta) hm0 hm1).ne'
  have hplus : Continuous (platformPoissonKernel rhoPlus) := by
    unfold platformPoissonKernel
    apply Continuous.div continuous_const
    · have hDen : Continuous (fun theta : ℝ =>
          1 - 2 * rhoPlus * Real.cos theta + rhoPlus ^ 2) :=
        (continuous_const.sub
          (continuous_const.mul Real.continuous_cos)).add continuous_const
      exact hDen
    · intro theta
      exact (platformPoissonKernel_den_pos
        (θ := theta) hp0 hp1).ne'
  unfold endpointAdjointAngularDensity
  exact (continuous_const.sub (continuous_const.mul hminus)).sub
    (continuous_const.mul hplus)
lemma intervalIntegrable_endpointAdjointAngularDensity_mul_evenMode
    {sigmaMinus sigmaPlus rhoMinus rhoPlus : ℝ}
    (hm0 : 0 ≤ rhoMinus) (hm1 : rhoMinus < 1)
    (hp0 : 0 ≤ rhoPlus) (hp1 : rhoPlus < 1) (m : ℕ) :
    IntervalIntegrable
      (fun theta : ℝ ↦ endpointAdjointAngularDensity
        sigmaMinus sigmaPlus rhoMinus rhoPlus theta *
          evenSecondKindAngularMode m theta)
      volume 0 Real.pi :=
  ((continuous_endpointAdjointAngularDensity hm0 hm1 hp0 hp1).mul
    (continuous_evenSecondKindAngularMode m)).intervalIntegrable _ _
lemma intervalIntegrable_endpointAdjointAngularDensity_mul_oddMode
    {sigmaMinus sigmaPlus rhoMinus rhoPlus : ℝ}
    (hm0 : 0 ≤ rhoMinus) (hm1 : rhoMinus < 1)
    (hp0 : 0 ≤ rhoPlus) (hp1 : rhoPlus < 1) (m : ℕ) :
    IntervalIntegrable
      (fun theta : ℝ ↦ endpointAdjointAngularDensity
        sigmaMinus sigmaPlus rhoMinus rhoPlus theta *
          oddSecondKindAngularMode m theta)
      volume 0 Real.pi :=
  ((continuous_endpointAdjointAngularDensity hm0 hm1 hp0 hp1).mul
    (continuous_oddSecondKindAngularMode m)).intervalIntegrable _ _
theorem one_div_pi_mul_integral_endpointAdjointDensity_evenMode
    {sigmaMinus sigmaPlus rhoMinus rhoPlus : ℝ}
    (hm0 : 0 ≤ rhoMinus) (hm1 : rhoMinus < 1)
    (hp0 : 0 ≤ rhoPlus) (hp1 : rhoPlus < 1) (m : ℕ) :
    (1 / Real.pi) *
        (∫ theta in 0..Real.pi,
          endpointAdjointAngularDensity
              sigmaMinus sigmaPlus rhoMinus rhoPlus theta *
            evenSecondKindAngularMode m theta) =
      endpointAdjointD sigmaMinus sigmaPlus rhoMinus rhoPlus -
        (sigmaMinus *
            ((1 + rhoMinus ^ 2 - 2 * rhoMinus ^ (2 * m + 2)) /
              (1 - rhoMinus ^ 2)) +
          sigmaPlus *
            ((1 + rhoPlus ^ 2 - 2 * rhoPlus ^ (2 * m + 2)) /
              (1 - rhoPlus ^ 2))) := by
  let M : ℝ → ℝ := evenSecondKindAngularMode m
  have hM : IntervalIntegrable M volume (0 : ℝ) Real.pi :=
    (continuous_evenSecondKindAngularMode m).intervalIntegrable _ _
  have hPmM : IntervalIntegrable
      (fun theta : ℝ ↦ platformPoissonKernel rhoMinus theta * M theta)
      volume 0 Real.pi :=
    (intervalIntegrable_platformPoissonKernel hm0 hm1).mul_continuousOn
      (continuous_evenSecondKindAngularMode m).continuousOn
  have hPpM : IntervalIntegrable
      (fun theta : ℝ ↦ platformPoissonKernel rhoPlus theta * M theta)
      volume 0 Real.pi :=
    (intervalIntegrable_platformPoissonKernel hp0 hp1).mul_continuousOn
      (continuous_evenSecondKindAngularMode m).continuousOn
  have hpoint :
      (fun theta : ℝ ↦ endpointAdjointAngularDensity
          sigmaMinus sigmaPlus rhoMinus rhoPlus theta * M theta) =
      fun theta ↦
        endpointAdjointD sigmaMinus sigmaPlus rhoMinus rhoPlus * M theta -
          sigmaMinus *
            (platformPoissonKernel rhoMinus theta * M theta) -
          sigmaPlus *
            (platformPoissonKernel rhoPlus theta * M theta) := by
    funext theta
    unfold endpointAdjointAngularDensity
    ring
  rw [hpoint,
    intervalIntegral.integral_sub
      ((hM.const_mul _).sub (hPmM.const_mul _)) (hPpM.const_mul _),
    intervalIntegral.integral_sub (hM.const_mul _) (hPmM.const_mul _),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  have hmean := one_div_pi_mul_integral_evenSecondKind m
  have hm := one_div_pi_mul_integral_platformPoisson_evenSecondKind
    hm0 hm1 m
  have hp := one_div_pi_mul_integral_platformPoisson_evenSecondKind
    hp0 hp1 m
  field_simp [Real.pi_ne_zero] at hmean hm hp ⊢
  rw [hmean, hm, hp]
  ring
theorem one_div_pi_mul_integral_endpointAdjointDensity_oddMode
    {sigmaMinus sigmaPlus rhoMinus rhoPlus : ℝ}
    (hm0 : 0 ≤ rhoMinus) (hm1 : rhoMinus < 1)
    (hp0 : 0 ≤ rhoPlus) (hp1 : rhoPlus < 1) (m : ℕ) :
    (1 / Real.pi) *
        (∫ theta in 0..Real.pi,
          endpointAdjointAngularDensity
              sigmaMinus sigmaPlus rhoMinus rhoPlus theta *
            oddSecondKindAngularMode m theta) =
      -(sigmaMinus *
          (2 * rhoMinus * (1 - rhoMinus ^ (2 * m)) /
            (1 - rhoMinus ^ 2)) +
        sigmaPlus *
          (2 * rhoPlus * (1 - rhoPlus ^ (2 * m)) /
            (1 - rhoPlus ^ 2))) := by
  let M : ℝ → ℝ := oddSecondKindAngularMode m
  have hM : IntervalIntegrable M volume (0 : ℝ) Real.pi :=
    (continuous_oddSecondKindAngularMode m).intervalIntegrable _ _
  have hPmM : IntervalIntegrable
      (fun theta : ℝ ↦ platformPoissonKernel rhoMinus theta * M theta)
      volume 0 Real.pi :=
    (intervalIntegrable_platformPoissonKernel hm0 hm1).mul_continuousOn
      (continuous_oddSecondKindAngularMode m).continuousOn
  have hPpM : IntervalIntegrable
      (fun theta : ℝ ↦ platformPoissonKernel rhoPlus theta * M theta)
      volume 0 Real.pi :=
    (intervalIntegrable_platformPoissonKernel hp0 hp1).mul_continuousOn
      (continuous_oddSecondKindAngularMode m).continuousOn
  have hpoint :
      (fun theta : ℝ ↦ endpointAdjointAngularDensity
          sigmaMinus sigmaPlus rhoMinus rhoPlus theta * M theta) =
      fun theta ↦
        endpointAdjointD sigmaMinus sigmaPlus rhoMinus rhoPlus * M theta -
          sigmaMinus *
            (platformPoissonKernel rhoMinus theta * M theta) -
          sigmaPlus *
            (platformPoissonKernel rhoPlus theta * M theta) := by
    funext theta
    unfold endpointAdjointAngularDensity
    ring
  rw [hpoint,
    intervalIntegral.integral_sub
      ((hM.const_mul _).sub (hPmM.const_mul _)) (hPpM.const_mul _),
    intervalIntegral.integral_sub (hM.const_mul _) (hPmM.const_mul _),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  have hmean := one_div_pi_mul_integral_oddSecondKind m
  have hm := one_div_pi_mul_integral_platformPoisson_oddSecondKind
    hm0 hm1 m
  have hp := one_div_pi_mul_integral_platformPoisson_oddSecondKind
    hp0 hp1 m
  field_simp [Real.pi_ne_zero] at hmean hm hp ⊢
  rw [hmean, hm, hp]
  ring
theorem finiteHilbert_evenMode_adjointPairing
    {r sigmaMinus sigmaPlus rhoMinus rhoPlus : ℝ}
    (hm0 : 0 ≤ rhoMinus) (hm1 : rhoMinus < 1)
    (hp0 : 0 ≤ rhoPlus) (hp1 : rhoPlus < 1) (m : ℕ) :
    (2 / r) * (1 / Real.pi) *
        (∫ theta in 0..Real.pi,
          endpointAdjointAngularDensity
              sigmaMinus sigmaPlus rhoMinus rhoPlus theta *
            (-oddSecondKindAngularMode (m + 1) theta)) =
      endpointAdjointEvenCosCoefficient
        r sigmaMinus sigmaPlus rhoMinus rhoPlus m := by
  have hneg :
      (fun theta : ℝ ↦ endpointAdjointAngularDensity
          sigmaMinus sigmaPlus rhoMinus rhoPlus theta *
        (-oddSecondKindAngularMode (m + 1) theta)) =
      fun theta ↦ -(endpointAdjointAngularDensity
          sigmaMinus sigmaPlus rhoMinus rhoPlus theta *
        oddSecondKindAngularMode (m + 1) theta) := by
    funext theta
    ring
  rw [hneg, intervalIntegral.integral_neg]
  have hpair : (1 / Real.pi) *
      (∫ theta in 0..Real.pi,
        endpointAdjointAngularDensity
            sigmaMinus sigmaPlus rhoMinus rhoPlus theta *
          oddSecondKindAngularMode (m + 1) theta) =
      -(sigmaMinus *
          (2 * rhoMinus * (1 - rhoMinus ^ (2 * (m + 1))) /
            (1 - rhoMinus ^ 2)) +
        sigmaPlus *
          (2 * rhoPlus * (1 - rhoPlus ^ (2 * (m + 1))) /
            (1 - rhoPlus ^ 2))) :=
    one_div_pi_mul_integral_endpointAdjointDensity_oddMode
      hm0 hm1 hp0 hp1 (m + 1)
  calc
    (2 / r) * (1 / Real.pi) *
          -(∫ theta in 0..Real.pi,
            endpointAdjointAngularDensity
                sigmaMinus sigmaPlus rhoMinus rhoPlus theta *
              oddSecondKindAngularMode (m + 1) theta) =
        -(2 / r) * ((1 / Real.pi) *
          (∫ theta in 0..Real.pi,
            endpointAdjointAngularDensity
                sigmaMinus sigmaPlus rhoMinus rhoPlus theta *
              oddSecondKindAngularMode (m + 1) theta)) := by ring
    _ = endpointAdjointEvenCosCoefficient
          r sigmaMinus sigmaPlus rhoMinus rhoPlus m := by
      rw [hpair]
      unfold endpointAdjointEvenCosCoefficient
      ring
theorem finiteHilbert_oddMode_adjointPairing
    {r sigmaMinus sigmaPlus rhoMinus rhoPlus : ℝ}
    (hm0 : 0 ≤ rhoMinus) (hm1 : rhoMinus < 1)
    (hp0 : 0 ≤ rhoPlus) (hp1 : rhoPlus < 1) (m : ℕ) :
    (2 / r) * (1 / Real.pi) *
        (∫ theta in 0..Real.pi,
          endpointAdjointAngularDensity
              sigmaMinus sigmaPlus rhoMinus rhoPlus theta *
            (-evenSecondKindAngularMode m theta)) =
      endpointAdjointOddCosCoefficient
        r sigmaMinus sigmaPlus rhoMinus rhoPlus m := by
  have hneg :
      (fun theta : ℝ ↦ endpointAdjointAngularDensity
          sigmaMinus sigmaPlus rhoMinus rhoPlus theta *
        (-evenSecondKindAngularMode m theta)) =
      fun theta ↦ -(endpointAdjointAngularDensity
          sigmaMinus sigmaPlus rhoMinus rhoPlus theta *
        evenSecondKindAngularMode m theta) := by
    funext theta
    ring
  rw [hneg, intervalIntegral.integral_neg]
  have hpair : (1 / Real.pi) *
      (∫ theta in 0..Real.pi,
        endpointAdjointAngularDensity
            sigmaMinus sigmaPlus rhoMinus rhoPlus theta *
          evenSecondKindAngularMode m theta) =
      endpointAdjointD sigmaMinus sigmaPlus rhoMinus rhoPlus -
        (sigmaMinus *
            ((1 + rhoMinus ^ 2 - 2 * rhoMinus ^ (2 * m + 2)) /
              (1 - rhoMinus ^ 2)) +
          sigmaPlus *
            ((1 + rhoPlus ^ 2 - 2 * rhoPlus ^ (2 * m + 2)) /
              (1 - rhoPlus ^ 2))) :=
    one_div_pi_mul_integral_endpointAdjointDensity_evenMode
      hm0 hm1 hp0 hp1 m
  calc
    (2 / r) * (1 / Real.pi) *
          -(∫ theta in 0..Real.pi,
            endpointAdjointAngularDensity
                sigmaMinus sigmaPlus rhoMinus rhoPlus theta *
              evenSecondKindAngularMode m theta) =
        -(2 / r) * ((1 / Real.pi) *
          (∫ theta in 0..Real.pi,
            endpointAdjointAngularDensity
                sigmaMinus sigmaPlus rhoMinus rhoPlus theta *
              evenSecondKindAngularMode m theta)) := by ring
    _ = endpointAdjointOddCosCoefficient
          r sigmaMinus sigmaPlus rhoMinus rhoPlus m := by
      rw [hpair]
      unfold endpointAdjointOddCosCoefficient
      ring
end
end Erdos1038
end
section
open MeasureTheory
open scoped BigOperators
namespace Erdos1038
noncomputable section
def finiteEndpointCosinePolynomial
    {alpha beta : Type*} [Fintype alpha] [Fintype beta]
    (f0 : ℝ) (evenMode : alpha → ℕ) (oddMode : beta → ℕ)
    (evenCoefficient : alpha → ℝ) (oddCoefficient : beta → ℝ)
    (theta : ℝ) : ℝ :=
  f0 +
    2 * ∑ i, evenCoefficient i *
      Real.cos (((2 * (evenMode i + 1) : ℕ) : ℝ) * theta) +
    2 * ∑ i, oddCoefficient i *
      Real.cos (((2 * oddMode i + 1 : ℕ) : ℝ) * theta)
def finiteEndpointHilbertTransform
    {alpha beta : Type*} [Fintype alpha] [Fintype beta]
    (r : ℝ) (evenMode : alpha → ℕ) (oddMode : beta → ℕ)
    (evenCoefficient : alpha → ℝ) (oddCoefficient : beta → ℝ)
    (theta : ℝ) : ℝ :=
  (∑ i, evenCoefficient i *
      ((2 / r) * (-oddSecondKindAngularMode (evenMode i + 1) theta))) +
    ∑ i, oddCoefficient i *
      ((2 / r) * (-evenSecondKindAngularMode (oddMode i) theta))
def finiteEndpointExteriorVariation
    {alpha beta : Type*} [Fintype alpha] [Fintype beta]
    (r sigmaMinus sigmaPlus rhoMinus rhoPlus f0 : ℝ)
    (evenMode : alpha → ℕ) (oddMode : beta → ℕ)
    (evenCoefficient : alpha → ℝ) (oddCoefficient : beta → ℝ) : ℝ :=
  -endpointAdjointGamma r sigmaMinus sigmaPlus rhoMinus rhoPlus * f0 +
    ∑ i, evenCoefficient i *
      endpointExteriorCosCoefficient r sigmaMinus sigmaPlus
        rhoMinus rhoPlus (2 * (evenMode i + 1)) +
    ∑ i, oddCoefficient i *
      endpointExteriorCosCoefficient r sigmaMinus sigmaPlus
        rhoMinus rhoPlus (2 * oddMode i + 1)
theorem finiteEndpointCosinePolynomial_at_pi
    {alpha beta : Type*} [Fintype alpha] [Fintype beta]
    (f0 : ℝ) (evenMode : alpha → ℕ) (oddMode : beta → ℕ)
    (evenCoefficient : alpha → ℝ) (oddCoefficient : beta → ℝ) :
    finiteEndpointCosinePolynomial f0 evenMode oddMode
        evenCoefficient oddCoefficient Real.pi =
      f0 + 2 * ∑ i, evenCoefficient i -
        2 * ∑ i, oddCoefficient i := by
  classical
  have heven (n : ℕ) :
      (-1 : ℝ) ^ (2 * (n + 1)) = 1 := by
    rw [pow_mul]
    norm_num
  have hodd (n : ℕ) :
      (-1 : ℝ) ^ (2 * n + 1) = -1 := by
    rw [pow_add, pow_mul]
    norm_num
  unfold finiteEndpointCosinePolynomial
  simp_rw [Real.cos_nat_mul_pi, heven, hodd, mul_one, mul_neg]
  rw [Finset.sum_neg_distrib]
  ring_nf
private theorem one_div_pi_mul_integral_endpointAdjointDensity_evenTerm
    {r sigmaMinus sigmaPlus rhoMinus rhoPlus coefficient : ℝ}
    (hm0 : 0 ≤ rhoMinus) (hm1 : rhoMinus < 1)
    (hp0 : 0 ≤ rhoPlus) (hp1 : rhoPlus < 1) (m : ℕ) :
    (1 / Real.pi) *
        (∫ theta in 0..Real.pi,
          endpointAdjointAngularDensity
              sigmaMinus sigmaPlus rhoMinus rhoPlus theta *
            (coefficient *
              ((2 / r) * (-oddSecondKindAngularMode (m + 1) theta)))) =
      coefficient * endpointAdjointEvenCosCoefficient
        r sigmaMinus sigmaPlus rhoMinus rhoPlus m := by
  have hpoint :
      (fun theta : ℝ ↦ endpointAdjointAngularDensity
          sigmaMinus sigmaPlus rhoMinus rhoPlus theta *
        (coefficient *
          ((2 / r) * (-oddSecondKindAngularMode (m + 1) theta)))) =
      fun theta ↦ (coefficient * (2 / r)) *
        (endpointAdjointAngularDensity
            sigmaMinus sigmaPlus rhoMinus rhoPlus theta *
          (-oddSecondKindAngularMode (m + 1) theta)) := by
    funext theta
    ring
  rw [hpoint, intervalIntegral.integral_const_mul]
  have hpair := finiteHilbert_evenMode_adjointPairing
    (r := r) (sigmaMinus := sigmaMinus) (sigmaPlus := sigmaPlus)
      hm0 hm1 hp0 hp1 m
  calc
    (1 / Real.pi) *
          ((coefficient * (2 / r)) *
            (∫ theta in 0..Real.pi,
              endpointAdjointAngularDensity
                  sigmaMinus sigmaPlus rhoMinus rhoPlus theta *
                (-oddSecondKindAngularMode (m + 1) theta))) =
        coefficient * ((2 / r) * (1 / Real.pi) *
          (∫ theta in 0..Real.pi,
            endpointAdjointAngularDensity
                sigmaMinus sigmaPlus rhoMinus rhoPlus theta *
              (-oddSecondKindAngularMode (m + 1) theta))) := by ring
    _ = _ := by rw [hpair]
private theorem one_div_pi_mul_integral_endpointAdjointDensity_oddTerm
    {r sigmaMinus sigmaPlus rhoMinus rhoPlus coefficient : ℝ}
    (hm0 : 0 ≤ rhoMinus) (hm1 : rhoMinus < 1)
    (hp0 : 0 ≤ rhoPlus) (hp1 : rhoPlus < 1) (m : ℕ) :
    (1 / Real.pi) *
        (∫ theta in 0..Real.pi,
          endpointAdjointAngularDensity
              sigmaMinus sigmaPlus rhoMinus rhoPlus theta *
            (coefficient *
              ((2 / r) * (-evenSecondKindAngularMode m theta)))) =
      coefficient * endpointAdjointOddCosCoefficient
        r sigmaMinus sigmaPlus rhoMinus rhoPlus m := by
  have hpoint :
      (fun theta : ℝ ↦ endpointAdjointAngularDensity
          sigmaMinus sigmaPlus rhoMinus rhoPlus theta *
        (coefficient * ((2 / r) *
          (-evenSecondKindAngularMode m theta)))) =
      fun theta ↦ (coefficient * (2 / r)) *
        (endpointAdjointAngularDensity
            sigmaMinus sigmaPlus rhoMinus rhoPlus theta *
          (-evenSecondKindAngularMode m theta)) := by
    funext theta
    ring
  rw [hpoint, intervalIntegral.integral_const_mul]
  have hpair := finiteHilbert_oddMode_adjointPairing
    (r := r) (sigmaMinus := sigmaMinus) (sigmaPlus := sigmaPlus)
      hm0 hm1 hp0 hp1 m
  calc
    (1 / Real.pi) *
          ((coefficient * (2 / r)) *
            (∫ theta in 0..Real.pi,
              endpointAdjointAngularDensity
                  sigmaMinus sigmaPlus rhoMinus rhoPlus theta *
                (-evenSecondKindAngularMode m theta))) =
        coefficient * ((2 / r) * (1 / Real.pi) *
          (∫ theta in 0..Real.pi,
            endpointAdjointAngularDensity
                sigmaMinus sigmaPlus rhoMinus rhoPlus theta *
              (-evenSecondKindAngularMode m theta))) := by ring
    _ = _ := by rw [hpair]
theorem one_div_pi_mul_integral_endpointAdjointDensity_finiteTransform
    {alpha beta : Type*} [Fintype alpha] [Fintype beta]
    {r sigmaMinus sigmaPlus rhoMinus rhoPlus : ℝ}
    (hm0 : 0 ≤ rhoMinus) (hm1 : rhoMinus < 1)
    (hp0 : 0 ≤ rhoPlus) (hp1 : rhoPlus < 1)
    (evenMode : alpha → ℕ) (oddMode : beta → ℕ)
    (evenCoefficient : alpha → ℝ) (oddCoefficient : beta → ℝ) :
    (1 / Real.pi) *
        (∫ theta in 0..Real.pi,
          endpointAdjointAngularDensity
              sigmaMinus sigmaPlus rhoMinus rhoPlus theta *
            finiteEndpointHilbertTransform r evenMode oddMode
              evenCoefficient oddCoefficient theta) =
      (∑ i, evenCoefficient i *
        endpointAdjointEvenCosCoefficient r sigmaMinus sigmaPlus
          rhoMinus rhoPlus (evenMode i)) +
        ∑ i, oddCoefficient i *
          endpointAdjointOddCosCoefficient r sigmaMinus sigmaPlus
            rhoMinus rhoPlus (oddMode i) := by
  classical
  have hEvenTerm (i : alpha) : IntervalIntegrable
      (fun theta : ℝ ↦ endpointAdjointAngularDensity
          sigmaMinus sigmaPlus rhoMinus rhoPlus theta *
        (evenCoefficient i * ((2 / r) *
          (-oddSecondKindAngularMode (evenMode i + 1) theta))))
      volume 0 Real.pi := by
    apply Continuous.intervalIntegrable
    exact (continuous_endpointAdjointAngularDensity hm0 hm1 hp0 hp1).mul
      (continuous_const.mul
        (continuous_const.mul
          (continuous_oddSecondKindAngularMode (evenMode i + 1)).neg))
  have hOddTerm (i : beta) : IntervalIntegrable
      (fun theta : ℝ ↦ endpointAdjointAngularDensity
          sigmaMinus sigmaPlus rhoMinus rhoPlus theta *
        (oddCoefficient i * ((2 / r) *
          (-evenSecondKindAngularMode (oddMode i) theta))))
      volume 0 Real.pi := by
    apply Continuous.intervalIntegrable
    exact (continuous_endpointAdjointAngularDensity hm0 hm1 hp0 hp1).mul
      (continuous_const.mul
        (continuous_const.mul
          (continuous_evenSecondKindAngularMode (oddMode i)).neg))
  let evenIntegrand : ℝ → ℝ :=
    ∑ i, fun theta ↦ endpointAdjointAngularDensity
        sigmaMinus sigmaPlus rhoMinus rhoPlus theta *
      (evenCoefficient i * ((2 / r) *
        (-oddSecondKindAngularMode (evenMode i + 1) theta)))
  let oddIntegrand : ℝ → ℝ :=
    ∑ i, fun theta ↦ endpointAdjointAngularDensity
        sigmaMinus sigmaPlus rhoMinus rhoPlus theta *
      (oddCoefficient i * ((2 / r) *
        (-evenSecondKindAngularMode (oddMode i) theta)))
  have hEvenSum : IntervalIntegrable evenIntegrand volume 0 Real.pi := by
    dsimp [evenIntegrand]
    exact IntervalIntegrable.sum Finset.univ (fun i _hi ↦ hEvenTerm i)
  have hOddSum : IntervalIntegrable oddIntegrand volume 0 Real.pi := by
    dsimp [oddIntegrand]
    exact IntervalIntegrable.sum Finset.univ (fun i _hi ↦ hOddTerm i)
  have hEvenIntegral :
      (∫ theta in 0..Real.pi, evenIntegrand theta) =
        ∑ i, ∫ theta in 0..Real.pi,
          endpointAdjointAngularDensity
              sigmaMinus sigmaPlus rhoMinus rhoPlus theta *
            (evenCoefficient i * ((2 / r) *
              (-oddSecondKindAngularMode (evenMode i + 1) theta))) := by
    dsimp [evenIntegrand]
    simpa only [Finset.sum_apply] using!
      intervalIntegral.integral_finsetSum (s := Finset.univ)
        (fun i _hi ↦ hEvenTerm i)
  have hOddIntegral :
      (∫ theta in 0..Real.pi, oddIntegrand theta) =
        ∑ i, ∫ theta in 0..Real.pi,
          endpointAdjointAngularDensity
              sigmaMinus sigmaPlus rhoMinus rhoPlus theta *
            (oddCoefficient i * ((2 / r) *
              (-evenSecondKindAngularMode (oddMode i) theta))) := by
    dsimp [oddIntegrand]
    simpa only [Finset.sum_apply] using!
      intervalIntegral.integral_finsetSum (s := Finset.univ)
        (fun i _hi ↦ hOddTerm i)
  have hpoint :
      (fun theta : ℝ ↦ endpointAdjointAngularDensity
          sigmaMinus sigmaPlus rhoMinus rhoPlus theta *
        finiteEndpointHilbertTransform r evenMode oddMode
          evenCoefficient oddCoefficient theta) =
      fun theta ↦ evenIntegrand theta + oddIntegrand theta := by
    funext theta
    unfold finiteEndpointHilbertTransform evenIntegrand oddIntegrand
    simp only [mul_add, Finset.mul_sum, Finset.sum_apply]
  calc
    (1 / Real.pi) *
          (∫ theta in 0..Real.pi,
            endpointAdjointAngularDensity
                sigmaMinus sigmaPlus rhoMinus rhoPlus theta *
              finiteEndpointHilbertTransform r evenMode oddMode
                evenCoefficient oddCoefficient theta) =
        (1 / Real.pi) *
          (∫ theta in 0..Real.pi,
            evenIntegrand theta + oddIntegrand theta) := by rw [hpoint]
    _ = (1 / Real.pi) *
          ((∫ theta in 0..Real.pi, evenIntegrand theta) +
            ∫ theta in 0..Real.pi, oddIntegrand theta) := by
      rw [intervalIntegral.integral_add hEvenSum hOddSum]
    _ = _ := by
      rw [hEvenIntegral, hOddIntegral, mul_add,
        Finset.mul_sum, Finset.mul_sum]
      simp_rw [one_div_pi_mul_integral_endpointAdjointDensity_evenTerm
          hm0 hm1 hp0 hp1,
        one_div_pi_mul_integral_endpointAdjointDensity_oddTerm
          hm0 hm1 hp0 hp1]
theorem finiteEndpointExteriorVariation_sub_adjointPairing
    {alpha beta : Type*} [Fintype alpha] [Fintype beta]
    {r sigmaMinus sigmaPlus rhoMinus rhoPlus : ℝ}
    (hr : r ≠ 0) (hm : 1 - rhoMinus ^ 2 ≠ 0)
    (hp : 1 - rhoPlus ^ 2 ≠ 0)
    (hm0 : 0 ≤ rhoMinus) (hm1 : rhoMinus < 1)
    (hp0 : 0 ≤ rhoPlus) (hp1 : rhoPlus < 1)
    (f0 : ℝ) (evenMode : alpha → ℕ) (oddMode : beta → ℕ)
    (evenCoefficient : alpha → ℝ) (oddCoefficient : beta → ℝ) :
    finiteEndpointExteriorVariation r sigmaMinus sigmaPlus
        rhoMinus rhoPlus f0 evenMode oddMode
          evenCoefficient oddCoefficient -
      (1 / Real.pi) *
        (∫ theta in 0..Real.pi,
          endpointAdjointAngularDensity
              sigmaMinus sigmaPlus rhoMinus rhoPlus theta *
            finiteEndpointHilbertTransform r evenMode oddMode
              evenCoefficient oddCoefficient theta) =
      -endpointAdjointGamma r sigmaMinus sigmaPlus rhoMinus rhoPlus *
        finiteEndpointCosinePolynomial f0 evenMode oddMode
          evenCoefficient oddCoefficient Real.pi := by
  rw [one_div_pi_mul_integral_endpointAdjointDensity_finiteTransform
      hm0 hm1 hp0 hp1,
    finiteEndpointCosinePolynomial_at_pi]
  unfold finiteEndpointExteriorVariation
  exact finite_endpoint_adjoint_coefficient_identity
    hr hm hp f0 evenMode oddMode evenCoefficient oddCoefficient
end
end Erdos1038
end
section
open Set MeasureTheory
open scoped BigOperators
namespace Erdos1038
noncomputable section
def finiteEndpointPoissonValue
    {alpha beta : Type*} [Fintype alpha] [Fintype beta]
    (rho f0 : ℝ) (evenMode : alpha → ℕ) (oddMode : beta → ℕ)
    (evenCoefficient : alpha → ℝ) (oddCoefficient : beta → ℝ) : ℝ :=
  f0 +
    2 * ∑ i, evenCoefficient i * rho ^ (2 * (evenMode i + 1)) +
    2 * ∑ i, oddCoefficient i * rho ^ (2 * oddMode i + 1)
private theorem one_div_pi_mul_integral_poisson_cosineTerm
    {rho coefficient : ℝ}
    (hrho0 : 0 ≤ rho) (hrho1 : rho < 1) (n : ℕ) :
    (1 / Real.pi) *
        (∫ theta in 0..Real.pi,
          platformPoissonKernel rho theta *
            (2 * coefficient * Real.cos ((n : ℝ) * theta))) =
      2 * coefficient * rho ^ n := by
  have hpoint :
      (fun theta : ℝ ↦ platformPoissonKernel rho theta *
        (2 * coefficient * Real.cos ((n : ℝ) * theta))) =
      fun theta ↦ (2 * coefficient) *
        (platformPoissonKernel rho theta *
          Real.cos ((n : ℝ) * theta)) := by
    funext theta
    ring
  rw [hpoint, intervalIntegral.integral_const_mul]
  calc
    (1 / Real.pi) * ((2 * coefficient) *
          (∫ theta in 0..Real.pi,
            platformPoissonKernel rho theta *
              Real.cos ((n : ℝ) * theta))) =
        2 * coefficient *
          ((1 / Real.pi) * platformPoissonCosMoment rho n) := by
      unfold platformPoissonCosMoment
      ring
    _ = _ := by
      rw [one_div_pi_mul_platformPoissonCosMoment hrho0 hrho1]
theorem one_div_pi_mul_integral_platformPoisson_finiteEndpointCosinePolynomial
    {alpha beta : Type*} [Fintype alpha] [Fintype beta]
    {rho : ℝ} (hrho0 : 0 ≤ rho) (hrho1 : rho < 1)
    (f0 : ℝ) (evenMode : alpha → ℕ) (oddMode : beta → ℕ)
    (evenCoefficient : alpha → ℝ) (oddCoefficient : beta → ℝ) :
    (1 / Real.pi) *
        (∫ theta in 0..Real.pi,
          platformPoissonKernel rho theta *
            finiteEndpointCosinePolynomial f0 evenMode oddMode
              evenCoefficient oddCoefficient theta) =
      finiteEndpointPoissonValue rho f0 evenMode oddMode
        evenCoefficient oddCoefficient := by
  classical
  let evenIntegrand : ℝ → ℝ :=
    ∑ i, fun theta ↦ platformPoissonKernel rho theta *
      (2 * evenCoefficient i *
        Real.cos (((2 * (evenMode i + 1) : ℕ) : ℝ) * theta))
  let oddIntegrand : ℝ → ℝ :=
    ∑ i, fun theta ↦ platformPoissonKernel rho theta *
      (2 * oddCoefficient i *
        Real.cos (((2 * oddMode i + 1 : ℕ) : ℝ) * theta))
  have hConstant : IntervalIntegrable
      (fun theta : ℝ ↦ platformPoissonKernel rho theta * f0)
      volume 0 Real.pi :=
    (intervalIntegrable_platformPoissonKernel hrho0 hrho1).mul_continuousOn
      continuousOn_const
  have hEvenTerm (i : alpha) : IntervalIntegrable
      (fun theta : ℝ ↦ platformPoissonKernel rho theta *
        (2 * evenCoefficient i *
          Real.cos (((2 * (evenMode i + 1) : ℕ) : ℝ) * theta)))
      volume 0 Real.pi :=
    (intervalIntegrable_platformPoissonKernel hrho0 hrho1).mul_continuousOn
      (continuous_const.mul
        (Real.continuous_cos.comp
          (continuous_const.mul continuous_id))).continuousOn
  have hOddTerm (i : beta) : IntervalIntegrable
      (fun theta : ℝ ↦ platformPoissonKernel rho theta *
        (2 * oddCoefficient i *
          Real.cos (((2 * oddMode i + 1 : ℕ) : ℝ) * theta)))
      volume 0 Real.pi :=
    (intervalIntegrable_platformPoissonKernel hrho0 hrho1).mul_continuousOn
      (continuous_const.mul
        (Real.continuous_cos.comp
          (continuous_const.mul continuous_id))).continuousOn
  have hEvenSum : IntervalIntegrable evenIntegrand volume 0 Real.pi := by
    dsimp [evenIntegrand]
    exact IntervalIntegrable.sum Finset.univ (fun i _hi ↦ hEvenTerm i)
  have hOddSum : IntervalIntegrable oddIntegrand volume 0 Real.pi := by
    dsimp [oddIntegrand]
    exact IntervalIntegrable.sum Finset.univ (fun i _hi ↦ hOddTerm i)
  have hEvenIntegral :
      (∫ theta in 0..Real.pi, evenIntegrand theta) =
        ∑ i, ∫ theta in 0..Real.pi,
          platformPoissonKernel rho theta *
            (2 * evenCoefficient i *
              Real.cos (((2 * (evenMode i + 1) : ℕ) : ℝ) * theta)) := by
    dsimp [evenIntegrand]
    simpa only [Finset.sum_apply] using!
      intervalIntegral.integral_finsetSum (s := Finset.univ)
        (fun i _hi ↦ hEvenTerm i)
  have hOddIntegral :
      (∫ theta in 0..Real.pi, oddIntegrand theta) =
        ∑ i, ∫ theta in 0..Real.pi,
          platformPoissonKernel rho theta *
            (2 * oddCoefficient i *
              Real.cos (((2 * oddMode i + 1 : ℕ) : ℝ) * theta)) := by
    dsimp [oddIntegrand]
    simpa only [Finset.sum_apply] using!
      intervalIntegral.integral_finsetSum (s := Finset.univ)
        (fun i _hi ↦ hOddTerm i)
  have hpoint :
      (fun theta : ℝ ↦ platformPoissonKernel rho theta *
        finiteEndpointCosinePolynomial f0 evenMode oddMode
          evenCoefficient oddCoefficient theta) =
      fun theta ↦
        platformPoissonKernel rho theta * f0 +
          evenIntegrand theta + oddIntegrand theta := by
    funext theta
    unfold finiteEndpointCosinePolynomial evenIntegrand oddIntegrand
    simp only [Finset.sum_apply]
    have heven :
        platformPoissonKernel rho theta *
            (2 * ∑ i, evenCoefficient i *
              Real.cos (((2 * (evenMode i + 1) : ℕ) : ℝ) * theta)) =
          ∑ i, platformPoissonKernel rho theta *
            (2 * evenCoefficient i *
              Real.cos (((2 * (evenMode i + 1) : ℕ) : ℝ) * theta)) := by
      rw [← mul_assoc, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _hi
      ring
    have hodd :
        platformPoissonKernel rho theta *
            (2 * ∑ i, oddCoefficient i *
              Real.cos (((2 * oddMode i + 1 : ℕ) : ℝ) * theta)) =
          ∑ i, platformPoissonKernel rho theta *
            (2 * oddCoefficient i *
              Real.cos (((2 * oddMode i + 1 : ℕ) : ℝ) * theta)) := by
      rw [← mul_assoc, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _hi
      ring
    rw [mul_add, mul_add, heven, hodd]
  have hmass := integral_platformPoissonKernel hrho0 hrho1
  have hConstantNorm : (1 / Real.pi) *
      (∫ theta in 0..Real.pi,
        platformPoissonKernel rho theta * f0) = f0 := by
    rw [show (fun theta : ℝ ↦ platformPoissonKernel rho theta * f0) =
        fun theta ↦ f0 * platformPoissonKernel rho theta by
        funext theta
        ring,
      intervalIntegral.integral_const_mul, hmass]
    field_simp [Real.pi_ne_zero]
  have hEvenNorm : (1 / Real.pi) *
      (∫ theta in 0..Real.pi, evenIntegrand theta) =
        ∑ i, 2 * evenCoefficient i *
          rho ^ (2 * (evenMode i + 1)) := by
    rw [hEvenIntegral, Finset.mul_sum]
    simp_rw [one_div_pi_mul_integral_poisson_cosineTerm
      hrho0 hrho1]
  have hOddNorm : (1 / Real.pi) *
      (∫ theta in 0..Real.pi, oddIntegrand theta) =
        ∑ i, 2 * oddCoefficient i *
          rho ^ (2 * oddMode i + 1) := by
    rw [hOddIntegral, Finset.mul_sum]
    simp_rw [one_div_pi_mul_integral_poisson_cosineTerm
      hrho0 hrho1]
  calc
    (1 / Real.pi) *
          (∫ theta in 0..Real.pi,
            platformPoissonKernel rho theta *
              finiteEndpointCosinePolynomial f0 evenMode oddMode
                evenCoefficient oddCoefficient theta) =
        (1 / Real.pi) *
          (∫ theta in 0..Real.pi,
            platformPoissonKernel rho theta * f0 +
              evenIntegrand theta + oddIntegrand theta) := by rw [hpoint]
    _ = (1 / Real.pi) *
          ((∫ theta in 0..Real.pi,
              platformPoissonKernel rho theta * f0) +
            (∫ theta in 0..Real.pi, evenIntegrand theta) +
            ∫ theta in 0..Real.pi, oddIntegrand theta) := by
      rw [intervalIntegral.integral_add (hConstant.add hEvenSum) hOddSum,
        intervalIntegral.integral_add hConstant hEvenSum]
    _ = f0 +
          (∑ i, 2 * evenCoefficient i *
            rho ^ (2 * (evenMode i + 1))) +
          ∑ i, 2 * oddCoefficient i *
            rho ^ (2 * oddMode i + 1) := by
      rw [show (1 / Real.pi) *
          ((∫ theta in 0..Real.pi,
              platformPoissonKernel rho theta * f0) +
            (∫ theta in 0..Real.pi, evenIntegrand theta) +
            ∫ theta in 0..Real.pi, oddIntegrand theta) =
          (1 / Real.pi) *
              (∫ theta in 0..Real.pi,
                platformPoissonKernel rho theta * f0) +
            (1 / Real.pi) *
              (∫ theta in 0..Real.pi, evenIntegrand theta) +
            (1 / Real.pi) *
              (∫ theta in 0..Real.pi, oddIntegrand theta) by ring,
        hConstantNorm, hEvenNorm, hOddNorm]
    _ = finiteEndpointPoissonValue rho f0 evenMode oddMode
          evenCoefficient oddCoefficient := by
      unfold finiteEndpointPoissonValue
      rw [Finset.mul_sum, Finset.mul_sum]
      simp only [mul_assoc]
def finitePlatformExteriorVariation
    {alpha beta : Type*} [Fintype alpha] [Fintype beta]
    (a xMinus xPlus sigmaMinus sigmaPlus f0 : ℝ)
    (evenMode : alpha → ℕ) (oddMode : beta → ℕ)
    (evenCoefficient : alpha → ℝ) (oddCoefficient : beta → ℝ) : ℝ :=
  -sigmaMinus * (1 / Real.pi) *
      (∫ theta in 0..Real.pi,
        finiteEndpointCosinePolynomial f0 evenMode oddMode
            evenCoefficient oddCoefficient theta /
          (platformAngularDistance a theta - xMinus)) -
    sigmaPlus * (1 / Real.pi) *
      (∫ theta in 0..Real.pi,
        finiteEndpointCosinePolynomial f0 evenMode oddMode
            evenCoefficient oddCoefficient theta /
          (platformAngularDistance a theta - xPlus))
theorem one_div_pi_mul_integral_finiteEndpointCosinePolynomial_div_distance
    {alpha beta : Type*} [Fintype alpha] [Fintype beta]
    {a x : ℝ} (hx : x < a) (ha2 : a < 2)
    (f0 : ℝ) (evenMode : alpha → ℕ) (oddMode : beta → ℕ)
    (evenCoefficient : alpha → ℝ) (oddCoefficient : beta → ℝ) :
    (1 / Real.pi) *
        (∫ theta in 0..Real.pi,
          finiteEndpointCosinePolynomial f0 evenMode oddMode
              evenCoefficient oddCoefficient theta /
            (platformAngularDistance a theta - x)) =
      (1 / platformCrossingScale a x) *
        finiteEndpointPoissonValue (platformRho a x) f0
          evenMode oddMode evenCoefficient oddCoefficient := by
  have hK : 0 < platformCrossingScale a x :=
    platformCrossingScale_pos hx ha2
  have hIntegral :
      (∫ theta in 0..Real.pi,
        finiteEndpointCosinePolynomial f0 evenMode oddMode
            evenCoefficient oddCoefficient theta /
          (platformAngularDistance a theta - x)) =
        ∫ theta in 0..Real.pi,
          (1 / platformCrossingScale a x) *
            (platformPoissonKernel (platformRho a x) theta *
              finiteEndpointCosinePolynomial f0 evenMode oddMode
                evenCoefficient oddCoefficient theta) := by
    apply intervalIntegral.integral_congr
    intro theta htheta
    rw [uIcc_of_le Real.pi_pos.le] at htheta
    have hd : 0 < platformAngularDistance a theta - x := by
      have hdmem := platformAngularDistance_mem_Icc ha2.le htheta
      exact sub_pos.mpr (hx.trans_le hdmem.1)
    have hpoisson := platformCrossingScale_div_distance_eq_poisson
      hx ha2 htheta
    change finiteEndpointCosinePolynomial f0 evenMode oddMode
          evenCoefficient oddCoefficient theta /
        (platformAngularDistance a theta - x) =
      (1 / platformCrossingScale a x) *
        (platformPoissonKernel (platformRho a x) theta *
          finiteEndpointCosinePolynomial f0 evenMode oddMode
            evenCoefficient oddCoefficient theta)
    rw [← hpoisson]
    field_simp [hK.ne', hd.ne']
  rw [hIntegral, intervalIntegral.integral_const_mul]
  have hrho := platformRho_mem_Ioo hx ha2
  have hPoisson :=
    one_div_pi_mul_integral_platformPoisson_finiteEndpointCosinePolynomial
      hrho.1.le hrho.2 f0 evenMode oddMode
        evenCoefficient oddCoefficient
  calc
    (1 / Real.pi) *
          ((1 / platformCrossingScale a x) *
            (∫ theta in 0..Real.pi,
              platformPoissonKernel (platformRho a x) theta *
                finiteEndpointCosinePolynomial f0 evenMode oddMode
                  evenCoefficient oddCoefficient theta)) =
        (1 / platformCrossingScale a x) *
          ((1 / Real.pi) *
            (∫ theta in 0..Real.pi,
              platformPoissonKernel (platformRho a x) theta *
                finiteEndpointCosinePolynomial f0 evenMode oddMode
                  evenCoefficient oddCoefficient theta)) := by ring
    _ = _ := by rw [hPoisson]
theorem endpointExteriorCosCoefficient_eq_crossingScales
    {a xMinus xPlus sigmaMinus sigmaPlus : ℝ}
    (hxMinus : xMinus < a) (hxPlus : xPlus < a) (ha2 : a < 2)
    (n : ℕ) :
    endpointExteriorCosCoefficient (platformRadius a)
        sigmaMinus sigmaPlus (platformRho a xMinus)
          (platformRho a xPlus) n =
      -2 *
        (sigmaMinus / platformCrossingScale a xMinus *
            platformRho a xMinus ^ n +
          sigmaPlus / platformCrossingScale a xPlus *
            platformRho a xPlus ^ n) := by
  have hminus := endpointGamma_crossingTerm
    (sigma := sigmaMinus) hxMinus ha2
  have hplus := endpointGamma_crossingTerm
    (sigma := sigmaPlus) hxPlus ha2
  unfold endpointExteriorCosCoefficient
  rw [← hminus, ← hplus, pow_succ]
  ring
private theorem sum_crossing_split
    {gamma : Type*} [Fintype gamma]
    (aMinus aPlus : ℝ) (coefficient : gamma → ℝ)
    (powerMinus powerPlus : gamma → ℝ) :
    (∑ i, coefficient i *
        (-2 * (aMinus * powerMinus i + aPlus * powerPlus i))) =
      -2 * aMinus * ∑ i, coefficient i * powerMinus i +
        -2 * aPlus * ∑ i, coefficient i * powerPlus i := by
  classical
  calc
    (∑ i, coefficient i *
        (-2 * (aMinus * powerMinus i + aPlus * powerPlus i))) =
      ∑ i, ((-2 * aMinus) * (coefficient i * powerMinus i) +
        (-2 * aPlus) * (coefficient i * powerPlus i)) := by
          apply Finset.sum_congr rfl
          intro i _hi
          ring
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
theorem finitePlatformExteriorVariation_eq_finiteEndpointExteriorVariation
    {alpha beta : Type*} [Fintype alpha] [Fintype beta]
    {a xMinus xPlus sigmaMinus sigmaPlus : ℝ}
    (hxMinus : xMinus < a) (hxPlus : xPlus < a) (ha2 : a < 2)
    (f0 : ℝ) (evenMode : alpha → ℕ) (oddMode : beta → ℕ)
    (evenCoefficient : alpha → ℝ) (oddCoefficient : beta → ℝ) :
    finitePlatformExteriorVariation a xMinus xPlus
        sigmaMinus sigmaPlus f0 evenMode oddMode
          evenCoefficient oddCoefficient =
      finiteEndpointExteriorVariation (platformRadius a)
        sigmaMinus sigmaPlus (platformRho a xMinus)
          (platformRho a xPlus) f0 evenMode oddMode
            evenCoefficient oddCoefficient := by
  classical
  have hrewrite : finitePlatformExteriorVariation a xMinus xPlus
      sigmaMinus sigmaPlus f0 evenMode oddMode
        evenCoefficient oddCoefficient =
      -sigmaMinus * ((1 / Real.pi) *
          (∫ theta in 0..Real.pi,
            finiteEndpointCosinePolynomial f0 evenMode oddMode
                evenCoefficient oddCoefficient theta /
              (platformAngularDistance a theta - xMinus))) -
        sigmaPlus * ((1 / Real.pi) *
          (∫ theta in 0..Real.pi,
            finiteEndpointCosinePolynomial f0 evenMode oddMode
                evenCoefficient oddCoefficient theta /
              (platformAngularDistance a theta - xPlus))) := by
    unfold finitePlatformExteriorVariation
    ring
  rw [hrewrite,
    one_div_pi_mul_integral_finiteEndpointCosinePolynomial_div_distance
      hxMinus ha2,
    one_div_pi_mul_integral_finiteEndpointCosinePolynomial_div_distance
      hxPlus ha2]
  have hGamma := endpointAdjointGamma_eq_crossingScales
    (sigmaMinus := sigmaMinus) (sigmaPlus := sigmaPlus)
      hxMinus hxPlus ha2
  have hEven := sum_crossing_split
    (sigmaMinus / platformCrossingScale a xMinus)
    (sigmaPlus / platformCrossingScale a xPlus)
    evenCoefficient
    (fun i ↦ platformRho a xMinus ^ (2 * (evenMode i + 1)))
    (fun i ↦ platformRho a xPlus ^ (2 * (evenMode i + 1)))
  have hOdd := sum_crossing_split
    (sigmaMinus / platformCrossingScale a xMinus)
    (sigmaPlus / platformCrossingScale a xPlus)
    oddCoefficient
    (fun i ↦ platformRho a xMinus ^ (2 * oddMode i + 1))
    (fun i ↦ platformRho a xPlus ^ (2 * oddMode i + 1))
  unfold finiteEndpointExteriorVariation finiteEndpointPoissonValue
  rw [hGamma]
  simp_rw [endpointExteriorCosCoefficient_eq_crossingScales
    hxMinus hxPlus ha2]
  rw [hEven, hOdd]
  ring
theorem finitePlatformExteriorVariation_sub_adjointPairing
    {alpha beta : Type*} [Fintype alpha] [Fintype beta]
    {a xMinus xPlus sigmaMinus sigmaPlus : ℝ}
    (hxMinus : xMinus < a) (hxPlus : xPlus < a) (ha2 : a < 2)
    (f0 : ℝ) (evenMode : alpha → ℕ) (oddMode : beta → ℕ)
    (evenCoefficient : alpha → ℝ) (oddCoefficient : beta → ℝ) :
    finitePlatformExteriorVariation a xMinus xPlus
        sigmaMinus sigmaPlus f0 evenMode oddMode
          evenCoefficient oddCoefficient -
      (1 / Real.pi) *
        (∫ theta in 0..Real.pi,
          endpointAdjointAngularDensity sigmaMinus sigmaPlus
              (platformRho a xMinus) (platformRho a xPlus) theta *
            finiteEndpointHilbertTransform (platformRadius a)
              evenMode oddMode evenCoefficient oddCoefficient theta) =
      -endpointAdjointGamma (platformRadius a) sigmaMinus sigmaPlus
          (platformRho a xMinus) (platformRho a xPlus) *
        finiteEndpointCosinePolynomial f0 evenMode oddMode
          evenCoefficient oddCoefficient Real.pi := by
  rw [finitePlatformExteriorVariation_eq_finiteEndpointExteriorVariation
    hxMinus hxPlus ha2]
  have hrhoMinus := platformRho_mem_Ioo hxMinus ha2
  have hrhoPlus := platformRho_mem_Ioo hxPlus ha2
  apply finiteEndpointExteriorVariation_sub_adjointPairing
  · exact (platformRadius_pos ha2).ne'
  · have hsquare : platformRho a xMinus ^ 2 < (1 : ℝ) ^ 2 :=
      (sq_lt_sq₀ hrhoMinus.1.le (by norm_num)).2 hrhoMinus.2
    exact (sub_pos.mpr (by simpa using! hsquare)).ne'
  · have hsquare : platformRho a xPlus ^ 2 < (1 : ℝ) ^ 2 :=
      (sq_lt_sq₀ hrhoPlus.1.le (by norm_num)).2 hrhoPlus.2
    exact (sub_pos.mpr (by simpa using! hsquare)).ne'
  · exact hrhoMinus.1.le
  · exact hrhoMinus.2
  · exact hrhoPlus.1.le
  · exact hrhoPlus.2
theorem endpointAdjointAngularDensity_platformRho_eq
    {a xMinus xPlus sigmaMinus sigmaPlus theta : ℝ}
    (hxMinus : xMinus < a) (hxPlus : xPlus < a) (ha2 : a < 2)
    (htheta : theta ∈ Icc 0 Real.pi) :
    endpointAdjointAngularDensity sigmaMinus sigmaPlus
        (platformRho a xMinus) (platformRho a xPlus) theta =
      platformAngularAdjointDensity
        a xMinus xPlus sigmaMinus sigmaPlus theta := by
  have hrhoMinus := platformRho_mem_Ioo hxMinus ha2
  have hrhoPlus := platformRho_mem_Ioo hxPlus ha2
  rw [platformAngularAdjointDensity_eq_poisson
    hxMinus hxPlus ha2 htheta]
  unfold endpointAdjointAngularDensity endpointAdjointD
  rw [endpointPoissonZero_eq_kernel_zero
      (ne_of_lt hrhoMinus.2) (by linarith [hrhoMinus.1]),
    endpointPoissonZero_eq_kernel_zero
      (ne_of_lt hrhoPlus.2) (by linarith [hrhoPlus.1])]
  ring
theorem finitePlatformExteriorVariation_sub_platformAdjointPairing
    {alpha beta : Type*} [Fintype alpha] [Fintype beta]
    {a xMinus xPlus sigmaMinus sigmaPlus : ℝ}
    (hxMinus : xMinus < a) (hxPlus : xPlus < a) (ha2 : a < 2)
    (f0 : ℝ) (evenMode : alpha → ℕ) (oddMode : beta → ℕ)
    (evenCoefficient : alpha → ℝ) (oddCoefficient : beta → ℝ) :
    finitePlatformExteriorVariation a xMinus xPlus
        sigmaMinus sigmaPlus f0 evenMode oddMode
          evenCoefficient oddCoefficient -
      (1 / Real.pi) *
        (∫ theta in 0..Real.pi,
          platformAngularAdjointDensity
              a xMinus xPlus sigmaMinus sigmaPlus theta *
            finiteEndpointHilbertTransform (platformRadius a)
              evenMode oddMode evenCoefficient oddCoefficient theta) =
      -endpointAdjointGamma (platformRadius a) sigmaMinus sigmaPlus
          (platformRho a xMinus) (platformRho a xPlus) *
        finiteEndpointCosinePolynomial f0 evenMode oddMode
          evenCoefficient oddCoefficient Real.pi := by
  have hIntegral :
      (∫ theta in 0..Real.pi,
        platformAngularAdjointDensity
            a xMinus xPlus sigmaMinus sigmaPlus theta *
          finiteEndpointHilbertTransform (platformRadius a)
            evenMode oddMode evenCoefficient oddCoefficient theta) =
        ∫ theta in 0..Real.pi,
          endpointAdjointAngularDensity sigmaMinus sigmaPlus
              (platformRho a xMinus) (platformRho a xPlus) theta *
            finiteEndpointHilbertTransform (platformRadius a)
              evenMode oddMode evenCoefficient oddCoefficient theta := by
    apply intervalIntegral.integral_congr
    intro theta htheta
    rw [uIcc_of_le Real.pi_pos.le] at htheta
    change platformAngularAdjointDensity
          a xMinus xPlus sigmaMinus sigmaPlus theta *
        finiteEndpointHilbertTransform (platformRadius a)
          evenMode oddMode evenCoefficient oddCoefficient theta =
      endpointAdjointAngularDensity sigmaMinus sigmaPlus
          (platformRho a xMinus) (platformRho a xPlus) theta *
        finiteEndpointHilbertTransform (platformRadius a)
          evenMode oddMode evenCoefficient oddCoefficient theta
    rw [endpointAdjointAngularDensity_platformRho_eq
      hxMinus hxPlus ha2 htheta]
  rw [hIntegral]
  exact finitePlatformExteriorVariation_sub_adjointPairing
    hxMinus hxPlus ha2 f0 evenMode oddMode
      evenCoefficient oddCoefficient
end
end Erdos1038
end
section
open MeasureTheory
open scoped BigOperators
namespace Erdos1038
noncomputable section
def platformAbelEvenCoefficient
    (coefficient : ℕ → ℝ) (lambda : ℝ) {N : ℕ} (m : Fin N) : ℝ :=
  lambda ^ (2 * (m.1 + 1)) * coefficient (2 * (m.1 + 1))
def platformAbelOddCoefficient
    (coefficient : ℕ → ℝ) (lambda : ℝ) {N : ℕ} (m : Fin N) : ℝ :=
  lambda ^ (2 * m.1 + 1) * coefficient (2 * m.1 + 1)
def platformAbelFiniteCosinePolynomial
    (f0 : ℝ) (coefficient : ℕ → ℝ) (lambda : ℝ) (N : ℕ)
    (theta : ℝ) : ℝ :=
  finiteEndpointCosinePolynomial f0
    (fun m : Fin N ↦ m.1) (fun m : Fin N ↦ m.1)
    (platformAbelEvenCoefficient coefficient lambda)
    (platformAbelOddCoefficient coefficient lambda) theta
def platformAbelFiniteHilbertTransform
    (r : ℝ) (coefficient : ℕ → ℝ) (lambda : ℝ) (N : ℕ)
    (theta : ℝ) : ℝ :=
  finiteEndpointHilbertTransform r
    (fun m : Fin N ↦ m.1) (fun m : Fin N ↦ m.1)
    (platformAbelEvenCoefficient coefficient lambda)
    (platformAbelOddCoefficient coefficient lambda) theta
def platformAbelFiniteExteriorVariation
    (a xMinus xPlus sigmaMinus sigmaPlus f0 : ℝ)
    (coefficient : ℕ → ℝ) (lambda : ℝ) (N : ℕ) : ℝ :=
  finitePlatformExteriorVariation a xMinus xPlus
    sigmaMinus sigmaPlus f0
    (fun m : Fin N ↦ m.1) (fun m : Fin N ↦ m.1)
    (platformAbelEvenCoefficient coefficient lambda)
    (platformAbelOddCoefficient coefficient lambda)
theorem platformAbelFiniteCosinePolynomial_at_pi
    (f0 : ℝ) (coefficient : ℕ → ℝ) (lambda : ℝ) (N : ℕ) :
    platformAbelFiniteCosinePolynomial
        f0 coefficient lambda N Real.pi =
      f0 +
        2 * ∑ m : Fin N,
          lambda ^ (2 * (m.1 + 1)) *
            coefficient (2 * (m.1 + 1)) -
        2 * ∑ m : Fin N,
          lambda ^ (2 * m.1 + 1) *
            coefficient (2 * m.1 + 1) := by
  unfold platformAbelFiniteCosinePolynomial
  rw [finiteEndpointCosinePolynomial_at_pi]
  rfl
theorem platformAbelFiniteExteriorVariation_sub_adjointPairing
    {a xMinus xPlus sigmaMinus sigmaPlus : ℝ}
    (hxMinus : xMinus < a) (hxPlus : xPlus < a) (ha2 : a < 2)
    (f0 : ℝ) (coefficient : ℕ → ℝ) (lambda : ℝ) (N : ℕ) :
    platformAbelFiniteExteriorVariation a xMinus xPlus
        sigmaMinus sigmaPlus f0 coefficient lambda N -
      (1 / Real.pi) *
        (∫ theta in 0..Real.pi,
          platformAngularAdjointDensity
              a xMinus xPlus sigmaMinus sigmaPlus theta *
            platformAbelFiniteHilbertTransform
              (platformRadius a) coefficient lambda N theta) =
      -endpointAdjointGamma (platformRadius a) sigmaMinus sigmaPlus
          (platformRho a xMinus) (platformRho a xPlus) *
        platformAbelFiniteCosinePolynomial
          f0 coefficient lambda N Real.pi := by
  unfold platformAbelFiniteExteriorVariation
    platformAbelFiniteHilbertTransform
    platformAbelFiniteCosinePolynomial
  exact finitePlatformExteriorVariation_sub_platformAdjointPairing
    hxMinus hxPlus ha2 f0
      (fun m : Fin N ↦ m.1) (fun m : Fin N ↦ m.1)
      (platformAbelEvenCoefficient coefficient lambda)
      (platformAbelOddCoefficient coefficient lambda)
end
end Erdos1038
end
