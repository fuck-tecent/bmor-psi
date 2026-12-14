import Mathlib

open MeasureTheory Set

private lemma trimAverage (K g : ℝ → ℝ) (c d Δ θ N C M : ℝ)
    (hg : Continuous g) (hb : ∀ x, ‖g x‖ ≤ M)
    (hk : Integrable K) (hk0 : ∀ x, 0 ≤ K x) (hk1 : (∫ x, K x) = 1)
    (ht : (∫ x in {x : ℝ | Δ < |x|}, K x) ≤ θ) (hc : 0 ≤ C)
    (hn : ∀ z, |z| ≤ Δ → (∫ y in Icc c d, g (z + y)) ≤ N)
    (hf : ∀ z, (∫ y in Icc c d, g (z + y)) ≤ N + C) :
    (∫ y in Icc c d, ∫ x : ℝ, K (x - y) * g x) ≤ N + θ * C := by
  let T := {z : ℝ | Δ < |z|}
  have hm : MeasurableSet T := measurableSet_lt measurable_const (measurable_abs : Measurable (abs : ℝ → ℝ))
  have hs (y : ℝ) : (∫ x : ℝ, K (x - y) * g x) = ∫ z : ℝ, K z * g (z + y) := by
    rw [← integral_add_right_eq_self (fun x => K (x - y) * g x) y]
    simp only [add_sub_cancel_right]
  have hi : Integrable (Function.uncurry (fun y z : ℝ => K z * g (z + y)))
      ((volume.restrict (Icc c d)).prod volume) := by
    exact (hk.comp_snd (volume.restrict (Icc c d))).mul_bdd
      (g := fun p : ℝ × ℝ => g (p.2 + p.1)) (c := M)
      (hg.comp (continuous_snd.add continuous_fst)).aestronglyMeasurable
      (ae_of_all _ fun p => hb (p.2 + p.1))
  simp_rw [hs]
  rw [integral_integral_swap hi]
  calc
    _ ≤ ∫ z : ℝ, K z * N + T.indicator K z * C := by
      refine integral_mono hi.integral_prod_right
        ((hk.mul_const N).add ((hk.indicator hm).mul_const C)) ?_
      intro z
      change (∫ y in Icc c d, K z * g (z + y)) ≤ K z * N + T.indicator K z * C
      rw [integral_const_mul]
      by_cases hz : z ∈ T
      · rw [indicator_of_mem hz, ← mul_add]
        exact mul_le_mul_of_nonneg_left (hf z) (hk0 z)
      · rw [indicator_of_notMem hz, zero_mul, add_zero]
        exact mul_le_mul_of_nonneg_left (hn z (le_of_not_gt hz)) (hk0 z)
    _ ≤ N + θ * C := by
      rw [integral_add (hk.mul_const N) ((hk.indicator hm).mul_const C),
        integral_mul_const, integral_mul_const, integral_indicator hm, hk1, one_mul]
      exact add_le_add_right (mul_le_mul_of_nonneg_right ht hc) _

private lemma trimTangent (u v r : ℝ) (hp : 0 < u + v) :
    Real.log (u + v) ≤ (r - 1) / 2 + (u ^ 2 + v ^ 2) / Real.exp r := by
  have he := Real.exp_pos r
  have h := Real.log_le_sub_one_of_pos (div_pos (pow_pos hp 2) he)
  rw [Real.log_div (pow_pos hp 2).ne' he.ne', Real.log_pow, Real.log_exp] at h
  norm_num at h
  have hq : (u + v) ^ 2 / Real.exp r ≤ 2 * ((u ^ 2 + v ^ 2) / Real.exp r) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (u - v)]) he.le
  linarith

private lemma trimShift (f : ℝ → ℝ) (c d z : ℝ) (hcd : c ≤ d) :
    (∫ y in Icc c d, f (z + y)) = ∫ x in Icc (z + c) (z + d), f x := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hcd,
    intervalIntegral.integral_comp_add_left f z, intervalIntegral.integral_of_le
      (show z + c ≤ z + d by linarith), integral_Icc_eq_integral_Ioc]

theorem Conjectures.Goldbach.FixedEvenTrimmedKernelLogSquareLowerBound : (by
  classical
  exact ∀ (K F : ℝ → ℝ) (a b c d Δ A H θ η : ℝ),
    Continuous K → Continuous F → 0 ≤ Δ → a+Δ ≤ c → c < d → d+Δ ≤ b →
    0 ≤ A → 0 ≤ H → 0 ≤ θ → θ < 1 → 0 < η →
    (∀ x, 0 ≤ K x ∧ 0 ≤ F x ∧ F x+η ≤ Real.exp H) →
    MeasureTheory.Integrable K → (∫ x : ℝ, K x) = 1 →
    (∫ x in {x : ℝ | Δ < |x|}, K x) ≤ θ →
    -(A*(d-c)) ≤
      (∫ y in Set.Icc c d, ∫ x : ℝ, K (x-y) * Real.log (F x+η)) →
    (1-θ)*(d-c)/2*Real.exp (-2*(A+H*θ)/(1-θ))-(b-a)*η^2 ≤
      (∫ x in Set.Icc a b, (F x)^2)) := by
  classical
  intro K F a b c d Δ A H θ η _hK hF hΔ hac hcd hdb hA hH hθ hθ1 hη hbound hk hk1 ht hl
  let r := -2 * (A + H * θ) / (1 - θ)
  let L := (r - 1) / 2
  let g := fun x => Real.log (F x + η)
  let p := fun x => (F x) ^ 2 + η ^ 2
  let P := ∫ x in Icc a b, p x
  have hw : 0 < 1 - θ := sub_pos.mpr hθ1
  have hr : r ≤ 0 := div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)) hw.le
  have hL : L ≤ H := by unfold L; linarith
  have he := Real.exp_pos r
  have hp (x : ℝ) : 0 < F x + η := add_pos_of_nonneg_of_pos (hbound x).2.1 hη
  have hg : Continuous g := (hF.add continuous_const).log fun x => (hp x).ne'
  have hgu (x : ℝ) : g x ≤ H := by
    exact (Real.log_le_log (hp x) (hbound x).2.2).trans_eq (Real.log_exp H)
  have hgb (x : ℝ) : ‖g x‖ ≤ |Real.log η| + H := by
    have hlower : Real.log η ≤ g x :=
      Real.log_le_log hη (le_add_of_nonneg_left (hbound x).2.1)
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · linarith [neg_le_abs (Real.log η)]
    · linarith [hgu x, abs_nonneg (Real.log η)]
  have hpc : Continuous p := (hF.pow 2).add continuous_const
  have hp0 (x : ℝ) : 0 ≤ p x := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hP : 0 ≤ P := integral_nonneg hp0
  have hnear (z : ℝ) (hz : |z| ≤ Δ) :
      (∫ y in Icc c d, g (z + y)) ≤ (d - c) * L + P / Real.exp r := by
    rw [trimShift g c d z hcd.le]
    obtain ⟨hzl, hzu⟩ := abs_le.mp hz
    have hs : Icc (z + c) (z + d) ⊆ Icc a b :=
      Icc_subset_Icc (by linarith) (by linarith)
    have hsub : (∫ x in Icc (z + c) (z + d), p x) ≤ P :=
      setIntegral_mono_set hpc.integrableOn_Icc (ae_of_all _ hp0) (ae_of_all _ fun _ hx => hs hx)
    have hi : IntegrableOn (fun x => p x / Real.exp r) (Icc (z + c) (z + d)) :=
      (hpc.div_const _).integrableOn_Icc
    have hiL : IntegrableOn (fun _ : ℝ => L) (Icc (z + c) (z + d)) :=
      continuous_const.integrableOn_Icc
    calc
      _ ≤ ∫ x in Icc (z + c) (z + d), L + p x / Real.exp r := by
        exact setIntegral_mono_on hg.integrableOn_Icc (hiL.add hi) measurableSet_Icc
          fun x _ => trimTangent (F x) η r (hp x)
      _ ≤ _ := by
        rw [integral_add hiL hi, setIntegral_const, Real.volume_real_Icc_of_le
          (show z + c ≤ z + d by linarith), smul_eq_mul, add_sub_add_left_eq_sub,
          integral_div]
        exact add_le_add_right (div_le_div_of_nonneg_right hsub he.le) _
  have hfar (z : ℝ) :
      (∫ y in Icc c d, g (z + y)) ≤
        (d - c) * L + P / Real.exp r + (d - c) * (H - L) := by
    calc
      _ ≤ ∫ _y in Icc c d, H := by
        exact setIntegral_mono_on (hg.comp (continuous_const.add continuous_id)).integrableOn_Icc
          continuous_const.integrableOn_Icc measurableSet_Icc fun y _ => hgu (z + y)
      _ ≤ _ := by
        rw [setIntegral_const, Real.volume_real_Icc_of_le hcd.le, smul_eq_mul]
        linarith only [div_nonneg hP he.le]
  have hmain := hl.trans (trimAverage K g c d Δ θ _ _ _ hg hgb hk
    (fun x => (hbound x).1) hk1 ht (mul_nonneg (sub_nonneg.mpr hcd.le)
      (sub_nonneg.mpr hL)) hnear hfar)
  have hrw : r * (1 - θ) = -2 * (A + H * θ) := div_mul_cancel₀ _ hw.ne'
  have hres : (1 - θ) * (d - c) / 2 ≤ P / Real.exp r := by
    unfold L at hmain
    linarith only [hmain, congrArg (fun t : ℝ => t * (d - c)) hrw]
  have hfinal := (le_div_iff₀ he).mp hres
  have hab : a ≤ b := by linarith
  have hPval : P = (∫ x in Icc a b, (F x) ^ 2) + (b - a) * η ^ 2 := by
    unfold P p
    have hiF : IntegrableOn (fun x => (F x) ^ 2) (Icc a b) := (hF.pow 2).integrableOn_Icc
    have hiη : IntegrableOn (fun _ : ℝ => η ^ 2) (Icc a b) := continuous_const.integrableOn_Icc
    rw [integral_add hiF hiη,
      setIntegral_const, Real.volume_real_Icc_of_le hab, smul_eq_mul]
  rw [hPval] at hfinal
  exact sub_le_iff_le_add.mpr hfinal
