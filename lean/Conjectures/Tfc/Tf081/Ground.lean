import Conjectures.Tfc.Tf081.GroundDefs

/- Adapted from Tf082SmoothTests.GroundProfile, with alpha = k * e^2. -/
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TF082Q
noncomputable section
namespace TF081

theorem params_ok {k e t : ℝ} (hk : 1/2 ≤ k) (hk' : k ≤ 2) (he : 0 < e) (he' : e < 1/2) (ht : 0 < t) :
    (params k e t).IsAdmissible := by
  have hd : 0 < 2-e := by linarith
  have hp : 0 < 2/(2-e) := by positivity
  simp only [Parameters.IsAdmissible,Nat.cast_ofNat]
  have hk0 : 0 < k := by linarith
  have hα := mul_pos hk0 (pow_pos he 2)
  have hα' : k*e^2 < e := by
    have hi : k*e < 1 := by nlinarith
    nlinarith [mul_lt_mul_of_pos_right hi he]
  refine ⟨by decide,hα,by linarith,?_,?_⟩
  · rw [div_lt_div_iff₀ (by norm_num : (0:ℝ)<3) hd]
    nlinarith [mul_pos hα he]
  · apply lt_trans (b := 2/(2-e)*2)
    · rw [div_lt_iff₀ (by positivity)]
      nlinarith [mul_pos hp hα]
    · exact mul_lt_mul_of_pos_left (lt_add_of_pos_right _ (mul_pos ht he)) hp

theorem ground {k e t : ℝ} (hk : 1/2 ≤ k) (hk' : k ≤ 2) (he : 0 < e) (he' : e < 1/2) (ht : 0 < t)
    {u : X → ℝ} (hu : tuple k e t u) : IsGroundState (params k e t) u :=
  ground_from_target (params_ok hk hk' he he' ht) hu

theorem ground_shift {k e t : ℝ} (hk : 1/2 ≤ k) (hk' : k ≤ 2) (he : 0 < e) (he' : e < 1/2) (ht : 0 < t)
    {u : X → ℝ} (hu : tuple k e t u) (y : X) :
    IsGroundState (params k e t) (fun x : X => u (y+x)) := by
  have h := (isGroundState_translate_iff (params k e t) (-y) u).mpr (ground hk hk' he he' ht hu)
  have hh : TfcTf000.translate (-y) u = fun x : X => u (y+x) := by
    funext x
    simp [TfcTf000.translate,add_comm]
  rwa [hh] at h

theorem exponent_a {k e t : ℝ} (hk : 1/2 ≤ k) (hk' : k ≤ 2) (he : 0 < e) (he' : e < 1/2) (ht : 0 < t) :
    massExponent (params k e t) = ea k e t := by
  have hd : 0 < 2-e := by linarith
  have hdn : 2/(2-e)*(2+t*e)-2 ≠ 0 :=
    (sub_pos.mpr (params_ok hk hk' he he' ht).q_gt_two).ne'
  simp only [massExponent,ea,Nat.cast_ofNat]
  rw [div_eq_iff (mul_ne_zero (by norm_num) hdn)]
  field_simp
  ring

theorem exponent_b {k e t : ℝ} (hk : 1/2 ≤ k) (hk' : k ≤ 2) (he : 0 < e) (he' : e < 1/2) (ht : 0 < t) :
    localExponent (params k e t) = eb k e t := by
  have hd : 0 < 2-e := by linarith
  have hdn : 2/(2-e)*(2+t*e)-2 ≠ 0 :=
    (sub_pos.mpr (params_ok hk hk' he he' ht).q_gt_two).ne'
  simp only [localExponent,eb,Nat.cast_ofNat]
  rw [div_eq_iff (mul_ne_zero (by norm_num) hdn)]
  field_simp
  ring

theorem interact_abs (k e t : ℝ) (u : X → ℝ) :
    interact (k*e^2) (absPow (params k e t).p u) = interaction (params k e t) u := by
  simp only [interact,interaction,potential,rieszKernel,rieszKernelWithOrigin,rieszConstant,
    params,lebesgue,Nat.cast_ofNat]
  apply integral_congr_ae
  filter_upwards with x
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  simp only [sub_eq_zero]

theorem pow_moments {k e t : ℝ} (he' : e < 1/2) (u : X → ℝ) :
    (∫ x, |absPow (params k e t).p u x|^(2-e)) = massL2 u ∧
    (∫ x, |absPow (params k e t).p u x|^(2+t*e)) = localLq (params k e t).q u := by
  have hp : 2/(2-e)*(2-e) = 2 := div_mul_cancel₀ _ (by linarith)
  simp only [absPow,localLq,massL2,lebesgue,
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),← Real.rpow_mul (abs_nonneg _),hp,Real.rpow_two]
  simp

theorem quotient_abs {k e t : ℝ} (hk : 1/2 ≤ k) (hk' : k ≤ 2) (he : 0 < e) (he' : e < 1/2) (ht : 0 < t) (u : X → ℝ) :
    quotient k e t (absPow (params k e t).p u) = TfcTf000.AlphaZero.quotient (params k e t) u := by
  obtain ⟨ha,hb⟩ := pow_moments (k := k) (t := t) he' u
  unfold TF081.quotient TfcTf000.AlphaZero.quotient
  rw [interact_abs,ha,hb,momentProduct,
    exponent_a hk hk' he he' ht,exponent_b hk hk' he he' ht]

theorem q_large {k e t : ℝ} (hk : 1/2 ≤ k) (hk' : k ≤ 2) (he : 0 < e) (he' : e < 1/2) (ht : 0 < t) :
    2 * (params k e t).p ≤ (params k e t).q := by
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_pos ht he).le)
    (params_ok hk hk' he he' ht).p_pos.le

theorem abs_area_pos {k e t : ℝ} (hk : 1/2 ≤ k) (hk' : k ≤ 2) (he : 0 < e) (he' : e < 1/2) (ht : 0 < t)
    {u : X → ℝ} (hu : IsGroundState (params k e t) u) :
    0 < area (absPow (params k e t).p u) := by
  have hLp := density_memLp_two hu.isAdmissible hu.isSolution.1 (q_large hk hk' he he' ht)
  have had : AdmissibleFunction ⟨3,1,1,2⟩ (absPow (params k e t).p u) := by
    refine ⟨hLp,?_⟩
    change MemLp _ (ENNReal.ofReal 2) (lebesgue 3)
    simpa using hLp
  rw [← mass_eq]
  apply had.massL2_pos
  intro hz
  apply hu.isSolution.2.2.1
  filter_upwards [hz] with x hx
  change |u x| ^ (params k e t).p = 0 at hx
  change u x = 0
  by_contra h
  exact (Real.rpow_pos_of_pos (abs_pos.mpr h) _).ne' hx

theorem density_witness {k e t : ℝ} (hk : 1/2 ≤ k) (hk' : k ≤ 2) (he : 0 < e) (he' : e < 1/2) (ht : 0 < t)
    {u : X → ℝ} (hu : tuple k e t u) (y : X) :
    ∃ v : X → ℝ, AdmissibleFunction (params k e t) v ∧ NonzeroAE v ∧
    density (params k e t).p u y = absPow (params k e t).p v ∧
    TfcTf000.AlphaZero.quotient (params k e t) v =
      TfcTf000.AlphaZero.quotient (params k e t) (fun x : X => u (y+x)) := by
  let w := fun x : X => u (y+x)
  let p := (params k e t).p
  let R := Real.sqrt (area (absPow p w))
  let g := fun x : X => absPow p w x / R
  let L := Real.exp (-2*Ent g/3)
  let b := L^((3:ℝ)/2)/R
  let c := b^p⁻¹
  have hw : IsGroundState (params k e t) w := ground_shift hk hk' he he' ht hu y
  have ha := hw.isSolution.1
  have hn := hw.isSolution.2.2.1
  have hp : 0 < p := hw.isAdmissible.p_pos
  have hR : 0 < R := Real.sqrt_pos_of_pos (abs_area_pos hk hk' he he' ht hw)
  have hL : 0 < L := Real.exp_pos _
  have hb : 0 < b := div_pos (Real.rpow_pos_of_pos hL _) hR
  have hc : 0 < c := Real.rpow_pos_of_pos hb _
  refine ⟨P2Mass.amplitude c (dilate L⁻¹ w),
    P2Mass.amplitude_admissible (ha.dilate (inv_pos.mpr hL)) _,
    P2Mass.amplitude_nonzero (hn.dilate (inv_pos.mpr hL)) hc.ne',?_,
    quotient_amplitude_dilate hw.isAdmissible ha hn hc (inv_pos.mpr hL)⟩
  funext x
  change L^((3:ℝ)/2)*(absPow p w (L • x) / R) =
    absPow p (P2Mass.amplitude c (dilate L⁻¹ w)) x
  rw [P2Mass.absPow_amplitude _ _ hc.le,show c^p = b from root_eq hb.le hp]
  unfold b absPow dilate
  rw [inv_inv]
  ring

theorem density_pair {k e t : ℝ} (hk : 1/2 ≤ k) (hk' : k ≤ 2) (he : 0 < e) (he' : e < 1/2) (ht : 0 < t)
    {u : X → ℝ} (hu : tuple k e t u) (y : X) :
    let f := density (2/(2-e)) u y
    Integrable (pairIntegrand (rieszKernel 3 (k*e^2)) f f) ((lebesgue 3).prod (lebesgue 3)) ∧
    interact (k*e^2) f = pairEnergy (rieszKernel 3 (k*e^2)) f f := by
  obtain ⟨v,hv,_,hf,_⟩ := density_witness hk hk' he he' ht hu y
  have hp := params_ok hk hk' he he' ht
  dsimp only
  change density (2/(2-e)) u y = _ at hf
  rw [hf]
  constructor
  · exact (hv.coulomb_integrable hp).congr (.of_forall fun z => by
      simp only [pairIntegrand,mul_assoc])
  · exact (interact_abs k e t v).trans (interaction_eq_pairEnergy hp hv)

theorem test_witness {k e t : ℝ} (hk : 1/2 ≤ k) (hk' : k ≤ 2) (he : 0 < e) (he' : e < 1/2) (ht : 0 < t)
    {f : X → ℝ} (hd : Continuous f) (hc : HasCompactSupport f)
    (hn : ∀ x, 0 ≤ f x) (hA : area f = 1) :
    ∃ w : X → ℝ, AdmissibleFunction (params k e t) w ∧ NonzeroAE w ∧
      f = absPow (params k e t).p w := by
  let p := (params k e t).p
  let w := fun x : X => (f x)^p⁻¹
  have hp : 0 < p := (params_ok hk hk' he he' ht).p_pos
  have hd' : Continuous w := hd.rpow_const fun _ => .inr (inv_pos.mpr hp).le
  have hc' : HasCompactSupport w := by
    apply hc.mono
    intro x hx hx'
    change f x = 0 at hx'
    exact hx (by simp only [w,hx',Real.zero_rpow (inv_pos.mpr hp).ne'])
  have hfw : f = absPow p w := by
    funext x
    unfold absPow w
    rw [abs_of_nonneg (Real.rpow_nonneg (hn x) _),root_eq (hn x) hp]
  refine ⟨w,⟨hd'.memLp_of_hasCompactSupport (μ := volume) hc',hd'.memLp_of_hasCompactSupport (μ := volume) hc'⟩,?_,hfw⟩
  intro hz
  have h0 : area f = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hz] with x hx
    change w x = 0 at hx
    rw [hfw,absPow,hx,abs_zero,Real.zero_rpow hp.ne']
    norm_num
  exact zero_ne_one (h0.symm.trans hA)

theorem density_quotient {k e t : ℝ} (hk : 1/2 ≤ k) (hk' : k ≤ 2) (he : 0 < e) (he' : e < 1/2) (ht : 0 < t)
    {u : X → ℝ} (hu : tuple k e t u) (y : X) :
    quotient k e t (density (2/(2-e)) u y) =
      TfcTf000.AlphaZero.quotient (params k e t) (fun x : X => u (y+x)) := by
  obtain ⟨v,_,_,hf,hq⟩ := density_witness hk hk' he he' ht hu y
  change density (2/(2-e)) u y = _ at hf
  rw [hf,quotient_abs hk hk' he he' ht,hq]

theorem test_le_density {k e t : ℝ} (hk : 1/2 ≤ k) (hk' : k ≤ 2) (he : 0 < e) (he' : e < 1/2) (ht : 0 < t)
    {u : X → ℝ} (hu : tuple k e t u) (y : X)
    {f : X → ℝ} (hd : Continuous f) (hc : HasCompactSupport f)
    (hn : ∀ x, 0 ≤ f x) (hA : area f = 1) :
    quotient k e t f ≤ quotient k e t (density (2/(2-e)) u y) := by
  obtain ⟨w,hw,hw',hfw⟩ := test_witness hk hk' he he' ht hd hc hn hA
  have hg := ground_shift hk hk' he he' ht hu y
  have h := ground_quotient_bound_nonzero hg hw hw'
  rw [hfw,quotient_abs hk hk' he he' ht,density_quotient hk hk' he he' ht hu y]
  exact (div_le_iff₀ (momentProduct_pos hw hg.isAdmissible.q_pos hw')).mpr h

theorem density_positive {k e t : ℝ} (hk : 1/2 ≤ k) (hk' : k ≤ 2) (he : 0 < e) (he' : e < 1/2) (ht : 0 < t)
    {u : X → ℝ} (hu : tuple k e t u) (y : X) :
    0 < quotient k e t (density (2/(2-e)) u y) := by
  have hg := ground_shift hk hk' he he' ht hu y
  rw [density_quotient hk hk' he he' ht hu y]
  exact div_pos (hg.isPohozaevCompetitor.interaction_pos hg.isAdmissible)
    (momentProduct_pos hg.isSolution.1 hg.isAdmissible.q_pos hg.isSolution.2.2.1)

end TF081
