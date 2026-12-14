import Conjectures.Tfc.Route251.Part3Smooth
import Conjectures.Tfc.Route251.Part4Band
import Conjectures.Tfc.Route251.Part4Ground
import Conjectures.Tfc.Route251.Part4PhysicalBand
import Conjectures.Tfc.Route251.Part4Positivity
import Conjectures.Tfc.Route254.Stereo
import Conjectures.Tfc.Route256Part02.Continuity
import Conjectures.Tfc.Tf000.Definitions
import Conjectures.Tfc.Tf000.RestorationConsumer

namespace Tf076GroundEmbed

section PhysicalGapSection
open MeasureTheory Route256Part02Helpers

set_option maxRecDepth 10000 in
theorem moment_gap {X : Type*} [MeasurableSpace X] (μ : Measure X) (v y : X → ℝ)
    (hv : ∀ x, 0 ≤ v x) (hi : Integrable v μ)
    (hi3 : Integrable (fun x => v x * (y x) ^ 3) μ)
    (hi4 : Integrable (fun x => v x * (y x) ^ 4) μ)
    (hm : (∫ x, v x ∂μ) = 1 / 2)
    (hx : (41 / 100 : ℝ) ≤ 5 * ∫ x, v x * (y x) ^ 3 ∂μ) :
    let cap : ℝ := 277719101830822407068413473217364339758390514616179200088 / (2 : ℝ) ^ 192
    250 * Real.pi ^ 2 * (∫ x, v x * (y x) ^ 4 ∂μ) - 250 * Real.pi ^ 2 * cap > Real.pi ^ 2 / 72 := by
  intro cap
  let t : ℝ := 11 / 20
  have hh (x : X) : 4 * t * (v x * y x ^ 3) ≤ 3 * (v x * y x ^ 4) + t ^ 4 * v x := by
    have h := mul_nonneg (mul_nonneg (hv x) (sq_nonneg (y x - t)))
      (add_nonneg (sq_nonneg (y x + t)) (mul_nonneg (by norm_num : 0 ≤ (2 : ℝ)) (sq_nonneg (y x))))
    nlinarith only [h]
  have h := integral_mono (hi3.const_mul (4 * t)) ((hi4.const_mul 3).add (hi.const_mul (t ^ 4))) hh
  simp only [Pi.add_apply] at h
  rw [integral_add (hi4.const_mul 3) (hi.const_mul (t ^ 4))] at h
  simp only [integral_const_mul, hm] at h
  have hcap : cap + 1 / 18000 < (4 * t * (41 / 500) - t ^ 4 / 2) / 3 := by norm_num [cap, t]
  have hr : cap + 1 / 18000 < ∫ x, v x * y x ^ 4 ∂μ := by dsimp [t] at *; linarith
  have hmul := mul_lt_mul_of_pos_left hr (show 0 < 250 * Real.pi ^ 2 by positivity)
  linarith

set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
lemma src_physical (t : ISet) (u : ℝ)
    (hz : |vFun t * (u + (vFun t) ^ 4 * u ^ 5)| ≤ 3)
    (hband : |(1 - vFun t) * (u + (vFun t) ^ 4 * u ^ 5)| ≤ 12 / 25) :
    srcFun t (u + (vFun t) ^ 4 * u ^ 5) = 5 * vFun t * u ^ 3 := by
  have hv : 0 ≤ vFun t := by dsimp [vFun]; linarith [t.property.1]
  have hv1 : vFun t ≤ 1 := by dsimp [vFun]; linarith [t.property.2]
  dsimp only [srcFun]
  let z := vFun t * (u + (vFun t) ^ 4 * u ^ 5)
  let b := if vFun t = 1 then (3 : ℝ) else min 3 ((12 / 25) * vFun t / (1 - vFun t))
  have hzband : |z| ≤ b := by
    dsimp only [b]
    split_ifs with h
    · exact hz
    · refine le_min hz ((le_div_iff₀ (sub_pos.mpr (lt_of_le_of_ne hv1 h))).2 ?_)
      have heq : |z| * (1 - vFun t) = vFun t * |(1 - vFun t) * (u + (vFun t) ^ 4 * u ^ 5)| := by
        dsimp only [z]
        rw [abs_mul, abs_mul, abs_of_nonneg hv, abs_of_nonneg (sub_nonneg.mpr hv1)]
        ring
      rw [heq, mul_comm (12 / 25 : ℝ) (vFun t)]
      exact mul_le_mul_of_nonneg_left hband hv
  have hc : max (-b) (min b z) = z := by
    rw [min_eq_right (abs_le.mp hzband).2, max_eq_right (abs_le.mp hzband).1]
  have hfy : (vFun t * u) + (vFun t * u) ^ 5 = z := by dsimp only [z]; ring
  have hw : wFun (max (-b) (min b z)) = vFun t * u := by
    rw [hc, ← hfy, w_g]
  change (if vFun t = 0 then 0 else
    5 / (vFun t) ^ 2 *
      ((wFun (max (-b) (min b z))) ^ 3 +
        3 * (wFun (max (-b) (min b z))) ^ 2 / (1 + 5 * (wFun (max (-b) (min b z))) ^ 4) *
          (z - max (-b) (min b z)))) = 5 * vFun t * u ^ 3
  rw [hw, hc, sub_self, mul_zero, add_zero]
  split_ifs with h
  · simp [h]
  · field_simp [h]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
lemma v_integral : (∫ t, vFun t ∂mu) = 1 / 2 := by
  have h01 := cf_U 1 0
  have h00 := mu_univ_eq_one
  change (∫ t, UFun 1 t * UFun 0 t ∂mu) = _ at h01
  simp [UFun, Polynomial.Chebyshev.U_one] at h01
  have hv : Continuous (fun t : ISet => t.val) := continuous_subtype_val
  simp only [vFun, div_eq_mul_inv, integral_mul_const]
  rw [integral_add (integrable_mu_of_continuous continuous_const) (integrable_mu_of_continuous hv), h00]
  simp only [integral_const_mul] at h01
  linarith

set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
theorem physical_gap (c : Fin 5 → ℝ) (h : legalFun c) (hx : 41 / 100 ≤ c 0) :
    AFun c - 250 * Real.pi ^ 2 * capConst > Real.pi ^ 2 / 72 := by
  have hv (t : ISet) : 0 ≤ vFun t := by dsimp [vFun]; linarith [t.property.1]
  have hsrc (t : ISet) : nsFun (field5 c) t = 5 * (vFun t * YYFun c t ^ 3) := by
    have eqn : YYFun c t + (vFun t) ^ 4 * (YYFun c t) ^ 5 = field5 c t := phiV_inv _ _
    have hh := h.2.2.1 t
    have hv1 : vFun t ≤ 1 := by dsimp [vFun]; linarith [t.property.2]
    have hh1 : |vFun t * field5 c t| ≤ 3 := by rw [abs_of_nonneg (mul_nonneg (hv t) hh.1)]; exact hh.2.1
    have hh2 : |(1 - vFun t) * field5 c t| ≤ 12 / 25 := by
      rw [abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hv1) hh.1)]; exact hh.2.2
    change srcFun t (field5 c t) = _
    rw [← eqn, src_physical _ _ (eqn ▸ hh1) (eqn ▸ hh2)]
    ring
  have hh := congrFun h.2.1 (0 : Fin 5)
  change cfFun (nsFun (field5 c)) 0 / ((0 : ℝ) + 1) - c 0 = 0 at hh
  simp only [cfFun, hsrc, UFun, Nat.cast_zero, Polynomial.Chebyshev.U_zero,
    Polynomial.eval_one, mul_one, integral_const_mul, zero_add, div_one] at hh
  have hvc : Continuous vFun := by fun_prop
  have hyy := continuous_YY_t c
  apply moment_gap mu vFun (YYFun c) hv (integrable_mu_of_continuous hvc)
    (integrable_mu_of_continuous (hvc.mul (hyy.pow 3)))
    (integrable_mu_of_continuous (hvc.mul (hyy.pow 4))) v_integral
  linarith

end PhysicalGapSection

section ReconstructSection
open MeasureTheory Set TfcRoute251

theorem field_integral_equation (c : Fin 5 → ℝ) (h : residual 5 c = 0) :
    field 5 c = KzonalCLM (nsC (field 5 c)) := by
  let W := field 5 c
  have hg := field_spec c
  apply eq_of_toLp_eq
  apply chebBasis.repr.injective
  ext j
  rw [← cf_cont_eq_repr, ← cf_cont_eq_repr, cf_Kzonal]
  by_cases hj : j < 5
  · let i : Fin 5 := ⟨j, hj⟩
    have he := congrFun h i
    change cf (ns W) j / ((j : ℝ) + 1) - c i = 0 at he
    exact (hg.1 i).trans (sub_eq_zero.mp he).symm
  · apply (eq_div_iff (by positivity : (j : ℝ) + 1 ≠ 0)).mpr
    rw [mul_comm]
    exact hg.2 j (by omega)

noncomputable def amplitude (c : Fin 5 → ℝ) (x : X3) : ℝ :=
  vfFun x * Route256Part02Helpers.YYFun c (tpFun x)

theorem yy_nonnegative (c : Fin 5 → ℝ) (h : Route256Part02Helpers.legalFun c) (t) :
    0 ≤ Route256Part02Helpers.YYFun c t := by
  have hf := (h.2.2.1 t).1
  have he := Route256Part02Helpers.phiV_inv (vI t) (field 5 c t)
  have hm := Route256Part02Helpers.strictMono_phiV (vI t)
  apply hm.le_iff_le.mp
  change Route256Part02Helpers.phiV (vI t) 0 ≤
    Route256Part02Helpers.phiV (vI t) (Route256Part02Helpers.YYFun c t)
  rw [show Route256Part02Helpers.phiV (vI t) (Route256Part02Helpers.YYFun c t) = field 5 c t from he]
  simpa [Route256Part02Helpers.phiV] using (show 0 ≤ field 5 c t from hf)

theorem v_tp (x : X3) : vI (tpFun x) = vfFun x := by
  have hv0 := vFun_pos x
  have hv1 := vFun_le_one x
  rw [tpFun_eq_clampI, vfFun_eq_vFun]
  have hs : SFun x 3 = 2 * vFun x - 1 := rfl
  dsimp only [vI]
  rw [clampI_of_mem (show SFun x 3 ∈ I from ⟨by linarith, by linarith⟩), hs]
  ring

theorem amplitude_moments (c : Fin 5 → ℝ) (m : ℕ) :
    Integrable (fun x : X3 => amplitude c x ^ (3 + m)) ∧
    ∫ x : X3, amplitude c x ^ (3 + m) =
      250 * Real.pi ^ 2 * ∫ t : I, vI t ^ m * (Route256Part02Helpers.YYFun c t) ^ (3 + m) ∂μI := by
  have hv : Continuous vI := by unfold vI; fun_prop
  have hy := Route256Part02Helpers.continuous_YY_t c
  have h := Route254Helpers.integral_vf3_comp_tp ((hv.pow m).mul (hy.pow (3 + m)))
  change Integrable (fun x : X3 => (vfFun x) ^ 3 * (vI (tpFun x) ^ m * Route256Part02Helpers.YYFun c (tpFun x) ^ (3 + m))) ∧
    (∫ x : X3, (vfFun x) ^ 3 * (vI (tpFun x) ^ m * Route256Part02Helpers.YYFun c (tpFun x) ^ (3 + m))) = _ at h
  have he (x : X3) :
      (vfFun x) ^ 3 * (vI (tpFun x) ^ m * Route256Part02Helpers.YYFun c (tpFun x) ^ (3 + m)) =
      amplitude c x ^ (3 + m) := by
    rw [v_tp, amplitude, mul_pow, pow_add (vfFun x)]
    ring
  simp_rw [he] at h
  exact h

theorem two_masses (c : Fin 5 → ℝ) :
    (∫ x : X3, |amplitude c x ^ 2| ^ 2) = Route256Part02Helpers.AFun c ∧
    (∫ x : X3, |amplitude c x ^ 2| ^ (4 : ℝ)) = Route256Part02Helpers.BFun c := by
  have h1 := (amplitude_moments c 1).2
  have h5 := (amplitude_moments c 5).2
  have hab (x : X3) : |amplitude c x ^ 2| = amplitude c x ^ 2 := abs_of_nonneg (sq_nonneg _)
  simp_rw [hab]
  constructor
  · simp_rw [← pow_mul]
    simp only [pow_one] at h1
    exact h1
  · norm_cast
    simp_rw [← pow_mul]
    exact h5

theorem reconstructed_lp (c : Fin 5 → ℝ) :
    let u := fun z => amplitude c z ^ 2
    MemLp u 2 volume ∧ MemLp u (ENNReal.ofReal 4) volume := by
  dsimp only
  have hc : Continuous (amplitude c) := Route254Helpers.continuous_vfFun.mul
    ((Route256Part02Helpers.continuous_YY_t c).comp Route254Helpers.continuous_tpFun)
  have hm := (hc.pow 2).aestronglyMeasurable (μ := (volume : Measure X3))
  constructor
  · apply (memLp_two_iff_integrable_sq hm).mpr
    change Integrable (fun x : X3 => (amplitude c x ^ 2) ^ 2)
    simp_rw [← pow_mul]
    exact (amplitude_moments c 1).1
  · apply (integrable_norm_rpow_iff hm (by norm_num) (by simp)).mp
    have hab (x : X3) : ‖amplitude c x ^ 2‖ = amplitude c x ^ 2 := abs_of_nonneg (sq_nonneg _)
    change Integrable (fun x : X3 => ‖amplitude c x ^ 2‖ ^ (ENNReal.ofReal 4).toReal)
    simp_rw [hab]
    norm_num only [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 4), Real.rpow_ofNat, ← pow_mul]
    exact (amplitude_moments c 5).1

theorem field_polynomial (c : Fin 5 → ℝ) (x : X3) :
    vfFun x * field 5 c (tpFun x) = phi (amplitude c x) := by
  unfold phi
  let t := tpFun x
  have he : Route256Part02Helpers.YYFun c t + vI t ^ 4 * Route256Part02Helpers.YYFun c t ^ 5 =
      field 5 c t := Route256Part02Helpers.phiV_inv _ _
  change _ + vI (tpFun x) ^ 4 * _ = field 5 c (tpFun x) at he
  rw [v_tp] at he
  rw [← he]
  unfold amplitude
  dsimp only [t]
  ring

theorem ground_eq_reconstruction {u : X3 → ℝ} (hu : groundFun u) (c : Fin 5 → ℝ)
    (he : embedFun u (field 5 c)) : u =ᵐ[volume] fun x => amplitude c x ^ 2 := by
  filter_upwards [ground_pos_ae hu, hu.2.2.1, he] with x hup hELu hx
  have hphi_u : phi ((u x) ^ ((1 : ℝ) / 2)) = potentialFun u x := by
    unfold phi
    have hrt : 0 < (u x) ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hup _
    have h1 : ((u x) ^ ((1 : ℝ) / 2)) ^ 5 = (u x) ^ ((5 : ℝ) / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hup.le]; congr 1; norm_num
    rw [h1]
    have h2 : ((u x) ^ ((1 : ℝ) / 2) + (u x) ^ ((5 : ℝ) / 2)) * (u x) ^ ((1 : ℝ) / 2) =
        u x + (u x) ^ ((4 : ℝ) - 1) := by
      rw [add_mul, ← Real.rpow_add hup, ← Real.rpow_add hup]
      congr 1
      · rw [show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num, Real.rpow_one]
      · congr 1; norm_num
    have h3 : potentialFun u x * (u x) ^ (((3 : ℝ) / 2) - 1) =
        potentialFun u x * (u x) ^ ((1 : ℝ) / 2) := by
      congr 2; norm_num
    rw [h3] at hELu
    exact mul_right_cancel₀ hrt.ne' (h2.trans hELu)
  have hrt := phi_strictMono.injective (hphi_u.trans (hx.trans (field_polynomial c x)))
  calc u x = ((u x) ^ ((1 : ℝ) / 2)) ^ (2 : ℕ) := by
         rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hup.le]
         norm_num
       _ = _ := congrArg (fun a : ℝ => a ^ 2) hrt

theorem tp_closed {S : Set I} (hc : IsClosed S) (ha : ∀ x : X3, tpFun x ∈ S) (t : I) : t ∈ S := by
  have hclosed := isClosed_Icc.isClosedMap_subtype_val S hc
  have hs : Ioo (-1 : ℝ) 1 ⊆ Subtype.val '' S := by
    intro y hy
    let r := 10 * Real.sqrt ((1 - y) / (1 + y))
    let x : X3 := PiLp.single 2 (0 : Fin 3) r
    refine ⟨tpFun x, ha x, ?_⟩
    have hd : 0 < 1 + y := by linarith [hy.1]
    have hq : 0 ≤ (1 - y) / (1 + y) := div_nonneg (by linarith [hy.2]) hd.le
    have hnx : ‖x‖ = r := by
      dsimp only [x]
      rw [PiLp.norm_single, Real.norm_eq_abs, abs_of_nonneg]; positivity
    change (Route254Helpers.tpFun x).val = y
    rw [Route254Helpers.tpFun_val]
    change 2 * (1 + ‖x‖ ^ 2 / 100)⁻¹ - 1 = y
    rw [hnx]
    dsimp only [r]
    rw [mul_pow, Real.sq_sqrt hq]
    have den : 1 + 10 ^ 2 * ((1 - y) / (1 + y)) / 100 = 2 / (1 + y) := by field_simp; ring
    rw [den, inv_div]
    ring
  have ht : t.val ∈ closure (Ioo (-1 : ℝ) 1) := by rw [closure_Ioo (by norm_num)]; exact t.property
  obtain ⟨s, h, hs⟩ := (closure_minimal hs hclosed) ht
  exact Subtype.ext hs ▸ h

theorem ground_band {u : X3 → ℝ} (hu : groundFun u) (hd : decFun 0 u)
    (W : Field) (he : embedFun u W) (t : I) :
    0 ≤ W t ∧ vI t * W t ≤ 3 ∧ (1 - vI t) * W t ≤ 12 / 25 := by
  let S : Set I := {t | 0 ≤ W t ∧ vI t * W t ≤ 3 ∧ (1 - vI t) * W t ≤ 12 / 25}
  have hv : Continuous vI := by unfold vI; fun_prop
  have hs : IsClosed S := (isClosed_le continuous_const W.continuous).inter
    ((isClosed_le (hv.mul W.continuous) continuous_const).inter
      (isClosed_le ((continuous_const.sub hv).mul W.continuous) continuous_const))
  have hpre : IsClosed (tpFun ⁻¹' S) := hs.preimage Route254Helpers.continuous_tpFun
  have hb := ground_physical_band hu hd
  obtain ⟨_, _, _, _, hb, _⟩ := hb
  have ha : ∀ᵐ x ∂volume, x ∈ tpFun ⁻¹' S := by
    filter_upwards [he] with x ex
    obtain ⟨hn, h3, h48⟩ := hb x
    rw [ex] at hn h3 h48
    have hpos : 0 < vfFun x := (vfFun_eq_vFun x).symm ▸ vFun_pos x
    have hvx : 1 - vfFun x = ‖x‖ ^ 2 / 100 * vfFun x := by
      unfold vfFun
      field_simp [show (1 : ℝ) + ‖x‖ ^ 2 / 100 ≠ 0 by positivity]
      ring
    change 0 ≤ W (tpFun x) ∧ vI (tpFun x) * W (tpFun x) ≤ 3 ∧ _ ≤ _
    rw [v_tp]
    refine ⟨nonneg_of_mul_nonneg_right hn hpos, h3, ?_⟩
    change (1 - vfFun x) * W (tpFun x) ≤ 12 / 25
    rw [hvx]
    linarith only [show (‖x‖ ^ 2 / 100 * vfFun x) * W (tpFun x) =
      (‖x‖ ^ 2 * (vfFun x * W (tpFun x))) / 100 by ring, h48]
  have hall : tpFun ⁻¹' S = univ := (hpre.ae_eq_univ_iff_eq (μ := volume)).mp (ae_eq_univ.mpr ha)
  exact tp_closed hs (fun x => (show x ∈ tpFun ⁻¹' S by rw [hall]; trivial)) t

theorem ground_legal {u : X3 → ℝ} (hu : groundFun u) (hd : decFun 0 u) :
    ∃ c : Fin 5 → ℝ, Route256Part02Helpers.legalFun c ∧ embedFun u (field 5 c) ∧
      Route256Part02Helpers.AFun c = 7 * TfcRoute251.EFun u := by
  obtain ⟨c, hr, he⟩ := conjunct5 u hu hd
  have hru := ground_eq_reconstruction hu c he
  have hA := (two_masses c).1.symm.trans (integral_congr_ae (hru.mono (fun x hx => congrArg (fun z : ℝ => |z| ^ (2 : ℕ)) hx.symm)))
  have hB := (two_masses c).2.symm.trans (integral_congr_ae (hru.mono (fun x hx => congrArg (fun z : ℝ => |z| ^ (4 : ℝ)) hx.symm)))
  obtain ⟨h2, h4, _⟩ := ground_nehari_bounds hu
  have ha := hA.trans h2
  have hb := hB.trans h4
  have hn : c ≠ 0 := by
    intro hz
    subst c
    apply hu.1.2.2.1
    filter_upwards [hru] with x hx
    have heq := field_polynomial 0 x
    change vfFun x * Route256Part02Helpers.field5 0 (tpFun x) = phi (amplitude 0 x) at heq
    rw [Route256Part02Helpers.field5_zero] at heq
    have hzero : phi (amplitude 0 x) = phi 0 := by simpa [phi] using heq.symm
    change u x = 0
    rw [hx, phi_strictMono.injective hzero]
    norm_num
  refine ⟨c, ⟨hn, hr, ground_band hu hd _ he, ?_⟩, he, ha⟩
  linarith

noncomputable def minimumEnergy : ℝ := sInf (TfcRoute251.EFun '' {w | admissibleFun w})

theorem admissible_nonneg {u : X3 → ℝ} (hu : admissibleFun u) : 0 ≤ TfcRoute251.EFun u := by
  have hc : 0 ≤ TfcRoute251.CFun u := by
    unfold TfcRoute251.CFun
    positivity
  have hp := hu.2.2.2
  unfold TfcRoute251.PFun at hp
  unfold TfcRoute251.EFun
  linarith

theorem minimumEnergy_le {w : X3 → ℝ} (hw : admissibleFun w) : minimumEnergy ≤ TfcRoute251.EFun w :=
  csInf_le ⟨0, fun _ ⟨_, hh, he⟩ => he ▸ admissible_nonneg hh⟩ ⟨w, hw, rfl⟩

theorem ground_eq_minimum {u : X3 → ℝ} (hu : groundFun u) : TfcRoute251.EFun u = minimumEnergy := by
  apply le_antisymm _ (minimumEnergy_le hu.1)
  exact le_csInf ⟨_, u, hu.1, rfl⟩ (fun _ ⟨w, hw, he⟩ => he ▸ hu.2.2.2 w hw)

end ReconstructSection

section RestorationSection
open MeasureTheory TfcRoute251 TfcTf000

noncomputable def params : Parameters := ⟨3, 1, 3 / 2, 4⟩

theorem params_ok : params.IsAdmissible := by norm_num [params, Parameters.IsAdmissible]

theorem p_eq (u : X3 → ℝ) : pohozaev params u = TfcRoute251.PFun u := by
  change 3 * (∫ x : X3, |u x| ^ 2) / 2 + 3 * (∫ x : X3, |u x| ^ (4 : ℝ)) / 4 - _ =
    3 * ((∫ x : X3, |u x| ^ 2) / 2 + (∫ x : X3, |u x| ^ (4 : ℝ)) / 4) - _
  congr 1
  ring

theorem admissible_iff (u : X3 → ℝ) : IsPohozaevCompetitor params u ↔ admissibleFun u := by
  change ((_ ∧ _) ∧ _ ∧ pohozaev params u = 0) ↔ (_ ∧ _ ∧ _ ∧ TfcRoute251.PFun u = 0)
  rw [p_eq]
  tauto

theorem restored_bound {u : X3 → ℝ} (h : AdmissibleFunction params u) (hn : NonzeroAE u)
    (hC : 0 < TfcRoute251.CFun u) (hD : 0 < TfcRoute251.DFun u) :
    minimumEnergy ≤ (TfcRoute251.CFun u / 4) * (9 * TfcRoute251.CFun u / (4 * TfcRoute251.DFun u)) ^ 3 := by
  have hc : 0 < localEnergy params u := by
    change 0 < (∫ x : X3, |u x| ^ 2) / 2 + (∫ x : X3, |u x| ^ (4 : ℝ)) / 4
    exact hC
  have had := original_restoration_competitor params_ok u h hn hc hD
  have hm := minimumEnergy_le ((admissible_iff _).mp had)
  change minimumEnergy ≤ energy params _ at hm
  rw [original_restoration_energy params_ok u hc hD] at hm
  unfold Restoration.restoredEnergy Restoration.restoringRatio at hm
  change minimumEnergy ≤ 1 / (3 + 1) * TfcRoute251.CFun u *
      ((2 * (3 / 2) * 3 * TfcRoute251.CFun u) / ((3 + 1) * TfcRoute251.DFun u)) ^ ((3 : ℝ) / 1) at hm
  convert hm using 1 <;> norm_num <;> ring_nf <;> simp

end RestorationSection

def candSet : Set (Fin 5 → ℝ) :=
  {c | c ∈ Route256Part02Helpers.K0Set ∧
    Route256Part02Helpers.AFun c ≤ 250 * Real.pi ^ 2 * (41827 / 1000000)}

theorem mem_candSet_of_legal {c : Fin 5 → ℝ} (hl : Route256Part02Helpers.legalFun c)
    (hA : Route256Part02Helpers.AFun c ≤ 250 * Real.pi ^ 2 * (41827 / 1000000)) :
    c ∈ candSet := by
  have hle : (41827 / 1000000 : ℝ) ≤ Route256Part02Helpers.capConst := by
    norm_num [Route256Part02Helpers.capConst]
  exact ⟨⟨hl, le_trans hA (mul_le_mul_of_nonneg_left hle (by positivity))⟩, hA⟩

end Tf076GroundEmbed
