import Conjectures.Tfc.Tf036.Interaction

namespace Tf036Proof

section
noncomputable section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
namespace Height036

def costExponent (a : Parameters) : ℝ := ((a.N:ℝ)+a.alpha)/(a.N:ℝ)

theorem costExponent_bounds {a : Parameters} (ha : a.IsAdmissible) :
    1 < costExponent a ∧ costExponent a < 2 := by
  have h := ha.N_pos_real
  unfold costExponent
  constructor
  · rw [lt_div_iff₀ h,one_mul]; linarith [ha.alpha_pos]
  · rw [div_lt_iff₀ h]; linarith [ha.alpha_lt_N]

theorem ground_ratio {a : Parameters} {u v : Profile a.N} (hu : IsGroundState a u)
    (hv : AdmissibleFunction a v) (hnv : NonzeroAE v) :
    interaction a v ≤ interaction a u * (localEnergy a v / localEnergy a u) ^ costExponent a := by
  let G := localEnergy a u
  let H := localEnergy a v
  let s := (G/H) ^ ((a.N:ℝ)⁻¹)
  have hN : 0 < (a.N:ℝ) := hu.isAdmissible.N_pos_real
  have hG : 0 < G := hu.localEnergy_pos
  have hH : 0 < H := hv.localEnergy_pos hu.isAdmissible hnv
  have ht : 0 < G/H := div_pos hG hH
  have hs : 0 < s := Real.rpow_pos_of_pos ht _
  have hsN : s^a.N = G/H := by
    unfold s
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le, inv_mul_cancel₀ hN.ne', Real.rpow_one]
  have hC : localEnergy a (dilate s v) = localEnergy a u := by
    rw [localEnergy_dilate a v hs, hsN]
    change G/H*H=G
    exact div_mul_cancel₀ G hH.ne'
  have hd := hu.interaction_le_of_localEnergy_eq (hv.dilate hs) (hnv.dilate hs) hC
  rw [interaction_dilate a v hs] at hd
  have hS : s^((a.N:ℝ)+a.alpha) = (G/H)^costExponent a := by
    unfold s costExponent
    rw [← Real.rpow_mul ht.le]
    congr 1
    rw [div_eq_mul_inv, mul_comm]
  have hpair : s^((a.N:ℝ)+a.alpha) * (H/G)^costExponent a = 1 := by
    rw [hS, ← Real.mul_rpow ht.le (div_pos hH hG).le,
      show G/H*(H/G)=1 by field_simp, Real.one_rpow]
  have hh : s^((a.N:ℝ)+a.alpha)*interaction a v ≤
      s^((a.N:ℝ)+a.alpha)*(interaction a u*(H/G)^costExponent a) := calc
    _ ≤ interaction a u := hd
    _ = _ := by rw [show s^((a.N:ℝ)+a.alpha)*(interaction a u*(H/G)^costExponent a) =
      interaction a u * (s^((a.N:ℝ)+a.alpha)*(H/G)^costExponent a) by ring, hpair, mul_one]
  exact le_of_mul_le_mul_left hh (Real.rpow_pos_of_pos hs _)

end Height036
end
end

section
noncomputable section
open MeasureTheory Filter Set Metric
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
namespace Height036

theorem zero_region {a : Parameters} {u : Profile a.N} (hu : IsGroundState a u)
    (hbad : ¬ ∀ᵐ x ∂(volume : Measure (Space a.N)), 0 < u x) :
    ∃ E : Set (Space a.N), MeasurableSet E ∧ 0 < volume E ∧ volume E < ⊤ ∧
      ∀ᵐ x ∂volume, x ∈ E → u x = 0 := by
  have hm := hu.isSolution.1.1.aemeasurable
  let v := hm.mk u
  let Z : Set (Space a.N) := {x | v x = 0}
  have hzM : MeasurableSet Z := measurableSet_eq_fun hm.measurable_mk measurable_const
  have hz : volume Z ≠ 0 := by
    intro hzero
    apply hbad
    have hh : ∀ᵐ x ∂volume, x ∉ Z := ae_iff.mpr (by simpa using hzero)
    filter_upwards [hm.ae_eq_mk, hh, hu.isSolution.2.1] with x hx hZ hpos
    exact lt_of_le_of_ne hpos (Ne.symm fun h => hZ (hx.symm.trans h))
  let E (j : ℕ) := Z ∩ ball (0 : Space a.N) j
  have he : (⋃ j, E j) = Z := by
    ext x
    simp only [mem_iUnion, mem_inter_iff, E, mem_ball, dist_zero_right]
    constructor
    · rintro ⟨j, hj, _⟩; exact hj
    · intro hx
      obtain ⟨n,hn⟩ := exists_nat_gt ‖x‖
      exact ⟨n,hx,hn⟩
  have heP : ∃ j, volume (E j) ≠ 0 := by
    by_contra! h
    exact hz (he ▸ (measure_iUnion_null_iff.mpr h))
  obtain ⟨n,hn⟩ := heP
  refine ⟨E n,hzM.inter measurableSet_ball, pos_iff_ne_zero.mpr hn, ?_, ?_⟩
  · exact (measure_mono inter_subset_right).trans_lt measure_ball_lt_top
  · filter_upwards [hm.ae_eq_mk] with x hx hxE
    exact hx.trans hxE.1

def blip {N : ℕ} (E : Set (Space N)) : Profile N :=
  E.indicator (fun _ => (1:ℝ))

def bump {N : ℕ} (u : Profile N) (E : Set (Space N)) (t : ℝ) : Profile N :=
  u + fun x => t * blip E x

theorem blip_memLp {N : ℕ} {E : Set (Space N)} (hEm : MeasurableSet E)
    (hEf : volume E < ⊤) (q : ENNReal) : MemLp (blip E) q volume :=
  memLp_indicator_const q hEm.nullMeasurableSet _ (Or.inr hEf.ne)

theorem blip_nn {N : ℕ} {E : Set (Space N)} (x : Space N) : 0 ≤ blip E x :=
  indicator_nonneg (fun _ _ => zero_le_one) x

theorem bump_lp {N : ℕ} {E : Set (Space N)} {u : Profile N} (hEm : MeasurableSet E)
    (hEf : volume E < ⊤) (q : ENNReal) (hu : MemLp u q volume) (t : ℝ) :
    MemLp (bump u E t) q volume :=
  hu.add ((blip_memLp hEm hEf q).const_mul t)

theorem bump_adm {a : Parameters} {E : Set (Space a.N)} {u : Profile a.N}
    (hEm : MeasurableSet E) (hEf : volume E < ⊤) (hu : AdmissibleFunction a u) (t : ℝ) :
    AdmissibleFunction a (bump u E t) :=
  ⟨bump_lp hEm hEf 2 hu.1 t, bump_lp hEm hEf _ hu.2 t⟩

theorem bump_nz {N : ℕ} {E : Set (Space N)} {u : Profile N}
    (hu : NonnegativeAE u) (hnz : NonzeroAE u) {t : ℝ} (ht : 0 ≤ t) :
    NonzeroAE (bump u E t) := by
  intro h
  apply hnz
  filter_upwards [hu,h] with x hx hx'
  have hh := mul_nonneg ht (blip_nn (E := E) x)
  change u x + t*blip E x = 0 at hx'
  change u x = 0
  linarith

theorem bump_power {N : ℕ} {E : Set (Space N)} {u : Profile N}
    (hz : ∀ᵐ x ∂volume, x ∈ E → u x = 0) {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) :
    absPow r (bump u E t) =ᵐ[volume] fun x => absPow r u x + t^r*blip E x := by
  filter_upwards [hz] with x hx
  unfold absPow bump blip
  simp only [Pi.add_apply]
  by_cases he : x ∈ E
  · simp [he, hx he, abs_of_nonneg ht, Real.zero_rpow hr.ne']
  · simp [he]

theorem bump_local {N : ℕ} {E : Set (Space N)} {u : Profile N}
    (hEm : MeasurableSet E) (hEf : volume E < ⊤)
    (hz : ∀ᵐ x ∂volume, x ∈ E → u x = 0) {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t)
    (hu : MemLp u (ENNReal.ofReal r) volume) :
    localLq r (bump u E t) = localLq r u + t^r*(volume E).toReal := by
  have hi : Integrable (absPow r u) (volume : Measure (Space N)) := by
    change Integrable (fun x : Space N => |u x| ^ r) volume
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hr.le] using
      hu.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hr) ENNReal.ofReal_ne_top
  have hb : Integrable (blip E) (volume : Measure (Space N)) :=
    memLp_one_iff_integrable.mp (blip_memLp hEm hEf 1)
  unfold localLq
  change (∫ x, absPow r (bump u E t) x) = (∫ x, absPow r u x) + _
  rw [integral_congr_ae (bump_power hz hr ht), integral_add hi (hb.const_mul _), integral_const_mul]
  unfold blip
  have hOne : (∫ x : Space N, E.indicator (fun _ : Space N => (1:ℝ)) x ∂volume) =
      (volume E).toReal := by
    rw [integral_indicator hEm, setIntegral_const, smul_eq_mul, mul_one, measureReal_def]
  rw [hOne]

end Height036
end
end

section
noncomputable section
open MeasureTheory Filter Set Metric
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
namespace Height036

def originalPair (a : Parameters) (u : Profile a.N) (z : Space a.N × Space a.N) : ℝ :=
  absPow a.p u z.1 * (rieszKernel a.N a.alpha (z.1-z.2) * absPow a.p u z.2)

def bumpPair (a : Parameters) (u : Profile a.N) (E : Set (Space a.N)) (z : Space a.N × Space a.N) : ℝ :=
  absPow a.p u z.1 * (rieszKernel a.N a.alpha (z.1-z.2) * blip E z.2)

abbrev pairVol (a : Parameters) : Measure (Space a.N × Space a.N) :=
  (volume : Measure (Space a.N)).prod volume

theorem density_nn {N : ℕ} (r : ℝ) (u : Profile N) (x : Space N) :
    0 ≤ absPow r u x := Real.rpow_nonneg (abs_nonneg _) _

theorem bump_pair_bound {a : Parameters} (ha : a.IsAdmissible) {E : Set (Space a.N)} {u : Profile a.N}
    (hz : ∀ᵐ x ∂volume, x ∈ E → u x = 0) {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ z ∂pairVol a, originalPair a u z + t^a.p * bumpPair a u E z ≤
      originalPair a (bump u E t) z := by
  have hBe := bump_power hz ha.p_pos ht
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hBe, Measure.quasiMeasurePreserving_snd.ae hBe]
    with z hX hY
  change absPow a.p (bump u E t) z.1 = _ at hX
  change absPow a.p (bump u E t) z.2 = _ at hY
  unfold originalPair bumpPair
  rw [hX,hY]
  have hK := rieszKernel_nonneg ha.alpha_pos ha.alpha_lt_N (z.1-z.2)
  have hT := Real.rpow_nonneg ht a.p
  have hDx := density_nn a.p u z.1
  have hDy := density_nn a.p u z.2
  have hnx := mul_nonneg hT (blip_nn (E := E) z.1)
  have hny := mul_nonneg hT (blip_nn (E := E) z.2)
  calc
    _ = absPow a.p u z.1 * (rieszKernel a.N a.alpha (z.1-z.2) *
        (absPow a.p u z.2 + t^a.p*blip E z.2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hnx)
        (mul_nonneg hK (add_nonneg hDy hny))

theorem bump_pair_nonneg {a : Parameters} (ha : a.IsAdmissible) (u : Profile a.N)
    (E : Set (Space a.N)) (z : Space a.N × Space a.N) : 0 ≤ bumpPair a u E z :=
  mul_nonneg (density_nn a.p u z.1)
    (mul_nonneg (rieszKernel_nonneg ha.alpha_pos ha.alpha_lt_N _) (blip_nn z.2))

theorem bump_pair_int {a : Parameters} (ha : a.IsAdmissible) {E : Set (Space a.N)} {u : Profile a.N}
    (hEm : MeasurableSet E) (hEf : volume E < ⊤) (hu : AdmissibleFunction a u)
    (hz : ∀ᵐ x ∂volume, x ∈ E → u x = 0) :
    Integrable (bumpPair a u E) (pairVol a) := by
  have hu1 := bump_adm hEm hEf hu 1
  have hI : Integrable (originalPair a (bump u E 1)) (pairVol a) := hu1.coulomb_integrable ha
  apply hI.mono'
  · have hr : AEMeasurable (absPow a.p u) (volume : Measure (Space a.N)) :=
      hu.1.aemeasurable.abs.pow_const _
    have hx := hr.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure (Space a.N))) (ν := (volume : Measure (Space a.N))))
    have hy : Measurable (blip E) := measurable_const.indicator hEm
    have hk : Measurable (fun z : Space a.N × Space a.N => rieszKernel a.N a.alpha (z.1-z.2)) :=
      (rieszKernel_measurable a.N a.alpha).comp (measurable_fst.sub measurable_snd)
    exact (hx.mul (hk.aemeasurable.mul (hy.comp measurable_snd).aemeasurable)).aestronglyMeasurable
  · filter_upwards [bump_pair_bound ha hz (show (0:ℝ) ≤ 1 by norm_num)] with z hh
    rw [Real.norm_of_nonneg (bump_pair_nonneg ha u E z)]
    rw [Real.one_rpow, one_mul] at hh
    exact (le_add_of_nonneg_left (show 0 ≤ originalPair a u z from
      mul_nonneg (density_nn a.p u z.1)
        (mul_nonneg (rieszKernel_nonneg ha.alpha_pos ha.alpha_lt_N _) (density_nn a.p u z.2)))).trans hh

theorem bump_pair_integral_pos {a : Parameters} (ha : a.IsAdmissible) {E : Set (Space a.N)}
    {u : Profile a.N} (hEp : 0 < (volume : Measure (Space a.N)) E) (hnu : NonzeroAE u)
    (hI : Integrable (bumpPair a u E) (pairVol a)) :
    0 < ∫ z, bumpPair a u E z ∂pairVol a := by
  let _ : Nonempty (Fin a.N) := ⟨⟨0,ha.N_pos⟩⟩
  have hn : ∀ᵐ z ∂pairVol a, 0 ≤ bumpPair a u E z :=
    Eventually.of_forall (bump_pair_nonneg ha u E)
  refine lt_of_le_of_ne (integral_nonneg_of_ae hn) ?_
  intro hzero
  have hzero' := (integral_eq_zero_iff_of_nonneg_ae hn hI).mp hzero.symm
  have hrows := MeasureTheory.Measure.ae_ae_of_ae_prod hzero'
  apply hnu
  filter_upwards [hrows] with x hx
  change u x = 0
  by_contra! hux
  have haway : ∀ᵐ y ∂(volume : Measure (Space a.N)), y ≠ x := volume.ae_ne x
  have hnot : ∀ᵐ y ∂(volume : Measure (Space a.N)), y ∉ E := by
    filter_upwards [hx,haway] with y hy hd hE
    change bumpPair a u E (x,y) = 0 at hy
    have hK := rieszKernel_pos_of_ne_zero ha.alpha_pos ha.alpha_lt_N
      (sub_ne_zero.mpr hd.symm)
    have hpos : 0 < bumpPair a u E (x,y) := by
      unfold bumpPair blip
      rw [indicator_of_mem hE]
      exact mul_pos (Real.rpow_pos_of_pos (abs_pos.mpr hux) _) (mul_pos hK zero_lt_one)
    exact hpos.ne' hy
  have he : (volume : Measure (Space a.N)) E = 0 := by simpa only [not_not, ofPred_mem_eq] using ae_iff.mp hnot
  exact hEp.ne' he

theorem bump_interaction_lb {a : Parameters} (ha : a.IsAdmissible) {E : Set (Space a.N)}
    {u : Profile a.N} (hEm : MeasurableSet E) (hEf : volume E < ⊤) (hu : AdmissibleFunction a u)
    (hz : ∀ᵐ x ∂volume, x ∈ E → u x = 0) {t : ℝ} (ht : 0 ≤ t) :
    interaction a u + t^a.p*(∫ z, bumpPair a u E z ∂pairVol a) ≤ interaction a (bump u E t) := by
  have hB := bump_pair_int ha hEm hEf hu hz
  have hU := bump_adm hEm hEf hu t
  have h0 : Integrable (originalPair a u) (pairVol a) := hu.coulomb_integrable ha
  have hh : Integrable (originalPair a (bump u E t)) (pairVol a) := hU.coulomb_integrable ha
  have hInt := integral_mono_ae (h0.add (hB.const_mul (t^a.p)))
    hh (bump_pair_bound ha hz ht)
  simp only [Pi.add_apply] at hInt
  have he : (∫ z, originalPair a u z + t^a.p * bumpPair a u E z ∂pairVol a) =
      (∫ z, originalPair a u z ∂pairVol a) + t^a.p*(∫ z, bumpPair a u E z ∂pairVol a) := by
    rw [integral_add h0 (hB.const_mul _), integral_const_mul]
  rw [he] at hInt
  have hi0 : interaction a u = ∫ z, originalPair a u z ∂pairVol a := hu.interaction_eq_coulomb ha
  have hi1 : interaction a (bump u E t) = ∫ z, originalPair a (bump u E t) z ∂pairVol a :=
    hU.interaction_eq_coulomb ha
  rw [hi0,hi1]
  exact hInt

end Height036
end
end

section
noncomputable section
open MeasureTheory Filter Set Metric
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal Topology
namespace Height036

theorem bump_energy_bound {a : Parameters} (ha : a.IsAdmissible) {E : Set (Space a.N)}
    {u : Profile a.N} (hEm : MeasurableSet E) (hEf : volume E < ⊤) (hu : AdmissibleFunction a u)
    (hz : ∀ᵐ x ∂volume, x ∈ E → u x = 0) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    localEnergy a (bump u E t) ≤ localEnergy a u +
      ((volume E).toReal * (1/2 + 1/a.q)) * t^2 := by
  have hq0 : 0 < a.q := ha.q_pos
  have hq2 : 2 ≤ a.q := ha.q_gt_two.le
  have hM : ∀ v : Profile a.N, massL2 v = localLq 2 v := by
    intro v
    simp only [massL2, localLq, absPow, Real.rpow_two]
  have huv : MemLp u (ENNReal.ofReal 2) volume := by
    simpa only [lebesgue, ENNReal.ofReal_ofNat] using hu.1
  have hB := bump_local hEm hEf hz hq0 ht.le hu.2
  have hA := bump_local hEm hEf hz (by norm_num : (0:ℝ)<2) ht.le huv
  rw [← hM, ← hM] at hA
  rw [Real.rpow_two] at hA
  have hp : t^a.q ≤ t^2 := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge ht ht1 hq2
  unfold localEnergy
  rw [hA,hB]
  have hh := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hp (show 0 ≤ (volume E).toReal from ENNReal.toReal_nonneg)) hq0.le
  rw [add_div,add_div]
  simp only [div_eq_mul_inv] at hh ⊢
  nlinarith only [hh]

theorem ground_pos {a : Parameters} {u : Profile a.N} (hu : IsGroundState a u)
    (hp : a.p < 2) : ∀ᵐ x ∂volume, 0 < u x := by
  by_contra hbad
  obtain ⟨E,hEm,hEp,hEf,hz⟩ := zero_region hu hbad
  have ha := hu.isAdmissible
  have hAu := hu.isSolution.1
  have hAn := hu.isSolution.2.1
  have hUn := hu.isSolution.2.2.1
  let D := interaction a u
  let G := localEnergy a u
  let X := ∫ z, bumpPair a u E z ∂pairVol a
  let c := (volume E).toReal*(1/2+1/a.q)
  let k := c/G
  let M := D*(2*k+k^2)
  have hD : 0 < D := hAu.interaction_pos ha hUn
  have hG : 0 < G := hu.localEnergy_pos
  have hX : 0 < X := bump_pair_integral_pos ha hEp hUn (bump_pair_int ha hEm hEf hAu hz)
  have hq : 0 < a.q := ha.q_pos
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hk : 0 ≤ k := div_nonneg hc hG.le
  have hExpo : 0 < 2-a.p := sub_pos.mpr hp
  have hsmall (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) : X ≤ M * t^(2-a.p) := by
    let v := bump u E t
    have hv : AdmissibleFunction a v := bump_adm hEm hEf hAu t
    have hvnz : NonzeroAE v := bump_nz hAn hUn ht.le
    have hL : 0 < localEnergy a v := hv.localEnergy_pos ha hvnz
    have hR : 0 < localEnergy a v / G := div_pos hL hG
    have hBound : localEnergy a v / G ≤ 1+k*t^2 := by
      have hh := bump_energy_bound ha hEm hEf hAu hz ht ht1
      apply (div_le_iff₀ hG).mpr
      have he : (1+k*t^2)*G = G+c*t^2 := by dsimp [k]; field_simp [hG.ne']
      rw [he]
      exact hh
    have hOne : 1 ≤ 1+k*t^2 := by nlinarith [mul_nonneg hk (sq_nonneg t)]
    have hbounds := costExponent_bounds ha
    have hpow : (localEnergy a v / G)^costExponent a ≤ (1+k*t^2)^2 := by
      have h := (Real.rpow_le_rpow hR.le hBound (le_trans zero_le_one hbounds.1.le)).trans
        (Real.rpow_le_rpow_of_exponent_le hOne hbounds.2.le)
      simpa only [Real.rpow_two] using h
    have hV := (ground_ratio hu hv hvnz).trans (mul_le_mul_of_nonneg_left hpow hD.le)
    have hB : D + t^a.p*X ≤ interaction a v := bump_interaction_lb ha hEm hEf hAu hz ht.le
    have hsq : t^2 ≤ 1 := by nlinarith
    have hFourth : (t^2)^2 ≤ t^2 := by nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr hsq)]
    have hMon : (D*k^2)*(t^2)^2 ≤ (D*k^2)*t^2 :=
      mul_le_mul_of_nonneg_left hFourth (mul_nonneg hD.le (sq_nonneg k))
    have hInc : t^a.p*X ≤ M*t^2 := by
      have h := hB.trans hV
      change D+t^a.p*X ≤ D*(1+k*t^2)^2 at h
      dsimp only [M]
      nlinarith only [h,hMon]
    have hh : X ≤ (M*t^2)/(t^a.p) := (le_div_iff₀ (Real.rpow_pos_of_pos ht _)).mpr
      (by simpa only [mul_comm] using hInc)
    rw [mul_div_assoc, ← Real.rpow_two, ← Real.rpow_sub ht] at hh
    exact hh
  let t : ℕ → ℝ := fun j => 1/((j:ℝ)+1)
  have ht : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hpwr : Tendsto (fun j => t j ^ (2-a.p)) atTop (𝓝 0) := by
    have hcont : ContinuousAt (fun x : ℝ => x ^ (2-a.p)) 0 :=
      Real.continuousAt_rpow_const 0 (2-a.p) (Or.inr hExpo.le)
    have hlim := hcont.tendsto.comp ht
    rw [Real.zero_rpow hExpo.ne'] at hlim
    exact hlim
  have hlim : Tendsto (fun j => M * t j ^ (2-a.p)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hpwr.const_mul M
  have h0 := le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Eventually.of_forall fun j =>
    hsmall (t j) (by dsimp [t]; positivity) (by
      dsimp [t]
      rw [div_le_iff₀ (by positivity)]
      simp))
  exact hX.not_ge h0

end Height036
end
end

section
noncomputable section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
namespace Height036

variable {N : ℕ} {α p q : ℝ} {f u : Profile N}

theorem density_pow (hp : 0 < p) (r : ℝ) :
    localLq (r/p) (src p f) = localLq r f := by
  unfold localLq
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  change |(|f x|^p)|^(r/p) = |f x|^r
  rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), ← Real.rpow_mul (abs_nonneg _)]
  congr 1
  field_simp

theorem charge_src (hp : 0 < p) (q α : ℝ) :
    charge p q (src p u) = localEnergy ⟨N,α,p,q⟩ u := by
  unfold charge localEnergy
  rw [density_pow hp, density_pow hp]
  congr 1
  simp only [massL2, localLq, absPow, Real.rpow_two]

theorem candidate_root_inner (hp : 0 < p) (hf : Candidate p q f) :
    AdmissibleFunction ⟨N,α,p,q⟩ (densityRoot p f) ∧ NonzeroAE (densityRoot p f) := by
  have hdiv : (q/p)/(1/p)=q := by field_simp
  have hq := memLp_absPow (one_div_pos.mpr hp) hf.2.2.1
  have hmem : MemLp (densityRoot p f) (ENNReal.ofReal q) volume := by
    simpa only [hdiv,densityRoot,lebesgue] using hq
  refine ⟨⟨partial_root_memLp_two hp hf.2.1,hmem⟩,?_⟩
  intro hz
  apply hf.2.2.2
  filter_upwards [densityRoot_density_ae hp hf.1, hz] with x hx hxn
  change densityRoot p f x = 0 at hxn
  rw [← hx]
  simp [absPow,hxn,Real.zero_rpow hp.ne']

theorem candidate_pair_int {f : Profile N} (hp : Parameters.IsAdmissible ⟨N,α,p,q⟩) (hf : Candidate p q f) :
    Integrable (pairIntegrand (rieszKernel N α) f f)
      ((volume : Measure (Space N)).prod volume) := by
  have hroot := (candidate_root_inner (α := α) hp.p_pos hf).1
  have hx := hroot.coulomb_integrable hp
  apply hx.congr
  have h := densityRoot_density_ae hp.p_pos hf.1
  have hs := (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure (Space N))) (ν := (volume : Measure (Space N)))).ae h
  have ht := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure (Space N))) (ν := (volume : Measure (Space N)))).ae h
  filter_upwards [hs,ht] with z h1 h2
  change absPow p (densityRoot p f) z.1 = f z.1 at h1
  change absPow p (densityRoot p f) z.2 = f z.2 at h2
  change absPow p (densityRoot p f) z.1 * (rieszKernel N α (z.1-z.2)*absPow p (densityRoot p f) z.2) = _
  rw [h1,h2]
  simp [pairIntegrand,mul_assoc]

theorem act_src (hp : Parameters.IsAdmissible ⟨N,α,p,q⟩)
    (hu : AdmissibleFunction ⟨N,α,p,q⟩ u) :
    act α (src p u) = interaction ⟨N,α,p,q⟩ u := by
  rw [hu.interaction_eq_coulomb hp]
  unfold act pairEnergy pairIntegrand src
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  simp only [mul_assoc]

theorem candidate_act_charge {f : Profile N} (hp : Parameters.IsAdmissible ⟨N,α,p,q⟩) (hf : Candidate p q f) :
    act α f = interaction ⟨N,α,p,q⟩ (densityRoot p f) ∧
      charge p q f = localEnergy ⟨N,α,p,q⟩ (densityRoot p f) := by
  have hAd := (candidate_root_inner (α := α) hp.p_pos hf).1
  have hρ : src p (densityRoot p f) =ᵐ[volume] f := densityRoot_density_ae hp.p_pos hf.1
  constructor
  · rw [← act_src hp hAd]
    unfold act pairEnergy
    exact integral_congr_ae (pairIntegrand_congr_ae hρ.symm (rieszKernel N α))
  · rw [← charge_src hp.p_pos]
    unfold charge
    rw [localLq_congr_ae hρ]
    rw [localLq_congr_ae hρ]

end Height036
end
end

section
noncomputable section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
namespace Height036

variable {N : ℕ} {α p q : ℝ} {u v : Profile N}

theorem center_exists {a : Parameters} {f : Profile a.N} (hf : IsGroundState a f) :
    ∃ y : Space a.N, IsGroundState a (TfcTf000.translate y f) ∧ centered (TfcTf000.translate y f) := by
  obtain ⟨y,F,hF,hfae⟩ := OriginalSymmetry.everyGroundStateHasRadialTranslation a f hf
  let G : ℝ → ℝ := fun r => F ⟨max r 0, le_max_right r 0⟩
  refine ⟨y,(isGroundState_translate_iff a y f).mpr hf,G,?_ ,?_⟩
  · intro r _ s _ hrs
    apply hF
    exact max_le_max_right 0 hrs
  · filter_upwards [hfae] with x hx
    rw [hx]
    unfold G
    congr 1
    apply Subtype.ext
    exact (max_eq_left (norm_nonneg x)).symm

theorem translate_unique_of_center {a : Parameters}
    (hs : ∀ {u v : Profile a.N}, IsGroundState a u → centered u → IsGroundState a v →
      centered v → u =ᵐ[volume] v) {u v : Profile a.N}
    (hu : IsGroundState a u) (hv : IsGroundState a v) :
    TranslationEquivalent u v := by
  obtain ⟨b, hb, hbc⟩ := center_exists hu
  obtain ⟨c, hc, hcc⟩ := center_exists hv
  have he := translate_ae_eq (-b) (hs hb hbc hc hcc)
  rw [translate_neg_translate, translate_translate] at he
  exact ⟨-b+c,he⟩

theorem charge_dilate (f : Profile N) {s : ℝ} (hs : 0 < s) :
    charge p q (dilate s f) = s^N * charge p q f := by
  unfold charge
  rw [localLq_dilate _ _ hs, localLq_dilate _ _ hs]
  ring

theorem charge_congr_ae {f g : Profile N} (h : f =ᵐ[volume] g) :
    charge p q f = charge p q g := by
  unfold charge
  rw [localLq_congr_ae h, localLq_congr_ae h]

theorem unit_inj {u v : Profile N} (hu : IsGroundState ⟨N,α,p,q⟩ u)
    (hv : IsGroundState ⟨N,α,p,q⟩ v)
    (huM : 0 < ∫ x, src p u x) (hvM : 0 < ∫ x, src p v x)
    (he : unit p u =ᵐ[volume] unit p v) : u =ᵐ[volume] v := by
  let s := (∫ x, src p u x)^(-(N:ℝ)⁻¹)
  let t := (∫ x, src p v x)^(-(N:ℝ)⁻¹)
  have hs : 0 < s := Real.rpow_pos_of_pos huM _
  have ht : 0 < t := Real.rpow_pos_of_pos hvM _
  have hp0 : 0 < p := hu.isAdmissible.p_pos
  have hN0 : (N:ℝ) ≠ 0 := hu.isAdmissible.N_pos_real.ne'
  have hq := charge_congr_ae (p := p) (q := q) he
  change charge p q (dilate s (src p u)) = charge p q (dilate t (src p v)) at hq
  rw [charge_dilate _ hs, charge_dilate _ ht,charge_src hp0 q α,charge_src hp0 q α,
    ← hu.common_localEnergy hv] at hq
  have hst := mul_right_cancel₀ hu.localEnergy_pos.ne' hq
  have hst' : s = t := Real.rpow_left_injOn hN0 hs.le ht.le (by simpa only [Real.rpow_natCast] using hst)
  change dilate s (src p u) =ᵐ[volume] dilate t (src p v) at he
  rw [← hst'] at he
  have hpre := (Measure.quasiMeasurePreserving_smul (volume : Measure (Space N)) hs.ne').ae_eq_comp he
  filter_upwards [hpre,hu.isSolution.2.1,hv.isSolution.2.1] with x hx hn hm
  change absPow p u (s⁻¹ • (s • x)) = absPow p v (s⁻¹ • (s • x)) at hx
  simp only [smul_smul, inv_mul_cancel₀ hs.ne', one_smul, absPow, abs_of_nonneg hn, abs_of_nonneg hm] at hx
  exact Real.rpow_left_injOn hp0.ne' hn hm hx

end Height036
end
end

section
noncomputable section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
namespace Height036
variable {N : ℕ} {α p q L : ℝ} {u v f : Profile N}

theorem act_congr_ae (α : ℝ) {f g : Profile N} (he : f =ᵐ[volume] g) :
    act α f = act α g :=
  integral_congr_ae (pairIntegrand_congr_ae he (rieszKernel N α))

def bestCoef (α p q : ℝ) (u : Profile N) :=
  interaction ⟨N,α,p,q⟩ u / (localEnergy ⟨N,α,p,q⟩ u)^(1+α/(N:ℝ))

lemma bestCoef_pos (hp : Parameters.IsAdmissible ⟨N,α,p,q⟩)
    (hu : IsGroundState ⟨N,α,p,q⟩ u) : 0 < bestCoef α p q u :=
  div_pos (hu.isPohozaevCompetitor.interaction_pos hp)
    (Real.rpow_pos_of_pos hu.localEnergy_pos _)

lemma bestCoef_same (hu : IsGroundState ⟨N,α,p,q⟩ u) (hv : IsGroundState ⟨N,α,p,q⟩ v) :
    bestCoef α p q u = bestCoef α p q v := by
  rw [bestCoef,bestCoef,hu.common_interaction hv,hu.common_localEnergy hv]

lemma ground_coefficient_ub (hu : IsGroundState ⟨N,α,p,q⟩ u) (hf : Candidate p q f) :
    act α f ≤ bestCoef α p q u * (charge p q f)^(1+α/(N:ℝ)) := by
  have hp := hu.isAdmissible
  have hN : 0 < (N:ℝ) := hp.N_pos_real
  obtain ⟨ha,hz⟩ := candidate_root_inner (α:=α) hp.p_pos hf
  obtain ⟨hi,hc⟩ := candidate_act_charge hp hf
  have he : costExponent ⟨N,α,p,q⟩ = 1+α/(N:ℝ) := by
    change ((N:ℝ)+α)/(N:ℝ) = _
    field_simp
  have hr := ground_ratio hu ha hz
  rw [he,Real.div_rpow (ha.localEnergy_pos hp hz).le hu.localEnergy_pos.le] at hr
  rw [hi,hc,bestCoef]
  exact hr.trans_eq (by ring)

lemma ground_ratio_linear (hu : IsGroundState ⟨N,α,p,q⟩ u) :
    interaction ⟨N,α,p,q⟩ u / localEnergy ⟨N,α,p,q⟩ u ≤ 2*p := by
  have hp : 0 < p := hu.isAdmissible.p_pos
  have hN : 0 < (N:ℝ) := hu.isAdmissible.N_pos_real
  have hα : 0 < α := hu.isAdmissible.alpha_pos
  have hI := hu.isPohozaevCompetitor.interaction_pos hu.isAdmissible
  have hc := hu.isPohozaevCompetitor.cost_balance
  change (N:ℝ) * localEnergy ⟨N,α,p,q⟩ u =
    ((N:ℝ)+α)*interaction ⟨N,α,p,q⟩ u/(2*p) at hc
  rw [div_le_iff₀ hu.localEnergy_pos]
  apply le_of_mul_le_mul_left _ hN
  have hc' := (eq_div_iff (by positivity : 2*p ≠ 0)).mp hc
  linarith only [hc',mul_pos hα hI]

lemma ground_stretch {b : ℝ} (hb : 0 < b) (hN : 0 < (N:ℝ)) :
    (b^(-(N:ℝ)⁻¹))^N = b⁻¹ := by
  rw [← Real.rpow_natCast,← Real.rpow_mul hb.le,neg_mul,inv_mul_cancel₀ hN.ne',
    Real.rpow_neg_one]

lemma ground_cost_scale {t : ℝ} (ht : 0 < t) (hN : 0 < (N:ℝ)) :
    t^((N:ℝ)+α) = (t^N)^(1+α/(N:ℝ)) := by
  rw [← Real.rpow_natCast,← Real.rpow_mul ht.le]
  congr 1
  field_simp

lemma ground_unit_key (hL : 1 ≤ L) (hu : IsGroundState ⟨N,α,p,q⟩ u)
    (hb : Bounds α p q L u) :
    act α (unit p u) = bestCoef α p q u * (charge p q (unit p u))^(1+α/(N:ℝ)) ∧
    bestCoef α p q u * (charge p q (unit p u))^(α/(N:ℝ)) ≤ 2*p*L := by
  let b := ∫ x, src p u x
  let t := b^(-(N:ℝ)⁻¹)
  have hL₀ := zero_lt_one.trans_le hL
  have hb₀ : 0 < b := (one_div_pos.mpr hL₀).trans_le hb.mass
  have ht : 0 < t := Real.rpow_pos_of_pos hb₀ _
  have hp : 0 < p := hu.isAdmissible.p_pos
  have hN : 0 < (N:ℝ) := hu.isAdmissible.N_pos_real
  have hα : 0 < α := hu.isAdmissible.alpha_pos
  have hβ := div_pos hα hN
  have hβ₁ : α/(N:ℝ) ≤ 1 := ((div_lt_one hN).mpr hu.isAdmissible.alpha_lt_N).le
  have hs : t^N ≤ L := by
    rw [show t^N=b⁻¹ from ground_stretch hb₀ hN]
    exact inv_le_of_inv_le₀ hL₀ (by rw [← one_div]; exact hb.mass)
  have hs' : (t^N)^(α/(N:ℝ)) ≤ L := calc
    _ ≤ L^(α/(N:ℝ)) := Real.rpow_le_rpow (pow_pos ht _).le hs hβ.le
    _ ≤ L^((1:ℝ)) := Real.rpow_le_rpow_of_exponent_le hL hβ₁
    _ = L := Real.rpow_one _
  have hu' : unit p u = src p (dilate t u) := rfl
  have hA := hu.isPohozaevCompetitor.1.dilate ht
  have hC := hu.localEnergy_pos
  rw [hu',act_src hu.isAdmissible hA,charge_src hp q α,interaction_dilate _ _ ht,
    localEnergy_dilate _ _ ht,bestCoef]
  change t^((N:ℝ)+α)*interaction ⟨N,α,p,q⟩ u = _ ∧ _
  constructor
  · rw [ground_cost_scale ht hN,Real.mul_rpow (pow_pos ht _).le hC.le]
    have hne := (Real.rpow_pos_of_pos hC (1+α/(N:ℝ))).ne'
    field_simp
  · rw [Real.mul_rpow (pow_pos ht _).le hC.le,Real.rpow_add hC,Real.rpow_one]
    refine le_trans ?_ (mul_le_mul (ground_ratio_linear hu) hs'
      (Real.rpow_pos_of_pos (pow_pos ht _) _).le (by positivity))
    have hne := (Real.rpow_pos_of_pos hC (α/(N:ℝ))).ne'
    exact le_of_eq (by field_simp)

theorem key_of_ground (hp : Parameters.IsAdmissible ⟨N,α,p,q⟩)
    {u : Profile N} (hu : IsGroundState ⟨N,α,p,q⟩ u) : Key N α p q := by
  refine ⟨bestCoef α p q u, bestCoef_pos hp hu, fun hf => ground_coefficient_ub hu hf, ?_⟩
  intro v L hL hv hb
  rw [bestCoef_same hu hv]
  exact ground_unit_key hL hv hb

end Height036
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Height036

namespace Strict

def target := fun (N : ℕ) (α p q : ℝ) =>
      let X := EuclideanSpace ℝ (Fin N);
      let K : X → ℝ := fun z => if z = 0 then 0 else
        Real.Gamma (((N : ℝ) - α) / 2) /
          (Real.pi ^ ((N : ℝ) / 2) * (2 : ℝ)^α * Real.Gamma (α/2)) * ‖z‖^(α - (N : ℝ));
      let potential : (X → ℝ) → X → ℝ := fun u x =>
        ∫ y : X, K (x-y) * |u y|^p;
      let D : (X → ℝ) → ℝ := fun u => ∫ x : X, potential u x * |u x|^p;
      let C : (X → ℝ) → ℝ := fun u =>
        (∫ x : X, |u x|^(2 : ℕ))/2 + (∫ x : X, |u x|^q)/q;
      let E : (X → ℝ) → ℝ := fun u => C u - D u / (2*p);
      let P : (X → ℝ) → ℝ := fun u => (N : ℝ)*C u - ((N : ℝ)+α)*D u/(2*p);
      let admissible : (X → ℝ) → Prop := fun u =>
        MeasureTheory.MemLp u 2 MeasureTheory.volume ∧ MeasureTheory.MemLp u (ENNReal.ofReal q) MeasureTheory.volume ∧
          ¬ (u =ᵐ[MeasureTheory.volume] (fun _ => 0)) ∧ P u = 0;
      let ground : (X → ℝ) → Prop := fun u =>
        admissible u ∧ (∀ᵐ x ∂MeasureTheory.volume, 0 ≤ u x) ∧
        (∀ᵐ x ∂MeasureTheory.volume, u x + (u x)^(q-1) = potential u x * (u x)^(p-1)) ∧
        (∀ w, admissible w → E u ≤ E w);
      ground

theorem ground_from_target {m : Parameters} (hm : m.IsAdmissible) {v : Profile m.N}
    (hu : target m.N m.alpha m.p m.q v) : IsGroundState m v := by
  obtain ⟨⟨h₂,hq,hn,hp⟩,hp₀,he,hl⟩ := hu
  refine ⟨hm,⟨⟨h₂,hq⟩,hp₀,hn,he⟩,⟨⟨h₂,hq⟩,hn,?_⟩,?_⟩
  · rw [pohozaev_eq_localEnergy]
    exact hp
  · rintro w ⟨⟨hw,hw'⟩,hn',hp'⟩
    rw [pohozaev_eq_localEnergy] at hp'
    exact hl w ⟨hw,hw',hn',hp'⟩

theorem target_of_ground {m : Parameters} {v : Profile m.N} (hv : IsGroundState m v) :
    target m.N m.alpha m.p m.q v := by
  obtain ⟨_,⟨⟨h2,hq⟩,hpos,hn,he⟩,⟨_,_,hP⟩,hmin⟩ := hv
  rw [pohozaev_eq_localEnergy] at hP
  refine ⟨⟨h2,hq,hn,hP⟩,hpos,he,?_⟩
  rintro w ⟨hw2,hwq,hwn,hwP⟩
  apply hmin w
  exact ⟨⟨hw2,hwq⟩,hwn,(pohozaev_eq_localEnergy m w).trans hwP⟩


theorem regime {N : ℕ} {α p q d Q : ℝ} (hN : 2 ≤ N) (hα : 0 < α) (hαN : α < (N:ℝ))
    (hd : d < 1-α/(N:ℝ)) (hQ : 4 < Q) (hp : 2-d < p) (hp' : p < 2) (hq : Q < q) :
    Parameters.IsAdmissible ⟨N,α,p,q⟩ := by
  have hn : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hn' : (0:ℝ) < N := by linarith
  change 1 ≤ N ∧ 0 < α ∧ α < (N:ℝ) ∧ ((N:ℝ)+α)/(N:ℝ) < p ∧
    2*(N:ℝ)*p/((N:ℝ)+α) < q
  refine ⟨by omega,hα,hαN,?_,?_⟩
  · rw [add_div,div_self hn'.ne']
    linarith
  · rw [div_lt_iff₀ (by positivity)]
    nlinarith only [mul_lt_mul_of_pos_left hp' hn',mul_lt_mul_of_pos_left (hQ.trans hq) hn',
      mul_pos hα (show 0 < q by linarith)]

theorem global_step {N : ℕ} {α p q : ℝ}
    (hex : ∀ {a : Parameters}, a.IsAdmissible → ∃ u : Profile a.N, IsGroundState a u)
    (ha : Parameters.IsAdmissible ⟨N,α,p,q⟩)
    (hw : ∀ u v : Profile N, IsGroundState ⟨N,α,p,q⟩ u → centered u →
      IsGroundState ⟨N,α,p,q⟩ v → centered v → u =ᵐ[volume] v) :
    (∃ u : Profile N, target N α p q u) ∧
    (∀ u v : Profile N, target N α p q u → target N α p q v →
      ∃ a : Space N, ∀ᵐ x ∂volume, u x = v (x-a)) := by
  obtain ⟨f,hf⟩ := hex ha
  refine ⟨⟨f,target_of_ground hf⟩,?_⟩
  intro u v hu hv
  exact translate_unique_of_center (a := ⟨N,α,p,q⟩) (fun {_ _} => hw _ _)
    (ground_from_target ha hu) (ground_from_target ha hv)

end Strict
end Height036
end
end

end Tf036Proof
