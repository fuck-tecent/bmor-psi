import Conjectures.Tfc.Tf030.Heights

namespace Tf030Proof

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
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Height036
variable {N : ℕ} {α p q c r s t a b C D γ L : ℝ} {u v : Profile N}
namespace UniformWork35

def width (N : ℕ) (α : ℝ) : ℝ := ((N:ℝ)-α)/(16*(N:ℝ))

structure Geo (N : ℕ) (α : ℝ) : Prop where
  hN : 2 ≤ N
  ha : 0 < α
  lt : α < (N:ℝ)

structure Zone (N : ℕ) (α p q : ℝ) : Prop extends Geo N α where
  hpδ : 2-width N α < p
  hp' : p < 2
  hq : 8+4*(N:ℝ)/α < q

abbrev Ground (α p q : ℝ) (u : Profile N) := IsGroundState ⟨N,α,p,q⟩ u
abbrev Pot (α p q : ℝ) (u : Profile N) := potential ⟨N,α,p,q⟩ u
def mom (q : ℝ) (u : Profile N) := massL2 u + localLq q u
def charge (α : ℝ) (p : ℝ) (u : Profile N) (x y : Space N) :=
  rieszKernel N α (x-y)*src p u y

theorem Geo.dim (h : Geo N α) : 1 ≤ N := le_trans (by decide) h.hN
theorem Geo.dim2 (h : Geo N α) : (2:ℝ) ≤ N := by exact_mod_cast h.hN
theorem Geo.n (h : Geo N α) : (0:ℝ) < N := by linarith [h.dim2]
theorem Geo.wp (h : Geo N α) : 0 < width N α :=
  div_pos (sub_pos.mpr h.lt) (mul_pos (by norm_num) h.n)
theorem Geo.wu (h : Geo N α) : width N α ≤ 1/16 := by
  rw [width,div_le_iff₀ (mul_pos (by norm_num) h.n)]
  linarith [h.ha]
theorem Geo.wn (h : Geo N α) : width N α * (N:ℝ) = ((N:ℝ)-α)/16 := by
  have hn := h.n.ne'
  unfold width
  field_simp
theorem Geo.coeff (h : Geo N α) : 0 < rieszConstant N α :=
  rieszConstant_pos h.ha h.lt

theorem Zone.hp (h : Zone N α p q) : 2-1/16 < p := by linarith [h.hpδ,h.wu]
theorem Zone.ppos (h : Zone N α p q) : 0 < p := by linarith [h.hp]
theorem Zone.q8 (h : Zone N α p q) : 8 < q := by
  have hα := h.ha
  have hn := h.n
  linarith [h.hq,show 0 < 4*(N:ℝ)/α by positivity]
theorem Zone.qpos (h : Zone N α p q) : 0 < q := by linarith [h.q8]

theorem mom_pos (hu : Ground α p q u) : 0 < mom q u := by
  exact add_pos_of_pos_of_nonneg (hu.isSolution.1.massL2_pos hu.isSolution.2.2.1)
    (localLq_nonneg q u)

theorem mom_i (hu : Ground α p q u) :
    Integrable (fun x => |u x|^2 + |u x|^q) volume :=
  hu.isSolution.1.massL2_integrable.add (hu.isSolution.1.localLq_integrable hu.isAdmissible.q_pos)

theorem mom_eq (hu : Ground α p q u) :
    (∫ x, |u x|^2 + |u x|^q) = mom q u := by
  have hf : Integrable (fun x => |u x|^2) volume := hu.isSolution.1.massL2_integrable
  have hg : Integrable (fun x => |u x|^q) volume :=
    hu.isSolution.1.localLq_integrable hu.isAdmissible.q_pos
  rw [integral_add hf hg]
  rfl

theorem ground_relation (h : Zone N α p q) (hu : Ground α p q u) :
    4 * width N α * massL2 u ≤ localLq q u ∧ localLq q u ≤ 2*massL2 u := by
  have hD := hu.isPohozaevCompetitor.cost_balance
  rw [hu.isSolution.nehari hu.isAdmissible] at hD
  change (N:ℝ)*(massL2 u/2+localLq q u/q) =
    ((N:ℝ)+α)*(massL2 u + localLq q u)/(2*p) at hD
  rw [eq_div_iff (ne_of_gt (show 0 < 2*p by linarith [h.ppos]))] at hD
  have he : ((N:ℝ)*p-(N:ℝ)-α)*massL2 u =
      ((N:ℝ)+α-2*(N:ℝ)*p/q)*localLq q u := by
    linear_combination hD
  have hn := h.n
  have h₁ : 8*(width N α * (N:ℝ)) ≤ (N:ℝ)*p-(N:ℝ)-α := by
    linarith [h.wn,mul_lt_mul_of_pos_right h.hpδ hn,h.lt]
  have h₂ : (N:ℝ)*p-(N:ℝ)-α ≤ (N:ℝ) := by nlinarith [h.hp',h.ha]
  have h₃ : (N:ℝ)/2 ≤ (N:ℝ)+α-2*(N:ℝ)*p/q := by
    have h₄ : 2*(N:ℝ)*p/q ≤ (N:ℝ)/2 :=
      (div_le_iff₀ h.qpos).mpr (by nlinarith [h.q8,h.hp'])
    linarith [h.ha]
  have h₄ : (N:ℝ)+α-2*(N:ℝ)*p/q ≤ 2*(N:ℝ) := by
    have hp := h.ppos
    have hq := h.qpos
    linarith [h.lt,show 0 < 2*(N:ℝ)*p/q by positivity]
  have hA := massL2_nonneg u
  have hB := localLq_nonneg q u
  constructor
  · apply le_of_mul_le_mul_left _ hn
    linarith only [he,mul_le_mul_of_nonneg_right h₁ hA,mul_le_mul_of_nonneg_right h₄ hB]
  · apply le_of_mul_le_mul_left _ hn
    linarith only [he,mul_le_mul_of_nonneg_right h₂ hA,mul_le_mul_of_nonneg_right h₃ hB]

theorem component_lb (h : Zone N α p q) (hu : Ground α p q u) :
    width N α * mom q u ≤ massL2 u ∧ width N α * mom q u ≤ localLq q u := by
  obtain ⟨h₁,h₂⟩ := ground_relation h hu
  unfold mom
  have ha := massL2_nonneg u
  have hb := localLq_nonneg q u
  constructor
  · linarith [mul_le_mul_of_nonneg_right h.wu (add_nonneg ha hb)]
  · linarith [mul_le_mul_of_nonneg_right h.wu hb]

end UniformWork35
end Height036
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Height036
variable {N : ℕ} {α p q c r s t a b C D γ L : ℝ} {u v : Profile N}
namespace UniformWork35

variable {β : ℝ} {f : Profile N}
def localPiece (β : ℝ) (y : Space N) : ℝ :=
  (ball (0:Space N) 12).indicator (fun z => ‖z‖ ^ (-β)) y

def farPiece (β : ℝ) (y : Space N) : ℝ :=
  (Ioi (1:ℝ)).indicator (fun z => z ^ (-β)) ‖y‖

theorem localPiece_int (hN : 1 ≤ N) (hb : β < (N:ℝ)) :
    Integrable (localPiece (N:=N) β) volume := by
  apply (integrable_indicator_iff measurableSet_ball).mpr
  refine integrableOn_ball_of_norm_le_rpow (C := (1:ℝ)) (α := β)
    (by simpa only [finrank_euclideanSpace_fin] using hN)
    (by simpa only [finrank_euclideanSpace_fin] using hb)
    (.of_forall ?_) (measurable_norm.pow_const _).aestronglyMeasurable
  intro y
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),one_mul]

theorem farPiece_int (hN : 1 ≤ N) (hb : (N:ℝ) < β) :
    Integrable (farPiece (N:=N) β) volume := by
  let _ : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  apply (integrable_fun_norm_addHaar (f := (Ioi (1:ℝ)).indicator (fun z => z ^ (-β)))
    (volume : Measure (Space N))).mpr
  rw [finrank_euclideanSpace_fin]
  have hi : IntegrableOn (fun y : ℝ => y ^ ((N:ℝ)-1-β)) (Ioi 1) volume :=
    (integrableOn_Ioi_rpow_iff zero_lt_one).mpr (by linarith)
  have hi' := (integrable_indicator_iff measurableSet_Ioi).mpr hi
  refine hi'.integrableOn.congr_fun ?_ measurableSet_Ioi
  intro y hy
  simp only [smul_eq_mul]
  by_cases h : y ∈ Ioi (1:ℝ)
  · rw [indicator_of_mem h,indicator_of_mem h,← Real.rpow_natCast,
      ← Real.rpow_add (mem_Ioi.mp hy), Nat.cast_sub hN,Nat.cast_one,sub_eq_add_neg _ β]
  · simp only [indicator_of_notMem h, mul_zero]

theorem localPiece_nn (β : ℝ) (y : Space N) : 0 ≤ localPiece β y :=
  Set.indicator_nonneg (fun z _ => Real.rpow_nonneg (norm_nonneg z) _) y

theorem farPiece_nn (β : ℝ) (y : Space N) : 0 ≤ farPiece β y := by
  apply Set.indicator_nonneg _ ‖y‖
  exact fun z hz => Real.rpow_nonneg (zero_le_one.trans (mem_Ioi.mp hz).le) _

def capFactor (β : ℝ) := (1/2:ℝ)^(-β)

theorem capFactor_pos (β : ℝ) : 0 < capFactor β := by unfold capFactor; positivity


def blow (r : ℝ) (f : Profile N) (x : Space N) := f (r⁻¹ • x)

theorem blow_int (hr : 0 < r) (hf : Integrable f volume) :
    Integrable (blow r f) volume :=
  (integrable_comp_smul_iff volume f (inv_ne_zero hr.ne')).mpr hf

theorem blow_integral (hr : 0 < r) (f : Profile N) :
    (∫ x, blow r f x) = r^(N:ℝ) * ∫ x, f x := by
  unfold blow
  rw [Measure.integral_comp_inv_smul_of_nonneg volume _ hr.le,finrank_euclideanSpace_fin,
    Real.rpow_natCast,smul_eq_mul]

theorem blow_norm (hr : 0 < r) (x : Space N) : ‖r⁻¹ • x‖ = ‖x‖/r := by
  rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hr).le,div_eq_mul_inv,mul_comm]

theorem blow_local (hr : 0 < r) {x : Space N} (hx : ‖x‖ < 12*r) (β : ℝ) :
    ‖x‖^(-β) = r^(-β) * blow r (localPiece β) x := by
  have h : r⁻¹ • x ∈ ball (0:Space N) 12 :=
    mem_ball_zero_iff.mpr (by rw [blow_norm hr];exact (div_lt_iff₀ hr).mpr hx)
  rw [blow,localPiece,indicator_of_mem h,blow_norm hr,
    ← Real.mul_rpow hr.le (div_nonneg (norm_nonneg _) hr.le),mul_div_cancel₀ _ hr.ne']

theorem blow_far (hr : 0 < r) {x : Space N} (hx : r < ‖x‖) (β : ℝ) :
    ‖x‖^(-β) = r^(-β) * blow r (farPiece β) x := by
  have h : ‖r⁻¹ • x‖ ∈ Ioi (1:ℝ) :=
    mem_Ioi.mpr (by rw [blow_norm hr];exact (one_lt_div hr).mpr hx)
  rw [blow,farPiece,indicator_of_mem h,blow_norm hr,
    ← Real.mul_rpow hr.le (div_nonneg (norm_nonneg _) hr.le),mul_div_cancel₀ _ hr.ne']


theorem inv_weight (hc : 0 < c) (hb : 0 ≤ b) (ha : 0 ≤ a) (hs : 0 < s) :
    a*b ≤ c*a^(1+1/s) + c^(-s)*b^(1+s) := by
  have h₁ : 0 ≤ c*a^(1+1/s) := by positivity
  have h₂ : 0 ≤ c^(-s)*b^(1+s) := by positivity
  by_cases he : b ≤ c*a^(1/s)
  · refine le_trans ?_ (le_add_of_nonneg_right h₂)
    rw [Real.rpow_add_of_nonneg ha zero_le_one (by positivity),Real.rpow_one,mul_left_comm]
    exact mul_le_mul_of_nonneg_left he ha
  · have h : a^(1/s) ≤ b/c := (le_div_iff₀ hc).mpr (by rw [mul_comm];exact (not_le.mp he).le)
    have h' := Real.rpow_le_rpow (Real.rpow_nonneg ha _) h hs.le
    rw [one_div,Real.rpow_inv_rpow ha hs.ne',Real.div_rpow hb hc.le] at h'
    refine le_trans ?_ (le_add_of_nonneg_left h₁)
    rw [Real.rpow_add_of_nonneg hb zero_le_one hs.le,Real.rpow_one,Real.rpow_neg hc.le]
    exact (mul_le_mul_of_nonneg_right h' hb).trans_eq (by rw [div_eq_mul_inv];ring)

theorem power_bound (hx : 0 ≤ a) (hlo : 2 ≤ s) (hhi : s ≤ q) :
    a^s ≤ a^2 + a^q := by
  by_cases hz : a = 0
  · rw [hz,Real.zero_rpow (by linarith : s ≠ 0),Real.zero_rpow (by linarith : q ≠ 0)]
    norm_num
  rcases le_total a 1 with h|h
  · refine le_trans ?_ (le_add_of_nonneg_right (Real.rpow_nonneg hx _))
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne hx (Ne.symm hz)) h hlo
  exact (Real.rpow_le_rpow_of_exponent_le h hhi).trans (le_add_of_nonneg_left (sq_nonneg _))

def nearK (N : ℕ) (α : ℝ) := 2*(N:ℝ)/α
def nearExp (N : ℕ) (α : ℝ) := ((N:ℝ)-α)*(1+1/nearK N α)
def farK (N : ℕ) (α : ℝ) := 8*width N α
def farExp (N : ℕ) (α : ℝ) := ((N:ℝ)-α)*(1+1/farK N α)

theorem farK_pos (h : Geo N α) : 0 < farK N α := mul_pos (by norm_num) h.wp

theorem farExp_eq (h : Geo N α) : farExp N α = ((N:ℝ)-α) + 2*(N:ℝ) := by
  rw [farExp,mul_add,mul_one,mul_one_div,add_right_inj,div_eq_iff (farK_pos h).ne']
  unfold farK
  linarith [h.wn]

theorem k_ge (h : Geo N α) : 1 ≤ nearK N α := by
  rw [nearK,le_div_iff₀ h.ha]
  linarith [h.lt,h.n]

theorem nearExp_lt (h : Geo N α) : nearExp N α < (N:ℝ) := by
  have hk : 0 < nearK N α := zero_lt_one.trans_le (k_ge h)
  unfold nearExp
  rw [mul_add,mul_one,mul_one_div]
  have hi : ((N:ℝ)-α)/nearK N α < α := by
    rw [div_lt_iff₀ hk,nearK,mul_div_cancel₀ _ h.ha.ne']
    linarith [h.ha,h.n]
  linarith

theorem farExp_gt (h : Geo N α) : (N:ℝ) < farExp N α := by
  rw [farExp_eq h]
  linarith [h.lt,h.n]

theorem near_power (h : Zone N α p q) (x : Space N) (u : Profile N) :
    (src p u x)^(1+nearK N α) ≤ |u x|^2 + |u x|^q := by
  rw [src,absPow,← Real.rpow_mul (abs_nonneg _)]
  have hk := k_ge h.toGeo
  apply power_bound (abs_nonneg _)
  · nlinarith [h.hp]
  · have hq : 8+2*nearK N α < q := by
      rw [nearK,show (2:ℝ)*(2*(N:ℝ)/α) = 4*(N:ℝ)/α by ring]; exact h.hq
    nlinarith [h.hp']

theorem far_power (h : Zone N α p q) (x : Space N) (u : Profile N) :
    (src p u x)^(1+farK N α) ≤ |u x|^2 + |u x|^q := by
  rw [src,absPow,← Real.rpow_mul (abs_nonneg _)]
  apply power_bound (abs_nonneg _)
  · unfold farK
    linarith [h.hpδ,mul_lt_mul_of_pos_right h.hp h.wp,h.wp]
  · unfold farK
    linarith [h.hp',h.q8,mul_lt_mul_of_pos_right h.hp' h.wp,h.wu]

theorem src_nn (p : ℝ) (u : Profile N) (x : Space N) : 0 ≤ src p u x :=
  Real.rpow_nonneg (abs_nonneg _) _

end UniformWork35
end Height036
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Height030
variable {β d n k ℓ L U C D a b c r s t γ : ℝ} {f g : Profile 2}

def rad (x : Space 2) : ℝ := max 1 ‖x‖
def field (β : ℝ) (f : Profile 2) (x : Space 2) : ℝ :=
  ∫ y, ‖x-y‖^(-(2*β)) * f y

structure Window (L U β d n k : ℝ) : Prop where
  lo : 2 < L
  hi : L ≤ U
  bp : 0 < β
  bu : β ≤ 1/16
  dp : 0 < d
  dl : L ≤ β / d
  du : β / d ≤ U
  nl : 1 + 1/U ≤ n
  nu : n ≤ U
  kl : β/U ≤ k
  ku : k ≤ U*β

structure Normal (U β d n k ℓ : ℝ) (f : Profile 2) : Prop where
  pos : ∀ᵐ x ∂volume, 0 < f x
  center : Height036.centered f
  meas : AEStronglyMeasurable f volume
  low_int : Integrable (fun x => f x^(1+d)) volume
  high_int : Integrable (fun x => f x^(1+n)) volume
  low : (∫ x, f x^(1+d)) = 1
  high : (∫ x, f x^(1+n)) = 1
  eqn : ∀ᵐ x ∂volume, field β f x = ℓ * (f x^d + k*f x^n)
  floor : 1 ≤ (1+U*β)*ℓ

structure Tails (C β d : ℝ) (f : Profile 2) : Prop where
  int : Integrable f volume
  mass : 1/C ≤ ∫ x, f x
  mass_le : (∫ x, f x) ≤ C
  rows : ∀ᵐ x ∂volume, 1/C ≤ f x * rad x^(2*(β/d)) ∧ f x * rad x^(2*(β/d)) ≤ C

def TailResult : Prop :=
  ∀ {L U : ℝ}, 2 < L → L ≤ U →
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {β d n k ℓ : ℝ} {f : Profile 2},
      Window L U β d n k → Normal U β d n k ℓ f → Tails C β d f

end Height030
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Height030
variable {β d n k ℓ L U C D a b c r s t γ : ℝ} {f g : Profile 2}
open Height036.UniformWork35

theorem Window.up (h : Window L U β d n k) : 0 < U := by linarith [h.lo,h.hi]
theorem Window.dβ (h : Window L U β d n k) : d ≤ β := by
  have h₁ := (le_div_iff₀ h.dp).mp h.dl
  linarith [mul_lt_mul_of_pos_right h.lo h.dp,h.dp]
theorem Window.d1 (h : Window L U β d n k) : d ≤ 1 := by linarith [h.dβ,h.bu]
theorem Window.n1 (h : Window L U β d n k) : 1 < n := by
  linarith [h.nl,one_div_pos.mpr h.up]
theorem Window.kp (h : Window L U β d n k) : 0 < k := (div_pos h.bp h.up).trans_le h.kl
theorem Window.lp (h : Window L U β d n k) (hf : Normal U β d n k ℓ f) : 0 < ℓ :=
  pos_of_mul_pos_right (zero_lt_one.trans_le hf.floor) (by
    have hu := h.up
    have hb := h.bp
    positivity)

theorem rad_one (x : Space 2) : 1 ≤ rad x := le_max_left _ _
theorem rad_pos (x : Space 2) : 0 < rad x := zero_lt_one.trans_le (rad_one x)
theorem rad_meas : Measurable rad := measurable_const.max measurable_norm
theorem rad_sub (x y : Space 2) : ‖x-y‖ ≤ 2*rad x*rad y := by
  have hx := rad_one x
  have hy := rad_one y
  refine (norm_sub_le x y).trans ?_
  have h := le_mul_of_one_le_right (rad_pos x).le hy
  have h' := le_mul_of_one_le_left (rad_pos y).le hx
  linarith [show ‖x‖ ≤ rad x from le_max_right _ _,show ‖y‖ ≤ rad y from le_max_right _ _]

theorem rev_int (x : Space 2) (hf : Integrable f volume) :
    Integrable (fun y => f (x-y)) volume := by
  have h := (Measure.measurePreserving_neg (volume : Measure (Space 2))).comp
    (measurePreserving_sub_right volume x)
  simpa only [Function.comp_def,neg_sub] using h.integrable_comp_of_integrable hf

def shield (r : ℝ) (x : Space 2) : ℝ := rad x ^ (-r)
theorem shield_nn (r : ℝ) (x : Space 2) : 0 ≤ shield r x :=
  Real.rpow_nonneg (rad_pos x).le _

theorem shield_int (hr : 2 < r) : Integrable (shield r) volume := by
  have hi := localPiece_int (show 1 ≤ 2 by decide) (by norm_num : (0:ℝ)<↑(2:ℕ))
  have hj := farPiece_int (show 1 ≤ 2 by decide) (show (↑(2:ℕ):ℝ)<r by simpa)
  apply (hi.add hj).mono' (rad_meas.pow_const (-r)).aestronglyMeasurable
  refine Eventually.of_forall fun y => ?_
  change ‖shield r y‖ ≤ localPiece 0 y + farPiece r y
  rw [Real.norm_of_nonneg (shield_nn _ _)]
  by_cases h : ‖y‖ ≤ 1
  · have h' : ‖y‖ < 12 := by linarith
    refine le_trans ?_ (le_add_of_nonneg_right (farPiece_nn _ y))
    rw [shield,rad,max_eq_left h,Real.one_rpow,localPiece,
      indicator_of_mem (mem_ball_zero_iff.mpr h'),neg_zero,Real.rpow_zero]
  refine le_trans ?_ (le_add_of_nonneg_left (localPiece_nn _ y))
  rw [shield,rad,max_eq_right (not_le.mp h).le,farPiece,
    indicator_of_mem (mem_Ioi.mpr (not_le.mp h))]

end Height030
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Height030
variable {β d n k ℓ L U C D a b c r s t γ : ℝ} {f g : Profile 2}
open Height036.UniformWork35

theorem small_rpow {x : ℝ} (hx : 0 ≤ x) (hd : 0 ≤ d) (hd1 : d ≤ 1) :
    x^d ≤ 1+d*x := by
  have h := Real.geom_mean_le_arith_mean2_weighted hd (sub_nonneg.mpr hd1)
    hx zero_le_one (by ring)
  rw [Real.one_rpow,mul_one] at h
  linarith

theorem sharp_young (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 < d) :
    a*b ≤ b^(1+d)+d*a^(1+1/d) := by
  have hn : 0 < 1+d := by positivity
  have hj : 0 < 1+1/d := by positivity
  have h := Real.geom_mean_le_arith_mean2_weighted (inv_pos.mpr hj).le
    (inv_pos.mpr hn).le (Real.rpow_nonneg ha (1+1/d)) (Real.rpow_nonneg hb (1+d))
    (by field_simp;ring)
  rw [Real.rpow_rpow_inv ha hj.ne',Real.rpow_rpow_inv hb hn.ne'] at h
  refine h.trans (le_trans (add_le_add
    (mul_le_mul_of_nonneg_right (show (1+1/d)⁻¹ ≤ d by
      rw [inv_le_iff_one_le_mul₀ hj]
      field_simp
      linarith) (by positivity))
    (mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀
      (le_add_of_nonneg_right hd.le)) (by positivity))) ?_)
  rw [one_mul,add_comm]

theorem missing_mass (ha : 0 < a) (hd : 0 < d) (hg : 0 < γ) :
    a ≤ a^(1+d)+d/γ*a^(1-γ) := by
  have ht : 0 < γ+d := by positivity
  have h := Real.geom_mean_le_arith_mean2_weighted (div_pos hg ht).le (div_pos hd ht).le
    (Real.rpow_nonneg ha.le (1+d)) (Real.rpow_nonneg ha.le (1-γ)) (by field_simp)
  rw [← Real.rpow_mul ha.le,← Real.rpow_mul ha.le,← Real.rpow_add ha,
    show (1+d)*(γ/(γ+d))+(1-γ)*(d/(γ+d))=1 by field_simp;ring,Real.rpow_one] at h
  exact h.trans (add_le_add
    (mul_le_of_le_one_left (by positivity) ((div_le_one ht).mpr (by linarith)))
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hd.le hg (by linarith))
      (by positivity)))

theorem sharp_row (h : Window L U β d n k) {x : Space 2} (ha : 0 ≤ a) :
    shield (2*β) x * a ≤ a^(1+d)+β*shield 4 x := by
  have hm := (le_div_iff₀ h.dp).mp h.dl
  have hw : 4 ≤ 2*β*(1+1/d) := by
    rw [mul_add,mul_one,mul_one_div,← sub_le_iff_le_add',le_div_iff₀ h.dp]
    nlinarith [h.lo,h.bp,h.dp]
  have hs : shield (2*β) x ^ (1+1/d) ≤ shield 4 x := by
    rw [shield,← Real.rpow_mul (rad_pos _).le,shield]
    exact Real.rpow_le_rpow_of_exponent_le (rad_one _) (by linarith)
  exact (sharp_young (shield_nn _ x) ha h.dp).trans
    (add_le_add le_rfl (mul_le_mul h.dβ hs (Real.rpow_nonneg (shield_nn _ _) _) h.bp.le))

end Height030
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Height030
variable {β d n k ℓ L U C D a b c r s t γ : ℝ} {f g : Profile 2}
open Height036.UniformWork35

def cone (z : Space 2) : ℝ :=
  (ball (0 : Space 2) 1).indicator (fun y => ‖y‖ ^ (-(1/4:ℝ))) z
theorem cone_meas : Measurable cone :=
  (measurable_norm.pow_const _).indicator measurableSet_ball
theorem cone_nn (z : Space 2) : 0 ≤ cone z :=
  Set.indicator_nonneg (fun y _ => Real.rpow_nonneg (norm_nonneg y) _) z
theorem cone_le (z : Space 2) : cone z ≤ localPiece (1/4) z := by
  by_cases h : ‖z‖ < 1
  · rw [cone,localPiece,indicator_of_mem (mem_ball_zero_iff.mpr h),
      indicator_of_mem (mem_ball_zero_iff.mpr (by linarith : ‖z‖ < 12))]
  rw [cone,indicator_of_notMem (mt mem_ball_zero_iff.mp h)]
  exact localPiece_nn _ _

theorem cone_sq (z : Space 2) : cone z ^ 2 ≤ localPiece (1/2) z := by
  by_cases h : ‖z‖ < 1
  · rw [cone,localPiece,indicator_of_mem (mem_ball_zero_iff.mpr h),
      indicator_of_mem (mem_ball_zero_iff.mpr (by linarith : ‖z‖ < 12)),
      ← Real.rpow_mul_natCast (norm_nonneg _),show -(1/4:ℝ)*↑(2:ℕ) = -(1/2) by norm_num]
  rw [cone,indicator_of_notMem (mt mem_ball_zero_iff.mp h),zero_pow (by decide : (2:ℕ) ≠ 0)]
  exact localPiece_nn _ _

theorem cone_cover (h : Window L U β d n k) (z : Space 2) :
    ‖z‖^(-(2*β)) ≤ shield (2*β) z + 8*β*cone z := by
  by_cases hz : ‖z‖ < 1
  · rw [cone,indicator_of_mem (mem_ball_zero_iff.mpr hz),shield,rad,max_eq_left hz.le, Real.one_rpow]
    have hw := small_rpow (Real.rpow_nonneg (norm_nonneg z) (-(1/4:ℝ)))
      (show 0 ≤ 8*β by linarith [h.bp]) (by linarith [h.bu])
    rw [← Real.rpow_mul (norm_nonneg _),show -(1/4:ℝ)*(8*β) = -(2*β) by ring] at hw
    exact hw
  rw [cone,indicator_of_notMem (mt mem_ball_zero_iff.mp hz),mul_zero,add_zero,
    shield,rad,max_eq_right (not_lt.mp hz)]

theorem scaled_cover (h : Window L U β d n k) (hr : 0 < r) (z : Space 2) :
    r^(2*β) * ‖z‖^(-(2*β)) ≤ blow r (shield (2*β)) z + 8*β*blow r cone z := by
  have hw := cone_cover h (r⁻¹ • z)
  rw [blow_norm hr,Real.div_rpow (norm_nonneg _) hr.le,
    Real.rpow_neg hr.le,div_inv_eq_mul,mul_comm] at hw
  exact hw

end Height030
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Height030
variable {β d n k ℓ L U C D a b c r s t γ : ℝ} {f g : Profile 2}
open Height036.UniformWork35

theorem reverse_order (hc : Height036.centered f) :
    ∀ᵐ x ∂volume, ∀ᵐ y ∂volume, ‖y‖ ≤ ‖x‖ → f x ≤ f y := by
  obtain ⟨F,hF,he⟩ := hc
  filter_upwards [he] with x hx
  filter_upwards [he] with y hy
  intro hxy
  rw [hx,hy]
  exact hF (mem_Ici.mpr (norm_nonneg y)) (mem_Ici.mpr (norm_nonneg x)) hxy

theorem radius_mass (hc : Height036.centered f) (hf : ∀ᵐ x ∂volume, 0 < f x)
    (ha : 0 ≤ a) (hi : Integrable (fun x => f x^a) volume)
    (hm : (∫ x, f x^a) ≤ C) :
    ∀ᵐ x ∂volume, ∀ r : ℝ, 0 < r → r ≤ ‖x‖ →
      f x^a * r^2 ≤ C / unitVolume 2 := by
  filter_upwards [reverse_order hc,hf] with x hx hp
  intro r hr hh
  let v := ball (0:Space 2) r
  have hl : Integrable (v.indicator (fun _ => (1:ℝ))) volume :=
    (integrable_indicator_iff measurableSet_ball).mpr (integrableOn_const measure_ball_lt_top.ne)
  have he : f x^a * (∫ y, v.indicator (fun _ => (1:ℝ)) y) ≤ C := by
    rw [← integral_const_mul]
    refine le_trans (integral_mono_ae (hl.const_mul _) hi ?_) hm
    filter_upwards [hx,hf] with y hy hy'
    by_cases h : y ∈ v
    · rw [indicator_of_mem h,mul_one]
      exact Real.rpow_le_rpow hp.le (hy ((mem_ball_zero_iff.mp h).le.trans hh)) ha
    rw [indicator_of_notMem h,mul_zero]
    exact Real.rpow_nonneg hy'.le _
  have hv : (∫ y, v.indicator (fun _ => (1:ℝ)) y) = r^2 * unitVolume 2 := by
    change (∫ y, (ball (0:Space 2) r).indicator (1:Profile 2) y) = _
    rw [integral_indicator_one measurableSet_ball]
    exact ball_real_eq hr
  rw [hv,← mul_assoc] at he
  exact (le_div_iff₀ (unitVolume_pos _)).mpr he

def RowCap (f : Profile 2) (D γ : ℝ) : Prop :=
  ∀ᵐ y ∂volume, ∀ r : ℝ, 1 ≤ r → r ≤ ‖y‖ → f y * r^2 ≤ D*r^γ

def rawCap := 1+1/unitVolume 2
theorem rawCap_pos : 0 < rawCap := by
  exact add_pos zero_lt_one (one_div_pos.mpr (unitVolume_pos _))

theorem rough_cap (h : Window L U β d n k) (hf : Normal U β d n k ℓ f) :
    RowCap f rawCap (2*d) := by
  have hd := h.dp
  have h1 : 0 < 1+d := by positivity
  filter_upwards [radius_mass hf.center hf.pos h1.le hf.low_int hf.low.le,hf.pos] with y hy hp
  intro r hr hry
  have hr' := zero_lt_one.trans_le hr
  have ht := Real.rpow_le_rpow (by positivity) (hy r hr' hry) (inv_pos.mpr h1).le
  rw [Real.mul_rpow (by positivity) (by positivity),Real.rpow_rpow_inv hp.le h1.ne',
    ← Real.rpow_two,← Real.rpow_mul hr'.le] at ht
  have hx : 0 < 1/unitVolume 2 := one_div_pos.mpr (unitVolume_pos _)
  have hu : (1/unitVolume 2)^((1+d)⁻¹) ≤ rawCap := by
    unfold rawCap
    rcases le_total (1/unitVolume 2) 1 with h'|h'
    · exact (Real.rpow_le_one hx.le h' (by positivity)).trans (le_add_of_nonneg_right hx.le)
    exact (Real.rpow_le_self_of_one_le h' (inv_le_one_of_one_le₀ (by linarith))).trans
      (le_add_of_nonneg_left zero_le_one)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (ht.trans hu) (by positivity))
  rw [mul_assoc,← Real.rpow_add hr',← Real.rpow_two]
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr ?_) hp.le
  rw [← div_eq_mul_inv,← sub_le_iff_le_add,le_div_iff₀ h1]
  nlinarith [sq_nonneg d]

theorem refined_cap (hf : Normal U β d n k ℓ f) (hi : Integrable f volume)
    (hm : (∫ y, f y) ≤ C) : RowCap f (C/unitVolume 2) 0 := by
  have hw := radius_mass hf.center hf.pos (show (0:ℝ) ≤ 1 from zero_le_one)
    (by simpa only [Real.rpow_one] using hi) (by simpa only [Real.rpow_one] using hm)
  simp only [Real.rpow_one] at hw
  filter_upwards [hw] with y hy
  intro r hr hry
  rw [Real.rpow_zero,mul_one]
  exact hy _ (zero_lt_one.trans_le hr) hry

end Height030
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Height030
variable {β d n k ℓ L U C D a b c r s t γ : ℝ} {f g : Profile 2}
open Height036.UniformWork35

def surcharge (D : ℝ) := (∫ z : Space 2, localPiece (1/2) z) + 2 +
  D * (∫ z : Space 2, localPiece (1/4) z)

theorem surcharge_nn (hD : 0 ≤ D) : 0 ≤ surcharge D := by
  exact add_nonneg (add_nonneg (integral_nonneg (localPiece_nn _)) (by norm_num))
    (mul_nonneg hD (integral_nonneg (localPiece_nn _)))

def spike (r : ℝ) (x : Space 2) (f : Profile 2) (y : Space 2) :=
  blow r cone (x-y) * f y

theorem spike_le (h : Window L U β d n k) {x : Space 2} {a : ℝ} (ha : 0 < a) :
    cone x * a ≤ localPiece (1/2) x + (a^(1+d) + a^(1+n)) := by
  have he : a^2 ≤ a^(1+d) + a^(1+n) := by
    rw [← Real.rpow_two]
    rcases le_total a 1 with h₁|h₁
    · exact (Real.rpow_le_rpow_of_exponent_ge ha h₁ (by linarith [h.d1])).trans
        (le_add_of_nonneg_right (by positivity))
    exact (Real.rpow_le_rpow_of_exponent_le h₁ (by linarith [h.n1])).trans
      (le_add_of_nonneg_left (by positivity))
  linarith [cone_sq x,sq_nonneg (cone x-a),mul_nonneg (cone_nn x) ha.le]

theorem spike_bound (h : Window L U β d n k) (hf : Normal U β d n k ℓ f)
    (hD : 0 ≤ D) (hcap : RowCap f D γ) {x : Space 2}
    (hr : 1 ≤ r) (hx : r=1 ∨ 2*r ≤ ‖x‖) :
    Integrable (spike r x f) volume ∧
    (∫ y, spike r x f y) ≤ surcharge D * r^γ := by
  have hp := zero_lt_one.trans_le hr
  have hm : AEStronglyMeasurable (spike r x f) volume := by
    have hs : Measurable (fun y : Space 2 => r⁻¹ • (x-y)) := by fun_prop
    exact (cone_meas.comp hs).aestronglyMeasurable.mul hf.meas
  have hn : 0 ≤ᵐ[volume] spike r x f := by
    filter_upwards [hf.pos] with y hy
    exact mul_nonneg (cone_nn _) hy.le
  rcases hx with rfl|hx
  · have hi := rev_int x (localPiece_int (show 1 ≤ 2 by decide) (by norm_num : (1/2:ℝ)<↑(2:ℕ)))
    have hj : Integrable (fun y => f y^(1+d)+f y^(1+n)) volume := hf.low_int.add hf.high_int
    have hc : ∀ᵐ y ∂volume, spike 1 x f y ≤
        localPiece (1/2) (x-y) + (f y^(1+d)+f y^(1+n)) := by
      filter_upwards [hf.pos] with y hy
      simpa only [spike,blow,inv_one,one_smul] using (spike_le (x:=x-y) h hy)
    have hh : Integrable (spike 1 x f) volume := by
      apply (hi.add hj).mono' hm
      filter_upwards [hc,hn] with y hy hy'
      rw [Real.norm_of_nonneg hy']
      exact hy
    refine ⟨hh,(integral_mono_ae hh (hi.add hj) hc).trans ?_⟩
    simp only [Pi.add_apply]
    rw [integral_add hi hj,integral_add hf.low_int hf.high_int,hf.low,hf.high,
      integral_sub_left_eq_self,Real.one_rpow,mul_one,surcharge]
    linarith [mul_nonneg hD (integral_nonneg (μ:=volume) (localPiece_nn (1/4) (N:=2)))]
  have hi := rev_int x (blow_int hp
    (localPiece_int (show 1 ≤ 2 by decide) (by norm_num : (1/4:ℝ)<↑(2:ℕ))))
  let c := D*r^γ/r^2
  have hc : ∀ᵐ y ∂volume, spike r x f y ≤ c*blow r (localPiece (1/4)) (x-y) := by
    filter_upwards [hcap,hf.pos] with y hy hy'
    rw [spike,blow,blow,mul_comm c]
    by_cases ht : ‖r⁻¹ • (x-y)‖ < 1
    · rw [blow_norm hp,div_lt_one hp] at ht
      have h₂ := hy r hr (by linarith [norm_sub_norm_le x y])
      exact mul_le_mul (cone_le _) ((le_div_iff₀ (sq_pos_of_pos hp)).mpr h₂)
        hy'.le (localPiece_nn _ _)
    rw [cone,indicator_of_notMem (mt mem_ball_zero_iff.mp ht),zero_mul]
    exact mul_nonneg (localPiece_nn _ _) (by unfold c;positivity)
  have hh : Integrable (spike r x f) volume := by
    apply (hi.const_mul c).mono' hm
    filter_upwards [hc,hn] with y hy hy'
    rw [Real.norm_of_nonneg hy']
    exact hy
  refine ⟨hh,(integral_mono_ae hh (hi.const_mul c) hc).trans ?_⟩
  rw [integral_const_mul,integral_sub_left_eq_self,blow_integral hp,Real.rpow_natCast]
  calc
    _ = D*(∫ z : Space 2, localPiece (1/4) z)*r^γ := by unfold c; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left
      (add_nonneg (integral_nonneg (localPiece_nn _)) (by norm_num))) (by positivity)

end Height030
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Height030
variable {β d n k ℓ L U C D a b c r s t γ : ℝ} {f g : Profile 2}
open Height036.UniformWork35

theorem field_cover (h : Window L U β d n k) (hf : Normal U β d n k ℓ f)
    (hD : 0 ≤ D) (hcap : RowCap f D γ) {x : Space 2}
    (hr : 1 ≤ r) (hx : r=1 ∨ 2*r ≤ ‖x‖)
    (hi : Integrable g volume)
    (hc : ∀ᵐ y ∂volume, blow r (shield (2*β)) (x-y)*f y ≤ g y) :
    r^(2*β)*field β f x ≤ (∫ y, g y) + 8*β*(surcharge D * r^γ) := by
  have hb := h.bp
  obtain ⟨hj,hh⟩ := spike_bound h hf hD hcap hr hx
  rw [field,← integral_const_mul]
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left hh (show 0 ≤ 8*β by positivity)))
  rw [← integral_const_mul,← integral_add hi (hj.const_mul _)]
  refine integral_mono_of_nonneg ?_ (hi.add (hj.const_mul _)) ?_
  · filter_upwards [hf.pos] with y hy
    change 0 ≤ r^(2*β) * (‖x-y‖^(-(2*β)) * f y)
    positivity
  filter_upwards [hf.pos,hc] with y hy hyy
  rw [← mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_right (scaled_cover h (zero_lt_one.trans_le hr) (x-y))
    hy.le) ?_
  rw [add_mul,mul_assoc (8*β)]
  exact add_le_add hyy le_rfl

theorem shield_row (h : Window L U β d n k) (ha : 0 ≤ a) (hr : 0 < r)
    (z : Space 2) :
    blow r (shield (2*β)) z*a ≤ r^(2*d)*a^(1+d)+(β/r^2)*blow r (shield 4) z := by
  have hw := sharp_row (x:=r⁻¹ • z) h (show 0 ≤ r^2*a by positivity)
  rw [Real.mul_rpow (sq_nonneg _) ha,← Real.rpow_two,← Real.rpow_mul hr.le,
    show (2:ℝ)*(1+d)=2+2*d by ring,Real.rpow_add hr,Real.rpow_two] at hw
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hr)
  unfold blow
  rw [mul_add,← mul_assoc (r^2) (β/r^2),mul_div_cancel₀ _ (sq_pos_of_pos hr).ne']
  linarith only [hw]

def roughCost := (∫ z : Space 2, shield 4 z) + 8*surcharge rawCap

theorem roughCost_nn : 0 ≤ roughCost := by
  exact add_nonneg (integral_nonneg (shield_nn _)) (mul_nonneg (by norm_num) (surcharge_nn rawCap_pos.le))

theorem rough_field (h : Window L U β d n k) (hf : Normal U β d n k ℓ f)
    {x : Space 2} (hr : 1 ≤ r) (hx : r=1 ∨ 2*r ≤ ‖x‖) :
    r^(2*β)*field β f x ≤ (1+roughCost*β)*r^(2*d) := by
  have hp := zero_lt_one.trans_le hr
  have hb := h.bp
  have hi := hf.low_int.const_mul (r^(2*d))
  have hj := (rev_int x (blow_int hp (shield_int (show (2:ℝ)<4 by norm_num)))).const_mul (β/r^2)
  refine (field_cover h hf rawCap_pos.le (rough_cap h hf) hr hx (hi.add hj) ?_).trans ?_
  · filter_upwards [hf.pos] with y hy
    exact shield_row h hy.le hp (x-y)
  simp only [Pi.add_apply]
  rw [integral_add hi hj,integral_const_mul,integral_const_mul,
    integral_sub_left_eq_self,blow_integral hp,Real.rpow_natCast,hf.low,mul_one,
    ← mul_assoc (β/r^2),div_mul_cancel₀ _ (sq_pos_of_pos hp).ne']
  have h' := Real.one_le_rpow hr (show 0 ≤ 2*d by linarith [h.dp])
  unfold roughCost
  linarith only [le_mul_of_one_le_right (mul_nonneg hb.le
    (integral_nonneg (μ:=volume) (shield_nn 4))) h']

theorem strong_field (h : Window L U β d n k) (hf : Normal U β d n k ℓ f)
    (hi : Integrable f volume) (hM : (∫ y, f y) ≤ 1+C*β) (hC : 0 ≤ C)
    {x : Space 2} (hr : 1 ≤ r) (hx : r=1 ∨ 2*r ≤ ‖x‖) :
    r^(2*β)*field β f x ≤ 1+(C+8*surcharge ((1+C)/unitVolume 2))*β := by
  have hm : (∫ y, f y) ≤ 1+C := hM.trans (by nlinarith [h.bu])
  have hD := div_nonneg (show 0 ≤ 1+C by positivity) (unitVolume_pos 2).le
  refine (field_cover h hf hD (refined_cap hf hi hm) hr hx hi ?_).trans ?_
  · filter_upwards [hf.pos] with y hy
    exact mul_le_of_le_one_left hy.le (Real.rpow_le_one_of_one_le_of_nonpos
      (rad_one _) (by linarith [h.bp]))
  rw [Real.rpow_zero]
  linarith only [hM]

end Height030
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Height030
variable {β d n k ℓ L U C D a b c r s t γ : ℝ} {f g : Profile 2}
open Height036.UniformWork35

def widen (a b : ℝ) := a+b+a*b
theorem widen_nn (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ widen a b := by unfold widen;positivity
theorem gain (h : Window L U β d n k) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (1+a*β)*(1+b*β) ≤ 1+widen a b*β := by
  have he : β*β ≤ β := mul_le_of_le_one_right h.bp.le (by linarith [h.bu])
  unfold widen
  linarith only [mul_le_mul_of_nonneg_left he (mul_nonneg ha hb)]

theorem two_pow (h : Window L U β d n k) : (2:ℝ)^(2*β) ≤ 1+8*β := by
  rw [Real.rpow_mul (by norm_num),Real.rpow_two]
  linarith [small_rpow (show (0:ℝ)≤2^2 by norm_num) h.bp.le
    (show β≤1 by linarith [h.bu]),h.bp]

theorem extract (h : Window L U β d n k) (hC : 0 ≤ C)
    (ha : 0 ≤ a) (hw : a^d ≤ 1+C*β) : a ≤ Real.exp (C*U) := by
  apply (Real.rpow_le_rpow_iff ha (Real.exp_pos _).le h.dp).mp
  rw [← Real.exp_mul]
  have he : C*β ≤ C*U*d := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ h.dp).mp h.du) hC
  exact hw.trans ((by linarith only [Real.add_one_le_exp (C*β)] : 1+C*β ≤ Real.exp (C*β)).trans
    (Real.exp_le_exp.mpr he))

theorem radius_choice (x : Space 2) :
    ∃ r : ℝ, 1 ≤ r ∧ (r=1 ∨ 2*r ≤ ‖x‖) ∧ rad x ≤ 2*r := by
  rcases le_total ‖x‖ 2 with hx|hx
  · exact ⟨1,le_rfl,Or.inl rfl,max_le (by norm_num) (by linarith)⟩
  exact ⟨‖x‖/2,by linarith,Or.inr (by linarith),max_le (by linarith) (by linarith)⟩

theorem upper_form (h : Window L U β d n k) (hC : 0 ≤ C) (hg : 0 ≤ γ) (hg' : γ ≤ 2*β)
    {x : Space 2} (ha : 0 ≤ a)
    (hw : ∀ {r : ℝ}, 1 ≤ r → (r=1 ∨ 2*r ≤ ‖x‖) → r^(2*β)*a ≤ (1+C*β)*r^γ) :
    a*rad x^(2*β-γ) ≤ 1+widen 8 C * β := by
  obtain ⟨r,hr,hx,hx'⟩ := radius_choice x
  have hp := zero_lt_one.trans_le hr
  have hb := h.bp
  have h₁ : a*r^(2*β-γ) ≤ 1+C*β := by
    rw [Real.rpow_sub hp,← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm a]
    exact hw hr hx
  refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (rad_pos x).le hx'
    (sub_nonneg.mpr hg')) ha).trans ?_
  rw [Real.mul_rpow (by norm_num) hp.le,mul_left_comm]
  have h₂ := (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2)
    (show 2*β-γ ≤ 2*β by linarith)).trans (two_pow h)
  exact (mul_le_mul h₂ h₁ (by positivity) (by positivity)).trans (gain h (by norm_num) hC)

theorem euler_upper (h : Window L U β d n k) (hf : Normal U β d n k ℓ f)
    (hC : 0 ≤ C) {x : Space 2} (hp : 0 < f x)
    (he : field β f x = ℓ*(f x^d+k*f x^n))
    (hw : field β f x * rad x^γ ≤ 1+C*β) :
    f x^d * rad x^γ ≤ 1+widen U C*β := by
  have hu := h.up
  have hb := h.bp
  have hl := h.lp hf
  have hk := h.kp
  have hx := rad_pos x
  have h₁ : f x^d ≤ (1+U*β)*field β f x := by
    rw [he,← mul_assoc]
    exact (le_add_of_nonneg_right (by positivity)).trans
      (le_mul_of_one_le_left (by positivity) hf.floor)
  refine (mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ rad x^γ)).trans ?_
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hw (by positivity)).trans (gain h hu.le hC)

end Height030
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Height030
variable {β d n k ℓ L U C D a b c r s t γ : ℝ} {f g : Profile 2}
open Height036.UniformWork35

def shortRate (L : ℝ) := 2*(L-1)
def deficit (L : ℝ) := (L-2) / shortRate L
def roughAmp (U : ℝ) := Real.exp (widen U (widen 8 roughCost)*U)

theorem deficit_mem (h : 2 < L) : 0 < deficit L ∧ deficit L < 1 := by
  have hs : 0 < shortRate L := by unfold shortRate;linarith
  exact ⟨div_pos (by linarith) hs,(div_lt_one hs).mpr (by unfold shortRate;linarith)⟩

theorem deficit_id (h : 2 < L) : shortRate L * (1-deficit L) = L := by
  have hs : 0 < shortRate L := by unfold shortRate;linarith
  rw [deficit,mul_sub,mul_one,mul_div_cancel₀ _ hs.ne',shortRate];ring

theorem rough_amp_one (hU : 0 < U) : 1 ≤ roughAmp U :=
  Real.one_le_exp (mul_nonneg (widen_nn hU.le (widen_nn (by norm_num) roughCost_nn)) hU.le)

theorem rough_tail (h : Window L U β d n k) (hf : Normal U β d n k ℓ f) :
    ∀ᵐ x ∂volume, f x*rad x^(shortRate L) ≤ roughAmp U := by
  have hc := widen_nn (show (0:ℝ) ≤ 8 by norm_num) roughCost_nn
  filter_upwards [hf.pos,hf.eqn] with x hp he
  have hx := rad_pos x
  apply extract h (widen_nn h.up.le hc) (by positivity)
  have hh := upper_form (x:=x) h roughCost_nn
    (show 0 ≤ 2*d by linarith [h.dp]) (by linarith [h.dβ])
    (show 0 ≤ field β f x by
      rw [he]
      exact mul_nonneg (h.lp hf).le (add_nonneg (by positivity) (mul_nonneg h.kp.le (by positivity))))
    (fun {_} hr hx => rough_field h hf hr hx)
  have hr : shortRate L*d ≤ 2*β-2*d := by
    unfold shortRate
    linarith only [(le_div_iff₀ h.dp).mp h.dl]
  rw [Real.mul_rpow hp.le (by positivity),← Real.rpow_mul hx.le]
  exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (rad_one x) hr)
    (by positivity)).trans (euler_upper h hf hc hp he hh)

theorem rough_as_shield (h : Window L U β d n k) (hf : Normal U β d n k ℓ f)
    (ha : 0 < a) (ha' : a ≤ 1) :
    ∀ᵐ x ∂volume, f x^a ≤ roughAmp U * shield (shortRate L*a) x := by
  filter_upwards [rough_tail h hf,hf.pos] with x hx hp
  have hr := rad_pos x
  have hw := (Real.rpow_le_rpow (by positivity) hx ha.le).trans
    (Real.rpow_le_self_of_one_le (rough_amp_one h.up) ha')
  rw [Real.mul_rpow hp.le (by positivity),← Real.rpow_mul hr.le] at hw
  rw [shield,Real.rpow_neg hr.le,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  exact hw

theorem tail_integrable (h : Window L U β d n k) (hf : Normal U β d n k ℓ f) :
    Integrable f volume ∧ Integrable (fun x => f x^(1-deficit L)) volume := by
  obtain ⟨hδ,hδ'⟩ := deficit_mem h.lo
  constructor
  · have hi := shield_int (show 2 < shortRate L by unfold shortRate;linarith [h.lo])
    apply (hi.const_mul (roughAmp U)).mono' hf.meas
    filter_upwards [rough_as_shield h hf zero_lt_one le_rfl,hf.pos] with x hx hp
    simpa only [Real.norm_of_nonneg hp.le,Real.rpow_one,mul_one] using hx
  · apply ((shield_int h.lo).const_mul (roughAmp U)).mono'
      (hf.meas.aemeasurable.pow_const _).aestronglyMeasurable
    filter_upwards [rough_as_shield h hf (sub_pos.mpr hδ') (sub_le_self _ hδ.le),hf.pos] with x hx hp
    rw [Real.norm_of_nonneg (by positivity)]
    rwa [deficit_id h.lo] at hx

end Height030
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Height030
variable {β d n k ℓ L U C D a b c r s t γ : ℝ} {f g : Profile 2}
open Height036.UniformWork35

def massCost (L U : ℝ) := (roughAmp U * ∫ y : Space 2, shield L y) / deficit L
theorem massCost_nn (hL : 2 < L) (U : ℝ) : 0 ≤ massCost L U :=
  div_nonneg (mul_nonneg (Real.exp_pos _).le (integral_nonneg (shield_nn _))) (deficit_mem hL).1.le

theorem mass_upper (h : Window L U β d n k) (hf : Normal U β d n k ℓ f) :
    (∫ y, f y) ≤ 1 + massCost L U*β := by
  obtain ⟨hγ,hγ'⟩ := deficit_mem h.lo
  have hd := h.dp
  obtain ⟨hi,hj⟩ := tail_integrable h hf
  have hh := (shield_int h.lo).const_mul (roughAmp U)
  have he : (∫ y, f y^(1-deficit L)) ≤ roughAmp U * ∫ y, shield L y := by
    rw [← integral_const_mul]
    apply integral_mono_ae hj hh
    filter_upwards [rough_as_shield h hf (sub_pos.mpr hγ') (sub_le_self _ hγ.le)] with y hy
    rwa [deficit_id h.lo] at hy
  refine le_trans (integral_mono_ae hi (hf.low_int.add (hj.const_mul (d/deficit L))) ?_) ?_
  · filter_upwards [hf.pos] with y hy
    exact missing_mass hy h.dp hγ
  simp only [Pi.add_apply]
  rw [integral_add hf.low_int (hj.const_mul _),integral_const_mul,hf.low]
  refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left he (by positivity)).trans ?_)
  rw [massCost,show d/deficit L*(roughAmp U * ∫ y, shield L y) =
      (roughAmp U * ∫ y, shield L y)/deficit L*d by ring]
  exact mul_le_mul_of_nonneg_left h.dβ (massCost_nn h.lo U)

def rowFee (C : ℝ) := widen 8 (C+8*surcharge ((1+C)/unitVolume 2))
theorem rowFee_nn (hC : 0 ≤ C) : 0 ≤ rowFee C :=
  widen_nn (by norm_num) (add_nonneg hC (mul_nonneg (by norm_num)
    (surcharge_nn (div_nonneg (by positivity) (unitVolume_pos 2).le))))

theorem field_upper (h : Window L U β d n k) (hf : Normal U β d n k ℓ f)
    (x : Space 2) : field β f x * rad x^(2*β) ≤ 1+rowFee (massCost L U)*β := by
  have hh := massCost_nn h.lo U
  have hn : 0 ≤ field β f x := by
    apply integral_nonneg_of_ae
    filter_upwards [hf.pos] with y hy
    exact mul_nonneg (by positivity) hy.le
  have hc : 0 ≤ massCost L U + 8*surcharge ((1+massCost L U)/unitVolume 2) := by
    exact add_nonneg hh (mul_nonneg (by norm_num) (surcharge_nn
      (div_nonneg (by positivity) (unitVolume_pos _).le)))
  have he := upper_form (x:=x) h hc le_rfl (by linarith [h.bp]) hn (fun {_} hr hx => by
    rw [Real.rpow_zero,mul_one]
    exact strong_field h hf (tail_integrable h hf).1 (mass_upper h hf) hh hr hx)
  rw [sub_zero] at he
  exact he

def upFee (L U : ℝ) := widen U (rowFee (massCost L U))
theorem upFee_nn (hL : 2 < L) (hU : 0 < U) : 0 ≤ upFee L U :=
  widen_nn hU.le (rowFee_nn (massCost_nn hL U))

theorem power_upper (h : Window L U β d n k) (hf : Normal U β d n k ℓ f) :
    ∀ᵐ x ∂volume, f x^d * rad x^(2*β) ≤ 1+upFee L U*β := by
  filter_upwards [hf.pos,hf.eqn] with x hp he
  exact euler_upper h hf (rowFee_nn (massCost_nn h.lo _)) hp he (field_upper h hf x)

end Height030
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Height030
variable {β d n k ℓ L U C D a b c r s t γ : ℝ} {f g : Profile 2}
open Height036.UniformWork35

theorem local_reverse (h : Window L U β d n k) {x y : Space 2} (hy : 0 < f y)
    (hxy : x ≠ y) (hu : f y^d * rad y^(2*β) ≤ 1+C*β) :
    f y^(1+d) ≤
      ((1+C*β)*(2:ℝ)^(2*β)*rad x^(2*β))*(‖x-y‖^(-(2*β))*f y) := by
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hr := rad_pos x
  have hs := rad_pos y
  have hw := Real.rpow_le_rpow hp.le (rad_sub x y) (show 0 ≤ 2*β by linarith [h.bp])
  rw [Real.mul_rpow (by positivity) hs.le,Real.mul_rpow (by norm_num) hr.le] at hw
  rw [Real.rpow_add hy,Real.rpow_one,mul_comm,← mul_assoc,Real.rpow_neg hp.le]
  apply mul_le_mul_of_nonneg_right _ hy.le
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ f y^d)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hu
    (by positivity : 0 ≤ (2:ℝ)^(2*β)*rad x^(2*β))]

theorem field_reverse (h : Window L U β d n k) (hf : Normal U β d n k ℓ f)
    {x : Space 2} (hp : 0 < field β f x) :
    1 ≤ (1+widen (upFee L U) 8*β)*(field β f x*rad x^(2*β)) := by
  have hi : Integrable (fun y => ‖x-y‖^(-(2*β))*f y) volume :=
    by
      by_contra hn
      exact hp.ne' (integral_undef hn)
  have hc := upFee_nn h.lo h.up
  have hb := h.bp
  have hr := rad_pos x
  let c := (1+upFee L U*β)*(2:ℝ)^(2*β)*rad x^(2*β)
  have he : 1 ≤ c*field β f x := by
    rw [field,← integral_const_mul,← hf.low]
    apply integral_mono_ae hf.low_int (hi.const_mul _)
    filter_upwards [hf.pos,power_upper h hf,volume.ae_ne x] with y hy hu hyx
    exact local_reverse h hy (Ne.symm hyx) hu
  have hw := (mul_le_mul_of_nonneg_left (two_pow h)
    (show 0 ≤ 1+upFee L U*β by positivity)).trans (gain h hc (by norm_num))
  exact he.trans ((show c*field β f x =
    ((1+upFee L U*β)*(2:ℝ)^(2*β))*(field β f x*rad x^(2*β)) by unfold c;ring).trans_le
      (mul_le_mul_of_nonneg_right hw (by positivity)))

def ellFee (L U : ℝ) := widen (rowFee (massCost L U)) (massCost L U)
theorem ellFee_nn (hL : 2 < L) (U : ℝ) : 0 ≤ ellFee L U :=
  widen_nn (rowFee_nn (massCost_nn hL U)) (massCost_nn hL U)

theorem ell_upper (h : Window L U β d n k) (hf : Normal U β d n k ℓ f) :
    ℓ ≤ 1+ellFee L U*β := by
  have hl := h.lp hf
  have hk := h.kp
  have hb := h.bp
  have hi := (tail_integrable h hf).1
  have hM := massCost_nn h.lo U
  have hR := rowFee_nn hM
  have h₁ : ℓ * (∫ y, f y^(1+d)) ≤ (1+rowFee (massCost L U)*β)*∫ y, f y := by
    rw [← integral_const_mul,← integral_const_mul]
    apply integral_mono_ae (hf.low_int.const_mul _) (hi.const_mul _)
    filter_upwards [hf.pos,hf.eqn] with y hy he
    rw [Real.rpow_add hy,Real.rpow_one,mul_comm (f y),← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hy.le
    have he₁ : ℓ*f y^d ≤ field β f y := by
      rw [he]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hl.le
    exact he₁.trans ((le_mul_of_one_le_right ((by positivity : 0 ≤ ℓ*f y^d).trans he₁)
      (Real.one_le_rpow (rad_one y) (by positivity : 0 ≤ 2*β))).trans (field_upper h hf y))
  rw [hf.low,mul_one] at h₁
  exact h₁.trans ((mul_le_mul_of_nonneg_left (mass_upper h hf)
    (by positivity)).trans (gain h hR hM))

end Height030
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Height030
variable {β d n k ℓ L U C D a b c r s t γ : ℝ} {f g : Profile 2}
open Height036.UniformWork35

def highFee (U : ℝ) := U * (roughAmp U)^U
theorem highFee_nn (hU : 0 < U) : 0 ≤ highFee U :=
  mul_nonneg hU.le (Real.rpow_nonneg (Real.exp_pos _).le _)

def lowFee (L U : ℝ) := widen (widen (upFee L U) 8) (widen (ellFee L U) (highFee U))
theorem lowFee_nn (hL : 2 < L) (hU : 0 < U) : 0 ≤ lowFee L U :=
  widen_nn (widen_nn (upFee_nn hL hU) (by norm_num))
    (widen_nn (ellFee_nn hL U) (highFee_nn hU))

theorem high_bound (h : Window L U β d n k) (ha : 0 < a) (ha' : a ≤ roughAmp U) :
    a^d + k*a^n ≤ (1+highFee U*β)*a^d := by
  have ht : a^(n-d) ≤ (roughAmp U)^U :=
    (Real.rpow_le_rpow ha.le ha' (by linarith [h.n1,h.d1])).trans
      (Real.rpow_le_rpow_of_exponent_le (rough_amp_one h.up) (by linarith [h.nu,h.dp]))
  have hw := mul_le_mul h.ku ht (Real.rpow_nonneg ha.le _) (mul_nonneg h.up.le h.bp.le)
  rw [Real.rpow_sub ha,← mul_div_assoc,div_le_iff₀ (by positivity)] at hw
  unfold highFee
  linarith only [hw]

theorem power_lower (h : Window L U β d n k) (hf : Normal U β d n k ℓ f) :
    ∀ᵐ x ∂volume, 1 ≤ (1+lowFee L U*β)*(f x^d*rad x^(2*β)) := by
  have hb := h.bp
  have hl := h.lp hf
  have hk := h.kp
  have hc := widen_nn (upFee_nn h.lo h.up) (show (0:ℝ) ≤ 8 by norm_num)
  have he' := ellFee_nn h.lo U
  have hh := highFee_nn h.up
  filter_upwards [hf.pos,hf.eqn,rough_tail h hf] with x hp he hcap
  have hr := rad_pos x
  have ha := (le_mul_of_one_le_right hp.le (Real.one_le_rpow (rad_one x)
    (show 0 ≤ shortRate L by unfold shortRate;linarith [h.lo]))).trans hcap
  have hp' : 0 < field β f x := by rw [he];positivity
  have hw : field β f x ≤ (1+widen (ellFee L U) (highFee U)*β)*f x^d := by
    rw [he]
    refine (mul_le_mul (ell_upper h hf) (high_bound h hp ha) (by positivity) (by positivity)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (gain h he' hh) (by positivity)
  refine (field_reverse h hf hp').trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw
    (by positivity : 0 ≤ rad x^(2*β))) (by positivity)).trans ?_
  rw [mul_assoc (1+widen (ellFee L U) (highFee U)*β),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (gain h hc (widen_nn he' hh)) (by positivity)

theorem final_rows (h : Window L U β d n k) (hf : Normal U β d n k ℓ f) :
    ∀ᵐ x ∂volume, 1 / Real.exp (lowFee L U*U) ≤ f x*rad x^(2*(β/d)) ∧
      f x*rad x^(2*(β/d)) ≤ Real.exp (upFee L U*U) := by
  filter_upwards [hf.pos,power_upper h hf,power_lower h hf] with x hp hu hl
  have hr := rad_pos x
  have hx : 0 < f x*rad x^(2*(β/d)) := by positivity
  have he : (f x*rad x^(2*(β/d)))^d = f x^d*rad x^(2*β) := by
    rw [Real.mul_rpow hp.le (by positivity),← Real.rpow_mul hr.le,
      mul_assoc (2:ℝ) (β/d),div_mul_cancel₀ _ h.dp.ne']
  refine ⟨?_,extract h (upFee_nn h.lo h.up) hx.le (he.trans_le hu)⟩
  rw [div_le_iff₀ (Real.exp_pos _),mul_comm,← div_le_iff₀ hx]
  apply extract h (lowFee_nn h.lo h.up) (by positivity)
  rw [Real.div_rpow zero_le_one hx.le,Real.one_rpow,he,div_le_iff₀ (by positivity)]
  exact hl

end Height030
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Height030
variable {β d n k ℓ L U C D a b c r s t γ : ℝ} {f g : Profile 2}
open Height036.UniformWork35

theorem mass_lower (h : Window L U β d n k) (hf : Normal U β d n k ℓ f) :
    1/(1+upFee L U) ≤ ∫ y, f y := by
  have hu := upFee_nn h.lo h.up
  have h1 : 0 < 1+upFee L U := by positivity
  rw [div_le_iff₀ h1,mul_comm,← integral_const_mul]
  conv_lhs => rw [← hf.low]
  apply integral_mono_ae hf.low_int ((tail_integrable h hf).1.const_mul _)
  filter_upwards [hf.pos,power_upper h hf] with y hy ht
  rw [Real.rpow_add hy,Real.rpow_one,mul_comm (f y)]
  apply mul_le_mul_of_nonneg_right _ hy.le
  refine (le_mul_of_one_le_right (by positivity)
    (Real.one_le_rpow (rad_one y) (by linarith [h.bp] : 0 ≤ 2*β))).trans (ht.trans ?_)
  exact add_le_add le_rfl (mul_le_of_le_one_right hu (by linarith [h.bu]))

theorem uniform_tails : TailResult := by
  intro L U hL hU
  have hu : 0 < U := by linarith
  let C := max (max (1+massCost L U) (1+upFee L U))
    (max (Real.exp (lowFee L U*U)) (Real.exp (upFee L U*U)))
  have hc : 1+massCost L U ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hc' : 1+upFee L U ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hw : 1 ≤ C := (le_add_of_nonneg_right (massCost_nn hL U)).trans hc
  refine ⟨C,hw,?_⟩
  intro β d n k ℓ f h hf
  refine ⟨(tail_integrable h hf).1,?_,(mass_upper h hf).trans ?_,?_⟩
  · exact (one_div_le_one_div_of_le
      (add_pos_of_pos_of_nonneg zero_lt_one (upFee_nn hL hu)) hc').trans (mass_lower h hf)
  · exact (add_le_add le_rfl (mul_le_of_le_one_right (massCost_nn hL U)
      (by linarith [h.bu]))).trans hc
  · filter_upwards [final_rows h hf] with x hx
    exact ⟨(one_div_le_one_div_of_le (Real.exp_pos _)
      ((le_max_left _ _).trans (le_max_right _ _))).trans hx.1,
      hx.2.trans ((le_max_right _ _).trans (le_max_right _ _))⟩

end Height030
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Height030
variable {β d n k ℓ L U C D a b c r s t γ : ℝ} {f g : Profile 2}
open Height036
variable {p q : ℝ} {u v : Profile 2}

abbrev par (β p q : ℝ) : Parameters := ⟨2,2-2*β,p,q⟩
abbrev Ground (β p q : ℝ) (u : Profile 2) := IsGroundState (par β p q) u
def costRatio (q : ℝ) (u : Profile 2) := localLq q u / massL2 u
def density (β p q : ℝ) (u : Profile 2) :=
  absPow p (normalizedProfile (par β p q) u)

theorem ground_data (hu : Ground β p q u) :
    0 < p ∧ 2 < q ∧ 0 < β ∧ β < 1 ∧ 0 < rieszConstant 2 (2-2*β) := by
  have ha : 0 < 2-2*β := hu.isAdmissible.2.1
  have ha' : 2-2*β < (↑(2:ℕ):ℝ) := hu.isAdmissible.2.2.1
  exact ⟨hu.isAdmissible.p_pos,hu.isAdmissible.q_gt_two,by norm_num at ha';linarith,
    by linarith,rieszConstant_pos ha ha'⟩

theorem costRatio_pos (hu : Ground β p q u) : 0 < costRatio q u := by
  have ha := hu.isSolution.1.massL2_pos hu.isSolution.2.2.1
  have hb := P2Mass.localLq_pos hu.isSolution.1 hu.isAdmissible.q_pos hu.isSolution.2.2.1
  exact div_pos hb ha

theorem ratio_same (hu : Ground β p q u) (hv : Ground β p q v) :
    costRatio q u = costRatio q v := by
  exact congrArg₂ (· / ·) (hu.common_localLq hv) (hu.common_massL2 hv)

theorem amp_root (hu : Ground β p q u) :
    normalizingAmplitude (par β p q) u ^ (q-2) = (costRatio q u)⁻¹ := by
  rw [costRatio,inv_div]
  exact normalizingAmplitude_root hu.isAdmissible hu.isSolution.1 hu.isSolution.2.2.1

theorem amp_pos (hu : Ground β p q u) :
    0 < normalizingAmplitude (par β p q) u :=
  normalizingAmplitude_pos hu.isAdmissible hu.isSolution.1 hu.isSolution.2.2.1

theorem radius_pos (hu : Ground β p q u) : 0 < normalizingRadius (par β p q) u :=
  normalizingRadius_pos hu.isAdmissible hu.isSolution.1 hu.isSolution.2.2.1

theorem density_pos (hu : Ground β p q u) (hp : p < 2) :
    ∀ᵐ x ∂volume, 0 < density β p q u x := by
  have h := (Measure.quasiMeasurePreserving_smul (volume : Measure (Space 2))
    (radius_pos hu).ne').ae (@ground_pos (par β p q) u hu hp)
  filter_upwards [h] with x hx
  rw [density,absPow,normalizedProfile_apply]
  exact Real.rpow_pos_of_pos (abs_pos.mpr (mul_pos (amp_pos hu) hx).ne') _

theorem density_center (hu : Ground β p q u) (hp : p < 2) (hc : centered u) :
    centered (density β p q u) := by
  have hP := (ground_data hu).1
  have ha := amp_pos hu
  have hr := radius_pos hu
  obtain ⟨F,hF,hf⟩ := hc
  let a := normalizingAmplitude (par β p q) u
  let r := normalizingRadius (par β p q) u
  refine ⟨fun t => (a * max (F (r*t)) 0)^p,?_,?_⟩
  · intro x hx y hy hxy
    have hm := hF (mem_Ici.mpr (mul_nonneg hr.le (mem_Ici.mp hx)))
      (mem_Ici.mpr (mul_nonneg hr.le (mem_Ici.mp hy))) (mul_le_mul_of_nonneg_left hxy hr.le)
    exact Real.rpow_le_rpow (mul_nonneg ha.le (le_max_right _ _))
      (mul_le_mul_of_nonneg_left (max_le_max hm le_rfl) ha.le) hP.le
  · have hs := Measure.quasiMeasurePreserving_smul (volume : Measure (Space 2)) hr.ne'
    filter_upwards [hs.ae hf,hs.ae (@ground_pos (par β p q) u hu hp)] with x hx hy
    change u (r • x) = F ‖r • x‖ at hx
    change 0 < u (r • x) at hy
    rw [norm_smul,Real.norm_of_nonneg hr.le] at hx
    rw [density,absPow,normalizedProfile_apply,← hx,max_eq_left hy.le,abs_of_pos (mul_pos ha hy)]

end Height030
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Height030
variable {β d n k ℓ L U C D a b c r s t γ : ℝ} {f g : Profile 2}
open Height036
variable {p q : ℝ} {u v : Profile 2}

theorem den_eq_l (hp : 0 < p) :
    (fun x => density β p q u x^(1+(2/p-1))) =
      fun x => |normalizedProfile (par β p q) u x|^2 := by
  funext x
  rw [density,absPow,← Real.rpow_mul (abs_nonneg _),
    show p*(1+(2/p-1))=2 by field_simp;ring,Real.rpow_two]

theorem den_eq_h (hp : 0 < p) :
    (fun x => density β p q u x^(1+(q/p-1))) =
      absPow q (normalizedProfile (par β p q) u) := by
  funext x
  rw [density,absPow,← Real.rpow_mul (abs_nonneg _),
    show p*(1+(q/p-1))=q by field_simp;ring]
  rfl

theorem den_adm (hu : Ground β p q u) :
    AdmissibleFunction (par β p q) (normalizedProfile (par β p q) u) :=
  normalizedProfile_admissible hu.isAdmissible hu.isSolution.1 hu.isSolution.2.2.1

theorem den_meas (hu : Ground β p q u) :
    AEStronglyMeasurable (density β p q u) volume :=
  ((den_adm hu).1.aemeasurable.abs.pow_const p).aestronglyMeasurable

theorem den_int_l (hu : Ground β p q u) :
    Integrable (fun x => density β p q u x^(1+(2/p-1))) volume := by
  rw [den_eq_l (ground_data hu).1]
  exact (den_adm hu).massL2_integrable

theorem den_int_h (hu : Ground β p q u) :
    Integrable (fun x => density β p q u x^(1+(q/p-1))) volume := by
  rw [den_eq_h (ground_data hu).1]
  exact (den_adm hu).localLq_integrable hu.isAdmissible.q_pos

theorem den_low (hu : Ground β p q u) :
    (∫ x, density β p q u x^(1+(2/p-1))) = 1 := by
  rw [den_eq_l (ground_data hu).1]
  exact normalizedProfile_massL2 hu.isAdmissible hu.isSolution.1 hu.isSolution.2.2.1

theorem den_high (hu : Ground β p q u) :
    (∫ x, density β p q u x^(1+(q/p-1))) = 1 := by
  rw [den_eq_h (ground_data hu).1]
  exact normalizedProfile_localLq hu.isAdmissible hu.isSolution.1 hu.isSolution.2.2.1

theorem pot_field (β p q : ℝ) (u : Profile 2) (x : Space 2) :
    potential (par β p q) u x =
      rieszConstant 2 (2-2*β)*field β (absPow p u) x := by
  rw [field,← integral_const_mul]
  change (∫ y, rieszKernel 2 (2-2*β) (x-y) * absPow p u y) = _
  apply integral_congr_ae
  filter_upwards [volume.ae_ne x] with y hy
  rw [rieszKernel_eq_of_ne_zero _ _ (sub_ne_zero.mpr (Ne.symm hy)),
    show 2-2*β-↑(2:ℕ)=-(2*β) by push_cast;ring,mul_assoc]

end Height030
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Height030
variable {β d n k ℓ L U C D a b c r s t γ : ℝ} {f g : Profile 2}
open Height036
variable {p q : ℝ} {u v : Profile 2}

theorem original_row (hu : Ground β p q u) (hp : p < 2) :
    ∀ᵐ y ∂volume, potential (par β p q) u y = u y^(2-p)+u y^(q-p) := by
  have hh := hu.isSolution.interaction_integrand_eq_local hu.isAdmissible
  filter_upwards [hh,@ground_pos (par β p q) u hu hp] with y hy hp
  change potential (par β p q) u y * |u y|^p = |u y|^2+|u y|^q at hy
  rw [abs_of_pos hp] at hy
  apply mul_right_cancel₀ (Real.rpow_pos_of_pos hp p).ne'
  rw [hy,add_mul,← Real.rpow_add hp,← Real.rpow_add hp,sub_add_cancel,sub_add_cancel,Real.rpow_two]

theorem rescale_point (hp : 0 < p) (ha : 0 < a) (ht : 0 < t) (hk : 0 < k)
    (he : a^(q-2) = k⁻¹) :
    (|a*t|^p)^(2/p-1)+k*(|a*t|^p)^(q/p-1) =
      a^(2-p)*(t^(2-p)+t^(q-p)) := by
  have h : a^(q-p) = k⁻¹*a^(2-p) := by
    rw [← he,← Real.rpow_add ha]
    congr 1;ring
  rw [abs_of_pos (mul_pos ha ht),← Real.rpow_mul (by positivity),← Real.rpow_mul (by positivity),
    mul_sub,mul_sub,mul_div_cancel₀ _ hp.ne',mul_div_cancel₀ _ hp.ne',mul_one,
    Real.mul_rpow ha.le ht.le,Real.mul_rpow ha.le ht.le,h,mul_add]
  field_simp

def scalar (β p q : ℝ) (u : Profile 2) :=
  let a := normalizingAmplitude (par β p q) u
  let r := normalizingRadius (par β p q) u
  a^p*(r⁻¹)^(2-2*β)/(rieszConstant 2 (2-2*β)*a^(2-p))

theorem scalar_pos (hu : Ground β p q u) : 0 < scalar β p q u := by
  have ha := amp_pos hu
  have hr := radius_pos hu
  have hC := (ground_data hu).2.2.2.2
  unfold scalar
  positivity

theorem den_row (hu : Ground β p q u) (hp : p < 2) :
    ∀ᵐ x ∂volume, field β (density β p q u) x = scalar β p q u *
      (density β p q u x^(2/p-1)+costRatio q u*density β p q u x^(q/p-1)) := by
  have ha := amp_pos hu
  have hr := radius_pos hu
  have hC := (ground_data hu).2.2.2.2
  let a := normalizingAmplitude (par β p q) u
  let r := normalizingRadius (par β p q) u
  have hs := Measure.quasiMeasurePreserving_smul (volume : Measure (Space 2)) hr.ne'
  filter_upwards [hs.ae (original_row hu hp),hs.ae (@ground_pos (par β p q) u hu hp)] with x hx ht
  change potential (par β p q) u (r • x) = u (r • x)^(2-p) + u (r • x)^(q-p) at hx
  change 0 < u (r • x) at ht
  have he : rieszConstant 2 (2-2*β)*field β (density β p q u) x =
      a^p*((r⁻¹)^(2-2*β)*potential (par β p q) u (r • x)) := by
    rw [density,← pot_field,normalizedProfile,P2Mass.potential_amplitude _ _ ha.le,
      potential_dilate _ _ (inv_pos.mpr hr),inv_inv]
  have hh : density β p q u x^(2/p-1)+costRatio q u*density β p q u x^(q/p-1) =
      a^(2-p)*potential (par β p q) u (r • x) := by
    rw [density,absPow,normalizedProfile_apply,hx]
    exact rescale_point (ground_data hu).1 ha ht (costRatio_pos hu) (amp_root hu)
  rw [hh]
  apply mul_left_cancel₀ hC.ne'
  rw [he]
  change _ = rieszConstant 2 (2-2*β)*(a^p*(r⁻¹)^(2-2*β)/
    (rieszConstant 2 (2-2*β)*a^(2-p))*(a^(2-p)*potential (par β p q) u (r • x)))
  have ha' : 0 < a := ha
  generalize rieszConstant 2 (2-2*β) = K at hC ⊢
  field_simp

end Height030
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Height030
variable {β d n k ℓ L U C D a b c r s t γ : ℝ} {f g : Profile 2}
open Height036
variable {p q : ℝ} {u v : Profile 2}

def diameter := 2*unitRadius 2
theorem diameter_pos : 0 < diameter := mul_pos two_pos (unitRadius_pos _)

theorem ball_int : (∫ x, ballTrial 2 x) = 1 := by
  have h := ballTrial_localLq (show 1 ≤ 2 by decide) zero_lt_one
  rw [localLq,ballTrial_absPow zero_lt_one] at h
  exact h

theorem ball_row (hp : (par β p q).IsAdmissible) :
    ∀ᵐ x ∂volume, rieszConstant 2 (2-2*β)*diameter^(-(2*β))*ballTrial 2 x ≤
      potential (par β p q) (ballTrial 2) x * absPow p (ballTrial 2) x := by
  have hβ : 0 < β := by
    have h : 2-2*β < (↑(2:ℕ):ℝ) := hp.2.2.1
    norm_num at h
    linarith
  have hC : 0 < rieszConstant 2 (2-2*β) := rieszConstant_pos hp.2.1 hp.2.2.1
  have hi := (ballTrial_admissible (par β p q)).potential_integrable_ae hp
  have hp' : 0 < p := hp.p_pos
  filter_upwards [hi] with x hx
  rw [ballTrial_absPow hp']
  by_cases h : x ∈ ball (0:Space 2) (unitRadius 2)
  · apply mul_le_mul_of_nonneg_right _ (ballTrial_bounds _ _).1
    refine le_trans (le_of_eq (mul_one _).symm) ?_
    rw [← ball_int,← integral_const_mul]
    refine integral_mono_ae ((ballTrial_integrable _).const_mul _) hx ?_
    filter_upwards [volume.ae_ne x] with y hy
    change _ ≤ rieszKernel 2 (2-2*β) (x-y) * absPow p (ballTrial 2) y
    rw [ballTrial_absPow hp']
    by_cases hy' : y ∈ ball (0:Space 2) (unitRadius 2)
    · have hn : ‖x-y‖ ≤ diameter :=
        (norm_sub_le x y).trans (by unfold diameter;linarith [mem_ball_zero_iff.mp h,mem_ball_zero_iff.mp hy'])
      have hxy := sub_ne_zero.mpr (Ne.symm hy)
      rw [rieszKernel_eq_of_ne_zero _ _ hxy,
        show 2-2*β-↑(2:ℕ)=-(2*β) by push_cast;ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hxy) hn (by linarith)) hC.le)
        (ballTrial_bounds _ _).1
    simp only [ballTrial,TfcTf000.ballIndicator,indicator_of_notMem hy',mul_zero,le_rfl]
  simp only [ballTrial,TfcTf000.ballIndicator,indicator_of_notMem h,mul_zero,le_rfl]

theorem ball_bound (hp : (par β p q).IsAdmissible) :
    rieszConstant 2 (2-2*β)*diameter^(-(2*β)) ≤
      interaction (par β p q) (ballTrial 2) := by
  have hn := (ballTrial_admissible (par β p q)).interaction_pos hp
    (ballTrial_nonzero (show 1 ≤ 2 by decide))
  have hi : Integrable (fun x => potential (par β p q) (ballTrial 2) x *
      absPow p (ballTrial 2) x) volume := by
    by_contra hi
    exact hn.ne' (integral_undef hi)
  have h := integral_mono_ae ((ballTrial_integrable _).const_mul _) hi (ball_row hp)
  rw [integral_const_mul] at h
  change rieszConstant 2 (2-2*β)*diameter^(-(2*β)) * (∫ x, ballTrial 2 x) ≤ _ at h
  rw [ball_int,mul_one] at h
  exact h

end Height030
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Height030
variable {β d n k ℓ L U C D a b c r s t γ : ℝ} {f g : Profile 2}
open Height036
variable {p q : ℝ} {u v : Profile 2}

theorem den_inter (hu : Ground β p q u) (hp : p < 2) :
    interaction (par β p q) (normalizedProfile (par β p q) u) =
      rieszConstant 2 (2-2*β)*scalar β p q u*(1+costRatio q u) := by
  let f := density β p q u
  have h₁ := den_int_l hu
  have h₂ := (den_int_h hu).const_mul (costRatio q u)
  have h₀ : (∫ x, f x^(1+(2/p-1))+costRatio q u*f x^(1+(q/p-1))) = 1+costRatio q u := by
    unfold f
    rw [integral_add h₁ h₂,integral_const_mul,den_low hu,den_high hu,mul_one]
  rw [← h₀,← integral_const_mul]
  change (∫ x, potential (par β p q) (normalizedProfile (par β p q) u) x * f x) = _
  apply integral_congr_ae
  filter_upwards [den_row hu hp,density_pos hu hp] with x hx hx'
  rw [pot_field]
  change field β f x = _ at hx
  rw [show absPow p (normalizedProfile (par β p q) u) = f from rfl,hx]
  change 0 < f x at hx'
  rw [Real.rpow_add hx',Real.rpow_add hx',Real.rpow_one]
  unfold f
  ring

theorem den_floor (hu : Ground β p q u) (hp : p < 2) :
    1 ≤ diameter^(2*β)*(1+costRatio q u)*scalar β p q u := by
  have hv := ballTrial_admissible (par β p q)
  have hN : 1 ≤ (par β p q).N := by change 1 ≤ 2;decide
  have ht := (ball_bound hu.isAdmissible).trans
    (ground_normalized_interaction_ge hu hv (ballTrial_massL2 hN)
      (ballTrial_localLq hN hu.isAdmissible.q_pos))
  rw [den_inter hu hp,mul_assoc,Real.rpow_neg diameter_pos.le] at ht
  have he := le_of_mul_le_mul_left ht (ground_data hu).2.2.2.2
  rw [inv_le_iff_one_le_mul₀ (Real.rpow_pos_of_pos diameter_pos _)] at he
  linarith only [he]

def fat (U : ℝ) := widen (diameter^2) U
theorem fat_ge (hU : 0 ≤ U) : U ≤ fat U := by
  unfold fat widen
  linarith [sq_nonneg diameter,mul_nonneg (sq_nonneg diameter) hU]

theorem den_floor' (hu : Ground β p q u) (hp : p < 2)
    (h : Window L U β d n (costRatio q u)) :
    1 ≤ (1+fat U*β)*scalar β p q u := by
  have hd : diameter^(2*β) ≤ 1+diameter^2*β := by
    rw [Real.rpow_mul diameter_pos.le,Real.rpow_two,mul_comm (diameter^2)]
    exact small_rpow (sq_nonneg _) h.bp.le (by linarith [h.bu])
  have hb := h.bp
  have hu' := h.up
  have hk := h.kp
  refine (den_floor hu hp).trans (mul_le_mul_of_nonneg_right ?_ (scalar_pos hu).le)
  exact (mul_le_mul hd (add_le_add le_rfl h.ku) (by positivity) (by positivity)).trans
    (gain h (sq_nonneg _) hu'.le)

end Height030
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Height030
variable {β d n k ℓ L U C D a b c r s t γ : ℝ} {f g : Profile 2}
open Height036
variable {p q : ℝ} {u v : Profile 2}

theorem Window.mono (h : Window L U β d n k) (hC : U ≤ C) :
    Window L C β d n k := by
  refine ⟨h.lo,h.hi.trans hC,h.bp,h.bu,h.dp,h.dl,h.du.trans hC,
    (add_le_add le_rfl (one_div_le_one_div_of_le h.up hC)).trans h.nl,h.nu.trans hC,
    (div_le_div_of_nonneg_left h.bp.le h.up hC).trans h.kl,
    h.ku.trans (mul_le_mul_of_nonneg_right hC h.bp.le)⟩

theorem density_normal (hu : Ground β p q u) (hp : p < 2) (hc : centered u)
    (h : Window L U β (2/p-1) (q/p-1) (costRatio q u)) :
    Normal (fat U) β (2/p-1) (q/p-1) (costRatio q u) (scalar β p q u)
      (density β p q u) :=
  ⟨density_pos hu hp,density_center hu hp hc,den_meas hu,den_int_l hu,den_int_h hu,
    den_low hu,den_high hu,den_row hu hp,den_floor' hu hp h⟩

theorem ground_tails (hL : 2 < L) (hLU : L ≤ U) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {β p q : ℝ} {u : Profile 2},
      Ground β p q u → p < 2 → centered u →
      Window L U β (2/p-1) (q/p-1) (costRatio q u) →
      Tails C β (2/p-1) (density β p q u) := by
  have hw := fat_ge (show 0 ≤ U by linarith)
  obtain ⟨C,hC,he⟩ := uniform_tails hL (hLU.trans hw)
  refine ⟨C,hC,?_⟩
  intro β p q u hu hp hc h
  exact he (h.mono hw) (density_normal hu hp hc h)

end Height030
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Height030
variable {β d n k ℓ L U C D a b c r s t γ : ℝ} {f g : Profile 2}
open Height036
variable {p q : ℝ} {u v : Profile 2}

variable {a₀ a₁ e : ℝ}

def low (a₁ : ℝ) := 1 + 1/(2*a₁)
def high (q a₀ a₁ : ℝ) :=
  max (max (low a₁) q) (max (1/a₀) (max (2/(q-4)) (2/(1-2*a₁))))

structure Sector (q a₀ a₁ : ℝ) : Prop where
  hq : 4 < q
  h0 : 0 < a₀
  h01 : a₀ ≤ a₁
  h1 : a₁ < 1/2

theorem Sector.ha (h : Sector q a₀ a₁) : 0 < a₁ := h.h0.trans_le h.h01
theorem Sector.hl (h : Sector q a₀ a₁) : 2 < low a₁ := by
  have hp := h.ha
  have ht : 1 < 1/(2*a₁) := (one_lt_div (show 0 < 2*a₁ by positivity)).mpr (by linarith [h.h1])
  unfold low; linarith
theorem Sector.hh (_h : Sector q a₀ a₁) :
    low a₁ ≤ high q a₀ a₁ ∧ q ≤ high q a₀ a₁ ∧ 1/a₀ ≤ high q a₀ a₁ ∧
    2/(q-4) ≤ high q a₀ a₁ ∧ 2/(1-2*a₁) ≤ high q a₀ a₁ := by
  have h₁ : max (low a₁) q ≤ high q a₀ a₁ := le_max_left _ _
  have h₂ : max (1/a₀) (max (2/(q-4)) (2/(1-2*a₁))) ≤ high q a₀ a₁ := le_max_right _ _
  have h₃ := (le_max_right _ _).trans h₂
  exact ⟨(le_max_left _ _).trans h₁,(le_max_right _ _).trans h₁,(le_max_left _ _).trans h₂,
    (le_max_left _ _).trans h₃,(le_max_right _ _).trans h₃⟩

def cut (a₁ : ℝ) := min (1/8) (1/a₁-2)

theorem Sector.cut_pos (h : Sector q a₀ a₁) : 0 < cut a₁ :=
  lt_min (by norm_num) (sub_pos.mpr ((lt_div_iff₀ h.ha).mpr (by linarith [h.h1])))

theorem Sector.zone (h : Sector q a₀ a₁) (ha : a₀ ≤ a) (ha' : a ≤ a₁)
    (he : 0 < e) (he' : e < cut a₁) :
    1 < 2-a*e ∧ 2-a*e < 2 ∧ 0 < 2-e ∧ 2-e < 2 ∧
    1+(2-e)/2 < 2-a*e ∧ 4*(2-a*e)/(2+(2-e)) < q := by
  have hw := he'.trans_le (min_le_left _ _)
  have hp := mul_pos (h.h0.trans_le ha) he
  have hr := mul_lt_mul_of_pos_right (ha'.trans_lt h.h1) he
  refine ⟨by linarith,by linarith,by linarith,by linarith,by linarith,?_⟩
  rw [div_lt_iff₀ (by linarith)]
  nlinarith [h.hq]

theorem Sector.admissible (h : Sector q a₀ a₁) (ha : a₀ ≤ a) (ha' : a ≤ a₁)
    (he : 0 < e) (he' : e < cut a₁) :
    (par (e/2) (2-a*e) q).IsAdmissible := by
  obtain ⟨_,_,hα,hα',hp,hq⟩ := h.zone ha ha' he he'
  refine ⟨by change 1 ≤ 2;decide,?_,?_,?_,?_⟩ <;>
    norm_num [par] <;> ring_nf at * <;> linarith

end Height030
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Height030
variable {β d n k ℓ L U C D a b c r s t γ : ℝ} {f g : Profile 2}
open Height036
variable {p q : ℝ} {u v : Profile 2}

theorem ratio_formula (hu : Ground β p q u) :
    (2+(2-2*β)-4*p/q)*costRatio q u = 2*p-2-(2-2*β) := by
  have hD := hu.isPohozaevCompetitor.cost_balance
  rw [hu.isSolution.nehari hu.isAdmissible] at hD
  change (↑(2:ℕ):ℝ)*(massL2 u/2+localLq q u/q) =
    (↑(2:ℕ)+(2-2*β))*(massL2 u + localLq q u)/(2*p) at hD
  push_cast at hD
  rw [eq_div_iff (ne_of_gt (show 0 < 2*p by linarith [(ground_data hu).1]))] at hD
  have ha := hu.isSolution.1.massL2_pos hu.isSolution.2.2.1
  rw [costRatio,← mul_div_assoc,div_eq_iff ha.ne']
  linear_combination -hD

variable {a₀ a₁ e : ℝ}
theorem ratio_pin (h : Sector q a₀ a₁) (ha : a₀ ≤ a) (ha' : a ≤ a₁)
    (he : 0 < e) (he' : e < cut a₁) (hu : Ground (e/2) (2-a*e) q u) :
    (e/2)/high q a₀ a₁ ≤ costRatio q u ∧ costRatio q u ≤ high q a₀ a₁*(e/2) := by
  have hp := (h.zone ha ha' he he').1
  have hp' := (h.zone ha ha' he he').2.1
  have hq := h.hq
  have he₁ := he'.trans_le (min_le_left _ _)
  have hk := costRatio_pos hu
  have hs := ratio_formula hu
  rw [show 2*(2-a*e)-2-(2-2*(e/2))=(1-2*a)*e by ring] at hs
  have h₁ : 1 ≤ 2+(2-2*(e/2))-4*(2-a*e)/q := by
    have ht : 4*(2-a*e)/q ≤ 2 := (div_le_iff₀ (by linarith : 0 < q)).mpr (by linarith)
    linarith
  have h₂ : 2+(2-2*(e/2))-4*(2-a*e)/q ≤ 4 := by
    have ht := div_pos (show 0 < 4*(2-a*e) by linarith) (show 0 < q by linarith)
    linarith
  have ht := h.hh.2.2.2.2
  have hh := h.hq.trans_le h.hh.2.1
  constructor
  · refine le_trans (div_le_div_of_nonneg_left (by positivity : 0 ≤ e/2)
      (div_pos two_pos (by linarith [h.h1] : 0 < 1-2*a₁)) ht) ?_
    rw [div_div_eq_mul_div]
    linarith only [mul_le_mul_of_nonneg_right h₂ hk.le,hs,mul_le_mul_of_nonneg_right ha' he.le]
  · linarith only [mul_le_mul_of_nonneg_right h₁ hk.le,hs,mul_pos (h.h0.trans_le ha) he,
      mul_lt_mul_of_pos_right hh he,he]

end Height030
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Height030
variable {β d n k ℓ L U C D a b c r s t γ : ℝ} {f g : Profile 2}
open Height036
variable {p q : ℝ} {u v : Profile 2}

variable {a₀ a₁ e : ℝ}

theorem sector_window (h : Sector q a₀ a₁) (ha : a₀ ≤ a) (ha' : a ≤ a₁)
    (he : 0 < e) (he' : e < cut a₁) (hu : Ground (e/2) (2-a*e) q u) :
    Window (low a₁) (high q a₀ a₁) (e/2) (2/(2-a*e)-1) (q/(2-a*e)-1) (costRatio q u) := by
  obtain ⟨hp,hp',_⟩ := h.zone ha ha' he he'
  obtain ⟨hk,hk'⟩ := ratio_pin h ha ha' he he' hu
  have ha₀ := h.h0.trans_le ha
  have hp₀ := zero_lt_one.trans hp
  have hq := h.hq
  have hd := sub_pos.mpr ((one_lt_div hp₀).mpr hp')
  have hρ : (e/2)/(2/(2-a*e)-1) = 1/a-e/2 := by
    rw [div_eq_iff hd.ne',show 1/a-e/2 = (2-a*e)/(2*a) by field_simp]
    rw [mul_sub,mul_one,mul_comm _ (2/(2-a*e)),div_mul_div_cancel₀ hp₀.ne']
    field_simp
    ring
  obtain ⟨he₁,he₂⟩ := lt_min_iff.mp he'
  obtain ⟨h₁,h₂,h₃,h₄,_⟩ := h.hh
  refine ⟨h.hl,h₁,half_pos he,by linarith,hd,?_,?_,?_,?_,hk,hk'⟩
  · rw [hρ,low,show 1/(2*a₁)=(1/a₁)/2 by ring]
    linarith [one_div_le_one_div_of_le ha₀ ha']
  · rw [hρ]
    linarith [one_div_le_one_div_of_le h.h0 ha]
  · have hh := one_div_le_one_div_of_le (div_pos two_pos (show 0 < q-4 by linarith)) h₄
    rw [one_div (2/(q-4)),inv_div] at hh
    linarith [div_le_div_of_nonneg_left (show 0 ≤ q by linarith) hp₀ hp'.le]
  · linarith [div_le_self (show 0 ≤ q by linarith) hp.le]

theorem window_all (h : Sector q a₀ a₁) (ha : a₀ ≤ a) (ha' : a ≤ a₁)
    (he : 0 < e) (he' : e < cut a₁) (hu : Ground (e/2) (2-a*e) q u) (hc : centered u) :
    let p := 2-a*e
    let B := e/2
    let U := fat (high q a₀ a₁)
    Window (low a₁) U B (2/p-1) (q/p-1) (costRatio q u) ∧
      Normal U B (2/p-1) (q/p-1) (costRatio q u) (scalar B p q u) (density B p q u) := by
  have hw := sector_window h ha ha' he he' hu
  exact ⟨hw.mono (fat_ge hw.up.le),density_normal hu (h.zone ha ha' he he').2.1 hc hw⟩

end Height030
end
end

end Tf030Proof
