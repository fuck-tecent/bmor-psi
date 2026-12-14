import Conjectures.Tfc.Tf032.Minimizer

/-!
# Density variations of a Thomas–Fermi–Choquard ground state

We perturb |u|^p by a real multiple of k |u|^p. Dilation back to the
original cost yields the second variation, including its rank-one term.
The estimate extends to the weighted form domain. We determine its negative
index and test it against the positive density excess over a compressed
stationary profile.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal Topology
/- The multiplicative-variation proof is adapted from
Conjectures.Tfc.Tf032.Minimizer (TF32.equation). The only lower bound on
p needed to pass through zeros in the last step is 1 < p. -/
namespace TfcVariation
open TfcTf000 MeasureTheory Filter Set
open scoped Topology

private def vary {N : ℕ} (s : Set (Space N)) (u : Profile N) (t : ℝ) (x : Space N) : ℝ := by
  classical
  exact if x ∈ s then t * u x else u x

private theorem vary_admissible {P : Parameters} {u : Profile P.N}
    (hu : AdmissibleFunction P u) {s : Set (Space P.N)} (hs : MeasurableSet s)
    (t : ℝ) : AdmissibleFunction P (vary s u t) := by
  classical
  exact ⟨MemLp.piecewise hs.nullMeasurableSet ((hu.1.const_mul t).restrict s) (hu.1.restrict sᶜ),
    MemLp.piecewise hs.nullMeasurableSet ((hu.2.const_mul t).restrict s) (hu.2.restrict sᶜ)⟩

private theorem vary_nonzero {N : ℕ} {u : Profile N} (hu : NonzeroAE u)
    (s : Set (Space N)) {t : ℝ} (ht : 0 < t) : NonzeroAE (vary s u t) := by
  classical
  intro hz
  apply hu
  filter_upwards [hz] with x hx
  change vary s u t x = 0 at hx
  change u x = 0
  by_cases h : x ∈ s <;> simpa [vary, h, ht.ne'] using hx

private theorem vary_density {N : ℕ} (u : Profile N) (s : Set (Space N))
    (r : ℝ) {t : ℝ} (ht : 0 < t) :
    absPow r (vary s u t) = absPow r u + (t^r-1) • s.indicator (absPow r u) := by
  classical
  funext x
  by_cases hx : x ∈ s
  · simp only [vary, absPow, ite_eq_left hx, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      indicator_of_mem hx, abs_mul, abs_of_nonneg ht.le, Real.mul_rpow ht.le (abs_nonneg _)]
    ring
  · simp [vary, absPow, hx]

private theorem vary_moment {N : ℕ} {u : Profile N} {s : Set (Space N)}
    (hs : MeasurableSet s) {r : ℝ} (hr : Integrable (absPow r u) (lebesgue N))
    {t : ℝ} (ht : 0 < t) :
    localLq r (vary s u t) = localLq r u +
      (t^r-1) * (∫ x in s, absPow r u x ∂lebesgue N) := by
  unfold localLq
  rw [vary_density u s r ht]
  have hi : Integrable ((t^r-1) • s.indicator (absPow r u)) (lebesgue N) :=
    (hr.indicator hs).const_mul _
  rw [integral_add' hr hi]
  change _ + (∫ x, (t^r-1) * s.indicator (absPow r u) x ∂lebesgue N) = _
  rw [integral_const_mul, integral_indicator hs]

private theorem vary_local {P : Parameters} (hP : P.IsAdmissible)
    {u : Profile P.N} (hu : AdmissibleFunction P u) {s : Set (Space P.N)}
    (hs : MeasurableSet s) {t : ℝ} (ht : 0 < t) :
    localEnergy P (vary s u t) = localEnergy P u +
      (t^2-1) * (∫ x in s, |u x|^2 ∂lebesgue P.N) / 2 +
      (t^P.q-1) * (∫ x in s, absPow P.q u x ∂lebesgue P.N) / P.q := by
  have hi : Integrable (absPow 2 u) (lebesgue P.N) := by
    change Integrable (fun x => |u x| ^ (2 : ℝ)) (lebesgue P.N)
    simpa only [Real.rpow_ofNat] using hu.massL2_integrable
  have h2 : massL2 (vary s u t) = massL2 u +
      (t^2-1) * (∫ x in s, |u x|^2 ∂lebesgue P.N) := by
    simpa only [massL2, localLq, absPow, Real.rpow_ofNat] using vary_moment hs hi ht
  unfold localEnergy
  rw [h2, vary_moment hs (hu.localLq_integrable hP.q_pos) ht]
  ring

private theorem pair_scale {P : Parameters} {f g : Profile P.N}
    (a b : ℝ) (h : Integrable (coulombPairIntegrand P f g)
      ((lebesgue P.N).prod (lebesgue P.N))) :
    Integrable (coulombPairIntegrand P (a • f) (b • g))
      ((lebesgue P.N).prod (lebesgue P.N)) := by
  apply (h.const_mul (a*b)).congr
  filter_upwards with z
  simp only [coulombPairIntegrand, Pi.smul_apply, smul_eq_mul]
  ring

private theorem vary_interaction {P : Parameters} (hP : P.IsAdmissible)
    {u : Profile P.N} (hu : AdmissibleFunction P u) {s : Set (Space P.N)}
    (hs : MeasurableSet s) {t : ℝ} (ht : 0 < t) :
    interaction P (vary s u t) = interaction P u +
      2 * (t^P.p-1) * (∫ x in s, potential P u x * absPow P.p u x ∂lebesgue P.N) +
      (t^P.p-1)^2 * coulombPair P (s.indicator (absPow P.p u)) (s.indicator (absPow P.p u)) := by
  have hff : Integrable (coulombPairIntegrand P (absPow P.p u) (absPow P.p u))
      ((lebesgue P.N).prod (lebesgue P.N)) := hu.coulomb_integrable hP
  obtain ⟨hfg, hgg⟩ := hu.shell_coulomb_integrable hP hs
  have hcross : coulombPair P (absPow P.p u) (s.indicator (absPow P.p u)) =
      ∫ x in s, potential P u x * absPow P.p u x ∂lebesgue P.N := by
    rw [coulombPair_symm, coulombPair_density_eq_potential u _ (coulombPair_integrable_swap hfg)]
    rw [← integral_indicator hs]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ s <;> simp [hx]
  have htfg := pair_scale 1 (t^P.p-1) hfg
  rw [one_smul] at htfg
  have htgg := pair_scale (t^P.p-1) (t^P.p-1) hgg
  rw [(vary_admissible hu hs t).interaction_eq_coulombPair hP,
    hu.interaction_eq_coulombPair hP, vary_density u s P.p ht,
    coulombPair_add_self hff htfg htgg, coulombPair_smul_right,
    coulombPair_smul_left, coulombPair_smul_right, hcross]
  ring

private theorem power_derivative (r : ℝ) :
    HasDerivAt (fun t : ℝ => t^r - 1) r 1 := by
  simpa only [Real.one_rpow, mul_one] using
    (Real.hasDerivAt_rpow_const (x := 1) (p := r) (Or.inl one_ne_zero)).sub_const 1

private theorem stationarity {P : Parameters} (hP : P.IsAdmissible)
    {u : Profile P.N} (hu : IsPohozaevCompetitor P u)
    (hmin : ∀ w, IsPohozaevCompetitor P w → energy P u ≤ energy P w)
    {s : Set (Space P.N)} (hs : MeasurableSet s) :
    (∫ x in s, |u x|^2 ∂lebesgue P.N) + (∫ x in s, absPow P.q u x ∂lebesgue P.N) =
      ∫ x in s, potential P u x * absPow P.p u x ∂lebesgue P.N := by
  let A := ∫ x in s, |u x|^2 ∂lebesgue P.N
  let B := ∫ x in s, absPow P.q u x ∂lebesgue P.N
  let I := ∫ x in s, potential P u x * absPow P.p u x ∂lebesgue P.N
  let J := coulombPair P (s.indicator (absPow P.p u)) (s.indicator (absPow P.p u))
  let C (t : ℝ) := localEnergy P u + (t^2-1)*A/2 + (t^P.q-1)*B/P.q
  let D (t : ℝ) := interaction P u + 2*(t^P.p-1)*I + (t^P.p-1)^2*J
  have hC : C 1 = localEnergy P u := by simp [C]
  have hD : D 1 = interaction P u := by simp [D]
  have hc : HasDerivAt C (A+B) 1 := by
    have da := ((((hasDerivAt_id (1:ℝ)).pow 2).sub_const 1).mul_const A).div_const 2
    have db := ((power_derivative P.q).mul_const B).div_const P.q
    refine (((hasDerivAt_const (1:ℝ) (localEnergy P u)).add da).add db).congr_deriv ?_
    have hq := hP.q_pos
    norm_num
    field_simp
  have hd : HasDerivAt D (2*P.p*I) 1 := by
    have dp := power_derivative P.p
    refine (((hasDerivAt_const (1:ℝ) (interaction P u)).add
      ((dp.const_mul 2).mul_const I)).add ((dp.pow 2).mul_const J)).congr_deriv ?_
    simp
  have hc0 : 0 < C 1 := hC.symm ▸ hu.localEnergy_pos hP
  have hd0 : 0 < D 1 := hD.symm ▸ hu.interaction_pos hP
  have hcstr : Restoration.scalarPohozaev (P.N : ℝ) P.alpha P.p (C 1) (D 1) = 0 := by
    rw [hC, hD, Restoration.scalarPohozaev]
    exact sub_eq_zero.mpr hu.cost_balance
  have hder := Restoration.restoredEnergy_variation_hasDerivAt_at_constraint
    hP.N_pos_real hP.alpha_pos hP.p_pos hc0 hd0 hcstr hc hd
  have hloc : IsLocalMin
      (fun t => Restoration.restoredEnergy (P.N : ℝ) P.alpha P.p (C t) (D t)) 1 := by
    filter_upwards [lt_mem_nhds (by norm_num : (0:ℝ) < 1)] with t ht
    have hw := vary_admissible hu.1 hs t
    have hn := vary_nonzero hu.2.1 s ht
    have h := hmin _ (hw.restoration_competitor hP hn)
    rw [hw.restoration_energy hP hn, vary_local hP hu.1 hs ht, vary_interaction hP hu.1 hs ht] at h
    change Restoration.restoredEnergy (P.N : ℝ) P.alpha P.p (C 1) (D 1) ≤
      Restoration.restoredEnergy (P.N : ℝ) P.alpha P.p (C t) (D t)
    rw [hC, hD, hu.restoredEnergy_eq_energy hP]
    exact h
  have hzero := sub_eq_zero.mp (hloc.hasDerivAt_eq_zero hder)
  exact hzero.trans (mul_div_cancel_left₀ I (mul_ne_zero two_ne_zero hP.p_pos.ne'))

/-- A nonnegative minimizer over all real Pohozaev competitors solves the
original equation, without any auxiliary support or boundedness assumptions. -/
theorem equation {P : Parameters} (hP : P.IsAdmissible) (hp : 1 < P.p)
    {u : Profile P.N} (hu : IsPohozaevCompetitor P u) (hn : NonnegativeAE u)
    (hmin : ∀ w, IsPohozaevCompetitor P w → energy P u ≤ energy P w) :
    SatisfiesEquation P u := by
  have h2 := hu.1.massL2_integrable
  have hq := hu.1.localLq_integrable hP.q_pos
  have hi := hu.outer_integrable hP
  have hae : (fun x => |u x|^2 + absPow P.q u x) =ᵐ[lebesgue P.N]
      (fun x => potential P u x * absPow P.p u x) := by
    apply (h2.add hq).ae_eq_of_forall_setIntegral_eq _ _ hi
    intro s hs _
    simp only [Pi.add_apply]
    rw [integral_add h2.integrableOn hq.integrableOn]
    exact stationarity hP hu hmin hs
  filter_upwards [hn, hae] with x hnn hx
  by_cases hz : u x = 0
  · have hq1 : P.q - 1 ≠ 0 := by linarith [hP.q_gt_two]
    have hp1 : P.p - 1 ≠ 0 := by linarith
    simp [hz, Real.zero_rpow hq1, Real.zero_rpow hp1]
  · apply mul_right_cancel₀ hz
    rw [add_mul, mul_assoc, rpow_sub_one_mul_of_nonneg _ _ hnn hP.q_pos,
      rpow_sub_one_mul_of_nonneg _ _ hnn hP.p_pos]
    simpa only [absPow, abs_of_nonneg hnn, pow_two] using hx

end TfcVariation

namespace TfcTf000.GroundVariation

private theorem second_nonneg {f g : ℝ → ℝ} {d : ℝ}
    (hm : IsLocalMin f 0) (hf : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt f (g t) t)
    (hg : HasDerivAt g d 0) : 0 ≤ d := by
  have hz := hm.hasDerivAt_eq_zero hf.self_of_nhds
  by_contra! hd
  have he : ∀ᶠ t in 𝓝[>] (0:ℝ), g t < 0 := by
    filter_upwards [hg.tendsto_slope_zero_right.eventually (gt_mem_nhds hd),
      self_mem_nhdsWithin] with t ht ht'
    have hpos : 0 < t := ht'
    have hneg : t⁻¹ * g t < 0 := by
      simpa only [mem_Iio,zero_add,hz,sub_zero,smul_eq_mul] using ht
    exact neg_of_mul_neg_right hneg (inv_pos.mpr hpos).le
  have fall : ∀ᶠ t in 𝓝[>] (0:ℝ), f 0 ≤ f t ∧ HasDerivAt f (g t) t ∧ g t < 0 :=
    (hm.filter_mono nhdsWithin_le_nhds).and ((hf.filter_mono nhdsWithin_le_nhds).and he)
  obtain ⟨b,hb,hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp fall
  have hf' : ContinuousOn f (Icc 0 b) := by
    intro x hx
    rcases hx.1.eq_or_lt with rfl|hl
    · exact hf.self_of_nhds.continuousAt.continuousWithinAt
    · exact (hsub ⟨hl,hx.2⟩).2.1.continuousAt.continuousWithinAt
  obtain ⟨c,hc,hce⟩ := exists_hasDerivAt_eq_slope f g hb hf'
    (fun x hx => (hsub ⟨hx.1,hx.2.le⟩).2.1)
  have hn := (hsub ⟨hc.1,hc.2.le⟩).2.2
  rw [hce] at hn
  exact hn.not_ge (div_nonneg (sub_nonneg.mpr (hsub ⟨hb,le_rfl⟩).1) (sub_nonneg.mpr hb.le))

private theorem scalar_bound {R R' : ℝ → ℝ} {D H J s r : ℝ}
    (hr : R 0 = 1)
    (hm : ∀ᶠ t in 𝓝 (0:ℝ), D + 2*t*H + t^2*J ≤ D * R t ^ s)
    (hd : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt R (R' t) t)
    (hdd : HasDerivAt R' r 0) :
    2 * J ≤ D * (s * (s-1) * R' 0 * R' 0 + s * r) := by
  let f := fun t : ℝ => D * R t ^ s - (D + 2*t*H + t^2*J)
  let g := fun t : ℝ => D * (s * R t ^ (s-1) * R' t) - (2*H + 2*t*J)
  have hpos : ∀ᶠ t in 𝓝 (0:ℝ), R t ≠ 0 :=
    hd.self_of_nhds.continuousAt.eventually_ne (by rw [hr]; norm_num)
  have hmin : IsLocalMin f 0 := by
    filter_upwards [hm] with t ht
    change f 0 ≤ f t
    simpa [f,hr] using sub_nonneg.mpr ht
  have df : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt f (g t) t := by
    filter_upwards [hd,hpos] with t ht ht'
    have hi := hasDerivAt_id' t
    have h1 := (((hi.const_mul 2).mul_const H).const_add D).add ((hi.pow 2).mul_const J)
    convert ((ht.rpow_const (p := s) (Or.inl ht')).const_mul D).sub h1 using 1
    simp only [g,Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
    ring
  have dg : HasDerivAt g (D * (s * (s-1) * R' 0 * R' 0 + s * r) - 2*J) 0 := by
    have h1 := (hd.self_of_nhds.rpow_const (p := s-1) (Or.inl hpos.self_of_nhds)).const_mul s
    have h2 := (((hasDerivAt_id' (0:ℝ)).const_mul 2).mul_const J).const_add (2*H)
    convert ((h1.mul hdd).const_mul D).sub h2 using 1
    simp only [hr,Real.one_rpow,mul_one]
    ring
  exact sub_nonneg.mp (second_nonneg hmin df dg)

section Moments
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {g k : X → ℝ} {K : ℝ}

private def small (K : ℝ) := {t : ℝ | |t| * K < 1/2}

private theorem small_open (K : ℝ) : IsOpen (small K) :=
  isOpen_lt (continuous_abs.mul continuous_const) continuous_const

private theorem small_mem (K : ℝ) : small K ∈ 𝓝 0 :=
  (small_open K).mem_nhds (by simp [small])

omit [MeasurableSpace X] in
private theorem tube (hb : ∀ x, |k x| ≤ K) {t : ℝ} (ht : t ∈ small K) (x : X) :
    1/2 < 1 + t*k x ∧ 1 + t*k x < 2 := by
  have h : |t*k x| < 1/2 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (hb x) (abs_nonneg _)).trans_lt ht
  constructor <;> linarith [abs_lt.mp h]

private def moment (μ : Measure X) (g k : X → ℝ) (r t : ℝ) : ℝ :=
  ∫ x, g x * (1+t*k x)^r ∂μ

private theorem moment_deriv (hg : Integrable g μ) (hk : AEStronglyMeasurable k μ)
    (hb : ∀ x, |k x| ≤ K) (r : ℝ) {t : ℝ} (ht : t ∈ small K) :
    HasDerivAt (moment μ g k r) (r * moment μ (g*k) k (r-1) t) t := by
  let F := fun s x => g x * (1+s*k x)^r
  let G := fun s x => r * (g x*k x * (1+s*k x)^(r-1))
  let B := fun p : ℝ => max ((1/2:ℝ)^p) ((2:ℝ)^p)
  have hf (s p : ℝ) : AEStronglyMeasurable (fun x => (1+s*k x)^p) μ :=
    ((aemeasurable_const.add (aemeasurable_const.mul hk.aemeasurable)).pow_const p).aestronglyMeasurable
  have hB (s : ℝ) (hs : s ∈ small K) (x : X) (p : ℝ) : ‖(1+s*k x)^p‖ ≤ B p := by
    obtain ⟨h1,h2⟩ := tube hb hs x
    have hn : 0 < 1+s*k x := by linarith
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hn.le _)]
    rcases le_total p 0 with hp|hp
    · exact (Real.rpow_le_rpow_of_nonpos (by norm_num : (0:ℝ) < 1/2) h1.le hp).trans
        (le_max_left _ _)
    · exact (Real.rpow_le_rpow hn.le h2.le hp).trans (le_max_right _ _)
  have hi : Integrable (F t) μ :=
    hg.mul_bdd (hf t r) (Eventually.of_forall fun x => hB t ht x r)
  have hm : AEStronglyMeasurable (G t) μ :=
    ((hg.aestronglyMeasurable.mul hk).mul (hf t (r-1))).const_mul r
  let M := fun x => |r| * (‖g x‖ * K * B (r-1))
  have hdom : ∀ᵐ x ∂μ, ∀ s ∈ small K, ‖G s x‖ ≤ M x := by
    filter_upwards with x s hs
    simp only [G,M,norm_mul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (mul_le_mul
      (mul_le_mul_of_nonneg_left (hb x) (abs_nonneg _))
      (by simpa only [Real.norm_eq_abs] using hB s hs x (r-1)) (abs_nonneg _)
      (mul_nonneg (abs_nonneg _) ((abs_nonneg _).trans (hb x)))) (abs_nonneg _)
  have hm' : Integrable M μ := ((hg.norm.mul_const K).mul_const (B (r-1))).const_mul |r|
  have hd : ∀ᵐ x ∂μ, ∀ s ∈ small K, HasDerivAt (fun z => F z x) (G s x) s := by
    filter_upwards with x s hs
    have hn : 0 < 1+s*k x := by linarith [(tube hb hs x).1]
    have hf' := ((hasDerivAt_id' s).mul_const (k x)).const_add 1
    convert (hf'.rpow_const (p := r) (Or.inl hn.ne')).const_mul (g x) using 1
    unfold G
    ring
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
    ((small_open K).mem_nhds ht)
    (Eventually.of_forall fun s => hg.aestronglyMeasurable.mul (hf s r))
    hi hm hdom hm' hd).2
  simp only [G,integral_const_mul] at h
  exact h

private theorem moment_zero (μ : Measure X) (g k : X → ℝ) (r : ℝ) :
    moment μ g k r 0 = ∫ x, g x ∂μ := by simp [moment]

end Moments

variable {P : Parameters} {u k : Profile P.N} {K : ℝ}

/-- The spatially restored comparison holds for arbitrary real competitors. -/
theorem compare_cost (hu : IsGroundState P u) {w : Profile P.N}
    (hw : AdmissibleFunction P w) (hz : NonzeroAE w) :
    interaction P w ≤ interaction P u *
      (localEnergy P w / localEnergy P u)^(((P.N:ℝ) + P.alpha) / P.N) := by
  have huC := hu.localEnergy_pos
  have hwC := hw.localEnergy_pos hu.1 hz
  let z := (localEnergy P w / localEnergy P u) ^ ((P.N:ℝ)⁻¹)
  have hp : 0 < z := by unfold z; positivity
  have hn : z ^ (P.N:ℝ) = localEnergy P w / localEnergy P u :=
    Real.rpow_inv_rpow (by positivity) hu.1.N_pos_real.ne'
  have hd : localEnergy P (dilate z⁻¹ w) = localEnergy P u := by
    rw [localEnergy_dilate P w (inv_pos.mpr hp), ← Real.rpow_natCast,Real.inv_rpow hp.le,hn]
    field_simp
  have h := hu.interaction_le_of_localEnergy_eq (hw.dilate (inv_pos.mpr hp))
    (hz.dilate (inv_pos.mpr hp)) hd
  rw [interaction_dilate P w (inv_pos.mpr hp),Real.inv_rpow hp.le,
    inv_mul_le_iff₀ (by positivity),mul_comm] at h
  unfold z at h
  rw [← Real.rpow_mul (by positivity),inv_mul_eq_div] at h
  exact h

private def trial (P : Parameters) (u k : Profile P.N) (t : ℝ) : Profile P.N :=
  fun x => (1+t*k x)^(1/P.p) * u x

private theorem trial_mem (hu : IsGroundState P u) (hk : AEStronglyMeasurable k (lebesgue P.N))
    (hb : ∀ x, |k x| ≤ K) {t : ℝ} (ht : t ∈ small K) :
    AdmissibleFunction P (trial P u k t) ∧ NonzeroAE (trial P u k t) := by
  have hpos (x : Space P.N) : 0 < 1+t*k x := by linarith [(tube hb ht x).1]
  have hm : AEStronglyMeasurable (trial P u k t) (lebesgue P.N) :=
    (((aemeasurable_const.add (aemeasurable_const.mul hk.aemeasurable)).pow_const
      (1/P.p)).aestronglyMeasurable).mul hu.isSolution.1.1.aestronglyMeasurable
  have hh : ∀ᵐ x ∂lebesgue P.N, ‖trial P u k t x‖ ≤ (2:ℝ)^(1/P.p)*‖u x‖ := by
    filter_upwards with x
    rw [trial,norm_mul,Real.norm_of_nonneg (Real.rpow_nonneg (hpos x).le _)]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (hpos x).le (tube hb ht x).2.le
      (one_div_pos.mpr hu.1.p_pos).le) (norm_nonneg _)
  refine ⟨⟨hu.isSolution.1.1.of_le_mul hm hh,hu.isSolution.1.2.of_le_mul hm hh⟩,?_⟩
  intro he
  apply hu.isSolution.2.2.1
  filter_upwards [he] with x hx
  exact (mul_eq_zero.mp hx).resolve_left (Real.rpow_pos_of_pos (hpos x) _).ne'

private theorem trial_power (hb : ∀ x, |k x| ≤ K) {t : ℝ} (ht : t ∈ small K)
    (u : Profile P.N) (r : ℝ) (x : Space P.N) :
    absPow r (trial P u k t) x = absPow r u x * (1+t*k x)^(r/P.p) := by
  have hp : 0 < 1+t*k x := by linarith [(tube hb ht x).1]
  rw [absPow,trial,abs_mul,abs_of_pos (Real.rpow_pos_of_pos hp _),
    Real.mul_rpow (Real.rpow_nonneg hp.le _) (abs_nonneg _),← Real.rpow_mul hp.le,
    one_div,inv_mul_eq_div,mul_comm,absPow]

/-- Linear and quadratic terms in a relative density variation. -/
def weight {N : ℕ} (u k : Profile N) (r : ℝ) : ℝ := ∫ x, |u x|^r * k x ∂lebesgue N

def linear (P : Parameters) (u k : Profile P.N) : ℝ :=
  weight u k 2 + weight u k P.q

def diagonal (P : Parameters) (u k : Profile P.N) : ℝ :=
  (2-P.p) * weight u (k*k) 2 + (P.q-P.p) * weight u (k*k) P.q

def pair (P : Parameters) (u k : Profile P.N) : ℝ :=
  coulombPair P (absPow P.p u * k) (absPow P.p u * k)

private theorem trial_interaction (hu : IsGroundState P u)
    (hk : AEStronglyMeasurable k (lebesgue P.N)) (hb : ∀ x, |k x| ≤ K)
    {t : ℝ} (ht : t ∈ small K) :
    interaction P (trial P u k t) = interaction P u +
      2*t*coulombPair P (absPow P.p u) (absPow P.p u * k) + t^2 * pair P u k := by
  let f := absPow P.p u
  let g := t • (f*k)
  let μ := (lebesgue P.N).prod (lebesgue P.N)
  let : SFinite (lebesgue P.N) := by unfold lebesgue; infer_instance
  have hd : absPow P.p (trial P u k t) = f + g := by
    funext x
    rw [trial_power (P := P) hb ht,div_self hu.1.p_pos.ne',Real.rpow_one]
    simp only [f,g,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply]
    ring
  have hff : Integrable (coulombPairIntegrand P f f) μ :=
    hu.isSolution.1.coulomb_integrable hu.1
  have ht' (x : Space P.N) : ‖t*k x‖ ≤ |t| * K := by
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (hb x) (abs_nonneg t)
  have hfg : Integrable (coulombPairIntegrand P f g) μ := by
    apply (hff.mul_bdd (hk.comp_snd.const_mul t) (Eventually.of_forall fun z => ht' z.2)).congr
    filter_upwards with z
    simp only [coulombPairIntegrand,g,Pi.smul_apply,smul_eq_mul,Pi.mul_apply]
    ring
  have hgg : Integrable (coulombPairIntegrand P g g) μ := by
    apply (hfg.mul_bdd (hk.comp_fst.const_mul t) (Eventually.of_forall fun z => ht' z.1)).congr
    filter_upwards with z
    simp only [coulombPairIntegrand,g,Pi.smul_apply,smul_eq_mul,Pi.mul_apply]
    ring
  rw [(trial_mem hu hk hb ht).1.interaction_eq_coulombPair hu.1,
    hu.isSolution.1.interaction_eq_coulombPair hu.1,hd,coulombPair_add_self hff hfg hgg]
  unfold g f pair
  rw [coulombPair_smul_right,coulombPair_smul_left,coulombPair_smul_right]
  ring

private def cost (P : Parameters) (u k : Profile P.N) (t : ℝ) :=
  moment (lebesgue P.N) (absPow 2 u) k (2/P.p) t / 2 +
    moment (lebesgue P.N) (absPow P.q u) k (P.q/P.p) t / P.q

private def speed (P : Parameters) (u k : Profile P.N) (t : ℝ) :=
  ((2/P.p)*moment (lebesgue P.N) (absPow 2 u * k) k (2/P.p-1) t) / 2 +
    ((P.q/P.p)*moment (lebesgue P.N) (absPow P.q u * k) k (P.q/P.p-1) t) / P.q

private theorem trial_cost (hb : ∀ x, |k x| ≤ K) {t : ℝ} (ht : t ∈ small K) :
    localEnergy P (trial P u k t) = cost P u k t := by
  have h (r : ℝ) : absPow r (trial P u k t) =
      fun x => absPow r u x * (1+t*k x)^(r/P.p) := funext (trial_power hb ht u r)
  have h2 : massL2 (trial P u k t) = localLq 2 (trial P u k t) := by
    simp only [massL2,localLq,absPow,Real.rpow_two]
  rw [localEnergy,h2,localLq,localLq,h,h]
  rfl

private theorem cost_zero (P : Parameters) (u k : Profile P.N) :
    cost P u k 0 = localEnergy P u := by
  simp only [cost,moment_zero,localEnergy,absPow,Real.rpow_two,localLq,massL2]

private theorem speed_zero (hu : IsGroundState P u) (k : Profile P.N) :
    speed P u k 0 = linear P u k / P.p := by
  have hp := hu.1.p_pos
  have hq := hu.1.q_pos
  simp only [speed,moment_zero,linear,weight,absPow,Pi.mul_apply]
  field_simp

private theorem speed_deriv (hu : IsGroundState P u)
    (hk : AEStronglyMeasurable k (lebesgue P.N)) (hb : ∀ x, |k x| ≤ K) :
    HasDerivAt (speed P u k) (diagonal P u k / P.p^2) 0 := by
  have hp := hu.1.p_pos
  have hq := hu.1.q_pos
  have h2 : Integrable (absPow 2 u) (lebesgue P.N) := by
    change Integrable (fun x => |u x| ^ (2:ℝ)) (lebesgue P.N)
    simpa only [Real.rpow_two] using hu.isSolution.1.massL2_integrable
  have hq' := hu.isSolution.1.localLq_integrable hq
  have hh {g : Profile P.N} (hi : Integrable g (lebesgue P.N)) :
      Integrable (g * k) (lebesgue P.N) :=
    hi.mul_bdd hk (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hb x)
  have ht : (0:ℝ) ∈ small K := mem_of_mem_nhds (small_mem K)
  have d2 := (moment_deriv (hh h2) hk hb (2/P.p-1) ht).const_mul (2/P.p)
  have dq := (moment_deriv (hh hq') hk hb (P.q/P.p-1) ht).const_mul (P.q/P.p)
  convert (d2.div_const 2).add (dq.div_const P.q) using 1 <;> try rfl
  simp only [moment_zero,diagonal,weight,absPow,Pi.mul_apply,mul_assoc]
  field_simp

private theorem cost_deriv (hu : IsGroundState P u)
    (hk : AEStronglyMeasurable k (lebesgue P.N)) (hb : ∀ x, |k x| ≤ K)
    {t : ℝ} (ht : t ∈ small K) : HasDerivAt (cost P u k) (speed P u k t) t := by
  have h2 : Integrable (absPow 2 u) (lebesgue P.N) := by
    change Integrable (fun x => |u x| ^ (2:ℝ)) (lebesgue P.N)
    simpa only [Real.rpow_two] using hu.isSolution.1.massL2_integrable
  have hq := hu.isSolution.1.localLq_integrable hu.1.q_pos
  exact ((moment_deriv h2 hk hb (2/P.p) ht).div_const 2).add
    ((moment_deriv hq hk hb (P.q/P.p) ht).div_const P.q)

private theorem simplify_bound {n a p C D L W J : ℝ} (hn : 0 < n) (ha : 0 < a)
    (hp : 0 < p) (hD : 0 < D) (hc : n*C = (n+a)*D/(2*p))
    (h : 2*J ≤ D * (((n+a)/n) * (((n+a)/n)-1) * (L/p/C) * (L/p/C) +
      ((n+a)/n) * (W/p^2/C))) :
    p * J ≤ W + 2*p*a/(n+a) * L^2 / D := by
  have he : C = (n+a)*D/(2*p)/n := (eq_div_iff hn.ne').mpr ((mul_comm _ _).trans hc)
  rw [he] at h
  field_simp at h ⊢
  linarith

/-- Upper bound for the signed Riesz quadratic form on every bounded
relative density perturbation. The rank-one correction comes from the
spatial restoration, independently of the profile's radiality. -/
theorem second_variation (hu : IsGroundState P u)
    (hk : AEStronglyMeasurable k (lebesgue P.N)) (hb : ∀ x, |k x| ≤ K) :
    P.p * pair P u k ≤ diagonal P u k +
      2*P.p*P.alpha/((P.N:ℝ)+P.alpha) * (linear P u k)^2 / interaction P u := by
  let C := localEnergy P u
  let R := fun t => cost P u k t / C
  let R' := fun t => speed P u k t / C
  have h0 : R 0 = 1 := by unfold R; rw [cost_zero]; exact div_self hu.localEnergy_pos.ne'
  have hr : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt R (R' t) t := by
    filter_upwards [small_mem K] with t ht
    exact (cost_deriv hu hk hb ht).div_const C
  have hm : ∀ᶠ t in 𝓝 (0:ℝ), interaction P u +
      2*t*coulombPair P (absPow P.p u) (absPow P.p u * k) + t^2 * pair P u k ≤
      interaction P u * R t ^ (((P.N:ℝ)+P.alpha)/P.N) := by
    filter_upwards [small_mem K] with t ht
    obtain ⟨hw,hz⟩ := trial_mem hu hk hb ht
    have h := compare_cost hu hw hz
    rw [trial_interaction hu hk hb ht,trial_cost hb ht] at h
    exact h
  have h := scalar_bound h0 hm hr ((speed_deriv hu hk hb).div_const C)
  unfold R' at h
  rw [speed_zero hu] at h
  exact simplify_bound hu.1.N_pos_real hu.1.alpha_pos hu.1.p_pos
    (hu.isPohozaevCompetitor.interaction_pos hu.1) hu.isPohozaevCompetitor.cost_balance h

/-! ### Extending the estimate to the weighted square-integrable domain -/

def Test (P : Parameters) (u k : Profile P.N) : Prop :=
  AEStronglyMeasurable k (lebesgue P.N) ∧
    Integrable (fun x => |u x|^(2:ℝ) * (k x)^2) (lebesgue P.N) ∧
    Integrable (fun x => |u x|^P.q * (k x)^2) (lebesgue P.N)

private theorem int2 (hu : IsGroundState P u) :
    Integrable (fun x => |u x|^(2:ℝ)) (lebesgue P.N) := by
  simpa only [Real.rpow_two] using hu.isSolution.1.massL2_integrable

private theorem int1 {r : ℝ} (hk : AEStronglyMeasurable k (lebesgue P.N))
    (h0 : Integrable (fun x => |u x|^r) (lebesgue P.N))
    (h2 : Integrable (fun x => |u x|^r * (k x)^2) (lebesgue P.N)) :
    Integrable (fun x => |u x|^r * k x) (lebesgue P.N) := by
  apply (h0.add h2).mono' (h0.aestronglyMeasurable.mul hk)
  filter_upwards with x
  simp only [Pi.add_apply,Pi.mul_apply,Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  have h : |k x| ≤ 1 + k x ^ 2 := by nlinarith [sq_abs (k x),sq_nonneg (|k x| - 1/2)]
  simpa only [mul_add,mul_one] using mul_le_mul_of_nonneg_left h
    (Real.rpow_nonneg (abs_nonneg (u x)) r)

private theorem base_nonneg (hu : IsGroundState P u) (z : Space P.N × Space P.N) :
    0 ≤ coulombPairIntegrand P (absPow P.p u) (absPow P.p u) z :=
  mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
    (mul_nonneg (rieszKernel_nonneg hu.1.alpha_pos hu.1.alpha_lt_N _)
      (Real.rpow_nonneg (abs_nonneg _) _))

private theorem weighted_left (hu : IsGroundState P u) (hk : Test P u k) :
    Integrable (fun z => coulombPairIntegrand P (absPow P.p u) (absPow P.p u) z * k z.1 ^ 2)
      ((lebesgue P.N).prod (lebesgue P.N)) := by
  let : SFinite (lebesgue P.N) := by unfold lebesgue; infer_instance
  let F := coulombPairIntegrand P (absPow P.p u) (absPow P.p u)
  have hF : Integrable F ((lebesgue P.N).prod (lebesgue P.N)) :=
    hu.isSolution.1.coulomb_integrable hu.1
  have hm : AEStronglyMeasurable (fun z => F z * (k z.1)^2)
      ((lebesgue P.N).prod (lebesgue P.N)) := hF.aestronglyMeasurable.mul (hk.1.comp_fst.pow 2)
  refine (integrable_prod_iff hm).mpr ?_
  constructor
  · filter_upwards [hF.prod_right_ae] with x hx
    change Integrable (fun y => F (x,y) * k x ^ 2) (lebesgue P.N)
    exact hx.mul_const (k x ^ 2)
  · apply (hk.2.1.add hk.2.2).congr
    filter_upwards [hu.isSolution.interaction_integrand_eq_local hu.1] with x hx
    change |u x|^(2:ℝ) * k x^2 + |u x|^P.q * k x^2 =
      ∫ y, ‖F (x,y) * k x^2‖ ∂lebesgue P.N
    have hn (y : Space P.N) : ‖F (x,y) * k x^2‖ = F (x,y) * k x^2 :=
      Real.norm_of_nonneg (mul_nonneg (base_nonneg hu _) (sq_nonneg _))
    have he : (∫ y, F (x,y) ∂lebesgue P.N) = |u x|^2 + |u x|^P.q := by
      simp only [F,coulombPairIntegrand]
      rw [integral_const_mul,mul_comm]
      exact hx
    simp only [hn,integral_mul_const,he,Real.rpow_two,add_mul]

theorem pair_integrable (hu : IsGroundState P u) (hk : Test P u k) :
    Integrable (coulombPairIntegrand P (absPow P.p u * k) (absPow P.p u * k))
      ((lebesgue P.N).prod (lebesgue P.N)) := by
  let : SFinite (lebesgue P.N) := by unfold lebesgue; infer_instance
  let F := coulombPairIntegrand P (absPow P.p u) (absPow P.p u)
  have hm : AEStronglyMeasurable (absPow P.p u * k) (lebesgue P.N) := by
    have hm' : AEStronglyMeasurable (absPow P.p u) (lebesgue P.N) := by
      unfold absPow
      exact (hu.isSolution.1.1.aestronglyMeasurable.aemeasurable.abs.pow_const _).aestronglyMeasurable
    exact hm'.mul hk.1
  have hi := weighted_left hu hk
  apply (hi.add hi.swap).mono' (OuterShell.coulombPairIntegrand_aestronglyMeasurable hm hm)
  filter_upwards with z
  have he : coulombPairIntegrand P (absPow P.p u * k) (absPow P.p u * k) z =
      F z * (k z.1*k z.2) := by simp only [F,coulombPairIntegrand,Pi.mul_apply]; ring
  have hsym : F z.swap = F z := congrFun (coulombPairIntegrand_swap P _ _) z
  change ‖coulombPairIntegrand P _ _ z‖ ≤ F z * k z.1^2 + F z.swap * k z.2^2
  rw [he,hsym,← mul_add,norm_mul,Real.norm_of_nonneg (base_nonneg hu z),Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (base_nonneg hu z)
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (k z.1 - k z.2),sq_nonneg (k z.1 + k z.2),
    sq_nonneg (k z.1),sq_nonneg (k z.2)]

private def chop {N : ℕ} (k : Profile N) (j : ℕ) : Profile N :=
  fun x => if |k x| ≤ (j:ℝ) then k x else 0

private theorem chopped {N : ℕ} (k : Profile N) (j : ℕ) (x : Space N) :
    chop k j x = 0 ∨ chop k j x = k x := by
  unfold chop
  split <;> simp

private theorem eventually_eq {N : ℕ} (k : Profile N) (x : Space N) :
    ∀ᶠ j in atTop, chop k j x = k x := by
  obtain ⟨m,hm⟩ := exists_nat_gt |k x|
  filter_upwards [eventually_ge_atTop m] with j hj
  exact ite_eq_left (hm.le.trans (Nat.cast_le.mpr hj))

private theorem chop_bound {N : ℕ} (k : Profile N) (j : ℕ) (x : Space N) :
    |chop k j x| ≤ (j:ℝ) := by
  unfold chop
  split
  · assumption
  · simp

private theorem chop_meas {N : ℕ} {k : Profile N}
    (hk : AEStronglyMeasurable k (lebesgue N)) (j : ℕ) :
    AEStronglyMeasurable (chop k j) (lebesgue N) := by
  have hm : Measurable (fun a : ℝ => if |a| ≤ (j:ℝ) then a else 0) :=
    Measurable.ite (measurableSet_le measurable_abs measurable_const) measurable_id measurable_const
  exact (hm.comp_aemeasurable hk.aemeasurable).aestronglyMeasurable

private theorem clip_limit {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}
    {F : ℕ → X → ℝ} (hf : Integrable f μ) (hm : ∀ j, AEStronglyMeasurable (F j) μ)
    (hb : ∀ j x, F j x = 0 ∨ F j x = f x) (he : ∀ x, ∀ᶠ j in atTop, F j x = f x) :
    Tendsto (fun j => ∫ x, F j x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence (fun x => ‖f x‖) hm hf.norm
  · intro j
    filter_upwards with x
    rcases hb j x with hx | hx <;> simp [hx]
  · filter_upwards with x
    apply tendsto_const_nhds.congr'
    filter_upwards [he x] with j hj using hj.symm

private theorem chop_weight {r : ℝ} (hk : AEStronglyMeasurable k (lebesgue P.N))
    (h0 : Integrable (fun x => |u x|^r) (lebesgue P.N))
    (h2 : Integrable (fun x => |u x|^r * (k x)^2) (lebesgue P.N)) :
    Tendsto (fun j => weight u (chop k j) r) atTop (𝓝 (weight u k r)) ∧
    Tendsto (fun j => weight u (chop k j * chop k j) r) atTop (𝓝 (weight u (k*k) r)) := by
  unfold weight
  constructor
  · refine clip_limit (int1 (P := P) hk h0 h2) (fun j => h0.aestronglyMeasurable.mul
      (chop_meas hk j)) ?_ ?_
    · intro j x
      rcases chopped k j x with h | h <;> simp [h]
    · intro x
      filter_upwards [eventually_eq k x] with j hj
      rw [hj]
  · simp only [Pi.mul_apply,← sq]
    refine clip_limit h2 (fun j => h0.aestronglyMeasurable.mul
      ((chop_meas hk j).pow 2)) ?_ ?_
    · intro j x
      rcases chopped k j x with h | h <;> simp [h]
    · intro x
      filter_upwards [eventually_eq k x] with j hj
      rw [hj]

private theorem chop_pair (hu : IsGroundState P u) (hk : Test P u k) :
    Tendsto (fun j => pair P u (chop k j)) atTop (𝓝 (pair P u k)) := by
  let : SFinite (lebesgue P.N) := by unfold lebesgue; infer_instance
  unfold pair coulombPair
  refine clip_limit (pair_integrable hu hk) ?_ ?_ ?_
  · intro j
    have hf : AEStronglyMeasurable (absPow P.p u) (lebesgue P.N) :=
      (hu.isSolution.1.1.aestronglyMeasurable.aemeasurable.abs.pow_const _).aestronglyMeasurable
    have hm := hf.mul (chop_meas hk.1 j)
    exact OuterShell.coulombPairIntegrand_aestronglyMeasurable hm hm
  · intro j z
    rcases chopped k j z.1 with h | h <;> rcases chopped k j z.2 with h' | h' <;>
      simp [coulombPairIntegrand,h,h']
  · intro z
    filter_upwards [eventually_eq k z.1,eventually_eq k z.2] with j hj hj'
    simp only [coulombPairIntegrand,Pi.mul_apply,hj,hj']

/-- The sharp bound extends to all signed tests with finite weighted square integral. -/
theorem second_variation_full (hu : IsGroundState P u) (hk : Test P u k) :
    P.p * pair P u k ≤ diagonal P u k +
      2*P.p*P.alpha/((P.N:ℝ)+P.alpha) * (linear P u k)^2 / interaction P u := by
  obtain ⟨h₂,d₂⟩ := chop_weight (P := P) hk.1 (int2 hu) hk.2.1
  obtain ⟨hq,dq⟩ := chop_weight (P := P) hk.1 (hu.isSolution.1.localLq_integrable hu.1.q_pos) hk.2.2
  exact le_of_tendsto_of_tendsto ((chop_pair hu hk).const_mul P.p)
    (((d₂.const_mul (2-P.p)).add (dq.const_mul (P.q-P.p))).add
      ((((h₂.add hq).pow 2).const_mul (2*P.p*P.alpha/((P.N:ℝ)+P.alpha))).div_const (interaction P u)))
    (Eventually.of_forall fun j => second_variation hu (chop_meas hk.1 j) (chop_bound k j))

/-! ### The negative index on the full weighted form domain -/

/-- The second variation in relative density coordinates, up to a positive factor. -/
def form (P : Parameters) (u k : Profile P.N) := diagonal P u k - P.p * pair P u k

theorem form_nonneg (hu : IsGroundState P u) (hk : Test P u k)
    (h : linear P u k = 0) : 0 ≤ form P u k := by
  apply sub_nonneg.mpr
  simpa [h] using second_variation_full hu hk

theorem one_test (hu : IsGroundState P u) : Test P u 1 := by
  refine ⟨aestronglyMeasurable_const,?_,?_⟩
  · simpa using int2 hu
  · simpa using! hu.isSolution.1.localLq_integrable hu.1.q_pos

theorem form_one_neg (hu : IsGroundState P u) (hq : P.q ≤ 2 * P.p) :
    form P u 1 < 0 := by
  have hp := hu.1.p_gt_one
  have hA := hu.isSolution.1.massL2_pos hu.isSolution.2.2.1
  have he : pair P u 1 = interaction P u := by
    rw [hu.isSolution.1.interaction_eq_coulombPair hu.1,pair,mul_one]
  have h₂ : weight u 1 2 = massL2 u := by simp [weight,massL2]
  have hq' : weight u 1 P.q = localLq P.q u := by simp [weight,localLq,absPow]
  rw [form,he,hu.isSolution.nehari hu.1,diagonal,mul_one,h₂,hq']
  linarith [mul_pos (sub_pos.mpr hp) hA,
    mul_nonneg (sub_nonneg.mpr hq) (localLq_nonneg P.q u)]

private theorem weight_comb {N : ℕ} {v k j : Profile N} {r : ℝ}
    (hk : Integrable (fun x => |v x|^r * k x) (lebesgue N))
    (hj : Integrable (fun x => |v x|^r * j x) (lebesgue N)) (a b : ℝ) :
    weight v (a • k + b • j) r = a * weight v k r + b * weight v j r := by
  have he : (fun x => |v x|^r * (a • k + b • j) x) =
      (fun x => a * (|v x|^r * k x) + b * (|v x|^r * j x)) := by
    funext x
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  unfold weight
  rw [he,integral_add (hk.const_mul a) (hj.const_mul b),integral_const_mul,integral_const_mul]

theorem linear_comb (hu : IsGroundState P u) {j : Profile P.N}
    (hk : Test P u k) (hj : Test P u j) (a b : ℝ) :
    linear P u (a • k + b • j) = a * linear P u k + b * linear P u j := by
  have hq := hu.isSolution.1.localLq_integrable hu.1.q_pos
  unfold linear
  rw [weight_comb (int1 (P := P) hk.1 (int2 hu) hk.2.1)
        (int1 (P := P) hj.1 (int2 hu) hj.2.1),
    weight_comb (int1 (P := P) hk.1 hq hk.2.2) (int1 (P := P) hj.1 hq hj.2.2)]
  ring

/-- There is a negative test, and no plane in the form domain is negative definite.
This also holds if tests are restricted to radial functions, since the negative
test is constant. No regularity or spectral realization of the operator is needed. -/
theorem index_one (hu : IsGroundState P u) (hq : P.q ≤ 2 * P.p) :
    (Test P u 1 ∧ form P u 1 < 0) ∧
    ∀ k j : Profile P.N, (∀ a b : ℝ, Test P u (a • k + b • j)) →
      ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ 0 ≤ form P u (a • k + b • j) := by
  refine ⟨⟨one_test hu,form_one_neg hu hq⟩,?_⟩
  intro k j h
  have hk : Test P u k := by simpa using h 1 0
  have hj : Test P u j := by simpa using h 0 1
  by_cases hz : linear P u k = 0
  · exact ⟨1,0,Or.inl one_ne_zero,by simpa using form_nonneg hu hk hz⟩
  refine ⟨-linear P u j,linear P u k,Or.inr hz,form_nonneg hu (h _ _) ?_⟩
  rw [linear_comb hu hk hj]
  ring

/-! ### One-sided comparison with a compressed stationary solution -/

/-- The part of |u|^p above |v|^p, as a fraction of the first density.
Its value on the zero set of u is immaterial to all weighted integrals. -/
def excessFraction (P : Parameters) (u v : Profile P.N) : Profile P.N :=
  fun x => max 0 (1 - absPow P.p v x / absPow P.p u x)

theorem over_bounds (P : Parameters) (u v : Profile P.N) (x : Space P.N) :
    0 ≤ excessFraction P u v x ∧ excessFraction P u v x ≤ 1 := by
  unfold excessFraction absPow
  exact ⟨le_max_left _ _,max_le zero_le_one (sub_le_self _ (by positivity))⟩

variable {v : Profile P.N}

private theorem over_meas (hu : IsGroundState P u) (hv : AdmissibleFunction P v) :
    AEStronglyMeasurable (excessFraction P u v) (lebesgue P.N) := by
  have h (w : Profile P.N) (hw : AdmissibleFunction P w) :
      AEMeasurable (absPow P.p w) (lebesgue P.N) :=
    hw.1.aestronglyMeasurable.aemeasurable.abs.pow_const _
  exact (aemeasurable_const.max (aemeasurable_const.sub
    ((h v hv).div (h u hu.isSolution.1)))).aestronglyMeasurable

private theorem over_abs (P : Parameters) (u v : Profile P.N) (x : Space P.N) :
    |excessFraction P u v x| ≤ 1 := by
  rw [abs_of_nonneg (over_bounds P u v x).1]
  exact (over_bounds P u v x).2

private theorem tangent {p r x y k : ℝ} (hp : 0 < p) (hr : p ≤ r) (hr' : r ≤ 2*p)
    (hx : 0 < x) (hy : 0 < y) (hk : k = max 0 (1 - y^p / x^p)) :
    (r-p) * (x^r * (k*k)) ≤ p * (x^p * k) * (x^(r-p) - y^(r-p)) := by
  have hk0 : 0 ≤ k := hk.symm ▸ le_max_left _ _
  rcases hk0.eq_or_lt with h | h
  · simp [← h]
  have hpos : 0 < 1 - y^p/x^p := by
    by_contra! hn
    rw [max_eq_left hn] at hk
    exact h.ne hk.symm
  have hk' := hk.trans (max_eq_right hpos.le)
  have h1 : 0 ≤ y^p/x^p := by positivity
  have ht := rpow_one_add_le_one_add_mul_self (s := -k) (by linarith)
    (div_nonneg (sub_nonneg.mpr hr) hp.le) ((div_le_one hp).mpr (by linarith))
  rw [show 1 + -k = y^p/x^p by linarith,← Real.div_rpow hy.le hx.le,
    ← Real.rpow_mul (div_nonneg hy.le hx.le),mul_div_cancel₀ _ hp.ne',
    Real.div_rpow hy.le hx.le] at ht
  have ht' := (div_le_iff₀ (Real.rpow_pos_of_pos hx (r-p))).mp ht
  have hl : p * y^(r-p) ≤ (p - (r-p)*k) * x^(r-p) := by
    convert mul_le_mul_of_nonneg_left ht' hp.le using 1
    field_simp
    ring
  have he : x^r = x^p * x^(r-p) := by
    rw [← Real.rpow_add hx]; ring_nf
  rw [he]
  nlinarith only [mul_le_mul_of_nonneg_left hl (mul_nonneg
    (Real.rpow_nonneg hx.le p) hk0)]

private theorem over_test (hu : IsGroundState P u) (hv : AdmissibleFunction P v) :
    Test P u (excessFraction P u v) := by
  have hm := over_meas hu hv
  have hb : ∀ᵐ x ∂lebesgue P.N, ‖(excessFraction P u v x)^2‖ ≤ (1:ℝ) := by
    filter_upwards with x
    rw [norm_pow,Real.norm_eq_abs]
    exact pow_le_one₀ (abs_nonneg _) (over_abs P u v x)
  have hm' : AEStronglyMeasurable (fun x => (excessFraction P u v x)^2) (lebesgue P.N) := hm.pow 2
  exact ⟨hm,(int2 hu).mul_bdd hm' hb,(hu.isSolution.1.localLq_integrable
    hu.1.q_pos).mul_bdd hm' hb⟩

private theorem density_le (P : Parameters) (u v : Profile P.N) (y : Space P.N) :
    absPow P.p u y - absPow P.p v y ≤ absPow P.p u y * excessFraction P u v y := by
  have hj : 0 ≤ absPow P.p v y := Real.rpow_nonneg (abs_nonneg _) _
  have hi : 0 ≤ absPow P.p u y := Real.rpow_nonneg (abs_nonneg _) _
  rcases hi.eq_or_lt with h|h
  · rw [← h,zero_mul]
    linarith
  have ht := mul_le_mul_of_nonneg_left (le_max_right 0
    (1 - absPow P.p v y / absPow P.p u y)) h.le
  rw [mul_sub,mul_one,mul_div_cancel₀ _ h.ne'] at ht
  exact ht

private theorem row_lower (hu : IsGroundState P u) (hv : AdmissibleFunction P v) :
    let h := absPow P.p u * excessFraction P u v
    ∀ᵐ x ∂lebesgue P.N, h x * (potential P u x - potential P v x) ≤
      ∫ y, coulombPairIntegrand P h h (x,y) ∂lebesgue P.N := by
  let : SFinite (lebesgue P.N) := by unfold lebesgue; infer_instance
  let h := absPow P.p u * excessFraction P u v
  have hi := pair_integrable hu (over_test hu hv)
  filter_upwards [hu.isSolution.1.potential_integrable_ae hu.1,
    hv.potential_integrable_ae hu.1,hi.prod_right_ae] with x hx hy hz
  have hh : 0 ≤ h x := mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (over_bounds P u v x).1
  change h x * (potential P u x - potential P v x) ≤ _
  unfold potential
  rw [← integral_sub hx hy,← integral_const_mul]
  refine integral_mono ((hx.sub hy).const_mul (h x)) hz ?_
  intro y
  change h x * (_ * absPow P.p u y - _ * absPow P.p v y) ≤
    h x * (rieszKernel P.N P.alpha (x-y) * h y)
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (density_le P u v y)
    (rieszKernel_nonneg hu.1.alpha_pos hu.1.alpha_lt_N _)) hh

private theorem local_lower {p q x y k c : ℝ} (hp : 1 < p) (hp' : p ≤ 2) (hq : 2 < q)
    (hq' : q ≤ 2*p) (hx : 0 < x) (hy : 0 < y) (hc : 0 ≤ c)
    (hk : k = max 0 (1 - y^p / x^p)) :
    c * ((2-p)*(x^(2:ℝ)*(k*k)) + (q-p)*(x^q*(k*k))) +
      (1-c)*p * (x^(2:ℝ)*k + x^q*k) ≤
      p * (x^p*k * ((x^(2-p)+x^(q-p)) - c*(y^(2-p)+y^(q-p)))) := by
  have h₂ := tangent (by linarith : 0 < p) hp' (by linarith) hx hy hk
  have hq₂ := tangent (by linarith : 0 < p) (hp'.trans hq.le) hq' hx hy hk
  have h₂' : x^(2:ℝ) = x^p*x^(2-p) := by rw [← Real.rpow_add hx]; ring_nf
  have hq' : x^q = x^p*x^(q-p) := by rw [← Real.rpow_add hx]; ring_nf
  rw [h₂'] at h₂
  rw [hq'] at hq₂
  rw [h₂',hq']
  linarith only [mul_le_mul_of_nonneg_left (add_le_add h₂ hq₂) hc]

/-- Against a competitor whose potential has a factor c, the positive density
excess gives a lower bound on the same signed quadratic form. -/
theorem excess_lower (hu : IsGroundState P u) (hv : AdmissibleFunction P v)
    (hp : P.p ≤ 2) (hq : P.q ≤ 2*P.p) {c : ℝ} (hc : 0 ≤ c)
    (hs : ∀ᵐ x ∂lebesgue P.N, 0 < u x ∧
      potential P u x = u x^(2-P.p) + u x^(P.q-P.p))
    (ht : ∀ᵐ x ∂lebesgue P.N, 0 < v x ∧
      potential P v x = c * (v x^(2-P.p) + v x^(P.q-P.p))) :
    let k := excessFraction P u v
    c * diagonal P u k + (1-c)*P.p * linear P u k ≤ P.p * pair P u k := by
  let : SFinite (lebesgue P.N) := by unfold lebesgue; infer_instance
  let k := excessFraction P u v
  let H := coulombPairIntegrand P (absPow P.p u * k) (absPow P.p u * k)
  have hk : Test P u k := over_test hu hv
  have hi := pair_integrable hu hk
  have h2 := int1 (P := P) hk.1 (int2 hu) hk.2.1
  have hq' := int1 (P := P) hk.1 (hu.isSolution.1.localLq_integrable hu.1.q_pos) hk.2.2
  have d2 : Integrable (fun x => |u x|^(2:ℝ) * (k*k) x) (lebesgue P.N) := by
    simpa only [Pi.mul_apply,← sq] using hk.2.1
  have dq : Integrable (fun x => |u x|^P.q * (k*k) x) (lebesgue P.N) := by
    simpa only [Pi.mul_apply,← sq] using hk.2.2
  have hI := (((d2.const_mul (2-P.p)).add (dq.const_mul (P.q-P.p))).const_mul c).add
    ((h2.add hq').const_mul ((1-c)*P.p))
  have hJ : Integrable (fun x => P.p * (∫ y, H (x,y) ∂lebesgue P.N)) (lebesgue P.N) :=
    hi.integral_prod_left.const_mul _
  have h := integral_mono_ae hI hJ (by
    filter_upwards [hs,ht,row_lower hu hv] with x hx hy hh
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hh hu.1.p_pos.le)
    simp only [Pi.add_apply,Pi.mul_apply,k,hx.2,hy.2,absPow,abs_of_pos hx.1]
    apply local_lower hu.1.p_gt_one hp hu.1.q_gt_two hq hx.1 hy.1 hc
    simp only [excessFraction,absPow,abs_of_pos hx.1,abs_of_pos hy.1])
  rw [integral_add' (((d2.const_mul (2-P.p)).add (dq.const_mul (P.q-P.p))).const_mul c)
    ((h2.add hq').const_mul ((1-c)*P.p))] at h
  simp only [integral_const_mul] at h
  rw [integral_add' (d2.const_mul _) (dq.const_mul _),integral_add' h2 hq'] at h
  simp only [integral_const_mul] at h
  dsimp only
  unfold pair coulombPair
  rw [integral_prod _ hi]
  exact h

private theorem weight_nonneg {N : ℕ} {v k : Profile N} (hk : ∀ x, 0 ≤ k x) (r : ℝ) :
    0 ≤ weight v k r :=
  integral_nonneg fun x => mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hk x)

private theorem weight_sq_le {r : ℝ} (hk : AEStronglyMeasurable k (lebesgue P.N))
    (hb : ∀ x, 0 ≤ k x ∧ k x ≤ 1)
    (h0 : Integrable (fun x => |u x|^r) (lebesgue P.N))
    (h2 : Integrable (fun x => |u x|^r * (k x)^2) (lebesgue P.N)) :
    weight u (k*k) r ≤ weight u k r := by
  unfold weight
  simp only [Pi.mul_apply,← sq]
  exact integral_mono h2 (int1 (P := P) hk h0 h2) fun x =>
    mul_le_mul_of_nonneg_left (by nlinarith [(hb x).1,(hb x).2]) (Real.rpow_nonneg (abs_nonneg _) _)

private theorem diag_le (hu : IsGroundState P u) (hk : Test P u k)
    (hb : ∀ x, 0 ≤ k x ∧ k x ≤ 1) (hp : P.p ≤ 2) :
    diagonal P u k ≤ (P.q-P.p) * linear P u k := by
  have h2 := weight_sq_le (P := P) hk.1 hb (int2 hu) hk.2.1
  have hq := weight_sq_le (P := P) hk.1 hb
    (hu.isSolution.1.localLq_integrable hu.1.q_pos) hk.2.2
  have hn : 0 ≤ weight u k 2 := weight_nonneg (fun x => (hb x).1) _
  unfold diagonal linear
  rw [mul_add]
  exact add_le_add ((mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hp)).trans
    (mul_le_mul_of_nonneg_right (sub_le_sub hu.1.q_gt_two.le le_rfl) hn))
    (mul_le_mul_of_nonneg_left hq (sub_nonneg.mpr (hp.trans hu.1.q_gt_two.le)))

theorem excess_pos (hu : IsGroundState P u) (hv : AdmissibleFunction P v)
    (hne : ¬ (∀ᵐ x ∂lebesgue P.N, |u x| ≤ |v x|)) :
    0 < linear P u (excessFraction P u v) := by
  let k := excessFraction P u v
  have hk : Test P u k := over_test hu hv
  have hn (x : Space P.N) : 0 ≤ k x := (over_bounds P u v x).1
  refine add_pos_of_pos_of_nonneg ?_ (weight_nonneg hn _)
  by_contra! h
  have hi := int1 (P := P) hk.1 (int2 hu) hk.2.1
  have hz := le_antisymm h (weight_nonneg hn _)
  have he := (integral_eq_zero_iff_of_nonneg (fun x => mul_nonneg
    (Real.rpow_nonneg (abs_nonneg (u x)) (2:ℝ)) (hn x)) hi).mp hz
  apply hne
  filter_upwards [he] with x hx
  by_contra! hl
  have ha := lt_of_le_of_lt (abs_nonneg _) hl
  have hb := Real.rpow_lt_rpow (abs_nonneg _) hl hu.1.p_pos
  have ht : 0 < k x := lt_max_of_lt_right (sub_pos.mpr
    ((div_lt_one (Real.rpow_pos_of_pos ha P.p)).mpr hb))
  exact (mul_pos (Real.rpow_pos_of_pos ha (2:ℝ)) ht).ne' hx

private theorem compare_scalar {p q a c D L W I : ℝ} (hc : c ≤ 1)
    (hD : 0 < D) (hL : 0 < L) (hw : W ≤ (q-p)*L)
    (hi : c*W + (1-c)*p*L ≤ p*I) (ho : p*I ≤ W + a*L^2/D) :
    (1-c)*(2*p-q)*D ≤ a*L := by
  have h : (1-c)*(2*p-q)*L ≤ a*L^2/D := by
    linarith only [hi,ho,mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr hc)]
  apply le_of_mul_le_mul_right _ hL
  linarith only [(le_div_iff₀ hD).mp h]

/-- A strict deficit in the potential forces a quantitatively large excess.
The conclusion also applies when the two profiles have exactly matching moments. -/
theorem excess_bound (hu : IsGroundState P u) (hv : AdmissibleFunction P v)
    (hp : P.p ≤ 2) (hq : P.q ≤ 2*P.p) {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hs : ∀ᵐ x ∂lebesgue P.N, 0 < u x ∧
      potential P u x = u x^(2-P.p) + u x^(P.q-P.p))
    (ht : ∀ᵐ x ∂lebesgue P.N, 0 < v x ∧
      potential P v x = c * (v x^(2-P.p) + v x^(P.q-P.p)))
    (hne : ¬ (∀ᵐ x ∂lebesgue P.N, |u x| ≤ |v x|)) :
    (1-c)*(2*P.p-P.q)*interaction P u ≤
      2*P.p*P.alpha/((P.N:ℝ)+P.alpha) * linear P u (excessFraction P u v) :=
  compare_scalar hc' (hu.isPohozaevCompetitor.interaction_pos hu.1)
    (excess_pos hu hv hne) (diag_le hu (over_test hu hv) (over_bounds P u v) hp)
    (excess_lower hu hv hp hq hc hs ht) (second_variation_full hu (over_test hu hv))

/-! ### Passing to unweighted differences of squared profiles -/

private theorem excess_power {p r x y k : ℝ} (hp : 0 < p) (hr : p ≤ r)
    (hx : 0 < x) (hy : 0 < y) (hyx : y ≤ x)
    (hk : k = max 0 (1 - y^p / x^p)) : x^r * k ≤ x^r - y^r := by
  have h : y^p / x^p ≤ 1 := (div_le_one (Real.rpow_pos_of_pos hx p)).mpr
    (Real.rpow_le_rpow hy.le hyx hp.le)
  rw [hk,max_eq_right (sub_nonneg.mpr h),mul_sub,mul_one,sub_le_sub_iff_left]
  rw [← Real.div_rpow hy.le hx.le,← div_le_iff₀' (Real.rpow_pos_of_pos hx r),
    ← Real.div_rpow hy.le hx.le]
  exact Real.rpow_le_rpow_of_exponent_ge (div_pos hy hx)
    ((div_le_one hx).mpr hyx) hr

private theorem excess_pointwise {p q x y k C : ℝ} (hp : 0 < p) (hp' : p ≤ 2) (hq : 2 < q)
    (hx : 0 < x) (hy : 0 < y) (hk : k = max 0 (1 - y^p / x^p))
    (ht : x < y → y^q - x^q ≤ C * (y^2 - x^2)) :
    x^(2:ℝ)*k + x^q*k ≤ (x^2 + x^q) - (y^2 + y^q) + (1+C) * max (y^2 - x^2) 0 := by
  rcases le_or_gt y x with h|h
  · have h2 := excess_power hp hp' hx hy h hk
    have hq' := excess_power hp (hp'.trans hq.le) hx hy h hk
    rw [max_eq_right (sub_nonpos.mpr (pow_le_pow_left₀ hy.le h 2)),mul_zero,add_zero]
    rw [Real.rpow_two,Real.rpow_two] at h2
    rw [Real.rpow_two]
    linarith only [h2,hq']
  · have hle := (one_le_div (Real.rpow_pos_of_pos hx p)).mpr (Real.rpow_le_rpow hx.le h.le hp.le)
    rw [hk,max_eq_left (sub_nonpos.mpr hle),
      max_eq_left (sub_nonneg.mpr (pow_le_pow_left₀ hx.le h.le 2))]
    linarith only [ht h]

/-- Shortfall of the first squared profile on the region where it is smaller. -/
def shortfall {N : ℕ} (u v : Profile N) : ℝ :=
  ∫ x, max (|v x|^2 - |u x|^2) 0 ∂lebesgue N

theorem excess_to_mass (hu : IsGroundState P u) (hv : AdmissibleFunction P v)
    (hp : P.p ≤ 2) (hA : massL2 u = massL2 v) (hB : localLq P.q u = localLq P.q v)
    (hx : ∀ᵐ x ∂lebesgue P.N, 0 < |u x|) (hy : ∀ᵐ x ∂lebesgue P.N, 0 < |v x|)
    {C : ℝ} (ht : ∀ x, |u x| < |v x| →
      |v x|^P.q - |u x|^P.q ≤ C * (|v x|^2 - |u x|^2)) :
    linear P u (excessFraction P u v) ≤ (1+C) * shortfall u v := by
  have hk := over_test hu hv
  have h2 := int1 (P := P) hk.1 (int2 hu) hk.2.1
  have hq := int1 (P := P) hk.1 (hu.isSolution.1.localLq_integrable hu.1.q_pos) hk.2.2
  have hu2 := hu.isSolution.1.massL2_integrable
  have hv2 := hv.massL2_integrable
  have huq := hu.isSolution.1.localLq_integrable hu.1.q_pos
  have hvq := hv.localLq_integrable hu.1.q_pos
  have hpos : Integrable (fun x => max (|v x|^2 - |u x|^2) 0) (lebesgue P.N) :=
    (hv2.sub hu2).sup (integrable_zero _ _ _)
  have h := integral_mono_ae (h2.add hq) (((hu2.add huq).sub (hv2.add hvq)).add
    (hpos.const_mul (1+C))) (by
      filter_upwards [hx,hy] with x hx' hy'
      exact excess_pointwise hu.1.p_pos hp hu.1.q_gt_two hx' hy' rfl (ht x))
  rw [integral_add' h2 hq,integral_add' ((hu2.add huq).sub (hv2.add hvq)) (hpos.const_mul _),
    integral_sub' (hu2.add huq) (hv2.add hvq),integral_add' hu2 huq,integral_add' hv2 hvq,
    integral_const_mul] at h
  unfold massL2 at hA
  unfold localLq at hB
  rw [hA,hB,sub_self,zero_add] at h
  exact h

end TfcTf000.GroundVariation
