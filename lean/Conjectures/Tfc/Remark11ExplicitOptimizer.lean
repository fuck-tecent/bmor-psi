import Conjectures.Tfc.Remark11ExplicitOptimizer.ProfileMoments
import Conjectures.Tfc.Tf029.CriticalProfileHelly
import Conjectures.Tfc.Remark11ExplicitOptimizer.TraceComparison
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# Remark 1.1 for the Thomas–Fermi–Choquard quotient

The radial compactness and rearrangement arguments give a positive
centered maximizer in the stationary normalization. Its two moments
satisfy the Pohozaev ratio. In TraceComparison the trace of the second
variation is bounded from above at a balanced stereographic scale, and
from below by the spherical harmonic expansion. This compares its Riesz
interaction with that of a bubble matched in mass and axial moment.
Convexity then gives the denominator comparison. The argument includes
the Newton parameter.

The equivalent sharp mass bound then gives the exact squared L² mass
of every ground state.
-/

noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology

namespace TfcOptimizer
variable {N : ℕ}

def OffNewton : Prop := ∀ (N : ℕ) (α : ℝ), 0 < N → 0 < α → α < (N : ℝ) →
  α ≠ 2 → optimal N α

/-! ### Radial compactness with two moment bounds

Use the positive-radius Helly theorem from Tf029. The ball estimate and
Fatou argument follow the method of Tf029.CriticalProfileRadialEnvelope
and CriticalProfileRadialExtraction, with the actual powers 2 and q.
Neither limiting moment is assumed to survive with equality.
-/

def budget (r : ℝ) (u : Profile N) : Prop :=
  MemLp u (ENNReal.ofReal r) volume ∧ (∫ x, |u x|^r) ≤ 1

def radialBall (N : ℕ) : Set (Profile N) :=
  {u | budget 2 u ∧ budget (q N) u ∧
    ∃ f : ℝ → ℝ, AntitoneOn f (Set.Ioi 0) ∧ (∀ r, 0 < r → 0 ≤ f r) ∧
      ∀ᵐ x ∂volume, u x = f ‖x‖}

private theorem budget_closed {r : ℝ} (hr : 0 < r) {u : ℕ → Profile N} {v : Profile N}
    (hu : ∀ j, budget r (u j))
    (hv : ∀ᵐ x ∂volume, Tendsto (fun j => u j x) atTop (𝓝 (v x))) : budget r v := by
  have hm : AEStronglyMeasurable v volume :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun j => (hu j).1.aestronglyMeasurable) hv
  let F : ℕ → X N → ℝ≥0∞ := fun j x => ENNReal.ofReal (|u j x|^r)
  have hi (j : ℕ) : Integrable (fun x => |u j x|^r) volume := by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hr.le] using
      (hu j).1.integrable_norm_rpow (by positivity) ENNReal.ofReal_ne_top
  have hf (j : ℕ) : (∫⁻ x, F j x) ≤ 1 := by
    unfold F
    rw [← ofReal_integral_eq_lintegral_ofReal (hi j)
      (Eventually.of_forall fun x => Real.rpow_nonneg (abs_nonneg _) _)]
    exact (ENNReal.ofReal_le_ofReal (hu j).2).trans_eq ENNReal.ofReal_one
  have hb : (∫⁻ x, ENNReal.ofReal (|v x|^r)) ≤ 1 := by
    have hlim : (∫⁻ x, ENNReal.ofReal (|v x|^r)) =
        ∫⁻ x, liminf (fun j => F j x) atTop := by
      refine lintegral_congr_ae ?_
      filter_upwards [hv] with x hx
      exact (ENNReal.tendsto_ofReal (hx.abs.rpow_const (Or.inr hr.le))).liminf_eq.symm
    rw [hlim]
    refine (lintegral_liminf_le' (u := atTop) (f := F)
      (fun j => (hi j).aemeasurable.ennreal_ofReal)).trans ?_
    refine liminf_le_of_le (by isBoundedDefault) ?_
    intro b h
    obtain ⟨j,hj⟩ := h.exists
    exact hj.trans (hf j)
  have hp : AEStronglyMeasurable (fun x => |v x|^r) volume := by
    simpa only [Real.norm_eq_abs] using (hm.norm.aemeasurable.pow_const r).aestronglyMeasurable
  have hn (x : X N) : 0 ≤ |v x|^r := Real.rpow_nonneg (abs_nonneg _) _
  have hI : Integrable (fun x => |v x|^r) volume := by
    refine ⟨hp, (hasFiniteIntegral_iff_norm _).2 ?_⟩
    simp only [Real.norm_eq_abs, abs_of_nonneg (hn _)]
    exact hb.trans_lt (by norm_num)
  constructor
  · apply (integrable_norm_rpow_iff hm (by positivity : ENNReal.ofReal r ≠ 0)
      ENNReal.ofReal_ne_top).mp
    simpa only [ENNReal.toReal_ofReal hr.le, Real.norm_eq_abs] using hI
  · rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hn) hp]
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono (by norm_num : (1 : ℝ≥0∞) ≠ ∞) hb

private def cap (N : ℕ) (s R : ℝ) :=
  (1 / (R ^ N * volume.real (Metric.ball (0 : X N) 1))) ^ (1 / s)

private theorem cap_bound (hN : 0 < N) {u : Profile N} {f : ℝ → ℝ}
    (ha : AntitoneOn f (Set.Ioi 0)) (hn : ∀ r, 0 < r → 0 ≤ f r)
    (he : ∀ᵐ x ∂volume, u x = f ‖x‖)
    {s R : ℝ} (hs : 0 < s) (hr : 0 < R) (hu : budget s u) :
    f R ≤ cap N s R := by
  let : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  have hne := (volume : Measure (X N)).ae_ne (0 : X N)
  let B := Metric.ball (0 : X N) R
  have hi : Integrable (fun x => |u x|^s) volume := by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hs.le] using
      hu.1.integrable_norm_rpow (by positivity) ENNReal.ofReal_ne_top
  have hc : IntegrableOn (fun _ : X N => f R ^ s) B volume :=
    integrableOn_const measure_ball_lt_top.ne
  have hm : f R ^ s * volume.real B ≤ 1 := by
    rw [mul_comm, ← smul_eq_mul, ← integral_indicator_const (f R ^ s) measurableSet_ball]
    refine (integral_mono_ae (hc.integrable_indicator measurableSet_ball) hi ?_).trans hu.2
    filter_upwards [he,hne] with x hx hxne
    by_cases h : x ∈ B
    · rw [Set.indicator_of_mem h,hx,abs_of_nonneg (hn _ (norm_pos_iff.mpr hxne))]
      have hxR : ‖x‖ < R := by simpa only [B, Metric.mem_ball,dist_zero_right] using h
      exact Real.rpow_le_rpow (hn R hr) (ha (norm_pos_iff.mpr hxne) hr hxR.le) hs.le
    rw [Set.indicator_of_notMem h]
    exact Real.rpow_nonneg (abs_nonneg _) _
  have hpos : 0 < volume.real B := ENNReal.toReal_pos
    (Metric.measure_ball_pos volume _ hr).ne' measure_ball_lt_top.ne
  have hB : volume.real B = R ^ N * volume.real (Metric.ball (0 : X N) 1) := by
    simpa only [B,measureReal_def, finrank_euclideanSpace_fin, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hr.le _)] using
      congrArg ENNReal.toReal (Measure.addHaar_ball_of_pos volume (0 : X N) hr)
  have hb := Real.rpow_le_rpow (Real.rpow_nonneg (hn R hr) s)
    ((le_div_iff₀ hpos).mpr hm) (one_div_pos.mpr hs).le
  rw [← Real.rpow_mul (hn R hr), mul_one_div_cancel hs.ne', Real.rpow_one, hB] at hb
  exact hb

theorem radial_subsequence (hN : 0 < N) {u : ℕ → Profile N}
    (hu : ∀ j, u j ∈ radialBall N) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ v ∈ radialBall N,
      ∀ᵐ x ∂volume, Tendsto (fun j => u (σ j) x) atTop (𝓝 (v x)) := by
  let : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  choose f ha hn he using fun j => (hu j).2.2
  have hb (r : ℝ) (hr : 0 < r) : ∃ C : ℝ, ∀ j, f j r ≤ C :=
    ⟨cap N 2 r, fun j => cap_bound hN (ha j) (hn j) (he j) two_pos hr (hu j).1⟩
  obtain ⟨σ,hs,F,hF,hF0,hct,hl⟩ :=
    TfcTf000.CriticalProfile.positive_radius_helly_subsequence ha hn hb
  let v : Profile N := fun x => F ‖x‖
  let E := {r : ℝ | 0 < r ∧ ¬ ContinuousWithinAt F (Set.Ioi 0) r}
  have hnull : volume ((fun x : X N => ‖x‖) ⁻¹' E) = 0 := by
    have heq : ((fun x : X N => ‖x‖) ⁻¹' E) =
        ⋃ r ∈ E, Metric.sphere (0 : X N) r := by
      ext x
      simp
    rw [heq]
    exact (measure_biUnion_null_iff hct).2 (fun r _ => Measure.addHaar_sphere volume 0 r)
  have hgood : ∀ᵐ x : X N ∂volume, ‖x‖ ∉ E := measure_eq_zero_iff_ae_notMem.mp hnull
  have hp : ∀ᵐ x ∂volume, Tendsto (fun j => u (σ j) x) atTop (𝓝 (v x)) := by
    filter_upwards [hgood, (volume : Measure (X N)).ae_ne 0, ae_all_iff.mpr he] with x hx hx0 hxj
    have hx' := norm_pos_iff.mpr hx0
    have hc : ContinuousWithinAt F (Set.Ioi 0) ‖x‖ := by
      by_contra hh
      exact hx ⟨hx',hh⟩
    exact (hl _ hx' hc).congr (fun j => (hxj (σ j)).symm)
  exact ⟨σ,hs,v,⟨budget_closed two_pos (fun j => (hu (σ j)).1) hp,
    budget_closed (q_pos N) (fun j => (hu (σ j)).2.1) hp, F,hF,hF0,EventuallyEq.rfl⟩,hp⟩

/-- Exponent used by the bilinear Hardy–Littlewood–Sobolev estimate. -/
def t (N : ℕ) (α : ℝ) := 2 * (N:ℝ) / ((N:ℝ) + α)

theorem intermediate (hN : 0 < N) {α : ℝ} (ha : 0 < α) (han : α < (N:ℝ)) :
    2 < p N α * t N α ∧ p N α * t N α < q N := by
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  unfold p t q
  constructor <;> field_simp <;> nlinarith

private theorem cap_nonneg (N : ℕ) (s : ℝ) {R : ℝ} (hr : 0 ≤ R) :
    0 ≤ cap N s R := by
  unfold cap
  exact Real.rpow_nonneg (div_nonneg zero_le_one
    (mul_nonneg (pow_nonneg hr _) measureReal_nonneg)) _

private theorem cap_power {s r R : ℝ} (hR : 0 < R) :
    cap N s R ^ r =
      volume.real (Metric.ball (0 : X N) 1) ^ (-(r / s)) * R ^ (-(N : ℝ) * (r / s)) := by
  let V := volume.real (Metric.ball (0 : X N) 1)
  have hv : 0 ≤ V := measureReal_nonneg
  have hb : 0 ≤ R ^ N * V := mul_nonneg (by positivity) hv
  unfold cap
  rw [← Real.rpow_mul (div_nonneg zero_le_one hb), show (1 / s)*r = r/s by ring,
    one_div, Real.inv_rpow hb, ← Real.rpow_neg hb, Real.mul_rpow (by positivity) hv,
    ← Real.rpow_natCast R N, ← Real.rpow_mul hR.le, mul_neg, neg_mul, mul_comm]

/-- Single envelope, with the high moment on the unit ball and mass outside. -/
private def major (N : ℕ) (x : X N) : ℝ :=
  if ‖x‖ ≤ 1 then cap N (q N) ‖x‖ else cap N 2 ‖x‖

private theorem major_nonneg (x : X N) : 0 ≤ major N x := by
  unfold major
  split <;> exact cap_nonneg _ _ (norm_nonneg _)

private theorem major_bound (hN : 0 < N) {u : Profile N} (hu : u ∈ radialBall N) :
    ∀ᵐ x ∂volume, |u x| ≤ major N x := by
  let : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  obtain ⟨f,ha,hn,he⟩ := hu.2.2
  filter_upwards [he, (volume : Measure (X N)).ae_ne 0] with x hx hx0
  have hr := norm_pos_iff.mpr hx0
  rw [hx, abs_of_nonneg (hn _ hr)]
  unfold major
  split
  · exact cap_bound hN ha hn he (q_pos N) hr hu.2.1
  · exact cap_bound hN ha hn he two_pos hr hu.1

private theorem exterior (hN : 0 < N) {e : ℝ} (he : e < -(N:ℝ)) :
    IntegrableOn (fun x : X N => ‖x‖ ^ e) {x | 1 < ‖x‖} volume := by
  let : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  let f := (Set.Ioi (1:ℝ)).indicator (fun y => y ^ e)
  have ht : IntegrableOn (fun y : ℝ => y ^ ((N : ℝ) - 1 + e)) (Set.Ioi 1) volume :=
    integrableOn_Ioi_rpow_of_lt (by linarith) one_pos
  have hw : IntegrableOn (fun y : ℝ => y ^ (N - 1) * f y) (Set.Ioi 0) volume := by
    apply (ht.integrable_indicator measurableSet_Ioi).integrableOn.congr_fun _ measurableSet_Ioi
    intro y hy
    by_cases hm : y ∈ Set.Ioi (1:ℝ)
    · simp only [f, Set.indicator_of_mem hm]
      rw [← Real.rpow_natCast y (N - 1), Nat.cast_sub hN, Nat.cast_one,
        Real.rpow_add (Set.mem_Ioi.mp hy)]
    simp only [f, Set.indicator_of_notMem hm, mul_zero]
  have hi : Integrable (fun x : X N => f ‖x‖) volume :=
    (integrable_fun_norm_addHaar volume).2
      (by simpa only [finrank_euclideanSpace_fin, smul_eq_mul] using hw)
  exact hi.integrableOn.congr_fun
    (fun x hx => Set.indicator_of_mem (show ‖x‖ ∈ Set.Ioi (1:ℝ) from hx) (fun y => y ^ e))
    (measurableSet_lt measurable_const measurable_norm)

private theorem major_power_integrable (hN : 0 < N) {r : ℝ}
    (hr : 2 < r) (hrq : r < q N) :
    Integrable (fun x : X N => major N x ^ r) volume := by
  let : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  let B := {x : X N | 1 < ‖x‖}
  let V := volume.real (Metric.ball (0 : X N) 1)
  have hmb : MeasurableSet B := measurableSet_lt measurable_const measurable_norm
  have htail : -(N:ℝ)*(r/2) < -(N:ℝ) := by nlinarith
  have hin : -(N:ℝ) < -(N:ℝ)*(r/q N) := by
    have := (div_lt_one (q_pos N)).mpr hrq
    nlinarith
  have ho := (exterior hN htail).const_mul (V ^ (-(r/2)))
  let e := -(N:ℝ)*(r/q N)
  have hd : 1 ≤ Module.finrank ℝ (X N) := by
    simpa only [X,finrank_euclideanSpace_fin] using (show 1 ≤ N by omega)
  have he : -e < (Module.finrank ℝ (X N) : ℝ) := by
    simpa only [X,e,finrank_euclideanSpace_fin] using (neg_lt.mpr hin)
  have hi : IntegrableOn (fun x : X N => ‖x‖ ^ e) (Metric.ball (0 : X N) 2) volume := by
    refine integrableOn_ball_of_norm_le_rpow hd he (C := 1) ?_
      (measurable_norm.pow_const e).aestronglyMeasurable
    exact Eventually.of_forall fun x => by
      rw [neg_neg, one_mul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x) e)]
  have hB : Bᶜ ⊆ Metric.ball (0 : X N) 2 := by
    intro x hx
    simp only [B,Set.mem_compl_iff,Set.mem_ofPred_eq,not_lt] at hx
    simpa only [Metric.mem_ball,dist_zero_right] using (show ‖x‖ < 2 by linarith)
  have hi' := (hi.mono_set hB).const_mul (V ^ (-(r/q N)))
  rw [← integrableOn_univ, ← Set.union_compl_self B]
  have hnz := (volume : Measure (X N)).ae_ne 0
  apply IntegrableOn.union
  · refine ho.congr ?_
    filter_upwards [ae_restrict_of_ae hnz,ae_restrict_mem hmb] with x hx h
    have hh : 1 < ‖x‖ := h
    rw [major, ite_eq_right (not_le.mpr hh), cap_power (norm_pos_iff.mpr hx)]
  · refine hi'.congr ?_
    filter_upwards [ae_restrict_of_ae hnz,ae_restrict_mem hmb.compl] with x hx h
    have hh : ‖x‖ ≤ 1 := not_lt.mp h
    rw [major, ite_eq_left hh, cap_power (norm_pos_iff.mpr hx)]

private theorem major_memLp (hN : 0 < N) {α : ℝ} (ha : 0 < α) (han : α < (N:ℝ)) :
    MemLp (fun x : X N => major N x ^ p N α) (ENNReal.ofReal (t N α)) volume := by
  have ht : 0 < t N α := by unfold t; positivity
  have hm : Measurable (major N) := by
    unfold major cap
    apply Measurable.ite (measurableSet_le measurable_norm measurable_const) <;> fun_prop
  apply (integrable_norm_rpow_iff (hm.pow_const (p N α)).aestronglyMeasurable
    (ENNReal.ofReal_ne_zero_iff.mpr ht) ENNReal.ofReal_ne_top).mp
  obtain ⟨hl,hh⟩ := intermediate hN ha han
  simp only [Real.norm_eq_abs, ENNReal.toReal_ofReal ht.le,
    abs_of_nonneg (Real.rpow_nonneg (major_nonneg _) _), ← Real.rpow_mul (major_nonneg _)]
  exact major_power_integrable hN hl hh

private def productTerm (α : ℝ) (u : Profile N) (z : X N × X N) :=
  kernel α (z.1 - z.2) * (|u z.1| ^ p N α * |u z.2| ^ p N α)

private theorem product_integrable (hN : 0 < N) {α : ℝ} (ha : 0 < α)
    (han : α < (N:ℝ)) {u : Profile N}
    (hu : MemLp (fun x => |u x| ^ p N α) (ENNReal.ofReal (t N α)) volume) :
    Integrable (productTerm α u) (volume.prod volume) := by
  obtain ⟨C,_,h⟩ := Conjectures.Tfc.V2H1 N α hN ha han
  exact (h _ _ hu hu).1

private theorem product_formula {α : ℝ} {u : Profile N}
    (hu : Integrable (productTerm α u) (volume.prod volume)) :
    interaction α u = ∫ z, productTerm α u z ∂volume.prod volume := by
  rw [integral_prod _ hu]
  unfold interaction potential
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    change (∫ y, kernel α (x-y) * |u y| ^ p N α) * |u x| ^ p N α =
      ∫ y, productTerm α u (x,y)
    rw [← integral_mul_const]
    congr 1
    ext y
    unfold productTerm
    ring

private theorem source_memLp (hN : 0 < N) {α : ℝ} (ha : 0 < α)
    (han : α < (N:ℝ)) {u : Profile N} (hu : u ∈ radialBall N) :
    MemLp (fun x => |u x| ^ p N α) (ENNReal.ofReal (t N α)) volume := by
  apply (major_memLp hN ha han).mono'
  · simpa only [Real.norm_eq_abs] using
      (hu.1.1.aemeasurable.norm.pow_const (p N α)).aestronglyMeasurable
  filter_upwards [major_bound hN hu] with x hx
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  exact Real.rpow_le_rpow (abs_nonneg _) hx (by unfold p; positivity)

theorem interaction_tendsto (hN : 0 < N) {α : ℝ} (ha : 0 < α) (han : α < (N:ℝ))
    {u : ℕ → Profile N} {v : Profile N} (hu : ∀ j, u j ∈ radialBall N)
    (hv : v ∈ radialBall N)
    (hl : ∀ᵐ x ∂volume, Tendsto (fun j => u j x) atTop (𝓝 (v x))) :
    Tendsto (fun j => interaction α (u j)) atTop (𝓝 (interaction α v)) := by
  have hI (j) := product_integrable hN ha han (source_memLp hN ha han (hu j))
  have hV := product_integrable hN ha han (source_memLp hN ha han hv)
  have hB : Integrable (productTerm α (major N)) (volume.prod volume) := by
    apply product_integrable hN ha han
    simpa only [abs_of_nonneg (major_nonneg _)] using major_memLp hN ha han
  have hp : 0 ≤ p N α := by unfold p; positivity
  simp_rw [fun j => product_formula (hI j), product_formula hV]
  refine tendsto_integral_of_dominated_convergence _ (fun j => (hI j).aestronglyMeasurable)
    hB.norm ?_ ?_
  · intro j
    have h := major_bound hN (hu j)
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h,
      Measure.quasiMeasurePreserving_snd.ae h] with z h1 h2
    simp only [productTerm, norm_mul, Real.norm_eq_abs, abs_of_nonneg (major_nonneg _),
      abs_of_nonneg (Real.rpow_nonneg (major_nonneg _) _),
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (Real.rpow_le_rpow (abs_nonneg _) h1 hp)
        (Real.rpow_le_rpow (abs_nonneg _) h2 hp) (by positivity)
        (Real.rpow_nonneg (major_nonneg _) _)) (abs_nonneg _)
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae hl,
      Measure.quasiMeasurePreserving_snd.ae hl] with z h1 h2
    exact tendsto_const_nhds.mul
      ((h1.abs.rpow_const (Or.inr hp)).mul (h2.abs.rpow_const (Or.inr hp)))

theorem radial_attainment (hN : 0 < N) {α : ℝ} (ha : 0 < α) (han : α < (N:ℝ)) :
    ∃ v ∈ radialBall N, ∀ u ∈ radialBall N, interaction α u ≤ interaction α v := by
  let S := interaction α '' radialBall N
  have hc : IsCompact S := by
    rw [isCompact_iff_isSeqCompact]
    intro y hy
    choose u hu hval using hy
    obtain ⟨σ,hs,v,hv,hl⟩ := radial_subsequence hN hu
    refine ⟨_,Set.mem_image_of_mem _ hv,σ,hs,?_⟩
    exact (interaction_tendsto hN ha han (fun j => hu (σ j)) hv hl).congr
      (fun j => hval (σ j))
  have h0 : (0 : Profile N) ∈ radialBall N := by
    have hb (s : ℝ) (hs : 0 < s) : budget s (0 : Profile N) := by
      exact ⟨MemLp.zero, by simp [Real.zero_rpow hs.ne']⟩
    exact ⟨hb 2 two_pos,hb _ (q_pos N),fun _ => 0,antitoneOn_const,fun _ _ => le_rfl,
      EventuallyEq.rfl⟩
  obtain ⟨_,⟨v,hv,rfl⟩,hm⟩ := hc.exists_isMaxOn
    ⟨_,Set.mem_image_of_mem _ h0⟩ continuousOn_id
  exact ⟨v,hv,fun u hu => hm (Set.mem_image_of_mem _ hu)⟩

/-! ### Passing between the quotient and simultaneous moment constraints

The change of variables here generalizes the calculation for the explicit
profile in Conjectures.Tfc.Remark11StationaryIdentification.
-/

open TfcTf000.PotentialComparison

theorem potential_rescale (w : Profile N) (α : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (x : X N) : potential α (rescale a b w) x =
      a ^ p N α * b ^ (-α) * potential α w (b • x) := by
  have hk (z : X N) : kernel α z = b ^ ((N:ℝ) - α) * kernel α (b • z) := by
    by_cases hz : z = 0
    · simp [hz,kernel]
    have hz' := smul_ne_zero hb.ne' hz
    simp only [kernel,hz,hz',↓reduceIte,norm_smul,Real.norm_eq_abs,abs_of_pos hb,
      Real.mul_rpow hb.le (norm_nonneg _)]
    have hi : b ^ ((N:ℝ) - α) * b ^ (α - (N:ℝ)) = 1 := by
      rw [← Real.rpow_add hb,show (N:ℝ) - α + (α - N) = 0 by ring,Real.rpow_zero]
    refine (one_mul _).symm.trans ?_
    rw [← hi]
    ring
  have h (y : X N) :
      kernel α (x-y) * |rescale a b w y|^p N α =
      (a ^ p N α * b ^ ((N:ℝ)-α)) * (kernel α (b • x - b • y) * |w (b • y)|^p N α) := by
    rw [hk (x-y),smul_sub,rescale,abs_mul,abs_of_pos ha, Real.mul_rpow ha.le (abs_nonneg _)]
    ring
  unfold potential
  simp_rw [h]
  rw [integral_const_mul, integral_dilate (fun y => kernel α (b • x-y) * |w y|^p N α) hb,
    ← mul_assoc, mul_assoc (a ^ p N α), ← Real.rpow_add hb,
    show (N:ℝ) - α + -(N:ℝ) = -α by ring]

theorem interaction_rescale (w : Profile N) (α : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    interaction α (rescale a b w) =
      a ^ (2 * p N α) * b ^ (-((N:ℝ) + α)) * interaction α w := by
  have hV := potential_rescale w α ha hb
  have h (x : X N) : potential α (rescale a b w) x * |rescale a b w x|^p N α =
      (a ^ (2*p N α) * b ^ (-α)) *
      (potential α w (b • x) * |w (b • x)| ^ p N α) := by
    rw [hV, rescale,abs_mul, abs_of_pos ha, Real.mul_rpow ha.le (abs_nonneg _),
      two_mul, Real.rpow_add ha]
    ring
  unfold interaction
  simp_rw [h]
  rw [integral_const_mul, integral_dilate (fun x => potential α w x * |w x| ^ p N α) hb,
    ← mul_assoc, mul_assoc (a ^ (2*p N α)), ← Real.rpow_add hb,
    show -α + -(N:ℝ) = -((N:ℝ)+α) by ring]

theorem Q_rescale (hN : 0 < N) (w : Profile N) (α : ℝ)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Q α (rescale a b w) = Q α w := by
  let c := 2 * α / (N:ℝ)
  let d := ((N:ℝ) - α) / N
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have he : 2 * c + q N * d = 2 * p N α := by
    unfold c d p q
    field_simp
    ring
  have hf : -(N:ℝ) * c + -(N:ℝ) * d = -((N:ℝ)+α) := by
    unfold c d
    field_simp
    ring
  have hA : 0 ≤ mass w := integral_nonneg (fun x => sq_nonneg _)
  have hB : 0 ≤ localTerm w := integral_nonneg (fun x => Real.rpow_nonneg (abs_nonneg _) _)
  have hm : mass (rescale a b w) = a ^ (2:ℝ) * b ^ (-(N:ℝ)) * mass w := by
    simpa only [mass,Real.rpow_two] using moment_rescale w 2 ha hb
  have hq : localTerm (rescale a b w) = a ^ (q N) * b ^ (-(N:ℝ)) * localTerm w :=
    moment_rescale w (q N) ha hb
  have hd : (mass (rescale a b w)) ^ c * (localTerm (rescale a b w)) ^ d =
      a ^ (2*p N α) * b ^ (-((N:ℝ)+α)) * (mass w ^ c * localTerm w ^ d) := by
    rw [hm,hq,Real.mul_rpow (by positivity) hA, Real.mul_rpow (by positivity) hB,
      Real.mul_rpow (Real.rpow_nonneg ha.le _) (Real.rpow_nonneg hb.le _),
      Real.mul_rpow (Real.rpow_nonneg ha.le _) (Real.rpow_nonneg hb.le _),
      ← Real.rpow_mul ha.le, ← Real.rpow_mul hb.le,
      ← Real.rpow_mul ha.le, ← Real.rpow_mul hb.le,
      ← he, ← hf, Real.rpow_add ha, Real.rpow_add hb]
    ring
  unfold Q
  rw [interaction_rescale w α ha hb, hd, mul_div_mul_left _ _ (by positivity)]

/-- The two independent scalings put both moments at one, without a
Pohozaev constraint or a radiality assumption. -/
theorem normalize (hN : 0 < N) {w : Profile N} (hw : admissible w) (α : ℝ) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ mass (rescale a b w) = 1 ∧
      localTerm (rescale a b w) = 1 ∧ interaction α (rescale a b w) = Q α w := by
  obtain ⟨hm,hl⟩ := positive_moments hw
  have hq : 0 < q N - 2 := by
    rw [show q N - 2 = 2 / ((N:ℝ) + 1) by unfold q; field_simp; ring]
    positivity
  let a := (mass w / localTerm w) ^ (q N - 2)⁻¹
  have ha : 0 < a := by unfold a; positivity
  have he : a ^ (q N - 2) = mass w / localTerm w :=
    Real.rpow_inv_rpow (div_pos hm hl).le hq.ne'
  let b := (a ^ (2:ℝ) * mass w) ^ (N:ℝ)⁻¹
  have hb : 0 < b := by unfold b; positivity
  have hd : b ^ (N:ℝ) = a ^ (2:ℝ) * mass w :=
    Real.rpow_inv_rpow (by positivity) (Nat.cast_pos.mpr hN).ne'
  have hA : mass (rescale a b w) = 1 := by
    have hscale : mass (rescale a b w) = a ^ (2:ℝ) * b ^ (-(N:ℝ)) * mass w := by
      simpa only [mass,Real.rpow_two] using moment_rescale w 2 ha hb
    rw [hscale,Real.rpow_neg hb.le,hd]
    field_simp
  have hB : localTerm (rescale a b w) = 1 := by
    have hq' : a ^ q N = a ^ (2:ℝ) * (mass w / localTerm w) := by
      rw [← he, ← Real.rpow_add ha, show 2 + (q N-2) = q N by ring]
    unfold localTerm
    rw [moment_rescale w (q N) ha hb]
    change a ^ q N * b ^ (-(N:ℝ)) * localTerm w = 1
    rw [Real.rpow_neg hb.le,hd,hq']
    field_simp
  refine ⟨a,b,ha,hb,hA,hB,?_⟩
  exact (show interaction α (rescale a b w) = Q α (rescale a b w) by
    simp only [Q,hA,hB,Real.one_rpow,one_mul,div_one]).trans (Q_rescale hN w α ha hb)

theorem normalized_radial (hN : 0 < N) {w : Profile N} (hw : admissible w)
    (hc : centered w) (α : ℝ) :
    ∃ u ∈ radialBall N, interaction α u = Q α w := by
  obtain ⟨a,b,ha,hb,hA,hB,hD⟩ := normalize hN hw α
  refine ⟨rescale a b w,⟨⟨?_,?_⟩,⟨memLp_rescale hw.2.1 a hb,hB.le⟩,hc.rescale ha hb⟩,hD⟩
  · simpa using memLp_rescale hw.1 a hb
  · simpa only [Real.rpow_two,mass] using hA.le

theorem bound_pos (hN : 0 < N) {α : ℝ} (ha : 0 < α) (han : α < (N:ℝ)) :
    0 < bound N α := by
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have : 0 < (N:ℝ) - α := sub_pos.mpr han
  unfold bound
  dsimp only
  positivity

private theorem admissible_of_pos {v : Profile N} {α : ℝ}
    (hv : v ∈ radialBall N) (hp : 0 < p N α) (hi : 0 < interaction α v) :
    admissible v := by
  refine ⟨by simpa using hv.1.1,hv.2.1.1,?_⟩
  intro he
  apply hi.ne'
  unfold interaction
  refine integral_eq_zero_of_ae ?_
  filter_upwards [he] with x hx
  change v x = 0 at hx
  simp [hx, Real.zero_rpow hp.ne']

theorem radial_quotient_max (hN : 0 < N) {α : ℝ} (ha : 0 < α) (han : α < (N:ℝ)) :
    ∃ v : Profile N, admissible v ∧ centered v ∧
      ∀ w : Profile N, admissible w → centered w → Q α w ≤ Q α v := by
  obtain ⟨v,hv,hm⟩ := radial_attainment hN ha han
  have hcompare (w : Profile N) (hw : admissible w) (hc : centered w) :
      Q α w ≤ interaction α v := by
    obtain ⟨u,hu,hD⟩ := normalized_radial hN hw hc α
    exact hD.symm.le.trans (hm u hu)
  obtain ⟨hb,hv'⟩ := explicit_value hN ha han
  rw [rawQ_eq hN ha] at hv'
  have hpos := ((bound_pos hN ha han).trans_eq hv'.symm).trans_le
    (hcompare _ hb (bubble_centered N))
  have hav := admissible_of_pos hv (by unfold p; positivity) hpos
  obtain ⟨hA,hB⟩ := positive_moments hav
  have ha' : mass v ≤ 1 := by simpa only [mass,Real.rpow_two] using hv.1.2
  have hb' : localTerm v ≤ 1 := hv.2.1.2
  have hD : interaction α v ≤ Q α v := by
    unfold Q
    apply (le_div_iff₀ (by positivity)).mpr
    refine mul_le_of_le_one_right hpos.le ?_
    have hd := Real.rpow_le_one hA.le ha' (by positivity : 0 ≤ 2*α/(N:ℝ))
    have he := Real.rpow_le_one hB.le hb'
      (div_nonneg (sub_nonneg.mpr han.le) (Nat.cast_nonneg N))
    exact (mul_le_mul_of_nonneg_right hd (by positivity)).trans ((one_mul _).le.trans he)
  exact ⟨v,hav,hv.2.2,fun w hw hc => (hcompare w hw hc).trans hD⟩

/-! ### Removing the radial restriction

Adapted from Conjectures.Tfc.Tf032.Minimizer (Goldbach Proofs, Apache-2.0).
The compact Lipschitz approximation, Schwarz comparison and truncations are
used at the density |u|^p. We pass both moments separately to the limit.
Only positivity of p is needed in this part, even when p is less than two.
-/

end TfcOptimizer

namespace TfcComparison
open TfcTf000 TfcTf000.Window32Profile Set

local instance (N : ℕ) : SFinite (lebesgue N) := by
  unfold lebesgue
  infer_instance

private theorem costMoment_absPow {N : ℕ} (w : Profile N) {p : ℝ} (hp : 0 < p)
    (r : ℝ) : localLq (r / p) (absPow p w) = localLq r w := by
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  change |(|w x| ^ p)| ^ (r / p) = |w x| ^ r
  rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
    ← Real.rpow_mul (abs_nonneg _)]
  congr 1
  field_simp [hp.ne']

private theorem costMoment_root {N : ℕ} {rho : Profile N} {p : ℝ} (hp : 0 < p)
    (hρ : NonnegativeAE rho) (r : ℝ) :
    localLq r (densityRoot p rho) = localLq (r / p) rho :=
  (costMoment_absPow (densityRoot p rho) hp r).symm.trans
    (localLq_congr_ae (densityRoot_density_ae hp hρ) _)

private theorem truncation_energy {P : Parameters} (hP : P.IsAdmissible)
    {u : Profile P.N} (hu : AdmissibleFunction P u) :
    Tendsto (fun j => rieszDensityEnergy P.N P.alpha (densityTruncation (absPow P.p u) j))
      atTop (𝓝 (interaction P u)) := by
  let ρ := absPow P.p u
  let tr := densityTruncation ρ
  let K := rieszKernel P.N P.alpha
  let μ := (lebesgue P.N).prod (lebesgue P.N)
  have hn (x : Space P.N) : 0 ≤ ρ x := Real.rpow_nonneg (abs_nonneg _) _
  have hρ : AEStronglyMeasurable ρ (lebesgue P.N) :=
    (memLp_absPow (rho := u) (r := 2) hP.p_pos (by
      simpa only [ENNReal.ofReal_ofNat] using hu.1)).aestronglyMeasurable
  have hI : Integrable (AlphaZero.window32_pairIntegrand K ρ ρ) μ :=
    (hu.coulomb_integrable hP).congr (Eventually.of_forall fun z =>
      (mul_assoc (ρ z.1) (K (z.1 - z.2)) (ρ z.2)).symm)
  have hjI (j : ℕ) : Integrable (AlphaZero.window32_pairIntegrand K (tr j) (tr j)) μ :=
    riesz_pair_integrable_of_memLp_one_two hP.1 hP.2.1 hP.2.2.1
      (Eventually.of_forall fun x => (densityTruncation_bounds ρ j x).1)
      (bounded_compact_memLp (densityTruncation_measurable hρ j)
        (densityTruncation_bounds ρ j) (densityTruncation_zero_exterior ρ j) 1)
      (bounded_compact_memLp (densityTruncation_measurable hρ j)
        (densityTruncation_bounds ρ j) (densityTruncation_zero_exterior ρ j) 2)
  have hbound (j : ℕ) : ∀ᵐ z ∂μ,
      ‖AlphaZero.window32_pairIntegrand K (tr j) (tr j) z‖ ≤ AlphaZero.window32_pairIntegrand K ρ ρ z := by
    apply Eventually.of_forall
    intro z
    have hk : 0 ≤ K (z.1 - z.2) := rieszKernel_nonneg hP.2.1 hP.2.2.1 _
    have htr1 : 0 ≤ tr j z.1 := (densityTruncation_bounds ρ j z.1).1
    have htr2 : 0 ≤ tr j z.2 := (densityTruncation_bounds ρ j z.2).1
    have hpair : 0 ≤ AlphaZero.window32_pairIntegrand K (tr j) (tr j) z :=
      mul_nonneg (mul_nonneg htr1 hk) htr2
    rw [Real.norm_eq_abs, abs_of_nonneg hpair]
    change tr j z.1 * K (z.1 - z.2) * tr j z.2 ≤ ρ z.1 * K (z.1 - z.2) * ρ z.2
    exact mul_le_mul (mul_le_mul_of_nonneg_right (densityTruncation_le (hn z.1) j) hk)
      (densityTruncation_le (hn z.2) j) htr2 (mul_nonneg (hn z.1) hk)
  have hpoint : ∀ᵐ z ∂μ, Tendsto (fun j => AlphaZero.window32_pairIntegrand K (tr j) (tr j) z)
      atTop (𝓝 (AlphaZero.window32_pairIntegrand K ρ ρ z)) := by
    apply Eventually.of_forall
    intro z
    exact ((densityTruncation_point_tendsto (hn z.1)).mul_const (K (z.1 - z.2))).mul
      (densityTruncation_point_tendsto (hn z.2))
  rw [AlphaZero.window32_interaction_eq_window32_pairEnergy hP hu]
  exact tendsto_integral_of_dominated_convergence (AlphaZero.window32_pairIntegrand K ρ ρ)
    (fun j => (hjI j).aestronglyMeasurable) hI hbound hpoint

private theorem compact_comparison {P : Parameters} (hP : P.IsAdmissible)
    (L : ℝ → ℝ → ℝ)
    (h : ∀ u : Profile P.N, AdmissibleFunction P u → TfcOptimizer.centered u →
      interaction P u ≤ L (massL2 u) (localLq P.q u))
    {g : Profile P.N} {K : NNReal} {B R : ℝ} (hR0 : 0 ≤ R) (hL : LipschitzWith K g)
    (hB : ∀ x, 0 ≤ g x ∧ g x ≤ B) (hR : ∀ x, R < ‖x‖ → g x = 0) :
    rieszDensityEnergy P.N P.alpha g ≤ L (localLq (2/P.p) g) (localLq (P.q/P.p) g) := by
  have hp0 := hP.p_pos
  have h2p := div_pos two_pos hp0
  have hqp := div_pos hP.q_pos hp0
  let r := OriginalRearrangement.schwarzRearrangement g
  have hgMem (e : ℝ≥0∞) : MemLp g e (lebesgue P.N) :=
    compact_test_memLp hL.continuous hR e
  have hr := schwarzRearrangement_spec_of_nonnegative_memLp_two hP.1 (hgMem 2)
    (Eventually.of_forall fun x => (hB x).1)
  have hrn : NonnegativeAE r := Eventually.of_forall hr.target_nonnegative
  have hr2 := hr.window32_memLp h2p (hgMem (ENNReal.ofReal (2 / P.p)))
  have hrq := hr.window32_memLp hqp (hgMem (ENNReal.ofReal (P.q / P.p)))
  let v := densityRoot P.p r
  have hrootExp (s : ℝ) : (s / P.p) / (1 / P.p) = s := by
    field_simp [hp0.ne']
  have hv : AdmissibleFunction P v := by
    refine ⟨?_, ?_⟩
    · simpa only [v, densityRoot, hrootExp, ENNReal.ofReal_ofNat] using
        memLp_absPow (one_div_pos.mpr hp0) hr2
    · simpa only [v, densityRoot, hrootExp] using memLp_absPow (one_div_pos.mpr hp0) hrq
  have hcen : TfcOptimizer.centered v := by
    obtain ⟨U, hU, hUn, hrepr⟩ := hr.target_radial
    refine ⟨fun t => (U t) ^ (1 / P.p), ?_, ?_, ?_⟩
    · intro s hs t ht hst
      exact Real.rpow_le_rpow (hUn t ht) (hU hs ht hst) (one_div_pos.mpr hp0).le
    · intro t ht
      exact Real.rpow_nonneg (hUn t ht) _
    · let : Nonempty (Fin P.N) := ⟨⟨0,hP.1⟩⟩
      filter_upwards [(volume : Measure (Space P.N)).ae_ne 0] with x hx
      simp only [v, densityRoot, absPow, r, hrepr x hx, abs_of_nonneg (hUn ‖x‖ (norm_pos_iff.mpr hx))]
  have hd : interaction P v = rieszDensityEnergy P.N P.alpha r := by
    rw [AlphaZero.window32_interaction_eq_window32_pairEnergy hP hv]
    exact integral_congr_ae (window32_pairIntegrand_congr_ae (densityRoot_density_ae hp0 hrn) _)
  have hb := h v hv hcen
  have hmass : localLq 2 v = massL2 v := by
    simp only [localLq, absPow, Real.rpow_two, massL2]
  rw [hd, ← hmass, costMoment_root hp0 hrn 2, costMoment_root hp0 hrn P.q] at hb
  have h1 : localLq (2/P.p) r = localLq (2/P.p) g := hr.window32_localLq_eq h2p (hgMem _)
  have h2 : localLq (P.q/P.p) r = localLq (P.q/P.p) g := hr.window32_localLq_eq hqp (hgMem _)
  rw [h1,h2] at hb
  exact (compact_test_schwarz_riesz_data hP.1 hP.2.1 hP.2.2.1 hR0 hL hB hR).2.trans hb

/-- A continuous two-moment bound on centered profiles controls all
real competitors, including densities that are not in L². -/
theorem transfer {P : Parameters} (hP : P.IsAdmissible)
    (L : ℝ → ℝ → ℝ) (hL : Continuous (fun x : ℝ × ℝ => L x.1 x.2))
    (h : ∀ u : Profile P.N, AdmissibleFunction P u → TfcOptimizer.centered u →
      interaction P u ≤ L (massL2 u) (localLq P.q u))
    (u : Profile P.N) (hu : AdmissibleFunction P u) :
    interaction P u ≤ L (massL2 u) (localLq P.q u) := by
  have hp := hP.p_pos
  have ha := div_pos two_pos hp
  have hb := div_pos hP.q_pos hp
  let ρ := absPow P.p u
  have hn : NonnegativeAE ρ := Eventually.of_forall fun x => Real.rpow_nonneg (abs_nonneg _) _
  have h2 : MemLp ρ (ENNReal.ofReal (2/P.p)) (lebesgue P.N) :=
    memLp_absPow hp (by simpa only [ENNReal.ofReal_ofNat] using hu.1)
  have hq : MemLp ρ (ENNReal.ofReal (P.q/P.p)) (lebesgue P.N) := memLp_absPow hp hu.2
  have pass {f : ℕ → Profile P.N} {A B D : ℝ}
      (h1 : Tendsto (fun i => localLq (2/P.p) (f i)) atTop (𝓝 A))
      (h2 : Tendsto (fun i => localLq (P.q/P.p) (f i)) atTop (𝓝 B))
      (h3 : Tendsto (fun i => rieszDensityEnergy P.N P.alpha (f i)) atTop (𝓝 D))
      (h4 : ∀ i, rieszDensityEnergy P.N P.alpha (f i) ≤
        L (localLq (2/P.p) (f i)) (localLq (P.q/P.p) (f i))) : D ≤ L A B :=
    le_of_tendsto_of_tendsto h3 ((hL.tendsto (A,B)).comp (h1.prodMk_nhds h2))
      (Eventually.of_forall h4)
  have hm : localLq (2/P.p) ρ = massL2 u := by
    rw [show localLq (2/P.p) ρ = localLq 2 u from costMoment_absPow u hp 2]
    simp only [localLq,absPow,Real.rpow_two,massL2]
  rw [← hm, ← costMoment_absPow u hp P.q]
  refine pass (f := densityTruncation ρ) (densityTruncation_power_tendsto ha hn h2)
    (densityTruncation_power_tendsto hb hn hq) (truncation_energy hP hu) ?_
  intro i
  have hi : 0 ≤ (i : ℝ) + 1 := by positivity
  obtain ⟨g,hLip,hB,hR,hPower,_,hD⟩ :=
    exists_bounded_compact_tests_moments_energy hP.1 hP.2.1 hP.2.2.1 hi hi
      (densityTruncation_measurable h2.aestronglyMeasurable i)
      (densityTruncation_bounds ρ i) (densityTruncation_zero_exterior ρ i)
  refine pass (f := g) (hPower _ ha) (hPower _ hb) hD ?_
  intro j
  obtain ⟨K,hK⟩ := hLip j
  exact compact_comparison hP L h (show 0 ≤ (i : ℝ) + 1 + 2 by positivity) hK (hB j) (hR j)

end TfcComparison

namespace TfcOptimizer
variable {N : ℕ}

theorem parameters (hN : 0 < N) {α : ℝ} (ha : 0 < α) (han : α < (N:ℝ)) :
    (params N α).IsAdmissible := by
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  refine ⟨hN,ha,han,?_,?_⟩
  · change ((N:ℝ)+α)/N < p N α
    unfold p
    field_simp
    linarith
  · change 2*(N:ℝ)*p N α/(N+α) < q N
    rw [mul_comm _ (p N α),mul_div_assoc]
    exact (intermediate hN ha han).2

theorem p_range {α : ℝ} (ha : 0 < α) (han : α < (N:ℝ)) :
    1 < p N α ∧ p N α < 2 := by
  unfold p
  constructor <;> field_simp <;> linarith

/-- Attainment over the original, unrestricted L² ∩ L^q class. -/
theorem quotient_max (hN : 0 < N) {α : ℝ} (ha : 0 < α) (han : α < (N:ℝ)) :
    ∃ v : Profile N, admissible v ∧ centered v ∧
      ∀ w : Profile N, admissible w → Q α w ≤ Q α v := by
  obtain ⟨v,hv,hc,hmax⟩ := radial_quotient_max hN ha han
  have hP := parameters hN ha han
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have hc' : 0 < 2*α/N := div_pos (mul_pos two_pos ha) hn
  have hd : 0 < ((N:ℝ)-α)/N := div_pos (sub_pos.mpr han) hn
  let L := fun A B : ℝ => Q α v * (A ^ (2*α/N) * B ^ (((N:ℝ)-α)/N))
  have hL : Continuous (fun x : ℝ × ℝ => L x.1 x.2) :=
    continuous_const.mul ((continuous_fst.rpow_const (fun _ => Or.inr hc'.le)).mul
      (continuous_snd.rpow_const (fun _ => Or.inr hd.le)))
  have cmp (u : Profile N) (hu : TfcTf000.AdmissibleFunction (params N α) u)
      (hur : centered u) : interaction α u ≤ L (mass u) (localTerm u) := by
    by_cases hz : u =ᵐ[volume] (fun _ => 0)
    · have hA : mass u = 0 := by
        apply integral_eq_zero_of_ae
        filter_upwards [hz] with x hx
        simp [hx]
      have hD : interaction α u = 0 := by
        apply integral_eq_zero_of_ae
        filter_upwards [hz] with x hx
        simp [hx, Real.zero_rpow
          (show p N α ≠ 0 from (lt_trans zero_lt_one (p_range ha han).1).ne')]
      simp [L,hA,hD,Real.zero_rpow hc'.ne']
    · have hu' : admissible u := ⟨hu.1,hu.2,hz⟩
      obtain ⟨hA,hB⟩ := positive_moments hu'
      exact (div_le_iff₀ (by positivity : 0 < mass u ^ (2*α/N) *
        localTerm u ^ (((N:ℝ)-α)/N))).mp (hmax u hu' hur)
  refine ⟨v,hv,hc,fun w hw => ?_⟩
  obtain ⟨hA,hB⟩ := positive_moments hw
  unfold Q
  apply (div_le_iff₀ (by positivity)).mpr
  exact TfcComparison.transfer hP L hL cmp w ⟨hw.1,hw.2.1⟩

/-! ### Normalization on the full Pohozaev manifold -/

/-- Matching the ratio of the two moments makes the weighted arithmetic
mean exact at the reference profile. Smaller cost then gives a strict loss. -/
private theorem strict_cost {A B a b c d q D F : ℝ}
    (hA : 0 < A) (hB : 0 < B) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (hs : 1 < c+d) (hq : 0 < q) (hD : 0 < D)
    (hr : A*q*d = 2*B*c)
    (hbal : F * (A/2 + B/q) = D * (a/2+b/q))
    (hless : a/2+b/q < A/2+B/q) :
    D / (A^c * B^d) < F / (a^c * b^d) := by
  let t := (a/2+b/q) / (A/2+B/q)
  have ht : 0 < t := by unfold t; positivity
  have ht' : t < 1 := (div_lt_one (by positivity)).mpr hless
  have hsum : c/(c+d) + d/(c+d) = 1 := by rw [← add_div,div_self (by positivity : c+d ≠ 0)]
  have hmean : c/(c+d) * (a/A) + d/(c+d) * (b/B) = t := by
    unfold t
    field_simp
    linear_combination (b*A-a*B) * hr
  have hg := Real.geom_mean_le_arith_mean2_weighted
    (by positivity : 0 ≤ c/(c+d)) (by positivity : 0 ≤ d/(c+d))
    (by positivity : 0 ≤ a/A) (by positivity : 0 ≤ b/B) hsum
  rw [hmean] at hg
  have hlt : (a^c * b^d) / (A^c * B^d) < t := by
    have h := (Real.rpow_le_rpow (by positivity) hg (by positivity : 0 ≤ c+d)).trans_lt
      (show t^(c+d) < t by simpa only [Real.rpow_one] using
        Real.rpow_lt_rpow_of_exponent_gt ht ht' hs)
    rw [Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
      div_mul_cancel₀ _ (by positivity : c+d ≠ 0), div_mul_cancel₀ _ (by positivity : c+d ≠ 0),
      Real.div_rpow ha.le hA.le, Real.div_rpow hb.le hB.le, div_mul_div_comm] at h
    exact h
  have hF : F = D*t := by
    rw [show D*t = D*(a/2+b/q)/(A/2+B/q) by unfold t; rw [mul_div_assoc]]
    exact (eq_div_iff (by positivity)).mpr hbal
  rw [div_lt_div_iff₀ (by positivity) (by positivity),hF,mul_assoc]
  exact mul_lt_mul_of_pos_left ((div_lt_iff₀ (by positivity)).mp hlt) hD

/-- The balanced quotient maximizer minimizes energy on the full real
Pohozaev manifold. No sign or radial restriction on the competitor is used. -/
theorem minimizes (hN : 0 < N) {α : ℝ} (ha : 0 < α) (han : α < (N:ℝ))
    {u : Profile N} (hu : TfcTf000.IsPohozaevCompetitor (params N α) u)
    (hm : ∀ w : Profile N, admissible w → Q α w ≤ Q α u)
    (hr : mass u * q N * (((N:ℝ)-α)/N) = 2 * localTerm u * (2*α/N))
    (w : Profile N) (hw : TfcTf000.IsPohozaevCompetitor (params N α) w) :
    TfcTf000.energy (params N α) u ≤ TfcTf000.energy (params N α) w := by
  have hP := parameters hN ha han
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have hw' : admissible w := ⟨hw.1.1,hw.1.2,hw.2.1⟩
  have hu' : admissible u := ⟨hu.1.1,hu.1.2,hu.2.1⟩
  obtain ⟨hA,hB⟩ := positive_moments hu'
  obtain ⟨ha',hb'⟩ := positive_moments hw'
  rw [hu.energy_eq_local hP,hw.energy_eq_local hP]
  apply mul_le_mul_of_nonneg_left _ (div_pos hP.alpha_pos hP.N_add_alpha_pos).le
  by_contra! hless
  have hbal : TfcTf000.interaction (params N α) w * TfcTf000.localEnergy (params N α) u =
      TfcTf000.interaction (params N α) u * TfcTf000.localEnergy (params N α) w := by
    have hp := (mul_pos two_pos hP.p_pos).ne'
    apply mul_left_cancel₀ hP.N_add_alpha_pos.ne'
    rw [← mul_assoc,← mul_assoc _ (TfcTf000.interaction (params N α) u),
      ← (eq_div_iff hp).mp hw.cost_balance, ← (eq_div_iff hp).mp hu.cost_balance]
    ring
  have hs : 1 < 2*α/N + ((N:ℝ)-α)/N := by
    rw [← add_div,lt_div_iff₀ hn]
    linarith
  exact (hm w hw').not_gt (strict_cost hA hB ha' hb' (div_pos (mul_pos two_pos ha) hn)
    (div_pos (sub_pos.mpr han) hn) hs (q_pos N) (hu.interaction_pos hP) hr hbal hless)

/-- First amplitude, then spatial dilation. The former fixes the moment
ratio, the latter puts the profile on the Pohozaev manifold. -/
theorem balance (hN : 0 < N) {α : ℝ} (ha : 0 < α) (han : α < (N:ℝ))
    {w : Profile N} (hw : admissible w) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      TfcTf000.IsPohozaevCompetitor (params N α) (rescale a b w) ∧
      mass (rescale a b w) * q N * (((N:ℝ)-α)/N) =
        2 * localTerm (rescale a b w) * (2*α/N) := by
  have hP := parameters hN ha han
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  obtain ⟨hA,hB⟩ := positive_moments hw
  let c := 2*α/N
  let d := ((N:ℝ)-α)/N
  have hc : 0 < c := by unfold c; positivity
  have hd : 0 < d := div_pos (sub_pos.mpr han) hn
  have hq := q_pos N
  have he : 0 < q N - 2 := by
    rw [show q N - 2 = 2 / ((N:ℝ) + 1) by unfold q; field_simp; ring]
    positivity
  let R := mass w * q N * d / (2 * localTerm w * c)
  have hR : 0 < R := by unfold R; positivity
  let a := R ^ (q N - 2)⁻¹
  have hapos : 0 < a := by unfold a; positivity
  have hpow : a ^ (q N - 2) = R := Real.rpow_inv_rpow hR.le he.ne'
  have hpow' : a ^ q N = a ^ (2:ℝ) * R := by
    rw [← hpow, ← Real.rpow_add hapos, show 2 + (q N-2) = q N by ring]
  let z : Profile N := fun x => a * w x
  have hz : TfcTf000.AdmissibleFunction (params N α) z :=
    ⟨hw.1.const_mul a,hw.2.1.const_mul a⟩
  have hz' : TfcTf000.NonzeroAE z := by
    intro heq
    apply hw.2.2
    filter_upwards [heq] with x hx
    exact (mul_eq_zero.mp hx).resolve_left hapos.ne'
  let t := TfcTf000.originalRestoringScale (params N α) z
  have ht : 0 < t := hz.restoringScale_pos hP hz'
  have hb := inv_pos.mpr ht
  refine ⟨a,t⁻¹,hapos,hb,?_,?_⟩
  · exact hz.restoration_competitor hP hz'
  · have hs : mass (rescale a t⁻¹ w) = a ^ (2:ℝ) * (t⁻¹) ^ (-(N:ℝ)) * mass w := by
      simpa only [mass,Real.rpow_two] using moment_rescale w 2 hapos hb
    have hl : localTerm (rescale a t⁻¹ w) = a ^ q N * (t⁻¹) ^ (-(N:ℝ)) * localTerm w :=
      moment_rescale w (q N) hapos hb
    change mass _ * q N * d = 2 * localTerm _ * c
    rw [hs,hl,hpow']
    unfold R
    field_simp

end TfcOptimizer

namespace TfcOptimizer
variable {N : ℕ}

theorem ground_of_balanced (hN : 0 < N) {α : ℝ} (ha : 0 < α) (han : α < (N:ℝ))
    {u : Profile N} (hu : TfcTf000.IsPohozaevCompetitor (params N α) u)
    (hc : centered u)
    (hm : ∀ w : Profile N, admissible w → Q α w ≤ Q α u)
    (hr : mass u * q N * (((N:ℝ)-α)/N) = 2 * localTerm u * (2*α/N)) :
    TfcTf000.IsGroundState (params N α) u ∧ stationary α u := by
  have hP := parameters hN ha han
  obtain ⟨hp,hp'⟩ := p_range ha han
  obtain ⟨f,hf,hn,he⟩ := hc
  have hw : TfcTf000.RadialBoundary.WeakRadialWitness u := ⟨f,hf,hn,he⟩
  have hnn : TfcTf000.NonnegativeAE u := by
    let : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
    change ∀ᵐ x ∂volume, 0 ≤ u x
    filter_upwards [he,(volume : Measure (X N)).ae_ne 0] with x hx hx'
    rw [hx]
    exact hn _ (norm_pos_iff.mpr hx')
  have hmin := minimizes hN ha han hu hm hr
  have heq := TfcVariation.equation hP hp hu hnn hmin
  have hg : TfcTf000.IsGroundState (params N α) u :=
    ⟨hP,⟨hu.1,hnn,hu.2.1,heq⟩,hu,hmin⟩
  refine ⟨hg,?_⟩
  have hpos := TfcTf000.OriginalPositiveInverse.ground_positiveAE_p_lt_two hw hg hp'
  change ∀ᵐ x ∂volume, 0 < u x at hpos
  change ∀ᵐ x ∂volume, u x + u x ^ (q N - 1) = potential α u x * u x ^ (p N α - 1) at heq
  filter_upwards [hpos,heq] with x hx hy
  exact ⟨hx,TfcTf000.RadialBoundary.boundaryNonlinearity_of_equation hx hy⟩

/-- A centered maximizer can be placed in the original stationary class. -/
theorem restore_max (hN : 0 < N) {α : ℝ} (ha : 0 < α) (han : α < (N:ℝ))
    {w : Profile N} (hw : admissible w) (hc : centered w)
    (hm : ∀ v : Profile N, admissible v → Q α v ≤ Q α w) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      TfcTf000.IsGroundState (params N α) (rescale a b w) ∧
      stationary α (rescale a b w) := by
  obtain ⟨a,b,h1,h2,hu,hr⟩ := balance hN ha han hw
  refine ⟨a,b,h1,h2,ground_of_balanced hN ha han hu (hc.rescale h1 h2) ?_ hr⟩
  exact fun v hv => (hm v hv).trans_eq (Q_rescale hN w α h1 h2).symm

/-- The positive radial maximizer exists for the full interval 0 < α < N,
including α = 2. Both the full-real ground-state and the unrestricted
quotient comparisons are retained. -/
theorem exists_stationary_max (hN : 0 < N) {α : ℝ} (ha : 0 < α) (han : α < (N:ℝ)) :
    ∃ u : Profile N, admissible u ∧ centered u ∧
      TfcTf000.IsGroundState (params N α) u ∧ stationary α u ∧
      ∀ w : Profile N, admissible w → Q α w ≤ Q α u := by
  obtain ⟨w,hw,hc,hm⟩ := quotient_max hN ha han
  obtain ⟨a,b,h1,h2,hg,hs⟩ := restore_max hN ha han hw hc hm
  have hu := hg.isPohozaevCompetitor
  refine ⟨rescale a b w,⟨hu.1.1,hu.1.2,hu.2.1⟩,hc.rescale h1 h2,hg,hs,?_⟩
  exact fun v hv => (hm v hv).trans_eq (Q_rescale hN w α h1 h2).symm

/-! ### An equivalent sharp mass bound -/

/-- The ratio B/A of the local L^q moment to the L² mass on a ground state. -/
def ratio (N : ℕ) (α : ℝ) := q N * ((N:ℝ)-α) / (4*α)

def massThreshold (N : ℕ) (α : ℝ) :=
  ((1 + ratio N α) / ((ratio N α) ^ (((N:ℝ)-α)/N) * bound N α)) ^ ((N:ℝ)/α)

theorem ground_ratio {α : ℝ} {u : Profile N}
    (hg : TfcTf000.IsGroundState (params N α) u) :
    localTerm u = ratio N α * mass u := by
  have h := hg.isPohozaevCompetitor.cost_balance
  rw [hg.isSolution.nehari hg.isAdmissible] at h
  change (N:ℝ) * (mass u / 2 + localTerm u / q N) =
    ((N:ℝ) + α) * (mass u + localTerm u) / (2 * p N α) at h
  have ha : 0 < α := hg.1.2.1
  unfold ratio q
  unfold p q at h
  field_simp at h ⊢
  linear_combination -2 * h

theorem ground_energy {α : ℝ} {u : Profile N}
    (hg : TfcTf000.IsGroundState (params N α) u) :
    TfcTf000.energy (params N α) u = mass u / 4 := by
  rw [hg.isPohozaevCompetitor.energy_eq_local hg.isAdmissible]
  change α / ((N:ℝ) + α) * (mass u / 2 + localTerm u / q N) = _
  have ha : 0 < α := hg.1.2.1
  have hq := q_pos N
  rw [ground_ratio hg]
  unfold ratio
  field_simp
  ring

private theorem quotient_of_moments {α : ℝ} (ha : 0 < α) (han : α < (N:ℝ))
    {u : Profile N} (hA : 0 < mass u)
    (hB : localTerm u = ratio N α * mass u)
    (hD : interaction α u = mass u + localTerm u) :
    Q α u = (1 + ratio N α) /
      ((ratio N α) ^ (((N:ℝ)-α)/N) * (mass u) ^ (α/N)) := by
  have hn := ha.trans han
  have hr : 0 < ratio N α :=
    div_pos (mul_pos (q_pos N) (sub_pos.mpr han)) (by positivity)
  unfold Q
  rw [hD,hB,Real.mul_rpow hr.le hA.le,
    mul_left_comm (mass u ^ _),← Real.rpow_add hA,
    show 2*α/N + ((N:ℝ)-α)/N = 1+α/N by field_simp; ring,
    Real.rpow_add hA, Real.rpow_one]
  field_simp

theorem ground_quotient {α : ℝ} {u : Profile N}
    (hg : TfcTf000.IsGroundState (params N α) u) :
    Q α u = (1 + ratio N α) /
      ((ratio N α) ^ (((N:ℝ)-α)/N) * (mass u) ^ (α/N)) := by
  have hc := hg.isPohozaevCompetitor
  exact quotient_of_moments hg.1.2.1 hg.1.2.2.1
    (positive_moments (w := u) ⟨hc.1.1,hc.1.2,hc.2.1⟩).1 (ground_ratio hg)
    (hg.isSolution.nehari hg.isAdmissible)

theorem threshold_identity {α : ℝ} (ha : 0 < α) (han : α < (N:ℝ)) :
    massThreshold N α ^ (α/N) =
      (1 + ratio N α) / ((ratio N α) ^ (((N:ℝ)-α)/N) * bound N α) := by
  have hn := ha.trans han
  have hN : 0 < N := Nat.cast_pos.mp hn
  have hr : 0 < ratio N α :=
    div_pos (mul_pos (q_pos N) (sub_pos.mpr han)) (by positivity)
  have hb := bound_pos hN ha han
  unfold massThreshold
  rw [← Real.rpow_mul (by positivity),show ((N:ℝ)/α)*(α/N) = 1 by field_simp,
    Real.rpow_one]

/-- The comparison of a ground state with the explicit candidate reverses
the mass comparison. The threshold contains only the frozen constants. -/
theorem ground_comparison {α : ℝ} {u : Profile N}
    (hg : TfcTf000.IsGroundState (params N α) u) :
    (Q α u ≤ Q α (bubble N) ↔ massThreshold N α ≤ mass u) ∧
    (Q α (bubble N) ≤ Q α u ↔ mass u ≤ massThreshold N α) := by
  have hN : 0 < N := hg.1.1
  have ha : 0 < α := hg.1.2.1
  have han : α < (N:ℝ) := hg.1.2.2.1
  have hn := ha.trans han
  have hr : 0 < ratio N α :=
    div_pos (mul_pos (q_pos N) (sub_pos.mpr han)) (by positivity)
  have hb := bound_pos hN ha han
  have hT : 0 < massThreshold N α := by unfold massThreshold; positivity
  have hu := hg.isPohozaevCompetitor
  have hA := (positive_moments (w := u) ⟨hu.1.1,hu.1.2,hu.2.1⟩).1
  have hv := (explicit_value hN ha han).2
  rw [rawQ_eq hN ha] at hv
  rw [ground_quotient hg,hv,← Real.rpow_le_rpow_iff hT.le hA.le (div_pos ha hn),
    ← Real.rpow_le_rpow_iff hA.le hT.le (div_pos ha hn),threshold_identity ha han]
  constructor
  · rw [div_le_iff₀ (by positivity),div_le_iff₀ (by positivity)]
    ring_nf
  · rw [le_div_iff₀ (by positivity),le_div_iff₀ (by positivity)]
    ring_nf

/-- Every original ground state has the same quotient as the centered
maximizer. In particular this implication needs no uniqueness theorem. -/
theorem ground_max {α : ℝ} {u : Profile N}
    (hg : TfcTf000.IsGroundState (params N α) u) :
    ∀ w : Profile N, admissible w → Q α w ≤ Q α u := by
  have hN : 0 < N := hg.1.1
  have ha : 0 < α := hg.1.2.1
  have han : α < (N:ℝ) := hg.1.2.2.1
  obtain ⟨v,_,_,hv,_,hm⟩ := exists_stationary_max hN ha han
  have hA : mass u = mass v := hg.common_massL2 hv
  rw [ground_quotient hg,hA,← ground_quotient hv]
  exact hm

/-- One side of the sharp mass estimate holds unconditionally. -/
theorem ground_mass_upper {α : ℝ} {u : Profile N}
    (hg : TfcTf000.IsGroundState (params N α) u) :
    mass u ≤ massThreshold N α := by
  have hN : 0 < N := hg.1.1
  have ha : 0 < α := hg.1.2.1
  have han : α < (N:ℝ) := hg.1.2.2.1
  exact (ground_comparison hg).2.mp (ground_max hg _ (explicit_value hN ha han).1)

theorem optimal_iff_mass_lower {α : ℝ} {u : Profile N}
    (hg : TfcTf000.IsGroundState (params N α) u) :
    optimal N α ↔ massThreshold N α ≤ mass u := by
  rw [← (ground_comparison hg).1]
  have hu := hg.isPohozaevCompetitor
  exact ⟨fun h => h u ⟨hu.1.1,hu.1.2,hu.2.1⟩,
    fun h w hw => (ground_max hg w hw).trans h⟩

/-- It suffices to compare one centered ground state per non-Newton parameter
with a scalar computable from the frozen bound. -/
def MassLower : Prop :=
  ∀ (N : ℕ) (α : ℝ), 0 < N → 0 < α → α < (N:ℝ) → α ≠ 2 →
    ∃ u : Profile N, centered u ∧ TfcTf000.IsGroundState (params N α) u ∧
      massThreshold N α ≤ mass u

theorem offNewton_iff_massLower : OffNewton ↔ MassLower := by
  constructor
  · intro h N α hN ha han hn
    obtain ⟨u,_,hc,hg,_,_⟩ := exists_stationary_max hN ha han
    exact ⟨u,hc,hg,(optimal_iff_mass_lower hg).mp (h N α hN ha han hn)⟩
  · intro h N α hN ha han hn
    obtain ⟨u,_,hg,hA⟩ := h N α hN ha han hn
    exact (optimal_iff_mass_lower hg).mpr hA

/-- The sharp inequality holds for every admissible real competitor. -/
theorem optimal_all (hN : 0 < N) {α : ℝ} (ha : 0 < α) (han : α < (N:ℝ)) :
    optimal N α := by
  obtain ⟨u,hu,hc,hg,_,hmax⟩ := exists_stationary_max hN ha han
  have hr : localTerm u = ((N:ℝ)+2)*(N-α)/(2*α*(N+1))*mass u := by
    rw [ground_ratio hg,ratio,q]
    field_simp
    ring
  obtain ⟨a,b,h1,h2,hle⟩ := trace_comparison hN ha han hu hc hg hr
  exact fun z hz => ((hmax z hz).trans hle).trans_eq (Q_rescale hN (bubble N) α h1 h2)

/-- Every ground state has the explicit squared L² mass. -/
theorem ground_mass_exact {α : ℝ} {u : Profile N}
    (hg : TfcTf000.IsGroundState (params N α) u) : mass u = massThreshold N α :=
  le_antisymm (ground_mass_upper hg) ((optimal_iff_mass_lower hg).mp
    (optimal_all hg.1.1 hg.1.2.1 hg.1.2.2.1))

end TfcOptimizer

open TfcOptimizer

theorem Conjectures.Tfc.Remark11ExplicitOptimizer : (by
    classical
    exact
    ∀ (N : ℕ) (α : ℝ), 0 < N → 0 < α → α < (N : ℝ) →
    let n : ℝ := N;
    let X := EuclideanSpace ℝ (Fin N);
    let p := (n + α + 2) / (n + 1);
    let q := 2 * (n + 2) / (n + 1);
    let θ := ((n + α)*q - 2*n*p) / (n*p*(q-2));
    let K : X → ℝ := fun z => if z = 0 then 0 else
      Real.Gamma ((n-α)/2) / (Real.pi^(n/2) * (2:ℝ)^α * Real.Gamma (α/2))
        * ‖z‖^(α-n);
    let Q : (X → ℝ) → ℝ := fun w =>
      (∫ x : X, (∫ y : X, K (x-y) * |w y|^p) * |w x|^p) /
        ((∫ x : X, |w x|^(2:ℕ))^(p*θ) *
          (∫ x : X, |w x|^q)^(2*p*(1-θ)/q));
    let admissible : (X → ℝ) → Prop := fun w =>
      MeasureTheory.MemLp w 2 MeasureTheory.volume ∧ MeasureTheory.MemLp w (ENNReal.ofReal q) MeasureTheory.volume ∧
        ¬ (w =ᵐ[MeasureTheory.volume] (fun _ => 0));
    let v : X → ℝ := fun x => (1 + ‖x‖^(2:ℕ))^(-(n+1)/2);
    let bound : ℝ := n*(n+α+2) / (Real.pi^(α/2) * (2:ℝ)^(α+1) * (n+2)) *
      (Real.Gamma ((n-α)/2) / Real.Gamma ((n+α)/2+1)) *
      ((n+2)/(2*(n+1)) * (Real.Gamma (n+1) / Real.Gamma (n/2+1)))^(α/n);
    admissible v ∧ Q v = bound ∧ ∀ w : X → ℝ, admissible w → Q w ≤ Q v) := by
  intro N α hN ha han n E p' q' θ K Q' adm v B
  obtain ⟨hv,hv'⟩ := explicit_value hN ha han
  refine ⟨hv,hv',?_⟩
  change ∀ w : Profile N, admissible w → rawQ α w ≤ rawQ α (bubble N)
  simpa only [rawQ_eq hN ha] using
    (show ∀ w : Profile N, admissible w → Q α w ≤ Q α (bubble N) from optimal_all hN ha han)
