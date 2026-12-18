import Mathlib
import Conjectures.Erdos.P509.Part4
/-
Erdős 509, ported to Goldbach (toolchain v4.36.0, Mathlib fc4f59e5).
Source: lefttosolve2/open-math-agents pull request 298833, author ksepehr,
file proofs/Erdos509.erdos_509.lean at commit 20df56514ddfece41847a827cc3bfc15aedffc86.
https://github.com/lefttosolve2/open-math-agents/pull/298833
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
Changes: the statement of Erdos509.BoundedDiscCover is inlined as ECover.Goal,
the file is split into modules, and the final theorem is named for the task.
-/
section

/- The limit mass of cutoff differences and their action on continuous tests. -/
open MeasureTheory Set Filter Topology Metric Real
noncomputable section
namespace ECover.Shift

variable {r h : ℝ} {p U V : ℂ → ℝ} {μ ν : Measure ℂ}

set_option maxHeartbeats 2000000 in
theorem weight_limit (c : Regular μ U) (hp : Continuous p) (hh : 0 < h) :
    Tendsto (fun r => weight p h r μ) (𝓝[>] 0) (𝓝 (-form h p U)) := by
  let := c.prob
  have hl : Local (fun x => pot h μ x - U x) := by
    have hd := regular_local hh c
    obtain ⟨R,hR⟩ := hd
    refine ⟨R,fun z hz => ?_⟩
    have heq := hR z hz
    rw [delta,regular_avg hh c] at heq
    exact sub_eq_zero.mpr (sub_eq_zero.mp heq).symm
  have hi : Integrable (fun x => p x * (pot h μ x - U x)) volume :=
    (hl.mul_l p).integrable (hp.mul ((continuous_pot c.bounded hh).sub c.cont))
  have hm : -form h p U = ∫ x, p x * (pot h μ x - U x) := by
    rw [form, ← integral_neg]
    apply integral_congr_ae
    filter_upwards with x
    rw [delta,regular_avg hh c]
    ring
  rw [hm]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => |p x * (pot h μ x - U x)|) ?_ ?_ hi.abs ?_
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact (hp.mul ((continuous_pot c.bounded hh).sub
      (continuous_pot c.bounded hr))).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds hh)] with r hr hrh
    filter_upwards with x
    have hs := pot_mono c.bounded hr hrh x
    have ht := c.le_pot hr x
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hs),
      abs_of_nonneg (sub_nonneg.mpr (ht.trans hs))]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left ht _) (abs_nonneg _)
  · filter_upwards with x
    exact tendsto_const_nhds.mul (tendsto_const_nhds.sub (c.lim.tendsto_at x))

def unitMass (h : ℝ) (U : ℂ → ℝ) := -form h (fun _ => 1) U

set_option maxHeartbeats 2000000 in
theorem mass_limit (c : Regular μ U) (hh : 0 < h) :
    Tendsto (fun r => mass h r) (𝓝[>] 0) (𝓝 (unitMass h U)) := by
  let := c.prob
  apply (weight_limit c (p := fun _ => 1) continuous_const hh).congr'
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds hh)] with r hr hrh
  exact dual_one c.bounded hr hrh

set_option maxHeartbeats 2000000 in
theorem unitMass_lower (c : Regular μ U) (hh : 0 < h) :
    π * h^2/8 ≤ unitMass h U := by
  apply ge_of_tendsto (mass_limit c hh)
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds (half_pos hh))] with r hr hrh
  exact mass_lower hr hh hrh

set_option maxHeartbeats 2000000 in
theorem unitMass_pos (c : Regular μ U) (hh : 0 < h) : 0 < unitMass h U :=
  lt_of_lt_of_le (by positivity) (unitMass_lower c hh)

set_option maxHeartbeats 2000000 in
theorem weight_error (c : Regular μ U) (hp : Continuous p) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ (h r : ℝ), 0 < r → r ≤ h → h ≤ δ →
      |weight p h r μ - (∫ x, p x ∂μ) * mass h r| ≤ ε * mass h r := by
  let := c.prob
  obtain ⟨R,hR⟩ := c.bounded
  have hu := (isCompact_closedBall (0 : ℂ) (1+R)).uniformContinuousOn_of_continuous
    hp.continuousOn
  obtain ⟨δ,hd,hx⟩ := Metric.uniformContinuousOn_iff_le.mp hu ε he
  refine ⟨min δ 1,lt_min hd zero_lt_one,?_⟩
  intro h r hr hrh hh
  have hi := dual_integrable c.bounded hp hr hrh
  have hj := (int_cont c.bounded hp).mul_const (mass h r)
  rw [weight_dual c.bounded hp hr hrh,← integral_mul_const,← integral_sub hi hj]
  apply le_trans abs_integral_le_integral_abs
  have hl : ∀ᵐ y ∂μ, |dual p h r y - p y * mass h r| ≤ ε * mass h r := by
    filter_upwards [hR] with y hy
    apply dual_error hp hr hrh
    intro x hx'
    rw [← Real.dist_eq]
    apply hx
    · rw [mem_closedBall,dist_zero_right]
      linarith [norm_add_le x y,hh.trans (min_le_right _ _)]
    · rw [mem_closedBall,dist_zero_right]
      linarith
    · rw [dist_eq_norm,add_sub_cancel_right]
      exact hx'.trans (hh.trans (min_le_left _ _))
  have hb := integral_mono_ae (hi.sub hj).abs (integrable_const (ε * mass h r)) hl
  simpa only [Pi.sub_apply,integral_const,probReal_univ,one_smul] using hb

end ECover.Shift
end

end

section

/- The symmetric difference form obtained by a measure-preserving translation. -/
open MeasureTheory Set Filter Topology Metric Real
noncomputable section
namespace ECover.Shift

def planeRing (h : ℝ) : Measure (ℂ × ℂ) := volume.prod (ringLaw 0 h)

def jet (p q : ℂ → ℝ) (v : ℂ → ℂ) (w : ℂ × ℂ) :=
  p w.1 * (q w.1 - q (w.1 + v w.2))

def edge (p q : ℂ → ℝ) (w : ℂ × ℂ) :=
  (p w.1 - p (w.1+w.2)) * (q w.1 - q (w.1+w.2))

variable {p q : ℂ → ℝ} {v : ℂ → ℂ} {h : ℝ}

set_option maxHeartbeats 2000000 in
theorem continuous_jet (hp : Continuous p) (hq : Continuous q) (hv : Continuous v) :
    Continuous (jet p q v) := by
  unfold jet
  fun_prop

set_option maxHeartbeats 2000000 in
theorem jet_int (h : ℝ) (hp : Continuous p) (hq : Continuous q) (hc : Local p ∨ Local q)
    (hv : Continuous v) (hn : ∀ z, ‖v z‖ = ‖z‖) : Integrable (jet p q v) (planeRing h) := by
  apply int_mixed (F := fun x z => jet p q v (x,z)) (ringLaw_bounded 0 h)
    (continuous_jet hp hq hv)
  rcases hc with ⟨R,hR⟩|⟨R,hR⟩
  · refine ⟨R,Eventually.of_forall fun _ x hx => ?_⟩
    simp [jet,hR x hx]
  · refine ⟨R+|h|,?_⟩
    filter_upwards [ring_norm h] with z hz
    intro x hx
    have hm := norm_le_norm_sub_add x (-v z)
    rw [sub_neg_eq_add,norm_neg,hn,hz] at hm
    have hx' : R < ‖x‖ := by linarith [abs_nonneg h]
    have ha : R < ‖x+v z‖ := by linarith
    simp [jet,hR x hx',hR _ ha]

set_option maxHeartbeats 2000000 in
theorem jet_eq (h : ℝ) (hp : Continuous p) (hq : Continuous q) (hc : Local p ∨ Local q)
    (hv : Continuous v) (hn : ∀ z, ‖v z‖ = ‖z‖)
    (he : ∀ x, (∫ z, q (x+v z) ∂ringLaw 0 h) = avg h q x) :
    (∫ w, jet p q v w ∂planeRing h) = form h p q := by
  rw [planeRing,integral_prod _ (jet_int h hp hq hc hv hn),form]
  apply integral_congr_ae
  filter_upwards with x
  have hi : Integrable (fun z => q (x+v z)) (ringLaw 0 h) :=
    int_cont (ringLaw_bounded 0 h) (hq.comp (continuous_const.add hv))
  simp only [jet,delta]
  rw [integral_const_mul,integral_sub (integrable_const _) hi,he]
  simp

set_option maxHeartbeats 2000000 in
theorem shear_integral {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {T : X → Y} {f : Y → ℝ}
    (ht : MeasurePreserving T μ ν) (hf : Integrable f ν) :
    Integrable (f ∘ T) μ ∧ (∫ x, (f ∘ T) x ∂μ) = ∫ y, f y ∂ν := by
  have hi : Integrable f (μ.map T) := ht.map_eq.symm ▸ hf
  refine ⟨(integrable_map_measure hi.aestronglyMeasurable ht.measurable.aemeasurable).mp hi,?_⟩
  exact (integral_map ht.measurable.aemeasurable hi.aestronglyMeasurable).symm.trans
    (by rw [ht.map_eq])

set_option maxHeartbeats 2000000 in
theorem edge_id (h : ℝ) (hp : Continuous p) (hq : Continuous q)
    (hc : Local p ∨ Local q) :
    Integrable (edge p q) (planeRing h) ∧ (∫ w, edge p q w ∂planeRing h) = 2 * form h p q := by
  let shift := fun z : ℂ × ℂ => (z.1+z.2,z.2)
  have hm : MeasurePreserving shift (planeRing h) (planeRing h) :=
    measurePreserving_add_prod volume (ringLaw 0 h)
  have hi := jet_int h hp hq hc continuous_id (fun z => rfl)
  have hj := jet_int h hp hq hc continuous_neg norm_neg
  obtain ⟨hk,hk'⟩ := shear_integral hm hj
  have he : edge p q = jet p q id + (jet p q Neg.neg) ∘ shift := by
    funext w
    simp only [edge,jet,shift,Function.comp_apply,Pi.add_apply,id_eq,add_neg_cancel_right]
    ring
  have hneg : ∀ x, (∫ z, q (x + -z) ∂ringLaw 0 h) = avg h q x :=
    fun x => avg_neg (p := fun z => q (x+z)) h (hq.comp (continuous_const.add continuous_id))
  rw [he]
  refine ⟨hi.add hk,?_⟩
  rw [integral_add' hi hk,hk',jet_eq h hp hq hc continuous_neg norm_neg hneg,
    jet_eq h hp hq hc continuous_id (fun z => rfl) (fun x => rfl),two_mul]

set_option maxHeartbeats 2000000 in
theorem form_symm (h : ℝ) (hp : Continuous p) (hq : Continuous q) (hc : Local p ∨ Local q) :
    form h p q = form h q p := by
  have he : edge p q = edge q p := by
    ext w
    exact mul_comm _ _
  have hl := (edge_id h hp hq hc).2
  rw [he,(edge_id h hq hp hc.symm).2] at hl
  linarith

end ECover.Shift
end

end

section

/- Positivity by monotone truncation of a function vanishing at infinity. -/
open MeasureTheory Set Filter Topology Metric Real
noncomputable section
namespace ECover.Shift

def Fades (f : ℂ → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ x : ℂ, R < ‖x‖ → |f x| ≤ ε

variable {p q : ℂ → ℝ} {μ ν : Measure ℂ} {h ε : ℝ}

set_option maxHeartbeats 2000000 in
theorem fades_diff (c : Regular μ p) (d : Regular ν q) :
    Fades (fun x => p x - q x) := by
  intro ε he
  obtain ⟨A,hA⟩ := c.diff_far d he
  obtain ⟨B,hB⟩ := d.diff_far c he
  refine ⟨max A B,fun x hx => abs_le.mpr ⟨?_,hA _ ((le_max_left _ _).trans hx.le)⟩⟩
  linarith [hB x ((le_max_right _ _).trans hx.le)]

set_option maxHeartbeats 2000000 in
theorem Fades.sub_local (hf : Fades p) (hq : Local q) :
    Fades (fun x => p x - q x) := by
  intro ε he
  obtain ⟨A,hA⟩ := hf ε he
  obtain ⟨B,hB⟩ := hq
  refine ⟨max A B,fun x hx => ?_⟩
  simpa only [hB x ((le_max_right _ _).trans_lt hx),sub_zero] using
    hA x ((le_max_left _ _).trans_lt hx)

def trim (ε x : ℝ) := max (x-ε) 0 + min (x+ε) 0

set_option maxHeartbeats 2000000 in
theorem trim_mono (ε : ℝ) : Monotone (trim ε) := by
  intro a b hab
  exact add_le_add (max_le_max (sub_le_sub hab le_rfl) le_rfl)
    (min_le_min (add_le_add hab le_rfl) le_rfl)

set_option maxHeartbeats 2000000 in
theorem trim_small {x : ℝ} (he : 0 < ε) : |trim ε x - x| ≤ ε := by
  unfold trim
  rw [abs_le]
  rcases le_total 0 (x-ε) with hi|hi
  · rw [max_eq_left hi,min_eq_right (by linarith)]
    constructor <;> linarith
  rw [max_eq_right hi]
  rcases le_total 0 (x+ε) with hj|hj
  · rw [min_eq_right hj]
    constructor <;> linarith
  rw [min_eq_left hj]
  constructor <;> linarith

set_option maxHeartbeats 2000000 in
theorem Fades.trim_local (hf : Fades p) (he : 0 < ε) :
    Local (fun x => trim ε (p x)) := by
  obtain ⟨R,hR⟩ := hf ε he
  refine ⟨R,fun x hx => ?_⟩
  obtain ⟨hl,hu⟩ := abs_le.mp (hR x hx)
  simp only [trim,max_eq_right (sub_nonpos.mpr hu),min_eq_right (show 0 ≤ p x+ε by linarith), add_zero]

set_option maxHeartbeats 2000000 in
theorem form_trim (h : ℝ) (hf : Fades p) (hp : Continuous p) (he : 0 < ε) :
    0 ≤ form h (fun x => trim ε (p x)) p := by
  have ht : Continuous (fun x => trim ε (p x)) := by unfold trim; fun_prop
  apply nonneg_of_mul_nonneg_right _ (zero_lt_two (α := ℝ))
  rw [← (edge_id h ht hp (.inl (hf.trim_local he))).2]
  apply integral_nonneg
  intro w
  unfold edge
  rcases le_total (p w.1) (p (w.1+w.2)) with hl|hl
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (trim_mono _ hl)) (sub_nonpos.mpr hl)
  exact mul_nonneg (sub_nonneg.mpr (trim_mono _ hl)) (sub_nonneg.mpr hl)

set_option maxHeartbeats 2000000 in
theorem form_nonneg (hf : Fades p) (hp : Continuous p) (hd : Local (delta h p)) :
    0 ≤ form h p p := by
  have hc := continuous_delta h hp
  have hi := hd.integrable hc
  have hj : Integrable (fun x => p x * delta h p x) volume :=
    (hd.mul_l p).integrable (hp.mul hc)
  let A := ∫ x, |delta h p x|
  have ha : 0 ≤ A := integral_nonneg fun _ => abs_nonneg _
  have hle : ∀ ε : ℝ, 0 < ε → 0 ≤ form h p p + ε * A := by
    intro ε he
    have ht : Continuous (fun x => trim ε (p x)) := by unfold trim; fun_prop
    have hu : Integrable (fun x => trim ε (p x) * delta h p x) volume :=
      (hd.mul_l _).integrable (ht.mul hc)
    have hv := hi.abs.const_mul ε
    have hb : ∀ x, trim ε (p x) * delta h p x ≤ p x * delta h p x + ε * |delta h p x| := by
      intro x
      have hh := mul_le_mul_of_nonneg_right (trim_small (x := p x) he) (abs_nonneg (delta h p x))
      rw [← abs_mul] at hh
      linarith only [(le_abs_self _).trans hh]
    have hk := integral_mono hu (hj.add hv) hb
    rw [integral_add' hj hv, integral_const_mul] at hk
    exact (form_trim h hf hp he).trans hk
  by_contra! hbad
  have hpos : 0 < A+1 := by linarith
  let d := -form h p p / (A+1)
  have hp' : 0 < d := div_pos (neg_pos.mpr hbad) hpos
  have hid : d*(A+1) = -form h p p := div_mul_cancel₀ _ hpos.ne'
  linarith only [hid,hp',hle d hp']

end ECover.Shift
end

end

section

/- The square comparison for trial functions of compact support. -/
open MeasureTheory Set Filter Topology Metric Real
noncomputable section
namespace ECover.Shift

variable {p q v : ℂ → ℝ} {h : ℝ}

set_option maxHeartbeats 2000000 in
theorem delta_sub_local (hp : Continuous p) (hq : Continuous q)
    (hd : Local (delta h p)) (he : Local (delta h q)) :
    Local (delta h (fun x => p x - q x)) := by
  rw [show delta h (fun x => p x - q x) = (fun x => delta h p x - delta h q x)
    from funext (delta_sub h hp hq)]
  exact hd.sub he

set_option maxHeartbeats 2000000 in
theorem form_sub_left (hp : Continuous p) (hq : Continuous q)
    (hv : Continuous v) (hd : Local (delta h v)) :
    form h (fun x => p x - q x) v = form h p v - form h q v := by
  have hc := continuous_delta h hv
  have hi := (hd.mul_l p).integrable (hp.mul hc)
  have hj := (hd.mul_l q).integrable (hq.mul hc)
  unfold form
  simp only [sub_mul]
  exact integral_sub hi hj

set_option maxHeartbeats 2000000 in
theorem form_sub_right (hp : Continuous p) (hq : Continuous q)
    (hv : Continuous v) (hd : Local (delta h p)) (he : Local (delta h q)) :
    form h v (fun x => p x - q x) = form h v p - form h v q := by
  have hi := (hd.mul_l v).integrable (hv.mul (continuous_delta h hp))
  have hj := (he.mul_l v).integrable (hv.mul (continuous_delta h hq))
  unfold form
  simp only [delta_sub h hp hq, mul_sub]
  exact integral_sub hi hj

set_option maxHeartbeats 2000000 in
theorem form_square (hp : Continuous p) (hv : Continuous v)
    (hf : Fades p) (hd : Local (delta h p)) (hc : Local v) :
    2 * form h v p ≤ form h p p + form h v v := by
  have he := hc.delta_local h
  have hl := delta_sub_local hp hv hd he
  have hi := form_nonneg (hf.sub_local hc) (hp.sub hv) hl
  rw [form_sub_left (v := fun x => p x - v x) hp hv (hp.sub hv) hl, form_sub_right hp hv hp hd he,
    form_sub_right hp hv hv hd he, form_symm h hp hv (.inr hc)] at hi
  linarith

end ECover.Shift
end

end

section

/- A quantitative bound for the energy cost of multiplying by a Lipschitz function. -/
open MeasureTheory Set Filter Topology Metric Real
open scoped NNReal
noncomputable section
namespace ECover.Shift

variable {R ε h : ℝ} {L : ℝ≥0} {u φ : ℂ → ℝ}

def charge (R b : ℝ) (w : ℂ × ℂ) :=
  (closedBall (0 : ℂ) R).indicator (fun _ => b) w.1

set_option maxHeartbeats 2000000 in
theorem charge_integrable (h R b : ℝ) : Integrable (charge R b) (planeRing h) := by
  have hs : IntegrableOn (fun _ : ℂ => b) (closedBall 0 R) volume :=
    integrableOn_const (isCompact_closedBall _ _).measure_ne_top
  exact (hs.integrable_indicator measurableSet_closedBall).comp_fst (ringLaw 0 h)

set_option maxHeartbeats 2000000 in
theorem charge_integral (h b : ℝ) (hr : 0 ≤ R) :
    (∫ w, charge R b w ∂planeRing h) = R^2 * π * b := by
  unfold charge planeRing
  rw [integral_fun_fst,integral_indicator_const _ measurableSet_closedBall,
    area_ball R hr,probReal_univ,one_smul,smul_eq_mul]

set_option maxHeartbeats 2000000 in
theorem edge_compare (hh : 0 < h) (he : 0 ≤ ε) (hb : ∀ z, |u z| ≤ ε)
    (hs : ∀ z, R < ‖z‖ → u z = 0) (hf : LipschitzWith L φ) :
    ∀ᵐ w ∂planeRing h, edge (fun x => φ x * u x) (fun x => φ x * u x) w -
        edge (fun x => φ x ^ 2 * u x) u w ≤ charge R (ε^2 * ((L:ℝ) * h)^2) w := by
  have hm : ∀ᵐ w ∂planeRing h, ‖w.2‖ = |h| :=
    Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually (ring_norm h)
  filter_upwards [hm] with w hw
  have heq : edge (fun x => φ x * u x) (fun x => φ x * u x) w -
      edge (fun x => φ x ^ 2 * u x) u w =
      u w.1 * u (w.1+w.2) * (φ w.1 - φ (w.1+w.2))^2 := by
    unfold edge
    ring
  rw [heq, charge]
  by_cases hR : w.1 ∈ closedBall (0 : ℂ) R
  · rw [indicator_of_mem hR]
    have hφ := hf.dist_le_mul w.1 (w.1+w.2)
    rw [Real.dist_eq,dist_eq_norm,sub_add_cancel_left,norm_neg,hw,abs_of_pos hh] at hφ
    have hp : u w.1 * u (w.1+w.2) ≤ ε^2 := by
      calc
        _ ≤ |u w.1 * u (w.1+w.2)| := le_abs_self _
        _ = _ := abs_mul _ _
        _ ≤ ε * ε := mul_le_mul (hb _) (hb _) (abs_nonneg _) he
        _ = _ := (sq ε).symm
    exact mul_le_mul hp (sq_le_sq.mpr (hφ.trans (le_abs_self _))) (sq_nonneg _) (sq_nonneg _)
  · have hx : R < ‖w.1‖ := by simpa only [mem_closedBall, dist_zero_right,not_le] using hR
    simp only [hs _ hx, zero_mul, indicator_of_notMem hR, le_refl]

set_option maxHeartbeats 2000000 in
theorem form_weight (hh : 0 < h) (hr : 0 ≤ R) (he : 0 ≤ ε) (hc : Continuous u)
    (hb : ∀ z, |u z| ≤ ε) (hs : ∀ z, R < ‖z‖ → u z = 0) (hf : LipschitzWith L φ) :
    form h (fun x => φ x * u x) (fun x => φ x * u x) ≤
      form h (fun x => φ x ^ 2 * u x) u + (R^2 * π * (ε^2 * ((L:ℝ) * h)^2))/2 := by
  have hu : Local u := ⟨R,hs⟩
  have hp : Continuous (fun x => φ x * u x) := hf.continuous.mul hc
  have hq : Continuous (fun x => φ x ^ 2 * u x) := (hf.continuous.pow 2).mul hc
  obtain ⟨h1,h1'⟩ := edge_id h hp hp (.inl (hu.mul_l φ))
  obtain ⟨h2,h2'⟩ := edge_id h hq hc (.inr hu)
  have hn := integral_mono_ae (h1.sub h2) (charge_integrable h R _)
    (edge_compare hh he hb hs hf)
  rw [integral_sub' h1 h2, h1',h2',charge_integral _ _ hr] at hn
  linarith

set_option maxHeartbeats 2000000 in
theorem form_gain {g : ℂ → ℝ} (hh : 0 < h) (hr : 0 ≤ R) (he : 0 ≤ ε)
    (hg : Continuous g) (fg : Fades g) (lg : Local (delta h g))
    (hc : Continuous u) (hb : ∀ z, |u z| ≤ ε)
    (hs : ∀ z, R < ‖z‖ → u z = 0) (hf : LipschitzWith L φ) :
    2 * form h (fun x => φ x * u x) g - form h (fun x => φ x ^ 2 * u x) u ≤
      form h g g + (R^2 * π * (ε^2 * ((L:ℝ) * h)^2))/2 := by
  have hu : Local u := ⟨R,hs⟩
  have hp : Continuous (fun x => φ x * u x) := hf.continuous.mul hc
  linarith only [form_square hg hp fg lg (hu.mul_l φ), form_weight hh hr he hc hb hs hf]

end ECover.Shift
end

end

section

/- Weak recovery of the charge and the normalized area form. -/
open MeasureTheory Set Filter Topology Metric Real
noncomputable section
namespace ECover.Shift

variable {μ ν σ : Measure ℂ} {U V S p : ℂ → ℝ}

set_option maxHeartbeats 2000000 in
theorem charge_limit (c : Regular μ U) (d : Regular ν V) (hp : Continuous p) :
    Tendsto (fun h => -form h p U / unitMass h V) (𝓝[>] 0) (𝓝 (∫ x, p x ∂μ)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨δ,hd,hu⟩ := weight_error c hp (half_pos he)
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds hd)] with h hh hhδ
  have hm := unitMass_pos d (show 0 < h from hh)
  have hbound : |-form h p U - (∫ x, p x ∂μ) * unitMass h V| ≤ ε/2 * unitMass h V := by
    apply le_of_tendsto_of_tendsto
      ((weight_limit c hp hh).sub ((mass_limit d hh).const_mul (∫ x, p x ∂μ))).abs
      ((mass_limit d hh).const_mul _)
    filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds (show 0 < h from hh))] with r hr hrh
    exact hu h r hr hrh hhδ
  rw [Real.dist_eq,div_sub' hm.ne',mul_comm (unitMass h V),abs_div,abs_of_pos hm]
  exact lt_of_le_of_lt ((div_le_iff₀ hm).mpr hbound) (half_lt_self he)

set_option maxHeartbeats 2000000 in
theorem diff_limit (c : Regular μ U) (d : Regular ν V) (e : Regular σ S) (hp : Continuous p) :
    Tendsto (fun h => form h p (fun x => U x - V x) / unitMass h S)
      (𝓝[>] 0) (𝓝 ((∫ x, p x ∂ν) - ∫ x, p x ∂μ)) := by
  apply ((charge_limit d e hp).sub (charge_limit c e hp)).congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  rw [form_sub_right c.cont d.cont hp (regular_local hh c) (regular_local hh d)]
  ring

end ECover.Shift
end

end

section

/- A local energy estimate for a trial function and four regular laws. -/
open MeasureTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace ECover

def LocalGain : Prop :=
  ∀ {σ ω τ ζ : Measure ℂ} {S W T V : ℂ → ℝ}
    {N R ε : ℝ} {L : ℝ≥0} {φ : ℂ → ℝ},
    Regular σ S → Regular ω W → Regular τ T → Regular ζ V →
    0 ≤ R → 0 ≤ ε →
    (∀ z, |W z - S z| ≤ ε) →
    (∀ z, R < ‖z‖ → W z = S z) →
    (∀ᵐ z ∂ω, W z = S z) → (∀ᵐ z ∂ζ, W z = S z) →
    (∀ᵐ z ∂τ, V z = N) → (∀ᵐ z ∂ζ, V z = N) →
    LipschitzWith L φ →
    2 * (∫ z, φ z * (W z - S z) ∂τ) - (∫ z, φ z ^ 2 * (W z - S z) ∂σ)
      ≤ N - (∫ z, T z ∂τ) + 4 * R ^ 2 * (L : ℝ) ^ 2 * ε ^ 2

end ECover
end

end

section

/- A local gain from testing the difference of two equilibrium laws. -/
open MeasureTheory Set Filter Topology Metric Real
open scoped NNReal
noncomputable section
namespace ECover
namespace Shift

variable {σ ω τ ζ : Measure ℂ} {S W T V : ℂ → ℝ}
  {N R ε h : ℝ} {L : ℝ≥0} {φ : ℂ → ℝ}

set_option maxHeartbeats 2000000 in
theorem gain_step (c : Regular σ S) (d : Regular ω W) (e : Regular τ T) (f : Regular ζ V)
    (hr : 0 ≤ R) (he : 0 ≤ ε) (hb : ∀ z, |W z - S z| ≤ ε)
    (hs : ∀ z, R < ‖z‖ → W z = S z) (hf : LipschitzWith L φ) (hh : 0 < h) :
    2 * (form h (fun x => φ x * (W x-S x)) (fun x => V x-T x) / unitMass h S) -
      form h (fun x => φ x ^ 2 * (W x-S x)) (fun x => W x-S x) / unitMass h S ≤
        form h (fun x => V x-T x) (fun x => V x-T x) / unitMass h S +
          4 * R^2 * (L:ℝ)^2 * ε^2 := by
  have hl := delta_sub_local f.cont e.cont (regular_local hh f) (regular_local hh e)
  have hu : Continuous (fun x => W x - S x) := d.cont.sub c.cont
  have hq := form_gain hh hr he (f.cont.sub e.cont) (fades_diff f e) hl hu hb
    (fun z hz => sub_eq_zero.mpr (hs z hz)) hf
  have hm := unitMass_pos c hh
  rw [← mul_div_assoc, ← sub_div,div_le_iff₀ hm,add_mul,div_mul_cancel₀ _ hm.ne']
  have hcost := mul_le_mul_of_nonneg_left (unitMass_lower c hh)
    (show 0 ≤ 4 * R^2 * (L:ℝ)^2 * ε^2 by positivity)
  exact hq.trans (add_le_add le_rfl (by linarith only [hcost]))

set_option maxHeartbeats 2000000 in
theorem diff_pair_integral (e : Regular τ T) (f : Regular ζ V)
    (hτ : ∀ᵐ z ∂τ, V z = N) (hζ : ∀ᵐ z ∂ζ, V z = N) :
    (∫ z, V z - T z ∂τ) - (∫ z, V z - T z ∂ζ) = N - (∫ z, T z ∂τ) := by
  let := e.prob
  let := f.prob
  rw [integral_sub (f.integrable e) (e.integrable e),
    integral_sub (f.integrable f) (e.integrable f),
    e.mutual f,integral_eq_const hτ,integral_eq_const hζ,sub_self,sub_zero]

end Shift

set_option maxHeartbeats 2000000 in
theorem local_gain : LocalGain := by
  intro σ ω τ ζ S W T V N R ε L φ c d e f hr he hb hs hw hz ht hv hf
  have hp : Continuous (fun x => φ x * (W x-S x)) := hf.continuous.mul (d.cont.sub c.cont)
  have hq : Continuous (fun x => φ x ^ 2 * (W x-S x)) :=
    (hf.continuous.pow 2).mul (d.cont.sub c.cont)
  have ha := Shift.diff_limit f e c hp
  have hu := Shift.diff_limit d c c hq
  have hg := Shift.diff_limit f e c (show Continuous (fun x => V x-T x) from f.cont.sub e.cont)
  have h0 : (∫ x, φ x * (W x-S x) ∂ζ) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hz] with x hx
    simp [hx]
  have h1 : (∫ x, φ x ^ 2 * (W x-S x) ∂ω) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hw] with x hx
    simp [hx]
  rw [h0,sub_zero] at ha
  rw [h1,sub_zero] at hu
  rw [Shift.diff_pair_integral e f ht hv] at hg
  apply le_of_tendsto_of_tendsto ((ha.const_mul 2).sub hu)
    (hg.add_const (4 * R^2 * (L:ℝ)^2 * ε^2))
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact Shift.gain_step c d e f hr he hb hs hf hh

end ECover
end

end

section

/- A proper block gains capacity after applying the test and the local energy bound. -/
open MeasureTheory Set Filter Topology Metric Real
open scoped NNReal
noncomputable section
namespace ECover

def GainStep : Prop :=
  ∀ {μ ν : Measure ℂ} {U V p : ℂ → ℝ} {X : Set ℂ} {N R : ℝ} {L : ℝ≥0},
    Regular μ U → Cert X ν V N → LipschitzWith L p →
    (∫ z, avgY ν z ∂ν) < objY μ ν (avgY μ) p → 0 ≤ R →
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ᶠ t in 𝓝[>] (0:ℝ),
    ∀ (S W : ℂ → ℝ) (ω ζ : Measure ℂ) (Y : Set ℂ) (Z : ℂ → ℝ) (P : ℝ),
    Regular (μ.map (press t)) S → Regular ω W → Cert Y ζ Z P →
    (∀ᵐ z ∂ν.map (press t), z ∈ Y) →
    (∀ z, |W z - S z| ≤ 2*t) →
    (∀ z, R < ‖z‖ → W z = S z) →
    (∀ᵐ z ∂ω, W z = S z) → (∀ᵐ z ∂ζ, W z = S z) →
    (∀ᵐ z ∂μ, |(W (press t z) - S (press t z)) - t * (avgY μ z - e)| ≤ t^2) →
    (∀ᵐ z ∂ν, |(W (press t z) - S (press t z)) - t * (avgY μ z - e)| ≤ t^2) →
    N ≤ P

end ECover
end

end

section

/- The local energy inequality pays for the entire compression cost of a proper block. -/
open MeasureTheory Set Filter Topology Metric Real
open scoped NNReal
noncomputable section
namespace ECover

set_option maxHeartbeats 2000000 in
theorem pressed_energy_lower {ν : Measure ℂ} {V T : ℂ → ℝ} {X : Set ℂ} {t N : ℝ}
    (d : Cert X ν V N) (ht : Pressed ν V t T) :
    N - t * (∫ z, avgY ν z ∂ν) - t^2 ≤ ∫ z, T z ∂ν.map (press t) := by
  let := d.prob
  let := d.na
  have hi := int_cont d.bounded (cont_avgY ν)
  have hj : Integrable (fun z => T (press t z)) ν :=
    int_cont d.bounded (ht.reg.cont.comp (cont_press t))
  have hle : ∀ᵐ z ∂ν, N - t * avgY ν z - t^2 ≤ T (press t z) := by
    filter_upwards [d.onK] with z hz
    have hl := (abs_le.mp (ht.taylor z)).1
    rw [d.eq z hz] at hl
    linarith
  have hk : Integrable (fun z => N - t * avgY ν z) ν :=
    (integrable_const N).sub (hi.const_mul t)
  have hb : Integrable (fun z => N - t * avgY ν z - t^2) ν :=
    hk.sub (integrable_const _)
  have hm := integral_mono_ae hb hj hle
  rw [integral_sub hk (integrable_const _),
    integral_sub (integrable_const _) (hi.const_mul _),integral_const_mul] at hm
  rw [integral_map (cont_press t).measurable.aemeasurable ht.reg.cont.aestronglyMeasurable]
  simpa using hm

set_option maxHeartbeats 2000000 in
theorem gain_step : GainStep := by
  intro μ ν U V p X N R L r d hp h hr
  have hh := press_trial r d.toRegular hp.continuous (1 + 16 * R^2 * (L:ℝ)^2) h
  filter_upwards [hh] with e he
  filter_upwards [he,self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2))]
    with t htrial hpos ht
  intro S W ω ζ Y Z P hs hw hz hν hb hsupp hω hζ hm hn
  have h0 : 0 < t := hpos
  obtain ⟨T,hT⟩ := d.toRegular.pressed h0.le ht
  have hlow := pressed_energy_lower d hT
  have hleft := htrial (fun z => W z - S z) (hw.cont.sub hs.cont) hm hn
  have hright := local_gain hs hw hT.reg hz.toRegular hr (show 0 ≤ 2*t by positivity)
    hb hsupp hω hζ (hν.mono fun z hzy => hz.eq z hzy)
    (hz.onK.mono fun z hzy => hz.eq z hzy) hp
  linarith only [hlow,hleft,hright]

end ECover
end

end

section

/- All proper subfamilies can use the same enlargement parameters. -/
open MeasureTheory Set Filter Topology Metric Real
noncomputable section
namespace ECover

variable {ι : Type} [Fintype ι] [Nonempty ι] {A : ι → Set ℂ} {μ : Measure ℂ}
  {U : ℂ → ℝ} {R : ℝ}

set_option maxHeartbeats 2000000 in
theorem block_gain (ha : ∀ i, Piece (A i)) (hd : Apart A)
    (c : Cert (⋃ i, A i) μ U (level (⋃ i, A i)))
    (hp : ∀ z, 0 < avgY μ z) (hr : 0 ≤ R)
    (J : Set ι) (hJ : Proper J)
    (hg : ∀ ν V, Cert (Block A J) ν V (level (Block A J)) →
      0 < ∫ z, avgY (μ.restrict (Block A J)ᶜ) z ∂ν) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ b : Expansion A μ R e t,
      level (Block A J) ≤ level (Block b.B J) := by
  have hx := family_block ha hJ.1
  obtain ⟨ν,V,d⟩ := hx.cert existence_proof
  obtain ⟨p,L,hl,hs⟩ := block_trial ha hd c hJ d hp (hg ν V d)
  filter_upwards [gain_step c.toRegular d hl hs hr] with e he
  filter_upwards [he] with t ht
  intro b
  have hy := family_block b.pieces hJ.1
  obtain ⟨ζ,Z,k⟩ := hy.cert existence_proof
  have him := (ae_image hx.compact d.onK (cont_press t)).mono
    fun _ h => press_block b.image J h
  refine ht b.S b.W b.ω ζ _ Z _ b.reg b.cert.toRegular k him b.bound b.large ?_ ?_
    (c.onK.mono b.variation) (d.onK.mono fun z h => b.variation z (block_sub A J h))
  · exact (b.cert.frontier_ae (family_union b.pieces).compact).mono (union_boundary b.edge)
  · filter_upwards [k.frontier_ae hy.compact] with z hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp (block_frontier b.pieces J hz)
    exact b.edge i z hi

set_option maxHeartbeats 2000000 in
theorem improvement : Improvement := by
  classical
  intro ι fi ne A μ U ha hd hz c hf hx
  obtain ⟨hp,hg⟩ := strictY ι A μ U ha hd hz c hf hx
  obtain ⟨R,hR,hh⟩ := expansions ha hd hz c hf hp
  let P := {J : Set ι // Proper J}
  have hg' : ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ J : P, ∀ᶠ t in 𝓝[>] (0:ℝ),
      ∀ b : Expansion A μ R e t, level (Block A J) ≤ level (Block b.B J) :=
    eventually_all.mpr fun J => block_gain ha hd c hp hR J J.2 (hg J J.2)
  obtain ⟨e,hb,hl⟩ := (hh.and hg').exists
  obtain ⟨t,⟨b⟩,hs⟩ := (hb.and (eventually_all.mpr hl)).exists
  have hz' := press_union b.image (mem_image_of_mem (press t) hz)
  rw [press_zero] at hz'
  exact ⟨b.B,⟨b.pieces,hz',b.drop.le,fun J hJ => hs ⟨J,hJ⟩ b,
    b.ω,b.W,b.cert,b.center.ge⟩,b.drop⟩

set_option maxHeartbeats 2000000 in
theorem covering : Goal := reduction_one improvement

end ECover
end

end
