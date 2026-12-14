import Conjectures.Goldbach.OaiDec12B19Schanuel.Part010Upgrade
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part040Support
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part044Configuration

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost.Limit
section

/-!
# Gaussian limit of a logistic tail

Conditioning the radial logistic law on a large first coordinate gives a Gaussian call limit
in the transverse coordinate, including at zero limiting variance. Extracting the first
coefficient of the partition function reduces `SwitchLimit` to `SectorBounds`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost

open Tensor Tensor.Flat PeriodRelations.Score Presentation
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped Classical RealInnerProductSpace

namespace Logistic

def scale (a : ℝ) := √(a+1)

def inflate (a : ℝ) (w : Space) : Space :=
  (a + X w, scale a • w.2)

def scaled (a : ℝ) (w : Space) :=
  rexp a * (a+1) * pdf (inflate a w)

local instance spaceHaar : (volume : Measure Space).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]
  infer_instance

lemma inflate_integral {a : ℝ} (ha : 0 ≤ a) (f : Space → ℝ) :
    ∫ w, f w = (a+1) * ∫ w, f (inflate a w) := by
  let M : Space →ₗ[ℝ] Space := LinearMap.id.prodMap (scale a • LinearMap.id)
  have hs : 0 < scale a := by unfold scale; positivity
  have hd : M.det = a+1 := by
    simp [M, LinearMap.det_prodMap, LinearMap.det_smul, scale, sq_sqrt (by positivity : 0 ≤ a+1)]
  have he : MeasurableEmbedding M := by
    apply M.continuous_of_finiteDimensional.measurableEmbedding
    rintro ⟨x,z⟩ ⟨y,w⟩
    change (x, scale a • z) = (y, scale a • w) → _
    simp only [Prod.mk.injEq]
    exact fun h => ⟨h.1, smul_right_injective _ hs.ne' h.2⟩
  have e (w) : inflate a w = (a,0) + M w := by simp [inflate, M, X]
  simp_rw [e]
  rw [← he.integral_map (fun w => f ((a,0) + w)),
    Measure.map_linearMap_addHaar_eq_smul_addHaar _ (by rw [hd]; positivity),
    hd, integral_smul_measure, integral_add_left_eq_self, smul_eq_mul,
    ENNReal.toReal_ofReal (by positivity), abs_of_pos (by positivity),
    mul_inv_cancel_left₀ (by positivity)]

def region := {w | 0 < X w}

lemma region_meas : MeasurableSet region := measurableSet_lt measurable_const continuous_X.measurable

lemma scaled_integral {a : ℝ} (ha : 0 ≤ a) (f : Space → ℝ) :
    ∫ w in region, scaled a w * f (inflate a w) = rexp a * increment a f := by
  have m : MeasurableSet {w | a < X w} := measurableSet_lt measurable_const continuous_X.measurable
  rw [← integral_indicator region_meas, increment, ← integral_indicator m, integral_law,
    inflate_integral ha (fun w => pdf w * _), ← mul_assoc, ← integral_const_mul]
  congr 1; ext w
  by_cases h : 0 < w.1
  · simp [region, scaled, inflate, X, h, mul_assoc]
  · simp [region, inflate, X, h]

def error (a v s g : ℝ) :=
  ∫ w in region, scaled a w * (put v s w - g)

lemma error_eq {a : ℝ} (ha : 0 ≤ a) (v s g : ℝ) :
    error a (v*scale a) s g =
      rexp a * (increment a (put v s) - tail a * g) := by
  have e (w) : put (v*scale a) s w = put v s (inflate a w) := by
    simp [put, inflate, Y, mul_assoc]
  simp only [error,e]
  rw [scaled_integral ha (fun w => put v s w - g), ← increment_const]
  unfold increment
  rw [integral_sub (intPut ..).integrableOn (integrable_const _)]

lemma radius_sq {a : ℝ} (ha : 0 ≤ a) (w : Space) :
    radius (inflate a w)^2 = (a+X w)^2 + (a+1)*‖w.2‖^2 := by
  simp only [radius, radiusAt, inflate, X, norm_smul]
  rw [sq_sqrt (by positivity), mul_pow, Real.norm_eq_abs, sq_abs, scale,
    sq_sqrt (by positivity)]

lemma radius_lower {a : ℝ} (ha : 0 ≤ a) {w} (hw : w ∈ region) :
    a ≤ radius (inflate a w) ∧ a-1+‖w‖ ≤ radius (inflate a w) := by
  change 0 < X w at hw
  have hr : a + X w ≤ radius (inflate a w) := le_of_abs_le (left_le ..)
  refine ⟨by linarith, ?_⟩
  change a - 1 + max |X w| ‖w.2‖ ≤ _
  rw [abs_of_pos hw, add_max]
  apply max_le (by linarith)
  by_cases h : ‖w.2‖ ≤ 1
  · linarith
  refine le_of_sq_le_sq ?_ (by linarith)
  rw [radius_sq ha]
  nlinarith [mul_nonneg ha (sq_nonneg (‖w.2‖-1))]

lemma scaled_le {a} (ha : 0 ≤ a) {w} (hw : w ∈ region) :
    ‖scaled a w‖ ≤ rexp (1-‖w‖) := by
  obtain ⟨h₁,h₂⟩ := radius_lower ha hw
  unfold scaled
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (pdf_nonneg _)), mul_assoc]
  calc
    _ ≤ rexp a * ((1+radius (inflate a w)) * pdf (inflate a w)) := by
      gcongr _ * (?_ * _)
      · exact pdf_nonneg _
      · linarith
    _ ≤ rexp a * rexp (-radius (inflate a w)) :=
      mul_le_mul_of_nonneg_left (radial_le' _ (radiusAt_nonneg ..)) (exp_nonneg _)
    _ ≤ _ := by rw [← exp_add, exp_le_exp]; linarith

lemma radius_ratio_limit (w : Space) :
    Tendsto (fun a => radius (inflate a w)/(a+1)) atTop (𝓝 1) := by
  have ht : Tendsto (fun a : ℝ => a+1) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
  have h : Tendsto (fun a => √((1+(X w-1)/(a+1))^2+‖w.2‖^2/(a+1))) atTop (𝓝 1) := by
    simpa using! ((((tendsto_const_nhds.div_atTop ht (a := X w-1)).const_add 1).pow 2).add
      ((tendsto_const_nhds (x := ‖w.2‖^2)).div_atTop ht)).sqrt
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with a ha
  rw [← sqrt_sq (show 0 ≤ radius (inflate a w)/(a+1) from
    div_nonneg (radiusAt_nonneg ..) (by positivity)), div_pow, radius_sq ha.le]
  congr 1
  field_simp
  ring

lemma radius_limit {w} (hw : w ∈ region) :
    Tendsto (fun a => radius (inflate a w)-a) atTop (𝓝 (X w+‖w.2‖^2/2)) := by
  have ht : Tendsto (fun a : ℝ => a+1) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
  have hz := ((tendsto_const_nhds (x := X w-1)).div_atTop ht).const_add 1
  rw [show (2 : ℝ) = 1+(1+0) by norm_num]
  refine (((tendsto_const_nhds (x := ‖w.2‖^2)).div
    ((radius_ratio_limit w).add hz) (by norm_num)).const_add _).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with a ha
  have hx : 0 < X w := hw
  have hr := (radius_lower ha.le hw).1
  dsimp
  rw [show 1+(X w-1)/(a+1) = (a+X w)/(a+1) by field_simp; ring, ← add_div]
  have hp : 0 < radius (inflate a w) := ha.trans_le hr
  field_simp
  linear_combination - (radius_sq ha.le w)

def limitPdf (w : Space) := rexp (-(X w+‖w.2‖^2/2)) / (2*π)

lemma scaled_limit {w} (hw : w ∈ region) :
    Tendsto (fun a => scaled a w) atTop (𝓝 (limitPdf w)) := by
  let r := fun a => radius (inflate a w)
  have ht : Tendsto r atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ tendsto_id
    filter_upwards [eventually_ge_atTop (0:ℝ)] with a ha using (radius_lower ha hw).1
  have hz : Tendsto (fun a => rexp (-r a)) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp ht
  have h := ((((Real.continuous_exp.tendsto _).comp (radius_limit hw).neg).mul (hz.const_sub 1)).div
    ((((hz.const_add 1).pow 3).mul_const (2*π)).mul (radius_ratio_limit w))
    (by positivity))
  simp only [sub_zero, add_zero, one_pow, one_mul, mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with a ha
  have hr : 0 < radius (inflate a w) := ha.trans_le (radius_lower ha.le hw).1
  simp only [Pi.div_apply, Function.comp_apply, r, scaled, pdf, radial]
  rw [neg_sub, sub_eq_add_neg, exp_add]
  field_simp

lemma limit_centered (σ s : ℝ) :
    ∫ w in region, limitPdf w * (put σ s w - gaussianCall σ s) = 0 := by
  let f := gaussianPDFReal 0 1
  let g := fun y => f y * (max 0 (σ*y-s) - gaussianCall σ s)
  have hg : ∫ y, g y = 0 := by
    change ∫ y, gaussianPDFReal 0 1 y • (max 0 (σ*y-s) - gaussianCall σ s) = 0
    rw [← integral_gaussianReal_eq_integral_smul (by simp),
      integral_sub (gint_call ..) (integrable_const _)]
    simp [gaussianCall]
  have hz : ∫ z : ℂ, g z.re * f z.im = 0 :=
    (Complex.volume_preserving_equiv_real_prod.integral_comp
      Complex.measurableEquivRealProd.measurableEmbedding (fun p => g p.1 * f p.2)).trans (by
      rw [Measure.volume_eq_prod, integral_prod_mul, hg, zero_mul])
  let j := (Ioi 0).indicator (fun x => rexp (-x))
  rw [← integral_indicator region_meas]
  calc
    _ = ∫ w : Space, j w.1 * (g w.2.re * f w.2.im) := by
      congr 1; ext w
      by_cases h : 0 < w.1
      · simp [region, limitPdf, X, Y, put, j, g, h, f, gaussianPDFReal,
          Complex.sq_norm, Complex.normSq_apply]
        rw [show -((w.2.re*w.2.re + w.2.im*w.2.im)/2) =
              -w.2.re^2/2 + -w.2.im^2/2 by ring, exp_add, exp_add]
        field_simp
        rw [sq_sqrt (by positivity), sq_sqrt (by positivity)]
        ring
      · simp [region, j, X, h]
    _ = _ := by
      rw [Measure.volume_eq_prod, integral_prod_mul j (fun z : ℂ => g z.re * f z.im), hz, mul_zero]

lemma dominated {a} (ha : 0 ≤ a) {w} (hw : w ∈ region) {v K : ℝ} (hv : |v| ≤ K) (s g : ℝ) :
    ‖scaled a w * (put v s w - g)‖ ≤
      ((2*K + |s| + |g|) * rexp 1) * rexp (-(1/2)*‖w‖) := by
  have hK := (abs_nonneg v).trans hv
  have he : 1 ≤ rexp (‖w‖/2) := one_le_exp (by positivity)
  have hp : put v s w ≤ 2*K*rexp (‖w‖/2) + |s| * rexp (‖w‖/2) := by
    apply max_le (by positivity)
    rw [sub_eq_add_neg, mul_comm 2, mul_assoc]
    apply add_le_add
    · apply (le_abs_self _).trans
      rw [abs_mul]
      gcongr
      calc
        _ ≤ ‖w‖ := (Complex.abs_re_le_norm _).trans (le_max_right ..)
        _ ≤ _ := by linarith [add_one_le_exp (‖w‖/2)]
    · exact (neg_le_abs _).trans (le_mul_of_one_le_right (abs_nonneg _) he)
  rw [norm_mul]
  have hp' : ‖put v s w - g‖ ≤ (2*K + |s| + |g|)*rexp (‖w‖/2) := by
    apply (norm_sub_le ..).trans
    rw [Real.norm_of_nonneg (show 0 ≤ put v s w from le_max_left ..), add_mul, add_mul]
    exact add_le_add hp (le_mul_of_one_le_right (abs_nonneg _) he)
  apply (mul_le_mul (scaled_le ha hw) hp' (norm_nonneg _) (exp_nonneg _)).trans
  rw [mul_left_comm, ← exp_add, mul_assoc _ (rexp 1), ← exp_add]
  exact le_of_eq (by ring_nf)

lemma error_limit_aux {ι : Type} {l : Filter ι} [l.IsCountablyGenerated]
    {a v : ι → ℝ} {σ : ℝ} (s : ℝ) (ha : ∀ᶠ i in l, 0 ≤ a i)
    (hv : Tendsto v l (𝓝 σ)) (ht : σ ≠ 0 → Tendsto a l atTop) :
    Tendsto (fun i => error (a i) (v i) s (gaussianCall σ s)) l (𝓝 0) := by
  rw [← limit_centered σ s]
  unfold error
  apply tendsto_integral_filter_of_dominated_convergence
    (fun w => ((2*(|σ|+1)+|s|+|gaussianCall σ s|) * rexp 1)*rexp (-(1/2)*‖w‖))
  · unfold scaled inflate put X Y
    refine Eventually.of_forall fun i => Measurable.aestronglyMeasurable ?_
    have hpdf : Measurable (fun w : Space => pdf (a i + w.1, scale (a i) • w.2)) :=
      measurable_pdf.comp (show Measurable (fun w : Space => (a i + w.1, scale (a i) • w.2)) by fun_prop)
    exact (measurable_const.mul hpdf).mul (by fun_prop)
  · filter_upwards [ha, hv.abs.eventually (gt_mem_nhds (show |σ| < |σ|+1 by linarith))]
      with i ha' hv'
    filter_upwards [ae_restrict_mem region_meas] with w hw using dominated ha' hw (le_of_lt hv') s _
  · exact ((intExpNorm Space (by norm_num)).const_mul _).restrict
  · filter_upwards [ae_restrict_mem region_meas] with w hw
    have hp : Tendsto (fun i => put (v i) s w - gaussianCall σ s) l (𝓝 (put σ s w - gaussianCall σ s)) :=
      (tendsto_const_nhds.max ((hv.mul_const _).sub_const _)).sub_const _
    by_cases h : σ ≠ 0
    · exact ((scaled_limit hw).comp (ht h)).mul hp
    · have e : put σ s w - gaussianCall σ s = 0 := by
        simp [not_ne_iff.mp h, put, gaussianCall]
      rw [e] at hp ⊢
      rw [mul_zero]
      simp_rw [mul_comm (scaled _ _)]
      exact hp.zero_mul_isBoundedUnder_le ⟨_, eventually_map.mpr (ha.mono fun i hi => scaled_le hi hw)⟩

lemma error_limit {ι : Type} {l : Filter ι}
    {a v : ι → ℝ} {σ : ℝ} (s : ℝ) (ha : ∀ᶠ i in l, 0 ≤ a i)
    (hv : Tendsto v l (𝓝 σ)) (ht : σ ≠ 0 → Tendsto a l atTop) :
    Tendsto (fun i => error (a i) (v i) s (gaussianCall σ s)) l (𝓝 0) := by
  obtain ⟨m,_,hm,hm₀,hmt⟩ : ∃ m : Filter ℝ, m.IsCountablyGenerated ∧ Tendsto a l m ∧
      (∀ᶠ x in m, 0 ≤ x) ∧ (σ ≠ 0 → m ≤ atTop) := by
    by_cases h : σ ≠ 0
    · exact ⟨atTop, inferInstance, ht h, eventually_ge_atTop _, fun _ => le_rfl⟩
    · exact ⟨𝓟 (Ici 0), inferInstance, tendsto_principal.mpr ha,
        eventually_principal.mpr (fun _ h => h), fun hh => (h hh).elim⟩
  have hm' := (error_limit_aux s (tendsto_fst.eventually hm₀) tendsto_snd
    (fun h => tendsto_fst.mono_right (hmt h))).comp (hm.prodMk hv)
  exact hm'

lemma scale_diverges {ι : Type} {l : Filter ι}
    {a v : ι → ℝ} {σ : ℝ}
    (hv : Tendsto v l (𝓝 0)) (h : Tendsto (fun i => v i*scale (a i)) l (𝓝 σ))
    (hσ : σ ≠ 0) : Tendsto a l atTop := by
  apply tendsto_atTop.2
  intro b
  have hp : 0 < |σ|/2 := by positivity
  have hv' : Tendsto (fun i => |v i| * scale b) l (𝓝 0) := by
    simpa using hv.abs.mul_const (scale b)
  filter_upwards [hv'.eventually (gt_mem_nhds hp),
    h.abs.eventually (lt_mem_nhds (show |σ|/2 < |σ| by linarith))] with i hi hj
  change _ < _ at hi hj
  contrapose! hi
  refine le_of_lt (lt_of_lt_of_le hj ?_)
  unfold scale
  rw [abs_mul, abs_of_nonneg (sqrt_nonneg _)]
  gcongr

lemma tail_pos (a) : 0 < tail a := by unfold tail; positivity

lemma tendsto_put {ι : Type} {l : Filter ι}
    {a v : ι → ℝ} {σ : ℝ} (s : ℝ) (ha : ∀ᶠ i in l, 0 ≤ a i)
    (hv : Tendsto v l (𝓝 0)) (h : Tendsto (fun i => v i*scale (a i)) l (𝓝 σ)) :
    Tendsto (fun i => increment (a i) (put (v i) s) / tail (a i)) l (𝓝 (gaussianCall σ s)) := by
  have hz := error_limit s ha h (scale_diverges hv h)
  have hb : IsBoundedUnder (· ≤ ·) l ((fun x => ‖x‖) ∘ (fun i => 1+rexp (-a i))) := by
    refine ⟨2, eventually_map.mpr ?_⟩
    filter_upwards [ha] with i hi
    rw [Function.comp_apply, Real.norm_of_nonneg (by positivity)]
    linarith [show rexp (-a i) ≤ 1 by simpa]
  have hl := (hz.zero_mul_isBoundedUnder_le hb).add_const (gaussianCall σ s)
  rw [zero_add] at hl
  refine hl.congr' ?_
  filter_upwards [ha] with i hi
  rw [error_eq hi]
  unfold tail
  rw [exp_neg]
  field_simp
  ring

lemma tendsto_iterated {ι : Type} {l : Filter ι} {f : ι × ℝ → ℝ} {g : ι → ℝ} {x : ℝ}
    (hg : Tendsto g l (𝓝 x)) (hf : ∀ i, Tendsto (fun h => f (i,h)) atTop (𝓝 (g i))) :
    Tendsto f (l.curry atTop) (𝓝 x) := by
  intro s hs
  obtain ⟨u, hu, ho, hx⟩ := mem_nhds_iff.mp hs
  rw [mem_map, mem_curry_iff]
  filter_upwards [hg.eventually (ho.mem_nhds hx)] with i hi
  exact (hf i).eventually (mem_of_superset (ho.mem_nhds hi) hu)

lemma excess_limit {ι : Type} {l : Filter ι}
    {a t u b : ι → ℝ} {σ : ℝ} (s : ℝ) (ha : ∀ᶠ i in l, 0 ≤ a i)
    (ht : Tendsto t l (𝓝 0)) (hu : Tendsto u l (𝓝 0))
    (hb : Tendsto b l (𝓝 0))
    (h : Tendsto (fun i => (u i-t i)*scale (a i)) l (𝓝 σ)) :
    Tendsto (fun p : ι × ℝ =>
      excess (t p.1) (u p.1) s p.2 (a p.1) (b p.1) / tail (a p.1))
      (l.curry atTop) (𝓝 (gaussianCall σ s)) := by
  have hi := (tendsto_put s ha (by simpa using! hu.sub ht) h).add hb
  rw [add_zero] at hi
  apply tendsto_iterated hi
  intro i
  have hx := (tendsto_excess (t i) (u i) s (a i) (b i)).div_const (tail (a i))
  rw [add_div, mul_div_cancel_left₀ _ (tail_pos _).ne'] at hx
  exact hx

end Logistic

open Logistic

/-! ### Scalar extraction

A tower of sector prices `p(k)` at height h, bounded below
by h log binomial; compare its log partition at activities
μ/d to the baseline (for that lower bound). If the difference
is asymptotic to G times the baseline expected k for fixed μ,
then p(1) - h log d tends to G.

This is the univariate first-activation extraction step of the
cold-wire argument. We can use positivity rather than a complex
analytic estimate.
-/

namespace Partition

variable {d : ℕ}

def strike (d : ℕ) (μ : ℝ) := Real.log d - Real.log μ
def q (d : ℕ) (μ : ℝ) := 1+μ/d

def mass (d : ℕ) (μ : ℝ) := (d:ℝ)*tail (strike d μ)

def base (d : ℕ) (h μ : ℝ) := (d:ℝ)*(h * Real.log (1+rexp (-strike d μ)))

def logZ (p : Fin (d+1) → ℝ) (h μ : ℝ) :=
  h * Real.log (∑ k, rexp ((p k + (-h * strike d μ) * (k:ℕ))/h))

def gap (p : Fin (d+1) → ℝ) (h μ : ℝ) :=
  (logZ p h μ - base d h μ) / mass d μ

def coeff (p : Fin (d+1) → ℝ) (h : ℝ) (k : Fin (d+1)) :=
  h * (rexp (p k/h) - d.choose k) / (d:ℝ)^k.val

def activation (p : Fin (d+1) → ℝ) (h μ : ℝ) :=
  (∑ k, coeff p h k * μ^k.val) / μ / (q d μ)^(d-1)

lemma strike_nonneg (hd : 0 < d) {μ : ℝ} (hμ : μ ∈ Ioc (0:ℝ) 1) :
    0 ≤ strike d μ :=
  sub_nonneg.mpr (Real.log_le_log hμ.1 (hμ.2.trans (by exact_mod_cast hd)))

lemma strike_exp (hd : 0 < d) {μ : ℝ} (hμ : 0 < μ) :
    rexp (-strike d μ) = μ/d := by
  rw [strike, neg_sub, exp_sub, exp_log hμ, exp_log (by positivity)]

lemma q_one (d) {μ : ℝ} (hμ : 0 < μ) : 1 ≤ q d μ :=
  le_add_of_nonneg_right (by positivity)

lemma q_pow_bound (hd : 0 < d) {μ : ℝ} (hμ : 0 < μ) :
    q d μ ^ (d-1) ≤ rexp μ := by
  calc
    _ ≤ q d μ ^ d := pow_le_pow_right₀ (q_one d hμ) (by omega)
    _ ≤ rexp (μ/d) ^ d :=
      pow_le_pow_left₀ (zero_le_one.trans (q_one d hμ))
        (by rw [q, add_comm]; exact add_one_le_exp _) _
    _ = _ := by rw [← exp_nat_mul, mul_div_cancel₀ _ (by positivity)]

lemma mass_pos (hd : 0 < d) (μ : ℝ) : 0 < mass d μ :=
  mul_pos (by positivity) (tail_pos _)

lemma mass_eq (hd : 0 < d) {μ : ℝ} (hμ : 0 < μ) : mass d μ = μ/q d μ := by
  rw [mass, tail, strike_exp hd hμ, q, ← mul_div_assoc, mul_div_cancel₀ _ (by positivity)]

lemma mass_le (hd : 0 < d) {μ : ℝ} (hμ : 0 < μ) : mass d μ ≤ μ := by
  rw [mass_eq hd hμ]
  exact div_le_self hμ.le (q_one d hμ)

lemma mass_lower (hd : 0 < d) {μ : ℝ} (hμ : μ ∈ Ioc (0:ℝ) 1) :
    μ/2 ≤ mass d μ := by
  rw [mass_eq hd hμ.1]
  apply div_le_div_of_nonneg_left hμ.1.le (zero_lt_one.trans_le (q_one d hμ.1))
  have : μ/d ≤ μ := div_le_self hμ.1.le (by exact_mod_cast hd)
  unfold q; linarith [hμ.2]

lemma binomial (d) (μ : ℝ) :
    q d μ ^ d = ∑ k : Fin (d+1), (d.choose k : ℝ) * (μ/d)^k.val := by
  rw [q, add_comm, add_pow, ← Fin.sum_univ_eq_sum_range]
  simp [mul_comm]

lemma summation (hd : 0 < d) {h μ : ℝ} (hh : 0 < h) (hμ : 0 < μ)
    (p : Fin (d+1) → ℝ) :
    (∑ k, coeff p h k * μ^k.val) =
      h * (rexp (logZ p h μ/h) - q d μ ^ d) := by
  rw [logZ, mul_div_cancel_left₀ _ hh.ne', exp_log (by positivity), binomial,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [coeff, show (p k + (-h * strike d μ)*(k:ℕ))/h =
      p k/h + (k:ℕ)*(-strike d μ) by field_simp,
    exp_add, exp_nat_mul, strike_exp hd hμ, div_pow]
  ring

def bump (t x : ℝ) := t * (rexp (x/t) - 1)

lemma bump_bounds {t : ℝ} (ht : 0 < t) (x : ℝ) :
    x ≤ bump t x ∧ bump t x ≤ x * rexp (x/t) := by
  rw [bump, ← div_le_iff₀' ht, ← le_div_iff₀' ht, mul_div_right_comm]
  generalize x/t = y
  refine ⟨by linarith [add_one_le_exp y], ?_⟩
  have h := add_one_le_exp (-y)
  rw [exp_neg, ← one_div, le_div_iff₀ (exp_pos _)] at h
  linarith

lemma bump_limit {ι : Type} {l : Filter ι} {t x : ι → ℝ} {G : ℝ}
    (ht : Tendsto t l atTop) :
    Tendsto (fun i => bump (t i) (x i)) l (𝓝 G) ↔ Tendsto x l (𝓝 G) := by
  have hp := ht.eventually (eventually_gt_atTop 0)
  constructor
  · intro h
    have he : Tendsto (fun i => rexp (x i / t i)) l (𝓝 1) := by
      have hz := (h.div_atTop ht).add_const 1
      rw [zero_add] at hz
      refine hz.congr' ?_
      filter_upwards [hp] with i hi
      rw [bump, mul_div_cancel_left₀ _ hi.ne', sub_add_cancel]
    have hw := h.div he one_ne_zero
    rw [div_one] at hw
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hw h
      (hp.mono fun i hi => (div_le_iff₀ (exp_pos _)).mpr (bump_bounds hi _).2)
      (hp.mono fun i hi => (bump_bounds hi _).1)
  · intro h
    have he := h.mul ((Real.continuous_exp.tendsto _).comp (h.div_atTop ht))
    rw [exp_zero, mul_one] at he
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h he
      (hp.mono fun i hi => (bump_bounds hi _).1)
      (hp.mono fun i hi => (bump_bounds hi _).2)

lemma activation_eq (hd : 0 < d) {h μ : ℝ} (hh : 0 < h) (hμ : 0 < μ)
    (p : Fin (d+1) → ℝ) :
    activation p h μ = bump (h/mass d μ) (gap p h μ) := by
  have hq := zero_lt_one.trans_le (q_one d hμ)
  have hb : rexp (base d h μ / h) = q d μ ^ d := by
    rw [base, strike_exp hd hμ, ← q, mul_div_assoc, mul_div_cancel_left₀ _ hh.ne',
      exp_nat_mul, exp_log hq]
  rw [activation, summation hd hh hμ, bump, gap,
    div_div_div_cancel_right₀ (mass_pos hd μ).ne', sub_div, exp_sub, hb,
    mass_eq hd hμ, show q d μ ^ d = q d μ ^ (d-1) * q d μ from by
      rw [← pow_succ, Nat.sub_add_cancel hd]]
  field_simp

def first (d : ℕ) : Fin (d+1) := 1

lemma first_val (hd : 0 < d) : (first d).val = 1 :=
  by cases d with
     | zero => omega
     | succ d => simp [first]

lemma coeff_first (hd : 0 < d) {h : ℝ} (hh : 0 < h) (p : Fin (d+1) → ℝ) :
    coeff p h (first d) = bump h (p (first d) - h * Real.log d) := by
  rw [coeff, first_val hd, Nat.choose_one_right, pow_one, bump, sub_div,
    mul_div_cancel_left₀ _ hh.ne', exp_sub, exp_log (by positivity)]
  field_simp

structure Lower (p : Fin (d+1) → ℝ) (h : ℝ) : Prop where
  zero : p 0 = 0
  price (k : Fin (d+1)) : h * Real.log (d.choose k) ≤ p k

lemma coeff_nonneg {h : ℝ} (hh : 0 < h) {p : Fin (d+1) → ℝ} (hp : Lower p h) (k) :
    0 ≤ coeff p h k := by
  have hc : 0 < (d.choose k : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : k.val ≤ d)
  unfold coeff
  exact div_nonneg (mul_nonneg hh.le (sub_nonneg.mpr
    ((Real.log_le_iff_le_exp hc).mp ((le_div_iff₀' hh).mpr (hp.price k))))) (by positivity)

lemma sum_le_activation (hd : 0 < d) {h : ℝ} (hh : 0 < h) {p : Fin (d+1) → ℝ}
    (hp : Lower p h) {μ} (hμ : 0 < μ) :
    (∑ k, coeff p h k * μ^k.val) / μ ≤ activation p h μ * rexp μ := by
  have hq : 0 < q d μ ^ (d-1) := pow_pos (zero_lt_one.trans_le (q_one d hμ)) _
  have ha : 0 ≤ activation p h μ :=
    div_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ =>
      mul_nonneg (coeff_nonneg hh hp _) (by positivity)) hμ.le) hq.le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (q_pow_bound hd hμ) ha)
  rw [activation, div_mul_cancel₀ _ hq.ne']

lemma coeff_sandwich (hd : 0 < d) {h : ℝ} (hh : 0 < h) {p : Fin (d+1) → ℝ}
    (hp : Lower p h) {μ} (hμ : μ ∈ Ioc (0:ℝ) 1) :
    activation p h μ - activation p h 1 * rexp 1 * μ ≤ coeff p h (first d) ∧
    coeff p h (first d) ≤ activation p h μ * rexp μ := by
  obtain ⟨hμ,hμ'⟩ := hμ
  have cn := coeff_nonneg hh hp
  constructor
  · rw [sub_le_iff_le_add]
    have hz : coeff p h 0 = 0 := by simp [coeff,hp.zero]
    have hb := sum_le_activation hd hh hp zero_lt_one
    simp only [one_pow, mul_one, div_one] at hb
    calc
      _ ≤ (∑ k, coeff p h k * μ^k.val) / μ :=
        div_le_self (div_nonneg (Finset.sum_nonneg fun _ _ => mul_nonneg (cn _) (by positivity))
          hμ.le) (one_le_pow₀ (q_one d hμ))
      _ ≤ ∑ k, ((if k = first d then coeff p h k else 0) + coeff p h k * μ) := by
        rw [Finset.sum_div]
        refine Finset.sum_le_sum fun k _ => ?_
        by_cases e : k = first d
        · subst k
          rw [ite_eq_left rfl, first_val hd, pow_one, mul_div_cancel_right₀ _ hμ.ne']
          exact le_add_of_nonneg_right (mul_nonneg (cn _) hμ.le)
        rw [ite_eq_right e, zero_add]
        by_cases hk : k = 0
        · simp [hk,hz]
        have k2 : 2 ≤ k.val := by have : (0 : Fin (d+1)).val = 0 := rfl; have := first_val hd; omega
        rw [div_le_iff₀ hμ, mul_assoc, ← sq]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hμ.le hμ' k2) (cn _)
      _ ≤ _ := by
        simp [Finset.sum_add_distrib, ← Finset.sum_mul]
        gcongr
  · refine le_trans ?_ (sum_le_activation hd hh hp hμ)
    rw [le_div_iff₀ hμ]
    simpa [first_val hd] using
      (Finset.single_le_sum (f := fun k => coeff p h k * μ^k.val)
        (fun k _ => mul_nonneg (cn k) (by positivity)) (Finset.mem_univ (first d)))

lemma extract {ι : Type} {l : Filter ι} {d : ι → ℕ}
    (hd : ∀ i, 0 < d i) {h : ι → ℝ} (hh : Tendsto h l atTop)
    (p : ∀ i, Fin (d i + 1) → ℝ) (hp : ∀ᶠ i in l, Lower (p i) (h i)) {G : ℝ}
    (hg : ∀ μ ∈ Ioc (0:ℝ) 1, Tendsto (fun i => gap (p i) (h i) μ) l (𝓝 G)) :
    Tendsto (fun i => p i (first (d i)) - h i * Real.log (d i)) l (𝓝 G) := by
  have hh' := hh.eventually (eventually_gt_atTop 0)
  have ha (μ) (hμ : μ ∈ Ioc (0:ℝ) 1) :
      Tendsto (fun i => activation (p i) (h i) μ) l (𝓝 G) := by
    have ht : Tendsto (fun i => h i / mass (d i) μ) l atTop := by
      refine tendsto_atTop_mono' _ ?_ hh
      filter_upwards [hh'] with i hi
      rw [le_div_iff₀ (mass_pos (hd i) μ)]
      exact mul_le_of_le_one_right hi.le ((mass_le (hd i) hμ.1).trans hμ.2)
    refine ((bump_limit ht).mpr (hg μ hμ)).congr' ?_
    filter_upwards [hh'] with i hi using (activation_eq (hd i) hi hμ.1 _).symm
  apply (bump_limit hh).mp
  rw [tendsto_order]
  constructor
  · intro x hx
    have hz : Tendsto (fun μ => G-G*rexp 1*μ) (𝓝[>] 0) (𝓝 G) := by
      simpa using! (tendsto_nhdsWithin_of_tendsto_nhds
        (((continuous_id'.tendsto (0:ℝ)).const_mul (G*rexp 1)).const_sub G))
    obtain ⟨μ,hμ,ht⟩ := ((eventually_mem_set.mpr (Ioc_mem_nhdsGT zero_lt_one)).and
      (hz.eventually (lt_mem_nhds hx))).exists
    have hl := (ha μ hμ).sub (((ha 1 ⟨zero_lt_one,le_rfl⟩).mul_const (rexp 1)).mul_const μ)
    filter_upwards [hh', hp, hl.eventually (lt_mem_nhds ht)] with i hi hpi hli
    rw [← coeff_first (hd i) hi]
    exact lt_of_lt_of_le hli (coeff_sandwich (hd i) hi hpi hμ).1
  · intro x hx
    have hz : Tendsto (fun μ => G*rexp μ) (𝓝[>] 0) (𝓝 G) := by
      simpa using! tendsto_nhdsWithin_of_tendsto_nhds
        ((Real.continuous_exp.tendsto 0).const_mul G)
    obtain ⟨μ,hμ,ht⟩ := ((eventually_mem_set.mpr (Ioc_mem_nhdsGT zero_lt_one)).and
      (hz.eventually (gt_mem_nhds hx))).exists
    filter_upwards [hh', hp, ((ha μ hμ).mul_const (rexp μ)).eventually (gt_mem_nhds ht)]
      with i hi hpi hui
    rw [← coeff_first (hd i) hi]
    exact lt_of_le_of_lt (coeff_sandwich (hd i) hi hpi hμ).2 hui

/-- width slack. -/
def slack (t u : ℝ) := |t|+|u|

lemma slack_nn (t u) : 0 ≤ slack t u := add_nonneg (abs_nonneg _) (abs_nonneg _)

structure Compare (p : Fin (d+1) → ℝ) (h t u s C : ℝ) : Prop extends Lower p h where
  lower (μ) :
    d * excess t u s h (strike d μ) (-slack t u) - C * slack t u ≤ logZ p h μ - base d h μ
  upper (μ) :
    logZ p h μ - base d h μ ≤ d * excess t u s h (strike d μ) (slack t u) + C * slack t u

lemma mass_div (hd : 0 < d) (μ x : ℝ) :
    (d*x)/mass d μ = x/tail (strike d μ) :=
  mul_div_mul_left _ _ (by positivity)

variable {ι : Type} {l : Filter ι}

lemma compare_limit {d : ι → ℕ}
    (hd : ∀ i, 0 < d i) (p : ∀ i, ℝ → Fin (d i + 1) → ℝ)
    {t u : ι → ℝ} (ht : Tendsto t l (𝓝 0)) (hu : Tendsto u l (𝓝 0))
    {σ s C : ℝ}
    (hv : ∀ μ ∈ Ioc (0:ℝ) 1,
      Tendsto (fun i => (u i-t i)*scale (strike (d i) μ)) l (𝓝 σ))
    (hp : ∀ i h, 0 < h → Compare (p i h) h (t i) (u i) s C) :
    Tendsto (fun z : ι × ℝ =>
      p z.1 z.2 (first (d z.1)) - z.2 * Real.log (d z.1))
      (l.curry atTop) (𝓝 (gaussianCall σ s)) := by
  have hh : Tendsto Prod.snd (l.curry (atTop : Filter ℝ)) atTop :=
    tendsto_snd.mono_left curry_le_prod
  have hh' := hh.eventually (eventually_gt_atTop 0)
  refine extract (d := fun z : ι × ℝ => d z.1) (fun z => hd z.1) hh (fun z => p z.1 z.2)
    (hh'.mono fun z hz => (hp _ _ hz).toLower) ?_
  intro μ hμ
  have hs : Tendsto (fun i => slack (t i) (u i)) l (𝓝 0) := by
    simpa [slack] using! ht.abs.add hu.abs
  have he : Tendsto (fun z : ι × ℝ => C*slack (t z.1) (u z.1)/mass (d z.1) μ)
      (l.curry atTop) (𝓝 0) := by
    refine Tendsto.comp (g := fun i => C*slack (t i) (u i)/mass (d i) μ) ?_
      (tendsto_fst.mono_left curry_le_prod)
    simp only [div_eq_mul_inv]
    have h0 := hs.const_mul C
    rw [mul_zero] at h0
    apply h0.zero_mul_isBoundedUnder_le
    refine ⟨(μ/2)⁻¹, eventually_map.mpr (Eventually.of_forall fun i => ?_)⟩
    rw [Function.comp_apply, Real.norm_of_nonneg (inv_nonneg.mpr (mass_pos (hd i) μ).le)]
    exact inv_anti₀ (half_pos hμ.1) (mass_lower (hd i) hμ)
  have ha : ∀ᶠ i in l, 0 ≤ strike (d i) μ :=
    Eventually.of_forall fun i => strike_nonneg (hd i) hμ
  have hl := (excess_limit s ha ht hu
    (b := fun i => -slack (t i) (u i)) (by simpa using! hs.neg) (hv μ hμ)).sub he
  have hu' := (excess_limit s ha ht hu hs (hv μ hμ)).add he
  rw [sub_zero] at hl
  rw [add_zero] at hu'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu' ?_ ?_
  · filter_upwards [hh'] with z hz
    rw [gap, ← mass_div (hd z.1), ← sub_div]
    exact div_le_div_of_nonneg_right ((hp _ _ hz).lower μ) (mass_pos (hd _) _).le
  · filter_upwards [hh'] with z hz
    rw [gap, ← mass_div (hd z.1), ← add_div]
    exact div_le_div_of_nonneg_right ((hp _ _ hz).upper μ) (mass_pos (hd _) _).le

def SectorBounds (C : ℝ) : Prop :=
  ∀ {v : Profile}, v.Tight → Conic v →
  ∀ (X : Type) [Fintype X] [Nonempty X] (side : Side) (h t u s : ℝ),
  ∃ p : Fin (Fintype.card X + 1) → ℝ,
    0 < h → Compare p h t u s C ∧
    p (first _) = switchCost v X side h t u s

lemma switchLimit_of_sectorBounds {C} (hc : SectorBounds C) : SwitchLimit := by
  intro ι l v hv hv' X _ _ side r t u c T U s hr hr0 hvol ht hu
  choose p hp using fun i h => hc (hv i) (hv' i) (X i) side h (r i*t i) (r i*u i) s
  let d := fun i => Fintype.card (X i)
  have hd : ∀ i, 0 < d i := fun i => Fintype.card_pos
  have hσ (μ) (_ : μ ∈ Ioc (0:ℝ) 1) : Tendsto
      (fun i => (r i*u i-r i*t i)*scale (strike (d i) μ)) l
      (𝓝 ((U-T)*√c)) := by
    have hs : Tendsto (fun i => (r i)^2 * (strike (d i) μ + 1)) l (𝓝 c) := by
      simp_rw [strike, mul_add, mul_sub]
      simpa using! (hvol.sub ((hr0.pow 2).mul_const (Real.log μ))).add ((hr0.pow 2).mul_const 1)
    refine ((hu.sub ht).mul hs.sqrt).congr' ?_
    filter_upwards [hr] with i hi
    rw [sqrt_mul (sq_nonneg _), sqrt_sq hi.le, scale]
    ring
  refine (compare_limit hd p (t := fun i => r i * t i) (u := fun i => r i * u i)
    (by simpa using! hr0.mul ht) (by simpa using! hr0.mul hu) hσ
    (fun i h hh => (hp i h hh).1)).congr' ?_
  have hh : Tendsto Prod.snd (l.curry (atTop : Filter ℝ)) atTop :=
    tendsto_snd.mono_left curry_le_prod
  filter_upwards [hh.eventually (eventually_gt_atTop 0)] with z hz
  exact congrArg (· - z.2 * Real.log (d z.1)) (hp _ _ hz).2

end Partition

end OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost.Midpoint
section

/-!
# Cost of inserting a matrix unit near the midpoint

Doubling a block of exterior tensors bounds its cost in terms of the three-site logistic
integral. This gives `MidpointBound` for a four-dimensional wire, with a quadratic bound in
the transverse displacement.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost

open Tensor Tensor.Flat PeriodRelations.Score Presentation
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped Classical RealInnerProductSpace

abbrev Ports (n : ℕ) := Col n × Col n × Col n

def stage (n : ℕ) (x y z : Plane) : Layout Plane (Ports n) :=
  (Layout.atom z _).prod ((Layout.atom x _).prod (Layout.atom y _))

def wedgeTensor (n : ℕ) (P : Ports n) : ℂ :=
  if Merge P.2.1 P.2.2 P.1 then sign (cross P.2.1 P.2.2) else 0

variable {n m : ℕ}

def bill (a b : ℝ) (P : Ports n) : ℝ :=
  a * hammingWeight P.2.1 + b * hammingWeight P.2.2

lemma bill_score (x y z : Plane) (a b : ℝ) (n) :
    IsScore (stage n x y z) (bill a b) := by
  unfold bill
  apply IsScore.add
  · exact .of_at (a := x) (fun _ _ h => by rw [h.2.1 rfl])
  · exact .of_at (a := y) (fun _ _ h => by rw [h.2.2 rfl])

lemma wedgeTensor_iff (P : Ports n) : wedgeTensor n P ≠ 0 ↔ Merge P.2.1 P.2.2 P.1 := by simp [wedgeTensor]

lemma merge_zero (x : Col n) : Merge x 0 x := fun i => by simp

lemma wedgeTensor_nonzero (n) : wedgeTensor n ≠ 0 :=
  Function.ne_iff.mpr ⟨(0,0,0),(wedgeTensor_iff _).mpr (merge_zero _)⟩

def wedgeCost (v : Profile) (x y z : Plane) (a b : ℝ) (n : ℕ) :=
  fee v (stage n x y z) (wedgeTensor n) (bill a b)

lemma invert_col (x : Col n) : 1 + (1+x) = x := by ext; simp [← add_assoc, bit_double]

def sheetEquiv (n) : Ports n ≃ Sheet (Fin 3) n where
  toFun P := ![P.2.1,P.2.2,1+P.1]
  invFun X := (1+X 2,X 0,X 1)
  left_inv _ := by simp [invert_col]
  right_inv X := by funext i; fin_cases i <;> simp [invert_col]

lemma sheetEquiv_active (P : Ports n) :
    Active Finset.univ (sheetEquiv n P) ↔ Merge P.2.1 P.2.2 P.1 := by
  unfold Active Merge
  refine forall_congr' (fun i => ?_)
  have h (x : Row (Fin 3)) : Single Finset.univ x ↔ hammingWeight x = 1 :=
    ⟨Single.hammingWeight_eq,fun h => single_mk h (by simp)⟩
  simp [h,hammingWeight,Fin.sum_univ_succ,row,sheetEquiv]
  rcases cases_bit (P.1 i) with e|e <;> simp [e,bit_double,← add_assoc]

lemma sheetEquiv_twist (P : Ports n) :
    twist n (wave Finset.univ) (sheetEquiv n P) =
      wedgeTensor n P * sign (cross P.1 (1+P.1)) := by
  by_cases h : Merge P.2.1 P.2.2 P.1
  · rw [((sheetEquiv_active P).mpr h).twist_eq, wedgeTensor, ite_eq_left h, ← sign_add]
    have hb : braid (sheetEquiv n P) =
        cross P.2.1 P.2.2 + (cross P.2.1 (1+P.1) + cross P.2.2 (1+P.1)) := by
      simp +decide [braid,upper,Finset.sum_filter, Fin.sum_univ_succ, sheetEquiv,add_assoc]
    rw [hb, ← cross_add_left, h.add]
  · rw [wedgeTensor, ite_eq_right h,zero_mul]
    exact not_ne_iff.mp (mt (by simp [twist_wave_iff,sheetEquiv_active]) h)

lemma wedgeCost_eq (v : Profile) (x y z : Plane) (a b : ℝ) (n) :
    wedgeCost v x y z a b n = sheetFee v ![(x,a),(y,b),(z,0)] Finset.univ n := by
  have hp : (stage n x y z).Pure (fun P => sign (cross P.1 (1+P.1))) :=
    Layout.At.pure (s := z) (fun _ _ h => by rw [h.1 rfl])
  refine (fee_invol v _ (bill a b) hp (fun P => sign_sign _) (sheetEquiv_twist (n := n))).symm.trans ?_
  refine fee_equiv v (sheetEquiv n) ?_ (fun _ => rfl) ?_
  · intro _ P Q h i hi
    fin_cases i
    · exact h.2.1 hi
    · exact h.2.2 hi
    · exact congrArg (1 + ·) (h.1 hi)
  · simp [charges, bill, Fin.sum_univ_succ, sheetEquiv]

lemma wedgeTensor_limit {v : Profile} (ht : v.Tight) (hc : Conic v)
    (x y z : Plane) (a b : ℝ) :
    Tendsto (fun n => wedgeCost v x y z a b n / n) atTop
      (𝓝 (trio (x,a) (y,b) (z,0))) := by
  simp_rw [wedgeCost_eq]
  exact trio_limit ht hc ..

lemma hammingWeight_append (x : Col n) (y : Col m) :
    hammingWeight (Fin.append x y) = hammingWeight x + hammingWeight y := by
  simp [hammingWeight, Fin.sum_univ_add]

lemma merge_append (x y z : Col n) (x' y' z' : Col m) :
    Merge (Fin.append x x') (Fin.append y y') (Fin.append z z') ↔
      Merge x y z ∧ Merge x' y' z' := by
  constructor
  · exact fun h => ⟨fun i => by simpa using h (i.castAdd m),fun i => by simpa using h (i.natAdd n)⟩
  · rintro ⟨h,h'⟩ i
    induction i using Fin.addCases with
    | left i => simpa using h i
    | right i => simpa using h' i

lemma cross_append (x y : Col n) (x' y' : Col m) :
    cross (Fin.append x x') (Fin.append y y') =
      cross x y + parity y * parity x' + cross x' y' := by
  have h (i j : Fin n) : i.castAdd m < j.castAdd m ↔ i < j := Iff.rfl
  have h' (i : Fin n) (j : Fin m) : i.castAdd m < j.natAdd n := by
    change i.val < n + j.val; omega
  rw [mul_comm (parity y)]
  simp [cross,upper, Finset.sum_filter, Fin.sum_univ_add, Finset.sum_add_distrib,
    parity, h,h', fun i j => not_lt.mpr (h' i j).le]
  simp only [← Finset.sum_mul,← Finset.mul_sum,add_assoc]

def join (n m) : Ports n × Ports m ≃ Ports (n+m) :=
  let c := Fin.appendEquiv (α := Bit) n m
  (Equiv.prodProdProdComm ..).trans (c.prodCongr
    ((Equiv.prodProdProdComm ..).trans (c.prodCongr c)))

lemma join_wedgeTensor (P : Ports n) (Q : Ports m) :
    wedgeTensor (n+m) (join n m (P,Q)) =
      wedgeTensor n P * wedgeTensor m Q * sign (parity P.2.2 * parity Q.2.1) := by
  change wedgeTensor _ (Fin.append _ _,Fin.append _ _,Fin.append _ _) = _
  simp [wedgeTensor,merge_append,cross_append,sign_add]
  split_ifs <;> grind

lemma join_bill (a b : ℝ) (P : Ports n) (Q : Ports m) :
    bill a b (join n m (P,Q)) = bill a b P + bill a b Q := by
  change bill _ _ (Fin.append _ _,Fin.append _ _,Fin.append _ _) = _
  simp [bill,hammingWeight_append]; ring

lemma join_local (x y z : Plane) :
    ((stage n x y z).prod (stage m x y z)).Local (stage (n+m) x y z) (join n m) :=
  fun _ _ _ h => ⟨fun e => congrArg₂ Fin.append (h.1.1 e) (h.2.1 e),
    fun e => congrArg₂ Fin.append (h.1.2.1 e) (h.2.2.1 e), fun e => congrArg₂ Fin.append (h.1.2.2 e) (h.2.2.2 e)⟩

lemma wire_support (x y : Plane) (Y : Type) :
    (Layout.wire x y Y).supp ⊆ ({x,y} : Finset Plane) :=
  ((Layout.atom x Y).supp_prod _).trans (union_subset
    ((Layout.supp_atom ..).trans (singleton_subset_iff.mpr (by simp)))
    ((Layout.supp_atom ..).trans (singleton_subset_iff.mpr (by simp))))

lemma pay_bit {X : Type} [Fintype X] [Nonempty X] {L : Layout Plane X}
    {T U : X → ℂ} {s : X → ℝ} (hs : IsScore L s) {v : Profile} (ht : v.Tight)
    {x y : Plane} {f : X → Bit × Bit} (hf : L.Local (Layout.wire x y Bit) f)
    (hne : T ≠ 0) (e : ∀ i, T i = U i * sign ((f i).1 * (f i).2)) :
    fee v L T s ≤ fee v L U s + dist x y * log 4 := by
  let m : Bit × Bit → ℂ := fun b => sign (b.1 * b.2)
  have hun : U ≠ 0 := fun h => hne (funext fun i => (e i).trans (by simp [h]))
  have hm : m ≠ 0 := Function.ne_iff.mpr ⟨0,sign_ne_zero _⟩
  have hz := IsScore.zero (Layout.wire x y Bit)
  have hu := fee_upper v hz (wire_support ..) hm (b := 0) (fun _ _ => le_rfl)
  norm_num [Bit,ht x y] at hu
  refine le_trans ?_ (add_le_add le_rfl hu)
  rw [← fee_mul v hs hz hun hm]
  exact fee_of_rate_le hne (rate_pull _ (hs.prod hz) (L.local_id.prod hf) e (by simp))

lemma wedgeCost_add {v : Profile} (ht : v.Tight)
    (x y z : Plane) (a b : ℝ) (n m : ℕ) :
    |wedgeCost v x y z a b (n+m) - (wedgeCost v x y z a b n + wedgeCost v x y z a b m)|
      ≤ dist x y * log 4 := by
  let L := (stage n x y z).prod (stage m x y z)
  let T := (wedgeTensor _) ∘ join n m
  let U := tmul (wedgeTensor n) (wedgeTensor m)
  have hu : U ≠ 0 := Function.ne_iff.mpr ⟨0,mul_ne_zero
    ((wedgeTensor_iff _).mpr (merge_zero _)) ((wedgeTensor_iff _).mpr (merge_zero _))⟩
  have hn : T ≠ 0 := by
    intro e
    exact wedgeTensor_nonzero (n+m) (funext ((join n m).surjective.forall.mpr (fun i => congrFun e i)))
  have hs := (bill_score x y z a b n).prod (bill_score x y z a b m)
  let f (i : Ports n × Ports m) := (parity i.1.2.2,parity i.2.2.1)
  have hf : L.Local (Layout.wire y x Bit) f :=
    fun _ _ _ h => ⟨fun e => congrArg parity (h.1.2.2 e),fun e => congrArg parity (h.2.2.1 e)⟩
  have e (i) : T i = U i * sign ((f i).1 * (f i).2) := join_wedgeTensor ..
  have eq : fee v L T (fun i => bill a b i.1 + bill a b i.2) = wedgeCost v x y z a b (n+m) :=
    fee_equiv v (join n m) (join_local x y z) (fun _ => rfl) (fun i => (join_bill ..).symm)
  rw [← eq,dist_comm, wedgeCost,wedgeCost, ← fee_mul v (bill_score ..) (bill_score ..)
    (wedgeTensor_nonzero n) (wedgeTensor_nonzero m), abs_sub_le_iff]
  exact ⟨sub_le_iff_le_add'.mpr (pay_bit hs ht hf hn e),
    sub_le_iff_le_add'.mpr (pay_bit (U := T) hs ht hf hu fun i => by rw [e,mul_assoc,sign_sign,mul_one])⟩

lemma bounded_defect_limit {g : ℕ → ℝ} {d r : ℝ}
    (h : ∀ n m, |g (n+m) - (g n + g m)| ≤ d)
    (hr : Tendsto (fun n => g n / n) atTop (𝓝 r)) (hn : 0 < n) :
    |g n - n*r| ≤ d := by
  have hh (k : ℕ) (hk : 0 < k) : |k*g n - g (n*k)| ≤ k*d := by
    induction k, hk using Nat.le_induction with
    | base =>
      simpa using (abs_nonneg _).trans (h n n)
    | succ k _ ih =>
      push_cast
      rw [Nat.mul_succ]
      have h' := abs_le.mp (h (n*k) n)
      rw [abs_le] at *
      constructor <;> linarith
  have ht : Tendsto (fun k => n*k) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_left k hn) tendsto_id
  apply le_of_tendsto (tendsto_const_nhds.sub ((hr.comp ht).const_mul _)).abs
  filter_upwards [eventually_gt_atTop 0] with k hk
  rw [← mul_le_mul_iff_right₀ (show 0 < (k : ℝ) by positivity)]
  nth_rw 1 [← abs_of_pos (show 0 < (k : ℝ) by positivity)]
  rw [← abs_mul]
  refine le_trans ?_ (hh k hk)
  exact le_of_eq (congrArg _ (by dsimp; push_cast; field_simp))

lemma wedgeTensor_error {v : Profile} (ht : v.Tight) (hc : Conic v)
    (x y z : Plane) (a b : ℝ) (hn : 0 < n) :
    |wedgeCost v x y z a b n - n * trio (x,a) (y,b) (z,0)| ≤ dist x y * log 4 :=
  bounded_defect_limit (wedgeCost_add ht x y z a b) (wedgeTensor_limit ht hc ..) hn

/-! ## Ququart tap -/

namespace Double

abbrev Q := Bit × Bit

lemma ququart {X : Type} [Fintype X] (hx : Fintype.card X = 4) {i j : X} (h : i ≠ j) :
    ∃ e : X ≃ Q, e i = 0 ∧ e j = 1 := by
  let e : X ≃ Q := Fintype.equivOfCardEq (by simp [hx,Q,Bit])
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair (fun b => cond b (e j) (e i))
    (fun b => cond b 1 0) (by rintro (_|_) (_|_) <;> simp [h,Ne.symm h]) (by decide)
  exact ⟨e.trans σ,hσ false,hσ true⟩

lemma reindex {X : Type} [Fintype X] (hx : Fintype.card X = 4) {i j : X} (hij : i ≠ j)
    (v : Profile) (d : Side) (h t u p : ℝ) :
    fee v (tapLayout X d h t u) (tap i j) (tapScore p) =
      fee v (tapLayout Q d h t u) (tap 0 1) (tapScore p) := by
  have : Nonempty X := ⟨i⟩
  obtain ⟨e,ei,ej⟩ := ququart hx hij
  rw [← ei, ← ej]
  exact fee_equiv v (e.prodCongr (e.prodCongr (.refl _)))
    (fun _ _ _ h => ⟨fun a => congrArg e (h.1 a), fun a => congrArg e (h.2.1 a), h.2.2⟩)
    (by simp [tap]) (fun _ => rfl)

abbrev Frame := Q × Q × Bool
abbrev Seq (n) := Fin n → Frame

def bit (b : Bool) : Bit := cond b 1 0

def Pass (x : Frame) : Prop :=
  (x.2.1.1).val + (bit x.2.2).val = x.1.1.val ∧
  (x.2.1.2).val + (bit x.2.2).val = x.1.2.val

lemma tap_pass (x : Frame) : tap 0 1 x = if Pass x then 1 else 0 := by
  have h : Pass x ↔ if x.2.2 then x.2.1 = 0 ∧ x.1 = 1 else x.1 = x.2.1 := by
    unfold Pass; revert x; decide
  simp only [tap,h]
  split_ifs <;> grind

def tapBits (S : Seq n) : Col n := fun i => bit (S i).2.2

def port (p : Q → Bit) (S : Seq n) : Ports n :=
  (fun i => p (S i).1, fun i => p (S i).2.1, tapBits S)

def crossSign (x y : Col n) := sign (cross (x+y) x)

lemma crossSign_sign (x y b : Col n) :
    sign (cross x b) * sign (cross y b) * (crossSign x y * crossSign (x+b) (y+b)) = 1 := by
  have e : x+b+(y+b) = x+y := by
    rw [add_add_add_comm]
    simp [show b+b=0 from funext (fun _ => bit_double _)]
  unfold crossSign
  rw [e,cross_add_right, ← sign_add, ← cross_add_left, sign_add (cross (x+y) x),
    ← mul_assoc (sign (cross (x+y) x)), sign_sign, one_mul, sign_sign]

def correction (S : Seq n) :=
  crossSign (port Prod.fst S).2.1 (port Prod.snd S).2.1 *
    crossSign (port Prod.fst S).1 (port Prod.snd S).1

lemma realize (S : Seq n) :
    tpow (tap 0 1) n S =
      wedgeTensor n (port Prod.fst S) * wedgeTensor n (port Prod.snd S) * correction S := by
  change ∏ i, tap 0 1 (S i) = _
  simp_rw [tap_pass]
  let x := port Prod.fst S
  let y := port Prod.snd S
  have e : (∀ i, Pass (S i)) ↔ Merge x.2.1 x.2.2 x.1 ∧ Merge y.2.1 y.2.2 y.1 := forall_and
  by_cases h : ∀ i, Pass (S i)
  · obtain ⟨hx,hy⟩ := e.mp h
    simp only [h, ↓reduceIte, Finset.prod_const_one]
    rw [wedgeTensor,wedgeTensor,ite_eq_left hx, ite_eq_left hy]
    change 1 = _ * _ * (_ * crossSign x.1 y.1)
    rw [← hx.add, ← hy.add]
    exact (crossSign_sign _ _ (tapBits S)).symm
  · obtain ⟨i,hi⟩ := not_forall.mp h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)]
    symm; by_contra hn
    rw [← Ne.eq_def, mul_ne_zero_iff, mul_ne_zero_iff, wedgeTensor_iff,wedgeTensor_iff] at hn
    exact h (e.mpr hn.1)

variable (d : Side) (h t u : ℝ)

lemma port_local (p : Q → Bit) :
    ((tapLayout Q d h t u).pow n).Local (stage n (wall t) (loc (d.sign*h/2) u) (loc (d.sign*h) t)) (port p) :=
  fun _ _ _ hs => ⟨fun e => funext (fun i => congrArg p ((hs i).1 e)),
    fun e => funext (fun i => congrArg p ((hs i).2.1 e)),
    fun e => funext (fun i => congrArg bit ((hs i).2.2 e))⟩

lemma correction_pure :
    ((tapLayout Q d h t u).pow n).Pure correction := by
  have hx := port_local (n := n) d h t u Prod.fst
  have hy := port_local (n := n) d h t u Prod.snd
  exact Layout.Pure.mul
    (Layout.At.pure (s := (wall t)) (fun _ _ hs => congrArg₂ crossSign
      ((hx _ hs).2.1 rfl) ((hy _ hs).2.1 rfl)))
    (Layout.At.pure (s := (loc (d.sign*h) t)) (fun _ _ hs => congrArg₂ crossSign
      ((hx _ hs).1 rfl) ((hy _ hs).1 rfl)))

lemma bills (p : ℝ) (S : Seq n) :
    total (tapScore (p+p)) n S =
      bill 0 (-p) (port Prod.fst S) + bill 0 (-p) (port Prod.snd S) := by
  simp only [total,tapScore,bill,port,zero_mul,zero_add,hammingWeight]
  rw [← add_mul,Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  cases e : (S i).2.2
  · simp [tapBits,bit,e]
  · simp only [tapBits,bit,e,Bool.cond_true,val_one]; simp

lemma bound {v : Profile} (ht : v.Tight) (hc : Conic v) (p : ℝ) :
    fee v (tapLayout Q d h t u) (tap 0 1) (tapScore (p+p)) ≤
      2 * trio ((wall t),0) ((loc (d.sign*h/2) u),-p) ((loc (d.sign*h) t),0) := by
  apply ge_of_tendsto ((wedgeTensor_limit ht hc (wall t) (loc (d.sign*h/2) u) (loc (d.sign*h) t) 0 (-p)).const_mul _)
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [← mul_div_assoc, le_div_iff₀' (by positivity), ← fee_pow]
  have hs := bill_score (wall t) (loc (d.sign*h/2) u) (loc (d.sign*h) t) 0 (-p) n
  rw [two_mul, wedgeCost, ← fee_mul v hs hs (wedgeTensor_nonzero _) (wedgeTensor_nonzero _)]
  refine fee_of_rate_le ?_ (rate_pull_mul v (hs.prod hs)
    ((port_local d h t u Prod.fst).prod (port_local d h t u Prod.snd))
    (correction_pure d h t u) realize (fun S _ => (bills p S).le))
  exact Function.ne_iff.mpr ⟨fun _ => (0,0,false), by simp [tap]⟩

end Double

open Logistic

theorem MidpointBound.of_estimates : MidpointBound := by
  let C := max 4 (32*volumeCost)
  have hc4 : 4 ≤ C := le_max_left ..
  have hC : 0 < C := lt_of_lt_of_le (by norm_num) hc4
  refine ⟨C, hC, ?_⟩
  intro v ht hc X _ hx i j hij d h t u a hh ha
  rw [Double.reindex hx hij, show a*|t-u| = a/2*|t-u| + a/2*|t-u| by ring]
  refine (Double.bound d h t u ht hc _).trans
    ((mul_le_mul_of_nonneg_left (trio_tap d h t u (a/2) hh) (by norm_num)).trans ?_)
  calc
    _ = h*log 4 + 32*volumeCost * (t-u)^2 / h * exp (-a/4) := by
      rw [show (4:ℝ) = 2^2 by norm_num, log_pow]
      ring_nf
    _ ≤ _ := by
      rw [neg_div,neg_div]
      have hCV : 32*volumeCost ≤ C := le_max_right ..
      gcongr

end OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost.Occupation
section

/-!
# Occupation sectors of the exterior tensor

Labeling each sector by its occupation number bounds the logarithm of the sum of its weighted
contributions. These bounds yield `SwitchLimit` by isolating the sector with one excitation.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost

open Tensor Tensor.Flat PeriodRelations.Score Presentation
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped Classical RealInnerProductSpace

open Logistic Partition

namespace Occupation

abbrev Levels (d : ℕ) := Fin (d+1)

variable {d : ℕ}

def soft (r : ℝ) (f : Levels d → ℝ) := r * log (∑ k, exp (f k / r))

lemma soft_le {r t : ℝ} (hr : 0 < r) (f : Levels d → ℝ) :
    soft r f ≤ t ↔ ∑ k, exp ((f k - t)/r) ≤ 1 := by
  simp_rw [sub_div,exp_sub,← Finset.sum_div]
  rw [div_le_iff₀ (exp_pos _), one_mul, ← log_le_iff_le_exp (by positivity),
    le_div_iff₀' hr]
  rfl

lemma soft_mono {r R : ℝ} (hr : 0 < r) (hR : r ≤ R) (f : Levels d → ℝ) :
    soft r f ≤ soft R f := by
  have h := (soft_le (hr.trans_le hR) f).mp le_rfl
  rw [soft_le hr]
  refine le_trans (Finset.sum_le_sum fun k hk => exp_le_exp.mpr ?_) h
  have ht := (Finset.single_le_sum (fun _ _ => (exp_pos _).le) hk).trans h
  rw [exp_le_one_iff, div_le_iff₀ (hr.trans_le hR),zero_mul] at ht
  rw [div_le_div_iff₀ hr (hr.trans_le hR)]
  exact mul_le_mul_of_nonpos_left hR ht

lemma series_one (d : ℕ) : ∑ k : Levels d, exp (-(k.val:ℝ)-1) ≤ 1 := by
  set x := exp (-1)
  have hx : 0 < x := exp_pos _
  have h2 : x ≤ 1/2 := by
    rw [show x = (exp 1)⁻¹ from exp_neg 1, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp 1])
  have e (k : ℕ) : exp (-(k:ℝ)-1) = x^k * x := by
    rw [show -(k:ℝ)-1 = k*(-1)+(-1) by ring, exp_add, exp_nat_mul]
  simp_rw [e,← Finset.sum_mul]
  rw [Fin.sum_univ_eq_sum_range, geom_sum_eq (by linarith : x ≠ 1), div_mul_eq_mul_div,
    div_le_iff_of_neg (by linarith)]
  linarith [mul_nonneg (pow_nonneg hx.le (d+1)) hx.le]

lemma soft_discount {r R δ : ℝ} (hr : 0 < r) (hR : r ≤ R) (hδ : R-r ≤ δ)
    (f : Levels d → ℝ) :
    soft R (fun k => f k - δ * k.val) ≤ soft r f + δ := by
  have hpos := hr.trans_le hR
  let a := r/R
  let b := (R-r)/R
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 0 ≤ b := div_nonneg (by linarith) hpos.le
  have e : a + b = 1 := by unfold a b; field_simp; ring
  have hh := (soft_le hr f).mp le_rfl
  have ht := add_le_add (mul_le_mul_of_nonneg_left hh ha)
    (mul_le_mul_of_nonneg_left (series_one d) hb)
  rw [mul_one,mul_one,e, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib] at ht
  rw [soft_le hpos]
  refine le_trans (Finset.sum_le_sum fun k _ => le_trans ?_
    (convexOn_exp.2 (mem_univ _) (mem_univ _) ha hb e)) ht
  rw [exp_le_exp, smul_eq_mul,smul_eq_mul]
  dsimp [a,b]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hδ (show (0:ℝ) ≤ k.val by positivity)]

lemma wire_nonzero (Y : Type) [Nonempty Y] : wire Y ℂ ≠ 0 := by
  obtain ⟨y⟩ := ‹Nonempty Y›
  exact Function.ne_iff.mpr ⟨(y,y),by simp [wire]⟩

lemma wire_plain {v : Profile} (hv : v.Tight) (x y : Plane)
    (Y : Type) [Fintype Y] [Nonempty Y] :
    fee v (Layout.wire x y Y) (wire Y ℂ) 0 = dist x y * log (Fintype.card Y) := by
  rw [fee_plain, v.wire_eq, hv, log_rpow (by norm_num),
    bits, Nat.card_eq_fintype_card, logb, mul_assoc,
    div_mul_cancel₀ _ (log_pos (by norm_num : (1:ℝ)<2)).ne']

def toll (x y : Plane) (i : Levels d × Levels d) := -(dist x y * i.1.val)

lemma toll_score (x y : Plane) : IsScore (Layout.wire x y (Levels d)) (toll x y) :=
  .of_at (a := x) (fun _ _ h => by unfold toll; rw [h.1 rfl])

lemma toll_fee {v : Profile} (hv : v.Tight) (x y : Plane) (d) :
    fee v (Layout.wire x y (Levels d)) (wire _ ℂ) (toll x y) ≤ dist x y := by
  rcases dist_nonneg (x := x) (y := y) |>.eq_or_lt with he|hp
  · rw [show (@toll d x y) = 0 by ext; simp [toll,← he]]
    rw [wire_plain hv, ← he, zero_mul]
  rw [fee_diag v (toll_score x y) (wire_support ..) (by rwa [hv]) (fun i => (i,i))
    (fun _ _ => congrArg Prod.fst) ?_ ?_, hv]
  · apply (soft_le hp _).mpr
    have e (k : Levels d) : (toll x y (k,k)-dist x y)/dist x y = -(k.val:ℝ)-1 := by
      unfold toll; dsimp; field_simp
    simpa only [e] using (series_one d)
  · rintro ⟨i,j⟩; simp [wire]
  · intro a ha i j h
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl
    · exact h.1 rfl
    · exact h.2 rfl

/-! ### Slices -/

def level (x : Col d) : Levels d := ⟨hammingWeight x, Nat.lt_succ_iff.mpr (hammingWeight_le x)⟩

lemma level_merge (P : Ports d) (h : wedgeTensor d P ≠ 0) :
    level P.2.1 + level P.2.2 = level P.1 := by
  ext
  simp [Fin.val_add,level,((wedgeTensor_iff P).mp h).hammingWeight_add,hammingWeight_le]

def slice (k : Levels d) (P : Ports d) : ℂ :=
  if level P.1 = k then wedgeTensor d P else 0

lemma slice_iff (k : Levels d) (P) :
    slice k P ≠ 0 ↔ hammingWeight P.1 = k.val ∧ Merge P.2.1 P.2.2 P.1 := by
  simp [slice, ← wedgeTensor_iff,Fin.ext_iff,level]

abbrev sets (k : Levels d) := Finset.univ.powersetCard k.val (α := Fin d)

abbrev States (k : Levels d) := ↥(sets k)

lemma states_card (k : Levels d) : Fintype.card (States k) = d.choose k := by
  simp [States,sets]

lemma states_exist (k : Levels d) : Nonempty (States k) :=
  Fintype.card_pos_iff.mp (by rw [states_card]; exact Nat.choose_pos (by omega))

def encode {k : Levels d} (i : States k) : Col d :=
  fun a => if a ∈ i.val then 1 else 0

lemma encode_injective (k : Levels d) : Function.Injective (@encode d k) := by
  intro i j e
  ext a
  have h := congrFun e a
  simp only [encode] at h
  split_ifs at h <;> simp_all

@[simp] lemma encode_level {k : Levels d} (i : States k) : level (encode i) = k := by
  ext
  have h := (Finset.mem_powersetCard.mp i.property).2
  simp [level,hammingWeight,encode,apply_ite,h]

lemma merge_zero_iff (x z : Col d) : Merge x 0 z ↔ x = z :=
  ⟨fun h => by simpa using h.add, by rintro rfl; exact merge_zero x⟩

lemma slice_encode {k : Levels d} (i j : States k) :
    wire (States k) ℂ (i,j) = slice k (encode i,encode j,0) := by
  simp [wire,slice,wedgeTensor,merge_zero_iff,(encode_injective k).eq_iff,eq_comm]

lemma slice_nonzero (k : Levels d) : slice k ≠ 0 := by
  obtain ⟨i⟩ := states_exist k
  exact Function.ne_iff.mpr ⟨(encode i,encode i,0),by rw [← slice_encode]; simp [wire]⟩

def prices (v : Profile) (d) (x y z : Plane) (s : ℝ) (k : Levels d) :=
  fee v (stage d x y z) (slice k) (bill 0 (-s))

lemma prices_lower {v : Profile} (hv : v.Tight) (x y z : Plane) (s : ℝ) (k : Levels d) :
    dist z x * log (d.choose k) ≤ prices v d x y z s k := by
  have := states_exist k
  rw [← states_card k, ← wire_plain hv]
  refine fee_of_rate_le (wire_nonzero _) (rate_pull v (bill_score ..)
    (f := fun p => (encode p.1,encode p.2,0))
    (fun _ _ _ h => ⟨fun e => congrArg encode (h.1 e),
      fun e => congrArg encode (h.2 e), fun _ => rfl⟩)
    (fun _ => slice_encode ..) ?_)
  simp [bill]

lemma hammingWeight_zero_only (x : Col d) (h : hammingWeight x = 0) : x = 0 := by
  simpa [hammingWeight,Finset.sum_eq_zero_iff_of_nonneg,funext_iff] using h

lemma prices_zero (v : Profile) (d) (x y z : Plane) (s : ℝ) :
    prices v d x y z s 0 = 0 := by
  rw [prices, fee_spot v (bill_score ..) (slice_nonzero _) (0,0,0)]
  · simp [bill]
  · rintro ⟨z,x,y⟩ h
    obtain ⟨hz,hm⟩ := (slice_iff _ _).mp h
    have hxy := Nat.add_eq_zero_iff.mp (hm.hammingWeight_add.trans hz)
    exact Prod.ext (hammingWeight_zero_only _ hz) (Prod.ext (hammingWeight_zero_only _ hxy.1) (hammingWeight_zero_only _ hxy.2))

section switch

lemma merge_zero_iff' (y z : Col d) : Merge 0 y z ↔ y = z := by
  rw [← merge_zero_iff]
  exact ⟨Merge.flip,Merge.flip⟩

lemma slice_one (hd : 0 < d) (z x y : Col d) :
    slice (first d) (z,x,y) =
      if (∃ i, z = blade i) ∧ ((x = z ∧ y = 0) ∨ (x = 0 ∧ y = z))
      then 1 else 0 := by
  simp only [← hammingWeight_eq_one]
  by_cases h : hammingWeight z = 1
  · simp [slice,Fin.ext_iff,level,h,first_val hd,wedgeTensor]
    by_cases hx : x = 0
    · simp [hx,merge_zero_iff']
      grind
    by_cases hy : y = 0
    · simp [hy,hx,merge_zero_iff]
    have hn : ¬ Merge x y z := fun hm => by
      have := mt (hammingWeight_zero_only x) hx
      have := mt (hammingWeight_zero_only y) hy
      have := hm.hammingWeight_add
      omega
    simp [hn,hx,hy]
  · simp [h,slice,Fin.ext_iff,level,first_val hd]

lemma fee_inject {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {L : Layout Plane X} {M : Layout Plane Y}
    {T : X → ℂ} {U : Y → ℂ} {s : X → ℝ} {t : Y → ℝ} {f : X → Y}
    (v : Profile) (hs : IsScore L s) (ht : IsScore M t)
    (hf : L.Local M f) (hi : Function.Injective f)
    (he : ∀ x, T x = U (f x)) (hr : ∀ y, U y ≠ 0 → y ∈ range f)
    (hq : ∀ x, s x = t (f x)) :
    fee v M U t = fee v L T s := by
  apply congrArg log
  refine le_antisymm (rate_push v hf hs ?_ (fun x _ => (hq x).ge))
    (rate_pull v ht hf he (fun x _ => (hq x).le))
  intro y
  by_cases hy : y ∈ range f
  · obtain ⟨x,rfl⟩ := hy
    simp [hi.eq_iff,he]
  · have hn (x) : f x ≠ y := fun e => hy ⟨x,e⟩
    simpa [hn] using (not_ne_iff.mp (mt (hr y) hy))

variable {X : Type}

def fill (e : X ≃ Fin d) : Option X → Col d
  | some i => blade (e i)
  | none => 0

lemma blade_nz (i : Fin d) : blade i ≠ 0 := fun he => by simpa using congrFun he i

lemma fill_injective (e : X ≃ Fin d) : Function.Injective (fill e) := by
  rintro (_|_) (_|_) <;> simp [fill,blade_injective.eq_iff,blade_nz,Ne.symm (blade_nz _)]

lemma prices_one (hd : 0 < d) (v : Profile) [Fintype X] [Nonempty X]
    (e : X ≃ Fin d) (side : Side) (h t u s : ℝ) :
    prices v d (wall t) (wall u) (side.hub h) s (first d) = switchCost v X side h t u s := by
  let f (w : X × Option X × Option X) : Ports d :=
    (blade (e w.1), fill e w.2.1, fill e w.2.2)
  refine fee_inject v (isScore_switchTensor ..) (bill_score ..) (f := f) ?_ ?_ ?_ ?_ ?_
  · exact fun _ _ _ h => ⟨fun a => congrArg (fun i => blade (e i)) (h.1 a),
      fun a => congrArg (fill e) (h.2.1 a), fun a => congrArg (fill e) (h.2.2 a)⟩
  · rintro ⟨i,p,q⟩ ⟨j,p',q'⟩
    simp [f, blade_injective.eq_iff,(fill_injective e).eq_iff]
  · rintro ⟨i,p,q⟩
    have h0 (p) : fill e p = 0 ↔ p = none :=
      ⟨fun h => fill_injective e h, by rintro rfl; rfl⟩
    have hi (p) : fill e p = blade (e i) ↔ p = some i :=
      ⟨fun h => fill_injective e h, by rintro rfl; rfl⟩
    simp [f,slice_one hd,switchTensor,hi,h0]
  · rintro ⟨z,x,y⟩ h
    rw [slice_one hd] at h
    replace h := of_not_not (fun hn => h (ite_eq_right hn))
    obtain ⟨⟨i,rfl⟩,h⟩ := h
    obtain ⟨i,rfl⟩ := e.surjective i
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨(i,some i,none),rfl⟩
    · exact ⟨(i,none,some i),rfl⟩
  · rintro ⟨i,p,_|_⟩ <;> simp [bill,f,switchScore,fill]

end switch

/-! ### Paying for slices -/

def plus (p : Levels d → ℝ) (b : ℝ) : Levels d → ℝ :=
  fun k => p k + b*k.val

lemma slice_fee (v : Profile) (x y z : Plane) (s b : ℝ) (k : Levels d) :
    fee v (stage d x y z) (slice k) (bill b (-s+b)) =
      plus (prices v d x y z s) b k := by
  rw [plus, prices, ← fee_shift _ _ (slice_nonzero k)]
  refine fee_congr _ (bill_score ..) ((bill_score ..).add (.const _ _)) (fun P h => ?_)
  obtain ⟨hw,hm⟩ := (slice_iff _ _).mp h
  rw [← hw, ← hm.hammingWeight_add,Nat.cast_add,bill,bill]
  ring

lemma stage_support (x y z : Plane) (d) :
    (stage d x y z).supp ⊆ ({z,x,y} : Finset Plane) :=
  (Layout.supp_prod _ _).trans (union_subset
    ((Layout.supp_atom ..).trans (singleton_subset_iff.mpr (by simp)))
    ((wire_support x y _).trans (by simp)))

lemma wedgeCost_le (v : Profile) (x y z : Plane) (s b : ℝ) (d)
    (hw : 0 < v.overhead {z,x,y}) :
    wedgeCost v x y z b (-s+b) d ≤
      soft (v.overhead {z,x,y}) (plus (prices v d x y z s) b) := by
  have e : ∑ k : Levels d, slice k = wedgeTensor d := by ext; simp [slice]
  rw [wedgeCost, ← e]
  exact fee_sum_sharp (bill_score ..) (stage_support ..) hw (by rw [e]; exact wedgeTensor_nonzero _)
    (fun k _ => (slice_fee ..).le)

abbrev Tags (d) := Levels d × Levels d

def tagTensor (k : Levels d) (c : Tags d) : ℂ := if c = (k,k) then 1 else 0

lemma tagTensor_nonzero (k : Levels d) : tagTensor k ≠ 0 :=
  Function.ne_iff.mpr ⟨(k,k),by simp [tagTensor]⟩

def marked (k : Levels d) := tmul (slice k) (tagTensor k)

lemma product_nonzero {X Y : Type} {t : X → ℂ} {u : Y → ℂ} (ht : t ≠ 0) (hu : u ≠ 0) :
    tmul t u ≠ 0 := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp ht
  obtain ⟨y,hy⟩ := Function.ne_iff.mp hu
  exact Function.ne_iff.mpr ⟨(x,y), mul_ne_zero hx hy⟩

def sectorLayout (x y z : Plane) (d) : Layout Plane (Ports d × Tags d) :=
  (stage d x y z).prod (Layout.wire x y (Levels d))

lemma sectorLayout_support (x y z : Plane) (d) :
    (sectorLayout x y z d).supp ⊆ ({z,x,y} : Finset Plane) :=
  (Layout.supp_prod ..).trans (union_subset (stage_support ..)
    ((wire_support ..).trans (by simp)))

lemma marked_labels (k : Levels d) {P} {c} (h : marked k (P,c) ≠ 0) :
    level P.1 = k ∧ c = (k,k) := by
  obtain ⟨hs,hp⟩ := mul_ne_zero_iff.mp h
  exact ⟨Fin.ext ((slice_iff _ _).mp hs).1, by simpa [tagTensor] using hp⟩

lemma marked_block (x y z : Plane) (d) :
    Profile.Block {z,x,y} (sectorLayout x y z d) marked := by
  rintro a ha i j ⟨P,c⟩ ⟨Q,c'⟩ h hi hj
  obtain ⟨ei,rfl⟩ := marked_labels i hi
  obtain ⟨ej,rfl⟩ := marked_labels j hj
  simp only [Finset.mem_insert,Finset.mem_singleton] at ha
  rcases ha with rfl|rfl|rfl
  · rw [← ei, ← ej]
    exact congrArg level (h.1.1 rfl)
  · exact h.2.1 rfl
  · exact h.2.2 rfl

def sectorSum (d) := ∑ k : Levels d, marked k

lemma sectorSum_apply (P : Ports d) (c : Tags d) :
    sectorSum d (P,c) = wedgeTensor d P * tagTensor (level P.1) c := by
  simp [sectorSum, marked, slice]

lemma sectorSum_nonzero (d) : sectorSum d ≠ 0 := by
  obtain ⟨P,hP⟩ := Function.ne_iff.mp (wedgeTensor_nonzero d)
  exact Function.ne_iff.mpr ⟨(P,(level P.1,level P.1)),by simpa [sectorSum_apply,tagTensor]⟩

lemma sectorSum_fee (v : Profile) (x y z : Plane) (s b : ℝ) (d)
    (hw : 0 < v.overhead {z,x,y}) :
    fee v (sectorLayout x y z d) (sectorSum d) (fun w => bill b (-s+b) w.1 + 0) =
      soft (v.overhead {z,x,y}) (plus (prices v d x y z s) b) := by
  have hs := bill_score x y z b (-s+b) d
  have hz := IsScore.const (Layout.wire x y (Levels d)) 0
  have e (k : Levels d) :
      fee v (sectorLayout x y z d) (marked k) (fun w => bill b (-s+b) w.1 + 0) =
        plus (prices v d x y z s) b k := by
    rw [sectorLayout,marked,fee_mul v hs hz (slice_nonzero _) (tagTensor_nonzero _),
      fee_spot v hz (tagTensor_nonzero _) (k,k) (by simp [tagTensor]), add_zero,slice_fee]
  have he : IsScore (sectorLayout x y z d) (fun w => bill b (-s+b) w.1 + 0) := hs.prod hz
  rw [sectorSum, fee_direct he (sectorLayout_support ..) hw (marked_block x y z d)
    (fun k => product_nonzero (slice_nonzero k) (tagTensor_nonzero k))]
  simp only [e,soft]

/-- Each wire copies one sender weight; the receiver infers the total
from that plus its own weight. -/
def postX (P : Ports d) (c : Tags d) : Tags d :=
  (level P.2.1, c.2 - level P.2.2)

def postY (P : Ports d) (c : Tags d) : Tags d :=
  (level P.2.2, c.1 - level P.2.1)

lemma post_tagTensor (P : Ports d) (c : Tags d) (h : wedgeTensor d P ≠ 0) :
    tagTensor (level P.1) c =
      wire _ ℂ (postX P c) * wire _ ℂ (postY P c) := by
  have hx := level_merge P h
  have hy := (add_comm _ _).trans hx
  simp only [tagTensor,Prod.ext_iff,wire,postX,postY,eq_sub_iff_add_eq,hx,hy]
  split_ifs <;> grind

lemma soft_le_charge {v : Profile} (hv : v.Tight) (x y z : Plane) (s b δ : ℝ)
    (hδ : dist x y ≤ δ) (d) (hw : 0 < v.overhead {z,x,y}) :
    soft (v.overhead {z,x,y}) (plus (prices v d x y z s) b) ≤
      wedgeCost v x y z (b+δ) (-s+(b+δ)) d + 2*δ := by
  have hx := toll_score (d := d) x y
  have hy := toll_score (d := d) y x
  have hs := bill_score x y z (b+δ) (-s+(b+δ)) d
  rw [← sectorSum_fee v x y z s b d hw, two_mul, wedgeCost]
  refine le_trans ?_ (add_le_add le_rfl (add_le_add ((toll_fee hv x y d).trans hδ)
    ((toll_fee hv y x d).trans (by rwa [dist_comm]))))
  rw [← fee_mul v hx hy (wire_nonzero _) (wire_nonzero _),
    ← fee_mul v hs (hx.prod hy) (wedgeTensor_nonzero _) (product_nonzero (wire_nonzero _) (wire_nonzero _))]
  refine fee_of_rate_le (sectorSum_nonzero d) (rate_pull v (hs.prod (hx.prod hy))
    (f := fun w => (w.1,postX w.1 w.2,postY w.1 w.2)) ?_ ?_ ?_)
  · exact fun _ _ _ h => ⟨h.1, ⟨fun e => congrArg level (h.1.2.1 e),
      fun e => congrArg₂ (· - ·) (h.2.2 e) (congrArg level (h.1.2.2 e))⟩,
      fun e => congrArg level (h.1.2.2 e),
      fun e => congrArg₂ (· - ·) (h.2.1 e) (congrArg level (h.1.2.1 e))⟩
  · rintro ⟨P,c⟩
    by_cases h : wedgeTensor d P = 0
    · simp [sectorSum_apply,h]
    simp [sectorSum_apply,post_tagTensor P c h]
  · rintro ⟨P,c⟩ _
    dsimp [bill,toll,postX,postY,level]
    rw [dist_comm y x]
    linarith [mul_le_mul_of_nonneg_right hδ
      (show (0:ℝ) ≤ hammingWeight P.2.1 + (hammingWeight P.2.2 : ℝ) by positivity)]

def cost := 2 + log 4

lemma sandwich {v : Profile} (hv : v.Tight) (hc : Conic v)
    (x y z : Plane) (s b : ℝ) (hd : 0 < d) {h δ : ℝ} (hh : 0 < h)
    (hw : h ≤ v.overhead {z,x,y}) (hg : dist x y ≤ δ) (hw' : v.overhead {z,x,y} - h ≤ δ) :
    soft h (plus (prices v d x y z s) b) ∈
      Icc
        (d * trio (x,b + -δ) (y,-s+(b + -δ)) (z,0) - cost * δ)
        (d * trio (x,b + δ) (y,-s+(b + δ)) (z,0) + cost * δ) := by
  have hp := hh.trans_le hw
  have herr := mul_le_mul_of_nonneg_right hg (log_nonneg (by norm_num : (1:ℝ) ≤ 4))
  unfold cost
  constructor
  · have e := soft_discount hh hw hw' (plus (prices v d x y z s) b)
    have eq (p : Levels d → ℝ) :
        (fun k => plus p b k - δ * k.val) = plus p (b + -δ) := by ext; unfold plus; ring
    rw [eq] at e
    have e' := (wedgeCost_le v x y z s _ d hp).trans e
    linarith only [e', herr, dist_nonneg.trans hg,
      (abs_le.mp (wedgeTensor_error hv hc x y z (b + -δ) (-s+(b + -δ)) hd)).1]
  · refine (soft_mono hh hw _).trans ((soft_le_charge hv x y z s b δ hg d hp).trans ?_)
    linarith only [herr,(abs_le.mp (wedgeTensor_error hv hc x y z (b+δ) (-s+(b+δ)) hd)).2]

lemma compare_all {v : Profile} (hv : v.Tight) (hc : Conic v)
    (side : Side) (t u s : ℝ) (hd : 0 < d) {h : ℝ} (hh : 0 < h) :
    Compare (prices v d (wall t) (wall u) (side.hub h) s) h t u s cost := by
  have hl (y : ℝ) : h ≤ dist (side.hub h) (wall y) := by
    rw [side.dist_hub_wall]
    exact le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  have hu (y : ℝ) : dist (side.hub h) (wall y) ≤ h + |y| := by
    simpa only [abs_of_pos hh] using side.dist_hub_wall_le h y
  have hg : dist (wall t) (wall u) ≤ slack t u := by rw [dist_wall]; exact abs_sub _ _
  have hw : v.overhead {side.hub h, wall t, wall u} ∈ Icc h (h+slack t u) := by
    rw [hv.overhead, Cap.width_triangle, perim3, dist_comm (wall u)]
    unfold slack at *
    constructor
    · linarith [hl t, hl u, dist_nonneg (x := wall t) (y := wall u)]
    · linarith [hu t,hu u]
  have e (μ : ℝ) := sandwich hv hc _ _ _ s (-h * strike d μ) hd hh hw.1 hg
    (sub_le_iff_le_add'.mpr hw.2)
  have ez (p : Levels d → ℝ) (μ : ℝ) : soft h (plus p (-h*strike d μ)) = logZ p h μ := rfl
  simp only [Set.mem_Icc,trio_hub,ez] at e
  refine ⟨⟨prices_zero ..,fun k => ?_⟩,fun μ => ?_,fun μ => ?_⟩
  · refine le_trans ?_ (prices_lower hv _ _ _ _ k)
    apply mul_le_mul_of_nonneg_right (hl t)
    apply log_nonneg
    exact_mod_cast Nat.succ_le_of_lt (Nat.choose_pos (by omega : k.val ≤ d))
  · unfold base
    linarith only [(e μ).1]
  · unfold base
    linarith only [(e μ).2]

theorem sectorBounds : SectorBounds cost := by
  intro v hv hc X _ _ side h t u s
  exact ⟨_,fun hh => ⟨compare_all hv hc side t u s Fintype.card_pos hh,
    prices_one Fintype.card_pos v (Fintype.equivFin X) ..⟩⟩

end Occupation

theorem SwitchLimit.of_estimates : SwitchLimit := switchLimit_of_sectorBounds Occupation.sectorBounds

end OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost

end
end
end
