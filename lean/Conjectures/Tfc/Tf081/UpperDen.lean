import Conjectures.Tfc.Tf081.BudgetDen

/- Adapted from Tf082SmoothTests.GroundProfile and Estimates.
   The interaction order is k*e^2, while the perturbed exponents still use e. -/
open MeasureTheory Filter Topology Set Metric Function Real
open scoped ENNReal
noncomputable section
namespace TF081
open TF082 TF082.Seq TfcTf000.AlphaZero
open TF086transfer (μ near near_nn near_meas far far_eq far_int H_iff adm_iff Espace)
open TF082Q (profile)

private theorem scaled_log_ge {r e m b : ℝ} (he : 0 < e) (hm : 0 < m)
    (hb : (r*e)^2 * b ≤ m-1) : r^2 * b / m ≤ Real.log m / e^2 := by
  rw [div_le_div_iff₀ hm (pow_pos he 2)]
  nlinarith only [hb.trans (log_mul_ge hm)]

private theorem denMinor81 {f : X → ℝ} {k e s b : ℝ} (he : 0 < e)
    (hf : valid f) (hc : caps e s f) (hu : 0 ≤ ea k e s)
    (hv : 0 ≤ eb k e s) (hb : b ≤ ∫ x, test (-e) (f x))
    (hb' : b ≤ ∫ x, test (s*e) (f x)) :
    ea k e s * (b / mass (-e) f) +
    eb k e s * (s^2 * b / mass (s*e) f) ≤ Real.log (TF081.den k e s f) / e^2 := by
  have hm := zero_lt_one.trans_le (bump_int hf hc.1).2.2
  have hn := zero_lt_one.trans_le (bump_int hf hc.2).2.2
  have h₁ := (mul_le_mul_of_nonneg_left hb (sq_nonneg (-e))).trans (test_lower hf hc.1)
  have h₂ := (mul_le_mul_of_nonneg_left hb' (sq_nonneg (s*e))).trans (test_lower hf hc.2)
  have h₃ : b / mass (-e) f ≤ Real.log (mass (-e) f) / e^2 := by
    simpa using (scaled_log_ge (r := -1) (b := b) he hm (by simpa using h₁))
  rw [TF081.den_log k hf hc,add_div,mul_div_assoc (ea k e s),mul_div_assoc (eb k e s)]
  exact add_le_add (mul_le_mul_of_nonneg_left h₃ hu)
    (mul_le_mul_of_nonneg_left (scaled_log_ge he hn h₂) hv)

private theorem weights81 {k e s : ℕ → ℝ} {r t : ℝ}
    (hk : Tendsto k atTop (𝓝 r)) (he : Tendsto e atTop (𝓝 0))
    (hs : Tendsto s atTop (𝓝 t)) (ht : 0 < t) :
    Tendsto (fun j => ea (k j) (e j) (s j)) atTop (𝓝 (t/(1+t))) ∧
    Tendsto (fun j => eb (k j) (e j) (s j)) atTop (𝓝 (1/(1+t))) := by
  have h := hs.const_add 1
  have hp := h.const_mul 3
  have hd : 1+t ≠ 0 := by positivity
  have hd' : 3*(1+t) ≠ 0 := by positivity
  constructor
  · simpa [ea] using ((hs.div h hd).add
      ((hk.mul ((he.const_mul 2).add (hs.mul (he.pow 2)))).div hp hd'))
  · simpa [eb] using (((tendsto_const_nhds (x := (1:ℝ))).div h hd).add
      ((hk.mul ((he.const_mul (-2)).add (he.pow 2))).div hp hd'))

theorem denLower {F : ℕ → X → ℝ} {f : X → ℝ} {k e s : ℕ → ℝ} {r t : ℝ}
    (hr : 0 < r) (ht : 0 < t) (hk : Tendsto k atTop (𝓝 r)) (he : Tendsto e atTop (𝓝 0)) (hs : Tendsto s atTop (𝓝 t))
    (hp : ∀ n, 0 < e n) (hf : ∀ n, valid (F n)) (hv : valid f)
    (hc : ∀ n, caps (e n) (s n) (F n))
    (hl : ∀ᵐ x ∂volume, Tendsto (fun n => F n x) atTop (𝓝 (f x)))
    (hm : Tendsto (fun n => excess (e n) (s n) (F n)) atTop (𝓝 1))
    (a : ℝ) (ha : a < (t/r)*M f/2) :
    ∀ᶠ n in atTop, a < Real.log (TF081.den (k n) (e n) (s n) (F n)) / (k n*(e n)^2) := by
  have ha' : a*r/t < M f/2 := by
    rw [div_lt_iff₀ ht]
    field_simp at ha
    linarith
  obtain ⟨b,hb,hb'⟩ := exists_between ha'
  have hn : Tendsto (fun n => -(e n)) atTop (𝓝 0) := by simpa using he.neg
  have hq : Tendsto (fun n => s n*e n) atTop (𝓝 0) := by simpa using hs.mul he
  have hn' := test_pass hf hv hl hn hb'
  have hq' := test_pass hf hv hl hq hb'
  obtain ⟨hm₁,hm₂⟩ := mass_limits hf hc hm
  obtain ⟨hu,hv'⟩ := weights81 hk he hs ht
  have hh := (hu.mul ((tendsto_const_nhds (x := b)).div hm₁ one_ne_zero)).add
    (hv'.mul (((hs.pow 2).mul_const b).div hm₂ one_ne_zero))
  have hh' : a*r < t/(1+t)*(b/1) + 1/(1+t)*(t^2*b/1) := by
    apply ((div_lt_iff₀ ht).mp hb).trans_le
    apply le_of_eq
    have hd : 0 < 1+t := by positivity
    field_simp
  have hh2 := (tendsto_const_nhds (x:=a)).mul hk
  filter_upwards [hn',hq',hu.eventually_const_lt (by positivity : 0 < t/(1+t)),
    hv'.eventually_const_lt (by positivity : 0 < 1/(1+t)),hk.eventually_const_lt hr, (hh.sub hh2).eventually_const_lt (sub_pos.mpr hh')]
    with n h₁ h₂ h₃ h₄ h₀ h₅
  rw [mul_comm (k n),← div_div, lt_div_iff₀ h₀]
  exact (sub_pos.mp h₅).trans_le (denMinor81 (hp n) (hf n) (hc n) h₃.le h₄.le h₁.le h₂.le)

end TF081
