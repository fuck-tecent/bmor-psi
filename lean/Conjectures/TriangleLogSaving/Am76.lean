import Mathlib

/- Split the cosine at its scale. Use the Lipschitz bound on the lower interval, then integrate by parts against the decreasing logarithmic weight. The cubic primitive controls both uniform errors. -/

open MeasureTheory Set Real
noncomputable section
namespace Scale76

def l (t : ℝ) := log (t / (2*π))
def w (t : ℝ) := (l t)^2/t
def dw (t : ℝ) := (2*l t - (l t)^2)/t^2
def wave (x t : ℝ) := w t * cos (2*t*x⁻¹)
def P := log (2*π)

lemma pp : 0 < P := log_pos (by linarith [Real.pi_gt_three])

lemma l_eq {t : ℝ} (ht : 0 < t) : l t = log t - P :=
  log_div ht.ne' (by positivity)

lemma dl {t : ℝ} (ht : 0 < t) : HasDerivAt l (1/t) t := by
  have h := ((hasDerivAt_id' t).div_const (2*π)).log (by positivity)
  unfold l
  convert h using 1
  field_simp

lemma deriv_w {t : ℝ} (ht : 0 < t) : HasDerivAt w (dw t) t := by
  have h := ((dl ht).pow 2).div (hasDerivAt_id' t) ht.ne'
  convert h using 1
  · rfl
  unfold dw
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.pow_apply]
  field_simp

lemma w_cont {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : ContinuousOn w (uIcc a b) := by
  rw [uIcc_of_le hab]
  exact fun _ hx => (deriv_w (ha.trans_le hx.1)).continuousAt.continuousWithinAt

lemma dw_int {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : IntervalIntegrable dw volume a b := by
  apply ContinuousOn.intervalIntegrable_of_Icc hab
  intro x hx
  have h := ha.trans_le hx.1
  have hc := (dl h).continuousAt
  apply ContinuousAt.continuousWithinAt
  unfold dw
  fun_prop (disch := positivity)

lemma wave_int {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (x : ℝ) :
    IntervalIntegrable (wave x) volume a b := by
  exact ((w_cont ha hab).mul (show Continuous (fun t => cos (2*t*x⁻¹)) by
    fun_prop).continuousOn).intervalIntegrable

lemma w_integral {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ t in a..b, w t) = (l b)^3/3 - (l a)^3/3 := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => (l t)^3/3) _ (w_cont ha hab).intervalIntegrable
  rw [uIcc_of_le hab]
  intro x hx
  convert ((dl (ha.trans_le hx.1)).pow 3).div_const 3 using 1
  unfold w
  norm_num
  ring

lemma bounded {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (h : 2 ≤ l a) :
    2 ≤ l b ∧ l b ≤ log b ∧ 0 ≤ w b ∧ dw b ≤ 0 := by
  have hb := ha.trans_le hab
  have hx : 2 ≤ l b := by rw [l_eq hb]; rw [l_eq ha] at h; linarith [Real.log_le_log ha hab]
  refine ⟨hx, by rw [l_eq hb]; linarith [pp], by unfold w; positivity, ?_⟩
  exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (sq_nonneg _)

end Scale76
end

open MeasureTheory Set Real
noncomputable section
namespace Scale76

lemma near {a x : ℝ} (ha : 0 < a) (hax : a ≤ x) (h : 2 ≤ l a) :
    |(∫ t in a..x, wave x t) - ∫ t in a..x, w t| ≤ 2 * log x ^ 2 := by
  have hx := ha.trans_le hax
  have hw := (w_cont ha hax).intervalIntegrable (μ := volume)
  rw [← intervalIntegral.integral_sub (wave_int ha hax x) hw, ← Real.norm_eq_abs]
  let K := 2 * log x ^ 2 / x
  have hK : 0 ≤ K := by unfold K; positivity
  have hi : ∀ t ∈ Ioc a x, ‖wave x t - w t‖ ≤ K := by
    intro t ht
    obtain ⟨h₁,h₂,h₃,_⟩ := bounded ha ht.1.le h
    have htp := ha.trans ht.1
    have hl : l t ≤ log x := h₂.trans (log_le_log htp ht.2)
    have hc : |cos (2*t*x⁻¹) - 1| ≤ 2*t*x⁻¹ := by
      have hq := Real.abs_cos_sub_cos_le (2*t*x⁻¹) 0
      rwa [cos_zero, sub_zero, abs_of_nonneg (by positivity : 0 ≤ 2*t*x⁻¹)] at hq
    rw [Real.norm_eq_abs, wave, ← mul_sub_one, abs_mul, abs_of_nonneg h₃]
    calc
      _ ≤ w t * (2*t*x⁻¹) := mul_le_mul_of_nonneg_left hc h₃
      _ = 2*l t^2 / x := by unfold w; field_simp
      _ ≤ K := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hl 2) (by norm_num)) hx.le
  refine (intervalIntegral.norm_integral_le_of_norm_le (g := fun _ => K)
    hax (Filter.Eventually.of_forall hi) intervalIntegrable_const).trans ?_
  rw [intervalIntegral.integral_const, smul_eq_mul]
  calc
    _ ≤ x*K := mul_le_mul_of_nonneg_right (by linarith) hK
    _ = _ := by unfold K; field_simp

lemma far {x b : ℝ} (hx : 0 < x) (hxb : x ≤ b) (h : 2 ≤ l x) :
    |∫ t in x..b, wave x t| ≤ log b ^ 2 := by
  let V := fun t : ℝ => x/2 * sin (2*t*x⁻¹)
  let W := fun t : ℝ => cos (2*t*x⁻¹)
  have hv : Continuous V := by unfold V; fun_prop
  have hw : Continuous W := by unfold W; fun_prop
  have hd (t : ℝ) : HasDerivAt V (W t) t := by
    convert ((((hasDerivAt_id' t).const_mul 2).mul_const x⁻¹).sin.const_mul (x/2)) using 1
    unfold W
    field_simp
  have hdt (t : ℝ) : |V t| ≤ x/2 := by
    unfold V
    rw [abs_mul, abs_of_pos (by positivity : 0 < x/2)]
    exact mul_le_of_le_one_right (by positivity) (abs_sin_le_one _)
  have hdi := dw_int hx hxb
  have h0 : ∀ t ∈ uIcc x b, HasDerivAt w (dw t) t := by
    rw [uIcc_of_le hxb]
    exact fun _ ht => deriv_w (hx.trans_le ht.1)
  have hby : (∫ t in x..b, wave x t) =
      w b * V b - w x * V x - (∫ t in x..b, dw t * V t) := by
    exact intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (w_cont hx hxb) hv.continuousOn (fun t ht => h0 t (Ioo_subset_Icc_self ht))
      (fun t _ => hd t) hdi (hw.intervalIntegrable _ _)
  have haux : |∫ t in x..b, dw t * V t| ≤ (w x-w b)*(x/2) := by
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le (g := fun t => -dw t * (x/2))
      hxb ?_ (hdi.neg.mul_const _)).trans ?_
    · refine Filter.Eventually.of_forall (fun t ht => ?_)
      have hdn := (bounded hx ht.1.le h).2.2.2
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonpos hdn]
      exact mul_le_mul_of_nonneg_left (hdt _) (by linarith)
    · rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_neg,
        intervalIntegral.integral_eq_sub_of_hasDerivAt h0 hdi, neg_sub]
  have hh (t : ℝ) (ht : x ≤ t) : |w t*V t| ≤ w t*(x/2) := by
    have hwp := (bounded hx ht h).2.2.1
    rw [abs_mul, abs_of_nonneg hwp]
    exact mul_le_mul_of_nonneg_left (hdt _) hwp
  rw [hby]
  calc
    _ ≤ |w b*V b - w x*V x| + |∫ t in x..b, dw t * V t| := abs_sub _ _
    _ ≤ |w b*V b| + |w x*V x| + |∫ t in x..b, dw t * V t| := by gcongr; exact abs_sub _ _
    _ ≤ w b*(x/2) + w x*(x/2) + (w x-w b)*(x/2) := by
      linarith [hh b hxb, hh x le_rfl]
    _ = (l x)^2 := by unfold w; field_simp; ring
    _ ≤ _ := pow_le_pow_left₀ (by linarith)
      ((bounded hx le_rfl h).2.1.trans (log_le_log hx hxb)) _

end Scale76
end


open Real
namespace Scale76

lemma ratio_aux {C d L ε D N r : ℝ} (hC : 0 < C) (hL : 0 < L) (he : 0 < ε)
    (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hbig : C+2*C/ε ≤ d*L)
    (hD : |D - d*L^3| ≤ C*L^2) (hN : |N - (r*d)*L^3| ≤ C*L^2) :
    0 < D ∧ |N/D-r| ≤ ε := by
  have hl : 2*C*L^2 ≤ ε*D := by
    have hm := mul_le_mul_of_nonneg_right hbig (sq_nonneg L)
    have hm' : 2*C*L^2/ε ≤ D := by
      have h := (abs_le.mp hD).1
      rw [add_mul, div_mul_eq_mul_div] at hm
      linarith
    exact (div_le_iff₀ he).mp hm' |>.trans_eq (mul_comm _ _)
  have hdp : 0 < D := pos_of_mul_pos_right (by exact lt_of_lt_of_le (by positivity) hl) he.le
  refine ⟨hdp, ?_⟩
  rw [div_sub' hdp.ne', abs_div, abs_of_pos hdp, div_le_iff₀ hdp]
  calc
    _ = |(N - (r*d)*L^3) - r*(D - d*L^3)| := by congr 1; ring
    _ ≤ |N - (r*d)*L^3| + |r*(D - d*L^3)| := abs_sub _ _
    _ ≤ C*L^2 + C*L^2 := by
      rw [abs_mul, abs_of_nonneg hr]
      exact add_le_add hN ((mul_le_of_le_one_left (abs_nonneg _) hr').trans hD)
    _ ≤ _ := by linarith

lemma cube_aux {x p L : ℝ} (hp : 0 < p) (hp' : p ≤ x) (hL : x ≤ L) :
    |(x-p)^3/3 - x^3/3| ≤ p*L^2 := by
  have h : 0 ≤ x := hp.le.trans hp'
  have hh : (x-p)^3 ≤ x^3 := pow_le_pow_left₀ (by linarith) (by linarith) _
  rw [abs_of_nonpos (by linarith : (x-p)^3/3-x^3/3 ≤ 0)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h hL 2) hp.le)
  nlinarith [mul_le_mul_of_nonneg_left hp' (sq_nonneg p), pow_pos hp 3]

end Scale76


open MeasureTheory Real Filter
noncomputable section

namespace Scale76

lemma approx {a x b : ℝ} (ha : 0 < a) (hax : a ≤ x) (hxb : x ≤ b) (h : 2 ≤ l a) :
    |(∫ t in a..x, w t) - ((log x)^3/3-(log a)^3/3)| ≤ 2*P*log b^2 := by
  have hx := ha.trans_le hax
  have p1 := cube_aux pp (x := log a) (by rw [l_eq ha] at h; linarith) (log_le_log ha (hax.trans hxb))
  have p2 := cube_aux pp (x := log x)
    (by rw [l_eq ha] at h; linarith [log_le_log ha hax]) (log_le_log hx hxb)
  rw [w_integral ha hax, l_eq ha, l_eq hx]
  rw [abs_le] at p1 p2 ⊢
  constructor <;> linarith

lemma both {a x b : ℝ} (ha : 0 < a) (hax : a ≤ x) (hxb : x ≤ b) (h : 2 ≤ l a) :
    |(∫ t in a..b, w t) - ((log b)^3/3-(log a)^3/3)| ≤ (3+2*P)*log b^2 ∧
    |(∫ t in a..b, wave x t) - ((log x)^3/3-(log a)^3/3)| ≤ (3+2*P)*log b^2 := by
  have hx := ha.trans_le hax
  constructor
  · exact (approx ha (hax.trans hxb) le_rfl h).trans
      (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  · rw [← intervalIntegral.integral_add_adjacent_intervals (wave_int ha hax x) (wave_int hx hxb x)]
    have hn := near ha hax h
    have hf := far hx hxb (bounded ha hax h).1
    have hw := approx ha hax hxb h
    have h₂ := pow_le_pow_left₀ (show 0 ≤ log x by
      rw [l_eq ha] at h; linarith [pp, log_le_log ha hax]) (log_le_log hx hxb) 2
    rw [abs_le] at hn hf hw ⊢
    constructor <;> linarith

theorem main (a b : ℝ) (ha : 0 < a) (hab : a < b) (ε : ℝ) (he : 0 < ε) :
    ∃ U : ℝ, 2 ≤ U ∧ ∀ X : ℝ, U ≤ X →
      let D := ∫ t in X^a..X^b, w t
      0 < D ∧ ∀ c : ℝ, a ≤ c → c ≤ b →
        |(∫ t in X^a..X^b, w t * cos (2*t*X^(-c)))/D -
         (c^3-a^3)/(b^3-a^3)| ≤ ε := by
  let d := (b^3-a^3)/3
  let C := (3+2*P)*b^2
  have hb := ha.trans hab
  have hpp := pp
  have hd₀ := pow_lt_pow_left₀ hab ha.le (by decide : 3 ≠ 0)
  have hd : 0 < d := by unfold d; linarith
  have hc : 0 < C := by unfold C; positivity
  have hh : ∀ᶠ X : ℝ in atTop, 2 ≤ X ∧
      (2 + P)/a ≤ log X ∧ (C+2*C/ε)/d ≤ log X :=
    (eventually_ge_atTop 2).and ((tendsto_log_atTop.eventually (eventually_ge_atTop _)).and
      (tendsto_log_atTop.eventually (eventually_ge_atTop _)))
  obtain ⟨U,hU⟩ := eventually_atTop.1 hh
  refine ⟨U,(hU U le_rfl).1,?_⟩
  intro X hX D
  obtain ⟨hX₂,hXa,hXd⟩ := hU X hX
  have hx : 1 < X := by linarith
  have hx₀ := zero_lt_one.trans hx
  have hlog := log_pos hx
  have hxa : 0 < X^a := by positivity
  have hl : 2 ≤ l (X^a) := by
    rw [l_eq hxa, log_rpow hx₀]
    linarith [(div_le_iff₀ ha).mp hXa]
  have hbig : C+2*C/ε ≤ d*log X := by rw [mul_comm d]; exact (div_le_iff₀ hd).mp hXd
  have H (c : ℝ) (hac : a ≤ c) (hcb : c ≤ b) :
      0 < D ∧ |(∫ t in X^a..X^b, w t * cos (2*t*X^(-c)))/D -
         (c^3-a^3)/(b^3-a^3)| ≤ ε := by
    obtain ⟨hD,hN⟩ := both hxa (rpow_le_rpow_of_exponent_le hx.le hac)
      (rpow_le_rpow_of_exponent_le hx.le hcb) hl
    rw [log_rpow hx₀, log_rpow hx₀] at hD
    rw [log_rpow hx₀, log_rpow hx₀, log_rpow hx₀] at hN
    have hp₀ : 0 < b^3-a^3 := sub_pos.mpr hd₀
    have hp₁ : 0 ≤ c^3-a^3 := sub_nonneg.mpr (pow_le_pow_left₀ ha.le hac _)
    have hp₂ : (c^3-a^3)/(b^3-a^3) ≤ 1 := (div_le_one hp₀).mpr
      (by linarith [pow_le_pow_left₀ (ha.le.trans hac) hcb 3])
    rw [rpow_neg hx₀.le]
    apply ratio_aux hc hlog he (div_nonneg hp₁ hp₀.le) hp₂ hbig
    · unfold D d C
      rw [show (b^3-a^3)/3*log X^3 = (b*log X)^3/3-(a*log X)^3/3 by ring,
        mul_assoc (3+2*P), ← mul_pow]
      exact hD
    · change |(∫ t in X^a..X^b, wave (X^c) t) -
        ((c^3-a^3)/(b^3-a^3)*d)*(log X)^3| ≤ C*(log X)^2
      rw [show (c^3-a^3)/(b^3-a^3)*d = (c^3-a^3)/3 by unfold d; field_simp]
      unfold C
      rw [show (c^3-a^3)/3*log X^3 = (c*log X)^3/3-(a*log X)^3/3 by ring,
        mul_assoc (3+2*P), ← mul_pow]
      exact hN
  exact ⟨(H a le_rfl hab.le).1, fun c hac hcb => (H c hac hcb).2⟩

end Scale76
end

theorem Conjectures.TriangleLogSaving.Am76 : open MeasureTheory in
open scoped Classical in
∀ a b : ℝ, 0 < a → a < b →
∀ ε : ℝ, 0 < ε → ∃ U : ℝ, 2 ≤ U ∧ ∀ X : ℝ, U ≤ X →
 let w := fun t : ℝ => (Real.log (t/(2*Real.pi)))^2/t
 let D := ∫ t in (X^a)..(X^b), w t
 0 < D ∧ ∀ c : ℝ, a ≤ c → c ≤ b →
 |(∫ t in (X^a)..(X^b), w t * Real.cos (2*t*X^(-c)))/D -
   (c^3-a^3)/(b^3-a^3)| ≤ ε := by
  exact Scale76.main
