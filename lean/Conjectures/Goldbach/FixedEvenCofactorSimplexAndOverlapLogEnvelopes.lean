import Mathlib
open Real MeasureTheory
namespace Envelopes

lemma eval {a b r : ℝ} (ha : 0<a) (hab : a≤b) (hb : b<r) :
    (∫ y in a..b, (1:ℝ)/(y*(r-y))) = log (b*(r-a)/(a*(r-b)))/r := by
  have hp := ha.trans_le hab
  have hr := hp.trans hb
  have hs := sub_pos.mpr hb
  have ht := sub_pos.mpr (hab.trans_lt hb)
  have he : ∀ y ∈ Set.uIcc a b, HasDerivAt
      (fun z => (log z - log (r-z))/r) (1/(y*(r-y))) y := by
    intro y hy
    rw [Set.uIcc_of_le hab] at hy
    have h := ha.trans_le hy.1
    have h' := sub_pos.mpr (hy.2.trans_lt hb)
    convert (((hasDerivAt_id' y).log h.ne').sub
      (((hasDerivAt_id' y).const_sub r).log h'.ne')).div_const r using 1
    field_simp
    ring
  have hi : IntervalIntegrable (fun y => 1/(y*(r-y))) volume a b :=
    (show ContinuousOn (fun y => 1/(y*(r-y))) (Set.uIcc a b) from
      continuousOn_const.div (continuousOn_id.mul (continuousOn_const.sub continuousOn_id)) (by
        intro y hy
        rw [Set.uIcc_of_le hab] at hy
        exact (mul_pos (ha.trans_le hy.1) (sub_pos.mpr (hy.2.trans_lt hb))).ne')
    ).intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt he hi,
    log_div (by positivity) (by positivity),log_mul hp.ne' ht.ne', log_mul ha.ne' hs.ne']
  ring

lemma halfval {a r : ℝ} (ha : 0<a) (hab : a≤r/2) :
    (∫ y in a..r/2, (1:ℝ)/(y*(r-y))) = log ((r-a)/a)/r := by
  have hr : 0<r := by linarith
  rw [eval ha hab (by linarith), show r/2*(r-a)/(a*(r-r/2)) = (r-a)/a by
    rw [show r-r/2 = r/2 by ring];field_simp]

lemma mono {u v : ℝ → ℝ} {a b : ℝ} (hab : a≤b) (hv : Continuous v)
    (hp : ∀ x ∈ Set.Icc a b, 0 ≤ v x) (hle : ∀ x ∈ Set.Icc a b, u x ≤ v x) :
    (∫ x in a..b, u x) ≤ ∫ x in a..b, v x := by
  by_cases h : IntervalIntegrable u volume a b
  · exact intervalIntegral.integral_mono_on hab h (hv.intervalIntegrable _ _) hle
  rw [intervalIntegral.integral_undef h]
  exact intervalIntegral.integral_nonneg hab hp

lemma simplex {ν t r T : ℝ} (hn : 0<ν) (ht : 3*ν≤t) (hr : t≤r) (hu : r≤T) :
    (1/6 : ℝ) * (∫ y in ν..(r-2*ν),
      (∫ x in ν..(r-y-ν), (1 : ℝ) / (x*y*(r-x-y)))) ≤
      (T-3*ν)^2/(12*ν^2*(t-2*ν)) := by
  let c := ν^2*(t-2*ν)
  have hc : 0<c := mul_pos (by positivity) (by linarith)
  have h : (∫ y in ν..(r-2*ν), (∫ x in ν..(r-y-ν), (1 : ℝ) / (x*y*(r-x-y)))) ≤
      ∫ y in ν..(r-2*ν), (r-y-ν-ν)/c := by
    apply mono (by linarith) (by fun_prop)
    · rintro y ⟨_,hy⟩
      exact div_nonneg (by linarith) hc.le
    rintro y ⟨hy,hy'⟩
    have h : (∫ x in ν..(r-y-ν), (1 : ℝ) / (x*y*(r-x-y))) ≤
        ∫ _x in ν..(r-y-ν), (1:ℝ)/c := by
      apply mono (by linarith) continuous_const (fun _ _ => by positivity)
      rintro x ⟨hx,hx'⟩
      apply one_div_le_one_div_of_le hc
      have hz : ν ≤ r-x-y := by linarith
      have hxy : ν*(x+y-ν) ≤ x*y := by nlinarith
      apply le_trans _ (mul_le_mul_of_nonneg_right hxy (hn.le.trans hz))
      unfold c
      have h1 := mul_nonneg (show 0≤x+y-2*ν by linarith) (sub_nonneg.mpr hz)
      have h2 : ν*(t-2*ν) ≤ (x+y-ν)*(r-x-y) := by
        linarith only [h1,mul_le_mul_of_nonneg_left hr hn.le]
      linarith only [mul_le_mul_of_nonneg_left h2 hn.le]
    rw [intervalIntegral.integral_const,smul_eq_mul,←mul_div_assoc,mul_one] at h
    exact h
  have he : ∀ y ∈ Set.uIcc ν (r-2*ν), HasDerivAt
      (fun z => ((r-2*ν)*z-z^2/2)/c) ((r-y-ν-ν)/c) y := by
    intro y _
    convert (((hasDerivAt_id' y).const_mul (r-2*ν)).sub
      (((hasDerivAt_id' y).pow 2).div_const 2)).div_const c using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt he
    ((show Continuous (fun y => (r-y-ν-ν)/c) by fun_prop).intervalIntegrable _ _)] at h
  apply (mul_le_mul_of_nonneg_left h (show (0:ℝ)≤1/6 by norm_num)).trans
  apply le_trans (b:=(r-3*ν)^2/(12*c))
  · exact le_of_eq (by ring)
  rw [show 12*ν^2*(t-2*ν)=12*c by unfold c;ring]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by linarith) (by linarith) 2) (by positivity)

end Envelopes

theorem Conjectures.Goldbach.FixedEvenCofactorSimplexAndOverlapLogEnvelopes : (by
  classical
  exact ∀ (ν t r T q Q b₀ b d D : ℝ),
    0 < ν → 3*ν ≤ t → t ≤ r → r ≤ T →
    ν ≤ q → q ≤ Q → Q ≤ t/2 →
    0 < b₀ → b₀ ≤ b → b < t → d ≤ D → D < t →
    let f := fun y : ℝ => 1 / (y*(r-y))
    let J := 1/r + (∫ y in ν..(r/2), f y) +
      (1/6 : ℝ) * (∫ y in ν..(r-2*ν),
        (∫ x in ν..(r-y-ν), (1 : ℝ) / (x*y*(r-x-y))))
    J ≤ (1 + Real.log ((T-ν)/ν))/t + (T-3*ν)^2/(12*ν^2*(t-2*ν)) ∧
    Real.log ((t-Q)/Q)/T ≤ (∫ y in q..(r/2), f y) ∧
    (∫ y in b..(max b d), f y) ≤
      (if b₀ < D then Real.log (D*(t-b₀)/(b₀*(t-D)))/t else 0)) := by
  intro ν t r T q Q b₀ b d D hn ht hr hu hq hQ hQt hb₀ hb hbt hd hD
  have hp : 0<t := by linarith
  have hrp := hp.trans_le hr
  have hqp := hn.trans_le hq
  have hQp := hqp.trans_le hQ
  have hbp := hb₀.trans_le hb
  have cmpdiv {x y z w : ℝ} (h : x≤y) (hh : 0≤x) (hw : 0<w) (hw' : w≤z) : x/z ≤ y/w :=
    div_le_div₀ (hh.trans h) h hw hw'
  dsimp only
  refine ⟨?_,?_,?_⟩
  · rw [Envelopes.halfval hn (by linarith)]
    apply add_le_add _ (Envelopes.simplex hn ht hr hu)
    rw [←add_div]
    have hl : 0 ≤ log ((r-ν)/ν) := log_nonneg ((one_le_div hn).mpr (by linarith))
    exact cmpdiv (add_le_add_right (log_le_log
      (div_pos (by linarith) hn) (div_le_div_of_nonneg_right (by linarith) hn.le)) _)
      (by positivity) hp hr
  · rw [Envelopes.halfval hqp (by linarith)]
    have hl : 0 ≤ log ((t-Q)/Q) := log_nonneg ((one_le_div hQp).mpr (by linarith))
    have he : (t-Q)/Q ≤ (r-q)/q :=
      cmpdiv (by linarith) (by linarith) hqp hQ
    exact cmpdiv (log_le_log (div_pos (by linarith) hQp) he) hl hrp hu
  split_ifs with h
  · let a := max b d
    have hba : b≤a := le_max_left _ _
    have hap := hbp.trans_le hba
    have hDp := hb₀.trans h
    have hat : a<t := max_lt hbt (hd.trans_lt hD)
    rw [Envelopes.eval hbp hba (hat.trans_le hr)]
    have hb' : 0<r-a := by linarith
    have hD' : 0<t-D := by linarith
    have hlo : 1 ≤ a*(r-b)/(b*(r-a)) := by
      rw [one_le_div (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left hba hrp.le]
    have he : a*(r-b)/(b*(r-a)) ≤ D*(t-b₀)/(b₀*(t-D)) := by
      by_cases ha : a ≤ D
      · rw [show a*(r-b)/(b*(r-a)) = a/b*(1+(a-b)/(r-a)) by field_simp; ring,
            show D*(t-b₀)/(b₀*(t-D)) = D/b₀*(1+(D-b₀)/(t-D)) by field_simp; ring]
        have hnn : 0≤a-b := sub_nonneg.mpr hba
        exact mul_le_mul (cmpdiv ha hap.le hb₀ hb)
          (add_le_add_right (cmpdiv (by linarith) hnn hD' (by linarith)) _)
          (by positivity) (by positivity)
      have hae : a=b := by
        apply max_eq_left
        by_contra! hbg
        exact ha ((max_eq_right hbg.le).trans_le hd)
      rw [hae,div_self (by rw [hae] at hb';positivity : b*(r-b)≠0)]
      rw [one_le_div (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left h.le hp.le]
    exact cmpdiv (log_le_log (one_pos.trans_le hlo) he) (log_nonneg hlo) hp hr
  · rw [max_eq_left (hd.trans ((le_of_not_gt h).trans hb)),intervalIntegral.integral_same]
