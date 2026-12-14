import Mathlib
import Conjectures.Goldbach.C1SmoothMellinTransfer.Profile
import Conjectures.Goldbach.C1SmoothMellinTransfer.Sinc

open Finset Filter Topology MeasureTheory Real
open scoped Classical
noncomputable section
namespace SmoothCOne


/-- Real Fourier multipliers of the successive sinc factors. -/
structure Band (k : ℝ → ℝ) (r d : ℝ) : Prop where
  ct : Continuous k
  nn : ∀ t, 0 ≤ k t
  bd : ∀ t, k t ≤ 1
  tail : ∀ b t, 0 ≤ b → r+b ≤ |t| → k t ≤ base b
  low : ∀ b t, 1 ≤ b → |t| ≤ b → d * base b ≤ k t

lemma base_anti {s t : ℝ} (h : |s| ≤ |t|) : base t ≤ base s := by
  rw [base,base,Real.exp_le_exp,neg_le_neg_iff,Real.cosh_le_cosh,abs_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

lemma base_band : Band base 0 1 := by
  refine ⟨by unfold base;fun_prop,fun _ => (Real.exp_pos _).le,
    fun t => Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.cosh_pos _).le),?_,?_⟩
  · intro b t hb h
    rw [zero_add] at h
    exact base_anti ((abs_of_nonneg hb).le.trans h)
  intro b t _ h
  rw [one_mul]
  exact base_anti (h.trans (le_abs_self _))

variable {a b r d : ℝ} {k : ℝ → ℝ}

lemma avg_bd (ha : 0 < a) (hk : Continuous k) (t : ℝ)
    (h : ∀ u ∈ Set.Ioc (-a) a, k (t+u) ≤ b) : avg a k t ≤ b := by
  have hc : Continuous fun u => k (t+u) := hk.comp (continuous_const.add continuous_id)
  rw [avg,div_le_iff₀ (by positivity)]
  have hi := setIntegral_mono_on (μ:=volume) (hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
    (integrableOn_const (by simp)) measurableSet_Ioc h
  rw [setIntegral_const,Real.volume_real_Ioc_of_le (by linarith),smul_eq_mul] at hi
  linarith only [hi]

lemma avg_floor {x y : ℝ} (ha : 0 < a) (hk : Continuous k) (h0 : ∀ t, 0 ≤ k t)
    (t : ℝ) (hx : -a ≤ x) (hy : y ≤ a) (hw : y-x=1)
    (h : ∀ u ∈ Set.Ioc x y, b ≤ k (t+u)) : b / (2*a) ≤ avg a k t := by
  have hc : Continuous fun u => k (t+u) := hk.comp (continuous_const.add continuous_id)
  refine div_le_div_of_nonneg_right (le_trans ?_ (setIntegral_mono_set
    (hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
    (Eventually.of_forall fun _ => h0 _) (Eventually.of_forall (Set.Ioc_subset_Ioc hx hy)))) (by positivity)
  have hi := setIntegral_mono_on (μ:=volume) (integrableOn_const (by simp))
    (hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self) measurableSet_Ioc h
  rwa [setIntegral_const,Real.volume_real_Ioc_of_le (by linarith),hw,one_smul] at hi

lemma Band.avg_low (hs : Band k r d) (ha : 1 ≤ a) (hb : 1 ≤ b)
    {t : ℝ} (ht : |t| ≤ b) : d/(2*a) * base b ≤ avg a k t := by
  have hh := abs_le.mp ht
  rw [div_mul_eq_mul_div]
  rcases le_total 0 t with ht|ht
  · refine avg_floor (zero_lt_one.trans_le ha) hs.ct hs.nn t
      (x:=-1) (y:=0) (by linarith) (by linarith) (by norm_num) ?_
    intro u hu
    exact hs.low b _ hb (abs_le.mpr (by constructor <;> linarith [hu.1,hu.2]))
  refine avg_floor (zero_lt_one.trans_le ha) hs.ct hs.nn t
    (x:=0) (y:=1) (by linarith) ha (by norm_num) ?_
  intro u hu
  exact hs.low b _ hb (abs_le.mpr (by constructor <;> linarith [hu.1,hu.2]))

lemma Band.step (hs : Band k r d) (ha : 1 ≤ a) {f : ℝ → ℝ} (hf : Integrable f)
    (hc : Continuous f) (he : ∀ t, ft (liftC f) t = (k t:ℂ)) :
    Band (avg a k) (r+a) (d/(2*a)) := by
  have ha' := zero_lt_one.trans_le ha
  have hh := smear_ft ha' hf hc he
  constructor
  · have heq : avg a k = fun t => (ft (liftC (smear a f)) t).re := by
      funext t;rw [hh,Complex.ofReal_re]
    rw [heq]
    exact Complex.continuous_re.comp (ft_cont (smear_int a hf).ofReal)
  · intro t
    exact div_nonneg (integral_nonneg fun _ => hs.nn _) (by positivity)
  · exact fun t => avg_bd ha' hs.ct t fun _ _ => hs.bd _
  · intro b t hb ht
    refine avg_bd ha' hs.ct t fun u hu => hs.tail b (t+u) hb ?_
    have hbu := abs_le.mpr (show -a ≤ u ∧ u ≤ a from ⟨hu.1.le,hu.2⟩)
    linarith only [ht,hbu,abs_sub (t+u) u,show |t+u-u| = |t| by rw [add_sub_cancel_right]]
  · exact fun _ _ hb ht => hs.avg_low ha hb ht
end SmoothCOne
