import Conjectures.TriangleLogSaving.SF9.MeanValue
import Conjectures.TriangleLogSaving.SF9.Kernel

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace SquareWindow

def scale (D N : ℕ) (R : ℝ) := growth R / R^2 * mvScale D N R

lemma scale_ge (D N : ℕ) {R : ℝ} (hr : 0 < R) : 0 ≤ scale D N R := by
  have h := Real.log_natCast_nonneg N
  unfold scale growth mvScale
  positivity

lemma scale_step (D N : ℕ) {R : ℝ} (hr : 0 < R) :
    4 * scale D N (2*R) ≤ 3 * scale D N R := by
  have hb : growth 2 ≤ 3/2 := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (by norm_num : (2/100:ℝ) ≤ 1/2)
    rw [← Real.sqrt_eq_rpow] at h
    exact h.trans (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
  have hl := Real.log_natCast_nonneg N
  have hg := growth_pos hr
  have hm : mvScale D N (2*R) ≤ 2*mvScale D N R := by
    unfold mvScale
    rw [mul_div_assoc]
    linarith
  have hm' : 0 ≤ mvScale D N (2*R) := by unfold mvScale; positivity
  unfold scale
  rw [growth_mul (by norm_num) hr.le]
  calc
    _ ≤ 4 * ((3/2 * growth R) / (2*R)^2 * (2*mvScale D N R)) := by gcongr
    _ = _ := by ring

def spectrum (D N : ℕ) (v t : ℝ) := ‖spec (stretch D N v) t‖^2

lemma spec_int (D N : ℕ) {v : ℝ} (hv : 0 ≤ v) : Integrable (spectrum D N v) :=
  (plancherel (stretch_reg D N hv)).1

lemma band {v R C B : ℝ} {D N : ℕ} (hv : 0 ≤ v) (hv' : v ≤ 2) (hr : 1 ≤ R)
    (hc : 0 < C) (hz : ZetaBound C) (hm : MvBound B) (hn : 1 ≤ N)
    {S : Set ℝ} (hs : MeasurableSet S) (hs' : S ⊆ Icc (-(2*R)) (2*R))
    (h : ∀ t ∈ S, v ≤ 2/R ∨ R ≤ |t|) :
    (∫ t in S, spectrum D N v t) ≤ (27*C^2*B) * scale D N R := by
  have hr₀ : 0 < R := by linarith
  let g (t : ℝ) := ‖poly D N (2*t)‖^2
  let K := 27*C^2 * (growth R/R^2)
  have hk : 0 ≤ K := by unfold K growth; positivity
  have hi : IntegrableOn g (Icc (-(2*R)) (2*R)) :=
    (((poly_cont D N).comp (continuous_const.mul continuous_id)).norm.pow 2).integrableOn_Icc
  calc
    _ ≤ ∫ t in S, K*g t := by
      apply setIntegral_mono_on (spec_int D N hv).integrableOn
        ((hi.mono_set hs').const_mul _) hs
      intro t ht
      exact spec_pointwise hv hv' hr hc hz D N (abs_le.mpr (hs' ht)) (h t ht)
    _ ≤ K * (B * mvScale D N R) := by
      rw [integral_const_mul]
      apply mul_le_mul_of_nonneg_left _ hk
      apply le_trans _ (hm D N hn R hr₀)
      exact setIntegral_mono_set hi (Eventually.of_forall (fun _ => sq_nonneg _))
        (Eventually.of_forall hs')
    _ = _ := by unfold K scale;ring

lemma shells {f : ℝ → ℝ} {a : ℝ → ℝ} {T : ℝ} (hf : Integrable f) (ht : 1 ≤ T)
    (hc : ∀ R, 1 ≤ R → 4*a (2*R) ≤ 3*a R)
    (hb : (∫ t in Icc (-T) T, f t) ≤ a T)
    (hs : ∀ R, 1 ≤ R → (∫ t in Icc (-(2*R)) (2*R) \ Icc (-R) R, f t) ≤ a R)
    (ha : ∀ R, 1 ≤ R → 0 ≤ a R) :
    (∫ t, f t) ≤ 5*a T := by
  let R (n : ℕ) := 2^n * T
  have hr (n : ℕ) : 1 ≤ R n :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) ht
  have ht₀ : 0 < T := by linarith
  have htend : Tendsto R atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).atTop_mul_const ht₀
  have hstep (n : ℕ) : R (n+1) = 2*R n := by unfold R;rw [pow_succ'];ring
  have hi (n : ℕ) : (∫ t in Icc (-(R n)) (R n), f t) + 4*a (R n) ≤ 5*a T := by
    induction n with
    | zero => rw [show R 0 = T by simp [R]];linarith
    | succ n ih =>
      have hrn := hr n
      have hsub : Icc (-(R n)) (R n) ⊆ Icc (-(2*R n)) (2*R n) :=
        Icc_subset_Icc (by linarith) (by linarith)
      have h := hs (R n) hrn
      rw [setIntegral_sdiff measurableSet_Icc hf.integrableOn hsub] at h
      rw [hstep]
      linarith [hc (R n) hrn]
  apply le_of_tendsto (intervalIntegral_tendsto_integral hf
    (tendsto_neg_atTop_atBot.comp htend) htend)
  apply Eventually.of_forall
  intro n
  change (∫ t in -(R n)..R n, f t) ≤ _
  rw [intervalIntegral.integral_of_le (by linarith [hr n]),← integral_Icc_eq_integral_Ioc]
  linarith [hi n,ha (R n) (hr n)]


lemma spectral_bound {v T C B : ℝ} {D N : ℕ} (hv : 0 ≤ v) (hv' : v ≤ 2/T)
    (ht : 1 ≤ T) (hc : 0 < C) (hz : ZetaBound C) (hb : 0 < B) (hm : MvBound B)
    (hn : 1 ≤ N) :
    (∫ t, spectrum D N v t) ≤ 5*((27*C^2*B)*scale D N T) := by
  have htwo : v ≤ 2 := hv'.trans (div_le_self (by norm_num) ht)
  apply shells (a := fun R => (27*C^2*B)*scale D N R) (spec_int D N hv) ht
  · intro R hr
    have h := mul_le_mul_of_nonneg_left (scale_step D N (by linarith : 0 < R))
      (by positivity : 0 ≤ 27*C^2*B)
    linarith
  · apply band hv htwo ht hc hz hm hn measurableSet_Icc
    · exact Icc_subset_Icc (by linarith) (by linarith)
    · exact fun _ _ => Or.inl hv'
  · intro R hr
    apply band hv htwo hr hc hz hm hn (measurableSet_Icc.diff measurableSet_Icc)
      sdiff_subset
    intro t ht'
    exact Or.inr (le_of_not_ge (fun h => ht'.2 (abs_le.mp h)))
  · intro R hr
    exact mul_nonneg (by positivity) (scale_ge D N (by linarith))

end SquareWindow
end
