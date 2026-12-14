import Conjectures.Tfc.Tf044.Shift
import Conjectures.Tfc.Tf044.Translate

open MeasureTheory Real Metric Set
namespace TF44
variable {ν C b : ℝ} {V v : ℝ → ℝ}

theorem uniformShift (hn : 0 < ν) (hv : ∀ᵐ x : ℝ, 1 ≤ V x+C) (hb : 0 < b)
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v, Dom ν V C v → shifted ν V C v ≤ b →
      ∀ z : ℝ, |z| < δ → (∫ x, (v x-v (x-z))^2) ≤ ε := by
  let a := ε / (2*b)
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨R,hR,hM⟩ := mult_large hn (4/a)
  obtain ⟨r,hr,hl⟩ := Metric.continuousAt_iff.mp
    (show ContinuousAt (fun x : ℝ => 2*(1-cos x)) 0 by fun_prop) a ha
  refine ⟨r/R,by positivity,fun v h h' z hz => ?_⟩
  obtain ⟨h1,h2,_⟩ := shifted_le hn hv h
  have hle (ξ : ℝ) : 2*(1-cos (ξ*z)) ≤ a+a*mult ν ξ := by
    have hm := mult_nonneg hn ξ
    rcases lt_or_ge |ξ| R with hx|hx
    · have he' : |ξ*z| < r := by
        rw [abs_mul]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hx.le (abs_nonneg _))
          (by rw [mul_comm]; exact (lt_div_iff₀ hR).mp hz)
      have hh := hl (x:=ξ*z) (by simpa [Real.dist_eq] using he')
      simp only [Real.dist_eq,cos_zero,sub_self,mul_zero,sub_zero] at hh
      exact (le_abs_self _).trans (hh.le.trans (le_add_of_nonneg_right (mul_nonneg ha.le hm)))
    · have hhh := (div_le_iff₀ ha).mp (hM ξ hx)
      linarith [neg_one_le_cos (ξ*z)]
  rw [ft_shift h.1]
  have hi := (ft_l2 h.1).norm.integrable_sq
  have hf : Integrable (fun ξ => a*‖ft v ξ‖^2 + a*kinetic ν v ξ) volume :=
    (hi.const_mul _).add (h.2.1.const_mul _)
  apply le_trans (b:=∫ ξ, a*‖ft v ξ‖^2 + a*kinetic ν v ξ)
  · by_cases hint : Integrable (fun ξ => 2*(1-cos (ξ*z))*‖ft v ξ‖^2) volume
    · apply integral_mono hint hf
      intro ξ
      dsimp only [kinetic]
      rw [←mul_assoc a,←add_mul]
      exact mul_le_mul_of_nonneg_right (hle ξ) (sq_nonneg _)
    · rw [integral_undef hint]
      exact integral_nonneg fun ξ => add_nonneg (mul_nonneg ha.le (sq_nonneg _))
        (mul_nonneg ha.le (mul_nonneg (mult_nonneg hn ξ) (sq_nonneg _)))
  rw [integral_add (hi.const_mul _) (h.2.1.const_mul _),integral_const_mul,integral_const_mul,
    ft_mass h.1]
  refine (add_le_add (mul_le_mul_of_nonneg_left (h1.trans h') ha.le)
    (mul_le_mul_of_nonneg_left (h2.trans h') ha.le)).trans_eq ?_
  unfold a
  field_simp
  ring

theorem uniformTail (hn : 0 < ν) (hv : ∀ᵐ x : ℝ, 1 ≤ V x+C)
    (ht : ∀ M : ℝ, ∃ R : ℝ, ∀ᵐ x : ℝ, R ≤ |x| → M ≤ V x+C)
    (hb : 0 < b) {ε : ℝ} (he : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∀ v, Dom ν V C v → shifted ν V C v ≤ b →
      (∫ x in (ball (0:ℝ) R)ᶜ, v x^2) ≤ ε := by
  obtain ⟨R,hR⟩ := ht (b/ε)
  refine ⟨max R 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),fun v h h' => ?_⟩
  have hh := (shifted_le hn hv h).2.2.trans h'
  apply le_of_mul_le_mul_left _ (div_pos hb he)
  rw [div_mul_cancel₀ b he.ne',←integral_const_mul,←integral_indicator measurableSet_ball.compl]
  refine le_trans (integral_mono_ae ((h.1.integrable_sq.const_mul _).indicator
    measurableSet_ball.compl) h.2.2 ?_) hh
  filter_upwards [hR,hv] with x hx hx'
  by_cases hmem : x ∈ (ball (0:ℝ) (max R 1))ᶜ
  · rw [indicator_of_mem hmem]
    simp only [mem_compl_iff,mem_ball,Real.dist_eq,sub_zero,not_lt,max_le_iff] at hmem
    exact mul_le_mul_of_nonneg_right (hx hmem.1) (sq_nonneg _)
  rw [indicator_of_notMem hmem]
  exact mul_nonneg (zero_le_one.trans hx') (sq_nonneg _)
end TF44
