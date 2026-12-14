import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomPositive
import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomSeedL2

/-!
Controlling the energy at the square root of the level. The pointwise
bound on the number of visits is used only once. The two diagonal terms
from the elementary quadratic inequality have equal integrals by
adjointness.
-/

noncomputable section
namespace Dwork.Tau.Mean.Geom
open MeasureTheory
open scoped ComplexConjugate

variable (r : ℕ) {F G : Point → ℂ}

private def square (F : Point → ℂ) (w : Point) : ℂ := F w * conj (F w)

private theorem square_eq (F : Point → ℂ) (w : Point) :
    square F w = (‖F w‖ ^ 2 : ℝ) := by
  rw [square, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private theorem MatTest.square_test (hF : MatTest F) : MatTest (square F) := by
  obtain ⟨B,_,hB⟩ := hF.uniform
  refine hF.of_support (hF.measurable.mul hF.measurable.star)
    (fun _ h => left_ne_zero_of_mul h) (B ^ 2) (fun w _ => ?_)
  rw [square_eq,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (hB _) _

private theorem finite_visits (hF : MatTest F) {w : Point} (hw : F w ≠ 0) :
    ∃ s : Finset (Γ r), ∀ γ : Γ r, γ ∈ s ↔ F (act (realSL γ) w) ≠ 0 := by
  classical
  obtain ⟨s,hs⟩ := hF.overlap r hF
  refine ⟨s.filter (fun γ => F (act (realSL γ) w) ≠ 0), fun γ => ?_⟩
  rw [Finset.mem_filter]
  exact and_iff_right_of_imp (hs w hw γ)

private theorem square_diag (hF : MatTest F) (w : Point) :
    2 * (F w * conj (orbit r F w)).re ≤
      (square F w * conj (orbit r (hit F) w)).re +
      (hit F w * conj (orbit r (square F) w)).re := by
  by_cases hw : F w = 0
  · simp [square,hw,hit_of_eq hw]
  obtain ⟨s,hs⟩ := finite_visits r hF hw
  have hf (γ : Γ r) (h : γ ∉ s) : F (act (realSL γ) w) = 0 :=
    by_contra fun hn => h ((hs γ).mpr hn)
  have hs' : orbit r (square F) w = ∑ γ ∈ s, square F (act (realSL γ) w) :=
    tsum_eq_sum fun γ h => by rw [square,hf γ h,zero_mul]
  have hf' : orbit r F w = ∑ γ ∈ s, F (act (realSL γ) w) := tsum_eq_sum hf
  have hi : orbit r (hit F) w = ∑ γ ∈ s, hit F (act (realSL γ) w) :=
    tsum_eq_sum fun γ h => hit_of_eq (hf γ h)
  rw [hf',hs',hi]
  simp_rw [map_sum,Finset.mul_sum,Complex.re_sum]
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun γ h => ?_
  rw [hit_of_ne hw, hit_of_ne ((hs γ).mp h), square_eq, square_eq, map_one, mul_one, one_mul,
    Complex.conj_ofReal, Complex.ofReal_re, Complex.ofReal_re]
  have hle := Complex.re_le_norm (F w * conj (F (act (realSL γ) w)))
  rw [norm_mul,RCLike.norm_conj] at hle
  nlinarith [sq_nonneg (‖F w‖ - ‖F (act (realSL γ) w)‖)]

private theorem MatTest.dot_re_eq (hF : MatTest F) (hG : MatTest G) :
    (∫ w, (F w * conj (orbit r G w)).re ∂μ) = (dot r F G).re :=
  integral_re (hF.integrable_dot r hG)

private theorem MatTest.dot_le_square_hit (hF : MatTest F) :
    (dot r F F).re ≤ (dot r (square F) (hit F)).re := by
  have hS := hF.square_test
  have hK := hF.hit_test
  have h := integral_mono ((hF.integrable_dot r hF).re.const_mul (2 : ℝ))
    ((hS.integrable_dot r hK).re.add (hK.integrable_dot r hS).re)
    (fun w => square_diag r hF w)
  simp only [Pi.add_apply] at h
  rw [integral_const_mul, integral_add (hS.integrable_dot r hK).re (hK.integrable_dot r hS).re,
    integral_re (hF.integrable_dot r hF),integral_re (hS.integrable_dot r hK),
    integral_re (hK.integrable_dot r hS)] at h
  change 2 * (dot r F F).re ≤
    (dot r (square F) (hit F)).re + (dot r (hit F) (square F)).re at h
  rw [hK.dot_conj r hS,Complex.conj_re] at h
  linarith

theorem MatTest.dot_le_multiplicity (hF : MatTest F) {C : ℝ}
    (hC : ∀ w : Point, F w ≠ 0 → ∀ s : Finset (Γ r),
      (∀ γ ∈ s, F (act (realSL γ) w) ≠ 0) → (s.card : ℝ) ≤ C) :
    (dot r F F).re ≤ C * ∫ w, ‖F w‖ ^ 2 ∂μ := by
  apply (hF.dot_le_square_hit r).trans
  have hS := hF.square_test
  have hK := hF.hit_test
  have hi : Integrable (fun w => ‖F w‖ ^ 2) μ := by
    have he : (fun w => ‖F w‖ ^ 2) = (fun w => (square F w).re) := by
      funext w
      rw [square_eq,Complex.ofReal_re]
    rw [he]
    exact hS.integrable.re
  rw [← hS.dot_re_eq r hK, ← integral_const_mul]
  apply integral_mono (hS.integrable_dot r hK).re (hi.const_mul C)
  intro w
  change (square F w * conj (orbit r (hit F) w)).re ≤ C * ‖F w‖ ^ 2
  by_cases hw : F w = 0
  · simp [square,hw]
  obtain ⟨s,hs⟩ := finite_visits r hF hw
  have hb := hC w hw s fun γ h => (hs γ).mp h
  have he : orbit r (hit F) w = (s.card : ℂ) := by
    have hf (γ : Γ r) (h : γ ∉ s) : F (act (realSL γ) w) = 0 :=
      by_contra fun hn => h ((hs γ).mpr hn)
    have hi' : orbit r (hit F) w = ∑ γ ∈ s, hit F (act (realSL γ) w) :=
      tsum_eq_sum fun γ h => hit_of_eq (hf γ h)
    rw [hi',Finset.sum_congr rfl (g := fun _ => (1 : ℂ))
      (fun γ h => hit_of_ne ((hs γ).mp h))]
    simp
  rw [square_eq,he,map_natCast,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.natCast_re,zero_mul,sub_zero,mul_comm]
  exact mul_le_mul_of_nonneg_right hb (sq_nonneg _)

theorem dot_seed_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (r : ℕ), 1 ≤ r → ∀ {β : Beta}, GoodBeta β →
      ∀ (φ : ℝ → ℂ), Measurable φ → (∃ B : ℝ, ∀ x, ‖φ x‖ ≤ B) →
        (dot r (seed r φ β) (seed r φ β)).re ≤
          C * (r : ℝ) * ∫ x in Set.Ico (0:ℝ) 1, ‖φ x‖^2 := by
  obtain ⟨C,hC,hm⟩ := seed_multiplicity
  refine ⟨C * 128000, by positivity, fun r hr β hβ φ hφ hB => ?_⟩
  have hT : (0 : ℝ) < r := by exact_mod_cast hr
  have hF := (chartTest_seed hT hβ hφ hB).mat
  apply (hF.dot_le_multiplicity r (hm r hr hβ φ)).trans
  apply (mul_le_mul_of_nonneg_left (seed_L2 hT hβ hφ hB) hC.le).trans
  exact le_of_eq (by ring)

end Dwork.Tau.Mean.Geom
