import Conjectures.Goldbach.AgfRealZsqrtElevenHinzTpChenTheorem.Transfer
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
import Mathlib.Tactic

-- Adapted from QGold5Characters and QGold5Smooth in AntQgold5RademacherMitsuiObstructionFreeTernary (Apache-2.0).
namespace ZS3Aux
open scoped BigOperators Classical
open Complex Real Finset
noncomputable section

lemma hasEnoughRootsOfUnity_complex (n : ℕ) [NeZero n] : HasEnoughRootsOfUnity ℂ n :=
  ⟨⟨Complex.exp (2 * Real.pi * Complex.I / n), Complex.isPrimitiveRoot_exp n (NeZero.ne n)⟩,
    inferInstance⟩

lemma exists_unique_root_angle {w : ℂ} {e : ℕ} (he : 0 < e) (hw : w ^ e = 1) :
    ∃! k : ℕ, k < e ∧ Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) / (e : ℝ))) = w := by
  have hw_norm : ‖w‖ = 1 := by
    have hnp : ‖w‖ ^ e = 1 := by rw [← norm_pow, hw, norm_one]
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := pow_lt_pow_left₀ hlt (norm_nonneg _) he.ne'; simp at this; linarith
    · have := pow_lt_pow_left₀ hgt (by norm_num) he.ne'; simp at this; linarith
  have hw_exp : Complex.exp ((Complex.arg w : ℂ) * Complex.I) = w := by
    have := Complex.norm_mul_exp_arg_mul_I w
    rwa [hw_norm, Complex.ofReal_one, one_mul] at this
  have hexp1 : Complex.exp ((e : ℂ) * ((Complex.arg w : ℂ) * Complex.I)) = 1 := by
    rw [Complex.exp_nat_mul, hw_exp, hw]
  rw [Complex.exp_eq_one_iff] at hexp1
  rcases hexp1 with ⟨j, hj⟩
  set k : ℕ := (j % (e : ℤ)).toNat
  have hk_lt : k < e := by
    have h1 := Int.emod_lt_of_pos j (by exact_mod_cast he : (0 : ℤ) < (e : ℤ))
    have h2 := Int.emod_nonneg j (by exact_mod_cast he.ne' : (e : ℤ) ≠ 0)
    omega
  have hk_eq : (k : ℤ) = j % (e : ℤ) := by
    have h2 := Int.emod_nonneg j (by exact_mod_cast he.ne' : (e : ℤ) ≠ 0)
    dsimp [k]; omega
  have he_ne : (e : ℂ) ≠ 0 := by exact_mod_cast he.ne'
  have hpi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  have hk_exp : Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) / (e : ℝ))) = w := by
    rw [← hw_exp, Complex.exp_eq_exp_iff_exists_int]
    refine ⟨-(j / (e : ℤ)), ?_⟩
    have hdiv := Int.mul_ediv_add_emod j (e : ℤ)
    have hdivZ : (e : ℤ) * (j / (e : ℤ)) + (k : ℤ) = j := by rw [hk_eq]; exact hdiv
    have hdivC : (e : ℂ) * ((j / (e : ℤ) : ℤ) : ℂ) + (k : ℂ) = (j : ℂ) := by exact_mod_cast hdivZ
    have harg : (Complex.arg w : ℂ) * Complex.I = (j : ℂ) * (2 * Real.pi * Complex.I) / (e : ℂ) := by
      rw [eq_div_iff he_ne]; linear_combination hj
    rw [harg]
    have hk_sub : (k : ℂ) = (j : ℂ) - (e : ℂ) * ((j / (e : ℤ) : ℤ) : ℂ) := by
      linear_combination hdivC
    push_cast
    rw [hk_sub]
    field_simp [he_ne]
    ring
  refine ⟨k, ⟨hk_lt, hk_exp⟩, ?_⟩
  rintro k' ⟨hk'_lt, hk'_exp⟩
  have hcmp : Complex.exp (2 * Real.pi * Complex.I * ((k' : ℝ) / (e : ℝ))) =
      Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) / (e : ℝ))) := hk'_exp.trans hk_exp.symm
  rw [Complex.exp_eq_exp_iff_exists_int] at hcmp
  rcases hcmp with ⟨m, hm⟩
  have hmul : (2 * Real.pi * Complex.I : ℂ) * (((k' : ℝ) / (e : ℝ) : ℂ) - ((k : ℝ) / (e : ℝ) : ℂ)) =
      (2 * Real.pi * Complex.I : ℂ) * (m : ℂ) := by
    push_cast at hm ⊢; linear_combination hm
  have hsubC : (((k' : ℝ) / (e : ℝ) : ℂ) - ((k : ℝ) / (e : ℝ) : ℂ)) = (m : ℂ) :=
    mul_left_cancel₀ hpi_ne hmul
  have hsubR : ((k' : ℝ) - (k : ℝ)) / (e : ℝ) = (m : ℝ) := by
    have : ((k' : ℝ) / (e : ℝ) - (k : ℝ) / (e : ℝ)) = (m : ℝ) := by exact_mod_cast hsubC
    linarith [sub_div (k' : ℝ) (k : ℝ) (e : ℝ)]
  have hsubZ : (k' : ℤ) - (k : ℤ) = (e : ℤ) * m := by
    have heR : (e : ℝ) ≠ 0 := by exact_mod_cast he.ne'
    have : (k' : ℝ) - (k : ℝ) = (e : ℝ) * (m : ℝ) := by
      rw [div_eq_iff heR] at hsubR; linarith
    exact_mod_cast this
  have h1 : -((e : ℤ)) < (e : ℤ) * m := by omega
  have h2 : (e : ℤ) * m < (e : ℤ) := by omega
  have hm0 : m = 0 := by nlinarith
  rw [hm0, mul_zero] at hsubZ
  omega

lemma angle_eq_of_exp_eq {α β : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (h : Complex.exp (2 * Real.pi * Complex.I * (α : ℂ)) =
         Complex.exp (2 * Real.pi * Complex.I * (β : ℂ))) : α = β := by
  rw [Complex.exp_eq_exp_iff_exists_int] at h
  rcases h with ⟨m, hm⟩
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  have hmul : (2 * Real.pi * Complex.I : ℂ) * ((α : ℂ) - (β : ℂ)) =
      (2 * Real.pi * Complex.I : ℂ) * (m : ℂ) := by linear_combination hm
  have hsub : (α : ℝ) - (β : ℝ) = (m : ℝ) := by
    exact_mod_cast (mul_left_cancel₀ hpi hmul)
  have hm0 : m = 0 := by
    have h1 : (-1 : ℝ) < (m : ℝ) ∧ (m : ℝ) < 1 := ⟨by linarith, by linarith⟩
    have h2 : (-1 : ℤ) < m ∧ m < 1 := ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩
    omega
  rw [hm0, Int.cast_zero] at hsub; linarith

lemma norm_exp_I_sub_le (a b : ℝ) :
    ‖Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)‖ ≤ |a - b| := by
  have h1 : Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I) =
      Complex.exp ((b : ℂ) * Complex.I) * (Complex.exp (((a - b : ℝ) : ℂ) * Complex.I) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  -- ‖exp(i t) - 1‖ = |2 sin(t/2)| ≤ |t|
  set t : ℝ := a - b
  have hnorm_sq : ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ ^ 2 ≤ |t| ^ 2 := by
    have hre : (Complex.exp ((t : ℂ) * Complex.I) - 1).re = Real.cos t - 1 := by
      simp [Complex.exp_ofReal_mul_I_re]
    have him : (Complex.exp ((t : ℂ) * Complex.I) - 1).im = Real.sin t := by
      simp [Complex.exp_ofReal_mul_I_im]
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    have hcs : (Real.cos t - 1) * (Real.cos t - 1) + Real.sin t * Real.sin t = 2 - 2 * Real.cos t := by
      have := Real.cos_sq_add_sin_sq t
      nlinarith
    rw [hcs]
    have hcos : 1 - t ^ 2 / 2 ≤ Real.cos t := by
      have h := Real.one_sub_sq_div_two_le_cos (x := t)
      exact h
    rw [sq_abs]
    linarith
  nlinarith [norm_nonneg (Complex.exp ((t : ℂ) * Complex.I) - 1), abs_nonneg t]

lemma sum_range_exp_neg_eq_zero {m : ℤ} (hm : m ≠ 0) {K : ℕ} (hK : Int.natAbs m < K) :
    ∑ j ∈ Finset.range K,
      Complex.exp (-(((2 * Real.pi * (m : ℝ) * ((j : ℝ) / (K : ℝ)) : ℝ) : ℂ) * Complex.I)) = 0 := by
  set w : ℂ := Complex.exp (-(((2 * Real.pi * (m : ℝ) / (K : ℝ) : ℝ) : ℂ) * Complex.I))
  have hKpos : 0 < K := by omega
  have hgeom : ∑ j ∈ Finset.range K,
      Complex.exp (-(((2 * Real.pi * (m : ℝ) * ((j : ℝ) / (K : ℝ)) : ℝ) : ℂ) * Complex.I)) =
      ∑ j ∈ Finset.range K, w ^ j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp [w]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [hgeom]
  have hw_ne : w ≠ 1 := by
    intro h1
    dsimp [w] at h1
    rw [Complex.exp_eq_one_iff] at h1
    rcases h1 with ⟨r, hr⟩
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
    have hmul : (2 * Real.pi * Complex.I : ℂ) * (-((m : ℂ) / (K : ℂ))) =
        (2 * Real.pi * Complex.I : ℂ) * (r : ℂ) := by
      push_cast at hr; linear_combination hr
    have hdiv : -((m : ℝ) / (K : ℝ)) = (r : ℝ) := by exact_mod_cast (mul_left_cancel₀ hpi hmul)
    have hKR : (K : ℝ) ≠ 0 := by exact_mod_cast hKpos.ne'
    have hmZ : -m = (K : ℤ) * r := by
      have : -(m : ℝ) = (K : ℝ) * (r : ℝ) := by
        rw [← neg_div, div_eq_iff hKR] at hdiv; linarith
      exact_mod_cast this
    have h1 : -((K : ℤ)) < (K : ℤ) * r := by omega
    have h2 : (K : ℤ) * r < (K : ℤ) := by omega
    have hr0 : r = 0 := by nlinarith
    rw [hr0, mul_zero] at hmZ
    omega
  have hwK : w ^ K = 1 := by
    dsimp [w]; rw [← Complex.exp_nat_mul]
    have hK_ne : (K : ℂ) ≠ 0 := by exact_mod_cast hKpos.ne'
    have harg : (K : ℂ) * -(((2 * Real.pi * (m : ℝ) / (K : ℝ) : ℝ) : ℂ) * Complex.I) =
        ((-m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; field_simp [hK_ne]
    rw [harg, Complex.exp_int_mul_two_pi_mul_I]
  have hmul := geom_sum_mul w K
  rw [hwK, sub_self] at hmul
  exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hw_ne)

end
end ZS3Aux

namespace ZS3Aux

open scoped BigOperators Classical ComplexConjugate
open Finset Complex Real Filter Topology Set MeasureTheory

noncomputable section

def qStep (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if t < 1 then 10 * t ^ 3 - 15 * t ^ 4 + 6 * t ^ 5 else 1

def qStepD1 (t : ℝ) : ℝ :=
  if 0 < t ∧ t < 1 then 30 * t ^ 2 * (1 - t) ^ 2 else 0

def qStepD2 (t : ℝ) : ℝ :=
  if 0 < t ∧ t < 1 then 60 * t * (1 - t) * (1 - 2 * t) else 0

lemma qStep_of_le_zero {t : ℝ} (ht : t ≤ 0) : qStep t = 0 := by
  simp [qStep, ht]

lemma qStep_of_one_le {t : ℝ} (ht : 1 ≤ t) : qStep t = 1 := by
  have h1 : ¬ t ≤ 0 := by linarith only [ht]
  have h2 : ¬ t < 1 := by linarith only [ht]
  simp [qStep, h1, h2]

lemma qStep_of_mem_Ioo {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    qStep t = 10 * t ^ 3 - 15 * t ^ 4 + 6 * t ^ 5 := by
  have h0' : ¬ t ≤ 0 := by linarith only [h0]
  simp [qStep, h0', h1]

lemma qStep_nonneg (t : ℝ) : 0 ≤ qStep t := by
  unfold qStep
  split_ifs with h0 h1
  · exact le_rfl
  · have ht0 : 0 < t := lt_of_not_ge h0
    have hfac : 10 * t ^ 3 - 15 * t ^ 4 + 6 * t ^ 5 =
        t ^ 3 * (6 * (1 - t) ^ 2 + 3 * (1 - t) + 1) := by ring
    rw [hfac]
    have h1t : 0 < 1 - t := by linarith only [h1]
    positivity
  · norm_num

lemma qStep_le_one (t : ℝ) : qStep t ≤ 1 := by
  unfold qStep
  split_ifs with h0 h1
  · norm_num
  · have ht0 : 0 < t := lt_of_not_ge h0
    have h1t : 0 < 1 - t := by linarith only [h1]
    have hdiff : 1 - (10 * t ^ 3 - 15 * t ^ 4 + 6 * t ^ 5) =
        (1 - t) ^ 3 * (6 * t ^ 2 + 3 * t + 1) := by ring
    have hnn : 0 ≤ (1 - t) ^ 3 * (6 * t ^ 2 + 3 * t + 1) := by positivity
    linarith only [hdiff, hnn]
  · exact le_rfl

lemma qStep_one_sub (t : ℝ) : qStep (1 - t) = 1 - qStep t := by
  by_cases h0 : t ≤ 0
  · rw [qStep_of_le_zero h0, qStep_of_one_le (by linarith only [h0])]; ring
  · by_cases h1 : t < 1
    · have ht0 : 0 < t := lt_of_not_ge h0
      rw [qStep_of_mem_Ioo ht0 h1, qStep_of_mem_Ioo (by linarith only [h1]) (by linarith only [ht0])]
      ring
    · have ht1 : 1 ≤ t := le_of_not_gt h1
      rw [qStep_of_one_le ht1, qStep_of_le_zero (by linarith only [ht1])]; ring

lemma qStepD1_one_sub (t : ℝ) : qStepD1 (1 - t) = qStepD1 t := by
  unfold qStepD1
  by_cases h : 0 < t ∧ t < 1
  · have h' : 0 < 1 - t ∧ 1 - t < 1 := ⟨by linarith only [h.2], by linarith only [h.1]⟩
    rw [ite_eq_left h, ite_eq_left h']; ring
  · have h' : ¬ (0 < 1 - t ∧ 1 - t < 1) := fun ⟨a, b⟩ => h ⟨by linarith only [b], by linarith only [a]⟩
    rw [ite_eq_right h, ite_eq_right h']

lemma abs_qStepD1_le (t : ℝ) : |qStepD1 t| ≤ 30 := by
  unfold qStepD1
  split_ifs with h
  · have h1 : 0 ≤ t ^ 2 := sq_nonneg t
    have h2 : t ^ 2 ≤ 1 := by nlinarith only [h.1, h.2]
    have h3 : 0 ≤ (1 - t) ^ 2 := sq_nonneg (1 - t)
    have h4 : (1 - t) ^ 2 ≤ 1 := by nlinarith only [h.1, h.2]
    rw [abs_of_nonneg (by positivity)]
    nlinarith only [h1, h2, h3, h4]
  · norm_num

lemma abs_qStepD2_le (t : ℝ) : |qStepD2 t| ≤ 60 := by
  unfold qStepD2
  split_ifs with h
  · have h1 : 0 ≤ t * (1 - t) := by nlinarith only [h.1, h.2]
    have h2 : t * (1 - t) ≤ 1 := by nlinarith only [h.1, h.2]
    have h3 : |1 - 2 * t| ≤ 1 := by rw [abs_le]; constructor <;> linarith only [h.1, h.2]
    calc |60 * t * (1 - t) * (1 - 2 * t)|
        = (60 * (t * (1 - t))) * |1 - 2 * t| := by
          rw [show 60 * t * (1 - t) * (1 - 2 * t) = (60 * (t * (1 - t))) * (1 - 2 * t) by ring,
            abs_mul, abs_of_nonneg (by positivity)]
      _ ≤ (60 * 1) * 1 := mul_le_mul (by linarith only [h2]) h3 (abs_nonneg _) (by norm_num)
      _ = 60 := by ring
  · norm_num

private lemma hasDerivAt_zero_of_quad_bound {f : ℝ → ℝ} {C : ℝ} (hC : 0 < C)
    (hf0 : f 0 = 0) (hb : ∀ x : ℝ, |x| < 1 → |f x| ≤ C * |x| ^ 2) :
    HasDerivAt f 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) (lt_min zero_lt_one (div_pos hε hC))),
    self_mem_nhdsWithin] with x hx hxne
  have hx0 : x ≠ 0 := Set.mem_compl_singleton_iff.mp hxne
  have hxabs : |x| < min 1 (ε / C) := by simpa [Metric.mem_ball, Real.dist_eq] using hx
  have hx1 : |x| < 1 := lt_of_lt_of_le hxabs (min_le_left _ _)
  have hx2 : |x| < ε / C := lt_of_lt_of_le hxabs (min_le_right _ _)
  rw [Real.dist_eq, sub_zero, zero_add, hf0, sub_zero, smul_eq_mul, abs_mul, abs_inv]
  have h1 := hb x hx1
  have habs_pos : 0 < |x| := abs_pos.mpr hx0
  calc |x|⁻¹ * |f x| ≤ |x|⁻¹ * (C * |x| ^ 2) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr habs_pos.le)
    _ = C * |x| := by field_simp [habs_pos.ne']
    _ < C * (ε / C) := mul_lt_mul_of_pos_left hx2 hC
    _ = ε := mul_div_cancel₀ ε hC.ne'

lemma hasDerivAt_qStep (t : ℝ) : HasDerivAt qStep (qStepD1 t) t := by
  have hpoly : ∀ x : ℝ, HasDerivAt (fun u : ℝ => 10 * u ^ 3 - 15 * u ^ 4 + 6 * u ^ 5)
      (30 * x ^ 2 * (1 - x) ^ 2) x := fun x => by
    have h := (((hasDerivAt_pow 3 x).const_mul 10).fun_sub
      ((hasDerivAt_pow 4 x).const_mul 15)).fun_add ((hasDerivAt_pow 5 x).const_mul 6)
    convert h using 1; ring
  have hd_zero : HasDerivAt qStep 0 0 := by
    refine hasDerivAt_zero_of_quad_bound (C := 31) (by norm_num) (by simp [qStep]) fun x hx => ?_
    by_cases hle : x ≤ 0
    · rw [qStep_of_le_zero hle, abs_zero]; positivity
    · have hx0 : 0 < x := lt_of_not_ge hle
      have hx1 : x < 1 := (abs_lt.mp hx).2
      rw [qStep_of_mem_Ioo hx0 hx1, abs_of_nonneg (by
        have := qStep_nonneg x; rwa [qStep_of_mem_Ioo hx0 hx1] at this), abs_of_pos hx0]
      have hx3 : x ^ 3 ≤ x ^ 2 := by nlinarith only [hx0, hx1]
      have hx5 : x ^ 5 ≤ x ^ 2 := by
        have : x ^ 4 ≤ x ^ 2 := by nlinarith only [hx0, hx1, hx3]
        nlinarith only [hx0, hx1, this]
      have hx4 : 0 ≤ x ^ 4 := by positivity
      nlinarith only [hx3, hx5, hx4]
  by_cases hneg : t < 0
  · have hev : qStep =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hneg] with u hu
      exact qStep_of_le_zero (Set.mem_Iio.mp hu).le
    have hd0 : qStepD1 t = 0 := by unfold qStepD1; rw [ite_eq_right]; intro h; linarith only [h.1, hneg]
    rw [hd0]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · by_cases hpos : 1 < t
    · have hev : qStep =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hpos] with u hu
        exact qStep_of_one_le (Set.mem_Ioi.mp hu).le
      have hd0 : qStepD1 t = 0 := by unfold qStepD1; rw [ite_eq_right]; intro h; linarith only [h.2, hpos]
      rw [hd0]
      exact (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq hev
    · by_cases ht0 : t = 0
      · subst ht0; simpa [qStepD1] using hd_zero
      · by_cases ht1 : t = 1
        · subst ht1
          have hsub : HasDerivAt (fun u : ℝ => 1 - u) (-1) 1 := by
            simpa using (hasDerivAt_const (1 : ℝ) (1 : ℝ)).fun_sub (hasDerivAt_id (1 : ℝ))
          have hcomp : HasDerivAt (fun u : ℝ => 1 - qStep (1 - u)) 0 1 := by
            have hd0' : HasDerivAt qStep 0 (1 - 1) := by simpa using hd_zero
            have h1 : HasDerivAt (fun u : ℝ => qStep (1 - u)) (0 * (-1)) 1 := hd0'.comp (1 : ℝ) hsub
            simpa using (hasDerivAt_const (1 : ℝ) (1 : ℝ)).fun_sub h1
          have heq : (fun u : ℝ => 1 - qStep (1 - u)) = qStep := by
            ext u; rw [qStep_one_sub]; ring
          rw [heq] at hcomp
          simpa [qStepD1] using hcomp
        · have h0' : 0 < t := lt_of_le_of_ne (le_of_not_gt hneg) (Ne.symm ht0)
          have h1' : t < 1 := lt_of_le_of_ne (le_of_not_gt hpos) ht1
          have hev : qStep =ᶠ[𝓝 t] fun u => 10 * u ^ 3 - 15 * u ^ 4 + 6 * u ^ 5 := by
            filter_upwards [Ioo_mem_nhds h0' h1'] with u hu
            exact qStep_of_mem_Ioo hu.1 hu.2
          have hd1 : qStepD1 t = 30 * t ^ 2 * (1 - t) ^ 2 := by simp [qStepD1, h0', h1']
          rw [hd1]
          exact (hpoly t).congr_of_eventuallyEq hev

lemma hasDerivAt_qStepD1 (t : ℝ) : HasDerivAt qStepD1 (qStepD2 t) t := by
  have hpoly : ∀ x : ℝ, HasDerivAt (fun u : ℝ => 30 * u ^ 2 * (1 - u) ^ 2)
      (60 * x * (1 - x) * (1 - 2 * x)) x := fun x => by
    have h1 : HasDerivAt (fun u : ℝ => 30 * u ^ 2) (60 * x) x := by
      convert (hasDerivAt_pow 2 x).const_mul 30 using 1; ring
    have ha : HasDerivAt (fun u : ℝ => 1 - u) (-1) x := by
      simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)
    have h2 : HasDerivAt (fun u : ℝ => (1 - u) ^ 2) (-2 * (1 - x)) x := by
      convert ha.pow 2 using 1; norm_num
    convert h1.fun_mul h2 using 1; ring
  have hd_zero : HasDerivAt qStepD1 0 0 := by
    refine hasDerivAt_zero_of_quad_bound (C := 30) (by norm_num) (by simp [qStepD1]) fun x _ => ?_
    unfold qStepD1
    split_ifs with h
    · rw [abs_of_nonneg (by positivity), sq_abs]
      have h1 : (1 - x) ^ 2 ≤ 1 := by nlinarith only [h.1, h.2]
      nlinarith only [h1, sq_nonneg x]
    · rw [abs_zero]; positivity
  by_cases hneg : t < 0
  · have hev : qStepD1 =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hneg] with u hu
      have hu' : u < 0 := Set.mem_Iio.mp hu
      unfold qStepD1; rw [ite_eq_right]; intro h; linarith only [h.1, hu']
    have hd0 : qStepD2 t = 0 := by unfold qStepD2; rw [ite_eq_right]; intro h; linarith only [h.1, hneg]
    rw [hd0]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · by_cases hpos : 1 < t
    · have hev : qStepD1 =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hpos] with u hu
        have hu' : 1 < u := Set.mem_Ioi.mp hu
        unfold qStepD1; rw [ite_eq_right]; intro h; linarith only [h.2, hu']
      have hd0 : qStepD2 t = 0 := by unfold qStepD2; rw [ite_eq_right]; intro h; linarith only [h.2, hpos]
      rw [hd0]
      exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
    · by_cases ht0 : t = 0
      · subst ht0; simpa [qStepD2] using hd_zero
      · by_cases ht1 : t = 1
        · subst ht1
          have hsub : HasDerivAt (fun u : ℝ => 1 - u) (-1) 1 := by
            simpa using (hasDerivAt_const (1 : ℝ) (1 : ℝ)).fun_sub (hasDerivAt_id (1 : ℝ))
          have hcomp : HasDerivAt (fun u : ℝ => qStepD1 (1 - u)) 0 1 := by
            have hd0' : HasDerivAt qStepD1 0 (1 - 1) := by simpa using hd_zero
            simpa [Function.comp_def] using hd0'.comp (1 : ℝ) hsub
          have heq : (fun u : ℝ => qStepD1 (1 - u)) = qStepD1 := by ext u; exact qStepD1_one_sub u
          rw [heq] at hcomp
          simpa [qStepD2] using hcomp
        · have h0' : 0 < t := lt_of_le_of_ne (le_of_not_gt hneg) (Ne.symm ht0)
          have h1' : t < 1 := lt_of_le_of_ne (le_of_not_gt hpos) ht1
          have hev : qStepD1 =ᶠ[𝓝 t] fun u => 30 * u ^ 2 * (1 - u) ^ 2 := by
            filter_upwards [Ioo_mem_nhds h0' h1'] with u hu
            simp [qStepD1, hu.1, hu.2]
          have hd2 : qStepD2 t = 60 * t * (1 - t) * (1 - 2 * t) := by simp [qStepD2, h0', h1']
          rw [hd2]
          exact (hpoly t).congr_of_eventuallyEq hev

lemma continuous_qStep : Continuous qStep :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_qStep t).continuousAt

lemma continuous_qStepD1 : Continuous qStepD1 :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_qStepD1 t).continuousAt

lemma continuous_qStepD2 : Continuous qStepD2 := by
  have heq : qStepD2 = fun t =>
      let u := max 0 (min 1 t)
      60 * u * (1 - u) * (1 - 2 * u) := by
    ext t
    unfold qStepD2
    by_cases h0 : t ≤ 0
    · have hn : ¬ (0 < t ∧ t < 1) := fun h => by linarith only [h.1, h0]
      rw [ite_eq_right hn]
      have hm : min 1 t = t := min_eq_right (by linarith only [h0])
      have hM : max 0 (min 1 t) = 0 := by rw [hm]; exact max_eq_left h0
      simp [hM]
    · by_cases h1 : t < 1
      · have ht0 : 0 < t := lt_of_not_ge h0
        rw [ite_eq_left ⟨ht0, h1⟩]
        have hm : min 1 t = t := min_eq_right h1.le
        have hM : max 0 (min 1 t) = t := by rw [hm]; exact max_eq_right ht0.le
        simp [hM]
      · have hn : ¬ (0 < t ∧ t < 1) := fun h => h1 h.2
        rw [ite_eq_right hn]
        have ht1 : 1 ≤ t := le_of_not_gt h1
        have hm : min 1 t = 1 := min_eq_left ht1
        have hM : max 0 (min 1 t) = 1 := by rw [hm]; exact max_eq_right zero_le_one
        simp [hM]
  rw [heq]
  have hu : Continuous (fun t : ℝ => max (0 : ℝ) (min 1 t)) :=
    continuous_const.max (continuous_const.min continuous_id)
  fun_prop

def qEta (t : ℝ) : ℝ :=
  qStep (2 * t + 1 / 2) * (1 - qStep (2 * t - 3 / 2))

def qEtaD1 (t : ℝ) : ℝ :=
  2 * qStepD1 (2 * t + 1 / 2) * (1 - qStep (2 * t - 3 / 2)) -
    2 * qStep (2 * t + 1 / 2) * qStepD1 (2 * t - 3 / 2)

def qEtaD2 (t : ℝ) : ℝ :=
  4 * qStepD2 (2 * t + 1 / 2) * (1 - qStep (2 * t - 3 / 2)) -
    8 * qStepD1 (2 * t + 1 / 2) * qStepD1 (2 * t - 3 / 2) -
    4 * qStep (2 * t + 1 / 2) * qStepD2 (2 * t - 3 / 2)

lemma qEta_nonneg (t : ℝ) : 0 ≤ qEta t :=
  mul_nonneg (qStep_nonneg _) (sub_nonneg.mpr (qStep_le_one _))

lemma qEta_le_one (t : ℝ) : qEta t ≤ 1 := by
  have h1 := qStep_le_one (2 * t + 1 / 2)
  have h2 : 1 - qStep (2 * t - 3 / 2) ≤ 1 := by linarith only [qStep_nonneg (2 * t - 3 / 2)]
  have h3 := qStep_nonneg (2 * t + 1 / 2)
  have h4 : 0 ≤ 1 - qStep (2 * t - 3 / 2) := sub_nonneg.mpr (qStep_le_one _)
  unfold qEta; nlinarith only [h1, h2, h3, h4]

lemma qEta_eq_zero_of_le {t : ℝ} (ht : t ≤ -(1 / 4 : ℝ)) : qEta t = 0 := by
  unfold qEta; rw [qStep_of_le_zero (t := 2 * t + 1 / 2) (by linarith only [ht]), zero_mul]

lemma qEta_eq_zero_of_ge {t : ℝ} (ht : (5 / 4 : ℝ) ≤ t) : qEta t = 0 := by
  unfold qEta; rw [qStep_of_one_le (t := 2 * t - 3 / 2) (by linarith only [ht]), sub_self, mul_zero]

lemma qEta_sum_three {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    qEta (t - 1) + qEta t + qEta (t + 1) = 1 := by
  by_cases h1 : t < 1 / 4
  · rw [qEta_eq_zero_of_le (t := t - 1) (by linarith only [h1]), zero_add]
    unfold qEta
    rw [qStep_of_le_zero (t := 2 * t - 3 / 2) (by linarith only [h1]), sub_zero, mul_one,
      qStep_of_one_le (t := 2 * (t + 1) + 1 / 2) (by linarith only [ht0]), one_mul,
      show 2 * (t + 1) - 3 / 2 = 2 * t + 1 / 2 by ring]
    ring
  · by_cases h2 : t ≤ 3 / 4
    · rw [qEta_eq_zero_of_le (t := t - 1) (by linarith only [h2]),
        qEta_eq_zero_of_ge (t := t + 1) (by linarith only [h1]),
        zero_add, add_zero]
      unfold qEta
      rw [qStep_of_one_le (t := 2 * t + 1 / 2) (by linarith only [h1]),
        qStep_of_le_zero (t := 2 * t - 3 / 2) (by linarith only [h2])]
      ring
    · rw [qEta_eq_zero_of_ge (t := t + 1) (by linarith only [h2]), add_zero]
      unfold qEta
      rw [qStep_of_le_zero (t := 2 * (t - 1) - 3 / 2) (by linarith only [ht1]), sub_zero, mul_one,
        qStep_of_one_le (t := 2 * t + 1 / 2) (by linarith only [h2]), one_mul,
        show 2 * (t - 1) + 1 / 2 = 2 * t - 3 / 2 by ring]
      ring

lemma hasDerivAt_qEta (t : ℝ) : HasDerivAt qEta (qEtaD1 t) t := by
  have ha : HasDerivAt (fun u : ℝ => 2 * u + 1 / 2) 2 t := by
    simpa using ((hasDerivAt_id t).const_mul 2).add_const (1 / 2 : ℝ)
  have hb : HasDerivAt (fun u : ℝ => 2 * u - 3 / 2) 2 t := by
    simpa using ((hasDerivAt_id t).const_mul 2).sub_const (3 / 2 : ℝ)
  have h1 : HasDerivAt (fun u : ℝ => qStep (2 * u + 1 / 2)) (qStepD1 (2 * t + 1 / 2) * 2) t :=
    (hasDerivAt_qStep _).comp t ha
  have h2 : HasDerivAt (fun u : ℝ => 1 - qStep (2 * u - 3 / 2)) (-(qStepD1 (2 * t - 3 / 2) * 2)) t := by
    simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_qStep _).comp t hb)
  have hm := h1.fun_mul h2
  change HasDerivAt qEta _ t at hm
  convert hm using 1
  unfold qEtaD1; ring

lemma hasDerivAt_qEtaD1 (t : ℝ) : HasDerivAt qEtaD1 (qEtaD2 t) t := by
  have ha : HasDerivAt (fun u : ℝ => 2 * u + 1 / 2) 2 t := by
    simpa using ((hasDerivAt_id t).const_mul 2).add_const (1 / 2 : ℝ)
  have hb : HasDerivAt (fun u : ℝ => 2 * u - 3 / 2) 2 t := by
    simpa using ((hasDerivAt_id t).const_mul 2).sub_const (3 / 2 : ℝ)
  have h1a : HasDerivAt (fun u : ℝ => 2 * qStepD1 (2 * u + 1 / 2)) (2 * (qStepD2 (2 * t + 1 / 2) * 2)) t :=
    ((hasDerivAt_qStepD1 _).comp t ha).const_mul 2
  have h1b : HasDerivAt (fun u : ℝ => 1 - qStep (2 * u - 3 / 2)) (-(qStepD1 (2 * t - 3 / 2) * 2)) t := by
    simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_qStep _).comp t hb)
  have h2a : HasDerivAt (fun u : ℝ => 2 * qStep (2 * u + 1 / 2)) (2 * (qStepD1 (2 * t + 1 / 2) * 2)) t :=
    ((hasDerivAt_qStep _).comp t ha).const_mul 2
  have h2b : HasDerivAt (fun u : ℝ => qStepD1 (2 * u - 3 / 2)) (qStepD2 (2 * t - 3 / 2) * 2) t :=
    (hasDerivAt_qStepD1 _).comp t hb
  have hm := (h1a.fun_mul h1b).fun_sub (h2a.fun_mul h2b)
  change HasDerivAt qEtaD1 _ t at hm
  convert hm using 1
  unfold qEtaD2; ring

lemma continuous_qEta : Continuous qEta :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_qEta t).continuousAt

lemma continuous_qEtaD1 : Continuous qEtaD1 :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_qEtaD1 t).continuousAt

lemma continuous_qEtaD2 : Continuous qEtaD2 := by
  unfold qEtaD2
  have h1 : Continuous (fun t : ℝ => qStepD2 (2 * t + 1 / 2)) :=
    continuous_qStepD2.comp (by fun_prop)
  have h2 : Continuous (fun t : ℝ => 1 - qStep (2 * t - 3 / 2)) :=
    continuous_const.sub (continuous_qStep.comp (by fun_prop))
  have h3 : Continuous (fun t : ℝ => qStepD1 (2 * t + 1 / 2)) :=
    continuous_qStepD1.comp (by fun_prop)
  have h4 : Continuous (fun t : ℝ => qStepD1 (2 * t - 3 / 2)) :=
    continuous_qStepD1.comp (by fun_prop)
  have h5 : Continuous (fun t : ℝ => qStep (2 * t + 1 / 2)) :=
    continuous_qStep.comp (by fun_prop)
  have h6 : Continuous (fun t : ℝ => qStepD2 (2 * t - 3 / 2)) :=
    continuous_qStepD2.comp (by fun_prop)
  fun_prop

lemma abs_qEtaD1_le (t : ℝ) : |qEtaD1 t| ≤ 120 := by
  unfold qEtaD1
  have h1 := abs_qStepD1_le (2 * t + 1 / 2)
  have h2 := abs_qStepD1_le (2 * t - 3 / 2)
  have h3 : |1 - qStep (2 * t - 3 / 2)| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (qStep_le_one _))]
    linarith only [qStep_nonneg (2 * t - 3 / 2)]
  have h4 : |qStep (2 * t + 1 / 2)| ≤ 1 := by
    rw [abs_of_nonneg (qStep_nonneg _)]; exact qStep_le_one _
  calc |2 * qStepD1 (2 * t + 1 / 2) * (1 - qStep (2 * t - 3 / 2)) -
          2 * qStep (2 * t + 1 / 2) * qStepD1 (2 * t - 3 / 2)|
      ≤ |2 * qStepD1 (2 * t + 1 / 2) * (1 - qStep (2 * t - 3 / 2))| +
          |2 * qStep (2 * t + 1 / 2) * qStepD1 (2 * t - 3 / 2)| := abs_sub _ _
    _ = 2 * |qStepD1 (2 * t + 1 / 2)| * |1 - qStep (2 * t - 3 / 2)| +
          2 * |qStep (2 * t + 1 / 2)| * |qStepD1 (2 * t - 3 / 2)| := by
          simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    _ ≤ 2 * 30 * 1 + 2 * 1 * 30 := by
          have ha : 2 * |qStepD1 (2 * t + 1 / 2)| * |1 - qStep (2 * t - 3 / 2)| ≤ 2 * 30 * 1 :=
            mul_le_mul (by linarith only [h1]) h3 (abs_nonneg _) (by norm_num)
          have hb : 2 * |qStep (2 * t + 1 / 2)| * |qStepD1 (2 * t - 3 / 2)| ≤ 2 * 1 * 30 :=
            mul_le_mul (by linarith only [h4]) h2 (abs_nonneg _) (by norm_num)
          linarith only [ha, hb]
    _ = 120 := by norm_num

lemma abs_qEtaD2_le (t : ℝ) : |qEtaD2 t| ≤ 8000 := by
  unfold qEtaD2
  have h1 := abs_qStepD2_le (2 * t + 1 / 2)
  have h2 := abs_qStepD2_le (2 * t - 3 / 2)
  have h3 := abs_qStepD1_le (2 * t + 1 / 2)
  have h4 := abs_qStepD1_le (2 * t - 3 / 2)
  have h5 : |1 - qStep (2 * t - 3 / 2)| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (qStep_le_one _))]
    linarith only [qStep_nonneg (2 * t - 3 / 2)]
  have h6 : |qStep (2 * t + 1 / 2)| ≤ 1 := by
    rw [abs_of_nonneg (qStep_nonneg _)]; exact qStep_le_one _
  have ha : |4 * qStepD2 (2 * t + 1 / 2) * (1 - qStep (2 * t - 3 / 2))| ≤ 240 := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have h1' : 4 * |qStepD2 (2 * t + 1 / 2)| ≤ 240 := by linarith only [h1]
    exact (mul_le_mul h1' h5 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hb : |8 * qStepD1 (2 * t + 1 / 2) * qStepD1 (2 * t - 3 / 2)| ≤ 7200 := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    have h3' : 8 * |qStepD1 (2 * t + 1 / 2)| ≤ 240 := by linarith only [h3]
    exact (mul_le_mul h3' h4 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hc : |4 * qStep (2 * t + 1 / 2) * qStepD2 (2 * t - 3 / 2)| ≤ 240 := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have h6' : 4 * |qStep (2 * t + 1 / 2)| ≤ 4 := by linarith only [h6]
    exact (mul_le_mul h6' h2 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have htri1 := abs_sub (4 * qStepD2 (2 * t + 1 / 2) * (1 - qStep (2 * t - 3 / 2)) -
      8 * qStepD1 (2 * t + 1 / 2) * qStepD1 (2 * t - 3 / 2))
    (4 * qStep (2 * t + 1 / 2) * qStepD2 (2 * t - 3 / 2))
  have htri2 := abs_sub (4 * qStepD2 (2 * t + 1 / 2) * (1 - qStep (2 * t - 3 / 2)))
    (8 * qStepD1 (2 * t + 1 / 2) * qStepD1 (2 * t - 3 / 2))
  linarith only [htri1, htri2, ha, hb, hc]

lemma norm_second_diff_le {g g' g'' : ℝ → ℂ} {α M : ℝ} (hM : 0 ≤ M)
    (hd1 : ∀ t, HasDerivAt g (g' t) t) (hd2 : ∀ t, HasDerivAt g' (g'' t) t)
    (hc1 : Continuous g')
    (hb : ∀ t, min 0 (min 1 α) ≤ t → t ≤ max 0 (max 1 α) → ‖g'' t‖ ≤ M) :
    ‖g α - g 0 - (α : ℂ) * (g 1 - g 0)‖ ≤ |α| * (|α| + 1) * M := by
  have hint1 : ∫ u in (0 : ℝ)..1, g' u = g 1 - g 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd1 t)
      (hc1.intervalIntegrable 0 1)
  have hint_a : (α : ℂ) * ∫ u in (0 : ℝ)..1, g' (α * u) = g α - g 0 := by
    have hd : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ => g (α * x)) ((α : ℂ) * g' (α * u)) u := fun u _ => by
      have hm : HasDerivAt (fun x : ℝ => α * x) α u := by
        simpa using (hasDerivAt_id u).const_mul α
      have hcomp := (hd1 (α * u)).scomp u hm
      simpa [Function.comp_def, Complex.real_smul] using hcomp
    have hc : Continuous (fun u : ℝ => (α : ℂ) * g' (α * u)) :=
      continuous_const.mul (hc1.comp (continuous_const.mul continuous_id))
    have hftc : ∫ u in (0 : ℝ)..1, (α : ℂ) * g' (α * u) = g α - g 0 := by
      simpa [mul_one, mul_zero] using
        intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 1)
    rwa [intervalIntegral.integral_const_mul] at hftc
  have hdiff : g α - g 0 - (α : ℂ) * (g 1 - g 0) =
      (α : ℂ) * ∫ u in (0 : ℝ)..1, (g' (α * u) - g' u) := by
    have hc_a : Continuous (fun u : ℝ => g' (α * u)) :=
      hc1.comp (continuous_const.mul continuous_id)
    have hsub := intervalIntegral.integral_sub
      (hc_a.intervalIntegrable (μ := volume) 0 1) (hc1.intervalIntegrable (μ := volume) 0 1)
    change ∫ u in (0 : ℝ)..1, (g' (α * u) - g' u) =
        (∫ u in (0 : ℝ)..1, g' (α * u)) - (∫ u in (0 : ℝ)..1, g' u) at hsub
    rw [hsub, mul_sub (α : ℂ) (∫ u in (0 : ℝ)..1, g' (α * u)), hint_a, hint1]
  rw [hdiff, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  set lo : ℝ := min 0 (min 1 α)
  set hi : ℝ := max 0 (max 1 α)
  have hS : Convex ℝ (Set.Icc lo hi) := convex_Icc lo hi
  have hmem_Icc : ∀ u ∈ Set.Icc (0 : ℝ) 1, u ∈ Set.Icc lo hi ∧ α * u ∈ Set.Icc lo hi := by
    intro u ⟨hu0, hu1⟩
    constructor
    · refine ⟨(min_le_left _ _).trans hu0, hu1.trans ((le_max_left 1 α).trans (le_max_right 0 _))⟩
    · constructor
      · by_cases hα : 0 ≤ α
        · exact (min_le_left _ _).trans (mul_nonneg hα hu0)
        · have hα' : α ≤ 0 := le_of_not_ge hα
          have h1 : α ≤ α * u := by nlinarith only [hα', hu1]
          exact ((min_le_right 0 _).trans (min_le_right 1 α)).trans h1
      · by_cases hα : 0 ≤ α
        · have h1 : α * u ≤ α := by nlinarith only [hα, hu1]
          exact h1.trans ((le_max_right 1 α).trans (le_max_right 0 _))
        · have hα' : α ≤ 0 := le_of_not_ge hα
          exact (mul_nonpos_of_nonpos_of_nonneg hα' hu0).trans (le_max_left _ _)
  have hint_bnd : ‖∫ u in (0 : ℝ)..1, (g' (α * u) - g' u)‖ ≤ (|α| + 1) * M := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := (|α| + 1) * M) (f := fun u => g' (α * u) - g' u) fun u hu => by
        rw [Set.uIoc_of_le zero_le_one] at hu
        have huIcc : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
        obtain ⟨huS, hauS⟩ := hmem_Icc u huIcc
        have hlip := Convex.norm_image_sub_le_of_norm_deriv_le (f := g') (s := Set.Icc lo hi)
          (fun t _ => (hd2 t).differentiableAt)
          (fun t ht => by rw [(hd2 t).deriv]; exact hb t ht.1 ht.2)
          hS huS hauS
        have habs : ‖α * u - u‖ ≤ |α| + 1 := by
          rw [Real.norm_eq_abs, show α * u - u = (α - 1) * u by ring, abs_mul,
            abs_of_nonneg huIcc.1]
          calc |α - 1| * u ≤ |α - 1| * 1 := mul_le_mul_of_nonneg_left huIcc.2 (abs_nonneg _)
            _ = |α - 1| := mul_one _
            _ ≤ |α| + |1| := abs_sub α 1
            _ = |α| + 1 := by simp
        calc ‖g' (α * u) - g' u‖ ≤ M * ‖α * u - u‖ := hlip
          _ ≤ M * (|α| + 1) := mul_le_mul_of_nonneg_left habs hM
          _ = (|α| + 1) * M := by ring
    simpa only [sub_zero, abs_one, mul_one] using hnorm
  calc |α| * ‖∫ u in (0 : ℝ)..1, (g' (α * u) - g' u)‖
      ≤ |α| * ((|α| + 1) * M) := mul_le_mul_of_nonneg_left hint_bnd (abs_nonneg α)
    _ = |α| * (|α| + 1) * M := by ring

lemma summable_int_sq_rpow {p : ℝ} (hp : 1 < p) :
    Summable (fun a : ℤ => ((1 : ℝ) + (a : ℝ) ^ 2) ^ (-(p / 2))) := by
  have hnat : Summable (fun n : ℕ => ((1 : ℝ) + (n : ℝ) ^ 2) ^ (-(p / 2))) := by
    have hp_sum : Summable (fun n : ℕ => (n : ℝ) ^ (-p)) := by
      simpa [Real.rpow_neg (Nat.cast_nonneg _)] using Real.summable_nat_rpow_inv.mpr hp
    refine Summable.of_nonneg_of_le (fun _ => Real.rpow_nonneg (by positivity) _) ?_
      (hp_sum.add (summable_of_ne_finset_zero (s := {0}) (f := fun n : ℕ => if n = 0 then (1 : ℝ) else 0)
        (fun n hn => by simp [Finset.mem_singleton.not.mp hn])))
    intro n
    by_cases hn : n = 0
    · subst hn; simp; exact Real.rpow_nonneg le_rfl _
    · simp only [ite_eq_right hn, add_zero]
      have hn1 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hle : ((n : ℝ) ^ 2) ≤ 1 + (n : ℝ) ^ 2 := by linarith only
      have hpow : ((1 : ℝ) + (n : ℝ) ^ 2) ^ (-(p / 2)) ≤ ((n : ℝ) ^ 2) ^ (-(p / 2)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hle (by linarith only [hp])
      have heq : ((n : ℝ) ^ 2) ^ (-(p / 2)) = (n : ℝ) ^ (-p) := by
        rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_mul hn1.le]
        congr 1; push_cast; ring
      exact hpow.trans_eq heq
  refine (summable_int_iff_summable_nat_and_neg (f := fun a : ℤ =>
    ((1 : ℝ) + (a : ℝ) ^ 2) ^ (-(p / 2)))).mpr ⟨?_, ?_⟩
  · simpa using hnat
  · simpa using hnat

set_option maxHeartbeats 400000 in
lemma summable_int_pair_sq_rpow {σ : ℝ} (hσ : 0 < σ) :
    Summable (fun p : ℤ × ℤ => ((1 : ℝ) + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ^ (-(σ + 1))) := by
  have h1 := summable_int_sq_rpow (p := σ + 1) (by linarith only [hσ])
  have hprod : Summable (fun p : ℤ × ℤ =>
      ((1 : ℝ) + (p.1 : ℝ) ^ 2) ^ (-((σ + 1) / 2)) *
        ((1 : ℝ) + (p.2 : ℝ) ^ 2) ^ (-((σ + 1) / 2))) :=
    h1.mul_of_nonneg h1 (fun a => Real.rpow_nonneg (by linarith only [sq_nonneg (a : ℝ)]) _)
      (fun a => Real.rpow_nonneg (by linarith only [sq_nonneg (a : ℝ)]) _)
  refine Summable.of_nonneg_of_le (fun p => Real.rpow_nonneg (by linarith only [sq_nonneg (p.1 : ℝ), sq_nonneg (p.2 : ℝ)]) _) (fun p => ?_) hprod
  have hpos1 : (0 : ℝ) < 1 + (p.1 : ℝ) ^ 2 := by linarith only [sq_nonneg (p.1 : ℝ)]
  have hpos2 : (0 : ℝ) < 1 + (p.2 : ℝ) ^ 2 := by linarith only [sq_nonneg (p.2 : ℝ)]
  have hpos12 : (0 : ℝ) < 1 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 := by
    linarith only [sq_nonneg (p.1 : ℝ), sq_nonneg (p.2 : ℝ)]
  have hsq : (1 + (p.1 : ℝ) ^ 2) * (1 + (p.2 : ℝ) ^ 2) ≤ (1 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ^ 2 := by
    have ha : 0 ≤ (p.1 : ℝ) ^ 2 := sq_nonneg _
    have hb : 0 ≤ (p.2 : ℝ) ^ 2 := sq_nonneg _
    nlinarith only [ha, hb]
  have hpow : ((1 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ^ 2) ^ (-((σ + 1) / 2)) ≤
      ((1 + (p.1 : ℝ) ^ 2) * (1 + (p.2 : ℝ) ^ 2)) ^ (-((σ + 1) / 2)) :=
    Real.rpow_le_rpow_of_nonpos (mul_pos hpos1 hpos2) hsq (by linarith only [hσ])
  have hlhs : ((1 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ^ 2) ^ (-((σ + 1) / 2)) =
      (1 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ^ (-(σ + 1)) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hpos12.le]; congr 1; push_cast; ring
  rw [hlhs, Real.mul_rpow hpos1.le hpos2.le] at hpow
  exact hpow

end
end ZS3Aux
