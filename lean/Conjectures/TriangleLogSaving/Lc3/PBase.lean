import Mathlib
import Conjectures.Goldbach.GrhProgressionError

noncomputable section
namespace TwP
open Complex MeasureTheory Set Filter Goldbach GoldbachSmoothing
open scoped Topology

variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

def twist (t : ℝ) := (1/2:ℂ) - (t:ℂ) * I

def a (t : ℝ) (n : ℕ) := twistedCoefficient χ n / (n:ℂ) ^ twist t

def ff (N : ℕ) (t : ℝ) (s : ℂ) :=
  -logDeriv (regularizedL χ) (twist t + s) * kernel N 1 s

lemma re_twist (t : ℝ) : (twist t).re = 1/2 := by simp [twist]
lemma im_twist (t : ℝ) : (twist t).im = -t := by simp [twist]

omit [NeZero q] in
lemma aterm (t : ℝ) (s : ℂ) (n : ℕ) :
    LSeries.term (a χ t) s n = LSeries.term (twistedCoefficient χ) (twist t + s) n := by
  by_cases hn : n = 0
  · simp [hn]
  rw [LSeries.term_of_ne_zero hn,LSeries.term_of_ne_zero hn,
    Complex.cpow_add _ _ (by exact_mod_cast hn : (n:ℂ)≠0)]
  unfold a; rw [div_div]

omit [NeZero q] in
lemma abs_a (t : ℝ) :
    Summable fun n => ‖LSeries.term (a χ t) (((3/2:ℝ):ℂ)) n‖ := by
  simp_rw [aterm]
  apply summable_norm_iff.mpr
  exact χ.LSeriesSummable_twist_vonMangoldt (by rw [add_re,re_twist]; norm_num)

lemma eval_a (hχ : χ ≠ 1) (t : ℝ) (u : ℝ) :
    LSeries (a χ t) (((3/2:ℝ):ℂ) + u*I) =
      -logDeriv (regularizedL χ) (twist t + (((3/2:ℝ):ℂ)+u*I)) := by
  have h : regularizedL χ = DirichletCharacter.LFunction χ := by
    simp [regularizedL, hχ]
  rw [h,← LSeries_twistedCoefficient_eq χ (by simp [re_twist]; norm_num :
            1 < (twist t + (((3/2:ℝ):ℂ)+u*I)).re)]
  unfold LSeries
  simp_rw [aterm]

lemma exact_cut (hχ : χ ≠ 1) (N : ℕ) (hN : 0<N) (t : ℝ) :
    (∑ n ∈ Finset.range (N+1), a χ t n) =
      (1 / (2 * Real.pi)) • (∫ u : ℝ, ff χ N t (((3/2:ℝ):ℂ) + u*I)) := by
  have h := cutoff_tsum_eq_vertical (a χ t) (by simp [a, twistedCoefficient_zero])
    (show 0 < (N:ℝ) by positivity) (show 0 < (1:ℝ) by norm_num)
    (by norm_num : (0:ℝ) < 3/2) (abs_a χ t)
  simp_rw [eval_a χ hχ] at h
  unfold ff
  rw [← h, tsum_eq_sum _ (s:=Finset.range (N+1))]
  · refine Finset.sum_congr rfl fun n hn => ?_
    rw [cutoff_eq_one one_pos (by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hn)),mul_one]
  · intro n hn
    rw [cutoff_eq_zero zero_le_one (by exact_mod_cast not_lt.mp (mt Finset.mem_range.mpr hn)),
      mul_zero]

lemma ff_int (hχ : χ ≠ 1) (N : ℕ) (hN : 0<N) (t : ℝ) :
    Integrable (fun u : ℝ => ff χ N t (((3/2:ℝ):ℂ) + u*I)) := by
  have h := integrable_LSeries_mul_kernel (a χ t) (show 0 < (N:ℝ) by positivity)
    (show 0 < (1:ℝ) by norm_num) (by norm_num : (0:ℝ) < 3/2) (abs_a χ t)
  simp_rw [eval_a χ hχ] at h
  exact h

lemma ff_ana (N : ℕ) (hN : 0<N) (t : ℝ) (hg : GRH) (s : ℂ) (hs : 0 < s.re) :
    AnalyticAt ℂ (ff χ N t) s := by
  have hn : regularizedL χ (twist t + s) ≠ 0 := by
    intro h
    have he := regularizedL_zero_line χ hg (by rw [add_re,re_twist]; linarith) h
    rw [add_re,re_twist] at he
    linarith
  have hd := analytic_regularizedL χ (twist t + s) (mem_univ _)
  have hlog : AnalyticAt ℂ (logDeriv (regularizedL χ)) (twist t + s) :=
    hd.deriv.div hd hn
  exact ((hlog.comp (analyticAt_const.add analyticAt_id)).neg).mul
    (kernel_analytic (by positivity : 0 < (N:ℝ)) one_pos s hs)

end TwP
end
