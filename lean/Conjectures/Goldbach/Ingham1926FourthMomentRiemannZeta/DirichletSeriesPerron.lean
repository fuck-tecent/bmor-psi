import Conjectures.Goldbach.Ingham1926FourthMomentRiemannZeta.DirichletSeriesConvergence
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/- Adapted from AnalyticNumberTheory.DirichletSeries.Perron, lixiang90 and contributors, Apache 2.0. -/
open Complex Filter MeasureTheory Topology

namespace AnalyticNumberTheory.DirichletSeries

noncomputable def dirichletContourIntegral (a : ℕ → ℂ) (x c T : ℝ) : ℂ :=
  (1 / (2 * Real.pi : ℂ)) *
    ∫ t in (-T)..T, LSeries a ((c : ℂ) + (t : ℂ) * I) * (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) /
      ((c : ℂ) + (t : ℂ) * I)

theorem dirichletContourIntegral_eq_div_two_pi_mul_I (a : ℕ → ℂ) (x c T : ℝ) :
    (1 / (2 * Real.pi * I)) *
        (I * ∫ t in (-T)..T,
          LSeries a ((c : ℂ) + (t : ℂ) * I) * (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) /
            ((c : ℂ) + (t : ℂ) * I)) =
      dirichletContourIntegral a x c T := by
  rw [dirichletContourIntegral]
  field_simp [Complex.I_ne_zero]

private theorem norm_LSeries_term_le_of_re_le_re {a : ℕ → ℂ} {s₁ s₂ : ℂ}
    (h : s₁.re ≤ s₂.re) (n : ℕ) : ‖LSeries.term a s₂ n‖ ≤ ‖LSeries.term a s₁ n‖ := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term_zero]
  · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, norm_div, norm_div,
      Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
      Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
    have hpow : (n : ℝ) ^ s₁.re ≤ (n : ℝ) ^ s₂.re :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.pos_of_ne_zero hn) h
    have hpos : 0 < (n : ℝ) ^ s₁.re :=
      Real.rpow_pos_of_pos (by exact_mod_cast Nat.pos_of_ne_zero hn) _
    exact div_le_div_of_nonneg_left (norm_nonneg _) hpos hpow

private theorem continuous_LSeries_vertical {a : ℕ → ℂ} {c : ℝ}
    (ha : LSeriesSummable a (c : ℂ)) :
    Continuous fun t : ℝ ↦ LSeries a ((c : ℂ) + (t : ℂ) * I) := by
  have hu : UniformCauchySeqOn (fun N z ↦ ∑ n ∈ Finset.range N, LSeries.term a z n)
      atTop {z : ℂ | c ≤ z.re} := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    have hcauchy : CauchySeq (fun N ↦ ∑ n ∈ Finset.range N, ‖LSeries.term a (c : ℂ) n‖) :=
      ha.norm.hasSum.tendsto_sum_nat.cauchySeq
    obtain ⟨N₀, hN₀⟩ := (Metric.cauchySeq_iff.mp hcauchy) ε hε
    refine ⟨N₀, fun m hm n hn z hz ↦ ?_⟩
    wlog hmn : m ≤ n generalizing m n
    · rw [dist_comm]
      exact this n hn m hm (le_of_not_ge hmn)
    rw [dist_comm, dist_eq_norm]
    have hsplit :
        (∑ k ∈ Finset.range n, LSeries.term a z k) - (∑ k ∈ Finset.range m, LSeries.term a z k) =
          ∑ k ∈ Finset.Ico m n, LSeries.term a z k :=
      (Finset.sum_Ico_eq_sub _ hmn).symm
    have hsplit_norm :
        (∑ k ∈ Finset.range n, ‖LSeries.term a (c : ℂ) k‖) -
            (∑ k ∈ Finset.range m, ‖LSeries.term a (c : ℂ) k‖) =
          ∑ k ∈ Finset.Ico m n, ‖LSeries.term a (c : ℂ) k‖ :=
      (Finset.sum_Ico_eq_sub _ hmn).symm
    rw [hsplit]
    have hsum_le :
        ‖∑ k ∈ Finset.Ico m n, LSeries.term a z k‖ ≤
          ∑ k ∈ Finset.Ico m n, ‖LSeries.term a (c : ℂ) k‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦
        norm_LSeries_term_le_of_re_le_re (by simpa using hz) k)
    have hlt := hN₀ n hn m hm
    rw [Real.dist_eq, hsplit_norm, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)] at hlt
    exact hsum_le.trans_lt hlt
  have htu : TendstoUniformlyOn (fun N z ↦ ∑ n ∈ Finset.range N, LSeries.term a z n)
      (LSeries a) atTop {z : ℂ | c ≤ z.re} := by
    refine hu.tendstoUniformlyOn_of_tendsto fun z hz ↦ ?_
    have hz_sum : LSeriesSummable a z := ha.of_re_le_re (by simpa using hz)
    exact hz_sum.hasSum.tendsto_sum_nat
  have htu_t : TendstoUniformlyOn
      (fun N (t : ℝ) ↦ ∑ n ∈ Finset.range N, LSeries.term a ((c : ℂ) + (t : ℂ) * I) n)
      (fun t : ℝ ↦ LSeries a ((c : ℂ) + (t : ℂ) * I)) atTop Set.univ := by
    refine (htu.comp (fun t : ℝ ↦ (c : ℂ) + (t : ℂ) * I)).mono fun t _ ↦ ?_
    simp
  have hcont_on : ContinuousOn (fun t : ℝ ↦ LSeries a ((c : ℂ) + (t : ℂ) * I)) Set.univ := by
    refine htu_t.continuousOn (Eventually.of_forall fun N ↦ ?_).frequently
    have hcont_term : ∀ n : ℕ, Continuous fun t : ℝ ↦ LSeries.term a ((c : ℂ) + (t : ℂ) * I) n := by
      intro n
      rcases eq_or_ne n 0 with rfl | hn
      · simp only [LSeries.term_zero]
        exact continuous_const
      · have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
        have hfun : (fun t : ℝ ↦ LSeries.term a ((c : ℂ) + (t : ℂ) * I) n) =
            fun t : ℝ ↦ a n * Complex.exp (-Complex.log (n : ℂ) * ((c : ℂ) + (t : ℂ) * I)) := by
          funext t
          rw [LSeries.term_of_ne_zero hn, div_eq_mul_inv, ← Complex.cpow_neg,
            Complex.cpow_def_of_ne_zero hn0]
          ring_nf
        rw [hfun]
        exact continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))))
    refine Continuous.continuousOn ?_
    induction N with
    | zero => simpa using continuous_const
    | succ N ih =>
      have hfun : (fun t : ℝ ↦ ∑ n ∈ Finset.range (N + 1),
            LSeries.term a ((c : ℂ) + (t : ℂ) * I) n) =
          fun t : ℝ ↦ (∑ n ∈ Finset.range N, LSeries.term a ((c : ℂ) + (t : ℂ) * I) n) +
            LSeries.term a ((c : ℂ) + (t : ℂ) * I) N := by
        funext t
        exact Finset.sum_range_succ _ N
      rw [hfun]
      exact ih.add (hcont_term N)
  exact continuousOn_univ.mp hcont_on

end AnalyticNumberTheory.DirichletSeries
