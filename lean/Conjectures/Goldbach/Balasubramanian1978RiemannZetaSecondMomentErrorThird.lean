import Mathlib
import Conjectures.Goldbach.Balasubramanian1978RiemannZetaSecondMomentErrorThird.SmoothedSecondMoment

/- Source: Google DeepMind PaperLib and TauCetiProject TauCeti.
Pinned revisions: 73c76b4ba5589d4214cc55baeacc7d3984d29c86 and d91980bdc255e6e50506be147ad9bcb88eb9fcc0.
Selected arguments were reorganized for this proof; the governing license is Apache-2.0.
A copy of the license accompanies the submission in the Git commit and at:
https://raw.githubusercontent.com/google-deepmind/formal-papers/73c76b4ba5589d4214cc55baeacc7d3984d29c86/LICENSE
https://raw.githubusercontent.com/TauCetiProject/TauCeti/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/LICENSE
-/

open Filter MeasureTheory
open scoped Topology Asymptotics

namespace BalasubramanianEstimate

theorem extend_bound {f : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hf : ContinuousOn f (Set.Ici 2))
    (hasymp : f =O[atTop] (fun T : ℝ => T ^ a)) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T → |f T| ≤ C * T ^ a := by
  obtain ⟨c, hc⟩ := hasymp
  obtain ⟨R, hR⟩ := eventually_atTop.1 hc.bound
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc 2 (max 2 R)) (hf.mono fun _ hx => hx.1)
  let C := |c| + |B| + 1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro T hT
  have hpow : 1 ≤ T ^ a := Real.one_le_rpow (by linarith) ha
  by_cases hRT : R ≤ T
  · have h := hR T hRT
    simp only [Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans hpow)] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith [le_abs_self c, abs_nonneg B])
      (zero_le_one.trans hpow))
  · have h := hB T ⟨hT, le_trans (le_of_not_ge hRT) (le_max_right _ _)⟩
    rw [Real.norm_eq_abs] at h
    exact h.trans ((show B ≤ C by dsimp [C]; linarith [le_abs_self B, abs_nonneg c]).trans
      (le_mul_of_one_le_right hC.le hpow))

theorem harmonic_limit :
    Tendsto (fun M : ℕ => (∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ)) -
      Real.log (M : ℝ)) atTop (nhds Real.eulerMascheroniConstant) := by
  simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv,
    Rat.cast_natCast, one_div] using Real.tendsto_harmonic_sub_log

end BalasubramanianEstimate

theorem Conjectures.Goldbach.Balasubramanian1978RiemannZetaSecondMomentErrorThird : (letI := Classical.propDecidable;
∃ γ : ℝ,
  Filter.Tendsto
    (fun M : ℕ => (Finset.sum (Finset.Icc 1 M) (fun k : ℕ => (1 : ℝ) / (k : ℝ))) - Real.log (M : ℝ))
    Filter.atTop (nhds γ) ∧
  ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧
      ∀ T : ℝ, 2 ≤ T →
        |MeasureTheory.integral
            (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Icc (0 : ℝ) T))
            (fun t : ℝ => ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) -
          T * (Real.log (T / (2 * Real.pi)) + 2 * γ - 1)| ≤
          C * (T ^ (((1 : ℝ) / 3) + ε))) := by
  classical
  refine ⟨Real.eulerMascheroniConstant, BalasubramanianEstimate.harmonic_limit, ?_⟩
  intro ε hε
  have hmain : ContinuousOn RiemannZeta.hardyLittlewoodMain (Set.Ici (2 : ℝ)) := by
    unfold RiemannZeta.hardyLittlewoodMain
    exact (continuousOn_id.mul (continuousOn_id.log (fun T hT =>
      ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) hT)))).add
      (continuousOn_const.mul continuousOn_id)
  obtain ⟨C,hC,hbound⟩ := BalasubramanianEstimate.extend_bound
    (by linarith : (0 : ℝ) ≤ (1 / 3 : ℝ) + ε)
    (RiemannZeta.continuous_zetaMeanSq.continuousOn.sub hmain)
    (RiemannZeta.zetaMeanSq_sub_hardyLittlewoodMain_isBigO_one_third_add hε)
  refine ⟨C,hC,?_⟩
  intro T hT
  have hTpos : 0 < T := by linarith
  have hi : RiemannZeta.zetaMeanSq T =
      ∫ t in Set.Icc (0 : ℝ) T, ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 := by
    rw [RiemannZeta.zetaMeanSq, intervalIntegral.integral_of_le hTpos.le, integral_Icc_eq_integral_Ioc]
  have hm : RiemannZeta.hardyLittlewoodMain T =
      T * (Real.log (T / (2 * Real.pi)) + 2 * Real.eulerMascheroniConstant - 1) := by
    unfold RiemannZeta.hardyLittlewoodMain
    rw [Real.log_div hTpos.ne' (by positivity)]
    ring
  have hb := hbound T hT
  change |RiemannZeta.zetaMeanSq T - RiemannZeta.hardyLittlewoodMain T| ≤ _ at hb
  rwa [hi, hm] at hb
