import Mathlib.Analysis.Real.Pi.Bounds
import Conjectures.Goldbach.Fgkmt2018JacobsthalSieveCoveringThreshold.Input1211Part1

namespace FgkmtInput1211
noncomputable section
open Complex MeasureTheory Set Filter Topology DirichletCharacter Metric
open scoped ArithmeticFunction.vonMangoldt BigOperators FourierTransform Real
namespace M
variable (t : ℝ)
def Á (t : ℝ) : ℝ := t - (⌊t⌋₊ : ℝ)
lemma õ {t : ℝ} (ἰ : 0 ≤ t) : 0 ≤ Á t :=
  ŉ (ş ἰ)
lemma Ϣ (t : ℝ) : Á t < 1 := by
  unfold Á
  linarith [Nat.lt_floor_add_one t]
lemma ϓ {t : ℝ} (ἰ : 0 ≤ t) : ‖((Á t : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Ů, ħ (õ ἰ)]
  exact (Ϣ t).le
lemma ó : Measurable Á :=
  measurable_id.sub ((show Measurable (fun n : ℕ => (n : ℝ)) from measurable_from_top).comp Nat.measurable_floor)
lemma ϒ :
    IsPreconnected ({s : ℂ | 0 < s.re} \ {(1 : ℂ)}) := by
  set A : Set ℂ := {s | 1 < s.re}
  set B : Set ℂ := {s | 0 < s.re ∧ 0 < s.im}
  set C : Set ℂ := {s | 0 < s.re ∧ s.im < 0}
  set D : Set ℂ := {s | 0 < s.re ∧ s.re < 1}
  have ἰ : IsPreconnected (((A ∪ B) ∪ C) ∪ D) :=
    ((((Ě 1).isPreconnected.union' ⟨2 + I, by simp, by simp⟩
      ((Ě 0).inter (convex_halfSpace_im_gt 0)).isPreconnected).union'
      ⟨2 - I, Or.inl (by simp), by simp⟩
      ((Ě 0).inter (convex_halfSpace_im_lt 0)).isPreconnected).union'
      ⟨(1 / 2 : ℂ) + I, Or.inl (Or.inr (by norm_num [B])), by norm_num [D]⟩
      ((Ě 0).inter (convex_halfSpace_re_lt 1)).isPreconnected)
  convert ἰ using 1
  ext s; simp only [Set.mem_sdiff, mem_ofPred_eq, mem_singleton_iff, mem_union, A, B, C, D]
  constructor
  · rintro ⟨Ô, ἳ⟩
    rcases lt_trichotomy s.re 1 with h | h | h
    · exact Or.inr ⟨Ô, h⟩
    · rcases lt_or_gt_of_ne (λ ἲ ↦ ἳ (ť h ἲ)) with ἲ | ἲ
      · exact Or.inl (Or.inr ⟨Ô, ἲ⟩)
      · exact Or.inl (Or.inl (Or.inr ⟨Ô, ἲ⟩))
    · exact Or.inl (Or.inl (Or.inl h))
  · rintro (((h | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩)
    · exact ⟨by linarith, λ ἱ ↦ by subst ἱ; norm_num at h⟩
    · exact ⟨h1, λ ἱ ↦ by subst ἱ; norm_num at h2⟩
    · exact ⟨h1, λ ἱ ↦ by subst ἱ; norm_num at h2⟩
    · exact ⟨h1, λ ἱ ↦ by subst ἱ; norm_num at h2⟩
lemma ö {s : ℂ} (ἲ : 0 < s.re) :
    IntegrableOn (λ t : ℝ ↦ ((Á t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)) (Ioi (1 : ℝ)) := by
  refine (Ď (show -s.re - 1 < -1 by linarith) zero_lt_one).mono'
    (((ı.comp ó).mul
      (ı.pow_const (-s - 1))).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem Ĳ] with t ἱ
  have ἰ : 0 < t := ĳ ἱ
  rw [ŷ, č ἰ]
  exact Ĝ (ķ ἰ.le _) (ϓ ἰ.le)
lemma ϙ {s : ℂ} (ἷ : 0 < s.re) :
    IntegrableOn (λ t : ℝ ↦ ((Á t : ℝ) : ℂ) * (-(Real.log t : ℂ) * (t : ℂ) ^ (-s - 1))) (Ioi (1 : ℝ)) ∧
    HasDerivAt (λ z : ℂ ↦ ∫ t in Ioi (1 : ℝ), ((Á t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1))
      (∫ t in Ioi (1 : ℝ), ((Á t : ℝ) : ℂ) * (-(Real.log t : ℂ) * (t : ℂ) ^ (-s - 1))) s := by
  set ε : ℝ := s.re / 3
  have ἳ : 0 < ε := by positivity
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F' := λ z t ↦ ((Á t : ℝ) : ℂ) * (-(Real.log t : ℂ) * (t : ℂ) ^ (-z - 1)))
    (ball_mem_nhds s ἳ)
    (Ģ λ z ↦ ((ı.comp ó).mul (ı.pow_const (-z - 1))).aestronglyMeasurable)
    (ö ἷ)
    (((ı.comp ó).mul ((ı.comp Real.measurable_log).neg.mul (ı.pow_const (-s - 1)))).aestronglyMeasurable)
    ?_ ((Ď (by linarith : -ε - 1 < -1) zero_lt_one).const_mul ε⁻¹) ?_
  · filter_upwards [ae_restrict_mem Ĳ] with t ἱ z ἶ
    have ἰ : 0 < t := ĳ ἱ
    have ἴ : 2 * ε < z.re := by
      have := (Ņ (z - s)).trans_lt (by simpa [ś] using Ŷ.mp ἶ)
      simp only [ἆ] at this; dsimp only [ε] at this ⊢; linarith [(abs_sub_lt_iff.mp this).2]
    simp only [ŷ, norm_neg, Ů, ħ (Ŀ ἱ.le),
      ħ (õ ἰ.le), č ἰ]
    have ἲ : Real.log t ≤ ε⁻¹ * t ^ ε := by linarith [Real.log_le_rpow_div ἰ.le ἳ, show t ^ ε / ε = ε⁻¹ * t ^ ε by ring]
    refine (Ĝ (mul_nonneg (Ŀ ἱ.le) (ķ ἰ.le _)) (Ϣ t).le).trans ?_
    refine (đ ἲ (ķ ἰ.le _)).trans ?_
    rw [Ŵ, ← Real.rpow_add ἰ]
    exact ē (ą ἱ.le (by simp; linarith)) (by positivity)
  · filter_upwards [ae_restrict_mem Ĳ] with t ἱ z _
    have ἵ : HasDerivAt (λ w : ℂ ↦ (t : ℂ) ^ (-w - 1)) ((t : ℂ) ^ (-z - 1) * Complex.log (t : ℂ) * (-1)) z := by
      simpa using ((hasDerivAt_id z).neg.sub_const 1).const_cpow (Or.inl (ĭ (ĳ ἱ).ne'))
    refine (ἵ.const_mul _).congr_deriv ?_; dsimp only [Function.comp_apply]; rw [ofReal_log (ĳ ἱ).le]; ring
lemma Ϡ :
    Ľ (λ s : ℂ ↦ ∫ t in Ioi (1 : ℝ), ((Á t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)) {s : ℂ | 0 < s.re} :=
  DifferentiableOn.analyticOnNhd (λ _ ἰ ↦ (ϙ ἰ).2.differentiableAt.differentiableWithinAt)
    (isOpen_lt ļ ō)
lemma Ì {s : ℂ} (Ὄ : 0 < s.re) (Ὁ : s ≠ 1) :
    riemannZeta s - 1 / (s - 1) = 1 - s * ∫ t in Ioi (1 : ℝ), ((Á t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1) := by
  set U : Set ℂ := {z : ℂ | 0 < z.re} \ {(1 : ℂ)}
  have Ἷ : Ľ (λ z ↦ riemannZeta z - 1 / (z - 1)) U :=
    DifferentiableOn.analyticOnNhd (λ z ἷ ↦ ((differentiableAt_riemannZeta ἷ.2).sub
      ((differentiableAt_const 1).div (ī.sub (differentiableAt_const 1)) (Ń ἷ.2))).differentiableWithinAt)
      ((isOpen_lt ļ ō).sdiff isClosed_singleton)
  have ὀ : Ľ (λ z ↦ 1 - z * ∫ t in Ioi (1 : ℝ), ((Á t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)) U :=
    analyticOnNhd_const.sub (analyticOnNhd_id.mul (Ϡ.mono sdiff_subset))
  refine Ἷ.eqOn_of_preconnected_of_eventuallyEq ὀ ϒ
    (show (2 : ℂ) ∈ U from ⟨by norm_num, by norm_num⟩)
    (eventually_of_mem ((isOpen_lt (ļ (y := (1 : ℝ))) ō).mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re)) λ z ἷ ↦ ?_) ⟨Ὄ, Ὁ⟩
  change 1 < z.re at ἷ
  have ὁ : 0 < z.re := ĳ ἷ
  have ἲ : z - 1 ≠ 0 := Ń λ h ↦ by rw [h, Ἁ] at ἷ; linarith
  have Ἰ : 1 - z ≠ 0 := λ h ↦ ἲ (by linear_combination -h)
  have ἱ : z ≠ 0 := λ h ↦ by rw [h, ἀ] at ὁ; linarith
  have ἰ := ö ὁ
  have Ἱ : ∀ n : ℕ, 1 ≤ n →
      z * ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), ((Á t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1) =
        (1 / (1 - z)) * (((n + 1 : ℕ) : ℂ) ^ (1 - z) - (n : ℂ) ^ (1 - z)) - ((n + 1 : ℕ) : ℂ) ^ (-z) := λ n Ὀ ↦ by
    have Ἲ : (0 : ℝ) < n := Ļ (by omega)
    have ἴ : ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), ((Á t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1) =
        ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), ((t : ℂ) ^ (-z) - (n : ℂ) * (t : ℂ) ^ (-z - 1)) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [show ∀ᵐ t ∂volume, t ≠ ((n + 1 : ℕ) : ℝ) by rw [ae_iff]; simp [measure_singleton]] with t Ἵ ὆
      rw [uIoc_of_le (by exact_mod_cast Nat.le_succ n)] at ὆
      have ἳ : (0 : ℝ) < t := Ἲ.trans_le ὆.1.le
      have ὇ : Nat.floor t = n := (Nat.floor_eq_iff ἳ.le).mpr ⟨὆.1.le, by exact_mod_cast lt_of_le_of_ne ὆.2 Ἵ⟩
      simp only [Á, ὇, ofReal_sub, ņ, sub_mul]; congr 1
      rw [show (t : ℂ) * (t : ℂ) ^ (-z - 1) = (t : ℂ) ^ (1 + (-z - 1)) by rw [cpow_add _ _ (ĭ ἳ.ne'), cpow_one]]; congr 1; ring
    rw [ἴ, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := λ x : ℝ ↦ (x : ℂ) ^ (1 - z) / (1 - z) + (n : ℂ) * ((x : ℂ) ^ (-z) / z))
      (λ t Ἵ ↦ by
        rw [uIcc_of_le (by exact_mod_cast Nat.le_succ n)] at Ἵ
        have ἳ : (0 : ℝ) < t := Ἲ.trans_le Ἵ.1
        have ὂ : ∀ w : ℂ, HasDerivAt (λ x : ℝ ↦ (x : ℂ) ^ w) (w * (t : ℂ) ^ (w - 1)) t := λ w ↦ by
          simpa using ((hasDerivAt_id (t : ℂ)).cpow_const (c := w) (Or.inl (show 0 < (t : ℂ).re by simpa))).comp_ofReal
        refine (((ὂ (1 - z)).div_const (1 - z)).add (((ὂ (-z)).div_const z).const_mul (n : ℂ))).congr_deriv ?_
        rw [show (1 - z) - 1 = -z by ring]; field_simp [Ἰ, ἱ]; ring)
      (ContinuousOn.intervalIntegrable λ t Ἵ ↦ by
        rw [uIcc_of_le (by exact_mod_cast Nat.le_succ n)] at Ἵ
        have ἳ : (0 : ℝ) < t := Ἲ.trans_le Ἵ.1
        exact ((Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr ἳ.ne')).sub (continuousAt_const.mul (Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr ἳ.ne')))).continuousWithinAt)]
    have ἵ : ∀ k : ℕ, 1 ≤ k → (k : ℂ) ^ (1 - z) = (k : ℂ) * (k : ℂ) ^ (-z) := λ k Ὂ ↦ by
      rw [show 1 - z = 1 + (-z) by ring, cpow_add _ _ (ģ (by omega)), cpow_one]
    simp only [ņ, ἵ (n + 1) (by omega), ἵ n Ὀ]; push_cast; field_simp [Ἰ, ἱ]; ring
  have ὃ : ∀ N : ℕ, 1 ≤ N →
      z * ∫ t in (1 : ℝ)..(N : ℝ), ((Á t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1) =
        (1 / (1 - z)) * ((N : ℂ) ^ (1 - z) - 1) - (∑ k ∈ œ (N + 1), (k : ℂ) ^ (-z) - 1) := λ N Ἶ ↦ by
    have ἶ := intervalIntegral.sum_integral_adjacent_intervals_Ico Ἶ (a := λ n : ℕ ↦ (n : ℝ))
      (f := λ t : ℝ ↦ ((Á t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1))
      (λ k Ὂ ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le (by exact_mod_cast Nat.le_succ k)).mpr
        (ἰ.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi (by exact_mod_cast Ὂ.1)))))
    simp only [Ŝ] at ἶ
    rw [← ἶ, Finset.mul_sum, ĵ rfl λ n Ὀ ↦ Ἱ n (Finset.mem_Ico.mp Ὀ).1, Finset.sum_sub_distrib, ← Finset.mul_sum]
    congr 1
    · congr 1; simpa using Finset.sum_Ico_sub (f := λ n : ℕ ↦ (n : ℂ) ^ (1 - z)) Ἶ
    · have Ὃ : ∑ k ∈ œ (N + 1), (k : ℂ) ^ (-z) = 1 + ∑ n ∈ Finset.Ico 1 N, ((n + 1 : ℕ) : ℂ) ^ (-z) := by
        rw [Finset.sum_range_succ', show ((0 : ℕ) : ℂ) ^ (-z) = 0 by simp [zero_cpow (neg_ne_zero.mpr ἱ)], Ż,
          ← Nat.sub_add_cancel Ἶ, Finset.sum_range_succ', zero_add, Ŝ, Complex.one_cpow, add_comm]
        congr 1; rw [Finset.sum_Ico_eq_sum_range]; refine ĵ rfl λ m _ ↦ by congr 1; push_cast; ring
      linear_combination -Ὃ
  have Ἳ : Tendsto (λ N : ℕ ↦ (N : ℂ) ^ (1 - z)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero_norm' (a := λ N : ℕ ↦ (N : ℝ) ^ (1 - z.re))
      (by filter_upwards [Ī 1] with N Ἶ
          rw [norm_norm, ← ņ, č (Ļ (by omega))]; simp)
      (((tendsto_rpow_neg_atTop (show 0 < z.re - 1 by linarith)).comp tendsto_natCast_atTop_atTop).congr λ N ↦ by dsimp; congr 1; ring)
  have Ἴ : Tendsto (λ N : ℕ ↦ ∑ k ∈ œ (N + 1), (k : ℂ) ^ (-z)) atTop (𝓝 (riemannZeta z)) := by
    have ὄ := (Complex.summable_one_div_nat_cpow.mpr ἷ).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    rw [← zeta_eq_tsum_one_div_nat_cpow ἷ] at ὄ
    exact ὄ.congr λ N ↦ ĵ rfl λ k _ ↦ by simp [cpow_neg]
  have ὅ := tendsto_nhds_unique
    ((MeasureTheory.intervalIntegral_tendsto_integral_Ioi 1 ἰ tendsto_natCast_atTop_atTop).const_mul z)
    ((((Ἳ.sub tendsto_const_nhds).const_mul (1 / (1 - z))).sub (Ἴ.sub tendsto_const_nhds)).congr'
      (by filter_upwards [Ī 1] with N Ἶ; exact (ὃ N Ἶ).symm))
  rw [show 1 / (1 - z) * (0 - 1) = 1 / (z - 1) by field_simp [Ἰ, ἲ]; ring] at ὅ; linear_combination ὅ
lemma Ú {a : ℝ} (ἵ : 1 ≤ a) {s : ℂ} (ἶ : 0 < s.re) :
    ‖∫ t in Ioi a, ((Á t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)‖ ≤ a ^ (-s.re) / s.re := by
  have ἲ : 0 < a := ĥ ἵ
  have Ô : -s.re - 1 < -1 := by linarith
  have ἰ : IntegrableOn (λ t : ℝ ↦ t ^ (-s.re - 1)) (Ioi a) :=
    Ď Ô ἲ
  have ἱ : ∫ t in Ioi a, t ^ (-s.re - 1) = a ^ (-s.re) / s.re := by
    rw [integral_Ioi_rpow_of_lt Ô ἲ]
    have ἷ : -s.re - 1 + 1 = -s.re := by ring
    rw [ἷ]; field_simp [ἶ.ne']
  calc ‖∫ t in Ioi a, ((Á t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)‖
      ≤ ∫ t in Ioi a, ‖((Á t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ t in Ioi a, t ^ (-s.re - 1) := by
        refine setIntegral_mono_on ?_ ἰ Ĳ λ t Ἰ ↦ ?_
        · exact ((ö ἶ).mono_set (Ioi_subset_Ioi ἵ)).norm
        · have ἳ : 0 < t := ἲ.trans Ἰ
          rw [ŷ, č ἳ]
          have ἴ : (-s - 1).re = -s.re - 1 := by simp
          rw [ἴ]
          exact Ĝ (ķ ἳ.le _) (ϓ ἳ.le)
    _ = a ^ (-s.re) / s.re := ἱ
lemma ä {σ : ℝ} (Ἰ : 1 < σ) :
    (riemannZeta (σ : ℂ)).im = 0 ∧
    1 / (σ - 1) ≤ (riemannZeta (σ : ℂ)).re ∧
    (riemannZeta (σ : ℂ)).re ≤ σ / (σ - 1) := by
  have ἰ : 0 < (σ : ℂ).re := by simp; linarith
  have ἲ : (σ : ℂ) ≠ 1 := λ h ↦ by have := ſ Complex.re h; simp at this; linarith
  have ἳ := ſ Complex.re (Ì ἰ ἲ)
  rw [ἆ, ἆ, Ἁ, Ō,
    show (1 / ((σ : ℂ) - 1)).re = 1 / (σ - 1) by rw [← ũ, ← ofReal_sub, ← Ũ, ů]] at ἳ
  have ἴ : (∫ t in Ioi (1 : ℝ), ((Á t : ℝ) : ℂ) * (t : ℂ) ^ (-(σ : ℂ) - 1)).re ≤ 1 / σ := by
    simpa [ŏ] using (re_le_norm _).trans (Ú le_rfl ἰ)
  have ἶ : 0 ≤ (∫ t in Ioi (1 : ℝ), ((Á t : ℝ) : ℂ) * (t : ℂ) ^ (-(σ : ℂ) - 1)).re := by
    rw [← Ţ, ← reCLM.integral_comp_comm (ö ἰ)]
    refine setIntegral_nonneg Ĳ λ t ἷ ↦ ?_
    have ἱ : 0 < t := ĳ ἷ
    rw [Ţ, show -(σ : ℂ) - 1 = ((-σ - 1 : ℝ) : ℂ) by push_cast; ring, ← š ἱ.le, ← ofReal_mul, ů]
    exact mul_nonneg (õ ἱ.le) (ķ ἱ.le _)
  have ἵ : σ * (∫ t in Ioi (1 : ℝ), ((Á t : ℝ) : ℂ) * (t : ℂ) ^ (-(σ : ℂ) - 1)).re ≤ 1 := by
    have := ē ἴ (by linarith : 0 ≤ σ); rwa [mul_one_div_cancel (by linarith : σ ≠ 0)] at this
  refine ⟨riemannZeta_im_eq_zero_of_one_lt Ἰ, by linarith, ?_⟩
  have : 1 / (σ - 1) + 1 = σ / (σ - 1) := by field_simp [(by linarith : σ - 1 ≠ 0)]; ring
  nlinarith
lemma Ò {f : ℕ → ℂ} (ἷ : ∀ n, ‖f n‖ ≤ 1)
    {σ : ℝ} (Ἰ : 1 < σ) (t : ℝ) :
    ‖LSeries f ((σ : ℂ) + I * (t : ℂ))‖ ≤ (riemannZeta (σ : ℂ)).re := by
  have ἵ : 1 < (σ : ℂ).re := by simp [Ἰ]
  have ἳ : ∀ n : ℕ, ‖LSeries.term f ((σ : ℂ) + I * (t : ℂ)) n‖ ≤ if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ) := λ n ↦ by
    rcases Ž n 0 with rfl | ἴ; · simp [LSeries.term]
    rw [Ė ἴ, Ÿ, ĕ (Į ἴ),
      show ((σ : ℂ) + I * (t : ℂ)).re = σ by simp, ite_eq_right ἴ, Ŏ (ł n), ň]
    exact Ĝ (inv_nonneg.mpr (ķ (ł n) σ)) (ἷ n)
  have ἰ : ž (λ n : ℕ ↦ if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ)) :=
    (Ā ἵ).norm.congr λ n ↦ by
      rcases Ž n 0 with rfl | ἴ; · simp [LSeries.term]
      rw [Ė ἴ, ċ, ite_eq_right ἴ, Ŝ, Ÿ, norm_one,
        ĕ (Į ἴ), ů, ite_eq_right ἴ, ἁ, Ŏ (ł n)]
  have ἱ : ž (λ n : ℕ ↦ ‖LSeries.term f ((σ : ℂ) + I * (t : ℂ)) n‖) :=
    Summable.of_nonneg_of_le (λ _ ↦ Ť _) ἳ ἰ
  have ἲ : (riemannZeta (σ : ℂ)).re = ∑' n : ℕ, if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ) := by
    rw [← Ă ἵ]; unfold LSeries
    rw [← Ţ, reCLM.map_tsum (Ā ἵ)]
    refine tsum_congr λ n ↦ ?_
    rcases Ž n 0 with rfl | ἴ; · simp [LSeries.term]
    have ἶ : (0 : ℝ) < n := Ļ (Į ἴ)
    simp only [LSeries.term, ἴ, ↓reduceIte, ċ, Ŝ, Ţ]
    rw [show ((n : ℂ) ^ (σ : ℂ)) = (((n : ℝ) ^ σ : ℝ) : ℂ) by rw [← ņ, š ἶ.le],
      ← ũ, ← Ũ, ů, ἁ, Ŏ ἶ.le]
  rw [ἲ]; exact (norm_tsum_le_tsum_norm ἱ).trans (ἱ.tsum_le_tsum ἳ ἰ)
lemma ô (n : ℕ) : ‖(ď n : ℂ)‖ ≤ 1 := by
  by_cases h : Squarefree n
  · rw [ArithmeticFunction.moebius_apply_of_squarefree h]
    push_cast
    rw [norm_pow, norm_neg, norm_one, one_pow]
  · simp [ď, h]
lemma ø {σ : ℝ} (ἳ : 1 < σ) (t : ℝ) :
    ‖riemannZeta ((σ : ℂ) + I * (t : ℂ))‖ ≤ (riemannZeta (σ : ℂ)).re ∧
    ‖1 / riemannZeta ((σ : ℂ) + I * (t : ℂ))‖ ≤ (riemannZeta (σ : ℂ)).re ∧
    (riemannZeta (σ : ℂ)).re ≤ σ / (σ - 1) := by
  have ἲ : 1 < ((σ : ℂ) + I * (t : ℂ)).re := by simp [ἳ]
  have ἵ : ‖riemannZeta ((σ : ℂ) + I * (t : ℂ))‖ ≤ (riemannZeta (σ : ℂ)).re := by
    rw [← Ă ἲ]
    refine Ò (λ n ↦ ?_) ἳ t
    rcases Ž n 0 with rfl | ἷ
    · simp
    · simp [ἷ]
  have ἶ : ‖1 / riemannZeta ((σ : ℂ) + I * (t : ℂ))‖ ≤ (riemannZeta (σ : ℂ)).re := by
    have ἰ := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius ἲ
    rw [Ă ἲ] at ἰ
    have ἱ : 1 / riemannZeta ((σ : ℂ) + I * (t : ℂ)) =
        LSeries (λ n ↦ (ď n : ℂ)) ((σ : ℂ) + I * (t : ℂ)) := by
      have ἴ : riemannZeta ((σ : ℂ) + I * (t : ℂ)) ≠ 0 :=
        ć ἲ.le
      rw [div_eq_iff ἴ, mul_comm, ἰ]
    rw [ἱ]
    exact Ò ô ἳ t
  exact ⟨ἵ, ἶ, (ä ἳ).2.2⟩
lemma ϊ {σ : ℝ} (ὀ : 1 < σ) :
    (Æ (σ : ℂ)).re ≤ 1 / (σ - 1) + 1 := by
  have ἱ : 0 < (σ : ℂ).re := by simp; linarith
  have ἶ : (σ : ℂ) ≠ 1 := λ h ↦ by have := ſ Complex.re h; simp at this; linarith
  obtain ⟨ἳ, Ἰ⟩ := ϙ ἱ
  have Ἱ : riemannZeta =ᶠ[𝓝 (σ : ℂ)] λ z : ℂ ↦ 1 / (z - 1) + 1 - z * ∫ t in Ioi (1 : ℝ), ((Á t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1) := by
    filter_upwards [((isOpen_lt (ļ (y := (0 : ℝ))) ō).sdiff (show IsClosed ({1} : Set ℂ) from isClosed_singleton)).mem_nhds (show (σ : ℂ) ∈ {z : ℂ | 0 < z.re} \ {(1 : ℂ)} from ⟨ἱ, ἶ⟩)] with z Ἵ
    linear_combination Ì Ἵ.1 Ἵ.2
  have ἰ : HasDerivAt (λ z : ℂ ↦ 1 / (z - 1)) (-1 / ((σ : ℂ) - 1) ^ 2) (σ : ℂ) :=
    ((((hasDerivAt_id' (σ : ℂ)).sub_const 1).inv (Ń ἶ)).congr_of_eventuallyEq (Ģ λ _ ↦ by simp)).congr_deriv (by ring)
  have Ἲ : deriv riemannZeta (σ : ℂ) = -1 / ((σ : ℂ) - 1) ^ 2 - (∫ t in Ioi (1 : ℝ), ((Á t : ℝ) : ℂ) * (t : ℂ) ^ (-(σ : ℂ) - 1)) -
      (σ : ℂ) * (∫ t in Ioi (1 : ℝ), ((Á t : ℝ) : ℂ) * (-(Real.log t : ℂ) * (t : ℂ) ^ (-(σ : ℂ) - 1))) := by
    rw [Ἱ.deriv_eq, ((ἰ.add_const (1 : ℂ)).fun_sub ((hasDerivAt_id' (σ : ℂ)).fun_mul Ἰ)).deriv]; ring
  have Ἳ : (∫ t in Ioi (1 : ℝ), ((Á t : ℝ) : ℂ) * (t : ℂ) ^ (-(σ : ℂ) - 1)).re ≤ 1 / σ := by
    simpa [ŏ] using (re_le_norm _).trans (Ú le_rfl ἱ)
  have Ἴ : (∫ t in Ioi (1 : ℝ), ((Á t : ℝ) : ℂ) * (-(Real.log t : ℂ) * (t : ℂ) ^ (-(σ : ℂ) - 1))).re ≤ 0 := by
    rw [← Ţ, ← reCLM.integral_comp_comm ἳ]
    refine setIntegral_nonpos Ĳ λ t Ἶ ↦ ?_
    have ἲ : 0 < t := ĳ Ἶ
    rw [Ţ, show (t : ℂ) ^ (-(σ : ℂ) - 1) = ((t ^ (-σ - 1) : ℝ) : ℂ) by rw [show -(σ : ℂ) - 1 = ((-σ - 1 : ℝ) : ℂ) by push_cast; ring, š ἲ.le]]
    simp only [Ἀ, neg_re, ů, Ű, Complex.neg_im, Ź, ż, ź]
    linarith [mul_nonneg (õ ἲ.le) (mul_nonneg (Ŀ Ἶ.le) (ķ ἲ.le (-σ - 1)))]
  have ἷ : (-deriv riemannZeta (σ : ℂ)).re ≤ 1 / (σ - 1) ^ 2 + 1 / σ := by
    have Ἷ : (-1 / ((σ : ℂ) - 1) ^ 2).re = -(1 / (σ - 1) ^ 2) := by
      rw [show ((σ : ℂ) - 1) ^ 2 = (((σ - 1) ^ 2 : ℝ) : ℂ) by push_cast; ring, neg_div, neg_re, ← ũ, ← Ũ, ů]
    rw [Ἲ]; simp only [neg_sub, ἆ, Ō, Ἷ]; nlinarith
  obtain ⟨ἴ, ἵ, _⟩ := ä ὀ
  unfold Æ
  rw [show riemannZeta (σ : ℂ) = (((riemannZeta (σ : ℂ)).re : ℝ) : ℂ) from ť (by simp) (by simp [ἴ]), div_ofReal_re]
  calc (-deriv riemannZeta (σ : ℂ)).re / (riemannZeta (σ : ℂ)).re
      ≤ (1 / (σ - 1) ^ 2 + 1 / σ) / (1 / (σ - 1)) := div_le_div₀ (by positivity) ἷ (by positivity) ἵ
    _ = 1 / (σ - 1) + (σ - 1) / σ := by field_simp [(by linarith : σ - 1 ≠ 0), (by linarith : σ ≠ 0)]
    _ ≤ 1 / (σ - 1) + 1 := by linarith [(div_le_one (by linarith : 0 < σ)).mpr (by linarith : σ - 1 ≤ σ)]
def Ï (z : ℂ) : ℂ :=
  1 + (z - 1) *
    (1 - z * ∫ t in Ioi (1 : ℝ),
      ((Á t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1))
def ü (z : ℂ) : ℂ :=
  -deriv Ï z / Ï z
lemma Ë {z : ℂ} (ἲ : 0 < z.re) (ἰ : z ≠ 1) :
    Ï z = (z - 1) * riemannZeta z := by
  unfold Ï
  rw [← Ì ἲ ἰ]
  have ἱ : z - 1 ≠ 0 := Ń ἰ
  field_simp [ἱ]
  ring
lemma ϡ : Ĭ Ï {z : ℂ | 0 < z.re} :=
  (ě 1).add ((differentiableOn_id.sub (ě 1)).mul
    ((ě 1).sub (differentiableOn_id.mul Ϡ.differentiableOn)))
lemma ϔ {z : ℂ} (Ἰ : 0 < z.re) (ἲ : z ≠ 1)
    (ἶ : riemannZeta z ≠ 0) :
    ü z = (-deriv riemannZeta z / riemannZeta z) - 1 / (z - 1) := by
  have ἳ : IsOpen ({w : ℂ | 0 < w.re} \ {(1 : ℂ)}) :=
    (isOpen_lt ļ ō).sdiff isClosed_singleton
  have ἴ : Ï =ᶠ[𝓝 z] λ w : ℂ ↦ (w - 1) * riemannZeta w := by
    filter_upwards [ἳ.mem_nhds ⟨Ἰ, ἲ⟩] with w ἷ
    exact Ë ἷ.1 ἷ.2
  have ἵ : HasDerivAt (λ w : ℂ ↦ (w - 1) * riemannZeta w)
      (1 * riemannZeta z + (z - 1) * deriv riemannZeta z) z :=
    ((hasDerivAt_id z).sub_const 1).mul (differentiableAt_riemannZeta ἲ).hasDerivAt
  have ἰ : deriv Ï z = riemannZeta z + (z - 1) * deriv riemannZeta z := by
    rw [ἴ.deriv_eq, ἵ.deriv, ἃ]
  unfold ü
  rw [ἰ, Ë Ἰ ἲ]
  have ἱ : z - 1 ≠ 0 := Ń ἲ
  field_simp [ἱ, ἶ]
  ring
def Í : ℝ := ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ)
lemma ϰ : ž (λ k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ)) :=
  (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by norm_num))
lemma å : (1 : ℝ) ≤ Í := by
  have ἰ : ((0 + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ) = 1 := by simp
  rw [← ἰ]
  exact ϰ.le_tsum 0 (λ k _ ↦ by positivity)
lemma Ϙ {N : ℕ} [ἅ N]
    (χ : ğ N) (ἳ : χ ≠ 1) (t : ℝ) {z : ℂ}
    (ἴ : z ∈ ball (2 + I * (t : ℂ)) (7 / 4 : ℝ)) :
    ‖χ.LFunction z‖ ≤ Í * (4 + |t|) * (N : ℝ) ^ 2 := by
  rw [ϋ t χ ἳ ἴ, Î]
  have ἰ : ž (Ê t N) :=
    à t N
  have ἱ : ž (λ k ↦ ‖Ð χ k z‖) :=
    ἰ.of_nonneg_of_le (λ _ ↦ Ť _)
      (λ k ↦ ã t χ ἳ k ἴ)
  refine (norm_tsum_le_tsum_norm ἱ).trans ?_
  refine (ἱ.tsum_le_tsum (λ k ↦ ã t χ ἳ k ἴ) ἰ).trans ?_
  have ἲ : (∑' k : ℕ, Ê t N k) =
      ((4 + |t|) * (N : ℝ) ^ 2) * Í := by
    unfold Ê Í
    exact tsum_mul_left
  rw [ἲ]
  linarith [show ((4 + |t|) * (N : ℝ) ^ 2) * Í = Í * (4 + |t|) * (N : ℝ) ^ 2 by ring]
lemma é {N : ℕ} [ἅ N]
    (χ : ğ N) (ἳ : χ ≠ 1) {σ t : ℝ} (ἴ : 1 < σ) (ἵ : σ ≤ 5 / 4)
    {z : ℂ} (ἶ : z ∈ closedBall ((σ : ℂ) + I * (t : ℂ)) (1 / 2 : ℝ)) :
    ‖χ.LFunction z‖ ≤ Í * (4 + |t|) * (N : ℝ) ^ 2 := by
  apply Ϙ χ ἳ t
  rw [Ŷ]
  rw [Ň] at ἶ
  have ἱ : dist ((σ : ℂ) + I * (t : ℂ)) (2 + I * (t : ℂ)) = 2 - σ := by
    rw [ś]
    have ἰ : ((σ : ℂ) + I * (t : ℂ)) - (2 + I * (t : ℂ)) = (((σ - 2 : ℝ) : ℂ)) := by
      push_cast; ring
    rw [ἰ, Ů, ĸ, abs_of_neg (by linarith)]
    ring
  have ἲ := dist_triangle z ((σ : ℂ) + I * (t : ℂ)) (2 + I * (t : ℂ))
  linarith
lemma æ {f : ℕ → ℂ} (ἲ : ∀ n, ‖f n‖ ≤ 1)
    {s : ℂ} (ἳ : 1 < s.re) : LSeriesSummable f s := by
  have ἰ := (Ā ἳ).norm
  apply Summable.of_norm
  refine ἰ.of_nonneg_of_le (λ _ ↦ Ť _) λ n ↦ ?_
  rcases Ž n 0 with rfl | ἱ
  · simp [LSeries.term]
  · rw [Ė ἱ, Ė ἱ, ċ,
      ite_eq_right ἱ, Ŝ, Ÿ, Ÿ, norm_one]
    exact Ē (ἲ n) (Ť _)
lemma ý {N : ℕ} [ἅ N] (χ : ğ N) {s : ℂ} (Ἰ : 1 < s.re) :
    χ.LFunction s * LSeries (λ n ↦ χ n * (ď n : ℂ)) s = 1 := by
  rw [Ġ χ Ἰ, ← LSeries_convolution'
    (æ (λ n ↦ χ.norm_le_one n) Ἰ)
    (æ (λ n ↦ by rw [ŷ]; exact mul_le_one₀ (χ.norm_le_one n) (Ť _) (ô n)) Ἰ)]
  have ἰ : LSeries.convolution (λ n : ℕ => χ n) (λ n : ℕ => χ n * (ď n : ℂ)) =
      λ n : ℕ ↦ if n = 1 then (1 : ℂ) else 0 := funext λ n ↦ by
    rw [LSeries.convolution_def]; rcases Ž n 0 with rfl | ἵ; · simp
    have ἲ : ∑ p ∈ n.divisorsAntidiagonal, χ p.1 * (χ p.2 * (ď p.2 : ℂ)) =
        χ n * ∑ p ∈ n.divisorsAntidiagonal, (ď p.2 : ℂ) := by
      rw [Finset.mul_sum]; exact ĵ rfl λ p ἷ ↦ by rw [← Ŵ, ← map_mul, ← Nat.cast_mul, (Nat.mem_divisorsAntidiagonal.mp ἷ).1]
    have ἱ : (∑ p ∈ n.divisorsAntidiagonal, (ď p.2 : ℂ)) = if n = 1 then (1 : ℂ) else 0 := by
      have ἳ := ſ (λ (f : ArithmeticFunction ℤ) ↦ (f n : ℂ)) ArithmeticFunction.coe_zeta_mul_moebius
      simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.natCoe_apply, ċ,
        ArithmeticFunction.one_apply, Int.cast_sum, Int.cast_mul, Int.cast_ite, Int.cast_one, Int.cast_zero, Nat.cast_ite, Ŝ, Nat.cast_zero] at ἳ
      refine (ĵ rfl λ p ἷ ↦ ?_).trans ἳ
      have ἴ : p.1 ≠ 0 := λ Ἱ ↦ ἵ (by rw [← (Nat.mem_divisorsAntidiagonal.mp ἷ).1, Ἱ, ź])
      simp [ἴ]
    dsimp only; rw [ἲ, ἱ]; split_ifs with ἳ; · subst ἳ; simp
    · simp
  rw [ἰ]; unfold LSeries; rw [tsum_eq_single 1]; · simp [LSeries.term]
  · intro n ἵ; rcases Ž n 0 with rfl | ἶ
    · simp [LSeries.term]
    · simp [LSeries.term, ἶ, ἵ]
lemma ϐ {N : ℕ} [ἅ N] (χ : ğ N)
    {σ : ℝ} (ἳ : 1 < σ) (t : ℝ) :
    ‖1 / χ.LFunction ((σ : ℂ) + I * (t : ℂ))‖ ≤ σ / (σ - 1) := by
  have ἴ : 1 < ((σ : ℂ) + I * (t : ℂ)).re := by simp [ἳ]
  have ἰ := ý χ ἴ
  have ἲ : χ.LFunction ((σ : ℂ) + I * (t : ℂ)) ≠ 0 := by
    intro ἵ; rw [ἵ, ź] at ἰ; exact zero_ne_one ἰ
  have ἱ : 1 / χ.LFunction ((σ : ℂ) + I * (t : ℂ)) =
      LSeries (λ n ↦ χ n * (ď n : ℂ)) ((σ : ℂ) + I * (t : ℂ)) := by
    rw [div_eq_iff ἲ, mul_comm, ἰ]
  rw [ἱ]
  refine (Ò (λ n ↦ ?_) ἳ t).trans (ä ἳ).2.2
  rw [ŷ]
  exact mul_le_one₀ (χ.norm_le_one n) (Ť _) (ô n)
lemma ß {N : ℕ} [ἅ N] (χ : ğ N)
    {σ : ℝ} (ἶ : 1 < σ) (t : ℝ) :
    ‖Â χ ((σ : ℂ) + I * (t : ℂ))‖ ≤ 1 / (σ - 1) + 1 := by
  have ἷ : 1 < ((σ : ℂ) + I * (t : ℂ)).re := by simp [ἶ]
  have ἳ : 1 < (σ : ℂ).re := by simp [ἶ]
  refine le_trans ?_ (ϊ ἶ)
  rw [Ã χ ἷ, Å ἳ]
  have ἰ := ā ἳ
  have ἱ : LSeriesSummable (λ n ↦ χ n * (Λ n : ℂ)) ((σ : ℂ) + I * (t : ℂ)) :=
    χ.LSeriesSummable_twist_vonMangoldt ἷ
  unfold LSeries
  rw [← Ţ, reCLM.map_tsum ἰ]
  refine (norm_tsum_le_tsum_norm ἱ.norm).trans ?_
  refine ἱ.norm.tsum_le_tsum (λ n ↦ ?_) (reCLM.summable ἰ)
  rcases Ž n 0 with rfl | ἵ
  · simp [LSeries.term]
  · have ἴ : (0 : ℝ) < (n : ℝ) := Ļ (Į ἵ)
    simp only [LSeries.term, ἵ, ↓reduceIte, Ţ, Ÿ, ŷ,
      Ů, ħ ă,
      ĕ (Į ἵ),
      ἇ, ů, Ἀ, I_re, ź,
      I_im, Ű, Ź, ż, Ż]
    have ἲ : ((n : ℂ) ^ (σ : ℂ)) = (((n : ℝ) ^ σ : ℝ) : ℂ) := by
      rw [← ņ, š ἴ.le]
    rw [ἲ, ← Ũ, ů]
    exact Ē
      (Ĝ ă (χ.norm_le_one n))
      (ķ ἴ.le σ)
lemma Ϥ {z : ℂ} (ἷ : 1 / 2 ≤ z.re) (Ἰ : z.re ≤ 2) :
    ‖Ï z‖ ≤ 10 * (|z.im| + 4) ^ 2 := by
  have ἱ : 0 < z.re := by linarith
  have ἰ := Ú (a := 1) le_rfl ἱ
  rw [ŏ] at ἰ
  have ἲ : ‖∫ t in Ioi (1 : ℝ), ((Á t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)‖ ≤ 2 :=
    ἰ.trans (by rw [div_le_iff₀ ἱ]; linarith)
  have ἶ : ‖z‖ ≤ |z.im| + 2 := by
    have h := norm_le_abs_re_add_abs_im z
    rw [Ŭ ἱ] at h; linarith
  have ἴ : ‖z - 1‖ ≤ |z.im| + 1 := by
    have h := norm_le_abs_re_add_abs_im (z - 1)
    simp only [ἆ, Ἁ, Ἃ, one_im, ż] at h
    have ἵ : |z.re - 1| ≤ 1 := ŭ ⟨by linarith, by linarith⟩
    linarith
  have ἳ : ‖(1 : ℂ) - z * ∫ t in Ioi (1 : ℝ),
      ((Á t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)‖ ≤ 1 + 2 * (|z.im| + 2) := by
    calc _ ≤ ‖(1 : ℂ)‖ + ‖z * ∫ t in Ioi (1 : ℝ), ((Á t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)‖ :=
          norm_sub_le _ _
      _ = 1 + ‖z‖ * ‖∫ t in Ioi (1 : ℝ), ((Á t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)‖ := by
          rw [norm_one, ŷ]
      _ ≤ 1 + (|z.im| + 2) * 2 := by gcongr
      _ = 1 + 2 * (|z.im| + 2) := by ring
  unfold Ï
  calc _ ≤ ‖(1 : ℂ)‖ + ‖(z - 1) * (1 - z * ∫ t in Ioi (1 : ℝ),
            ((Á t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1))‖ := norm_add_le _ _
    _ = 1 + ‖z - 1‖ * ‖1 - z * ∫ t in Ioi (1 : ℝ),
            ((Á t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)‖ := by rw [norm_one, ŷ]
    _ ≤ 1 + (|z.im| + 1) * (1 + 2 * (|z.im| + 2)) := by gcongr
    _ ≤ 10 * (|z.im| + 4) ^ 2 := by nlinarith [abs_nonneg z.im]
lemma ê {N : ℕ} (χ : ğ N) (ἰ : χ ^ 2 = 1) (n : ℕ) :
    χ n = 0 ∨ χ n = 1 ∨ χ n = -1 := by
  by_cases ἱ : IsUnit (n : ZMod N)
  · right
    have ἲ : (χ (n : ZMod N)) ^ 2 = 1 := by
      have := ſ (λ (ψ : ğ N) ↦ ψ (n : ZMod N)) ἰ
      rw [sq, MulChar.mul_apply, MulChar.one_apply ἱ] at this
      simpa [sq] using this
    exact sq_eq_one_iff.mp ἲ
  · left; exact MulChar.map_nonunit _ ἱ
lemma ϧ {N : ℕ} (χ : ğ N) (ἰ : χ ^ 2 = 1) (n : ℕ) :
    ŋ (χ n) = χ n := by
  rcases ê χ ἰ n with h | h | h <;> simp [h]
lemma Ϩ {f : ℂ → ℂ} {s d : ℂ}
    (ἱ : HasDerivAt f d (ŋ s)) :
    HasDerivAt (λ z ↦ ŋ (f (ŋ z))) (ŋ d) s := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at ἱ ⊢
  have ἲ : Tendsto (λ t : ℂ ↦ ŋ ((ŋ t)⁻¹ •
      (f (ŋ s + ŋ t) - f (ŋ s)))) (𝓝[≠] 0) (𝓝 (ŋ d)) := by
    have ἰ : Tendsto (λ t : ℂ ↦ ŋ t) (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using (Complex.continuous_conj.tendsto 0).mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with t ἳ
      exact λ ἴ ↦ ἳ (by simpa using ſ (ŋ) ἴ)
    exact (Complex.continuous_conj.tendsto d).comp (ἱ.comp ἰ)
  refine ἲ.congr' (Ģ λ t ↦ ?_)
  simp only [smul_eq_mul, map_mul, map_inv₀, map_sub, map_add, conj_conj]
lemma Ϛ {N : ℕ} [ἅ N] (χ : ğ N) (ἶ : χ ≠ 1) (ἴ : χ ^ 2 = 1) (s : ℂ) :
    χ.LFunction (ŋ s) = ŋ (χ.LFunction s) := by
  set F : ℂ → ℂ := λ z ↦ ŋ (χ.LFunction (ŋ z))
  have ἰ : Ľ F univ :=
    (show Differentiable ℂ F from λ z ↦ (Ϩ (Ĕ ἶ (ŋ z)).hasDerivAt).differentiableAt).differentiableOn.analyticOnNhd isOpen_univ
  have ἳ := ἰ.eqOn_of_preconnected_of_eventuallyEq
    ((Ĕ ἶ).differentiableOn.analyticOnNhd isOpen_univ) isPreconnected_univ (mem_univ (2 : ℂ))
    (by filter_upwards [(isOpen_lt (ļ (y := (1 : ℝ))) ō).mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with z ἵ
        have ἱ : 1 < (ŋ z).re := by simpa using ἵ
        dsimp only [F]; rw [Ġ χ ἱ, Ġ χ ἵ]; unfold LSeries
        rw [show ŋ (∑' n, LSeries.term (λ m ↦ χ m) (ŋ z) n) = conjCLE.toContinuousLinearMap (∑' n, LSeries.term (λ m ↦ χ m) (ŋ z) n) from rfl,
          conjCLE.toContinuousLinearMap.map_tsum (χ.LSeriesSummable_of_one_lt_re ἱ)]
        refine tsum_congr λ n ↦ ?_; rcases Ž n 0 with rfl | ἷ; · simp [LSeries.term]
        simp only [LSeries.term, ἷ, ↓reduceIte, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, map_div₀, ϧ χ ἴ n]; congr 1
        have ἲ := cpow_conj (n : ℂ) z (by rw [← ņ, arg_ofReal_of_nonneg (ł n)]; exact Real.pi_ne_zero.symm)
        rw [conj_natCast] at ἲ; simpa using ſ (ŋ) ἲ) (mem_univ s)
  simpa [F] using ſ (ŋ) ἳ
lemma ñ {q : ℕ} [ἅ q]
    (χ : ğ q) (ἷ : χ ^ 2 = 1) {σ : ℝ} (Ἳ : 1 < σ) (t : ℝ) :
    0 ≤ 3 * (Æ (σ : ℂ)).re +
        4 * (Â χ ((σ : ℂ) + I * (t : ℂ))).re +
        (Æ ((σ : ℂ) + 2 * I * (t : ℂ))).re := by
  have h := Ö Ἳ [(3, λ _ ↦ 1, 0), (4, λ n ↦ χ n, t), (1, λ _ ↦ 1, 2 * t)]
    (by intro p Ἱ n; simp only [List.mem_cons, List.not_mem_nil, or_false] at Ἱ
        rcases Ἱ with rfl | rfl | rfl <;> simp [Ċ])
    λ n ἶ ↦ by
      simp only [Ő, ŝ, ő, Ş, Ż, ţ,
        Ź, neg_zero, ű, ἃ, Ἁ, ἄ]
      by_cases Ἰ : χ n = 0
      · have ἰ : ‖(n : ℂ) ^ (-(I * ((2 * t : ℝ) : ℂ)))‖ = 1 := by rw [ĕ (Į ἶ)]; simp
        have := (ŵ ((Ņ _).trans_eq ἰ)).1
        simp only [Ἰ, ź, ἀ, Ź]; linarith
      · obtain ⟨u, Ἲ⟩ : IsUnit (n : ZMod q) := by by_contra ἵ; exact Ἰ (χ.map_nonunit ἵ)
        set z : ℂ := χ n * (n : ℂ) ^ (-(I * (t : ℂ)))
        have ἱ : (χ n) ^ 2 = 1 := by
          have ἲ : (χ ^ 2) n = (1 : ğ q) n := by rw [ἷ]
          rw [sq, MulChar.mul_apply, MulChar.one_apply ⟨u, Ἲ⟩] at ἲ; rwa [sq]
        have ἰ : ‖(n : ℂ) ^ (-(I * (t : ℂ)))‖ = 1 := by rw [ĕ (Į ἶ)]; simp
        have ἳ : ‖z‖ = 1 := by rw [ŷ, ἰ, ἄ, ← Ἲ]; exact χ.unit_norm_eq_one u
        have ἴ : (n : ℂ) ^ (-(I * ((2 * t : ℝ) : ℂ))) = z ^ 2 := by
          dsimp only [z]; rw [mul_pow, ἱ, ἃ, sq, ← cpow_add _ _ (ģ ἶ)]; congr 1; push_cast; ring
        rw [ἴ]; linarith [ϟ ἳ]
  simp only [Ő, ŝ, ő, Ş, Ż, ἃ,
    ţ, Ź, Ż] at h
  rw [Å (by simpa), Ã χ (by simpa),
    Å (by simpa),
    show (σ : ℂ) + 2 * I * (t : ℂ) = (σ : ℂ) + I * ((2 * t : ℝ) : ℂ) by push_cast; ring]
  linarith
end M
end
end FgkmtInput1211
