import Mathlib

open MeasureTheory

theorem Conjectures.Goldbach.AlpogeWangLowFareyWeightedArcError : (by
  classical
  exact
    ∀ (T V : ℝ → ℂ) (W : ℝ → ℝ) (L M H E R : ℝ),
      0 ≤ L → 0 ≤ M → 0 ≤ H → 0 ≤ E → 0 ≤ R →
      Continuous T → Continuous V → Continuous W →
      MeasureTheory.Integrable (fun x => ‖V x‖^2) →
      (∀ x, 0 ≤ W x ∧ W x ≤ M) →
      (∀ x ∈ Set.Icc (-L) L, ‖V x‖ ≤ H ∧ ‖T x - V x‖ ≤ E) →
      (∫ x in (Set.Icc (-L) L)ᶜ, ‖V x‖^2) ≤ R →
      |(∫ x in Set.Icc (-L) L, W x * ‖T x‖^2) -
        (∫ x, W x * ‖V x‖^2)| ≤ M * (2*L*E*(2*H+E) + R)) := by
  intro T V W L M H E R hL hM hH hE _hR hT hV hW h2 hWeight hArc hTail
  let S := Set.Icc (-L) L
  let f := fun x : ℝ => W x * ‖T x‖^2
  let g := fun x : ℝ => W x * ‖V x‖^2
  have hf : IntegrableOn f S :=
    ((hW.mul (hT.norm.pow 2)).continuousOn).integrableOn_Icc
  have hdom : Integrable (fun x : ℝ => M*‖V x‖^2) := h2.const_mul M
  have hcomp (x : ℝ) : g x ≤ M*‖V x‖^2 :=
    mul_le_mul_of_nonneg_right (hWeight x).2 (sq_nonneg _)
  have hg₀ (x : ℝ) : 0 ≤ g x := mul_nonneg (hWeight x).1 (sq_nonneg _)
  have hg : Integrable g :=
    hdom.mono' ((hW.mul (hV.norm.pow 2)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hg₀ x)]
        exact hcomp x)
  have hpoint (x : ℝ) (hx : x ∈ S) : ‖f x-g x‖ ≤ M*E*(2*H+E) := by
    obtain ⟨hv, he⟩ := hArc x hx
    have hn : |‖T x‖-‖V x‖| ≤ E := (abs_norm_sub_norm_le (T x) (V x)).trans he
    have ht : ‖T x‖ ≤ E+H := calc
      _ = ‖(T x-V x)+V x‖ := by rw [sub_add_cancel]
      _ ≤ ‖T x-V x‖ + ‖V x‖ := norm_add_le _ _
      _ ≤ E+H := add_le_add he hv
    have hs : ‖T x‖+‖V x‖ ≤ 2*H+E := by linarith
    have hs₀ : 0 ≤ ‖T x‖+‖V x‖ := by positivity
    have hfac : f x-g x = W x * ((‖T x‖-‖V x‖)*(‖T x‖+‖V x‖)) := by
      dsimp only [f,g]
      ring
    rw [Real.norm_eq_abs, hfac, abs_mul, abs_mul, abs_of_nonneg (hWeight x).1, abs_of_nonneg hs₀]
    simpa only [mul_assoc] using
      mul_le_mul (mul_le_mul (hWeight x).2 hn (abs_nonneg _) hM) hs hs₀ (mul_nonneg hM hE)
  have arc : |(∫ x in S, f x)-(∫ x in S, g x)| ≤ M*(2*L*E*(2*H+E)) := by
    rw [← integral_sub hf hg.integrableOn]
    have hb := norm_setIntegral_le_of_norm_le_const (μ := volume)
      (show volume S < ⊤ from measure_Icc_lt_top) hpoint
    rw [Real.norm_eq_abs] at hb
    change _ ≤ M*E*(2*H+E)*volume.real (Set.Icc (-L) L) at hb
    rw [Real.volume_real_Icc, max_eq_left (by linarith : 0 ≤ L-(-L))] at hb
    exact hb.trans_eq (by ring)
  have tail : |∫ x in Sᶜ, g x| ≤ M*R := by
    rw [abs_of_nonneg (integral_nonneg hg₀)]
    calc
      _ ≤ ∫ x in Sᶜ, M*‖V x‖^2 :=
        integral_mono hg.integrableOn hdom.integrableOn hcomp
      _ = M*(∫ x in Sᶜ, ‖V x‖^2) := integral_const_mul _ _
      _ ≤ M*R := mul_le_mul_of_nonneg_left hTail hM
  change |(∫ x in S, f x)-(∫ x, g x)| ≤ _
  rw [← integral_add_compl (show MeasurableSet S from measurableSet_Icc) hg, ← sub_sub]
  calc
    _ ≤ |(∫ x in S, f x)-(∫ x in S, g x)| + |∫ x in Sᶜ, g x| := by
      rw [sub_eq_add_neg ((∫ x in S, f x)-(∫ x in S, g x)) (∫ x in Sᶜ, g x)]
      simpa only [abs_neg] using
        abs_add_le ((∫ x in S, f x)-(∫ x in S, g x)) (-(∫ x in Sᶜ, g x))
    _ ≤ M*(2*L*E*(2*H+E))+M*R := add_le_add arc tail
    _ = _ := by ring
