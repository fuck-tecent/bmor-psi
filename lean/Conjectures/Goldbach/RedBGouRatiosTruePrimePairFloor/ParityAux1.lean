import Conjectures.Goldbach.RedBGouRatiosTruePrimePairFloor.Objects
import Conjectures.Goldbach.GouSquareTwistedReciprocalRatios.Zeta.AnalyticToolsGammaStirling

/-!
Helpers for the PARITY family: Gamma bounds on vertical lines (from the library Stirling strip
bounds plus compactness), norms of sine and cosine.
-/

namespace GouB2

lemma norm_sin_le (w : ℂ) : ‖Complex.sin w‖ ≤ Real.exp |w.im| := by
  rw [Complex.sin]
  have h1 : ‖Complex.exp (-w * Complex.I)‖ ≤ Real.exp |w.im| := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have : (-w * Complex.I).re = w.im := by simp
    rw [this]; exact le_abs_self _
  have h2 : ‖Complex.exp (w * Complex.I)‖ ≤ Real.exp |w.im| := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have : (w * Complex.I).re = -w.im := by simp
    rw [this]; exact neg_le_abs _
  calc ‖(Complex.exp (-w * Complex.I) - Complex.exp (w * Complex.I)) * Complex.I / 2‖
      = ‖Complex.exp (-w * Complex.I) - Complex.exp (w * Complex.I)‖ / 2 := by simp
    _ ≤ (Real.exp |w.im| + Real.exp |w.im|) / 2 := by
        gcongr
        exact (norm_sub_le _ _).trans (add_le_add h1 h2)
    _ = Real.exp |w.im| := by ring

lemma norm_cos_le (w : ℂ) : ‖Complex.cos w‖ ≤ Real.exp |w.im| := by
  rw [Complex.cos]
  have h1 : ‖Complex.exp (-w * Complex.I)‖ ≤ Real.exp |w.im| := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have : (-w * Complex.I).re = w.im := by simp
    rw [this]; exact le_abs_self _
  have h2 : ‖Complex.exp (w * Complex.I)‖ ≤ Real.exp |w.im| := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have : (w * Complex.I).re = -w.im := by simp
    rw [this]; exact neg_le_abs _
  calc ‖(Complex.exp (w * Complex.I) + Complex.exp (-w * Complex.I)) / 2‖
      = ‖Complex.exp (w * Complex.I) + Complex.exp (-w * Complex.I)‖ / 2 := by simp
    _ ≤ (Real.exp |w.im| + Real.exp |w.im|) / 2 := by
        gcongr
        exact (norm_add_le _ _).trans (add_le_add h2 h1)
    _ = Real.exp |w.im| := by ring

/-- Gamma is bounded above and below on compact pieces of the right half plane. -/
lemma gamma_compact_bounds (σ₁ σ₂ : ℝ) (h : 0 < σ₁) :
    ∃ c C : ℝ, 0 < c ∧ ∀ σ ∈ Set.Icc σ₁ σ₂, ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      c ≤ ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ∧
      ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C := by
  have hKc : IsCompact (Set.Icc σ₁ σ₂ ×ˢ Set.Icc (-1 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have hrepos : ∀ p ∈ (Set.Icc σ₁ σ₂ ×ˢ Set.Icc (-1 : ℝ) 1),
      0 < ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I).re := by
    intro p hp
    have hp1 : 0 < p.1 := lt_of_lt_of_le h hp.1.1
    simpa using hp1
  have hcont : ContinuousOn
      (fun p : ℝ × ℝ => ‖Complex.Gamma ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)‖)
      (Set.Icc σ₁ σ₂ ×ˢ Set.Icc (-1 : ℝ) 1) := by
    intro p hp
    have hre := hrepos p hp
    have hG : ContinuousAt Complex.Gamma ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) :=
      (Complex.differentiableAt_Gamma _ (fun m hm => by
        rw [hm] at hre
        simp at hre
        linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])).continuousAt
    have hin : ContinuousAt (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) p := by
      fun_prop
    exact ((hG.comp_of_eq hin rfl).norm).continuousWithinAt
  by_cases hne : (Set.Icc σ₁ σ₂ ×ˢ Set.Icc (-1 : ℝ) 1).Nonempty
  · obtain ⟨pm, hpm, hmin⟩ := hKc.exists_isMinOn hne hcont
    obtain ⟨pM, hpM, hmax⟩ := hKc.exists_isMaxOn hne hcont
    refine ⟨‖Complex.Gamma ((pm.1 : ℂ) + (pm.2 : ℂ) * Complex.I)‖,
      ‖Complex.Gamma ((pM.1 : ℂ) + (pM.2 : ℂ) * Complex.I)‖,
      norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (hrepos pm hpm)), ?_⟩
    intro σ hσ t ht
    have hmem : ((σ, t) : ℝ × ℝ) ∈ (Set.Icc σ₁ σ₂ ×ˢ Set.Icc (-1 : ℝ) 1) := Set.mk_mem_prod hσ ht
    have h1 := isMinOn_iff.mp hmin (σ, t) hmem
    have h2 := isMaxOn_iff.mp hmax (σ, t) hmem
    dsimp only at h1 h2
    exact ⟨h1, h2⟩
  · refine ⟨1, 1, one_pos, ?_⟩
    intro σ hσ t ht
    exact (hne ⟨(σ, t), Set.mk_mem_prod hσ ht⟩).elim

/-- Upper bound `|Γ(σ+it)| ≤ C exp(-π|t|/2)` on a line with `0 < σ ≤ 1/2`. -/
lemma gamma_upper_line (σ : ℝ) (h0 : 0 < σ) (h1 : σ ≤ 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ,
      ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C * Real.exp (-(Real.pi / 2) * |t|) := by
  obtain ⟨cS, CS, hcS, hcCS, hS⟩ :=
    AnalyticNumberTheory.AnalyticTools.Gamma.norm_complex_gamma_strip_bounds σ σ
  obtain ⟨cK, CK, hcK, hK⟩ := gamma_compact_bounds σ σ h0
  have hσ : σ ∈ Set.Icc σ σ := ⟨le_rfl, le_rfl⟩
  have hCS : 0 < CS := lt_of_lt_of_le hcS hcCS
  refine ⟨CS + |CK| * Real.exp (Real.pi / 2), by positivity, ?_⟩
  intro t
  by_cases ht : 1 ≤ |t|
  · have h := (hS hσ ht).2
    have hpow : |t| ^ (σ - 1 / 2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos ht (by linarith)
    have hE : 0 < Real.exp (-(Real.pi / 2) * |t|) := Real.exp_pos _
    calc ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ CS * Real.exp (-(Real.pi / 2) * |t|) * |t| ^ (σ - 1 / 2) := h
      _ ≤ CS * Real.exp (-(Real.pi / 2) * |t|) * 1 :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ ≤ (CS + |CK| * Real.exp (Real.pi / 2)) * Real.exp (-(Real.pi / 2) * |t|) := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_right (by linarith [show 0 ≤ |CK| * Real.exp (Real.pi / 2) by positivity]) hE.le
  · rw [not_le] at ht
    have htm : t ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp ht.le
    have h := (hK σ hσ t htm).2
    have hE : Real.exp (-(Real.pi / 2)) ≤ Real.exp (-(Real.pi / 2) * |t|) := by
      apply Real.exp_le_exp.mpr
      nlinarith [Real.pi_pos, abs_nonneg t]
    calc ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ CK := h
      _ ≤ |CK| := le_abs_self _
      _ = |CK| * Real.exp (Real.pi / 2) * Real.exp (-(Real.pi / 2)) := by
          rw [mul_assoc, ← Real.exp_add]; simp
      _ ≤ |CK| * Real.exp (Real.pi / 2) * Real.exp (-(Real.pi / 2) * |t|) :=
          mul_le_mul_of_nonneg_left hE (by positivity)
      _ ≤ (CS + |CK| * Real.exp (Real.pi / 2)) * Real.exp (-(Real.pi / 2) * |t|) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

/-- Lower bound `|Γ(σ+it)| ≥ c exp(-π|t|/2)` on a strip `1/2 ≤ σ₁ ≤ σ ≤ σ₂`. -/
lemma gamma_lower_strip (σ₁ σ₂ : ℝ) (h : 1 / 2 ≤ σ₁) :
    ∃ c : ℝ, 0 < c ∧ ∀ σ ∈ Set.Icc σ₁ σ₂, ∀ t : ℝ,
      c * Real.exp (-(Real.pi / 2) * |t|) ≤ ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)‖ := by
  obtain ⟨cS, CS, hcS, hcCS, hS⟩ :=
    AnalyticNumberTheory.AnalyticTools.Gamma.norm_complex_gamma_strip_bounds σ₁ σ₂
  obtain ⟨cK, CK, hcK, hK⟩ := gamma_compact_bounds σ₁ σ₂ (by linarith)
  refine ⟨min cS cK, lt_min hcS hcK, ?_⟩
  intro σ hσ t
  have hE : 0 < Real.exp (-(Real.pi / 2) * |t|) := Real.exp_pos _
  by_cases ht : 1 ≤ |t|
  · have h1 := (hS hσ ht).1
    have hpow : 1 ≤ |t| ^ (σ - 1 / 2) := Real.one_le_rpow ht (by linarith [hσ.1])
    calc min cS cK * Real.exp (-(Real.pi / 2) * |t|)
        ≤ cS * Real.exp (-(Real.pi / 2) * |t|) * 1 := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_right (min_le_left _ _) hE.le
      _ ≤ cS * Real.exp (-(Real.pi / 2) * |t|) * |t| ^ (σ - 1 / 2) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ ≤ _ := h1
  · rw [not_le] at ht
    have htm : t ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp ht.le
    have h1 := (hK σ hσ t htm).1
    have hE1 : Real.exp (-(Real.pi / 2) * |t|) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      nlinarith [Real.pi_pos, abs_nonneg t]
    calc min cS cK * Real.exp (-(Real.pi / 2) * |t|)
        ≤ cK * 1 := mul_le_mul (min_le_right _ _) hE1 hE.le hcK.le
      _ = cK := mul_one _
      _ ≤ _ := h1

end GouB2
