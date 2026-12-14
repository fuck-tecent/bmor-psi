import Mathlib
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ArithThesis3
import Conjectures.Goldbach.AlpogeErhArtinCubicNormTwist229.CubicField229

/-!
# Archimedean Gamma Factor Bounds for `K229`

Provides two independent estimates for the archimedean factors of any finite-order Hecke
character `ψ : CFT.Hecke K229`:
1. `norm_gammaFactor_ratio_neg_half`: exact polynomial bound `(1 + |t|) ^ 2` on the
   functional-equation Gamma ratio at `Re s = -1/2`, proved using only `Complex.Gamma_add_one`
   and `Complex.Gamma_conj`.
2. `exists_norm_invArch_strip_exp_bound`: crude single-exponential bound
   `‖ψ.invArch s‖ ≤ C * exp (6 * π * |s.im|)` on `-1/2 ≤ Re s ≤ 2` via Euler's reflection formula.
-/

namespace CubicTracePrefix

open NumberField Complex MeasureTheory Set
open AlpogeCubic229
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT Thesis
open scoped BigOperators Classical NumberField Topology FourierTransform ComplexConjugate

noncomputable section

/-- Exact norm of `Gammaℝ (1 - s + a) / Gammaℝ (s + a)` at `Re s = -1/2` for `a ∈ {0, 1}`:
uses only `Complex.Gamma_add_one` and `Complex.Gamma_conj`. -/
lemma norm_gammaℝ_ratio_neg_half (a : ℕ) (ha : a = 0 ∨ a = 1) (t : ℝ) :
    ‖(Complex.Gammaℝ (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I + (a : ℂ)))⁻¹ *
      Complex.Gammaℝ (1 - (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I) + (a : ℂ))‖ ≤ 1 + |t| := by
  let s : ℂ := ((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hpi_gt1 : (1 : ℝ) < Real.pi := lt_trans (by norm_num) Real.pi_gt_three
  rw [Complex.Gammaℝ_def, Complex.Gammaℝ_def, mul_inv,
    show (((Real.pi : ℂ) ^ (-(s + (a : ℂ)) / 2))⁻¹ * (Complex.Gamma ((s + (a : ℂ)) / 2))⁻¹) *
        ((Real.pi : ℂ) ^ (-(1 - s + (a : ℂ)) / 2) * Complex.Gamma ((1 - s + (a : ℂ)) / 2)) =
      (((Real.pi : ℂ) ^ (-(s + (a : ℂ)) / 2))⁻¹ * (Real.pi : ℂ) ^ (-(1 - s + (a : ℂ)) / 2)) *
      ((Complex.Gamma ((s + (a : ℂ)) / 2))⁻¹ * Complex.Gamma ((1 - s + (a : ℂ)) / 2)) by ring,
    norm_mul, norm_mul, norm_inv]
  have hpi_norm : ‖(Real.pi : ℂ) ^ (-(s + (a : ℂ)) / 2)‖⁻¹ *
      ‖(Real.pi : ℂ) ^ (-(1 - s + (a : ℂ)) / 2)‖ ≤ 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hpi_pos, Complex.norm_cpow_eq_rpow_re_of_pos hpi_pos]
    have hr1 : (-(s + (a : ℂ)) / 2).re = 1 / 4 - (a : ℝ) / 2 := by simp [s]; ring
    have hr2 : (-(1 - s + (a : ℂ)) / 2).re = -3 / 4 - (a : ℝ) / 2 := by simp [s]; ring
    rw [hr1, hr2, ← Real.rpow_neg hpi_pos.le, ← Real.rpow_add hpi_pos]
    have hexp : -(1 / 4 - (a : ℝ) / 2) + (-3 / 4 - (a : ℝ) / 2) = -1 := by ring
    rw [hexp, Real.rpow_neg_one]
    exact inv_le_one_of_one_le₀ hpi_gt1.le
  have hgam_norm : ‖(Complex.Gamma ((s + (a : ℂ)) / 2))⁻¹ *
      Complex.Gamma ((1 - s + (a : ℂ)) / 2)‖ ≤ 1 + |t| := by
    rcases ha with rfl | rfl
    · have hconj : starRingEnd ℂ ((1 - s + (0 : ℕ)) / 2) = (s + (0 : ℕ)) / 2 + 1 := by
        apply Complex.ext
        · simp [s, map_div₀, map_add, map_sub, map_one, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
          norm_num
        · simp [s, map_div₀, map_add, map_sub, map_one, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
      have hs2_ne : (s + (0 : ℕ)) / 2 ≠ 0 := by
        intro h0; have := congrArg Complex.re h0; simp [s] at this
      have hGadd := Complex.Gamma_add_one ((s + (0 : ℕ)) / 2) hs2_ne
      have hGnorm : ‖Complex.Gamma ((1 - s + (0 : ℕ)) / 2)‖ =
          ‖(s + (0 : ℕ)) / 2‖ * ‖Complex.Gamma ((s + (0 : ℕ)) / 2)‖ := by
        calc
          ‖Complex.Gamma ((1 - s + (0 : ℕ)) / 2)‖
              = ‖starRingEnd ℂ (Complex.Gamma ((1 - s + (0 : ℕ)) / 2))‖ := (Complex.norm_conj _).symm
          _ = ‖Complex.Gamma (starRingEnd ℂ ((1 - s + (0 : ℕ)) / 2))‖ := by rw [Complex.Gamma_conj]
          _ = ‖Complex.Gamma ((s + (0 : ℕ)) / 2 + 1)‖ := by rw [hconj]
          _ = ‖(s + (0 : ℕ)) / 2 * Complex.Gamma ((s + (0 : ℕ)) / 2)‖ := by rw [hGadd]
          _ = _ := norm_mul _ _
      have hGne : ‖Complex.Gamma ((s + (0 : ℕ)) / 2)‖ ≠ 0 := by
        have hre : 0 < ((s + (0 : ℕ)) / 2 + 1).re := by simp [s]; norm_num
        have h1 : Complex.Gamma ((s + (0 : ℕ)) / 2 + 1) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hre
        rw [hGadd] at h1
        exact norm_ne_zero_iff.mpr (right_ne_zero_of_mul h1)
      rw [norm_mul, norm_inv, hGnorm, mul_left_comm, inv_mul_cancel₀ hGne, mul_one]
      have hbound : ‖s‖ ≤ 1 / 2 + |t| := by
        dsimp [s]
        calc
          ‖((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I‖ ≤ ‖((-1 / 2 : ℝ) : ℂ)‖ + ‖(t : ℂ) * I‖ := norm_add_le _ _
          _ = 1 / 2 + |t| := by simp [Complex.norm_real, Real.norm_eq_abs]
      rw [Nat.cast_zero, add_zero, norm_div, Complex.norm_ofNat]
      linarith [abs_nonneg t]
    · have hconj : (1 - s + (1 : ℕ)) / 2 = starRingEnd ℂ ((s + (1 : ℕ)) / 2) + 1 := by
        apply Complex.ext
        · simp [s, map_div₀, map_add, map_one, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
          norm_num
        · simp [s, map_div₀, map_add, map_one, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
      have hc_ne : starRingEnd ℂ ((s + (1 : ℕ)) / 2) ≠ 0 := by
        intro h0
        have := congrArg Complex.re h0
        simp [s, map_div₀, map_add, map_one, map_ofNat, Complex.conj_ofReal, Complex.conj_I] at this
        norm_num at this
      have hGadd := Complex.Gamma_add_one (starRingEnd ℂ ((s + (1 : ℕ)) / 2)) hc_ne
      have hGne : ‖Complex.Gamma ((s + (1 : ℕ)) / 2)‖ ≠ 0 :=
        norm_ne_zero_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by simp [s]; norm_num))
      have hGnorm : ‖Complex.Gamma ((1 - s + (1 : ℕ)) / 2)‖ =
          ‖(s + (1 : ℕ)) / 2‖ * ‖Complex.Gamma ((s + (1 : ℕ)) / 2)‖ := by
        rw [hconj, hGadd, norm_mul, Complex.norm_conj, Complex.Gamma_conj, Complex.norm_conj]
      rw [norm_mul, norm_inv, hGnorm, mul_left_comm, inv_mul_cancel₀ hGne, mul_one]
      have h1 : s + (1 : ℕ) = ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I := by
        apply Complex.ext <;> simp [s] <;> norm_num
      rw [h1, norm_div, Complex.norm_ofNat]
      have h2 : ‖((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I‖ ≤ 1 / 2 + |t| := by
        calc
          ‖((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I‖ ≤ ‖((1 / 2 : ℝ) : ℂ)‖ + ‖(t : ℂ) * I‖ := norm_add_le _ _
          _ = 1 / 2 + |t| := by simp [Complex.norm_real, Real.norm_eq_abs]
      linarith [abs_nonneg t]
  calc
    _ ≤ 1 * (1 + |t|) := mul_le_mul hpi_norm hgam_norm (norm_nonneg _) zero_le_one
    _ = 1 + |t| := one_mul _

/-- Same Gamma ratio bound for complex infinite places at `Re s = -1/2`. -/
lemma norm_gammaℂ_ratio_neg_half (t : ℝ) :
    ‖((Real.pi : ℂ) * Complex.Gammaℂ (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I))⁻¹ *
      ((Real.pi : ℂ) * Complex.Gammaℂ (1 - (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)))‖ ≤
      (1 + |t|) ^ 2 := by
  let s : ℂ := ((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [← Complex.Gammaℝ_mul_Gammaℝ_add_one, ← Complex.Gammaℝ_mul_Gammaℝ_add_one]
  have hsimp : ((Real.pi : ℂ) * (Complex.Gammaℝ s * Complex.Gammaℝ (s + 1)))⁻¹ *
      ((Real.pi : ℂ) * (Complex.Gammaℝ (1 - s) * Complex.Gammaℝ (1 - s + 1))) =
      ((Complex.Gammaℝ (s + (0 : ℕ)))⁻¹ * Complex.Gammaℝ (1 - s + (0 : ℕ))) *
      ((Complex.Gammaℝ (s + (1 : ℕ)))⁻¹ * Complex.Gammaℝ (1 - s + (1 : ℕ))) := by
    simp only [Nat.cast_zero, add_zero, Nat.cast_one]
    field_simp [hpi]
  rw [hsimp, norm_mul, sq]
  exact mul_le_mul (norm_gammaℝ_ratio_neg_half 0 (Or.inl rfl) t)
    (norm_gammaℝ_ratio_neg_half 1 (Or.inr rfl) t) (norm_nonneg _) (by positivity)

/-- Combined infinite-place Gamma ratio bound at `Re s = -1/2`. -/
lemma norm_gammaFactor_ratio_neg_half (ψ : CFT.Hecke K229) (w : InfinitePlace K229) (t : ℝ) :
    ‖(ψ.gammaFactor w (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I))⁻¹ *
      ψ⁻¹.gammaFactor w (1 - (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I))‖ ≤ (1 + |t|) ^ 2 := by
  unfold CFT.Hecke.gammaFactor
  rw [CFT.Hecke.parityBit_inv]
  split_ifs
  · have h1 := norm_gammaℝ_ratio_neg_half (ψ.parityBit w) (ψ.parityBit_small w) t
    have h2 : 1 + |t| ≤ (1 + |t|) ^ 2 := by nlinarith [abs_nonneg t]
    exact h1.trans h2
  · exact norm_gammaℂ_ratio_neg_half t

/-- Nonvanishing of `ψ.invArch` on `Re s = -1/2`. -/
lemma invArch_ne_neg_half (ψ : CFT.Hecke K229) (t : ℝ) :
    ψ.invArch (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I) ≠ 0 := by
  let s : ℂ := ((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I
  unfold CFT.Hecke.invArch
  refine Finset.prod_ne_zero_iff.mpr fun w _ => inv_ne_zero ?_
  unfold CFT.Hecke.gammaFactor
  have hGammaℝ_ne : ∀ z : ℂ, (∀ m : ℕ, z ≠ -(2 * (m : ℂ))) → Complex.Gammaℝ z ≠ 0 := fun z hz h0 => by
    obtain ⟨m, hm⟩ := Complex.Gammaℝ_eq_zero_iff.mp h0
    exact hz m (by simpa [mul_comm] using hm)
  split_ifs
  · refine hGammaℝ_ne _ fun m hm => ?_
    have hre := congrArg Complex.re hm
    simp at hre
    rcases ψ.parityBit_small w with h0 | h1
    · rw [h0] at hre; push_cast at hre; norm_num at hre
      rcases (by omega : m = 0 ∨ 1 ≤ m) with rfl | hm1
      · norm_num at hre
      · have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
        linarith
    · rw [h1] at hre; push_cast at hre; norm_num at hre; linarith [Nat.cast_nonneg (α := ℝ) m]
  · rw [← Complex.Gammaℝ_mul_Gammaℝ_add_one]
    refine mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) (mul_ne_zero ?_ ?_)
    · refine hGammaℝ_ne _ fun m hm => ?_
      have hre := congrArg Complex.re hm
      simp at hre
      norm_num at hre
      rcases (by omega : m = 0 ∨ 1 ≤ m) with rfl | hm1
      · norm_num at hre
      · have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
        linarith
    · exact Complex.Gammaℝ_ne_zero_of_re_pos (by simp; norm_num)

/-- Exponential bound on `‖(Complex.Gamma z)⁻¹‖` for `-1/4 ≤ z.re ≤ 3`. -/
lemma exists_norm_inv_Gamma_exp_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, -(1 / 4 : ℝ) ≤ z.re → z.re ≤ 3 →
      ‖(Complex.Gamma z)⁻¹‖ ≤ C * Real.exp (Real.pi * |z.im|) := by
  let box : Set ℂ := Set.Icc (-(1 / 4 : ℝ)) 3 ×ℂ Set.Icc (-1 : ℝ) 1
  have hbox_cpt : IsCompact box := isCompact_Icc.reProdIm isCompact_Icc
  have hcont_inv : Continuous (fun z : ℂ => (Complex.Gamma z)⁻¹) := by
    simpa [one_div] using Complex.differentiable_one_div_Gamma.continuous
  obtain ⟨M_box, hM_box⟩ := hbox_cpt.exists_bound_of_continuousOn hcont_inv.continuousOn
  have hcont_rGam : ContinuousOn Real.Gamma (Set.Icc (1 / 2 : ℝ) (3 / 2)) :=
    fun x hx => (Real.differentiableAt_Gamma (fun m => by
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith [hx.1])).continuousAt.continuousWithinAt
  obtain ⟨M_gam, hM_gam⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_rGam
  have hstrip_left : ∀ w : ℂ, -(1 / 2 : ℝ) ≤ w.re → w.re ≤ 1 / 2 →
      ‖(Complex.Gamma w)⁻¹‖ ≤ (max 1 M_gam) * Real.exp (Real.pi * |w.im|) := by
    intro w hw1 hw2
    have href := Complex.Gamma_mul_Gamma_one_sub w
    have hre1 : (1 / 2 : ℝ) ≤ (1 - w).re ∧ (1 - w).re ≤ 3 / 2 := by
      simp; constructor <;> linarith
    have hG_pos : Complex.Gamma (1 - w) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith [hre1.1])
    have hinv_eq : (Complex.Gamma w)⁻¹ = Complex.sin (Real.pi * w) / Real.pi * Complex.Gamma (1 - w) := by
      by_cases hGw : Complex.Gamma w = 0
      · rw [hGw, inv_zero]
        have hsin0 : Complex.sin (Real.pi * w) = 0 := by
          have hex : ∃ n : ℕ, w = -(n : ℂ) := by
            by_contra hno
            push Not at hno
            exact Complex.Gamma_ne_zero hno hGw
          obtain ⟨n, rfl⟩ := hex
          rw [mul_neg, Complex.sin_neg, mul_comm (Real.pi : ℂ), Complex.sin_nat_mul_pi, neg_zero]
        simp [hsin0]
      · have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        have hsin_ne : Complex.sin (Real.pi * w) ≠ 0 := by
          intro h0
          rw [h0, div_zero] at href
          exact mul_ne_zero hGw hG_pos href
        rw [div_mul_eq_mul_div, eq_div_iff hpi_ne, inv_mul_eq_iff_eq_mul₀ hGw]
        have h1 := (eq_div_iff hsin_ne).mp href
        linear_combination -h1
    have hsin_bd : ‖Complex.sin (Real.pi * w)‖ ≤ Real.exp (Real.pi * |w.im|) := by
      rw [Complex.sin]
      have h1 : ‖Complex.exp (-(Real.pi * w) * I)‖ = Real.exp (Real.pi * w.im) := by
        rw [Complex.norm_exp]; congr 1; simp [mul_comm]
      have h2 : ‖Complex.exp ((Real.pi * w) * I)‖ = Real.exp (-(Real.pi * w.im)) := by
        rw [Complex.norm_exp]; congr 1; simp [mul_comm]
      have h3 : Real.exp (Real.pi * w.im) ≤ Real.exp (Real.pi * |w.im|) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_abs_self _) Real.pi_pos.le)
      have h4 : Real.exp (-(Real.pi * w.im)) ≤ Real.exp (Real.pi * |w.im|) :=
        Real.exp_le_exp.mpr (by
          rw [← mul_neg]
          exact mul_le_mul_of_nonneg_left (neg_le_abs _) Real.pi_pos.le)
      calc
        ‖(Complex.exp (-(Real.pi * w) * I) - Complex.exp ((Real.pi * w) * I)) * I / 2‖
            = ‖Complex.exp (-(Real.pi * w) * I) - Complex.exp ((Real.pi * w) * I)‖ / 2 := by
              rw [norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
        _ ≤ (‖Complex.exp (-(Real.pi * w) * I)‖ + ‖Complex.exp ((Real.pi * w) * I)‖) / 2 :=
          div_le_div_of_nonneg_right (norm_sub_le _ _) (by norm_num)
        _ ≤ (Real.exp (Real.pi * |w.im|) + Real.exp (Real.pi * |w.im|)) / 2 := by linarith
        _ = Real.exp (Real.pi * |w.im|) := by ring
    have hGam_bd : ‖Complex.Gamma (1 - w)‖ ≤ max 1 M_gam := by
      have hre_pos : 0 < (1 - w).re := by linarith [hre1.1]
      have h1 : ‖Complex.Gamma (1 - w)‖ ≤ Real.Gamma (1 - w).re := by
        rw [Complex.Gamma_eq_integral hre_pos, Real.Gamma_eq_integral hre_pos]
        refine (norm_integral_le_integral_norm _).trans_eq ?_
        refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
          Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re, Complex.one_re]
      have h2 : ‖Real.Gamma (1 - w).re‖ ≤ M_gam := hM_gam (1 - w).re hre1
      have h3 : Real.Gamma (1 - w).re ≤ M_gam := by
        rwa [Real.norm_eq_abs, abs_of_pos (Real.Gamma_pos_of_pos hre_pos)] at h2
      exact (h1.trans h3).trans (le_max_right _ _)
    rw [hinv_eq, norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    have hpi_ge1 : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
    calc
      ‖Complex.sin (Real.pi * w)‖ / Real.pi * ‖Complex.Gamma (1 - w)‖
          ≤ Real.exp (Real.pi * |w.im|) / 1 * max 1 M_gam := by
            refine mul_le_mul (div_le_div₀ (Real.exp_pos _).le hsin_bd zero_lt_one hpi_ge1)
              hGam_bd (norm_nonneg _) (by positivity)
      _ = max 1 M_gam * Real.exp (Real.pi * |w.im|) := by ring
  have hstep : ∀ z : ℂ, 1 ≤ |z.im| → ‖(Complex.Gamma z)⁻¹‖ ≤ ‖(Complex.Gamma (z - 1))⁻¹‖ := by
    intro z hz
    have hzm1 : z - 1 ≠ 0 := by
      intro h0; have := congrArg Complex.im h0; simp at this; rw [this] at hz; norm_num at hz
    have hadd := Complex.Gamma_add_one (z - 1) hzm1
    rw [sub_add_cancel] at hadd
    rw [hadd, mul_inv, norm_mul, norm_inv]
    have hnorm_ge1 : 1 ≤ ‖z - 1‖ := hz.trans (by simpa using Complex.abs_im_le_norm (z - 1))
    calc
      ‖z - 1‖⁻¹ * ‖(Complex.Gamma (z - 1))⁻¹‖ ≤ 1 * ‖(Complex.Gamma (z - 1))⁻¹‖ :=
        mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hnorm_ge1) (norm_nonneg _)
      _ = _ := one_mul _
  refine ⟨max 1 (max M_box M_gam), by positivity, fun z hz1 hz2 => ?_⟩
  by_cases him : |z.im| ≤ 1
  · have hmem : z ∈ box := ⟨⟨hz1, hz2⟩, abs_le.mp him⟩
    have h1 : ‖(Complex.Gamma z)⁻¹‖ ≤ max 1 (max M_box M_gam) :=
      (hM_box z hmem).trans ((le_max_left _ _).trans (le_max_right _ _))
    have hexp : 1 ≤ Real.exp (Real.pi * |z.im|) := Real.one_le_exp (by positivity)
    calc
      ‖(Complex.Gamma z)⁻¹‖ ≤ max 1 (max M_box M_gam) * 1 := by linarith
      _ ≤ max 1 (max M_box M_gam) * Real.exp (Real.pi * |z.im|) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
  · push Not at him
    have h1 : 1 ≤ |z.im| := him.le
    have hC_ge : max 1 M_gam ≤ max 1 (max M_box M_gam) :=
      max_le (le_max_left _ _) ((le_max_right _ _).trans (le_max_right _ _))
    have hfinish : ∀ w : ℂ, -(1 / 2 : ℝ) ≤ w.re → w.re ≤ 1 / 2 → |w.im| = |z.im| →
        ‖(Complex.Gamma w)⁻¹‖ ≤ max 1 (max M_box M_gam) * Real.exp (Real.pi * |z.im|) := by
      intro w hw1 hw2 hwim
      rw [← hwim]
      exact (hstrip_left w hw1 hw2).trans (mul_le_mul_of_nonneg_right hC_ge (Real.exp_pos _).le)
    by_cases hre1 : z.re ≤ 1 / 2
    · exact hfinish z (by linarith) hre1 rfl
    · by_cases hre2 : z.re ≤ 3 / 2
      · exact (hstep z h1).trans (hfinish (z - 1) (by simp; linarith) (by simp; linarith) (by simp))
      · by_cases hre3 : z.re ≤ 5 / 2
        · have h12 := (hstep z h1).trans (hstep (z - 1) (by simpa using h1))
          exact h12.trans (hfinish (z - 1 - 1) (by simp; linarith) (by simp; linarith) (by simp))
        · have h123 := ((hstep z h1).trans (hstep (z - 1) (by simpa using h1))).trans
            (hstep (z - 1 - 1) (by simpa using h1))
          exact h123.trans (hfinish (z - 1 - 1 - 1) (by simp; linarith) (by simp; linarith) (by simp))

/-- Crude exponential bound on `‖ψ.invArch s‖` for `-1/2 ≤ s.re ≤ 2`, uniform in `ψ`. -/
lemma exists_norm_invArch_strip_exp_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (ψ : CFT.Hecke K229) (s : ℂ), -(1 / 2 : ℝ) ≤ s.re → s.re ≤ 2 →
      ‖ψ.invArch s‖ ≤ C * Real.exp (6 * Real.pi * |s.im|) := by
  obtain ⟨C_G, hC_G_pos, hC_G⟩ := exists_norm_inv_Gamma_exp_bound
  have hGammaℝ_bd : ∀ z : ℂ, -(1 / 2 : ℝ) ≤ z.re → z.re ≤ 3 →
      ‖(Complex.Gammaℝ z)⁻¹‖ ≤ (Real.pi ^ (3 / 2 : ℝ) * C_G) * Real.exp (Real.pi * |z.im|) := by
    intro z hz1 hz2
    rw [Complex.Gammaℝ_def, mul_inv, norm_mul, norm_inv,
      Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
    have hre : (-z / 2).re = -z.re / 2 := by simp
    rw [hre, ← Real.rpow_neg Real.pi_pos.le, neg_div]
    rw [neg_neg]
    have hpi_le : Real.pi ^ (z.re / 2) ≤ Real.pi ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three]) (by linarith)
    have hG := hC_G (z / 2) (by simp; linarith) (by simp; linarith)
    have him : |(z / 2).im| ≤ |z.im| := by
      simp [abs_div]
    have hexp : Real.exp (Real.pi * |(z / 2).im|) ≤ Real.exp (Real.pi * |z.im|) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left him Real.pi_pos.le)
    calc
      Real.pi ^ (z.re / 2) * ‖(Complex.Gamma (z / 2))⁻¹‖
          ≤ Real.pi ^ (3 / 2 : ℝ) * (C_G * Real.exp (Real.pi * |z.im|)) :=
            mul_le_mul hpi_le (hG.trans (mul_le_mul_of_nonneg_left hexp hC_G_pos.le))
              (norm_nonneg _) (by positivity)
      _ = _ := by ring
  let M1 : ℝ := max 1 (Real.pi ^ (3 / 2 : ℝ) * C_G)
  let M2 : ℝ := max M1 (M1 ^ 2)
  have hM2_ge1 : 1 ≤ M2 := (le_max_left 1 _).trans (le_max_left _ _)
  have hfac : ∀ (ψ : CFT.Hecke K229) (w : InfinitePlace K229) (s : ℂ),
      -(1 / 2 : ℝ) ≤ s.re → s.re ≤ 2 →
      ‖(ψ.gammaFactor w s)⁻¹‖ ≤ M2 * Real.exp (2 * Real.pi * |s.im|) := by
    intro ψ w s hs1 hs2
    unfold CFT.Hecke.gammaFactor
    split_ifs
    · have ha : (ψ.parityBit w : ℝ) ≤ 1 := by
        rcases ψ.parityBit_small w with h0 | h1
        · simp [h0]
        · simp [h1]
      have h1 := hGammaℝ_bd (s + ψ.parityBit w) (by simp; linarith [Nat.cast_nonneg (α := ℝ) (ψ.parityBit w)])
        (by simp; linarith)
      have him : |(s + ψ.parityBit w).im| = |s.im| := by simp
      rw [him] at h1
      have hexp : Real.exp (Real.pi * |s.im|) ≤ Real.exp (2 * Real.pi * |s.im|) :=
        Real.exp_le_exp.mpr (by linarith [mul_nonneg Real.pi_pos.le (abs_nonneg s.im)])
      have hM : Real.pi ^ (3 / 2 : ℝ) * C_G ≤ M2 := (le_max_right _ _).trans (le_max_left _ _)
      exact h1.trans (mul_le_mul hM hexp (Real.exp_pos _).le (by positivity))
    · rw [← Complex.Gammaℝ_mul_Gammaℝ_add_one, mul_inv, mul_inv, norm_mul, norm_mul, norm_inv,
        Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      have hpi_inv : Real.pi⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
      have h1 := (hGammaℝ_bd s hs1 (by linarith)).trans
        (mul_le_mul_of_nonneg_right (le_max_right 1 _) (Real.exp_pos _).le)
      have h2 := (hGammaℝ_bd (s + 1) (by simp; linarith) (by simp; linarith)).trans
        (mul_le_mul_of_nonneg_right (le_max_right 1 _) (Real.exp_pos _).le)
      simp only [Complex.add_im, Complex.one_im, add_zero] at h2
      calc
        Real.pi⁻¹ * (‖(Complex.Gammaℝ s)⁻¹‖ * ‖(Complex.Gammaℝ (s + 1))⁻¹‖)
            ≤ 1 * ((M1 * Real.exp (Real.pi * |s.im|)) * (M1 * Real.exp (Real.pi * |s.im|))) :=
              mul_le_mul hpi_inv (mul_le_mul h1 h2 (norm_nonneg _) (by positivity))
                (by positivity) zero_le_one
        _ = M1 ^ 2 * Real.exp (2 * Real.pi * |s.im|) := by
              rw [one_mul, show M1 * Real.exp (Real.pi * |s.im|) * (M1 * Real.exp (Real.pi * |s.im|)) =
                M1 ^ 2 * (Real.exp (Real.pi * |s.im|) * Real.exp (Real.pi * |s.im|)) by ring,
                ← Real.exp_add]; congr 2; ring
        _ ≤ M2 * Real.exp (2 * Real.pi * |s.im|) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  have hcard : Fintype.card (InfinitePlace K229) ≤ 3 := by
    rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces]
    have hsum := InfinitePlace.card_add_two_mul_card_eq_rank K229
    rw [AlpogeCubic229.finrank_K229] at hsum
    omega
  refine ⟨M2 ^ 3, by positivity, fun ψ s hs1 hs2 => ?_⟩
  unfold CFT.Hecke.invArch
  rw [norm_prod]
  calc
    ∏ w : InfinitePlace K229, ‖(ψ.gammaFactor w s)⁻¹‖
        ≤ ∏ _w : InfinitePlace K229, (M2 * Real.exp (2 * Real.pi * |s.im|)) :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun w _ => hfac ψ w s hs1 hs2)
    _ = (M2 * Real.exp (2 * Real.pi * |s.im|)) ^ Fintype.card (InfinitePlace K229) := by
          rw [Finset.prod_const, Finset.card_univ]
    _ ≤ (M2 * Real.exp (2 * Real.pi * |s.im|)) ^ 3 :=
          pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hM2_ge1 (Real.one_le_exp (by positivity))) hcard
    _ = M2 ^ 3 * Real.exp (6 * Real.pi * |s.im|) := by
          rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring

/-- Complex Gaussian self-duality (keeps archimedean local zeta bound agnostic to place type). -/
private lemma complex_gaussian_self_dual (y : ℂ) :
    2 * 𝓕 (fun z : ℂ => (Real.exp (-(2 * Real.pi) * ‖z‖ ^ 2) : ℂ)) (conj (2 * y)) =
      (Real.exp (-(2 * Real.pi) * ‖y‖ ^ 2) : ℂ) := by
  have hb : 0 < (2 * (Real.pi : ℂ)).re := by simp [Real.pi_pos]
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  simp only [Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow,
    Complex.ofReal_ofNat]
  rw [fourier_gaussian_innerProductSpace hb, Complex.finrank_real_complex, Nat.cast_ofNat,
    div_self (by norm_num : (2 : ℂ) ≠ 0), Complex.cpow_one, ← mul_assoc,
    show (2 : ℂ) * (Real.pi / (2 * (Real.pi : ℂ))) = 1 by field_simp,
    one_mul, Complex.norm_conj, norm_mul, Complex.norm_ofNat, Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  congr 1; field_simp

/-- At every infinite place `w`, `ψ⁻¹.localZeta (.inf w) (hat ψ.standard (.inf w)) s`
has the same norm as `ψ⁻¹.gammaFactor w s`. -/
lemma norm_localZeta_hat_inf (ψ : CFT.Hecke K229) (w : InfinitePlace K229)
    {s : ℂ} (hs : 0 < s.re) :
    ‖ψ⁻¹.localZeta (.inf w) (Thesis.hat ψ.standard (.inf w)) s‖ = ‖ψ⁻¹.gammaFactor w s‖ := by
  rcases w.isReal_or_isComplex with hw | hw
  · rw [Thesis.hat, ψ.standard_real hw,
      Place.Infinity.fourier_wave_small hw (ψ.parityBit_small w),
      CFT.Hecke.localZeta_mul, ← CFT.Hecke.parityBit_inv, ← ψ⁻¹.standard_real hw,
      ψ⁻¹.localZeta_standard_inf w hs, norm_mul, norm_pow, norm_neg, Complex.norm_I, one_pow, one_mul]
  · have hhat : Thesis.hat ψ.standard (.inf w) = ψ⁻¹.standard (.inf w) := by
      rw [Thesis.hat, ψ.standard_complex hw, ψ⁻¹.standard_complex hw,
        Place.Infinity.fourier_complex hw (fun y : ℂ => (Real.exp (-(2 * Real.pi) * ‖y‖ ^ 2) : ℂ))]
      funext x
      rw [map_mul, map_ofNat]
      exact complex_gaussian_self_dual _
    rw [hhat, ψ⁻¹.localZeta_standard_inf w hs]

end

end CubicTracePrefix
