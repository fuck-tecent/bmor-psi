import Mathlib
import Conjectures.Goldbach.Chen1978GoldbachUpperBoundConstant39171.Defs
import Conjectures.Goldbach.Chen1978GoldbachUpperBoundConstant39171.WeightedInequalities
import Conjectures.Goldbach.Chen1978GoldbachUpperBoundConstant39171.MertensAndRough
import Conjectures.Goldbach.Chen1978GoldbachUpperBoundConstant39171.SwitchedSieveCore
import Conjectures.Goldbach.Chen1978GoldbachUpperBoundConstant39171.SwitchedTermsBase
import Conjectures.Goldbach.Chen1978GoldbachUpperBoundConstant39171.SwitchedTermsAux
import Conjectures.Goldbach.Chen1978GoldbachUpperBoundConstant39171.SwitchedTermsR3
import Conjectures.Goldbach.Chen1978GoldbachUpperBoundConstant39171.SwitchedTermsHighCore
import Conjectures.Goldbach.Chen1978GoldbachUpperBoundConstant39171.SwitchedTermsHighR4
import Conjectures.Goldbach.Chen1978GoldbachUpperBoundConstant39171.SwitchedTermsHighR56

open scoped BigOperators Classical
open Finset Filter

namespace Chen1978

/-!
# Asymptotic Upper Bounds for All 14 Switched Terms (`Ω₃` and `Γ₉..Γ₂₁`)

Combines the `r = 3` bounds from `SwitchedTermsR3` (`Ω₃`, `Γ₉..Γ₁₅`) and the `r = 4, 5, 6`
bounds from `SwitchedTermsHighR4` and `SwitchedTermsHighR56` (`Γ₁₆..Γ₂₁`) to export the two
main switched-term upper bounds for Wu (2004) Lemmas 5.1 and 5.2:
- `sum_Omega3_upper`
- `sum_Gamma9_21_upper`
-/

/-- Asymptotic upper bound on the switched term `Omega3` for Wu (2004) Lemma 5.1. -/
theorem sum_Omega3_upper (k : ℕ) {s s' ε : ℝ}
    (hs : 25 / 10 ≤ s) (hss' : s < s') (hs' : s' ≤ 5) (hε : 0 < ε) :
    ∃ N₁ : ℕ, 4 ≤ N₁ ∧ ∀ N : ℕ, N₁ ≤ N → Even N → ∀ spec : FactorSpec k N,
      ∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
        Omega3 N d ((dBar N d) ^ (1 / s')) ((dBar N d) ^ (1 / s)) ≤
      (2 * ((575 / 1000 : ℝ) * sw_int_tuv (1 / s') (1 / s)) + ε) * Theta N spec.Vs := by
  have hs_pos : 0 < s := by linarith
  have hs'_pos : 0 < s' := by linarith
  have ha : (1 / 5 : ℝ) ≤ 1 / s' := one_div_le_one_div_of_le hs'_pos hs'
  have hab : 1 / s' < 1 / s := one_div_lt_one_div_of_lt hs_pos hss'
  have hb_25 : 1 / s ≤ 2 / 5 := by
    calc 1 / s ≤ 1 / (25 / 10 : ℝ) := one_div_le_one_div_of_le (by norm_num) hs
      _ = 2 / 5 := by norm_num
  have hb : 1 / s ≤ 10 / 21 := by linarith
  have hmin : (7 / 4 : ℝ) * (1 / s) ≤ 2 - 3 * (1 / s) := by linarith
  obtain ⟨N₁, hN₁4, hM⟩ := switched_r3_tri_upper k ha hab hb hmin hε
  refine ⟨N₁, hN₁4, fun N hN hEven spec => ?_⟩
  simpa only [Omega3] using hM N hN hEven spec

private lemma sum_le_of_seven {x₁ x₂ x₃ x₄ x₅ x₆ x₇ y₁ y₂ y₃ y₄ y₅ y₆ y₇ : ℝ}
    (h1 : x₁ ≤ y₁) (h2 : x₂ ≤ y₂) (h3 : x₃ ≤ y₃) (h4 : x₄ ≤ y₄)
    (h5 : x₅ ≤ y₅) (h6 : x₆ ≤ y₆) (h7 : x₇ ≤ y₇) :
    x₁ + x₂ + x₃ + x₄ + x₅ + x₆ + x₇ ≤ y₁ + y₂ + y₃ + y₄ + y₅ + y₆ + y₇ := by
  linarith

private lemma sum_le_of_six {x₁ x₂ x₃ x₄ x₅ x₆ y₁ y₂ y₃ y₄ y₅ y₆ : ℝ}
    (h1 : x₁ ≤ y₁) (h2 : x₂ ≤ y₂) (h3 : x₃ ≤ y₃)
    (h4 : x₄ ≤ y₄) (h5 : x₅ ≤ y₅) (h6 : x₆ ≤ y₆) :
    x₁ + x₂ + x₃ + x₄ + x₅ + x₆ ≤ y₁ + y₂ + y₃ + y₄ + y₅ + y₆ := by
  linarith

private lemma rhs_I2_3_eq (s s' κ₁ κ₂ κ₃ ε T : ℝ) :
    let a₀ := 1 / s'
    let a₁ := 1 / κ₁
    let a₂ := 1 / κ₂
    let a₃ := 1 / κ₃
    let a₄ := 1 / s
    (2 * ((575 / 1000 : ℝ) * sw_int_tuv a₁ a₃) + ε / 7) * T +
    (2 * ((575 / 1000 : ℝ) * (sw_int_tu a₁ a₂ * Real.log (a₄ / a₂))) + ε / 7) * T +
    (2 * ((575 / 1000 : ℝ) * (Real.log (a₂ / a₁) * sw_int_uv a₂ a₃)) + ε / 7) * T +
    (2 * ((575 / 1000 : ℝ) * (sw_int_tu a₀ a₁ * Real.log (a₄ / a₃))) + ε / 7) * T +
    (2 * ((575 / 1000 : ℝ) * (Real.log (a₁ / a₀) * (1 / a₁ - 1 / a₂) * Real.log (a₄ / a₂))) + ε / 7) * T +
    (2 * ((575 / 1000 : ℝ) * (Real.log (a₁ / a₀) * sw_int_uv a₂ a₄)) + ε / 7) * T +
    (2 * ((575 / 1000 : ℝ) * (Real.log (a₂ / a₁) * (1 / a₂ - 1 / a₃) * Real.log (a₄ / a₃))) + ε / 7) * T =
    (2 * ((575 / 1000 : ℝ) * sw_vol_I2_3 s s' κ₁ κ₂ κ₃) + ε) * T := by
  unfold sw_vol_I2_3
  dsimp only
  ring

private lemma rhs_I2_456_eq (s s' κ₁ κ₂ κ₃ ε T : ℝ) :
    let a₁ := 1 / κ₁
    let a₂ := 1 / κ₂
    let a₃ := 1 / κ₃
    let a₄ := 1 / s
    (2 * (2 * ((1 / a₂) * (Real.log (a₃ / a₂)) ^ 4 / 24)) + ε / 6) * T +
    (2 * (2 * ((1 / a₂) * (Real.log (a₃ / a₂)) ^ 3 / 6 * Real.log (a₄ / a₃))) + ε / 6) * T +
    (2 * (2 * ((1 / a₃) * ((Real.log (a₃ / a₂)) ^ 2 / 2) * ((Real.log (a₄ / a₃)) ^ 2 / 2))) + ε / 6) * T +
    (2 * (2 * ((1 / a₃) * Real.log (a₂ / a₁) * ((Real.log (a₄ / a₃)) ^ 3 / 6))) + ε / 6) * T +
    (2 * (2 * ((1 / a₃) * Real.log (a₃ / a₂) * ((Real.log (a₄ / a₃)) ^ 4 / 24)) +
      2 * (Real.log (a₃ / a₂) * ((Real.log (a₄ / a₃)) ^ 3 / 6) * (1 / a₃))) + ε / 6) * T +
    (2 * (2 * ((1 / a₃) * ((Real.log (a₄ / a₃)) ^ 6 / 720)) +
      2 * (((Real.log (a₄ / a₃)) ^ 5 / 120) * (1 / a₃))) + ε / 6) * T =
    (2 * sw_vol_I2_456 s s' κ₁ κ₂ κ₃ + ε) * T := by
  unfold sw_vol_I2_456
  dsimp only
  ring

private lemma sum_Gamma9_15_upper (k : ℕ) {s s' κ₁ κ₂ κ₃ ε : ℝ}
    (hs : 21 / 10 ≤ s) (hsk3 : s ≤ κ₃) (hk32 : κ₃ < κ₂) (hk21 : κ₂ < κ₁)
    (hk1s' : κ₁ ≤ s') (hs' : s' ≤ 5)
    (hmin14 : (7 / 4 : ℝ) * (1 / s) ≤ 2 - 1 / κ₁ - 2 / s)
    (hmin9 : (7 / 4 : ℝ) * (1 / κ₃) ≤ 2 - 3 / κ₃)
    (hmin15 : (7 / 4 : ℝ) * (1 / κ₃) ≤ 2 - 1 / κ₂ - 1 / κ₃ - 1 / s)
    (hε : 0 < ε) :
    ∃ N₁ : ℕ, 4 ≤ N₁ ∧ ∀ N : ℕ, N₁ ≤ N → Even N → ∀ spec : FactorSpec k N,
      let z0 (d : ℕ) := (dBar N d) ^ (1 / s')
      let z1 (d : ℕ) := (dBar N d) ^ (1 / κ₁)
      let z2 (d : ℕ) := (dBar N d) ^ (1 / κ₂)
      let z3 (d : ℕ) := (dBar N d) ^ (1 / κ₃)
      let z4 (d : ℕ) := (dBar N d) ^ (1 / s)
      ∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
        (Gamma9 N d (z1 d) (z3 d) + Gamma10 N d (z1 d) (z2 d) (z4 d) +
         Gamma11 N d (z1 d) (z2 d) (z3 d) + Gamma12 N d (z0 d) (z1 d) (z3 d) (z4 d) +
         Gamma13 N d (z0 d) (z1 d) (z2 d) (z4 d) + Gamma14 N d (z0 d) (z1 d) (z2 d) (z4 d) +
         Gamma15 N d (z1 d) (z2 d) (z3 d) (z4 d)) ≤
      (2 * ((575 / 1000 : ℝ) * sw_vol_I2_3 s s' κ₁ κ₂ κ₃) + ε) * Theta N spec.Vs := by
  set a₀ : ℝ := 1 / s'
  set a₁ : ℝ := 1 / κ₁
  set a₂ : ℝ := 1 / κ₂
  set a₃ : ℝ := 1 / κ₃
  set a₄ : ℝ := 1 / s
  have ha0 : (1 / 5 : ℝ) ≤ a₀ := one_div_le_one_div_of_le (by linarith) hs'
  have h01 : a₀ ≤ a₁ := one_div_le_one_div_of_le (by linarith) hk1s'
  have h12 : a₁ < a₂ := one_div_lt_one_div_of_lt (by linarith) hk21
  have h23 : a₂ < a₃ := one_div_lt_one_div_of_lt (by linarith) hk32
  have h34 : a₃ ≤ a₄ := one_div_le_one_div_of_le (by linarith) hsk3
  have ha4 : a₄ ≤ 10 / 21 := by
    calc a₄ ≤ 1 / (21 / 10 : ℝ) := one_div_le_one_div_of_le (by norm_num) hs
      _ = 10 / 21 := by norm_num
  have hm9 : (7 / 4 : ℝ) * a₃ ≤ 2 - 3 * a₃ := by
    have : 3 / κ₃ = 3 * a₃ := by dsimp [a₃]; ring
    linarith
  have hm14 : (7 / 4 : ℝ) * a₄ ≤ 2 - a₁ - 2 * a₄ := by
    have : 2 / s = 2 * a₄ := by dsimp [a₄]; ring
    linarith
  have hm15 : (7 / 4 : ℝ) * a₃ ≤ 2 - a₂ - a₃ - a₄ := by
    dsimp [a₂, a₃, a₄]; linarith
  have hm10 : (7 / 4 : ℝ) * a₂ ≤ 2 - 2 * a₂ - a₄ := by linarith
  have hm11 : (7 / 4 : ℝ) * a₃ ≤ 2 - a₂ - 2 * a₃ := by linarith
  have hm12 : (7 / 4 : ℝ) * a₁ ≤ 2 - 2 * a₁ - a₄ := by linarith
  have hm13 : (7 / 4 : ℝ) * a₂ ≤ 2 - a₁ - a₂ - a₄ := by linarith
  have hε7 : 0 < ε / 7 := by positivity
  obtain ⟨N9, hN9_4, hG9⟩ := switched_r3_tri_upper k (a := a₁) (b := a₃) (ε := ε / 7)
    (by linarith) (by linarith) (by linarith) hm9 hε7
  obtain ⟨N10, _, hG10⟩ := switched_r3_tu_v_upper k (a := a₁) (b := a₂) (c := a₂) (e := a₄) (ε := ε / 7)
    (by linarith) h12.le le_rfl (by linarith) ha4 hm10 hε7
  obtain ⟨N11, _, hG11⟩ := switched_r3_t_uv_upper k (c := a₁) (e := a₂) (a := a₂) (b := a₃) (ε := ε / 7)
    (by linarith) h12.le le_rfl h23 (by linarith) hm11 hε7
  obtain ⟨N12, _, hG12⟩ := switched_r3_tu_v_upper k (a := a₀) (b := a₁) (c := a₃) (e := a₄) (ε := ε / 7)
    ha0 h01 (by linarith) h34 ha4 hm12 hε7
  obtain ⟨N13, _, hG13⟩ := switched_r3_box_upper k (a₁ := a₀) (b₁ := a₁) (a₂ := a₁) (b₂ := a₂)
    (a₃ := a₂) (b₃ := a₄) (ε := ε / 7) ha0 h01 le_rfl h12 le_rfl (by linarith) ha4 hm13 hε7
  obtain ⟨N14, _, hG14⟩ := switched_r3_t_uv_upper k (c := a₀) (e := a₁) (a := a₂) (b := a₄) (ε := ε / 7)
    ha0 h01 h12.le (by linarith) ha4 hm14 hε7
  obtain ⟨N15, _, hG15⟩ := switched_r3_box_upper k (a₁ := a₁) (b₁ := a₂) (a₂ := a₂) (b₂ := a₃)
    (a₃ := a₃) (b₃ := a₄) (ε := ε / 7) (by linarith) h12.le le_rfl h23 le_rfl h34 ha4 hm15 hε7
  set N₁ : ℕ := max (max (max N9 N10) (max N11 N12)) (max (max N13 N14) N15)
  have hN₁4 : 4 ≤ N₁ := hN9_4.trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  refine ⟨N₁, hN₁4, fun N hN hEven spec => ?_⟩
  have h9 := hG9 N (((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hN) hEven spec
  have h10 := hG10 N (((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hN) hEven spec
  have h11 := hG11 N (((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hN) hEven spec
  have h12' := hG12 N (((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hN) hEven spec
  have h13 := hG13 N (((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hN) hEven spec
  have h14 := hG14 N (((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hN) hEven spec
  have h15 := hG15 N (((le_max_right _ _).trans (le_max_right _ _)).trans hN) hEven spec
  dsimp only
  simp only [mul_add, Finset.sum_add_distrib]
  exact (sum_le_of_seven h9 h10 h11 h12' h13 h14 h15).trans_eq
    (rhs_I2_3_eq s s' κ₁ κ₂ κ₃ ε (Theta N spec.Vs))

private lemma sum_Gamma16_21_upper (k : ℕ) {s s' κ₁ κ₂ κ₃ ε : ℝ}
    (hs : 21 / 10 ≤ s) (hsk3 : s ≤ κ₃) (hk32 : κ₃ < κ₂) (hk21 : κ₂ < κ₁)
    (hk1s' : κ₁ ≤ s') (hs' : s' ≤ 5) (hε : 0 < ε) :
    ∃ N₁ : ℕ, 4 ≤ N₁ ∧ ∀ N : ℕ, N₁ ≤ N → Even N → ∀ spec : FactorSpec k N,
      let z1 (d : ℕ) := (dBar N d) ^ (1 / κ₁)
      let z2 (d : ℕ) := (dBar N d) ^ (1 / κ₂)
      let z3 (d : ℕ) := (dBar N d) ^ (1 / κ₃)
      let z4 (d : ℕ) := (dBar N d) ^ (1 / s)
      ∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
        (Gamma16 N d (z2 d) (z3 d) + Gamma17 N d (z2 d) (z3 d) (z4 d) +
         Gamma18 N d (z2 d) (z3 d) (z4 d) + Gamma19 N d (z1 d) (z2 d) (z3 d) (z4 d) +
         Gamma20 N d (z2 d) (z3 d) (z4 d) + Gamma21 N d (z3 d) (z4 d)) ≤
      (2 * sw_vol_I2_456 s s' κ₁ κ₂ κ₃ + ε) * Theta N spec.Vs := by
  set a₁ : ℝ := 1 / κ₁
  set a₂ : ℝ := 1 / κ₂
  set a₃ : ℝ := 1 / κ₃
  set a₄ : ℝ := 1 / s
  have ha1 : (1 / 5 : ℝ) ≤ a₁ := one_div_le_one_div_of_le (by linarith) (hk1s'.trans hs')
  have h12 : a₁ < a₂ := one_div_lt_one_div_of_lt (by linarith) hk21
  have h23 : a₂ < a₃ := one_div_lt_one_div_of_lt (by linarith) hk32
  have h34 : a₃ ≤ a₄ := one_div_le_one_div_of_le (by linarith) hsk3
  have ha4 : a₄ ≤ 10 / 21 := by
    calc a₄ ≤ 1 / (21 / 10 : ℝ) := one_div_le_one_div_of_le (by norm_num) hs
      _ = 10 / 21 := by norm_num
  have hε6 : 0 < ε / 6 := by positivity
  obtain ⟨N16, hN16_4, hG16⟩ := switched_Gamma16_upper k (a₂ := a₂) (a₃ := a₃) (ε := ε / 6)
    (by linarith) h23 (by linarith) hε6
  obtain ⟨N17, _, hG17⟩ := switched_Gamma17_upper k (a₂ := a₂) (a₃ := a₃) (a₄ := a₄) (ε := ε / 6)
    (by linarith) h23 h34 ha4 hε6
  obtain ⟨N18, _, hG18⟩ := switched_Gamma18_upper k (a₂ := a₂) (a₃ := a₃) (a₄ := a₄) (ε := ε / 6)
    (by linarith) h23 h34 ha4 hε6
  obtain ⟨N19, _, hG19⟩ := switched_Gamma19_upper k (a₁ := a₁) (a₂ := a₂) (a₃ := a₃) (a₄ := a₄)
    (ε := ε / 6) ha1 h12 h23 h34 ha4 hε6
  obtain ⟨N20, _, hG20⟩ := switched_Gamma20_upper k (a₂ := a₂) (a₃ := a₃) (a₄ := a₄) (ε := ε / 6)
    (by linarith) h23 h34 ha4 hε6
  obtain ⟨N21, _, hG21⟩ := switched_Gamma21_upper k (a₃ := a₃) (a₄ := a₄) (ε := ε / 6)
    (by linarith) h34 ha4 hε6
  set N₁ : ℕ := max (max (max N16 N17) N18) (max (max N19 N20) N21)
  have hN₁4 : 4 ≤ N₁ := hN16_4.trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  refine ⟨N₁, hN₁4, fun N hN hEven spec => ?_⟩
  have h16 := hG16 N (((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hN) hEven spec
  have h17 := hG17 N (((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hN) hEven spec
  have h18 := hG18 N (((le_max_right _ _).trans (le_max_left _ _)).trans hN) hEven spec
  have h19 := hG19 N (((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hN) hEven spec
  have h20 := hG20 N (((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hN) hEven spec
  have h21 := hG21 N (((le_max_right _ _).trans (le_max_right _ _)).trans hN) hEven spec
  dsimp only
  simp only [mul_add, Finset.sum_add_distrib]
  exact (sum_le_of_six h16 h17 h18 h19 h20 h21).trans_eq
    (rhs_I2_456_eq s s' κ₁ κ₂ κ₃ ε (Theta N spec.Vs))

/-- Asymptotic upper bound on the sum of all 13 switched terms `Gamma9 + ... + Gamma21`
for Wu (2004) Lemma 5.2. -/
theorem sum_Gamma9_21_upper (k : ℕ) {s s' κ₁ κ₂ κ₃ ε : ℝ}
    (hs : 21 / 10 ≤ s) (hsk3 : s ≤ κ₃) (hk32 : κ₃ < κ₂) (hk21 : κ₂ < κ₁)
    (hk1s' : κ₁ ≤ s') (hs' : s' ≤ 5)
    (hmin14 : (7 / 4 : ℝ) * (1 / s) ≤ 2 - 1 / κ₁ - 2 / s)
    (hmin9 : (7 / 4 : ℝ) * (1 / κ₃) ≤ 2 - 3 / κ₃)
    (hmin15 : (7 / 4 : ℝ) * (1 / κ₃) ≤ 2 - 1 / κ₂ - 1 / κ₃ - 1 / s)
    (hε : 0 < ε) :
    ∃ N₁ : ℕ, 4 ≤ N₁ ∧ ∀ N : ℕ, N₁ ≤ N → Even N → ∀ spec : FactorSpec k N,
      let z0 (d : ℕ) := (dBar N d) ^ (1 / s')
      let z1 (d : ℕ) := (dBar N d) ^ (1 / κ₁)
      let z2 (d : ℕ) := (dBar N d) ^ (1 / κ₂)
      let z3 (d : ℕ) := (dBar N d) ^ (1 / κ₃)
      let z4 (d : ℕ) := (dBar N d) ^ (1 / s)
      ∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
        (Gamma9 N d (z1 d) (z3 d) + Gamma10 N d (z1 d) (z2 d) (z4 d) +
         Gamma11 N d (z1 d) (z2 d) (z3 d) + Gamma12 N d (z0 d) (z1 d) (z3 d) (z4 d) +
         Gamma13 N d (z0 d) (z1 d) (z2 d) (z4 d) + Gamma14 N d (z0 d) (z1 d) (z2 d) (z4 d) +
         Gamma15 N d (z1 d) (z2 d) (z3 d) (z4 d) + Gamma16 N d (z2 d) (z3 d) +
         Gamma17 N d (z2 d) (z3 d) (z4 d) + Gamma18 N d (z2 d) (z3 d) (z4 d) +
         Gamma19 N d (z1 d) (z2 d) (z3 d) (z4 d) + Gamma20 N d (z2 d) (z3 d) (z4 d) +
         Gamma21 N d (z3 d) (z4 d)) ≤
      (2 * ((575 / 1000 : ℝ) * sw_vol_I2_3 s s' κ₁ κ₂ κ₃ + sw_vol_I2_456 s s' κ₁ κ₂ κ₃) + ε) *
        Theta N spec.Vs := by
  obtain ⟨Na, hNa4, hA⟩ := sum_Gamma9_15_upper k hs hsk3 hk32 hk21 hk1s' hs' hmin14 hmin9 hmin15 (half_pos hε)
  obtain ⟨Nb, _, hB⟩ := sum_Gamma16_21_upper k hs hsk3 hk32 hk21 hk1s' hs' (half_pos hε)
  refine ⟨max Na Nb, hNa4.trans (le_max_left _ _), fun N hN hEven spec => ?_⟩
  have h1 := hA N ((le_max_left _ _).trans hN) hEven spec
  have h2 := hB N ((le_max_right _ _).trans hN) hEven spec
  dsimp only at h1 h2 ⊢
  have hsplit :
      (∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
        (Gamma9 N d ((dBar N d) ^ (1 / κ₁)) ((dBar N d) ^ (1 / κ₃)) +
         Gamma10 N d ((dBar N d) ^ (1 / κ₁)) ((dBar N d) ^ (1 / κ₂)) ((dBar N d) ^ (1 / s)) +
         Gamma11 N d ((dBar N d) ^ (1 / κ₁)) ((dBar N d) ^ (1 / κ₂)) ((dBar N d) ^ (1 / κ₃)) +
         Gamma12 N d ((dBar N d) ^ (1 / s')) ((dBar N d) ^ (1 / κ₁)) ((dBar N d) ^ (1 / κ₃)) ((dBar N d) ^ (1 / s)) +
         Gamma13 N d ((dBar N d) ^ (1 / s')) ((dBar N d) ^ (1 / κ₁)) ((dBar N d) ^ (1 / κ₂)) ((dBar N d) ^ (1 / s)) +
         Gamma14 N d ((dBar N d) ^ (1 / s')) ((dBar N d) ^ (1 / κ₁)) ((dBar N d) ^ (1 / κ₂)) ((dBar N d) ^ (1 / s)) +
         Gamma15 N d ((dBar N d) ^ (1 / κ₁)) ((dBar N d) ^ (1 / κ₂)) ((dBar N d) ^ (1 / κ₃)) ((dBar N d) ^ (1 / s)) +
         Gamma16 N d ((dBar N d) ^ (1 / κ₂)) ((dBar N d) ^ (1 / κ₃)) +
         Gamma17 N d ((dBar N d) ^ (1 / κ₂)) ((dBar N d) ^ (1 / κ₃)) ((dBar N d) ^ (1 / s)) +
         Gamma18 N d ((dBar N d) ^ (1 / κ₂)) ((dBar N d) ^ (1 / κ₃)) ((dBar N d) ^ (1 / s)) +
         Gamma19 N d ((dBar N d) ^ (1 / κ₁)) ((dBar N d) ^ (1 / κ₂)) ((dBar N d) ^ (1 / κ₃)) ((dBar N d) ^ (1 / s)) +
         Gamma20 N d ((dBar N d) ^ (1 / κ₂)) ((dBar N d) ^ (1 / κ₃)) ((dBar N d) ^ (1 / s)) +
         Gamma21 N d ((dBar N d) ^ (1 / κ₃)) ((dBar N d) ^ (1 / s)))) =
      (∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
        (Gamma9 N d ((dBar N d) ^ (1 / κ₁)) ((dBar N d) ^ (1 / κ₃)) +
         Gamma10 N d ((dBar N d) ^ (1 / κ₁)) ((dBar N d) ^ (1 / κ₂)) ((dBar N d) ^ (1 / s)) +
         Gamma11 N d ((dBar N d) ^ (1 / κ₁)) ((dBar N d) ^ (1 / κ₂)) ((dBar N d) ^ (1 / κ₃)) +
         Gamma12 N d ((dBar N d) ^ (1 / s')) ((dBar N d) ^ (1 / κ₁)) ((dBar N d) ^ (1 / κ₃)) ((dBar N d) ^ (1 / s)) +
         Gamma13 N d ((dBar N d) ^ (1 / s')) ((dBar N d) ^ (1 / κ₁)) ((dBar N d) ^ (1 / κ₂)) ((dBar N d) ^ (1 / s)) +
         Gamma14 N d ((dBar N d) ^ (1 / s')) ((dBar N d) ^ (1 / κ₁)) ((dBar N d) ^ (1 / κ₂)) ((dBar N d) ^ (1 / s)) +
         Gamma15 N d ((dBar N d) ^ (1 / κ₁)) ((dBar N d) ^ (1 / κ₂)) ((dBar N d) ^ (1 / κ₃)) ((dBar N d) ^ (1 / s)))) +
      (∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
        (Gamma16 N d ((dBar N d) ^ (1 / κ₂)) ((dBar N d) ^ (1 / κ₃)) +
         Gamma17 N d ((dBar N d) ^ (1 / κ₂)) ((dBar N d) ^ (1 / κ₃)) ((dBar N d) ^ (1 / s)) +
         Gamma18 N d ((dBar N d) ^ (1 / κ₂)) ((dBar N d) ^ (1 / κ₃)) ((dBar N d) ^ (1 / s)) +
         Gamma19 N d ((dBar N d) ^ (1 / κ₁)) ((dBar N d) ^ (1 / κ₂)) ((dBar N d) ^ (1 / κ₃)) ((dBar N d) ^ (1 / s)) +
         Gamma20 N d ((dBar N d) ^ (1 / κ₂)) ((dBar N d) ^ (1 / κ₃)) ((dBar N d) ^ (1 / s)) +
         Gamma21 N d ((dBar N d) ^ (1 / κ₃)) ((dBar N d) ^ (1 / s)))) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun d _ => by ring
  rw [hsplit]
  have hsum :
      (2 * ((575 / 1000 : ℝ) * sw_vol_I2_3 s s' κ₁ κ₂ κ₃) + ε / 2) * Theta N spec.Vs +
      (2 * sw_vol_I2_456 s s' κ₁ κ₂ κ₃ + ε / 2) * Theta N spec.Vs =
      (2 * ((575 / 1000 : ℝ) * sw_vol_I2_3 s s' κ₁ κ₂ κ₃ + sw_vol_I2_456 s s' κ₁ κ₂ κ₃) + ε) *
        Theta N spec.Vs := by ring
  linarith only [h1, h2, hsum]

end Chen1978
