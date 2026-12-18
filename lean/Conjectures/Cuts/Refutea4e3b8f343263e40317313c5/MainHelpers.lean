import Mathlib
import Conjectures.Cuts.Refutea4e3b8f343263e40317313c5.Setup
import Conjectures.Cuts.Refutea4e3b8f343263e40317313c5.Counterexample
import Conjectures.Cuts.Refutea4e3b8f343263e40317313c5.Fresnel
import Conjectures.Cuts.Refutea4e3b8f343263e40317313c5.StationaryPhase
import Conjectures.Cuts.Refutea4e3b8f343263e40317313c5.Estimates
import Conjectures.Cuts.Refutea4e3b8f343263e40317313c5.Refutation

namespace Conjectures.Cuts.RefuteSI13V2

lemma core_R_stationary_phase_ctr {X K0 ε h M_core δ_core : ℝ} {τ : ℝ → ℝ}
    (hX_100 : 100 ≤ X) (hε_pos : 0 < ε) (hh_pos : 0 < h)
    (hδcore : δ_core = min (1 / 64) (min (ε / 16) (h / 8)) * (Real.sqrt Real.pi / 4))
    (hMcore : M_core = max 1 ((127 + 20 * Mw1_w0) / (δ_core / 2)))
    (hX_c1 : (M_core * Real.sqrt (56 * Real.pi / 5) / (t1 * ((5 / 6) * Real.pi))) ^ 2 + 100 ≤ X)
    (hX_c2 : ((2 * (6 / (5 * Real.pi) * Mw1_w0 * Real.sqrt (56 * Real.pi / 5)) +
        (D0 3 / 3) * (Real.sqrt (56 * Real.pi / 5)) ^ 3) *
        (M_core ^ 2 + M_core ^ 4) / (δ_core / 2)) ^ 2 + 100 ≤ X)
    (hLy_le : Ly_ctr X K0 ≤ 2 * Real.pi * (X / 200))
    (hs_bounds : ∀ y ∈ Set.Icc (u_ctr X) (u_ctr X + T_ctr X),
      5 / 7 ≤ 2 * Real.pi * deriv (fun y => Real.exp (-deriv (B_ctr X K0) y)) y ∧
      2 * Real.pi * deriv (fun y => Real.exp (-deriv (B_ctr X K0) y)) y ≤ 5 / 3)
    (hB3 : ∀ z ∈ Set.Icc (u_ctr X) (u_ctr X + T_ctr X),
      |iteratedDeriv 3 (B_ctr X K0) z| ≤ D0 3 * X ^ (-(2 : ℤ)))
    (hY_end : X / 2 ≤ Real.exp (-deriv (B_ctr X K0) (u_ctr X)) ∧
      Real.exp (-deriv (B_ctr X K0) (u_ctr X + T_ctr X)) ≤ 2 * X)
    (hW_iff : ∀ y ∈ Set.Icc (u_ctr X) (u_ctr X + T_ctr X),
      1 / 4 ≤ w0 ((y - u_ctr X) / T_ctr X) ↔
      X ≤ Real.exp (-deriv (B_ctr X K0) y) ∧
      Real.exp (-deriv (B_ctr X K0) y) ≤ (1 + 1 / 4) * X)
    (hY_left : ∀ y ∈ Set.Icc (u_ctr X) (u_ctr X + T_ctr X), y ≤ y0_ctr X →
      Real.exp (-deriv (B_ctr X K0) y) = y / (2 * Real.pi))
    (hY_right : ∀ y ∈ Set.Icc (u_ctr X) (u_ctr X + T_ctr X), y0_ctr X + Ly_ctr X K0 ≤ y →
      Real.exp (-deriv (B_ctr X K0) y) = y / (2 * Real.pi))
    (hτ : ∀ x ∈ Set.Icc (Real.exp (-deriv (B_ctr X K0) (u_ctr X)))
        (Real.exp (-deriv (B_ctr X K0) (u_ctr X + T_ctr X))),
      τ x ∈ Set.Icc (u_ctr X) (u_ctr X + T_ctr X) ∧
      Real.exp (-deriv (B_ctr X K0) (τ x)) = x) :
    let W : ℝ → ℝ := fun y => w0 ((y - u_ctr X) / T_ctr X)
    let A : ℝ := ∫ y : ℝ, W y
    let I : ℕ → ℂ := fun k => ∫ y : ℝ, (W y : ℂ) * e (B_ctr X K0 y + y * Real.log k)
    let ρ : ℕ → ℝ := fun k => ‖I k‖ / (A * Real.sqrt k)
    let R : Finset ℕ := Finset.Icc ⌈X⌉₊ ⌊(1 + 1 / 4) * X⌋₊
    let β : ℕ → ℝ := fun k => Complex.arg (I k)
    let Θ : ℕ → ℝ := fun k => B_ctr X K0 (τ k) + τ k * Real.log k
    let c_Z : ℝ := (1 / 64) * Real.sqrt Real.pi * Real.sqrt (6 * Real.pi / 5) /
      (Real.pi * (∫ t : ℝ, w0 t) * Real.sqrt (5 / 4))
    ∀ k ∈ R,
      (8 * c_Z) / X ≤ ρ k ∧
      ‖e (β k) - e (Θ k - Real.pi / 4)‖ ≤ min (ε / 4) (h / 2) := by
  intro W A I ρ R β Θ c_Z k hkR
  have hpi : 0 < Real.pi := Real.pi_pos
  have hIw : 0 < ∫ t : ℝ, w0 t := integral_w0_pos
  have hX_pos : 0 < X := by linarith
  have hMw1 : 0 < Mw1_w0 := Mw1_w0_pos
  have hδcore_pos : 0 < δ_core := by rw [hδcore]; positivity
  have hMcore_pos : 0 < M_core := by rw [hMcore]; exact lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  let r_sc : ℝ := Real.sqrt (56 * Real.pi / 5)
  have hrsc_pos : 0 < r_sc := Real.sqrt_pos.mpr (by positivity)
  let C_sp : ℝ := 2 * (6 / (5 * Real.pi) * Mw1_w0 * r_sc) + (D0 3 / 3) * r_sc ^ 3
  have hCsp_pos : 0 < C_sp := by have := D0_pos 3; positivity
  have hA_eq : A = T_ctr X * ∫ t : ℝ, w0 t := A_ctr_eq X hX_pos
  have hA_pos : 0 < A := by rw [hA_eq]; exact mul_pos (T_ctr_pos hX_pos) hIw
  have hA_hi : A ≤ Real.pi * (∫ t : ℝ, w0 t) * X := by
    rw [hA_eq]
    calc T_ctr X * (∫ t : ℝ, w0 t)
        ≤ (Real.pi * X) * (∫ t : ℝ, w0 t) := mul_le_mul_of_nonneg_right (le_of_lt (T_ctr_bounds hX_pos).2) (le_of_lt hIw)
      _ = Real.pi * (∫ t : ℝ, w0 t) * X := by ring
  rw [Finset.mem_Icc] at hkR
  have hk_lo : X ≤ (k : ℝ) := le_trans (Nat.le_ceil X) (by exact_mod_cast hkR.1)
  have hk_hi : (k : ℝ) ≤ (5 / 4) * X := by
    have h1 : (k : ℝ) ≤ (⌊(1 + 1 / 4) * X⌋₊ : ℝ) := by exact_mod_cast hkR.2
    have h2 : (⌊(1 + 1 / 4) * X⌋₊ : ℝ) ≤ (1 + 1 / 4) * X := Nat.floor_le (by positivity)
    linarith
  have hk_mem_Y : (k : ℝ) ∈ Set.Icc (Real.exp (-deriv (B_ctr X K0) (u_ctr X)))
      (Real.exp (-deriv (B_ctr X K0) (u_ctr X + T_ctr X))) := by
    have hYu := hY_left (u_ctr X) ⟨le_rfl, le_of_lt (by linarith [T_ctr_pos hX_pos])⟩
      (by unfold y0_ctr; nlinarith only [(u_ctr_bounds hX_pos).2, hpi, hX_pos])
    have hYuT := hY_right (u_ctr X + T_ctr X) ⟨le_of_lt (by linarith [T_ctr_pos hX_pos]), le_rfl⟩
      (by unfold y0_ctr; nlinarith only [(u_add_T_ctr_bounds hX_pos).1, hLy_le, hpi, hX_pos])
    rw [hYu, hYuT]
    constructor
    · rw [div_le_iff₀ (by positivity)]; nlinarith only [hk_lo, (u_ctr_bounds hX_pos).2, hpi]
    · rw [le_div_iff₀ (by positivity)]; nlinarith only [hk_hi, (u_add_T_ctr_bounds hX_pos).1, hpi]
  have hτk := hτ (k : ℝ) hk_mem_Y
  have hWy0 : 1 / 4 ≤ W (τ k) := (hW_iff (τ k) hτk.1).mpr ⟨by rw [hτk.2]; exact hk_lo, by rw [hτk.2]; linarith⟩
  have ht_mem : (τ k - u_ctr X) / T_ctr X ∈ Set.Icc (0 : ℝ) 1 := by
    have hT := T_ctr_pos hX_pos
    exact ⟨div_nonneg (sub_nonneg.mpr hτk.1.1) (le_of_lt hT), by rw [div_le_one hT]; linarith [hτk.1.2]⟩
  have ht_m := (w0_ge_quarter_iff ht_mem).mp hWy0
  have hy0_margin : u_ctr X + t1 * T_ctr X ≤ τ k ∧ τ k ≤ u_ctr X + (1 - t1) * T_ctr X := by
    have hT := T_ctr_pos hX_pos
    constructor
    · have := (le_div_iff₀ hT).mp ht_m.1; linarith
    · have := (div_le_iff₀ hT).mp ht_m.2; linarith
  have hB2 := deriv2_B_ctr_bounds hX_pos hτk.1 hs_bounds hY_end
  let α := -(iteratedDeriv 2 (B_ctr X K0) (τ k)) / 2
  have hα_lo : 5 / (56 * Real.pi * X) ≤ α := by
    dsimp only [α]
    have heq : 5 / (56 * Real.pi * X) = (5 / (28 * Real.pi * X)) / 2 := by ring
    linarith only [hB2.2, heq]
  have hα_hi : α ≤ 5 / (6 * Real.pi * X) := by
    dsimp only [α]
    have heq : 5 / (6 * Real.pi * X) = (5 / (3 * Real.pi * X)) / 2 := by ring
    linarith only [hB2.1, heq]
  have hα_pos : 0 < α := lt_of_lt_of_le (by positivity) hα_lo
  have hsα_pos : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα_pos
  have hinv_sα_le : 1 / Real.sqrt α ≤ r_sc * Real.sqrt X := by
    have h1 := one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity : 0 < 5 / (56 * Real.pi * X)))
      (Real.sqrt_le_sqrt hα_lo)
    have h2 : 1 / Real.sqrt (5 / (56 * Real.pi * X)) = r_sc * Real.sqrt X := by
      dsimp only [r_sc]
      rw [Real.sqrt_div (by norm_num), Real.sqrt_div (by positivity),
        Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 56 * Real.pi)]
      have h5 : Real.sqrt 5 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
      have h56 : Real.sqrt (56 * Real.pi) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
      have hX' : Real.sqrt X ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hX_pos)
      field_simp
    linarith
  have hinv_sα_ge : Real.sqrt (6 * Real.pi / 5) * Real.sqrt X ≤ 1 / Real.sqrt α := by
    have h1 := one_div_le_one_div_of_le hsα_pos (Real.sqrt_le_sqrt hα_hi)
    have h2 : 1 / Real.sqrt (5 / (6 * Real.pi * X)) = Real.sqrt (6 * Real.pi / 5) * Real.sqrt X := by
      rw [Real.sqrt_div (by norm_num), Real.sqrt_div (by positivity),
        Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 6 * Real.pi)]
      have h5 : Real.sqrt 5 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
      have h6 : Real.sqrt (6 * Real.pi) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
      have hX' : Real.sqrt X ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hX_pos)
      field_simp
    linarith
  have hstep_margin : M_core / Real.sqrt α ≤ t1 * T_ctr X := by
    have ht1_pos : 0 < t1 := lt_trans (by norm_num) t1_gt
    have h1 : M_core / Real.sqrt α ≤ M_core * r_sc * Real.sqrt X := by
      have := mul_le_mul_of_nonneg_left hinv_sα_le (le_of_lt hMcore_pos)
      linarith only [this, show M_core * (1 / Real.sqrt α) = M_core / Real.sqrt α by ring,
                show M_core * (r_sc * Real.sqrt X) = M_core * r_sc * Real.sqrt X by ring]
    have h2 : M_core * r_sc / (t1 * ((5 / 6) * Real.pi)) ≤ Real.sqrt X := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ M_core * r_sc / (t1 * ((5 / 6) * Real.pi)))]
      exact Real.sqrt_le_sqrt (by linarith only [hX_c1])
    have h3 : M_core * r_sc ≤ t1 * ((5 / 6) * Real.pi) * Real.sqrt X := by
      have := (div_le_iff₀ (by positivity : 0 < t1 * ((5 / 6) * Real.pi))).mp h2
      linarith
    have h4 : M_core * r_sc * Real.sqrt X ≤ t1 * ((5 / 6) * Real.pi * X) := by
      calc M_core * r_sc * Real.sqrt X
          ≤ t1 * ((5 / 6) * Real.pi) * Real.sqrt X * Real.sqrt X :=
            mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg X)
        _ = t1 * ((5 / 6) * Real.pi * (Real.sqrt X * Real.sqrt X)) := by ring
        _ = t1 * ((5 / 6) * Real.pi * X) := by rw [Real.mul_self_sqrt (le_of_lt hX_pos)]
    have h5 : t1 * ((5 / 6) * Real.pi * X) ≤ t1 * T_ctr X :=
      mul_le_mul_of_nonneg_left (le_of_lt (T_ctr_bounds hX_pos).1) (le_of_lt ht1_pos)
    exact le_trans h1 (le_trans h4 h5)
  have hsp := (stationary_phase_ctr (by linarith) hMcore_pos
    (lt_trans (by norm_num) t1_gt) (lt_trans t1_lt (by norm_num))
    hs_bounds hY_end hB3 hy0_margin hτk.2 hstep_margin).2
  have hfres := fresnel_bound hMcore_pos
  have hcomb : ‖e (-Θ k) * I k - ((W (τ k) / Real.sqrt α * Real.sqrt Real.pi : ℝ) : ℂ) * e (-(Real.pi / 4))‖ ≤
      δ_core * (1 / Real.sqrt α) := by
    have hrearr : e (-Θ k) * I k - ((W (τ k) / Real.sqrt α * Real.sqrt Real.pi : ℝ) : ℂ) * e (-(Real.pi / 4)) =
        (e (-Θ k) * I k - ((W (τ k) / Real.sqrt α : ℝ) : ℂ) * (∫ t in (-M_core)..M_core, e (-(t ^ 2)))) +
        ((W (τ k) / Real.sqrt α : ℝ) : ℂ) *
          ((∫ t in (-M_core)..M_core, e (-(t ^ 2))) - (Real.sqrt Real.pi : ℂ) * e (-(Real.pi / 4))) := by
      push_cast; ring
    rw [hrearr]
    have hn1 := norm_add_le
      (e (-Θ k) * I k - ((W (τ k) / Real.sqrt α : ℝ) : ℂ) * (∫ t in (-M_core)..M_core, e (-(t ^ 2))))
      (((W (τ k) / Real.sqrt α : ℝ) : ℂ) *
        ((∫ t in (-M_core)..M_core, e (-(t ^ 2))) - (Real.sqrt Real.pi : ℂ) * e (-(Real.pi / 4))))
    have hterm2 : ‖((W (τ k) / Real.sqrt α : ℝ) : ℂ) *
        ((∫ t in (-M_core)..M_core, e (-(t ^ 2))) - (Real.sqrt Real.pi : ℂ) * e (-(Real.pi / 4)))‖ ≤
        (7 / M_core) * (1 / Real.sqrt α) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (w0_nonneg _) (le_of_lt hsα_pos))]
      have hW1 : W (τ k) / Real.sqrt α ≤ 1 / Real.sqrt α :=
        div_le_div_of_nonneg_right (w0_le_one _) (le_of_lt hsα_pos)
      calc W (τ k) / Real.sqrt α *
            ‖(∫ t in (-M_core)..M_core, e (-(t ^ 2))) - (Real.sqrt Real.pi : ℂ) * e (-(Real.pi / 4))‖
          ≤ (1 / Real.sqrt α) * (7 / M_core) :=
            mul_le_mul hW1 hfres (norm_nonneg _) (by positivity)
        _ = (7 / M_core) * (1 / Real.sqrt α) := by ring
    have htail_bd : (127 + 20 * Mw1_w0) / M_core ≤ δ_core / 2 := by
      have h1 : (127 + 20 * Mw1_w0) / (δ_core / 2) ≤ M_core := by rw [hMcore]; exact le_max_right _ _
      rw [div_le_iff₀ hMcore_pos]
      have h2 := (div_le_iff₀ (by positivity : 0 < δ_core / 2)).mp h1
      linarith
    have hcore_bd : (2 * M_core ^ 2 * (6 / (5 * Real.pi) * Mw1_w0 * r_sc) +
        (D0 3 / 3) * M_core ^ 4 * r_sc ^ 3) / Real.sqrt X ≤ δ_core / 2 := by
      have hnum : 2 * M_core ^ 2 * (6 / (5 * Real.pi) * Mw1_w0 * r_sc) +
          (D0 3 / 3) * M_core ^ 4 * r_sc ^ 3 ≤ C_sp * (M_core ^ 2 + M_core ^ 4) := by
        dsimp only [C_sp]
        have hc1 : 0 ≤ 2 * (6 / (5 * Real.pi) * Mw1_w0 * r_sc) := by positivity
        have hc2 : 0 ≤ (D0 3 / 3) * r_sc ^ 3 := by have := D0_pos 3; positivity
        have hm2 : 0 ≤ M_core ^ 2 := by positivity
        have hm4 : 0 ≤ M_core ^ 4 := by positivity
        nlinarith only [hc1, hc2, hm2, hm4]
      have hsqrt : C_sp * (M_core ^ 2 + M_core ^ 4) / (δ_core / 2) ≤ Real.sqrt X := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ C_sp * (M_core ^ 2 + M_core ^ 4) / (δ_core / 2))]
        exact Real.sqrt_le_sqrt (by linarith only [hX_c2])
      have h3 : C_sp * (M_core ^ 2 + M_core ^ 4) / Real.sqrt X ≤ δ_core / 2 := by
        rw [div_le_iff₀ (Real.sqrt_pos.mpr hX_pos)]
        have h4 := (div_le_iff₀ (by positivity : 0 < δ_core / 2)).mp hsqrt
        linarith
      exact le_trans (div_le_div_of_nonneg_right hnum (Real.sqrt_nonneg X)) h3
    have hsum_bd : ((120 + 20 * Mw1_w0) / M_core +
        (2 * M_core ^ 2 * (6 / (5 * Real.pi) * Mw1_w0 * r_sc) +
         (D0 3 / 3) * M_core ^ 4 * r_sc ^ 3) / Real.sqrt X) * (1 / Real.sqrt α) +
        (7 / M_core) * (1 / Real.sqrt α) ≤ δ_core * (1 / Real.sqrt α) := by
      have h1 : (120 + 20 * Mw1_w0) / M_core + 7 / M_core = (127 + 20 * Mw1_w0) / M_core := by ring
      have h2 : ((120 + 20 * Mw1_w0) / M_core +
          (2 * M_core ^ 2 * (6 / (5 * Real.pi) * Mw1_w0 * r_sc) +
           (D0 3 / 3) * M_core ^ 4 * r_sc ^ 3) / Real.sqrt X) + 7 / M_core ≤ δ_core := by
        linarith only [htail_bd, hcore_bd, h1]
      nlinarith only [h2, div_pos one_pos hsα_pos]
    change ‖e (-Θ k) * I k - ((W (τ k) / Real.sqrt α : ℝ) : ℂ) * (∫ t in (-M_core)..M_core, e (-(t ^ 2)))‖ ≤
      ((120 + 20 * Mw1_w0) / M_core +
       (2 * M_core ^ 2 * (6 / (5 * Real.pi) * Mw1_w0 * r_sc) +
        (D0 3 / 3) * M_core ^ 4 * r_sc ^ 3) / Real.sqrt X) * (1 / Real.sqrt α) at hsp
    linarith only [hn1, hsp, hterm2, hsum_bd]
  let r_val := W (τ k) / Real.sqrt α * Real.sqrt Real.pi
  have hr_ge : (Real.sqrt Real.pi / 4) * (1 / Real.sqrt α) ≤ r_val := by
    dsimp only [r_val]
    have h1 : (1 / 4) / Real.sqrt α ≤ W (τ k) / Real.sqrt α :=
      div_le_div_of_nonneg_right hWy0 (le_of_lt hsα_pos)
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg Real.pi)
    linarith only [h2, show (1 / 4) / Real.sqrt α * Real.sqrt Real.pi = (Real.sqrt Real.pi / 4) * (1 / Real.sqrt α) by ring]
  have hr_pos : 0 < r_val := lt_of_lt_of_le (by positivity) hr_ge
  have herr_le : δ_core * (1 / Real.sqrt α) ≤ r_val / 2 := by
    have h1 : δ_core ≤ (1 / 64) * (Real.sqrt Real.pi / 4) := by
      rw [hδcore]; exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
    have h2 : δ_core * (1 / Real.sqrt α) ≤ (1 / 64) * ((Real.sqrt Real.pi / 4) * (1 / Real.sqrt α)) := by
      nlinarith only [h1, div_pos one_pos hsα_pos]
    linarith only [h2, hr_ge, hr_pos]
  rcases phase_and_norm_of_approx hr_pos herr_le hcomb with ⟨_, hInorm_ge, hphase⟩
  constructor
  · have hI_ge : (1 / 8) * Real.sqrt Real.pi * Real.sqrt (6 * Real.pi / 5) * Real.sqrt X ≤ ‖I k‖ := by
      calc (1 / 8) * Real.sqrt Real.pi * Real.sqrt (6 * Real.pi / 5) * Real.sqrt X
          ≤ (1 / 8) * Real.sqrt Real.pi * (1 / Real.sqrt α) := by
            nlinarith only [hinv_sα_ge, Real.sqrt_nonneg Real.pi]
        _ = ((Real.sqrt Real.pi / 4) * (1 / Real.sqrt α)) / 2 := by ring
        _ ≤ r_val / 2 := by linarith only [hr_ge]
        _ ≤ ‖I k‖ := hInorm_ge
    have hsk_le : Real.sqrt (k : ℝ) ≤ Real.sqrt (5 / 4) * Real.sqrt X := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 5 / 4)]
      exact Real.sqrt_le_sqrt hk_hi
    have hdenom_le : A * Real.sqrt (k : ℝ) ≤
        (Real.pi * (∫ t : ℝ, w0 t) * Real.sqrt (5 / 4)) * (Real.sqrt X * X) := by
      have h1 := mul_le_mul hA_hi hsk_le (Real.sqrt_nonneg _) (by positivity)
      linarith only [h1, show Real.pi * (∫ t : ℝ, w0 t) * X * (Real.sqrt (5 / 4) * Real.sqrt X) =
        (Real.pi * (∫ t : ℝ, w0 t) * Real.sqrt (5 / 4)) * (Real.sqrt X * X) by ring]
    have hsk_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr (by linarith)
    dsimp only [ρ]
    calc (8 * c_Z) / X
        = ((1 / 8) * Real.sqrt Real.pi * Real.sqrt (6 * Real.pi / 5) * Real.sqrt X) /
          ((Real.pi * (∫ t : ℝ, w0 t) * Real.sqrt (5 / 4)) * (Real.sqrt X * X)) := by
            dsimp only [c_Z]
            have hsX : Real.sqrt X ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hX_pos)
            have hXne : X ≠ 0 := ne_of_gt hX_pos
            have hpine : Real.pi ≠ 0 := ne_of_gt hpi
            have hIwne : (∫ t : ℝ, w0 t) ≠ 0 := ne_of_gt hIw
            have hs54 : Real.sqrt (5 / 4 : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
            field_simp; ring
      _ ≤ ‖I k‖ / (A * Real.sqrt (k : ℝ)) :=
          div_le_div₀ (by positivity) hI_ge (mul_pos hA_pos hsk_pos) hdenom_le
  · have h1 : 4 * (δ_core * (1 / Real.sqrt α)) / r_val ≤
        4 * (δ_core * (1 / Real.sqrt α)) / ((Real.sqrt Real.pi / 4) * (1 / Real.sqrt α)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hr_ge
    have h2 : 4 * (δ_core * (1 / Real.sqrt α)) / ((Real.sqrt Real.pi / 4) * (1 / Real.sqrt α)) =
        4 * min (1 / 64) (min (ε / 16) (h / 8)) := by
      rw [hδcore]
      have hsα : (1 / Real.sqrt α) ≠ 0 := ne_of_gt (div_pos one_pos hsα_pos)
      have hsp4 : Real.sqrt Real.pi / 4 ≠ 0 := by positivity
      field_simp
    have h3 : 4 * min (1 / 64) (min (ε / 16) (h / 8)) ≤ min (ε / 4) (h / 2) := by
      have hmin := min_le_right (1 / 64 : ℝ) (min (ε / 16) (h / 8))
      have h4 : 4 * min (ε / 16) (h / 8) = min (ε / 4) (h / 2) := by
        rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 4)]
        congr 1 <;> ring
      linarith
    exact le_trans hphase (le_trans h1 (by linarith only [h2, h3]))

lemma psi_ctr_left_h {X K0 : ℝ} {k : ℕ} (hX : 0 < X) (hLy : 0 < Ly_ctr X K0)
    (hkle : (k : ℝ) ≤ (118 / 100 : ℝ) * X) (hkge : (7 / 8 : ℝ) * X ≤ (k : ℝ)) :
    B_ctr X K0 (2 * Real.pi * (k : ℝ)) + (2 * Real.pi * (k : ℝ)) * Real.log (k : ℝ) -
      2 * Real.pi * (k : ℝ) = Real.pi / 4 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hy_gt : Real.pi * X < 2 * Real.pi * (k : ℝ) := by nlinarith
  have hchi : chi_ctr X (2 * Real.pi * (k : ℝ)) = 1 := by
    unfold chi_ctr
    apply Real.smoothTransition.one_of_one_le
    rw [one_le_div (by positivity : 0 < Real.pi * X / 2)]; linarith
  have hst : Real.smoothTransition ((2 * Real.pi * (k : ℝ) - y0_ctr X) / Ly_ctr X K0) = 0 := by
    apply Real.smoothTransition.zero_of_nonpos
    unfold y0_ctr
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (le_of_lt hLy)
  unfold B_ctr B0_ctr
  rw [hchi, hst, one_mul, mul_zero, add_zero]
  have hdiv : (2 * Real.pi * (k : ℝ)) / (2 * Real.pi) = (k : ℝ) := by field_simp
  rw [hdiv]; ring

lemma psi_ctr_right_h {X K0 : ℝ} {k : ℕ} (hX : 0 < X) (hLy : 0 < Ly_ctr X K0)
    (hkge : (118 / 100 : ℝ) * X + X / (K0 * Real.log X) ≤ (k : ℝ))
    (hK0log : 0 < K0 * Real.log X) :
    B_ctr X K0 (2 * Real.pi * (k : ℝ)) + (2 * Real.pi * (k : ℝ)) * Real.log (k : ℝ) -
      2 * Real.pi * (k : ℝ) = Real.pi / 4 + 2 * Real.pi := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hy_gt : Real.pi * X < 2 * Real.pi * (k : ℝ) := by
    have : 0 < X / (K0 * Real.log X) := div_pos hX hK0log
    nlinarith
  have hchi : chi_ctr X (2 * Real.pi * (k : ℝ)) = 1 := by
    unfold chi_ctr
    apply Real.smoothTransition.one_of_one_le
    rw [one_le_div (by positivity : 0 < Real.pi * X / 2)]; linarith
  have hst : Real.smoothTransition ((2 * Real.pi * (k : ℝ) - y0_ctr X) / Ly_ctr X K0) = 1 := by
    apply Real.smoothTransition.one_of_one_le
    rw [one_le_div hLy]
    unfold y0_ctr Ly_ctr
    have h1 : 2 * Real.pi * (X / (K0 * Real.log X)) = 2 * Real.pi * X / (K0 * Real.log X) := by ring
    nlinarith
  unfold B_ctr B0_ctr
  rw [hchi, hst, one_mul, mul_one]
  have hdiv : (2 * Real.pi * (k : ℝ)) / (2 * Real.pi) = (k : ℝ) := by field_simp
  rw [hdiv]; ring

lemma region_A_err_bound {X K0 L_big M_A α : ℝ} {k : ℕ}
    (hX_pos : 0 < X) (hK0_ge : 100 ≤ K0) (hlogX_ge : L_big ≤ Real.log X)
    (hLbig_ge : max 100 (max ((129 + 20 * Mw1_w0) * 16 / Real.sqrt Real.pi + 10)
      ((56 * Real.exp 4 * Real.sqrt (6 * Real.pi)) + 10)) ≤ L_big)
    (hMA_eq : M_A = (K0 * Real.log X) ^ 55) (hα_pos : 0 < α)
    (hXA2 : (K0 * Real.log X) ^ 275 / Real.sqrt X ≤
      1 / (2 * (2 * (6 / (5 * Real.pi) * Mw1_w0 * Real.sqrt (56 * Real.pi / 5)) +
        (D0 3 / 3) * (Real.sqrt (56 * Real.pi / 5)) ^ 3) + 1))
    (hsp : ‖e (-(B_ctr X K0 (2 * Real.pi * (k : ℝ)) + (2 * Real.pi * (k : ℝ)) * Real.log (k : ℝ))) *
        (∫ y : ℝ, (w0 ((y - u_ctr X) / T_ctr X) : ℂ) * e (B_ctr X K0 y + y * Real.log k)) -
        ((w0 ((2 * Real.pi * (k : ℝ) - u_ctr X) / T_ctr X) / Real.sqrt α : ℝ) : ℂ) *
          (∫ t in (-M_A)..M_A, e (-(t ^ 2)))‖ ≤
      ((120 + 20 * Mw1_w0) / M_A +
       (2 * M_A ^ 2 * (6 / (5 * Real.pi) * Mw1_w0 * Real.sqrt (56 * Real.pi / 5)) +
        (D0 3 / 3) * M_A ^ 4 * (Real.sqrt (56 * Real.pi / 5)) ^ 3) / Real.sqrt X) *
      (1 / Real.sqrt α)) :
    ‖e (-(B_ctr X K0 (2 * Real.pi * (k : ℝ)) + (2 * Real.pi * (k : ℝ)) * Real.log (k : ℝ))) *
      (∫ y : ℝ, (w0 ((y - u_ctr X) / T_ctr X) : ℂ) * e (B_ctr X K0 y + y * Real.log k)) -
      ((w0 ((2 * Real.pi * (k : ℝ) - u_ctr X) / T_ctr X) / Real.sqrt α * Real.sqrt Real.pi : ℝ) : ℂ) *
        e (-(Real.pi / 4))‖ ≤
      (Real.sqrt Real.pi / 16 / (K0 * Real.log X) ^ 41) * (1 / Real.sqrt α) := by
  let W : ℝ → ℝ := fun y => w0 ((y - u_ctr X) / T_ctr X)
  let I_k : ℂ := ∫ y : ℝ, (W y : ℂ) * e (B_ctr X K0 y + y * Real.log k)
  let r_sc : ℝ := Real.sqrt (56 * Real.pi / 5)
  let C_sp : ℝ := 2 * (6 / (5 * Real.pi) * Mw1_w0 * r_sc) + (D0 3 / 3) * r_sc ^ 3
  have hpi : 0 < Real.pi := Real.pi_pos
  have hMw1 : 0 < Mw1_w0 := Mw1_w0_pos
  have hrsc_pos : 0 < r_sc := Real.sqrt_pos.mpr (by positivity)
  have hCsp_pos : 0 < C_sp := by have := D0_pos 3; positivity
  have hlogX_100 : 100 ≤ Real.log X := le_trans (le_trans (le_max_left _ _) hLbig_ge) hlogX_ge
  have hK0log_ge : 100 ≤ K0 * Real.log X := by nlinarith
  have hK0log_pos : 0 < K0 * Real.log X := by linarith
  have hMA_pos : 0 < M_A := by rw [hMA_eq]; positivity
  have hsα_pos : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα_pos
  have hfres := fresnel_bound hMA_pos
  have hrearr : e (-(B_ctr X K0 (2 * Real.pi * (k : ℝ)) + (2 * Real.pi * (k : ℝ)) * Real.log (k : ℝ))) * I_k -
      ((W (2 * Real.pi * (k : ℝ)) / Real.sqrt α * Real.sqrt Real.pi : ℝ) : ℂ) * e (-(Real.pi / 4)) =
      (e (-(B_ctr X K0 (2 * Real.pi * (k : ℝ)) + (2 * Real.pi * (k : ℝ)) * Real.log (k : ℝ))) * I_k -
       ((W (2 * Real.pi * (k : ℝ)) / Real.sqrt α : ℝ) : ℂ) * (∫ t in (-M_A)..M_A, e (-(t ^ 2)))) +
      ((W (2 * Real.pi * (k : ℝ)) / Real.sqrt α : ℝ) : ℂ) *
        ((∫ t in (-M_A)..M_A, e (-(t ^ 2))) - (Real.sqrt Real.pi : ℂ) * e (-(Real.pi / 4))) := by
    push_cast; ring
  change ‖e (-(B_ctr X K0 (2 * Real.pi * (k : ℝ)) + (2 * Real.pi * (k : ℝ)) * Real.log (k : ℝ))) * I_k -
      ((W (2 * Real.pi * (k : ℝ)) / Real.sqrt α * Real.sqrt Real.pi : ℝ) : ℂ) * e (-(Real.pi / 4))‖ ≤ _
  rw [hrearr]
  have hn1 := norm_add_le
    (e (-(B_ctr X K0 (2 * Real.pi * (k : ℝ)) + (2 * Real.pi * (k : ℝ)) * Real.log (k : ℝ))) * I_k -
     ((W (2 * Real.pi * (k : ℝ)) / Real.sqrt α : ℝ) : ℂ) * (∫ t in (-M_A)..M_A, e (-(t ^ 2))))
    (((W (2 * Real.pi * (k : ℝ)) / Real.sqrt α : ℝ) : ℂ) *
      ((∫ t in (-M_A)..M_A, e (-(t ^ 2))) - (Real.sqrt Real.pi : ℂ) * e (-(Real.pi / 4))))
  have hterm2 : ‖((W (2 * Real.pi * (k : ℝ)) / Real.sqrt α : ℝ) : ℂ) *
      ((∫ t in (-M_A)..M_A, e (-(t ^ 2))) - (Real.sqrt Real.pi : ℂ) * e (-(Real.pi / 4)))‖ ≤
      (7 / M_A) * (1 / Real.sqrt α) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (w0_nonneg _) (le_of_lt hsα_pos))]
    have hW1 : W (2 * Real.pi * (k : ℝ)) / Real.sqrt α ≤ 1 / Real.sqrt α :=
      div_le_div_of_nonneg_right (w0_le_one _) (le_of_lt hsα_pos)
    calc W (2 * Real.pi * (k : ℝ)) / Real.sqrt α *
          ‖(∫ t in (-M_A)..M_A, e (-(t ^ 2))) - (Real.sqrt Real.pi : ℂ) * e (-(Real.pi / 4))‖
        ≤ (1 / Real.sqrt α) * (7 / M_A) := mul_le_mul hW1 hfres (norm_nonneg _) (by positivity)
      _ = (7 / M_A) * (1 / Real.sqrt α) := by ring
  have hcore_A : (2 * M_A ^ 2 * (6 / (5 * Real.pi) * Mw1_w0 * r_sc) +
      (D0 3 / 3) * M_A ^ 4 * r_sc ^ 3) / Real.sqrt X ≤ 1 / M_A := by
    have hMA1 : 1 ≤ M_A := by rw [hMA_eq]; exact one_le_pow₀ (by linarith)
    have hnum : 2 * M_A ^ 2 * (6 / (5 * Real.pi) * Mw1_w0 * r_sc) +
        (D0 3 / 3) * M_A ^ 4 * r_sc ^ 3 ≤ 2 * C_sp * M_A ^ 4 := by
      dsimp only [C_sp]
      have hMA24 : M_A ^ 2 ≤ M_A ^ 4 := pow_le_pow_right₀ hMA1 (by norm_num)
      have hc1 : 0 ≤ 6 / (5 * Real.pi) * Mw1_w0 * r_sc := by positivity
      have hc2 : 0 ≤ D0 3 / 3 * r_sc ^ 3 := by have := D0_pos 3; positivity
      have hm4 : 0 ≤ M_A ^ 4 := by positivity
      nlinarith only [hMA24, hc1, hc2, hm4]
    have hpow : M_A ^ 4 * M_A = (K0 * Real.log X) ^ 275 := by rw [hMA_eq]; ring
    have h3 : (2 * C_sp * M_A ^ 4) / Real.sqrt X ≤ 1 / M_A := by
      rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hX_pos) hMA_pos, one_mul]
      have h4 : 2 * C_sp * M_A ^ 4 * M_A = (2 * C_sp) * (K0 * Real.log X) ^ 275 := by rw [← hpow]; ring
      rw [h4]
      have h5 : (K0 * Real.log X) ^ 275 ≤ (1 / (2 * C_sp + 1)) * Real.sqrt X :=
        (div_le_iff₀ (Real.sqrt_pos.mpr hX_pos)).mp hXA2
      have h6 : (2 * C_sp) * ((1 / (2 * C_sp + 1)) * Real.sqrt X) ≤ Real.sqrt X := by
        have : 2 * C_sp / (2 * C_sp + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
        have h7 : (2 * C_sp) * ((1 / (2 * C_sp + 1)) * Real.sqrt X) =
            (2 * C_sp / (2 * C_sp + 1)) * Real.sqrt X := by ring
        rw [h7]; nlinarith only [this, Real.sqrt_nonneg X]
      exact le_trans (mul_le_mul_of_nonneg_left h5 (by positivity)) h6
    exact le_trans (div_le_div_of_nonneg_right hnum (Real.sqrt_nonneg X)) h3
  have htot : (128 + 20 * Mw1_w0) / M_A ≤ Real.sqrt Real.pi / 16 / (K0 * Real.log X) ^ 41 := by
    have hm1 := le_max_left ((129 + 20 * Mw1_w0) * 16 / Real.sqrt Real.pi + 10)
      ((56 * Real.exp 4 * Real.sqrt (6 * Real.pi)) + 10)
    have hm2 := le_trans hm1 (le_trans (le_max_right _ _) hLbig_ge)
    have h1 : (129 + 20 * Mw1_w0) * 16 / Real.sqrt Real.pi ≤ L_big := by linarith only [hm2]
    have h2 : (129 + 20 * Mw1_w0) * 16 / Real.sqrt Real.pi ≤ (K0 * Real.log X) ^ 14 := by
      have ha : L_big ≤ K0 * Real.log X := by nlinarith only [hlogX_ge, hK0_ge, hlogX_100]
      have hb : K0 * Real.log X ≤ (K0 * Real.log X) ^ 14 := by
        have := pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ K0 * Real.log X) (by norm_num : 1 ≤ 14)
        simpa using this
      linarith only [h1, ha, hb]
    have hMA_split : M_A = (K0 * Real.log X) ^ 41 * (K0 * Real.log X) ^ 14 := by rw [hMA_eq]; ring
    rw [hMA_split, div_le_div_iff₀ (by positivity) (by positivity)]
    have h3 : (128 + 20 * Mw1_w0) ≤ (Real.sqrt Real.pi / 16) * (K0 * Real.log X) ^ 14 := by
      have := (div_le_iff₀ (Real.sqrt_pos.mpr hpi)).mp h2
      linarith only [this, hMw1]
    nlinarith only [h3, pow_pos hK0log_pos 41]
  have hsum1 : (120 + 20 * Mw1_w0) / M_A + 1 / M_A + 7 / M_A = (128 + 20 * Mw1_w0) / M_A := by ring
  nlinarith only [hn1, hsp, hterm2, hcore_A, htot, hsum1, div_pos one_pos hsα_pos]

lemma region_A_k_bound_ctr {X K0 t0 L_big : ℝ} {k : ℕ}
    (hX_100 : 100 ≤ X) (hK0_ge : 100 ≤ K0) (hlogX_ge : L_big ≤ Real.log X)
    (hLbig_ge : max 100 (max ((129 + 20 * Mw1_w0) * 16 / Real.sqrt Real.pi + 10)
      ((56 * Real.exp 4 * Real.sqrt (6 * Real.pi)) + 10)) ≤ L_big)
    (ht0_eq : t0 = 1 / (20 * Real.log (K0 * Real.log X)))
    (hXA1 : (K0 * Real.log X) ^ 56 / Real.sqrt X ≤ 1 / (20 * Real.sqrt (56 * Real.pi / 5)))
    (hXA2 : (K0 * Real.log X) ^ 275 / Real.sqrt X ≤
      1 / (2 * (2 * (6 / (5 * Real.pi) * Mw1_w0 * Real.sqrt (56 * Real.pi / 5)) +
        (D0 3 / 3) * (Real.sqrt (56 * Real.pi / 5)) ^ 3) + 1))
    (hs_bounds : ∀ y ∈ Set.Icc (u_ctr X) (u_ctr X + T_ctr X),
      5 / 7 ≤ 2 * Real.pi * deriv (fun y => Real.exp (-deriv (B_ctr X K0) y)) y ∧
      2 * Real.pi * deriv (fun y => Real.exp (-deriv (B_ctr X K0) y)) y ≤ 5 / 3)
    (hB3 : ∀ z ∈ Set.Icc (u_ctr X) (u_ctr X + T_ctr X),
      |iteratedDeriv 3 (B_ctr X K0) z| ≤ D0 3 * X ^ (-(2 : ℤ)))
    (hY_end : X / 2 ≤ Real.exp (-deriv (B_ctr X K0) (u_ctr X)) ∧
      Real.exp (-deriv (B_ctr X K0) (u_ctr X + T_ctr X)) ≤ 2 * X)
    (hY_left : ∀ y ∈ Set.Icc (u_ctr X) (u_ctr X + T_ctr X), y ≤ y0_ctr X →
      Real.exp (-deriv (B_ctr X K0) y) = y / (2 * Real.pi))
    (hY_right : ∀ y ∈ Set.Icc (u_ctr X) (u_ctr X + T_ctr X), y0_ctr X + Ly_ctr X K0 ≤ y →
      Real.exp (-deriv (B_ctr X K0) y) = y / (2 * Real.pi))
    (hy0_margin : u_ctr X + t0 * T_ctr X ≤ 2 * Real.pi * (k : ℝ) ∧
      2 * Real.pi * (k : ℝ) ≤ u_ctr X + (1 - t0) * T_ctr X)
    (hk_outC : (k : ℝ) ≤ (118 / 100 : ℝ) * X ∨
      (118 / 100 : ℝ) * X + X / (K0 * Real.log X) ≤ (k : ℝ)) :
    let W : ℝ → ℝ := fun y => w0 ((y - u_ctr X) / T_ctr X)
    let A : ℝ := ∫ y : ℝ, W y
    let I : ℕ → ℂ := fun k => ∫ y : ℝ, (W y : ℂ) * e (B_ctr X K0 y + y * Real.log k)
    let ρ : ℕ → ℝ := fun k => ‖I k‖ / (A * Real.sqrt k)
    let β : ℕ → ℝ := fun k => Complex.arg (I k)
    let C_ρ_A : ℝ := 28 * Real.sqrt (6 * Real.pi) /
      ((5 / 6) * Real.pi * (∫ t : ℝ, w0 t) * Real.sqrt (7 / 8))
    ρ k * ‖(1 : ℂ) - e (β k)‖ ^ 2 ≤ C_ρ_A / (X * (K0 * Real.log X)) := by
  intro W A I ρ β C_ρ_A
  have hpi : 0 < Real.pi := Real.pi_pos
  have hIw : 0 < ∫ t : ℝ, w0 t := integral_w0_pos
  have hX_pos : 0 < X := by linarith
  have hMw1 : 0 < Mw1_w0 := Mw1_w0_pos
  have hlogX_100 : 100 ≤ Real.log X := le_trans (le_trans (le_max_left _ _) hLbig_ge) hlogX_ge
  have hK0log_ge : 100 ≤ K0 * Real.log X := by nlinarith
  have hK0log_pos : 0 < K0 * Real.log X := by linarith
  have hlog_K0log_gt : 1 < Real.log (K0 * Real.log X) := by
    have h1 : Real.exp 1 < K0 * Real.log X := by linarith [Real.exp_one_lt_d9]
    rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) h1
  have ht0_pos : 0 < t0 := by rw [ht0_eq]; positivity
  have ht0_lt : t0 < 1 / 20 := by
    rw [ht0_eq, div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 20)]; linarith
  let r_sc : ℝ := Real.sqrt (56 * Real.pi / 5)
  have hrsc_pos : 0 < r_sc := Real.sqrt_pos.mpr (by positivity)
  let C_sp : ℝ := 2 * (6 / (5 * Real.pi) * Mw1_w0 * r_sc) + (D0 3 / 3) * r_sc ^ 3
  have hCsp_pos : 0 < C_sp := by have := D0_pos 3; positivity
  have hA_eq : A = T_ctr X * ∫ t : ℝ, w0 t := A_ctr_eq X hX_pos
  have hA_pos : 0 < A := by rw [hA_eq]; exact mul_pos (T_ctr_pos hX_pos) hIw
  have hA_lo : (5 / 6) * Real.pi * (∫ t : ℝ, w0 t) * X ≤ A := by
    rw [hA_eq]
    calc (5 / 6) * Real.pi * (∫ t : ℝ, w0 t) * X
        = ((5 / 6) * Real.pi * X) * (∫ t : ℝ, w0 t) := by ring
      _ ≤ T_ctr X * (∫ t : ℝ, w0 t) := mul_le_mul_of_nonneg_right (le_of_lt (T_ctr_bounds hX_pos).1) (le_of_lt hIw)
  have hy0_J : 2 * Real.pi * (k : ℝ) ∈ Set.Icc (u_ctr X) (u_ctr X + T_ctr X) :=
    ⟨by nlinarith [hy0_margin.1, T_ctr_pos hX_pos], by nlinarith [hy0_margin.2, T_ctr_pos hX_pos]⟩
  have hk_ge_78 : (7 / 8 : ℝ) * X ≤ (k : ℝ) := by
    have hu := (u_ctr_bounds hX_pos).1; nlinarith [hy0_J.1]
  have hY_y0 : Real.exp (-deriv (B_ctr X K0) (2 * Real.pi * (k : ℝ))) = (k : ℝ) := by
    rcases hk_outC with hle | hge
    · rw [hY_left _ hy0_J (by unfold y0_ctr; nlinarith)]; field_simp
    · rw [hY_right _ hy0_J (by
        unfold y0_ctr Ly_ctr
        have hmul := mul_le_mul_of_nonneg_left hge (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
        have heq : 2 * Real.pi * ((118 / 100 : ℝ) * X + X / (K0 * Real.log X)) =
            2 * Real.pi * (118 / 100 * X) + 2 * Real.pi * X / (K0 * Real.log X) := by ring
        linarith only [hmul, heq])]; field_simp
  have heΘ : e (B_ctr X K0 (2 * Real.pi * (k : ℝ)) + (2 * Real.pi * (k : ℝ)) * Real.log (k : ℝ) - Real.pi / 4) = 1 := by
    have hLy : 0 < Ly_ctr X K0 := by unfold Ly_ctr; positivity
    rcases hk_outC with hle | hge
    · have hpsi := psi_ctr_left_h hX_pos hLy hle hk_ge_78
      have heq : B_ctr X K0 (2 * Real.pi * (k : ℝ)) + (2 * Real.pi * (k : ℝ)) * Real.log (k : ℝ) - Real.pi / 4 =
          2 * Real.pi * (k : ℝ) := by linarith
      rw [heq]; exact e_two_pi_mul_nat k
    · have hpsi := psi_ctr_right_h hX_pos hLy hge hK0log_pos
      have heq : B_ctr X K0 (2 * Real.pi * (k : ℝ)) + (2 * Real.pi * (k : ℝ)) * Real.log (k : ℝ) - Real.pi / 4 =
          2 * Real.pi * ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
      rw [heq]; exact e_two_pi_mul_nat (k + 1)
  let M_A : ℝ := (K0 * Real.log X) ^ 55
  have hMA_pos : 0 < M_A := by positivity
  have hB2 := deriv2_B_ctr_bounds hX_pos hy0_J hs_bounds hY_end
  let α := -(iteratedDeriv 2 (B_ctr X K0) (2 * Real.pi * (k : ℝ))) / 2
  have hα_lo : 5 / (56 * Real.pi * X) ≤ α := by
    dsimp only [α]
    have heq : 5 / (56 * Real.pi * X) = (5 / (28 * Real.pi * X)) / 2 := by ring
    linarith only [hB2.2, heq]
  have hα_pos : 0 < α := lt_of_lt_of_le (by positivity) hα_lo
  have hsα_pos : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα_pos
  have hinv_sα_le : 1 / Real.sqrt α ≤ r_sc * Real.sqrt X := by
    have h1 := one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity : 0 < 5 / (56 * Real.pi * X)))
      (Real.sqrt_le_sqrt hα_lo)
    have h2 : 1 / Real.sqrt (5 / (56 * Real.pi * X)) = r_sc * Real.sqrt X := by
      dsimp only [r_sc]
      rw [Real.sqrt_div (by norm_num), Real.sqrt_div (by positivity),
        Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 56 * Real.pi)]
      have h5 : Real.sqrt 5 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
      have h56 : Real.sqrt (56 * Real.pi) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
      have hX' : Real.sqrt X ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hX_pos)
      field_simp
    linarith
  have hstep_A : M_A / Real.sqrt α ≤ t0 * T_ctr X := by
    have h2 : (K0 * Real.log X) ^ 56 ≤ (1 / (20 * r_sc)) * Real.sqrt X :=
      (div_le_iff₀ (Real.sqrt_pos.mpr hX_pos)).mp hXA1
    have hlog_le : Real.log (K0 * Real.log X) ≤ K0 * Real.log X :=
      le_trans (Real.log_le_sub_one_of_pos hK0log_pos) (by linarith)
    have h3 : M_A * (20 * Real.log (K0 * Real.log X)) * r_sc ≤ Real.sqrt X := by
      have ha : M_A * Real.log (K0 * Real.log X) ≤ (K0 * Real.log X) ^ 56 := by
        dsimp only [M_A]
        calc (K0 * Real.log X) ^ 55 * Real.log (K0 * Real.log X)
            ≤ (K0 * Real.log X) ^ 55 * (K0 * Real.log X) :=
              mul_le_mul_of_nonneg_left hlog_le (by positivity)
          _ = (K0 * Real.log X) ^ 56 := by ring
      have hb : (K0 * Real.log X) ^ 56 * (20 * r_sc) ≤ Real.sqrt X := by
        have := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ 20 * r_sc)
        have hc : (1 / (20 * r_sc)) * Real.sqrt X * (20 * r_sc) = Real.sqrt X := by field_simp
        linarith only [this, hc]
      nlinarith only [ha, hb, hrsc_pos]
    have h4 : M_A * r_sc * Real.sqrt X ≤ t0 * X := by
      rw [ht0_eq, one_div_mul_eq_div, le_div_iff₀ (by positivity)]
      have hsq : Real.sqrt X * Real.sqrt X = X := Real.mul_self_sqrt (le_of_lt hX_pos)
      calc M_A * r_sc * Real.sqrt X * (20 * Real.log (K0 * Real.log X))
          = (M_A * (20 * Real.log (K0 * Real.log X)) * r_sc) * Real.sqrt X := by ring
        _ ≤ Real.sqrt X * Real.sqrt X := mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg X)
        _ = X := hsq
    have h5 : X ≤ T_ctr X := by
      have hTlo := (T_ctr_bounds hX_pos).1
      have hpi3 : 3 < Real.pi := Real.pi_gt_three
      nlinarith only [hTlo, hpi3, hX_pos]
    calc M_A / Real.sqrt α = M_A * (1 / Real.sqrt α) := by ring
      _ ≤ M_A * (r_sc * Real.sqrt X) := mul_le_mul_of_nonneg_left hinv_sα_le (le_of_lt hMA_pos)
      _ = M_A * r_sc * Real.sqrt X := by ring
      _ ≤ t0 * X := h4
      _ ≤ t0 * T_ctr X := mul_le_mul_of_nonneg_left h5 (le_of_lt ht0_pos)
  have hsp := (stationary_phase_ctr (by linarith) hMA_pos ht0_pos (by linarith)
    hs_bounds hY_end hB3 hy0_margin hY_y0 hstep_A).2
  have hfres := fresnel_bound hMA_pos
  have hW_lo : 1 / (K0 * Real.log X) ^ 40 ≤ W (2 * Real.pi * (k : ℝ)) := by
    dsimp only [W]
    have hs_lo : t0 ≤ (2 * Real.pi * (k : ℝ) - u_ctr X) / T_ctr X := by
      rw [le_div_iff₀ (T_ctr_pos hX_pos)]; linarith [hy0_margin.1]
    have hs_hi : (2 * Real.pi * (k : ℝ) - u_ctr X) / T_ctr X ≤ 1 - t0 := by
      rw [div_le_iff₀ (T_ctr_pos hX_pos)]; linarith [hy0_margin.2]
    have hw_ge_t0 : w0 t0 ≤ w0 ((2 * Real.pi * (k : ℝ) - u_ctr X) / T_ctr X) := by
      rcases le_total ((2 * Real.pi * (k : ℝ) - u_ctr X) / T_ctr X) (1 / 2) with hle | hge
      · exact w0_mono ⟨le_of_lt ht0_pos, by linarith⟩ ⟨by linarith, hle⟩ hs_lo
      · rw [← w0_symm t0]
        exact w0_anti ⟨hge, by linarith⟩ ⟨by linarith, by linarith⟩ hs_hi
    have ht0_oo : t0 ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht0_pos, by linarith⟩
    have hwt0 : 1 / (K0 * Real.log X) ^ 40 ≤ w0 t0 := by
      rw [w0_eq_exp ht0_oo]
      have hprod : t0 / 2 ≤ t0 * (1 - t0) := by nlinarith only [ht0_pos, ht0_lt]
      have hinv : 1 / (t0 * (1 - t0)) ≤ 1 / (t0 / 2) :=
        one_div_le_one_div_of_le (by positivity) hprod
      have h2inv : 1 / (t0 / 2) = 40 * Real.log (K0 * Real.log X) := by
        rw [ht0_eq]; field_simp; ring
      have hexp : -(40 * Real.log (K0 * Real.log X)) ≤ 4 - 1 / (t0 * (1 - t0)) := by linarith only [hinv, h2inv]
      calc 1 / (K0 * Real.log X) ^ 40
          = Real.exp (-(40 * Real.log (K0 * Real.log X))) := by
            rw [Real.exp_neg,
              show (40 : ℝ) * Real.log (K0 * Real.log X) = ((40 : ℕ) : ℝ) * Real.log (K0 * Real.log X) by norm_num,
              ← Real.log_pow, Real.exp_log (pow_pos hK0log_pos 40), one_div]
        _ ≤ Real.exp (4 - 1 / (t0 * (1 - t0))) := Real.exp_le_exp.mpr hexp
    exact le_trans hwt0 hw_ge_t0
  have herr_A : ‖e (-(B_ctr X K0 (2 * Real.pi * (k : ℝ)) + (2 * Real.pi * (k : ℝ)) * Real.log (k : ℝ))) * I k -
      ((W (2 * Real.pi * (k : ℝ)) / Real.sqrt α * Real.sqrt Real.pi : ℝ) : ℂ) * e (-(Real.pi / 4))‖ ≤
      (Real.sqrt Real.pi / 16 / (K0 * Real.log X) ^ 41) * (1 / Real.sqrt α) :=
    region_A_err_bound hX_pos hK0_ge hlogX_ge hLbig_ge rfl hα_pos hXA2 hsp
  let r_A := W (2 * Real.pi * (k : ℝ)) / Real.sqrt α * Real.sqrt Real.pi
  have hrA_ge : (Real.sqrt Real.pi / (K0 * Real.log X) ^ 40) * (1 / Real.sqrt α) ≤ r_A := by
    dsimp only [r_A]
    have h1 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hW_lo (le_of_lt hsα_pos)) (Real.sqrt_nonneg Real.pi)
    linarith only [h1, show 1 / (K0 * Real.log X) ^ 40 / Real.sqrt α * Real.sqrt Real.pi =
      (Real.sqrt Real.pi / (K0 * Real.log X) ^ 40) * (1 / Real.sqrt α) by ring]
  have hrA_pos : 0 < r_A := lt_of_lt_of_le (by positivity) hrA_ge
  have herr_le : (Real.sqrt Real.pi / 16 / (K0 * Real.log X) ^ 41) * (1 / Real.sqrt α) ≤ r_A / 2 := by
    have h2 : Real.sqrt Real.pi / 16 / (K0 * Real.log X) ^ 41 ≤ (Real.sqrt Real.pi / (K0 * Real.log X) ^ 40) / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
      have h5 : (Real.sqrt Real.pi / (K0 * Real.log X) ^ 40) * (K0 * Real.log X) ^ 41 =
          Real.sqrt Real.pi * (K0 * Real.log X) := by
        have hpow : (K0 * Real.log X) ^ 41 = (K0 * Real.log X) ^ 40 * (K0 * Real.log X) := by ring
        rw [hpow]; field_simp [ne_of_gt (pow_pos hK0log_pos 40)]
      nlinarith only [h5, hK0log_ge, Real.sqrt_pos.mpr hpi]
    nlinarith only [h2, hrA_ge, div_pos one_pos hsα_pos]
  rcases phase_and_norm_of_approx hrA_pos herr_le herr_A with ⟨_, _, hphA⟩
  rw [heΘ] at hphA
  have hphA_le : ‖(1 : ℂ) - e (β k)‖ ≤ 1 / (4 * (K0 * Real.log X)) := by
    rw [norm_sub_rev]
    have h1 : 4 * ((Real.sqrt Real.pi / 16 / (K0 * Real.log X) ^ 41) * (1 / Real.sqrt α)) / r_A ≤
        4 * ((Real.sqrt Real.pi / 16 / (K0 * Real.log X) ^ 41) * (1 / Real.sqrt α)) /
          ((Real.sqrt Real.pi / (K0 * Real.log X) ^ 40) * (1 / Real.sqrt α)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hrA_ge
    have h2 : 4 * ((Real.sqrt Real.pi / 16 / (K0 * Real.log X) ^ 41) * (1 / Real.sqrt α)) /
          ((Real.sqrt Real.pi / (K0 * Real.log X) ^ 40) * (1 / Real.sqrt α)) =
        1 / (4 * (K0 * Real.log X)) := by
      have hsα : 1 / Real.sqrt α ≠ 0 := ne_of_gt (div_pos one_pos hsα_pos)
      have hsp : Real.sqrt Real.pi ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpi)
      have hK0ne : K0 * Real.log X ≠ 0 := ne_of_gt hK0log_pos
      have hpow : (K0 * Real.log X) ^ 41 = (K0 * Real.log X) ^ 40 * (K0 * Real.log X) := by ring
      rw [hpow]; field_simp; ring
    exact le_trans hphA (by linarith only [h1, h2])
  have hdiff2 : ‖(1 : ℂ) - e (β k)‖ ^ 2 ≤ 1 / (K0 * Real.log X) := by
    have h1 : ‖(1 : ℂ) - e (β k)‖ ^ 2 ≤ (1 / (4 * (K0 * Real.log X))) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hphA_le 2
    have h2 : (1 / (4 * (K0 * Real.log X))) ^ 2 ≤ 1 / (K0 * Real.log X) := by
      rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) hK0log_pos]
      nlinarith only [hK0log_ge]
    exact le_trans h1 h2
  have hρ_le : ρ k ≤ C_ρ_A / X := by
    have hsk_ge : Real.sqrt (7 / 8) * Real.sqrt X ≤ Real.sqrt (k : ℝ) := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 7 / 8)]
      exact Real.sqrt_le_sqrt hk_ge_78
    have hIvdc := I_ctr_vdc_bound hX_pos hs_bounds hY_end k
    have hdenom : ((5 / 6) * Real.pi * (∫ t : ℝ, w0 t) * Real.sqrt (7 / 8)) * (X * Real.sqrt X) ≤
        A * Real.sqrt (k : ℝ) := by
      have := mul_le_mul hA_lo hsk_ge (by positivity) (le_of_lt hA_pos)
      linarith only [this, show (5 / 6) * Real.pi * (∫ t : ℝ, w0 t) * X * (Real.sqrt (7 / 8) * Real.sqrt X) =
        ((5 / 6) * Real.pi * (∫ t : ℝ, w0 t) * Real.sqrt (7 / 8)) * (X * Real.sqrt X) by ring]
    dsimp only [ρ]
    calc ‖I k‖ / (A * Real.sqrt (k : ℝ))
        ≤ (28 * Real.sqrt (6 * Real.pi * X)) /
          (((5 / 6) * Real.pi * (∫ t : ℝ, w0 t) * Real.sqrt (7 / 8)) * (X * Real.sqrt X)) :=
          div_le_div₀ (by positivity) hIvdc (by positivity) hdenom
      _ = C_ρ_A / X := by
          dsimp only [C_ρ_A]
          rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 6 * Real.pi)]
          have hsX : Real.sqrt X ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hX_pos)
          have hXne : X ≠ 0 := ne_of_gt hX_pos
          have hpine : Real.pi ≠ 0 := ne_of_gt hpi
          have hIwne : (∫ t : ℝ, w0 t) ≠ 0 := ne_of_gt hIw
          have hs78 : Real.sqrt (7 / 8 : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
          field_simp
  calc ρ k * ‖(1 : ℂ) - e (β k)‖ ^ 2 ≤ (C_ρ_A / X) * (1 / (K0 * Real.log X)) :=
        mul_le_mul hρ_le hdiff2 (sq_nonneg _) (by positivity)
    _ = C_ρ_A / (X * (K0 * Real.log X)) := by ring

end Conjectures.Cuts.RefuteSI13V2
