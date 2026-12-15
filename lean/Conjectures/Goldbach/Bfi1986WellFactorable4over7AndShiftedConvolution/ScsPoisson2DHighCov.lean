import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.ScsPoisson2DFourier14
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.ScsPoisson2DOsc

/-!
Part 2 (`τ₃ * d` shifted convolution at `x^(8/9 + ε)`, `1 ≤ h ≤ x^(2/3)`):
High-Oscillation Change of Variables & Fourier Truncation (`ScsPoisson2DHighCore`).

Exports:
- `scsFhat2D_boxSubF_cov_high_osc`: exact `(y, z) ↦ (v', t)` change of variables and
  4D logarithmic Fourier expansion for `sk * sl = 1`, `T₀^2 ∈ [1/6, 6]`.
- `scsHighTermDTrunc`, `scsHighMainSum`: truncated 4D Fourier approximation on `|ξ| ≤ Ξ`.
- `scsHigh_fourier_cont`: continuity of the 4 Fourier transforms (`α = 0`).
- `scsHigh_tail_le`: `‖scsShellSum - scsHighMainSum‖ ≤ C_tail_tot * x^(8/9)`.
-/

noncomputable section

namespace Bfi47Scs

open Complex Finset Filter MeasureTheory Set
open scoped FourierTransform BigOperators ContDiff Topology
open Goldbach.Dyadic2k.HighModulus
open Goldbach.Dyadic2k.HighModulus.BilateralLocal

private lemma norm_prod4_sub_le {a1 a2 a3 a4 b1 b2 b3 b4 : ℂ}
    {M1 M2 M3 M4 T1 T2 T3 T4 : ℝ}
    (ha1 : ‖a1‖ ≤ M1) (ht1 : ‖a1 - b1‖ ≤ T1)
    (hb1 : ‖b1‖ ≤ M1) (ha2 : ‖a2‖ ≤ M2) (hb2 : ‖b2‖ ≤ M2) (ht2 : ‖a2 - b2‖ ≤ T2)
    (ha3 : ‖a3‖ ≤ M3) (hb3 : ‖b3‖ ≤ M3) (ht3 : ‖a3 - b3‖ ≤ T3)
    (ha4 : ‖a4‖ ≤ M4) (ht4 : ‖a4 - b4‖ ≤ T4) :
    ‖a1 * a2 * a3 * a4 - b1 * b2 * b3 * b4‖ ≤
      T1 * M2 * M3 * M4 + M1 * T2 * M3 * M4 + M1 * M2 * T3 * M4 + M1 * M2 * M3 * T4 := by
  have hid : a1 * a2 * a3 * a4 - b1 * b2 * b3 * b4 =
      (a1 - b1) * a2 * a3 * a4 + b1 * (a2 - b2) * a3 * a4 +
      b1 * b2 * (a3 - b3) * a4 + b1 * b2 * b3 * (a4 - b4) := by ring
  rw [hid]
  have hM1 : 0 ≤ M1 := (norm_nonneg a1).trans ha1
  have hM2 : 0 ≤ M2 := (norm_nonneg a2).trans ha2
  have hM3 : 0 ≤ M3 := (norm_nonneg a3).trans ha3
  have hM4 : 0 ≤ M4 := (norm_nonneg a4).trans ha4
  have hT1 : 0 ≤ T1 := (norm_nonneg _).trans ht1
  have hT2 : 0 ≤ T2 := (norm_nonneg _).trans ht2
  have hT3 : 0 ≤ T3 := (norm_nonneg _).trans ht3
  have hT4 : 0 ≤ T4 := (norm_nonneg _).trans ht4
  have hn1 : ‖(a1 - b1) * a2 * a3 * a4‖ ≤ T1 * M2 * M3 * M4 := by
    simp only [norm_mul]
    exact mul_le_mul (mul_le_mul (mul_le_mul ht1 ha2 (norm_nonneg _) hT1)
      ha3 (norm_nonneg _) (mul_nonneg hT1 hM2)) ha4 (norm_nonneg _) (mul_nonneg (mul_nonneg hT1 hM2) hM3)
  have hn2 : ‖b1 * (a2 - b2) * a3 * a4‖ ≤ M1 * T2 * M3 * M4 := by
    simp only [norm_mul]
    exact mul_le_mul (mul_le_mul (mul_le_mul hb1 ht2 (norm_nonneg _) hM1)
      ha3 (norm_nonneg _) (mul_nonneg hM1 hT2)) ha4 (norm_nonneg _) (mul_nonneg (mul_nonneg hM1 hT2) hM3)
  have hn3 : ‖b1 * b2 * (a3 - b3) * a4‖ ≤ M1 * M2 * T3 * M4 := by
    simp only [norm_mul]
    exact mul_le_mul (mul_le_mul (mul_le_mul hb1 hb2 (norm_nonneg _) hM1)
      ht3 (norm_nonneg _) (mul_nonneg hM1 hM2)) ha4 (norm_nonneg _) (mul_nonneg (mul_nonneg hM1 hM2) hT3)
  have hn4 : ‖b1 * b2 * b3 * (a4 - b4)‖ ≤ M1 * M2 * M3 * T4 := by
    simp only [norm_mul]
    exact mul_le_mul (mul_le_mul (mul_le_mul hb1 hb2 (norm_nonneg _) hM1)
      hb3 (norm_nonneg _) (mul_nonneg hM1 hM2)) ht4 (norm_nonneg _) (mul_nonneg (mul_nonneg hM1 hM2) hM3)
  have htri := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add hn1 hn2)) hn3)) hn4)
  exact htri

lemma scs_norm_sum4_le_high {α₁ α₂ α₃ α₄ : Type*}
    (s₁ : Finset α₁) (s₂ : α₁ → Finset α₂) (s₃ : α₁ → α₂ → Finset α₃)
    (s₄ : α₁ → α₂ → α₃ → Finset α₄) (f : α₁ → α₂ → α₃ → α₄ → ℂ) :
    ‖∑ a ∈ s₁, ∑ b ∈ s₂ a, ∑ c ∈ s₃ a b, ∑ d ∈ s₄ a b c, f a b c d‖ ≤
      ∑ a ∈ s₁, ∑ b ∈ s₂ a, ∑ c ∈ s₃ a b, ∑ d ∈ s₄ a b c, ‖f a b c d‖ :=
  (norm_sum_le _ _).trans <| Finset.sum_le_sum fun _ _ =>
  (norm_sum_le _ _).trans <| Finset.sum_le_sum fun _ _ =>
  (norm_sum_le _ _).trans <| Finset.sum_le_sum fun _ _ => norm_sum_le _ _

lemma scs_norm_sum5_le_high {α₁ α₂ α₃ α₄ α₅ : Type*}
    (s₁ : Finset α₁) (s₂ : α₁ → Finset α₂) (s₃ : α₁ → α₂ → Finset α₃)
    (s₄ : α₁ → α₂ → α₃ → Finset α₄) (s₅ : α₁ → α₂ → α₃ → α₄ → Finset α₅)
    (f : α₁ → α₂ → α₃ → α₄ → α₅ → ℂ) :
    ‖∑ a ∈ s₁, ∑ b ∈ s₂ a, ∑ c ∈ s₃ a b, ∑ d ∈ s₄ a b c, ∑ e ∈ s₅ a b c d, f a b c d e‖ ≤
      ∑ a ∈ s₁, ∑ b ∈ s₂ a, ∑ c ∈ s₃ a b, ∑ d ∈ s₄ a b c, ∑ e ∈ s₅ a b c d, ‖f a b c d e‖ :=
  (norm_sum_le _ _).trans <| Finset.sum_le_sum fun _ _ =>
  (norm_sum_le _ _).trans <| Finset.sum_le_sum fun _ _ =>
  (norm_sum_le _ _).trans <| Finset.sum_le_sum fun _ _ =>
  (norm_sum_le _ _).trans <| Finset.sum_le_sum fun _ _ => norm_sum_le _ _

set_option maxHeartbeats 2400000 in
/-- **High-Oscillation `(y, z) ↦ (v', t)` Change of Variables + 4D Fourier Expansion**:
for `sk * sl = 1`, `T₀^2 ∈ [1/6, 6]`, maps `scsFhat2D` cleanly to `(v', t)` with
`t = √((k*y)/(l*z))`, `T₀ = √((K_r*B_r)/(L_r*C_r))`, `c_lam = 2π √(K_r*L_r)/Q₀`. -/
theorem scsFhat2D_boxSubF_cov_high_osc {x : ℝ} {h : ℕ} (p : ScsSmoothBoxParams x h)
    {ry rz : Fin 3} {a q' : ℕ} {K_r L_r : ℝ} {k l : ℕ} {sk sl : ℤ}
    (hx_pos : 0 < x) (hKr_pos : 0 < K_r) (hLr_pos : 0 < L_r)
    (ha_dy : (a : ℝ) / p.A ∈ Set.Icc (1 / 2 : ℝ) 2)
    (hq_lo : Real.exp (-9) ≤ (q' : ℝ) / p.Q₀) (hq_hi : (q' : ℝ) / p.Q₀ ≤ Real.exp 9)
    (hk_dy : (k : ℝ) / K_r ∈ Set.Icc (3 / 4 : ℝ) (4 / 3))
    (hl_dy : (l : ℝ) / L_r ∈ Set.Icc (3 / 4 : ℝ) (4 / 3))
    (hsk : |sk| = 1) (hsl : |sl| = 1) (hskl : sk * sl = 1)
    (hT0_lo : (1 / 6 : ℝ) ≤ K_r * (scsSubCenter ry * p.B) / (L_r * (scsSubCenter rz * p.C)))
    (hT0_hi : K_r * (scsSubCenter ry * p.B) / (L_r * (scsSubCenter rz * p.C)) ≤ 6)
    (k_tail : ℕ) (hk_tail : 2 ≤ k_tail) :
    let B_r : ℝ := scsSubCenter ry * p.B
    let C_r : ℝ := scsSubCenter rz * p.C
    let V_a : ℝ := B_r * C_r / 32
    let V_b : ℝ := 32 * B_r * C_r
    let T₀ : ℝ := Real.sqrt (K_r * B_r / (L_r * C_r))
    let sgn : ℝ := -(sk : ℝ)
    let c_lam : ℝ := 2 * Real.pi * Real.sqrt (K_r * L_r) / p.Q₀
    let u_geom : ℝ := (1 / 2 : ℝ) * Real.log ((k : ℝ) / K_r) + (1 / 2 : ℝ) * Real.log ((l : ℝ) / L_r) +
      (1 / 2 : ℝ) * Real.log (p.A / (a : ℝ)) - Real.log ((q' : ℝ) / p.Q₀)
    let t_D : ℝ := Real.log (2 * (p.j : ℝ) * p.A * B_r * C_r / (p.Q₀ * Real.sqrt x))
    let f_ry : ℝ → ℂ := scsSubWLog14 ry
    let f_rz : ℝ → ℂ := scsSubWLog14 rz
    let f_D : ℝ → ℂ := if p.isSum2 then scsStepSep14 t_D else scsBumpLog14Osc 0
    scsFhat2D (scsBoxSubF x p ry rz a q') (((sk * (k : ℤ) : ℤ) : ℝ) / (q' : ℝ))
      (((sl * (l : ℤ) : ℤ) : ℝ) / (q' : ℝ)) =
      ((p.A / (a : ℝ) : ℝ) : ℂ) *
      ∫ v' in V_a..V_b, ∫ t in (1 / 100 : ℝ)..(100 : ℝ),
        ((scsBumpPos (B_r * C_r / 16) (16 * B_r * C_r) v' * scsCutP p.P (p.A * v' / p.Z₀) *
          scsBumpPos (T₀ / 8) (8 * T₀) t * t⁻¹ : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((sgn * 2 * (c_lam * Real.sqrt v') * Real.exp u_geom : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((sgn * (c_lam * Real.sqrt v' * Real.exp u_geom) * (t - 1) ^ 2 / t : ℝ) : ℂ)) *
        (∫ η_y : ℝ, 𝓕 f_ry η_y * Complex.exp (2 * ↑Real.pi * Complex.I * (η_y : ℂ) *
          ((1 / 2 * Real.log (v' / (B_r * C_r)) - 1 / 2 * Real.log ((a : ℝ) / p.A) + Real.log (t / T₀) +
            1 / 2 * Real.log ((l : ℝ) / L_r) - 1 / 2 * Real.log ((k : ℝ) / K_r) : ℝ) : ℂ))) *
        (∫ η_z : ℝ, 𝓕 f_rz η_z * Complex.exp (2 * ↑Real.pi * Complex.I * (η_z : ℂ) *
          ((1 / 2 * Real.log (v' / (B_r * C_r)) - 1 / 2 * Real.log ((a : ℝ) / p.A) - Real.log (t / T₀) +
            1 / 2 * Real.log ((k : ℝ) / K_r) - 1 / 2 * Real.log ((l : ℝ) / L_r) : ℝ) : ℂ))) *
        (∫ ξ_D : ℝ, 𝓕 f_D ξ_D * Complex.exp (2 * ↑Real.pi * Complex.I * (ξ_D : ℂ) *
          ((Real.log (v' / (B_r * C_r)) - Real.log ((q' : ℝ) / p.Q₀) : ℝ) : ℂ))) := by
  intro B_r C_r V_a V_b T₀ sgn c_lam u_geom t_D f_ry f_rz f_D
  have hA_pos : 0 < p.A := lt_of_lt_of_le zero_lt_one p.hA_ge
  have hB_pos : 0 < p.B := lt_of_lt_of_le zero_lt_one (p.hA_ge.trans p.hAB)
  have hC_pos : 0 < p.C := lt_of_lt_of_le zero_lt_one ((p.hA_ge.trans p.hAB).trans p.hBC)
  have hQ₀_pos : 0 < p.Q₀ := lt_of_lt_of_le zero_lt_one p.hQ₀_ge
  have hBr_pos : 0 < B_r := mul_pos (scsSubCenter_pos ry) hB_pos
  have hCr_pos : 0 < C_r := mul_pos (scsSubCenter_pos rz) hC_pos
  have hBCr_pos : 0 < B_r * C_r := mul_pos hBr_pos hCr_pos
  have ha_pos : (0 : ℝ) < (a : ℝ) := by
    have h1 := (le_div_iff₀ hA_pos).mp ha_dy.1; linarith
  have hq'_pos : (0 : ℝ) < (q' : ℝ) := by
    have h0 := (Real.exp_pos (-9)).trans_le hq_lo
    exact (lt_div_iff₀ hQ₀_pos).mp h0 |> fun h => by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    have h1 := (le_div_iff₀ hKr_pos).mp hk_dy.1; linarith
  have hl_pos : (0 : ℝ) < (l : ℝ) := by
    have h1 := (le_div_iff₀ hLr_pos).mp hl_dy.1; linarith
  have hj_pos : (0 : ℝ) < (p.j : ℝ) := by exact_mod_cast p.hj_pos
  have hT0_pos : 0 < T₀ := Real.sqrt_pos.mpr (by positivity)
  have hT0_lo6 : (1 / 6 : ℝ) ≤ T₀ := by
    have hsq : (1 / 6 : ℝ) ^ 2 ≤ K_r * B_r / (L_r * C_r) := by linarith
    calc (1 / 6 : ℝ) = Real.sqrt ((1 / 6 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt (K_r * B_r / (L_r * C_r)) := Real.sqrt_le_sqrt hsq
  have hT0_hi6 : T₀ ≤ 6 := by
    have hsq : K_r * B_r / (L_r * C_r) ≤ (6 : ℝ) ^ 2 := by linarith
    calc Real.sqrt (K_r * B_r / (L_r * C_r)) ≤ Real.sqrt ((6 : ℝ) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = 6 := Real.sqrt_sq (by norm_num)
  have hsl_eq_sk : sl = sk := by
    rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hsk with rfl | rfl <;>
    rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hsl with rfl | rfl <;>
    omega
  have hVa_pos : 0 < V_a := by dsimp only [V_a]; positivity
  have hV_le : V_a ≤ V_b := by dsimp only [V_a, V_b]; linarith
  obtain ⟨_, _, hosc_props⟩ := scsBumpLog14Osc_fourier_uniform k_tail hk_tail
  have hosc_inv := fun α w => (hosc_props α).2.1 w
  obtain ⟨_, _, hstep_props⟩ := scsStepSep14_fourier_uniform k_tail hk_tail
  have hstep14_inv := fun t₀ w hw => (hstep_props t₀).2.1 w hw
  obtain ⟨_, _, hsub_props⟩ := scsSubWLog14_fourier_uniform k_tail hk_tail
  have hsub14_inv := fun r w hw => (hsub_props r).2.1 w hw
  unfold scsFhat2D
  -- Step 1: Inner `z` scaling `z = (p.A / (a * y)) * v'`, writing cleanly as smooth compactly supported `K_yv y v'`.
  let K_yv : ℝ → ℝ → ℂ := fun y v' =>
    if hy : y ∈ Set.Icc ((3 / 4 : ℝ) * B_r) ((4 / 3 : ℝ) * B_r) then
      let z := (p.A / ((a : ℝ) * y)) * v'
      ((p.A / ((a : ℝ) * y) : ℝ) : ℂ) *
        scsBoxSubF x p ry rz a q' y z *
        Complex.exp (-2 * ↑Real.pi * Complex.I *
          ((((((sk * (k : ℤ) : ℤ) : ℝ) / (q' : ℝ)) * y +
             (((sl * (l : ℤ) : ℤ) : ℝ) / (q' : ℝ)) * z) : ℝ) : ℂ))
    else 0
  let K_yv_sm : ℝ → ℝ → ℂ := fun y v' =>
    let y₀ := max ((B_r / 2 : ℝ)) y
    let z := (p.A / ((a : ℝ) * y₀)) * v'
    ((p.A / ((a : ℝ) * y₀) : ℝ) : ℂ) *
      scsBoxSubF x p ry rz a q' y z *
      Complex.exp (-2 * ↑Real.pi * Complex.I *
        ((((((sk * (k : ℤ) : ℤ) : ℝ) / (q' : ℝ)) * y +
           (((sl * (l : ℤ) : ℤ) : ℝ) / (q' : ℝ)) * z) : ℝ) : ℂ))
  have hK_eq_sm : K_yv = K_yv_sm := by
    funext y v'; dsimp only [K_yv, K_yv_sm]
    by_cases hy : y ∈ Set.Icc ((3 / 4 : ℝ) * B_r) ((4 / 3 : ℝ) * B_r)
    · rw [dif_pos hy, max_eq_right (by linarith [hy.1, hBr_pos])]
    · rw [dif_neg hy]
      have hy_not : y / B_r ∉ Set.Icc (3 / 4 : ℝ) (4 / 3) := fun hmem =>
        hy ⟨(le_div_iff₀ hBr_pos).mp hmem.1, (div_le_iff₀ hBr_pos).mp hmem.2⟩
      unfold scsBoxSubF
      rw [scsSubW_zero_of_not_mem ry hy_not, zero_mul, zero_mul, zero_mul, Complex.ofReal_zero,
        mul_zero, zero_mul]
  have hK_supp : ∀ y v',
      (y ∉ Set.Icc ((3 / 4 : ℝ) * B_r) ((4 / 3 : ℝ) * B_r) ∨ v' ∉ Set.Icc V_a V_b) →
      K_yv y v' = 0 := fun y v' h => by
    rcases h with hy | hv
    · dsimp only [K_yv]; rw [dif_neg hy]
    · by_cases hy : y ∈ Set.Icc ((3 / 4 : ℝ) * B_r) ((4 / 3 : ℝ) * B_r)
      · dsimp only [K_yv]; rw [dif_pos hy]
        have hy_pos : 0 < y := by nlinarith [hy.1, hBr_pos]
        have hnot_z : (p.A / ((a : ℝ) * y)) * v' / C_r ∉ Set.Icc (3 / 4 : ℝ) (4 / 3) := by
          intro hz; apply hv
          have heq : (a : ℝ) / p.A * y * ((p.A / ((a : ℝ) * y)) * v') = v' := by
            field_simp [hA_pos.ne', ha_pos.ne', hy_pos.ne']
          have hv_lo : V_a ≤ v' := by
            have h1 : (1 / 2 : ℝ) * ((3 / 4 : ℝ) * B_r) * ((3 / 4 : ℝ) * C_r) ≤ v' := by
              rw [← heq]
              exact mul_le_mul (mul_le_mul ha_dy.1 hy.1 (by positivity) (by positivity))
                ((le_div_iff₀ hCr_pos).mp hz.1) (by positivity) (by positivity)
            dsimp only [V_a]; linarith
          have hv_hi : v' ≤ V_b := by
            by_cases hv_nn : 0 ≤ v'
            · have h1 : v' ≤ (2 : ℝ) * ((4 / 3 : ℝ) * B_r) * ((4 / 3 : ℝ) * C_r) := by
                rw [← heq]
                exact mul_le_mul (mul_le_mul ha_dy.2 hy.2 (by positivity) (by positivity))
                  ((div_le_iff₀ hCr_pos).mp hz.2) (mul_nonneg (by positivity) hv_nn) (by positivity)
              dsimp only [V_b]; linarith
            · push Not at hv_nn; dsimp only [V_b]; linarith [hBCr_pos]
          exact ⟨hv_lo, hv_hi⟩
        unfold scsBoxSubF
        rw [scsSubW_zero_of_not_mem rz hnot_z, mul_zero, zero_mul, zero_mul,
          Complex.ofReal_zero, mul_zero, zero_mul]
      · dsimp only [K_yv]; rw [dif_neg hy]
  have hK_cont : Continuous (Function.uncurry K_yv) := by
    rw [hK_eq_sm]
    have hy0_ne : ∀ pt : ℝ × ℝ, (a : ℝ) * max (B_r / 2) pt.1 ≠ 0 := fun pt =>
      (mul_pos ha_pos (lt_of_lt_of_le (by positivity) (le_max_left _ _))).ne'
    have hden : Continuous (fun pt : ℝ × ℝ => (a : ℝ) * max (B_r / 2) pt.1) :=
      continuous_const.mul (continuous_const.max continuous_fst)
    have hz_c : Continuous (fun pt : ℝ × ℝ => (p.A / ((a : ℝ) * max (B_r / 2) pt.1)) * pt.2) :=
      (continuous_const.div hden hy0_ne).mul continuous_snd
    have hw_y : Continuous (fun pt : ℝ × ℝ => scsSubW ry (pt.1 / B_r)) :=
      (scsSubW_contDiff ry).continuous.comp (continuous_fst.div_const _)
    have hw_z : Continuous (fun pt : ℝ × ℝ => scsSubW rz (((p.A / ((a : ℝ) * max (B_r / 2) pt.1)) * pt.2) / C_r)) :=
      (scsSubW_contDiff rz).continuous.comp (hz_c.div_const _)
    have hcut : Continuous (fun pt : ℝ × ℝ => scsCutP p.P ((a : ℝ) * pt.1 * ((p.A / ((a : ℝ) * max (B_r / 2) pt.1)) * pt.2) / p.Z₀)) :=
      (scsCutP_contDiff p.P).continuous.comp (((continuous_const.mul continuous_fst).mul hz_c).div_const _)
    have hstep : Continuous (fun pt : ℝ × ℝ =>
        if p.isSum2 then scsDyadStep (2 * ((p.j * a : ℕ) : ℝ) * pt.1 * ((p.A / ((a : ℝ) * max (B_r / 2) pt.1)) * pt.2) / ((q' : ℝ) * Real.sqrt x)) else 1) := by
      cases p.isSum2
      · exact continuous_const
      · exact scsDyadStep_contDiff.continuous.comp (((continuous_const.mul continuous_fst).mul hz_c).div_const _)
    have hbox : Continuous (fun pt : ℝ × ℝ => scsBoxSubF x p ry rz a q' pt.1 ((p.A / ((a : ℝ) * max (B_r / 2) pt.1)) * pt.2)) := by
      unfold scsBoxSubF
      dsimp only [B_r, C_r] at hw_y hw_z hcut hstep ⊢
      have hrmul : ∀ {f g : ℝ × ℝ → ℝ}, Continuous f → Continuous g → Continuous (fun pt => f pt * g pt) :=
        fun hf hg => hf.mul hg
      exact Complex.continuous_ofReal.comp (hrmul (hrmul (hrmul hw_y hw_z) hcut) hstep)
    have hjac : Continuous (fun pt : ℝ × ℝ => ((p.A / ((a : ℝ) * max (B_r / 2) pt.1) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_const.div hden hy0_ne)
    have hexp : Continuous (fun pt : ℝ × ℝ => Complex.exp (-2 * ↑Real.pi * Complex.I *
        ((((((sk * (k : ℤ) : ℤ) : ℝ) / (q' : ℝ)) * pt.1 +
           (((sl * (l : ℤ) : ℤ) : ℝ) / (q' : ℝ)) * ((p.A / ((a : ℝ) * max (B_r / 2) pt.1)) * pt.2)) : ℝ) : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        ((continuous_const.mul continuous_fst).add (continuous_const.mul hz_c))))
    exact (hjac.mul hbox).mul hexp
  have hK_int : Integrable (Function.uncurry K_yv) (volume.prod volume) :=
    hK_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc.prod isCompact_Icc) fun pt hpt => by
        by_contra hnot; apply hpt; rw [Set.mem_prod, not_and_or] at hnot
        exact hK_supp pt.1 pt.2 hnot)
  have hy_sub : ∀ y : ℝ,
      (∫ z : ℝ, scsBoxSubF x p ry rz a q' y z *
        Complex.exp (-2 * ↑Real.pi * Complex.I *
          ((((((sk * (k : ℤ) : ℤ) : ℝ) / (q' : ℝ)) * y +
             (((sl * (l : ℤ) : ℤ) : ℝ) / (q' : ℝ)) * z) : ℝ) : ℂ))) =
      ∫ v' : ℝ, K_yv y v' := fun y => by
    by_cases hy : y ∈ Set.Icc ((3 / 4 : ℝ) * B_r) ((4 / 3 : ℝ) * B_r)
    · have hy_pos : 0 < y := by nlinarith [hy.1, hBr_pos]
      let κ : ℝ := p.A / ((a : ℝ) * y)
      have hκ_pos : 0 < κ := by positivity
      let g : ℝ → ℂ := fun z => scsBoxSubF x p ry rz a q' y z *
        Complex.exp (-2 * ↑Real.pi * Complex.I *
          ((((((sk * (k : ℤ) : ℤ) : ℝ) / (q' : ℝ)) * y +
             (((sl * (l : ℤ) : ℤ) : ℝ) / (q' : ℝ)) * z) : ℝ) : ℂ))
      have h1 : (∫ v' : ℝ, g (κ * v')) = κ⁻¹ • ∫ z : ℝ, g z := by
        simpa [abs_of_pos hκ_pos] using Measure.integral_comp_mul_left (g := g) κ
      calc (∫ z : ℝ, g z) = (κ : ℂ) * (κ⁻¹ • ∫ z : ℝ, g z) := by
            rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hκ_pos.ne',
              Complex.ofReal_one, one_mul]
        _ = (κ : ℂ) * ∫ v' : ℝ, g (κ * v') := by rw [← h1]
        _ = ∫ v' : ℝ, (κ : ℂ) * g (κ * v') := (integral_const_mul _ _).symm
        _ = ∫ v' : ℝ, K_yv y v' := by
            refine integral_congr_ae (Eventually.of_forall fun v' => ?_)
            dsimp only [K_yv, g, κ]; rw [dif_pos hy]; ring
    · have hy_not : y / B_r ∉ Set.Icc (3 / 4 : ℝ) (4 / 3) := fun hmem =>
        hy ⟨(le_div_iff₀ hBr_pos).mp hmem.1, (div_le_iff₀ hBr_pos).mp hmem.2⟩
      have h0 : (fun z : ℝ => scsBoxSubF x p ry rz a q' y z *
          Complex.exp (-2 * ↑Real.pi * Complex.I *
            ((((((sk * (k : ℤ) : ℤ) : ℝ) / (q' : ℝ)) * y +
               (((sl * (l : ℤ) : ℤ) : ℝ) / (q' : ℝ)) * z) : ℝ) : ℂ))) = fun _ => 0 := funext fun z => by
        unfold scsBoxSubF; rw [scsSubW_zero_of_not_mem ry hy_not, zero_mul, zero_mul, zero_mul, Complex.ofReal_zero, zero_mul]
      have h0' : (fun v' : ℝ => K_yv y v') = fun _ => 0 := funext fun v' => by
        dsimp only [K_yv]; rw [dif_neg hy]
      rw [h0, h0']
  simp_rw [hy_sub]
  rw [MeasureTheory.integral_integral_swap hK_int]
  -- Step 2: Restrict `v'` to `Ioc V_a V_b`, then scale `y = κ_t⁻¹ * t` inside `∫ t in (1/100)..100`!
  have hv_restrict : (∫ v' : ℝ, ∫ y : ℝ, K_yv y v') =
      ∫ v' in V_a..V_b, ∫ y : ℝ, K_yv y v' := by
    rw [intervalIntegral.integral_of_le hV_le, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (Eventually.of_forall fun v' => ?_)
    by_cases hv : v' ∈ Set.Ioc V_a V_b
    · rw [Set.indicator_of_mem hv]
    · rw [Set.indicator_of_notMem hv]
      by_cases hv_eq : v' = V_a
      · subst hv_eq
        have h0 : (fun y : ℝ => K_yv y V_a) = fun _ => 0 := funext fun y => by
          by_cases hy : y ∈ Set.Icc ((3 / 4 : ℝ) * B_r) ((4 / 3 : ℝ) * B_r)
          · have hy_pos : 0 < y := by nlinarith [hy.1, hBr_pos]
            have heq : (a : ℝ) / p.A * y * ((p.A / ((a : ℝ) * y)) * V_a) = V_a := by
              field_simp [hA_pos.ne', ha_pos.ne', hy_pos.ne']
            have hnot_z : (p.A / ((a : ℝ) * y)) * V_a / C_r ∉ Set.Icc (3 / 4 : ℝ) (4 / 3) := by
              intro hz
              have h1 : (1 / 2 : ℝ) * ((3 / 4 : ℝ) * B_r) * ((3 / 4 : ℝ) * C_r) ≤ V_a := by
                rw [← heq]
                exact mul_le_mul (mul_le_mul ha_dy.1 hy.1 (by positivity) (by positivity))
                  ((le_div_iff₀ hCr_pos).mp hz.1) (by positivity) (by positivity)
              dsimp only [V_a] at h1; linarith [hBCr_pos]
            dsimp only [K_yv]; rw [dif_pos hy]; unfold scsBoxSubF
            rw [scsSubW_zero_of_not_mem rz hnot_z, mul_zero, zero_mul, zero_mul, Complex.ofReal_zero, mul_zero, zero_mul]
          · dsimp only [K_yv]; rw [dif_neg hy]
        dsimp only; rw [h0, integral_zero]
      · have hv_ncc : v' ∉ Set.Icc V_a V_b := fun h => hv ⟨lt_of_le_of_ne h.1 (Ne.symm hv_eq), h.2⟩
        have h0 : (fun y : ℝ => K_yv y v') = fun _ => 0 := funext fun y => hK_supp y v' (Or.inr hv_ncc)
        dsimp only; rw [h0, integral_zero]
  rw [hv_restrict, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun v' hv' => ?_
  rw [Set.uIcc_of_le hV_le] at hv'
  have hv'_pos : 0 < v' := lt_of_lt_of_le hVa_pos hv'.1
  let κ_t : ℝ := Real.sqrt ((k : ℝ) * (a : ℝ) / ((l : ℝ) * p.A * v'))
  have hκt_pos : 0 < κ_t := Real.sqrt_pos.mpr (by positivity)
  have ht_sub : (∫ y : ℝ, K_yv y v') = (κ_t⁻¹ : ℝ) • ∫ t : ℝ, K_yv (κ_t⁻¹ * t) v' := by
    have h1 := Measure.integral_comp_mul_left (g := fun y => K_yv y v') κ_t⁻¹
    rw [abs_inv, abs_inv, inv_inv, abs_of_pos hκt_pos] at h1
    rw [h1, smul_smul, inv_mul_cancel₀ hκt_pos.ne', one_smul]
  have ht_supp : ∀ t ∉ Set.Ioc (1 / 100 : ℝ) 100, K_yv (κ_t⁻¹ * t) v' = 0 := fun t ht => by
    by_contra hnz
    apply ht
    have hy_mem : κ_t⁻¹ * t ∈ Set.Icc ((3 / 4 : ℝ) * B_r) ((4 / 3 : ℝ) * B_r) := by
      by_contra hnot; apply hnz; dsimp only [K_yv]; rw [dif_neg hnot]
    have hy_pos : 0 < κ_t⁻¹ * t := lt_of_lt_of_le (mul_pos (by norm_num) hBr_pos) hy_mem.1
    have ht_pos : 0 < t := (mul_pos_iff_of_pos_left (inv_pos.mpr hκt_pos)).mp hy_pos
    have hz_mem : (p.A / ((a : ℝ) * (κ_t⁻¹ * t))) * v' / C_r ∈ Set.Icc (3 / 4 : ℝ) (4 / 3) := by
      by_contra hnot; apply hnz; dsimp only [K_yv]; rw [dif_pos hy_mem]
      unfold scsBoxSubF; rw [scsSubW_zero_of_not_mem rz hnot, mul_zero, zero_mul, zero_mul, Complex.ofReal_zero, mul_zero, zero_mul]
    have ht_sq : t ^ 2 = ((k : ℝ) / K_r) * (κ_t⁻¹ * t / B_r) / (((l : ℝ) / L_r) * (((p.A / ((a : ℝ) * (κ_t⁻¹ * t))) * v') / C_r)) *
        (K_r * B_r / (L_r * C_r)) := by
      have hκ_sq : κ_t ^ 2 = (k : ℝ) * (a : ℝ) / ((l : ℝ) * p.A * v') := Real.sq_sqrt (by positivity)
      calc t ^ 2 = κ_t ^ 2 * (κ_t⁻¹ * t) ^ 2 := by field_simp [hκt_pos.ne']
        _ = ((k : ℝ) * (a : ℝ) / ((l : ℝ) * p.A * v')) * (κ_t⁻¹ * t) ^ 2 := by rw [hκ_sq]
        _ = _ := by
            field_simp [hKr_pos.ne', hLr_pos.ne', hBr_pos.ne', hCr_pos.ne', hA_pos.ne', ha_pos.ne',
              hl_pos.ne', hv'_pos.ne', hy_pos.ne']
    have hy_div_mem : κ_t⁻¹ * t / B_r ∈ Set.Icc (3 / 4 : ℝ) (4 / 3) :=
      ⟨(le_div_iff₀ hBr_pos).mpr hy_mem.1, (div_le_iff₀ hBr_pos).mpr hy_mem.2⟩
    have ht_lo : (1 / 100 : ℝ) < t := by
      have h1 : (81 / 256 : ℝ) * (1 / 6) ≤ t ^ 2 := by
        rw [ht_sq]
        have hnum : (9 / 16 : ℝ) ≤ ((k : ℝ) / K_r) * (κ_t⁻¹ * t / B_r) := by
          have hmul : (3 / 4 : ℝ) * (3 / 4) ≤ ((k : ℝ) / K_r) * (κ_t⁻¹ * t / B_r) :=
            mul_le_mul hk_dy.1 hy_div_mem.1 (by norm_num) (by positivity)
          linarith only [hmul]
        have hden : ((l : ℝ) / L_r) * (((p.A / ((a : ℝ) * (κ_t⁻¹ * t))) * v') / C_r) ≤ 16 / 9 := by
          have hmul : ((l : ℝ) / L_r) * (((p.A / ((a : ℝ) * (κ_t⁻¹ * t))) * v') / C_r) ≤ (4 / 3 : ℝ) * (4 / 3) :=
            mul_le_mul hl_dy.2 hz_mem.2 (by positivity) (by norm_num)
          linarith only [hmul]
        have hden_pos : 0 < ((l : ℝ) / L_r) * (((p.A / ((a : ℝ) * (κ_t⁻¹ * t))) * v') / C_r) :=
          mul_pos (lt_of_lt_of_le (by norm_num) hl_dy.1) (lt_of_lt_of_le (by norm_num) hz_mem.1)
        have hq : (81 / 256 : ℝ) ≤ ((k : ℝ) / K_r) * (κ_t⁻¹ * t / B_r) /
            (((l : ℝ) / L_r) * (((p.A / ((a : ℝ) * (κ_t⁻¹ * t))) * v') / C_r)) := by
          calc (81 / 256 : ℝ) = (9 / 16 : ℝ) / (16 / 9) := by norm_num
            _ ≤ ((k : ℝ) / K_r) * (κ_t⁻¹ * t / B_r) / (16 / 9) :=
              div_le_div_of_nonneg_right hnum (by norm_num)
            _ ≤ _ := div_le_div_of_nonneg_left (le_trans (by norm_num) hnum) hden_pos hden
        exact mul_le_mul hq hT0_lo (by norm_num)
          (div_nonneg (le_trans (by norm_num) hnum) hden_pos.le)
      have h2 : (1 / 100 : ℝ) ^ 2 < t ^ 2 := by
        exact lt_of_lt_of_le (by norm_num) h1
      exact lt_of_pow_lt_pow_left₀ 2 (by positivity) h2
    have ht_hi : t ≤ 100 := by
      have h1 : t ^ 2 ≤ (256 / 81 : ℝ) * 6 := by
        rw [ht_sq]
        have hnum : ((k : ℝ) / K_r) * (κ_t⁻¹ * t / B_r) ≤ 16 / 9 := by
          have : ((k : ℝ) / K_r) * (κ_t⁻¹ * t / B_r) ≤ (4 / 3 : ℝ) * (4 / 3) :=
            mul_le_mul hk_dy.2 hy_div_mem.2 (by positivity) (by norm_num)
          linarith
        have hden : (9 / 16 : ℝ) ≤ ((l : ℝ) / L_r) * (((p.A / ((a : ℝ) * (κ_t⁻¹ * t))) * v') / C_r) := by
          have : (3 / 4 : ℝ) * (3 / 4) ≤ ((l : ℝ) / L_r) * (((p.A / ((a : ℝ) * (κ_t⁻¹ * t))) * v') / C_r) :=
            mul_le_mul hl_dy.1 hz_mem.1 (by norm_num) (by positivity)
          linarith
        have hq : ((k : ℝ) / K_r) * (κ_t⁻¹ * t / B_r) /
            (((l : ℝ) / L_r) * (((p.A / ((a : ℝ) * (κ_t⁻¹ * t))) * v') / C_r)) ≤ 256 / 81 := by
          calc _ ≤ (16 / 9 : ℝ) / (9 / 16) := div_le_div₀ (by norm_num) hnum (by norm_num) hden
            _ = 256 / 81 := by norm_num
        exact mul_le_mul hq hT0_hi (by positivity) (by linarith)
      have h2 : t ^ 2 ≤ (100 : ℝ) ^ 2 := by
        exact le_trans h1 (by norm_num)
      exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) h2
    exact ⟨ht_lo, ht_hi⟩
  have h100_le : (1 / 100 : ℝ) ≤ 100 := by norm_num
  have ht_res : (∫ t : ℝ, K_yv (κ_t⁻¹ * t) v') = ∫ t in (1 / 100 : ℝ)..(100 : ℝ), K_yv (κ_t⁻¹ * t) v' := by
    rw [intervalIntegral.integral_of_le h100_le, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    by_cases ht : t ∈ Set.Ioc (1 / 100 : ℝ) 100
    · rw [Set.indicator_of_mem ht]
    · rw [Set.indicator_of_notMem ht]; exact ht_supp t ht
  rw [ht_sub, ht_res, Complex.real_smul, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [Set.uIcc_of_le h100_le] at ht
  have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
  let y := κ_t⁻¹ * t
  let z := (p.A / ((a : ℝ) * y)) * v'
  have hy_pos : 0 < y := by dsimp only [y]; positivity
  have hz_pos : 0 < z := by dsimp only [z]; positivity
  have hlog_y_eq : Real.log (y / B_r) =
      1 / 2 * Real.log (v' / (B_r * C_r)) - 1 / 2 * Real.log ((a : ℝ) / p.A) + Real.log (t / T₀) +
      1 / 2 * Real.log ((l : ℝ) / L_r) - 1 / 2 * Real.log ((k : ℝ) / K_r) := by
    have hpos_rhs : 0 < Real.sqrt (v' / (B_r * C_r)) * (Real.sqrt ((a : ℝ) / p.A))⁻¹ * (t / T₀) *
        Real.sqrt ((l : ℝ) / L_r) * (Real.sqrt ((k : ℝ) / K_r))⁻¹ := by positivity
    have hy_prod : y / B_r =
        Real.sqrt (v' / (B_r * C_r)) * (Real.sqrt ((a : ℝ) / p.A))⁻¹ * (t / T₀) *
        Real.sqrt ((l : ℝ) / L_r) * (Real.sqrt ((k : ℝ) / K_r))⁻¹ := by
      have hsq : (y / B_r) ^ 2 = (Real.sqrt (v' / (B_r * C_r)) * (Real.sqrt ((a : ℝ) / p.A))⁻¹ * (t / T₀) *
          Real.sqrt ((l : ℝ) / L_r) * (Real.sqrt ((k : ℝ) / K_r))⁻¹) ^ 2 := by
        have hκ_sq : κ_t ^ 2 = (k : ℝ) * (a : ℝ) / ((l : ℝ) * p.A * v') := Real.sq_sqrt (by positivity)
        have hT0_sq : T₀ ^ 2 = K_r * B_r / (L_r * C_r) := Real.sq_sqrt (by positivity)
        have haA_sq : (Real.sqrt ((a : ℝ) / p.A)) ^ 2 = (a : ℝ) / p.A := Real.sq_sqrt (by positivity)
        have hvBC_sq : (Real.sqrt (v' / (B_r * C_r))) ^ 2 = v' / (B_r * C_r) := Real.sq_sqrt (by positivity)
        have hkK_sq : (Real.sqrt ((k : ℝ) / K_r)) ^ 2 = (k : ℝ) / K_r := Real.sq_sqrt (by positivity)
        have hlL_sq : (Real.sqrt ((l : ℝ) / L_r)) ^ 2 = (l : ℝ) / L_r := Real.sq_sqrt (by positivity)
        simp only [div_pow, mul_pow, inv_pow]
        rw [hvBC_sq, haA_sq, hT0_sq, hlL_sq, hkK_sq]
        dsimp only [y]
        rw [mul_pow, inv_pow, hκ_sq]
        field_simp [hA_pos.ne', ha_pos.ne', hBr_pos.ne', hCr_pos.ne',
          hKr_pos.ne', hLr_pos.ne', hk_pos.ne', hl_pos.ne', hv'_pos.ne']
      exact (sq_eq_sq₀ (div_pos hy_pos hBr_pos).le hpos_rhs.le).mp hsq
    rw [hy_prod, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_inv, Real.log_inv,
      Real.log_sqrt (by positivity), Real.log_sqrt (by positivity),
      Real.log_sqrt (by positivity), Real.log_sqrt (by positivity)]
    ring
  have hlog_z_eq : Real.log (z / C_r) =
      1 / 2 * Real.log (v' / (B_r * C_r)) - 1 / 2 * Real.log ((a : ℝ) / p.A) - Real.log (t / T₀) +
      1 / 2 * Real.log ((k : ℝ) / K_r) - 1 / 2 * Real.log ((l : ℝ) / L_r) := by
    have hpos_rhs : 0 < Real.sqrt (v' / (B_r * C_r)) * (Real.sqrt ((a : ℝ) / p.A))⁻¹ * (t / T₀)⁻¹ *
        Real.sqrt ((k : ℝ) / K_r) * (Real.sqrt ((l : ℝ) / L_r))⁻¹ := by positivity
    have hz_prod : z / C_r =
        Real.sqrt (v' / (B_r * C_r)) * (Real.sqrt ((a : ℝ) / p.A))⁻¹ * (t / T₀)⁻¹ *
        Real.sqrt ((k : ℝ) / K_r) * (Real.sqrt ((l : ℝ) / L_r))⁻¹ := by
      have hsq : (z / C_r) ^ 2 = (Real.sqrt (v' / (B_r * C_r)) * (Real.sqrt ((a : ℝ) / p.A))⁻¹ * (t / T₀)⁻¹ *
          Real.sqrt ((k : ℝ) / K_r) * (Real.sqrt ((l : ℝ) / L_r))⁻¹) ^ 2 := by
        have hκ_sq : κ_t ^ 2 = (k : ℝ) * (a : ℝ) / ((l : ℝ) * p.A * v') := Real.sq_sqrt (by positivity)
        have hT0_sq : T₀ ^ 2 = K_r * B_r / (L_r * C_r) := Real.sq_sqrt (by positivity)
        have haA_sq : (Real.sqrt ((a : ℝ) / p.A)) ^ 2 = (a : ℝ) / p.A := Real.sq_sqrt (by positivity)
        have hvBC_sq : (Real.sqrt (v' / (B_r * C_r))) ^ 2 = v' / (B_r * C_r) := Real.sq_sqrt (by positivity)
        have hkK_sq : (Real.sqrt ((k : ℝ) / K_r)) ^ 2 = (k : ℝ) / K_r := Real.sq_sqrt (by positivity)
        have hlL_sq : (Real.sqrt ((l : ℝ) / L_r)) ^ 2 = (l : ℝ) / L_r := Real.sq_sqrt (by positivity)
        simp only [div_pow, mul_pow, inv_pow]
        rw [hvBC_sq, haA_sq, hT0_sq, hkK_sq, hlL_sq]
        dsimp only [z, y]
        simp only [div_pow, mul_pow, inv_pow]
        rw [hκ_sq]
        field_simp [hA_pos.ne', ha_pos.ne', hBr_pos.ne', hCr_pos.ne',
          hKr_pos.ne', hLr_pos.ne', hk_pos.ne', hl_pos.ne', hv'_pos.ne', ht_pos.ne']
      exact (sq_eq_sq₀ (div_pos hz_pos hCr_pos).le hpos_rhs.le).mp hsq
    rw [hz_prod, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_inv, Real.log_inv, Real.log_inv,
      Real.log_sqrt (by positivity), Real.log_sqrt (by positivity),
      Real.log_sqrt (by positivity), Real.log_sqrt (by positivity)]
    ring
  have hexp28 : (7680000 : ℝ) ≤ Real.exp 28 := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
    calc (7680000 : ℝ) ≤ 2 ^ 28 := by norm_num
      _ ≤ (Real.exp 1) ^ 28 := pow_le_pow_left₀ zero_le_two h2e 28
      _ = Real.exp 28 := by rw [← Real.exp_nat_mul]; norm_num
  have hexp_n28 : Real.exp (-28) ≤ 1 / 7680000 := by
    calc Real.exp (-28) = (Real.exp 28)⁻¹ := Real.exp_neg 28
      _ ≤ (7680000 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hexp28
      _ = 1 / 7680000 := (one_div (7680000 : ℝ)).symm
  have hlog_sq_Icc : ∀ r : ℝ, 0 < r → (1 / 7680000 : ℝ) ≤ r ^ 2 → r ^ 2 ≤ 7680000 →
      Real.log r ∈ Set.Icc (-14 : ℝ) 14 := fun r hr hlo hhi => by
    have h2log : Real.log (r ^ 2) = 2 * Real.log r := by rw [Real.log_pow]; norm_num
    have hlo' : -28 ≤ Real.log (r ^ 2) := (Real.le_log_iff_exp_le (sq_pos_of_pos hr)).mpr (hexp_n28.trans hlo)
    have hhi' : Real.log (r ^ 2) ≤ 28 := (Real.log_le_iff_le_exp (sq_pos_of_pos hr)).mpr (hhi.trans hexp28)
    rw [h2log] at hlo' hhi'
    exact ⟨by linarith only [hlo'], by linarith only [hhi']⟩
  have hv_rat_lo : (1 / 32 : ℝ) ≤ v' / (B_r * C_r) := (le_div_iff₀ hBCr_pos).mpr <| by
    calc (1 / 32 : ℝ) * (B_r * C_r) = B_r * C_r / 32 := by ring
      _ ≤ v' := hv'.1
  have hv_rat_hi : v' / (B_r * C_r) ≤ 32 := (div_le_iff₀ hBCr_pos).mpr <| by
    calc v' ≤ 32 * B_r * C_r := hv'.2
      _ = 32 * (B_r * C_r) := by ring
  have hAa_lo : (1 / 2 : ℝ) ≤ p.A / (a : ℝ) := (le_div_iff₀ ha_pos).mpr (by linarith only [(div_le_iff₀ hA_pos).mp ha_dy.2])
  have hAa_hi : p.A / (a : ℝ) ≤ 2 := (div_le_iff₀ ha_pos).mpr (by linarith only [(le_div_iff₀ hA_pos).mp ha_dy.1])
  have hl_k_lo : (9 / 16 : ℝ) ≤ ((l : ℝ) / L_r) / ((k : ℝ) / K_r) := by
    calc (9 / 16 : ℝ) = (3 / 4 : ℝ) / (4 / 3) := by norm_num
      _ ≤ ((l : ℝ) / L_r) / (4 / 3) := div_le_div_of_nonneg_right hl_dy.1 (by norm_num)
      _ ≤ _ := div_le_div_of_nonneg_left (le_trans (by norm_num) hl_dy.1) (by positivity) hk_dy.2
  have hl_k_hi : ((l : ℝ) / L_r) / ((k : ℝ) / K_r) ≤ 16 / 9 := by
    calc _ ≤ (4 / 3 : ℝ) / (3 / 4) := div_le_div₀ (by norm_num) hl_dy.2 (by norm_num) hk_dy.1
      _ = 16 / 9 := by norm_num
  have hlog_y_mem : Real.log (y / B_r) ∈ Set.Icc (-14 : ℝ) 14 := by
    have hsq : (y / B_r) ^ 2 = (v' / (B_r * C_r)) * (p.A / (a : ℝ)) * (t ^ 2 / T₀ ^ 2) *
        (((l : ℝ) / L_r) / ((k : ℝ) / K_r)) := by
      have hκ_sq : κ_t ^ 2 = (k : ℝ) * (a : ℝ) / ((l : ℝ) * p.A * v') := Real.sq_sqrt (by positivity)
      have hT0_sq : T₀ ^ 2 = K_r * B_r / (L_r * C_r) := Real.sq_sqrt (by positivity)
      rw [hT0_sq]
      dsimp only [y]
      simp only [div_pow, mul_pow, inv_pow]
      rw [hκ_sq]
      field_simp [hA_pos.ne', ha_pos.ne', hBr_pos.ne', hCr_pos.ne',
        hKr_pos.ne', hLr_pos.ne', hk_pos.ne', hl_pos.ne', hv'_pos.ne']
    have htT_lo : (1 / 60000 : ℝ) ≤ t ^ 2 / T₀ ^ 2 := by
      have h1 : (1 / 10000 : ℝ) ≤ t ^ 2 :=
        calc (1 / 10000 : ℝ) = (1 / 100 : ℝ) ^ 2 := by norm_num
          _ ≤ t ^ 2 := pow_le_pow_left₀ (by norm_num) ht.1 2
      have h2 : T₀ ^ 2 ≤ 6 := by rw [Real.sq_sqrt (by positivity)]; exact hT0_hi
      calc (1 / 60000 : ℝ) = (1 / 10000 : ℝ) / 6 := by norm_num
        _ ≤ t ^ 2 / 6 := div_le_div_of_nonneg_right h1 (by norm_num)
        _ ≤ _ := div_le_div_of_nonneg_left (le_trans (by norm_num) h1) (by positivity) h2
    have htT_hi : t ^ 2 / T₀ ^ 2 ≤ 60000 := by
      have h1 : t ^ 2 ≤ 10000 :=
        calc t ^ 2 ≤ (100 : ℝ) ^ 2 := pow_le_pow_left₀ ht_pos.le ht.2 2
          _ = 10000 := by norm_num
      have h2 : (1 / 6 : ℝ) ≤ T₀ ^ 2 := by rw [Real.sq_sqrt (by positivity)]; exact hT0_lo
      calc _ ≤ (10000 : ℝ) / (1 / 6) := div_le_div₀ (by norm_num) h1 (by norm_num) h2
        _ = 60000 := by norm_num
    refine hlog_sq_Icc (y / B_r) (div_pos hy_pos hBr_pos) ?_ ?_ <;> rw [hsq]
    · exact le_trans (by norm_num) (mul_le_mul (mul_le_mul (mul_le_mul hv_rat_lo hAa_lo (by norm_num) (by positivity))
        htT_lo (by norm_num) (by positivity)) hl_k_lo (by norm_num) (by positivity))
    · exact le_trans (mul_le_mul (mul_le_mul (mul_le_mul hv_rat_hi hAa_hi (by positivity) (by positivity))
        htT_hi (by positivity) (by positivity)) hl_k_hi (by positivity) (by positivity)) (by norm_num)
  have hlog_z_mem : Real.log (z / C_r) ∈ Set.Icc (-14 : ℝ) 14 := by
    have hsq : (z / C_r) ^ 2 = (v' / (B_r * C_r)) * (p.A / (a : ℝ)) * (T₀ ^ 2 / t ^ 2) *
        (((k : ℝ) / K_r) / ((l : ℝ) / L_r)) := by
      have hκ_sq : κ_t ^ 2 = (k : ℝ) * (a : ℝ) / ((l : ℝ) * p.A * v') := Real.sq_sqrt (by positivity)
      have hT0_sq : T₀ ^ 2 = K_r * B_r / (L_r * C_r) := Real.sq_sqrt (by positivity)
      rw [hT0_sq]
      dsimp only [z, y]
      simp only [div_pow, mul_pow, inv_pow]
      rw [hκ_sq]
      field_simp [hA_pos.ne', ha_pos.ne', hBr_pos.ne', hCr_pos.ne',
        hKr_pos.ne', hLr_pos.ne', hk_pos.ne', hl_pos.ne', hv'_pos.ne', ht_pos.ne']
    have hTt_lo : (1 / 60000 : ℝ) ≤ T₀ ^ 2 / t ^ 2 := by
      have h1 : (1 / 6 : ℝ) ≤ T₀ ^ 2 := by rw [Real.sq_sqrt (by positivity)]; exact hT0_lo
      have h2 : t ^ 2 ≤ 10000 :=
        calc t ^ 2 ≤ (100 : ℝ) ^ 2 := pow_le_pow_left₀ ht_pos.le ht.2 2
          _ = 10000 := by norm_num
      calc (1 / 60000 : ℝ) = (1 / 6 : ℝ) / 10000 := by norm_num
        _ ≤ T₀ ^ 2 / 10000 := div_le_div_of_nonneg_right h1 (by norm_num)
        _ ≤ _ := div_le_div_of_nonneg_left (le_trans (by norm_num) h1) (sq_pos_of_pos ht_pos) h2
    have hTt_hi : T₀ ^ 2 / t ^ 2 ≤ 60000 := by
      have h1 : T₀ ^ 2 ≤ 6 := by rw [Real.sq_sqrt (by positivity)]; exact hT0_hi
      have h2 : (1 / 10000 : ℝ) ≤ t ^ 2 :=
        calc (1 / 10000 : ℝ) = (1 / 100 : ℝ) ^ 2 := by norm_num
          _ ≤ t ^ 2 := pow_le_pow_left₀ (by norm_num) ht.1 2
      calc _ ≤ (6 : ℝ) / (1 / 10000) := div_le_div₀ (by norm_num) h1 (by norm_num) h2
        _ = 60000 := by norm_num
    have hk_l_lo : (9 / 16 : ℝ) ≤ ((k : ℝ) / K_r) / ((l : ℝ) / L_r) := by
      calc (9 / 16 : ℝ) = (3 / 4 : ℝ) / (4 / 3) := by norm_num
        _ ≤ ((k : ℝ) / K_r) / (4 / 3) := div_le_div_of_nonneg_right hk_dy.1 (by norm_num)
        _ ≤ _ := div_le_div_of_nonneg_left (le_trans (by norm_num) hk_dy.1) (by positivity) hl_dy.2
    have hk_l_hi : ((k : ℝ) / K_r) / ((l : ℝ) / L_r) ≤ 16 / 9 := by
      calc _ ≤ (4 / 3 : ℝ) / (3 / 4) := div_le_div₀ (by norm_num) hk_dy.2 (by norm_num) hl_dy.1
        _ = 16 / 9 := by norm_num
    refine hlog_sq_Icc (z / C_r) (div_pos hz_pos hCr_pos) ?_ ?_ <;> rw [hsq]
    · exact le_trans (by norm_num) (mul_le_mul (mul_le_mul (mul_le_mul hv_rat_lo hAa_lo (by norm_num) (by positivity))
        hTt_lo (by norm_num) (by positivity)) hk_l_lo (by norm_num) (by positivity))
    · exact le_trans (mul_le_mul (mul_le_mul (mul_le_mul hv_rat_hi hAa_hi (by positivity) (by positivity))
        hTt_hi (by positivity) (by positivity)) hk_l_hi (by positivity) (by positivity)) (by norm_num)
  have hWy_four : ((scsSubW ry (y / B_r) : ℝ) : ℂ) =
      ∫ η_y : ℝ, 𝓕 f_ry η_y * Complex.exp (2 * ↑Real.pi * Complex.I * (η_y : ℂ) *
        ((1 / 2 * Real.log (v' / (B_r * C_r)) - 1 / 2 * Real.log ((a : ℝ) / p.A) + Real.log (t / T₀) +
          1 / 2 * Real.log ((l : ℝ) / L_r) - 1 / 2 * Real.log ((k : ℝ) / K_r) : ℝ) : ℂ)) := by
    have h0 : scsSubW ry (y / B_r) = scsSubW ry (Real.exp (Real.log (y / B_r))) := by
      rw [Real.exp_log (div_pos hy_pos hBr_pos)]
    rw [h0, hsub14_inv ry _ hlog_y_mem, hlog_y_eq]
    refine integral_congr_ae (Eventually.of_forall fun η_y => by dsimp only [f_ry]; ring)
  have hWz_four : ((scsSubW rz (z / C_r) : ℝ) : ℂ) =
      ∫ η_z : ℝ, 𝓕 f_rz η_z * Complex.exp (2 * ↑Real.pi * Complex.I * (η_z : ℂ) *
        ((1 / 2 * Real.log (v' / (B_r * C_r)) - 1 / 2 * Real.log ((a : ℝ) / p.A) - Real.log (t / T₀) +
          1 / 2 * Real.log ((k : ℝ) / K_r) - 1 / 2 * Real.log ((l : ℝ) / L_r) : ℝ) : ℂ)) := by
    have h0 : scsSubW rz (z / C_r) = scsSubW rz (Real.exp (Real.log (z / C_r))) := by
      rw [Real.exp_log (div_pos hz_pos hCr_pos)]
    rw [h0, hsub14_inv rz _ hlog_z_mem, hlog_z_eq]
    refine integral_congr_ae (Eventually.of_forall fun η_z => by dsimp only [f_rz]; ring)
  by_cases hy : y ∈ Set.Icc ((3 / 4 : ℝ) * B_r) ((4 / 3 : ℝ) * B_r)
  · by_cases hz : z / C_r ∈ Set.Icc (3 / 4 : ℝ) (4 / 3)
    · have hy_div_mem : y / B_r ∈ Set.Icc (3 / 4 : ℝ) (4 / 3) :=
        ⟨(le_div_iff₀ hBr_pos).mpr hy.1, (div_le_iff₀ hBr_pos).mpr hy.2⟩
      have hv_in : v' ∈ Set.Icc (B_r * C_r / 16) (16 * B_r * C_r) := by
        have heq : (a : ℝ) / p.A * y * z = v' := by
          dsimp only [z]; field_simp [hA_pos.ne', ha_pos.ne', hy_pos.ne']
        have hv_lo : B_r * C_r / 16 ≤ v' := by
          have h1 : (1 / 2 : ℝ) * ((3 / 4 : ℝ) * B_r) * ((3 / 4 : ℝ) * C_r) ≤ v' := by
            rw [← heq]
            exact mul_le_mul (mul_le_mul ha_dy.1 hy.1 (by positivity) (by positivity))
              ((le_div_iff₀ hCr_pos).mp hz.1) (by positivity) (by positivity)
          linarith only [h1, hBCr_pos]
        have hv_hi : v' ≤ 16 * B_r * C_r := by
          have h1 : v' ≤ (2 : ℝ) * ((4 / 3 : ℝ) * B_r) * ((4 / 3 : ℝ) * C_r) := by
            rw [← heq]
            exact mul_le_mul (mul_le_mul ha_dy.2 hy.2 (by positivity) (by positivity))
              ((div_le_iff₀ hCr_pos).mp hz.2) (by positivity) (by positivity)
          linarith only [h1, hBCr_pos]
        exact ⟨hv_lo, hv_hi⟩
      have hbump_v : scsBumpPos (B_r * C_r / 16) (16 * B_r * C_r) v' = 1 :=
        scsBumpPos_eq_one (by positivity) (by positivity) hv_in.1 hv_in.2
      have ht_sq : t ^ 2 = ((k : ℝ) / K_r) * (y / B_r) / (((l : ℝ) / L_r) * (z / C_r)) *
          (K_r * B_r / (L_r * C_r)) := by
        have hκ_sq : κ_t ^ 2 = (k : ℝ) * (a : ℝ) / ((l : ℝ) * p.A * v') := Real.sq_sqrt (by positivity)
        calc t ^ 2 = κ_t ^ 2 * y ^ 2 := by dsimp only [y]; field_simp [hκt_pos.ne']
          _ = ((k : ℝ) * (a : ℝ) / ((l : ℝ) * p.A * v')) * y ^ 2 := by rw [hκ_sq]
          _ = _ := by
              dsimp only [z]
              field_simp [hKr_pos.ne', hLr_pos.ne', hBr_pos.ne', hCr_pos.ne', hA_pos.ne', ha_pos.ne',
                hl_pos.ne', hv'_pos.ne', hy_pos.ne']
      have ht_in : t ∈ Set.Icc (T₀ / 8) (8 * T₀) := by
        have hlo : (T₀ / 8) ^ 2 ≤ t ^ 2 := by
          rw [ht_sq, show (T₀ / 8) ^ 2 = T₀ ^ 2 / 64 by ring, Real.sq_sqrt (by positivity)]
          have hnum : (9 / 16 : ℝ) ≤ ((k : ℝ) / K_r) * (y / B_r) := by
            have : (3 / 4 : ℝ) * (3 / 4) ≤ ((k : ℝ) / K_r) * (y / B_r) :=
              mul_le_mul hk_dy.1 hy_div_mem.1 (by norm_num) (by positivity)
            linarith
          have hden : ((l : ℝ) / L_r) * (z / C_r) ≤ 16 / 9 := by
            have : ((l : ℝ) / L_r) * (z / C_r) ≤ (4 / 3 : ℝ) * (4 / 3) :=
              mul_le_mul hl_dy.2 hz.2 (by positivity) (by norm_num)
            linarith
          have hden_pos : 0 < ((l : ℝ) / L_r) * (z / C_r) :=
            mul_pos (lt_of_lt_of_le (by norm_num) hl_dy.1) (lt_of_lt_of_le (by norm_num) hz.1)
          have hq : (1 / 64 : ℝ) ≤ ((k : ℝ) / K_r) * (y / B_r) / (((l : ℝ) / L_r) * (z / C_r)) := by
            calc (1 / 64 : ℝ) ≤ (9 / 16 : ℝ) / (16 / 9) := by norm_num
              _ ≤ ((k : ℝ) / K_r) * (y / B_r) / (16 / 9) :=
                div_le_div_of_nonneg_right hnum (by norm_num)
              _ ≤ _ := div_le_div_of_nonneg_left (le_trans (by norm_num) hnum) hden_pos hden
          calc (K_r * B_r / (L_r * C_r)) / 64 = (1 / 64 : ℝ) * (K_r * B_r / (L_r * C_r)) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right hq (div_nonneg (mul_nonneg hKr_pos.le hBr_pos.le) (mul_nonneg hLr_pos.le hCr_pos.le))
        have hhi : t ^ 2 ≤ (8 * T₀) ^ 2 := by
          rw [ht_sq, show (8 * T₀) ^ 2 = 64 * T₀ ^ 2 by ring, Real.sq_sqrt (by positivity)]
          have hnum : ((k : ℝ) / K_r) * (y / B_r) ≤ 16 / 9 := by
            have : ((k : ℝ) / K_r) * (y / B_r) ≤ (4 / 3 : ℝ) * (4 / 3) :=
              mul_le_mul hk_dy.2 hy_div_mem.2 (by positivity) (by norm_num)
            linarith
          have hden : (9 / 16 : ℝ) ≤ ((l : ℝ) / L_r) * (z / C_r) := by
            have : (3 / 4 : ℝ) * (3 / 4) ≤ ((l : ℝ) / L_r) * (z / C_r) :=
              mul_le_mul hl_dy.1 hz.1 (by norm_num) (by positivity)
            linarith
          have hq : ((k : ℝ) / K_r) * (y / B_r) / (((l : ℝ) / L_r) * (z / C_r)) ≤ 64 := by
            have : (16 / 9 : ℝ) / (9 / 16) ≤ 64 := by norm_num
            exact (div_le_div₀ (by norm_num) hnum (by norm_num) hden).trans this
          calc _ ≤ 64 * (K_r * B_r / (L_r * C_r)) := mul_le_mul_of_nonneg_right hq (by positivity)
            _ = _ := by ring
        exact ⟨le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) hlo,
          le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) hhi⟩
      have hbump_t : scsBumpPos (T₀ / 8) (8 * T₀) t = 1 :=
        scsBumpPos_eq_one (by positivity) (by positivity) ht_in.1 ht_in.2
      have hjac_eq : (κ_t⁻¹ : ℝ) * (p.A / ((a : ℝ) * y)) = (p.A / (a : ℝ)) * t⁻¹ := by
        dsimp only [y]
        have h1 : κ_t⁻¹ * (κ_t⁻¹ * t)⁻¹ = t⁻¹ := by field_simp [hκt_pos.ne', ht_pos.ne']
        calc κ_t⁻¹ * (p.A / ((a : ℝ) * (κ_t⁻¹ * t))) = (p.A / (a : ℝ)) * (κ_t⁻¹ * (κ_t⁻¹ * t)⁻¹) := by ring
          _ = (p.A / (a : ℝ)) * t⁻¹ := by rw [h1]
      have hexp_u : Real.exp u_geom =
          Real.sqrt ((k : ℝ) / K_r) * Real.sqrt ((l : ℝ) / L_r) * Real.sqrt (p.A / (a : ℝ)) / ((q' : ℝ) / p.Q₀) := by
        dsimp only [u_geom]
        rw [sub_eq_add_neg, add_assoc, add_assoc, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_neg,
          show Real.exp ((1 / 2 : ℝ) * Real.log ((k : ℝ) / K_r)) = Real.sqrt ((k : ℝ) / K_r) by
            rw [mul_comm (1 / 2 : ℝ), ← Real.rpow_def_of_pos (by positivity), ← Real.sqrt_eq_rpow],
          show Real.exp ((1 / 2 : ℝ) * Real.log ((l : ℝ) / L_r)) = Real.sqrt ((l : ℝ) / L_r) by
            rw [mul_comm (1 / 2 : ℝ), ← Real.rpow_def_of_pos (by positivity), ← Real.sqrt_eq_rpow],
          show Real.exp ((1 / 2 : ℝ) * Real.log (p.A / (a : ℝ))) = Real.sqrt (p.A / (a : ℝ)) by
            rw [mul_comm (1 / 2 : ℝ), ← Real.rpow_def_of_pos (by positivity), ← Real.sqrt_eq_rpow],
          Real.exp_log (by positivity)]
        ring
      have hkl_prod : c_lam * Real.sqrt v' * Real.exp u_geom =
          2 * Real.pi * Real.sqrt ((k : ℝ) * (l : ℝ) * (p.A / (a : ℝ)) * v') / (q' : ℝ) := by
        rw [hexp_u]
        dsimp only [c_lam]
        have hsq : Real.sqrt (K_r * L_r) * Real.sqrt v' *
            (Real.sqrt ((k : ℝ) / K_r) * Real.sqrt ((l : ℝ) / L_r) * Real.sqrt (p.A / (a : ℝ))) =
            Real.sqrt ((k : ℝ) * (l : ℝ) * (p.A / (a : ℝ)) * v') := by
          rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity),
            ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
          congr 1; field_simp [hKr_pos.ne', hLr_pos.ne', ha_pos.ne']
        calc (2 * Real.pi * Real.sqrt (K_r * L_r) / p.Q₀) * Real.sqrt v' *
              (Real.sqrt ((k : ℝ) / K_r) * Real.sqrt ((l : ℝ) / L_r) * Real.sqrt (p.A / (a : ℝ)) / ((q' : ℝ) / p.Q₀))
            = 2 * Real.pi * (Real.sqrt (K_r * L_r) * Real.sqrt v' *
                (Real.sqrt ((k : ℝ) / K_r) * Real.sqrt ((l : ℝ) / L_r) * Real.sqrt (p.A / (a : ℝ)))) / (q' : ℝ) := by
              field_simp [hQ₀_pos.ne', hq'_pos.ne']
          _ = _ := by rw [hsq]
      have hky_eq : (k : ℝ) * y = Real.sqrt ((k : ℝ) * (l : ℝ) * (p.A / (a : ℝ)) * v') * t := by
        have hsq : (Real.sqrt ((k : ℝ) * (l : ℝ) * (p.A / (a : ℝ)) * v') * t) ^ 2 = ((k : ℝ) * y) ^ 2 := by
          have hκ_sq : κ_t ^ 2 = (k : ℝ) * (a : ℝ) / ((l : ℝ) * p.A * v') := Real.sq_sqrt (by positivity)
          dsimp only [y]; rw [mul_pow, Real.sq_sqrt (by positivity)]
          calc (k : ℝ) * (l : ℝ) * (p.A / (a : ℝ)) * v' * t ^ 2
              = (k : ℝ) ^ 2 * ((l : ℝ) * p.A * v' / ((k : ℝ) * (a : ℝ))) * t ^ 2 := by
                field_simp [hk_pos.ne', hl_pos.ne', ha_pos.ne']
            _ = (k : ℝ) ^ 2 * (κ_t⁻¹) ^ 2 * t ^ 2 := by rw [inv_pow, hκ_sq]; field_simp [hk_pos.ne', ha_pos.ne']
            _ = ((k : ℝ) * (κ_t⁻¹ * t)) ^ 2 := by ring
        exact ((pow_left_inj₀ (by positivity) (by positivity) (by norm_num : 2 ≠ 0)).mp hsq).symm
      have hlz_eq : (l : ℝ) * z = Real.sqrt ((k : ℝ) * (l : ℝ) * (p.A / (a : ℝ)) * v') / t := by
        have hsq : (Real.sqrt ((k : ℝ) * (l : ℝ) * (p.A / (a : ℝ)) * v') / t) ^ 2 = ((l : ℝ) * z) ^ 2 := by
          have hκ_sq : κ_t ^ 2 = (k : ℝ) * (a : ℝ) / ((l : ℝ) * p.A * v') := Real.sq_sqrt (by positivity)
          dsimp only [z, y, B_r, C_r]; rw [div_pow, Real.sq_sqrt (by positivity)]
          calc (k : ℝ) * (l : ℝ) * (p.A / (a : ℝ)) * v' / t ^ 2
              = ((l : ℝ) * (p.A / (a : ℝ)) * v') ^ 2 * ((k : ℝ) * (a : ℝ) / ((l : ℝ) * p.A * v')) / t ^ 2 := by
                field_simp [hl_pos.ne', ha_pos.ne', hv'_pos.ne', ht_pos.ne']
            _ = ((l : ℝ) * (p.A / (a : ℝ)) * v') ^ 2 * κ_t ^ 2 / t ^ 2 := by rw [hκ_sq]
            _ = ((l : ℝ) * (p.A / ((a : ℝ) * (κ_t⁻¹ * t)) * v')) ^ 2 := by
                field_simp [hκt_pos.ne', ht_pos.ne', ha_pos.ne']
        exact ((pow_left_inj₀ (by positivity) (by positivity) (by norm_num : 2 ≠ 0)).mp hsq).symm
      have hphase_eq : Complex.exp (-2 * ↑Real.pi * Complex.I *
            ((((((sk * (k : ℤ) : ℤ) : ℝ) / (q' : ℝ)) * y +
               (((sl * (l : ℤ) : ℤ) : ℝ) / (q' : ℝ)) * z) : ℝ) : ℂ)) =
          Complex.exp (Complex.I * ((sgn * 2 * (c_lam * Real.sqrt v') * Real.exp u_geom : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((sgn * (c_lam * Real.sqrt v' * Real.exp u_geom) * (t - 1) ^ 2 / t : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        have halg_t : (t : ℝ) + t⁻¹ = 2 + (t - 1) ^ 2 / t := by field_simp [ht_pos.ne']; ring
        have hre : -2 * Real.pi * (((((sk * (k : ℤ) : ℤ) : ℝ) / (q' : ℝ)) * y +
            (((sl * (l : ℤ) : ℤ) : ℝ) / (q' : ℝ)) * z)) =
            sgn * 2 * (c_lam * Real.sqrt v') * Real.exp u_geom +
            sgn * (c_lam * Real.sqrt v' * Real.exp u_geom) * (t - 1) ^ 2 / t := by
          have hsgn_eq : -(sk : ℝ) = sgn := rfl
          calc -2 * Real.pi * (((((sk * (k : ℤ) : ℤ) : ℝ) / (q' : ℝ)) * y +
                (((sl * (l : ℤ) : ℤ) : ℝ) / (q' : ℝ)) * z))
              = -(sk : ℝ) * (2 * Real.pi * (((k : ℝ) * y + (l : ℝ) * z) / (q' : ℝ))) := by
                rw [hsl_eq_sk]; push_cast; ring
            _ = sgn * (2 * Real.pi * (Real.sqrt ((k : ℝ) * (l : ℝ) * (p.A / (a : ℝ)) * v') * (t + t⁻¹) / (q' : ℝ))) := by
                rw [hky_eq, hlz_eq, hsgn_eq]; ring
            _ = sgn * (2 * Real.pi * Real.sqrt ((k : ℝ) * (l : ℝ) * (p.A / (a : ℝ)) * v') / (q' : ℝ)) * (2 + (t - 1) ^ 2 / t) := by
                rw [halg_t]; ring
            _ = sgn * (c_lam * Real.sqrt v' * Real.exp u_geom) * (2 + (t - 1) ^ 2 / t) := by rw [← hkl_prod]
            _ = _ := by ring
        calc -2 * ↑Real.pi * Complex.I *
              ((((((sk * (k : ℤ) : ℤ) : ℝ) / (q' : ℝ)) * y +
                 (((sl * (l : ℤ) : ℤ) : ℝ) / (q' : ℝ)) * z) : ℝ) : ℂ)
            = Complex.I * ((-2 * Real.pi * (((((sk * (k : ℤ) : ℤ) : ℝ) / (q' : ℝ)) * y +
                (((sl * (l : ℤ) : ℤ) : ℝ) / (q' : ℝ)) * z) : ℝ) : ℝ) : ℂ) := by push_cast; ring
          _ = Complex.I * ((sgn * 2 * (c_lam * Real.sqrt v') * Real.exp u_geom +
                sgn * (c_lam * Real.sqrt v' * Real.exp u_geom) * (t - 1) ^ 2 / t : ℝ) : ℂ) := by rw [hre]
          _ = _ := by push_cast; ring
      have hD_four : ((if p.isSum2 then scsDyadStep (2 * ((p.j * a : ℕ) : ℝ) * y * z / ((q' : ℝ) * Real.sqrt x)) else 1 : ℝ) : ℂ) =
          ∫ ξ_D : ℝ, 𝓕 f_D ξ_D * Complex.exp (2 * ↑Real.pi * Complex.I * (ξ_D : ℂ) *
            ((Real.log (v' / (B_r * C_r)) - Real.log ((q' : ℝ) / p.Q₀) : ℝ) : ℂ)) := by
        have hlog_D_mem : Real.log (v' / (B_r * C_r)) - Real.log ((q' : ℝ) / p.Q₀) ∈ Set.Icc (-14 : ℝ) 14 := by
          have hv_mem : |Real.log (v' / (B_r * C_r))| ≤ 5 := by
            have hlo : Real.exp (-5) ≤ v' / (B_r * C_r) := by
              have hexp5 : Real.exp (-5) ≤ 1 / 32 := by
                have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
                have h32 : (32 : ℝ) ≤ Real.exp 5 := by
                  calc (32 : ℝ) = 2 ^ 5 := by norm_num
                    _ ≤ (Real.exp 1) ^ 5 := pow_le_pow_left₀ zero_le_two h2e 5
                    _ = Real.exp 5 := by rw [← Real.exp_nat_mul]; norm_num
                calc Real.exp (-5) = (Real.exp 5)⁻¹ := Real.exp_neg 5
                  _ ≤ (32 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h32
                  _ = 1 / 32 := (one_div (32 : ℝ)).symm
              exact hexp5.trans hv_rat_lo
            have hhi : v' / (B_r * C_r) ≤ Real.exp 5 := by
              have h32 : (32 : ℝ) ≤ Real.exp 5 := by
                have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
                calc (32 : ℝ) = 2 ^ 5 := by norm_num
                  _ ≤ (Real.exp 1) ^ 5 := pow_le_pow_left₀ zero_le_two h2e 5
                  _ = Real.exp 5 := by rw [← Real.exp_nat_mul]; norm_num
              exact hv_rat_hi.trans h32
            exact abs_le.mpr ⟨(Real.le_log_iff_exp_le (div_pos hv'_pos hBCr_pos)).mpr hlo,
              (Real.log_le_iff_le_exp (div_pos hv'_pos hBCr_pos)).mpr hhi⟩
          have hq_mem : |Real.log ((q' : ℝ) / p.Q₀)| ≤ 9 := abs_le.mpr
            ⟨(Real.le_log_iff_exp_le (div_pos hq'_pos hQ₀_pos)).mpr hq_lo,
             (Real.log_le_iff_le_exp (div_pos hq'_pos hQ₀_pos)).mpr hq_hi⟩
          have hv_b := abs_le.mp hv_mem
          have hq_b := abs_le.mp hq_mem
          exact ⟨by linarith only [hv_b.1, hq_b.2], by linarith only [hv_b.2, hq_b.1]⟩
        by_cases hsum : p.isSum2
        · simp only [hsum, ↓reduceIte, f_D]
          have hstep_eq : 2 * ((p.j * a : ℕ) : ℝ) * y * z / ((q' : ℝ) * Real.sqrt x) =
              Real.exp (t_D + (Real.log (v' / (B_r * C_r)) - Real.log ((q' : ℝ) / p.Q₀))) := by
            have hyz_v : (a : ℝ) * y * z = p.A * v' := by
              dsimp only [z]; field_simp [ha_pos.ne', hy_pos.ne']
            dsimp only [t_D]
            rw [Real.exp_add, Real.exp_sub, Real.exp_log (by positivity),
              Real.exp_log (div_pos hv'_pos hBCr_pos), Real.exp_log (div_pos hq'_pos hQ₀_pos)]
            push_cast
            calc 2 * ((p.j : ℝ) * (a : ℝ)) * y * z / ((q' : ℝ) * Real.sqrt x)
                = 2 * (p.j : ℝ) * ((a : ℝ) * y * z) / ((q' : ℝ) * Real.sqrt x) := by ring
              _ = 2 * (p.j : ℝ) * (p.A * v') / ((q' : ℝ) * Real.sqrt x) := by rw [hyz_v]
              _ = _ := by field_simp [hQ₀_pos.ne', hBCr_pos.ne', hq'_pos.ne', hx_pos.ne']
          have hexp_eq : scsDyadStep (Real.exp (t_D + (Real.log (v' / (B_r * C_r)) - Real.log ((q' : ℝ) / p.Q₀)))) =
              scsExpStep (t_D + (Real.log (v' / (B_r * C_r)) - Real.log ((q' : ℝ) / p.Q₀))) := by
            unfold scsExpStep; simp [scsDyadStep]
          rw [hstep_eq, hexp_eq, hstep14_inv t_D _ hlog_D_mem]
          refine integral_congr_ae (Eventually.of_forall fun ξ_D => by ring)
        · simp only [hsum, Bool.false_eq_true, ↓reduceIte, f_D, Complex.ofReal_one]
          have h0_eq : (1 : ℂ) = scsBumpLog14Osc 0 (Real.log (v' / (B_r * C_r)) - Real.log ((q' : ℝ) / p.Q₀)) := by
            dsimp only [scsBumpLog14Osc]
            simp only [scsBumpLog_eq_one hlog_D_mem.1 hlog_D_mem.2, mul_zero, zero_mul,
              Complex.ofReal_zero, Complex.exp_zero, Complex.ofReal_one, mul_one]
          rw [h0_eq, hosc_inv 0 _]
          refine integral_congr_ae (Eventually.of_forall fun ξ_D => by ring)
      have h_lhs : ((κ_t⁻¹ : ℝ) : ℂ) * K_yv (κ_t⁻¹ * t) v' =
          (((κ_t⁻¹ * (p.A / ((a : ℝ) * y)) : ℝ) : ℂ) *
            ((scsBumpPos (B_r * C_r / 16) (16 * B_r * C_r) v' * scsCutP p.P (p.A * v' / p.Z₀) : ℝ) : ℂ) *
            ((scsBumpPos (T₀ / 8) (8 * T₀) t : ℝ) : ℂ)) *
          ((scsSubW ry (y / B_r) : ℂ) * (scsSubW rz (z / C_r) : ℂ) *
            ((if p.isSum2 then scsDyadStep (2 * ((p.j * a : ℕ) : ℝ) * y * z / ((q' : ℝ) * Real.sqrt x)) else 1 : ℝ) : ℂ)) *
          Complex.exp (-2 * ↑Real.pi * Complex.I *
            ((((((sk * (k : ℤ) : ℤ) : ℝ) / (q' : ℝ)) * y +
               (((sl * (l : ℤ) : ℤ) : ℝ) / (q' : ℝ)) * z) : ℝ) : ℂ)) := by
        dsimp only [K_yv, scsBoxSubF]
        rw [dif_pos hy, hbump_v, hbump_t]
        have hayz : (a : ℝ) * (κ_t⁻¹ * t) * (p.A / ((a : ℝ) * (κ_t⁻¹ * t)) * v') / p.Z₀ = p.A * v' / p.Z₀ := by
          field_simp [ha_pos.ne', hκt_pos.ne', ht_pos.ne']
        dsimp only [z, y, B_r, C_r]
        rw [hayz]
        simp only [Complex.ofReal_mul, Complex.ofReal_one]
        ring
      rw [h_lhs, hjac_eq, hphase_eq, hWy_four, hWz_four, hD_four]
      simp only [Complex.ofReal_mul]
      ring
    · have hnot_sub : scsSubW rz (z / C_r) = 0 := scsSubW_zero_of_not_mem rz hz
      have h0_l : K_yv (κ_t⁻¹ * t) v' = 0 := by
        dsimp only [K_yv]; rw [dif_pos hy]; unfold scsBoxSubF
        dsimp only [z, y, B_r, C_r] at hnot_sub ⊢
        rw [hnot_sub, mul_zero, zero_mul, zero_mul, Complex.ofReal_zero, mul_zero, zero_mul]
      simp only [h0_l, mul_zero, ← hWz_four, hnot_sub, Complex.ofReal_zero, zero_mul]
  · have hy_not : y / B_r ∉ Set.Icc (3 / 4 : ℝ) (4 / 3) := fun hmem =>
      hy ⟨(le_div_iff₀ hBr_pos).mp hmem.1, (div_le_iff₀ hBr_pos).mp hmem.2⟩
    have hnot_sub : scsSubW ry (y / B_r) = 0 := scsSubW_zero_of_not_mem ry hy_not
    have h0_l : K_yv (κ_t⁻¹ * t) v' = 0 := by dsimp only [K_yv]; rw [dif_neg hy]
    simp only [h0_l, mul_zero, ← hWy_four, hnot_sub, Complex.ofReal_zero, zero_mul]

lemma intervalIntegral_finset_sum_h {ι : Type*} (s : Finset ι) {a b : ℝ} {f : ι → ℝ → ℂ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∑ i ∈ s, ∫ x in a..b, f i x) = ∫ x in a..b, ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, intervalIntegral.integral_zero]
  | insert a₀ s ha₀ ih =>
    rw [Finset.sum_insert ha₀, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]
    have h1 : (∫ x in a..b, f a₀ x) + ∫ x in a..b, ∑ i ∈ s, f i x =
        ∫ x in a..b, (f a₀ x + ∑ i ∈ s, f i x) := by
      simpa only [Finset.sum_apply] using (intervalIntegral.integral_add
        (hf a₀ (Finset.mem_insert_self a₀ s))
        (IntervalIntegrable.sum s fun i hi => hf i (Finset.mem_insert_of_mem hi))).symm
    refine h1.trans (intervalIntegral.integral_congr fun x _ => ?_)
    rw [Finset.sum_insert ha₀]

lemma int2_props_h {ι α : Type*} [TopologicalSpace α] [LocallyCompactSpace α] [FirstCountableTopology α]
    (s : Finset ι) {a₁ b₁ a₂ b₂ : ℝ} (h1 : a₁ ≤ b₁) (h2 : a₂ ≤ b₂)
    (F : ι → α × ℝ × ℝ → ℂ) (hF : ∀ i ∈ s, Continuous (F i)) :
    (∀ i ∈ s, Continuous (fun p : α => ∫ x₁ in a₁..b₁, ∫ x₂ in a₂..b₂, F i (p, x₁, x₂))) ∧
      ∀ p : α, (∑ i ∈ s, ∫ x₁ in a₁..b₁, ∫ x₂ in a₂..b₂, F i (p, x₁, x₂)) =
        ∫ x₁ in a₁..b₁, ∫ x₂ in a₂..b₂, ∑ i ∈ s, F i (p, x₁, x₂) := by
  have hc2 : ∀ i ∈ s, Continuous (fun q : α × ℝ => ∫ x₂ in a₂..b₂, F i (q.1, q.2, x₂)) := fun i hi =>
    continuous_intervalIntegral_of_continuous h2
      ((hF i hi).comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd)))
  have hsum2 : ∀ q : α × ℝ, (∑ i ∈ s, ∫ x₂ in a₂..b₂, F i (q.1, q.2, x₂)) =
      ∫ x₂ in a₂..b₂, ∑ i ∈ s, F i (q.1, q.2, x₂) := fun q =>
    intervalIntegral_finset_sum_h s fun i hi =>
      ((hF i hi).comp ((continuous_const (y := q.1)).prodMk ((continuous_const (y := q.2)).prodMk continuous_id))).intervalIntegrable a₂ b₂
  have hc1 : ∀ i ∈ s, Continuous (fun p : α => ∫ x₁ in a₁..b₁, ∫ x₂ in a₂..b₂, F i (p, x₁, x₂)) := fun i hi =>
    continuous_intervalIntegral_of_continuous h1 (hc2 i hi)
  refine ⟨hc1, fun p => ?_⟩
  exact (intervalIntegral_finset_sum_h s fun i hi => ((hc2 i hi).comp (continuous_const.prodMk continuous_id)).intervalIntegrable a₁ b₁).trans
    (intervalIntegral.integral_congr fun x₁ _ => hsum2 (p, x₁))

lemma finset_sum_four_intervalIntegrals {ι : Type*} (s : Finset ι)
    {a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : ℝ}
    (h1 : a₁ ≤ b₁) (h2 : a₂ ≤ b₂) (h3 : a₃ ≤ b₃) (h4 : a₄ ≤ b₄)
    (G : ι → ℝ × ℝ × ℝ × ℝ → ℂ) (hG : ∀ i ∈ s, Continuous (G i)) :
    (∑ i ∈ s, ∫ x₁ in a₁..b₁, ∫ x₂ in a₂..b₂, ∫ x₃ in a₃..b₃, ∫ x₄ in a₄..b₄,
        G i (x₁, x₂, x₃, x₄)) =
      ∫ x₁ in a₁..b₁, ∫ x₂ in a₂..b₂, ∫ x₃ in a₃..b₃, ∫ x₄ in a₄..b₄,
        ∑ i ∈ s, G i (x₁, x₂, x₃, x₄) := by
  have ⟨hc2, hsum2⟩ := int2_props_h s h3 h4
    (fun i (q : (ℝ × ℝ) × ℝ × ℝ) => G i (q.1.1, q.1.2, q.2.1, q.2.2))
    (fun i hi => (hG i hi).comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk
      (continuous_snd.fst.prodMk continuous_snd.snd))))
  have ⟨_, hsum12⟩ := int2_props_h s h1 h2
    (fun i (q : Unit × ℝ × ℝ) => ∫ x₃ in a₃..b₃, ∫ x₄ in a₄..b₄, G i (q.2.1, q.2.2, x₃, x₄))
    (fun i hi => (hc2 i hi).comp continuous_snd)
  exact (hsum12 ()).trans (intervalIntegral.integral_congr fun x₁ _ =>
    intervalIntegral.integral_congr fun x₂ _ => hsum2 (x₁, x₂))

lemma norm_integral_mono_const_h {a₀ b₀ : ℝ} (hab : a₀ ≤ b₀)
    {f : ℝ → ℂ} {w : ℝ → ℝ} {M : ℝ}
    (hf : ContinuousOn f (Set.Icc a₀ b₀)) (hw : ContinuousOn w (Set.Icc a₀ b₀))
    (hw_nn : ∀ t ∈ Set.Icc a₀ b₀, 0 ≤ w t) (hM : 0 ≤ M)
    (hbd : ∀ t ∈ Set.Icc a₀ b₀, ‖f t‖ ≤ w t * M) :
    ‖∫ t in a₀..b₀, f t‖ ≤ (∫ t in a₀..b₀, w t) * M := by
  have h1 : ‖∫ t in a₀..b₀, f t‖ ≤ ∫ t in a₀..b₀, ‖f t‖ := by
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
    exact norm_integral_le_integral_norm _
  have hint_f : IntervalIntegrable (fun t => ‖f t‖) volume a₀ b₀ :=
    hf.norm.intervalIntegrable_of_Icc hab
  have hint_w : IntervalIntegrable (fun t => w t * M) volume a₀ b₀ :=
    (hw.mul continuousOn_const).intervalIntegrable_of_Icc hab
  refine h1.trans ((intervalIntegral.integral_mono_on hab hint_f hint_w fun t ht => hbd t ht).trans_eq ?_)
  exact intervalIntegral.integral_mul_const M w

lemma norm_four_intervalIntegrals_le {Ξ : ℝ} (hΞ : -Ξ ≤ Ξ)
    {w1 w2 w3 w4 : ℝ → ℝ} (hw1 : Continuous w1) (hw2 : Continuous w2) (hw3 : Continuous w3)
    (hw4 : Continuous w4)
    (hw1_nn : ∀ t, 0 ≤ w1 t) (hw2_nn : ∀ t, 0 ≤ w2 t) (hw3_nn : ∀ t, 0 ≤ w3 t)
    (hw4_nn : ∀ t, 0 ≤ w4 t)
    {C : ℝ} (hC : 0 ≤ C) {H : ℝ × ℝ × ℝ × ℝ → ℂ} (hH : Continuous H)
    (hbd : ∀ μ η₁ η₂ ξ_D : ℝ,
      μ ∈ Set.Icc (-Ξ) Ξ → η₁ ∈ Set.Icc (-Ξ) Ξ → η₂ ∈ Set.Icc (-Ξ) Ξ → ξ_D ∈ Set.Icc (-Ξ) Ξ →
      ‖H (μ, η₁, η₂, ξ_D)‖ ≤ w1 μ * w2 η₁ * w3 η₂ * w4 ξ_D * C) :
    ‖∫ μ in (-Ξ)..Ξ, ∫ η₁ in (-Ξ)..Ξ, ∫ η₂ in (-Ξ)..Ξ, ∫ ξ_D in (-Ξ)..Ξ,
        H (μ, η₁, η₂, ξ_D)‖ ≤
      (∫ μ in (-Ξ)..Ξ, w1 μ) * (∫ η₁ in (-Ξ)..Ξ, w2 η₁) * (∫ η₂ in (-Ξ)..Ξ, w3 η₂) *
        (∫ ξ_D in (-Ξ)..Ξ, w4 ξ_D) * C := by
  have hw_nn : ∀ (w : ℝ → ℝ), (∀ t, 0 ≤ w t) → Continuous w → 0 ≤ ∫ t in (-Ξ)..Ξ, w t :=
    fun w hwn hwc => by
      rw [intervalIntegral.integral_of_le hΞ]
      exact MeasureTheory.integral_nonneg fun t => hwn t
  have I4_nn : 0 ≤ ∫ ξ_D in (-Ξ)..Ξ, w4 ξ_D := hw_nn w4 hw4_nn hw4
  have I3_nn : 0 ≤ ∫ η₂ in (-Ξ)..Ξ, w3 η₂ := hw_nn w3 hw3_nn hw3
  have I2_nn : 0 ≤ ∫ η₁ in (-Ξ)..Ξ, w2 η₁ := hw_nn w2 hw2_nn hw2
  have hc3 : Continuous (fun q : ℝ × ℝ × ℝ => ∫ ξ_D in (-Ξ)..Ξ, H (q.1, q.2.1, q.2.2, ξ_D)) :=
    continuous_intervalIntegral_of_continuous hΞ
      (hH.comp (continuous_fst.fst.prodMk (continuous_fst.snd.fst.prodMk (continuous_fst.snd.snd.prodMk continuous_snd))))
  have hc2 : Continuous (fun q : ℝ × ℝ => ∫ η₂ in (-Ξ)..Ξ, ∫ ξ_D in (-Ξ)..Ξ, H (q.1, q.2, η₂, ξ_D)) :=
    continuous_intervalIntegral_of_continuous hΞ
      (hc3.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd)))
  have hc1 : Continuous (fun μ : ℝ => ∫ η₁ in (-Ξ)..Ξ, ∫ η₂ in (-Ξ)..Ξ, ∫ ξ_D in (-Ξ)..Ξ, H (μ, η₁, η₂, ξ_D)) :=
    continuous_intervalIntegral_of_continuous hΞ hc2
  have b3 : ∀ μ ∈ Set.Icc (-Ξ) Ξ, ∀ η₁ ∈ Set.Icc (-Ξ) Ξ, ∀ η₂ ∈ Set.Icc (-Ξ) Ξ,
      ‖∫ ξ_D in (-Ξ)..Ξ, H (μ, η₁, η₂, ξ_D)‖ ≤ w3 η₂ * (w1 μ * w2 η₁ * ((∫ ξ_D in (-Ξ)..Ξ, w4 ξ_D) * C)) :=
    fun μ hμ η₁ hη₁ η₂ hη₂ => by
      have h1 := norm_integral_mono_const_h hΞ
        (hH.comp ((continuous_const (y := μ)).prodMk ((continuous_const (y := η₁)).prodMk
          ((continuous_const (y := η₂)).prodMk continuous_id)))).continuousOn
        hw4.continuousOn (fun t _ => hw4_nn t)
        (mul_nonneg (mul_nonneg (mul_nonneg (hw1_nn μ) (hw2_nn η₁)) (hw3_nn η₂)) hC)
        (fun ξ_D hξD => (hbd μ η₁ η₂ ξ_D hμ hη₁ hη₂ hξD).trans_eq (by ring))
      calc _ ≤ (∫ ξ_D in (-Ξ)..Ξ, w4 ξ_D) * (w1 μ * w2 η₁ * w3 η₂ * C) := h1
        _ = _ := by ring
  have b2 : ∀ μ ∈ Set.Icc (-Ξ) Ξ, ∀ η₁ ∈ Set.Icc (-Ξ) Ξ,
      ‖∫ η₂ in (-Ξ)..Ξ, ∫ ξ_D in (-Ξ)..Ξ, H (μ, η₁, η₂, ξ_D)‖ ≤
        w2 η₁ * (w1 μ * ((∫ η₂ in (-Ξ)..Ξ, w3 η₂) * (∫ ξ_D in (-Ξ)..Ξ, w4 ξ_D) * C)) :=
    fun μ hμ η₁ hη₁ => by
      have h1 := norm_integral_mono_const_h hΞ
        (hc3.comp ((continuous_const (y := μ)).prodMk ((continuous_const (y := η₁)).prodMk continuous_id))).continuousOn
        hw3.continuousOn (fun t _ => hw3_nn t)
        (mul_nonneg (mul_nonneg (hw1_nn μ) (hw2_nn η₁)) (mul_nonneg I4_nn hC))
        (fun η₂ hη₂ => b3 μ hμ η₁ hη₁ η₂ hη₂)
      calc _ ≤ (∫ η₂ in (-Ξ)..Ξ, w3 η₂) * (w1 μ * w2 η₁ * ((∫ ξ_D in (-Ξ)..Ξ, w4 ξ_D) * C)) := h1
        _ = _ := by ring
  have b1 : ∀ μ ∈ Set.Icc (-Ξ) Ξ,
      ‖∫ η₁ in (-Ξ)..Ξ, ∫ η₂ in (-Ξ)..Ξ, ∫ ξ_D in (-Ξ)..Ξ, H (μ, η₁, η₂, ξ_D)‖ ≤
        w1 μ * ((∫ η₁ in (-Ξ)..Ξ, w2 η₁) * (∫ η₂ in (-Ξ)..Ξ, w3 η₂) * (∫ ξ_D in (-Ξ)..Ξ, w4 ξ_D) * C) :=
    fun μ hμ => by
      have h1 := norm_integral_mono_const_h hΞ
        (hc2.comp ((continuous_const (y := μ)).prodMk continuous_id)).continuousOn
        hw2.continuousOn (fun t _ => hw2_nn t)
        (mul_nonneg (hw1_nn μ) (mul_nonneg (mul_nonneg I3_nn I4_nn) hC))
        (fun η₁ hη₁ => b2 μ hμ η₁ hη₁)
      calc _ ≤ (∫ η₁ in (-Ξ)..Ξ, w2 η₁) * (w1 μ * ((∫ η₂ in (-Ξ)..Ξ, w3 η₂) * (∫ ξ_D in (-Ξ)..Ξ, w4 ξ_D) * C)) := h1
        _ = _ := by ring
  have h1 := norm_integral_mono_const_h hΞ hc1.continuousOn hw1.continuousOn (fun t _ => hw1_nn t)
    (mul_nonneg (mul_nonneg (mul_nonneg I2_nn I3_nn) I4_nn) hC) b1
  calc _ ≤ (∫ μ in (-Ξ)..Ξ, w1 μ) * ((∫ η₁ in (-Ξ)..Ξ, w2 η₁) * (∫ η₂ in (-Ξ)..Ξ, w3 η₂) *
        (∫ ξ_D in (-Ξ)..Ξ, w4 ξ_D) * C) := h1
    _ = _ := by ring

lemma intervalIntegral_swap_rect {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {F : ℝ → ℝ → ℂ} (hF : Continuous (Function.uncurry F)) :
    (∫ x in a..b, ∫ y in c..d, F x y) = ∫ y in c..d, ∫ x in a..b, F x y := by
  let G : ℝ → ℝ → ℂ := fun x y => (Set.Ioc a b ×ˢ Set.Ioc c d).indicator (Function.uncurry F) (x, y)
  have hG_int : Integrable (Function.uncurry G) (volume.prod volume) := by
    have heq : Function.uncurry G = (Set.Ioc a b ×ˢ Set.Ioc c d).indicator (Function.uncurry F) := by funext ⟨x, y⟩; rfl
    rw [heq, integrable_indicator_iff (measurableSet_Ioc.prod measurableSet_Ioc)]
    exact (hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have hL : (∫ x in a..b, ∫ y in c..d, F x y) = ∫ x : ℝ, ∫ y : ℝ, G x y := by
    rw [intervalIntegral.integral_of_le hab, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ Set.Ioc a b
    · rw [Set.indicator_of_mem hx, intervalIntegral.integral_of_le hcd, ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      by_cases hy : y ∈ Set.Ioc c d
      · rw [Set.indicator_of_mem hy]; dsimp only [G]
        rw [Set.indicator_of_mem (show (x, y) ∈ Set.Ioc a b ×ˢ Set.Ioc c d from ⟨hx, hy⟩)]; rfl
      · rw [Set.indicator_of_notMem hy]; dsimp only [G]
        rw [Set.indicator_of_notMem (show (x, y) ∉ Set.Ioc a b ×ˢ Set.Ioc c d from fun h => hy h.2)]
    · rw [Set.indicator_of_notMem hx]
      have h0 : (fun y : ℝ => G x y) = fun _ => 0 := funext fun y => by
        dsimp only [G]; rw [Set.indicator_of_notMem (show (x, y) ∉ Set.Ioc a b ×ˢ Set.Ioc c d from fun h => hx h.1)]
      have hz : (∫ _ : ℝ, (0 : ℂ)) = 0 := by simp
      exact ((congrArg (fun f : ℝ → ℂ => ∫ y : ℝ, f y) h0).trans hz).symm
  have hR : (∫ y in c..d, ∫ x in a..b, F x y) = ∫ y : ℝ, ∫ x : ℝ, G x y := by
    rw [intervalIntegral.integral_of_le hcd, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ Set.Ioc c d
    · rw [Set.indicator_of_mem hy, intervalIntegral.integral_of_le hab, ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ Set.Ioc a b
      · rw [Set.indicator_of_mem hx]; dsimp only [G]
        rw [Set.indicator_of_mem (show (x, y) ∈ Set.Ioc a b ×ˢ Set.Ioc c d from ⟨hx, hy⟩)]; rfl
      · rw [Set.indicator_of_notMem hx]; dsimp only [G]
        rw [Set.indicator_of_notMem (show (x, y) ∉ Set.Ioc a b ×ˢ Set.Ioc c d from fun h => hx h.1)]
    · rw [Set.indicator_of_notMem hy]
      have h0 : (fun x : ℝ => G x y) = fun _ => 0 := funext fun x => by
        dsimp only [G]; rw [Set.indicator_of_notMem (show (x, y) ∉ Set.Ioc a b ×ˢ Set.Ioc c d from fun h => hy h.2)]
      have hz : (∫ _ : ℝ, (0 : ℂ)) = 0 := by simp
      exact ((congrArg (fun f : ℝ → ℂ => ∫ x : ℝ, f x) h0).trans hz).symm
  rw [hL, hR, MeasureTheory.integral_integral_swap hG_int]

lemma intervalIntegral_swap_one_four {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {H : ℝ × ℝ × ℝ × ℝ × ℝ → ℂ} (hH : Continuous H) :
    (∫ s in a..b, ∫ x₁ in c..d, ∫ x₂ in c..d, ∫ x₃ in c..d, ∫ x₄ in c..d, H (s, x₁, x₂, x₃, x₄)) =
      ∫ x₁ in c..d, ∫ x₂ in c..d, ∫ x₃ in c..d, ∫ x₄ in c..d, ∫ s in a..b, H (s, x₁, x₂, x₃, x₄) := by
  let G4 : ℝ × ℝ × ℝ × ℝ → ℂ := fun q => ∫ x₄ in c..d, H (q.1, q.2.1, q.2.2.1, q.2.2.2, x₄)
  have hc4 : Continuous G4 :=
    continuous_intervalIntegral_of_continuous hcd
      (hH.comp (by fun_prop : Continuous fun p : (ℝ × ℝ × ℝ × ℝ) × ℝ => (p.1.1, p.1.2.1, p.1.2.2.1, p.1.2.2.2, p.2)))
  let G3 : ℝ × ℝ × ℝ → ℂ := fun q => ∫ x₃ in c..d, G4 (q.1, q.2.1, q.2.2, x₃)
  have hc3 : Continuous G3 :=
    continuous_intervalIntegral_of_continuous hcd
      (hc4.comp (by fun_prop : Continuous fun p : (ℝ × ℝ × ℝ) × ℝ => (p.1.1, p.1.2.1, p.1.2.2, p.2)))
  let G2 : ℝ × ℝ → ℂ := fun q => ∫ x₂ in c..d, G3 (q.1, q.2, x₂)
  have hc2 : Continuous G2 :=
    continuous_intervalIntegral_of_continuous hcd
      (hc3.comp (by fun_prop : Continuous fun p : (ℝ × ℝ) × ℝ => (p.1.1, p.1.2, p.2)))
  change (∫ s in a..b, ∫ x₁ in c..d, G2 (s, x₁)) = _
  rw [intervalIntegral_swap_rect hab hcd (F := fun s x₁ => G2 (s, x₁)) (hc2.comp (continuous_fst.prodMk continuous_snd))]
  refine intervalIntegral.integral_congr fun x₁ _ => ?_
  change (∫ s in a..b, ∫ x₂ in c..d, G3 (s, x₁, x₂)) = _
  rw [intervalIntegral_swap_rect hab hcd (F := fun s x₂ => G3 (s, x₁, x₂))
    (hc3.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1, x₁, p.2)))]
  refine intervalIntegral.integral_congr fun x₂ _ => ?_
  change (∫ s in a..b, ∫ x₃ in c..d, G4 (s, x₁, x₂, x₃)) = _
  rw [intervalIntegral_swap_rect hab hcd (F := fun s x₃ => G4 (s, x₁, x₂, x₃))
    (hc4.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1, x₁, x₂, p.2)))]
  refine intervalIntegral.integral_congr fun x₃ _ => ?_
  exact intervalIntegral_swap_rect hab hcd (F := fun s x₄ => H (s, x₁, x₂, x₃, x₄))
    (hH.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1, x₁, x₂, x₃, p.2)))

lemma scsHigh_psi_iteratedDeriv_bound (m : ℕ) :
    ∃ M_g : ℝ, 0 < M_g ∧ ∀ (r k_base : ℕ), r ≤ 2 * m → k_base ≤ 1 →
      ∀ {T₀ γ_t θ_u sgn lam_v : ℝ} {W_base : ℝ → ℂ},
        1 / 6 ≤ T₀ → T₀ ≤ 6 → |sgn| = 1 → 0 < lam_v →
        W_base = (fun t => ((scsBumpPos (T₀ / 8) (8 * T₀) t : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((γ_t * Real.log (t / T₀) : ℝ) : ℂ)) * ((t⁻¹ : ℝ) : ℂ)) →
        ∀ u ∈ Set.Icc (-8 : ℝ) 8,
          ‖iteratedDeriv r (fun w : ℝ => ((scsBumpLog 7 w : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((2 * Real.pi * θ_u * w : ℝ) : ℂ)) *
            scsG0 (scsTOp^[k_base] W_base) sgn (lam_v * Real.exp w)) u‖ ≤
            (M_g / Real.sqrt lam_v) * (1 + |γ_t|) ^ (k_base + 1) *
              (1 + 2 * Real.pi * (1 + |θ_u|) + |γ_t|) ^ r := by
  choose Mb hMb_pos hMb using scsBumpLog_iteratedDeriv_bound
  choose C_top hCtop_pos hCtop using scsTOp_iter_standard_bounds
  let Mb_max : ℝ := ∑ i ∈ Finset.range (2 * m + 1), Mb i
  have hMb_max_pos : 0 < Mb_max := lt_of_lt_of_le (hMb_pos 0)
    (Finset.single_le_sum (fun i _ => (hMb_pos i).le) (Finset.mem_range.mpr (by omega)))
  let C_top_max : ℝ := ∑ i ∈ Finset.range (2 * m + 2), C_top i
  have hCtop_max_pos : 0 < C_top_max := lt_of_lt_of_le (hCtop_pos 0)
    (Finset.single_le_sum (fun i _ => (hCtop_pos i).le) (Finset.mem_range.mpr (by omega)))
  let M_g : ℝ := (2 : ℝ) ^ (2 * m) * ((2 : ℝ) ^ (2 * m) * Mb_max) * (8000 * Real.exp 4 * (101 * C_top_max))
  refine ⟨M_g, by positivity, fun r k_base hr hk_b T₀ γ_t θ_u sgn lam_v W_base hT0_lo hT0_hi hsgn hlam hWb u hu => ?_⟩
  let f₀ : ℝ → ℂ := fun w => ((scsBumpLog 7 w : ℝ) : ℂ)
  let c₀ : ℂ := Complex.I * ((2 * Real.pi * θ_u : ℝ) : ℂ)
  let e₀ : ℝ → ℂ := fun w => Complex.exp (c₀ * (w : ℂ))
  let fe₀ : ℝ → ℂ := f₀ * e₀
  let W_k : ℝ → ℂ := scsTOp^[k_base] W_base
  let g₀ : ℝ → ℂ := fun w => scsG0 W_k sgn (lam_v * Real.exp w)
  have hf₀_sm : ContDiff ℝ ∞ f₀ := Complex.ofRealCLM.contDiff.comp (scsBumpLog_contDiff 7)
  have he₀_sm : ContDiff ℝ ∞ e₀ := (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp
  have hfe₀_sm : ContDiff ℝ ∞ fe₀ := hf₀_sm.mul he₀_sm
  have hWb_sm : ContDiff ℝ ∞ W_base ∧ (∀ t ∉ Set.Icc (1 / 96 : ℝ) 96, W_base t = 0) := by
    rw [hWb]
    have h0 := hCtop 0 hT0_lo hT0_hi γ_t
    dsimp only at h0
    simp only [← Complex.ofReal_inv] at h0
    exact ⟨h0.1, by simpa only [one_div] using h0.2.1⟩
  have hWk_sm : ContDiff ℝ ∞ W_k ∧ (∀ t ∉ Set.Icc (1 / 96 : ℝ) 96, W_k t = 0) := by
    have ⟨h1, h2⟩ := hWb_sm
    dsimp only [W_k]
    induction k_base with
    | zero => exact ⟨h1, h2⟩
    | succ k ih =>
      have hk_le : k ≤ 1 := by omega
      obtain ⟨hA, hB⟩ := ih hk_le
      simpa only [Function.iterate_succ_apply'] using scsTOp_smooth_and_supp hA hB
  have hW_sm_all : ∀ n : ℕ, ContDiff ℝ ∞ (scsTOp^[n] W_k) ∧
      (∀ t ∉ Set.Icc (1 / 96 : ℝ) 96, (scsTOp^[n] W_k) t = 0) := fun n => by
    induction n with
    | zero => simpa using hWk_sm
    | succ m ih => simpa only [Function.iterate_succ_apply'] using scsTOp_smooth_and_supp ih.1 ih.2
  have hg₀_sm : ContDiff ℝ ∞ g₀ := scsG0_contDiff_u hWk_sm.1 hWk_sm.2 sgn lam_v
  have heq_fun : (fun w : ℝ => ((scsBumpLog 7 w : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((2 * Real.pi * θ_u * w : ℝ) : ℂ)) *
      scsG0 (scsTOp^[k_base] W_base) sgn (lam_v * Real.exp w)) = fe₀ * g₀ := by
    funext w; dsimp only [Pi.mul_apply, fe₀, f₀, e₀, c₀, g₀, W_k]
    rw [show Complex.I * ((2 * Real.pi * θ_u * w : ℝ) : ℂ) =
      Complex.I * ((2 * Real.pi * θ_u : ℝ) : ℂ) * (w : ℂ) by push_cast; ring]
  let B := 1 + 2 * Real.pi * (1 + |θ_u|) + |γ_t|
  have hB_ge1 : 1 ≤ B := by dsimp only [B]; nlinarith [Real.pi_gt_three, abs_nonneg θ_u, abs_nonneg γ_t]
  have hfe_bd : ∀ j ≤ r, ‖iteratedDeriv j fe₀ u‖ ≤ ((2 : ℝ) ^ (2 * m) * Mb_max) * B ^ j := fun j hj => by
    rw [show fe₀ = f₀ * e₀ by rfl, iteratedDeriv_mul (hf₀_sm.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
      (he₀_sm.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))]
    calc ‖∑ i ∈ Finset.range (j + 1), (j.choose i : ℂ) * iteratedDeriv i f₀ u * iteratedDeriv (j - i) e₀ u‖
        ≤ ∑ i ∈ Finset.range (j + 1), ‖(j.choose i : ℂ) * iteratedDeriv i f₀ u * iteratedDeriv (j - i) e₀ u‖ :=
          norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (Mb_max * B ^ j) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [norm_mul, norm_mul, Complex.norm_natCast, mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          have hf_i : ‖iteratedDeriv i f₀ u‖ ≤ Mb_max := by
            have h1 : iteratedDeriv i f₀ u = ((iteratedDeriv i (scsBumpLog 7) u : ℝ) : ℂ) := by
              rw [show f₀ = fun t => ((scsBumpLog 7 t : ℝ) : ℂ) by rfl, iteratedDeriv_ofReal_smooth i (scsBumpLog_contDiff 7) u]
            rw [h1, Complex.norm_real, Real.norm_eq_abs]
            exact (hMb i 7 u).trans (Finset.single_le_sum (fun q _ => (hMb_pos q).le) (Finset.mem_range.mpr (by omega)))
          have he_ji : ‖iteratedDeriv (j - i) e₀ u‖ ≤ B ^ j := by
            have hce : iteratedDeriv (j - i) e₀ u = c₀ ^ (j - i) * Complex.exp (c₀ * (u : ℂ)) := by
              have hce_all : ∀ (k : ℕ) (w : ℝ), iteratedDeriv k e₀ w = c₀ ^ k * Complex.exp (c₀ * (w : ℂ)) := fun k => by
                induction k with
                | zero => intro w; simp [e₀]
                | succ k ih =>
                  intro w
                  rw [iteratedDeriv_succ, show iteratedDeriv k e₀ = fun t : ℝ => c₀ ^ k * Complex.exp (c₀ * (t : ℂ)) from funext ih]
                  have hd : HasDerivAt (fun t : ℝ => c₀ ^ k * Complex.exp (c₀ * (t : ℂ)))
                      (c₀ ^ (k + 1) * Complex.exp (c₀ * (w : ℂ))) w := by
                    have h1 : HasDerivAt (fun t : ℝ => c₀ * (t : ℂ)) (c₀ * 1) w :=
                      Complex.ofRealCLM.hasDerivAt.const_mul c₀
                    simpa [pow_succ, mul_assoc, mul_left_comm, mul_comm] using (h1.cexp.const_mul (c₀ ^ k))
                  exact hd.deriv
              exact hce_all (j - i) u
            rw [hce, norm_mul, norm_pow]
            have hexp_1 : ‖Complex.exp (c₀ * (u : ℂ))‖ = 1 := by
              dsimp only [c₀]
              rw [show Complex.I * ((2 * Real.pi * θ_u : ℝ) : ℂ) * (u : ℂ) =
                ((2 * Real.pi * θ_u * u : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
            have hc0_le : ‖c₀‖ ≤ B := by
              dsimp only [c₀, B]
              rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
                abs_of_pos (by positivity : 0 < 2 * Real.pi)]
              nlinarith [Real.pi_gt_three, abs_nonneg θ_u, abs_nonneg γ_t]
            rw [hexp_1, mul_one]
            exact (pow_le_pow_left₀ (norm_nonneg _) hc0_le (j - i)).trans (pow_le_pow_right₀ hB_ge1 (by omega))
          exact mul_le_mul hf_i he_ji (norm_nonneg _) (by positivity)
      _ = (2 : ℝ) ^ j * (Mb_max * B ^ j) := by
          rw [← Finset.sum_mul]; congr 1; exact_mod_cast Nat.sum_range_choose j
      _ ≤ ((2 : ℝ) ^ (2 * m) * Mb_max) * B ^ j := by
          have h2 : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (2 * m) := pow_le_pow_right₀ (by norm_num) (by omega)
          calc (2 : ℝ) ^ j * (Mb_max * B ^ j) = ((2 : ℝ) ^ j * Mb_max) * B ^ j := by ring
            _ ≤ ((2 : ℝ) ^ (2 * m) * Mb_max) * B ^ j :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hMb_max_pos.le) (by positivity)
  have hg_bd : ∀ j ≤ r, ‖iteratedDeriv j g₀ u‖ ≤
      ((8000 * Real.exp 4 * (101 * C_top_max)) / Real.sqrt lam_v) * (1 + |γ_t|) ^ (k_base + 1) * B ^ j := fun j hj => by
    have hid : iteratedDeriv j g₀ u = scsG0 (scsTOp^[j + k_base] W_base) sgn (lam_v * Real.exp u) := by
      dsimp only [g₀]
      rw [scsG0_iteratedDeriv_u j hWk_sm.1 hWk_sm.2 sgn lam_v u]
      dsimp only [W_k]
      rw [← Function.iterate_add_apply]
    rw [hid]
    have hst := hCtop (j + k_base) hT0_lo hT0_hi γ_t
    dsimp only at hst
    simp only [← Complex.ofReal_inv] at hst
    rw [← hWb] at hst
    have hWjk_sm : ContDiff ℝ ∞ (scsTOp^[j + k_base] W_base) := by
      rw [Function.iterate_add_apply]
      exact (hW_sm_all j).1
    have hnorm := scsG0_norm_le (W_t := scsTOp^[j + k_base] W_base) hsgn (mul_pos hlam (Real.exp_pos u))
      (mul_nonneg (hCtop_pos (j + k_base)).le (pow_nonneg (by positivity : 0 ≤ 1 + |γ_t|) (j + k_base)))
      (mul_nonneg (hCtop_pos (j + k_base)).le (pow_nonneg (by positivity : 0 ≤ 1 + |γ_t|) (j + k_base + 1)))
      (hWjk_sm.of_le (WithTop.coe_le_coe.mpr le_top)) hst.2.2.1 hst.2.2.2
    have hlam_inv : 8000 / Real.sqrt (lam_v * Real.exp u) ≤ 8000 * Real.exp 4 / Real.sqrt lam_v := by
      rw [Real.sqrt_mul hlam.le, div_le_div_iff₀ (by positivity) (Real.sqrt_pos.mpr hlam)]
      have hexp4 : (Real.exp 4)⁻¹ ≤ Real.sqrt (Real.exp u) := by
        have hsq : ((Real.exp 4)⁻¹) ^ 2 ≤ Real.exp u := by
          rw [inv_pow, ← Real.exp_nat_mul, ← Real.exp_neg]
          exact Real.exp_le_exp.mpr (by push_cast; linarith [hu.1])
        calc (Real.exp 4)⁻¹ = Real.sqrt (((Real.exp 4)⁻¹) ^ 2) := (Real.sqrt_sq (by positivity)).symm
          _ ≤ Real.sqrt (Real.exp u) := Real.sqrt_le_sqrt hsq
      have h1 : 8000 * Real.sqrt lam_v ≤ 8000 * Real.exp 4 * (Real.sqrt lam_v * Real.sqrt (Real.exp u)) := by
        have h2 : 1 ≤ Real.exp 4 * Real.sqrt (Real.exp u) := by
          calc (1 : ℝ) = Real.exp 4 * (Real.exp 4)⁻¹ := (mul_inv_cancel₀ (Real.exp_pos 4).ne').symm
            _ ≤ Real.exp 4 * Real.sqrt (Real.exp u) := mul_le_mul_of_nonneg_left hexp4 (Real.exp_pos 4).le
        calc 8000 * Real.sqrt lam_v = (8000 * Real.sqrt lam_v) * 1 := by ring
          _ ≤ (8000 * Real.sqrt lam_v) * (Real.exp 4 * Real.sqrt (Real.exp u)) :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = _ := by ring
      linarith
    have hγ_ge1 : (1 : ℝ) ≤ 1 + |γ_t| := by linarith [abs_nonneg γ_t]
    have hγ_le_B : 1 + |γ_t| ≤ B := by dsimp only [B]; nlinarith [Real.pi_gt_three, abs_nonneg θ_u]
    have hM_bd : C_top (j + k_base) * (1 + |γ_t|) ^ (j + k_base) +
        100 * (C_top (j + k_base) * (1 + |γ_t|) ^ (j + k_base + 1)) ≤
        (101 * C_top_max) * (1 + |γ_t|) ^ (k_base + 1) * B ^ j := by
      have hC_le : C_top (j + k_base) ≤ C_top_max :=
        Finset.single_le_sum (fun i _ => (hCtop_pos i).le) (Finset.mem_range.mpr (by omega))
      have hp1 : (1 + |γ_t|) ^ (j + k_base) ≤ (1 + |γ_t|) ^ (k_base + 1) * B ^ j := by
        rw [add_comm j k_base, pow_add]
        exact mul_le_mul (pow_le_pow_right₀ hγ_ge1 (by omega)) (pow_le_pow_left₀ (by positivity) hγ_le_B j)
          (by positivity) (by positivity)
      have hp2 : (1 + |γ_t|) ^ (j + k_base + 1) ≤ (1 + |γ_t|) ^ (k_base + 1) * B ^ j := by
        rw [show j + k_base + 1 = (k_base + 1) + j by omega, pow_add]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hγ_le_B j) (by positivity)
      calc C_top (j + k_base) * (1 + |γ_t|) ^ (j + k_base) +
            100 * (C_top (j + k_base) * (1 + |γ_t|) ^ (j + k_base + 1))
          ≤ C_top_max * ((1 + |γ_t|) ^ (k_base + 1) * B ^ j) +
              100 * (C_top_max * ((1 + |γ_t|) ^ (k_base + 1) * B ^ j)) := add_le_add
              (mul_le_mul hC_le hp1 (by positivity) hCtop_max_pos.le)
              (mul_le_mul_of_nonneg_left (mul_le_mul hC_le hp2 (by positivity) hCtop_max_pos.le) (by norm_num))
        _ = (101 * C_top_max) * (1 + |γ_t|) ^ (k_base + 1) * B ^ j := by ring
    calc ‖scsG0 (scsTOp^[j + k_base] W_base) sgn (lam_v * Real.exp u)‖
        ≤ (8000 / Real.sqrt (lam_v * Real.exp u)) *
            (C_top (j + k_base) * (1 + |γ_t|) ^ (j + k_base) +
             100 * (C_top (j + k_base) * (1 + |γ_t|) ^ (j + k_base + 1))) := hnorm
      _ ≤ (8000 * Real.exp 4 / Real.sqrt lam_v) * ((101 * C_top_max) * (1 + |γ_t|) ^ (k_base + 1) * B ^ j) :=
          mul_le_mul hlam_inv hM_bd
            (add_nonneg (mul_nonneg (hCtop_pos (j + k_base)).le (by positivity))
              (mul_nonneg (by norm_num) (mul_nonneg (hCtop_pos (j + k_base)).le (by positivity))))
            (by positivity)
      _ = ((8000 * Real.exp 4 * (101 * C_top_max)) / Real.sqrt lam_v) * (1 + |γ_t|) ^ (k_base + 1) * B ^ j := by ring
  rw [heq_fun, iteratedDeriv_mul (hfe₀_sm.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
    (hg₀_sm.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))]
  calc ‖∑ j ∈ Finset.range (r + 1), (r.choose j : ℂ) * iteratedDeriv j fe₀ u * iteratedDeriv (r - j) g₀ u‖
      ≤ ∑ j ∈ Finset.range (r + 1), ‖(r.choose j : ℂ) * iteratedDeriv j fe₀ u * iteratedDeriv (r - j) g₀ u‖ :=
        norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range (r + 1), (r.choose j : ℝ) *
          ((((2 : ℝ) ^ (2 * m) * Mb_max) * ((8000 * Real.exp 4 * (101 * C_top_max)) / Real.sqrt lam_v)) *
            (1 + |γ_t|) ^ (k_base + 1) * B ^ r) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [norm_mul, norm_mul, Complex.norm_natCast, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have h1 := hfe_bd j hjr
        have h2 := hg_bd (r - j) (Nat.sub_le r j)
        calc ‖iteratedDeriv j fe₀ u‖ * ‖iteratedDeriv (r - j) g₀ u‖
            ≤ (((2 : ℝ) ^ (2 * m) * Mb_max) * B ^ j) *
                (((8000 * Real.exp 4 * (101 * C_top_max)) / Real.sqrt lam_v) * (1 + |γ_t|) ^ (k_base + 1) * B ^ (r - j)) :=
              mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
          _ = (((2 : ℝ) ^ (2 * m) * Mb_max) * ((8000 * Real.exp 4 * (101 * C_top_max)) / Real.sqrt lam_v)) *
                (1 + |γ_t|) ^ (k_base + 1) * (B ^ j * B ^ (r - j)) := by ring
          _ = _ := by rw [← pow_add, Nat.add_sub_of_le hjr]
    _ = (2 : ℝ) ^ r * ((((2 : ℝ) ^ (2 * m) * Mb_max) * ((8000 * Real.exp 4 * (101 * C_top_max)) / Real.sqrt lam_v)) *
          (1 + |γ_t|) ^ (k_base + 1) * B ^ r) := by
        rw [← Finset.sum_mul]; congr 1; exact_mod_cast Nat.sum_range_choose r
    _ ≤ (M_g / Real.sqrt lam_v) * (1 + |γ_t|) ^ (k_base + 1) * B ^ r := by
        have h2r : (2 : ℝ) ^ r ≤ (2 : ℝ) ^ (2 * m) := pow_le_pow_right₀ (by norm_num) hr
        have h_le : (2 : ℝ) ^ r * (((2 : ℝ) ^ (2 * m) * Mb_max) * (8000 * Real.exp 4 * (101 * C_top_max))) ≤ M_g := by
          dsimp only [M_g]
          calc (2 : ℝ) ^ r * (((2 : ℝ) ^ (2 * m) * Mb_max) * (8000 * Real.exp 4 * (101 * C_top_max)))
              = (2 ^ r * (2 ^ (2 * m) * Mb_max)) * (8000 * Real.exp 4 * (101 * C_top_max)) := by ring
            _ ≤ (2 ^ (2 * m) * (2 ^ (2 * m) * Mb_max)) * (8000 * Real.exp 4 * (101 * C_top_max)) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2r (by positivity)) (by positivity)
        calc (2 : ℝ) ^ r * ((((2 : ℝ) ^ (2 * m) * Mb_max) * ((8000 * Real.exp 4 * (101 * C_top_max)) / Real.sqrt lam_v)) *
                (1 + |γ_t|) ^ (k_base + 1) * B ^ r)
            = ((2 : ℝ) ^ r * (((2 : ℝ) ^ (2 * m) * Mb_max) * (8000 * Real.exp 4 * (101 * C_top_max)))) /
                Real.sqrt lam_v * (1 + |γ_t|) ^ (k_base + 1) * B ^ r := by ring
          _ ≤ (M_g / Real.sqrt lam_v) * (1 + |γ_t|) ^ (k_base + 1) * B ^ r := by
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_right h_le (Real.sqrt_nonneg _)) (by positivity)) (by positivity)
lemma scsHigh_sub_le_52x {x δ₀ U V Q₀ : ℝ} (ru rv : Fin 3)
    (hU : 1 ≤ U) (hV : 1 ≤ V) (hQ₀_pos : 0 < Q₀) (hQ₀_x : Q₀ ≤ 8 * Real.sqrt x)
    (hx_pow_le1 : Real.sqrt x * x ^ ((1 : ℝ) / 9 + 5 * δ₀) ≤ x)
    (hUV_F₀ : (scsSubCenter ru * U) * (scsSubCenter rv * V) / Q₀ ≤ x ^ ((1 : ℝ) / 9 + 5 * δ₀)) :
    U ≤ 52 * x := by
  have hx_nn : 0 ≤ x := by
    by_contra hx
    rw [Real.sqrt_eq_zero'.mpr (le_of_not_ge hx), mul_zero] at hQ₀_x
    linarith
  let Ur := scsSubCenter ru * U
  let Vr := scsSubCenter rv * V
  have hUr_pos : 0 < Ur := mul_pos (scsSubCenter_pos ru) (by linarith)
  have hVr_ge : (5 / 8 : ℝ) ≤ Vr :=
    (by norm_num : (5 / 8 : ℝ) = (5 / 8) * 1).trans_le
      (mul_le_mul (scsSubCenter_ge rv) hV zero_le_one (scsSubCenter_pos rv).le)
  have hUr_le : Ur ≤ (8 / 5 : ℝ) * Q₀ * x ^ ((1 : ℝ) / 9 + 5 * δ₀) := by
    have h1 : Ur ≤ (8 / 5 : ℝ) * (Ur * Vr) := by nlinarith
    have h2 : Ur * Vr ≤ Q₀ * x ^ ((1 : ℝ) / 9 + 5 * δ₀) := by
      calc Ur * Vr = (Ur * Vr / Q₀) * Q₀ := by field_simp [hQ₀_pos.ne']
        _ ≤ x ^ ((1 : ℝ) / 9 + 5 * δ₀) * Q₀ := mul_le_mul_of_nonneg_right hUV_F₀ hQ₀_pos.le
        _ = Q₀ * x ^ ((1 : ℝ) / 9 + 5 * δ₀) := by ring
    linarith
  have hU_le : U ≤ (8 / 5 : ℝ) * Ur := by nlinarith [scsSubCenter_ge ru, hU]
  have hUr_x : Ur ≤ (8 / 5 : ℝ) * 8 * (Real.sqrt x * x ^ ((1 : ℝ) / 9 + 5 * δ₀)) := by
    have h0 : 0 ≤ (8 / 5 : ℝ) * x ^ ((1 : ℝ) / 9 + 5 * δ₀) := by positivity
    calc Ur ≤ (8 / 5 : ℝ) * Q₀ * x ^ ((1 : ℝ) / 9 + 5 * δ₀) := hUr_le
      _ = ((8 / 5 : ℝ) * x ^ ((1 : ℝ) / 9 + 5 * δ₀)) * Q₀ := by ring
      _ ≤ ((8 / 5 : ℝ) * x ^ ((1 : ℝ) / 9 + 5 * δ₀)) * (8 * Real.sqrt x) := mul_le_mul_of_nonneg_left hQ₀_x h0
      _ = (8 / 5 : ℝ) * 8 * (Real.sqrt x * x ^ ((1 : ℝ) / 9 + 5 * δ₀)) := by ring
  linarith [hU_le, hUr_x, hx_pow_le1]

lemma scsHigh_kb_lc_props
    {x : ℝ} {h : ℕ} (p : ScsSmoothBoxParams x h) (ry rz : Fin 3) (K_r L_r : ℝ)
    (hQ₀_pos : 0 < p.Q₀) (hB_pos : 0 < p.B) (hC_pos : 0 < p.C)
    (hKr_pos : 0 < K_r) (hLr_pos : 0 < L_r)
    (hT0_lo : (1 / 6 : ℝ) ≤ K_r * (scsSubCenter ry * p.B) / (L_r * (scsSubCenter rz * p.C)))
    (hT0_hi : K_r * (scsSubCenter ry * p.B) / (L_r * (scsSubCenter rz * p.C)) ≤ 6) :
    let B_r := scsSubCenter ry * p.B
    let C_r := scsSubCenter rz * p.C
    let F₀ := max (K_r * B_r / p.Q₀) (L_r * C_r / p.Q₀)
    let F₀_eff := 2 * F₀
    let F_tot := 2 * K_r
    let M_tot := 2 * L_r
    let c_lam := 2 * Real.pi * Real.sqrt (K_r * L_r) / p.Q₀
    let X_eval := 2 * Real.pi * Real.sqrt (F_tot * M_tot * (p.h₁ : ℝ) / (p.A * (p.j : ℝ))) / p.Q₀
    (F₀ / 6 ≤ K_r * B_r / p.Q₀ ∧ K_r * B_r / p.Q₀ ≤ F₀) ∧
    (F₀ / 6 ≤ L_r * C_r / p.Q₀ ∧ L_r * C_r / p.Q₀ ≤ F₀) ∧
    (p.Q₀ * F₀_eff / 64 ≤ 1 * F_tot * p.B) ∧
    (1 * F_tot * p.B ≤ 64 * p.Q₀ * F₀_eff) ∧
    (p.Q₀ * F₀_eff / 64 ≤ 1 * M_tot * p.C) ∧
    (1 * M_tot * p.C ≤ 64 * p.Q₀ * F₀_eff) ∧
    (F₀ ≤ c_lam * Real.sqrt (B_r * C_r)) ∧
    (c_lam * Real.sqrt (B_r * C_r) ≤ 2 * Real.pi * F₀) ∧
    (Real.sqrt (F_tot * M_tot * (p.h₁ : ℝ) / (p.A * (p.j : ℝ))) / (p.Q₀ / 1) ≤ X_eval) ∧
    (X_eval ≤ 64 * Real.sqrt (F_tot * M_tot * (p.h₁ : ℝ) / (p.A * (p.j : ℝ))) / (p.Q₀ / 1)) := by
  intro B_r C_r F₀ F₀_eff F_tot M_tot c_lam X_eval
  let h₁ := p.h₁
  change (1 / 6 : ℝ) ≤ K_r * B_r / (L_r * C_r) at hT0_lo
  change K_r * B_r / (L_r * C_r) ≤ 6 at hT0_hi
  have hBr_pos : 0 < B_r := mul_pos (scsSubCenter_pos ry) hB_pos
  have hCr_pos : 0 < C_r := mul_pos (scsSubCenter_pos rz) hC_pos
  have hF₀_pos : 0 < F₀ := lt_max_of_lt_left (div_pos (mul_pos hKr_pos hBr_pos) hQ₀_pos)
  have hKB_rng : F₀ / 6 ≤ K_r * B_r / p.Q₀ ∧ K_r * B_r / p.Q₀ ≤ F₀ := by
    refine ⟨?_, le_max_left _ _⟩
    have h1 : K_r * B_r / p.Q₀ ≤ F₀ := le_max_left _ _
    have h2 : L_r * C_r / p.Q₀ ≤ 6 * (K_r * B_r / p.Q₀) := by
      have h0 : L_r * C_r ≤ 6 * (K_r * B_r) := (div_le_iff₀ (by positivity : 0 < K_r * B_r)).mp (by
        have : L_r * C_r / (K_r * B_r) = (K_r * B_r / (L_r * C_r))⁻¹ := by rw [inv_div]
        rw [this]; exact (inv_le_comm₀ (by positivity) (by norm_num)).mpr (by simpa only [one_div] using hT0_lo))
      calc L_r * C_r / p.Q₀ ≤ (6 * (K_r * B_r)) / p.Q₀ := div_le_div_of_nonneg_right h0 hQ₀_pos.le
        _ = 6 * (K_r * B_r / p.Q₀) := by ring
    exact (div_le_iff₀ (by norm_num)).mpr (max_le (by linarith [div_pos (mul_pos hKr_pos hBr_pos) hQ₀_pos]) (by linarith))
  have hLC_rng : F₀ / 6 ≤ L_r * C_r / p.Q₀ ∧ L_r * C_r / p.Q₀ ≤ F₀ := by
    refine ⟨?_, le_max_right _ _⟩
    have h1 : K_r * B_r / p.Q₀ ≤ 6 * (L_r * C_r / p.Q₀) := by
      have h0 : K_r * B_r ≤ 6 * (L_r * C_r) := (div_le_iff₀ (by positivity)).mp hT0_hi
      calc K_r * B_r / p.Q₀ ≤ (6 * (L_r * C_r)) / p.Q₀ := div_le_div_of_nonneg_right h0 hQ₀_pos.le
        _ = 6 * (L_r * C_r / p.Q₀) := by ring
    exact (div_le_iff₀ (by norm_num)).mpr (max_le (by linarith) (by linarith [div_pos (mul_pos hLr_pos hCr_pos) hQ₀_pos]))
  have hKB_eff_lo : p.Q₀ * F₀_eff / 64 ≤ 1 * F_tot * p.B := by
    have h1 : B_r ≤ (8 / 5 : ℝ) * p.B := mul_le_mul_of_nonneg_right (scsSubCenter_le ry) hB_pos.le
    calc p.Q₀ * F₀_eff / 64 = (2 / 64 : ℝ) * p.Q₀ * F₀ := by dsimp only [F₀_eff]; ring
      _ ≤ (1 / 12 : ℝ) * p.Q₀ * (6 * (K_r * B_r / p.Q₀)) := by nlinarith [hKB_rng.1, hQ₀_pos]
      _ = (1 / 2 : ℝ) * K_r * B_r := by field_simp [hQ₀_pos.ne']; ring
      _ ≤ (1 / 2 : ℝ) * K_r * ((8 / 5 : ℝ) * p.B) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ 1 * F_tot * p.B := by dsimp only [F_tot]; nlinarith [mul_pos hKr_pos hB_pos]
  have hKB_eff_hi : 1 * F_tot * p.B ≤ 64 * p.Q₀ * F₀_eff := by
    have h1 : p.B ≤ (8 / 5 : ℝ) * B_r := by nlinarith [scsSubCenter_ge ry, hB_pos]
    calc 1 * F_tot * p.B = 2 * K_r * p.B := by dsimp only [F_tot]; ring
      _ ≤ 2 * K_r * ((8 / 5 : ℝ) * B_r) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (16 / 5 : ℝ) * p.Q₀ * (K_r * B_r / p.Q₀) := by field_simp [hQ₀_pos.ne']; ring
      _ ≤ (16 / 5 : ℝ) * p.Q₀ * F₀ := mul_le_mul_of_nonneg_left hKB_rng.2 (by positivity)
      _ ≤ 64 * p.Q₀ * F₀_eff := by dsimp only [F₀_eff]; nlinarith [mul_pos hQ₀_pos hF₀_pos]
  have hLC_eff_lo : p.Q₀ * F₀_eff / 64 ≤ 1 * M_tot * p.C := by
    have h1 : C_r ≤ (8 / 5 : ℝ) * p.C := mul_le_mul_of_nonneg_right (scsSubCenter_le rz) hC_pos.le
    calc p.Q₀ * F₀_eff / 64 = (2 / 64 : ℝ) * p.Q₀ * F₀ := by dsimp only [F₀_eff]; ring
      _ ≤ (1 / 12 : ℝ) * p.Q₀ * (6 * (L_r * C_r / p.Q₀)) := by nlinarith [hLC_rng.1, hQ₀_pos]
      _ = (1 / 2 : ℝ) * L_r * C_r := by field_simp [hQ₀_pos.ne']; ring
      _ ≤ (1 / 2 : ℝ) * L_r * ((8 / 5 : ℝ) * p.C) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ 1 * M_tot * p.C := by dsimp only [M_tot]; nlinarith [mul_pos hLr_pos hC_pos]
  have hLC_eff_hi : 1 * M_tot * p.C ≤ 64 * p.Q₀ * F₀_eff := by
    have h1 : p.C ≤ (8 / 5 : ℝ) * C_r := by nlinarith [scsSubCenter_ge rz, hC_pos]
    calc 1 * M_tot * p.C = 2 * L_r * p.C := by dsimp only [M_tot]; ring
      _ ≤ 2 * L_r * ((8 / 5 : ℝ) * C_r) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (16 / 5 : ℝ) * p.Q₀ * (L_r * C_r / p.Q₀) := by field_simp [hQ₀_pos.ne']; ring
      _ ≤ (16 / 5 : ℝ) * p.Q₀ * F₀ := mul_le_mul_of_nonneg_left hLC_rng.2 (by positivity)
      _ ≤ 64 * p.Q₀ * F₀_eff := by dsimp only [F₀_eff]; nlinarith [mul_pos hQ₀_pos hF₀_pos]
  let c_lam : ℝ := 2 * Real.pi * Real.sqrt (K_r * L_r) / p.Q₀
  have hc_lam_pos : 0 < c_lam := by dsimp only [c_lam]; positivity
  have hclam_lo : F₀ ≤ c_lam * Real.sqrt (B_r * C_r) := by
    have hsq : (F₀ / 6) ^ 2 ≤ (K_r * B_r / p.Q₀) * (L_r * C_r / p.Q₀) := by
      rw [sq]; exact mul_le_mul hKB_rng.1 hLC_rng.1 (by positivity) (by positivity)
    have hprod_eq : (K_r * B_r / p.Q₀) * (L_r * C_r / p.Q₀) =
        (Real.sqrt (K_r * L_r) * Real.sqrt (B_r * C_r) / p.Q₀) ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; ring
    have hsqrt_le : F₀ / 6 ≤ Real.sqrt (K_r * L_r) * Real.sqrt (B_r * C_r) / p.Q₀ := by
      rw [hprod_eq] at hsq
      nlinarith [hF₀_pos, show 0 < Real.sqrt (K_r * L_r) * Real.sqrt (B_r * C_r) / p.Q₀ by positivity]
    calc F₀ = 6 * (F₀ / 6) := by ring
      _ ≤ 2 * Real.pi * (Real.sqrt (K_r * L_r) * Real.sqrt (B_r * C_r) / p.Q₀) :=
          mul_le_mul (by linarith [Real.pi_gt_three]) hsqrt_le (by positivity) (by positivity)
      _ = c_lam * Real.sqrt (B_r * C_r) := by dsimp only [c_lam]; ring
  have hclam_hi : c_lam * Real.sqrt (B_r * C_r) ≤ 2 * Real.pi * F₀ := by
    have hsq : (K_r * B_r / p.Q₀) * (L_r * C_r / p.Q₀) ≤ F₀ ^ 2 := by
      nlinarith [hKB_rng.2, hLC_rng.2, hF₀_pos]
    have hprod_eq : (K_r * B_r / p.Q₀) * (L_r * C_r / p.Q₀) =
        (Real.sqrt (K_r * L_r) * Real.sqrt (B_r * C_r) / p.Q₀) ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; ring
    have hsqrt_le : Real.sqrt (K_r * L_r) * Real.sqrt (B_r * C_r) / p.Q₀ ≤ F₀ := by
      rw [hprod_eq] at hsq
      nlinarith [hF₀_pos, show 0 < Real.sqrt (K_r * L_r) * Real.sqrt (B_r * C_r) / p.Q₀ by positivity]
    calc c_lam * Real.sqrt (B_r * C_r) = 2 * Real.pi * (Real.sqrt (K_r * L_r) * Real.sqrt (B_r * C_r) / p.Q₀) := by
          dsimp only [c_lam]; ring
      _ ≤ 2 * Real.pi * F₀ := mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
  have hX_lo_base : Real.sqrt (F_tot * M_tot * (h₁ : ℝ) / (p.A * (p.j : ℝ))) / (p.Q₀ / 1) ≤ X_eval := by
    dsimp only [X_eval]; rw [div_one]
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_left (Real.sqrt_nonneg _)
      (by linarith [Real.pi_gt_three])) hQ₀_pos.le
  have hX_hi_base : X_eval ≤ 64 * Real.sqrt (F_tot * M_tot * (h₁ : ℝ) / (p.A * (p.j : ℝ))) / (p.Q₀ / 1) := by
    dsimp only [X_eval]; rw [div_one]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four])
      (Real.sqrt_nonneg _)) hQ₀_pos.le

  exact ⟨hKB_rng, hLC_rng, hKB_eff_lo, hKB_eff_hi, hLC_eff_lo, hLC_eff_hi, hclam_lo, hclam_hi, hX_lo_base, hX_hi_base⟩
lemma scsHigh_logX_bd {x δ : ℝ} {h : ℕ} (p : ScsSmoothBoxParams x h)
    (K_r L_r : ℝ)
    (hx_ge18 : (2 : ℝ) ^ 18 ≤ x) (hδ : 0 < δ)
    (hA_pos : 0 < p.A) (hB_ge1 : 1 ≤ p.B) (hC_ge1 : 1 ≤ p.C)
    (hQ₀_pos : 0 < p.Q₀) (hQ₀_x : p.Q₀ ≤ 8 * Real.sqrt x)
    (hj_pos : 0 < (p.j : ℝ)) (hgj_ge1 : (1 : ℝ) ≤ ((p.g * p.j : ℕ) : ℝ))
    (hh₁_pos_nat : 1 ≤ p.h₁)
    (hF_tot_ge : 1 ≤ 2 * K_r) (hM_tot_ge : 1 ≤ 2 * L_r)
    (hX_eval_le : 2 * Real.pi * Real.sqrt ((2 * K_r) * (2 * L_r) * (p.h₁ : ℝ) / (p.A * (p.j : ℝ))) / p.Q₀ ≤ Real.exp (-8)) :
    let F_tot := 2 * K_r
    let M_tot := 2 * L_r
    let h₁ := p.h₁
    let X_eval := 2 * Real.pi * Real.sqrt (F_tot * M_tot * (h₁ : ℝ) / (p.A * (p.j : ℝ))) / p.Q₀
    1 + |Real.log X_eval| ≤ 2 * (1 + 1 / δ) * x ^ δ := by
  intro F_tot M_tot h₁ X_eval
  have hx_pos : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hX_eval_pos : 0 < X_eval := by
    dsimp only [X_eval, F_tot, M_tot]
    have hh₁_pos : (0 : ℝ) < (h₁ : ℝ) := by exact_mod_cast hh₁_pos_nat
    have hK_pos : 0 < 2 * K_r := lt_of_lt_of_le zero_lt_one hF_tot_ge
    have hL_pos : 0 < 2 * L_r := lt_of_lt_of_le zero_lt_one hM_tot_ge
    positivity
  have hX_lb : x ^ (-2 : ℝ) ≤ X_eval := by
    have hF1 : 1 ≤ F_tot * M_tot * (h₁ : ℝ) :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hF_tot_ge hM_tot_ge) (by exact_mod_cast hh₁_pos_nat)
    have hAj : p.A * (p.j : ℝ) ≤ 16 * x := by
      have h1 : p.A * (p.j : ℝ) ≤ p.A * p.B * p.C * ((p.g * p.j : ℕ) : ℝ) := by
        have hg1 : (1 : ℝ) ≤ (p.g : ℝ) := by exact_mod_cast p.hg_pos
        push_cast
        calc p.A * (p.j : ℝ) = p.A * 1 * 1 * (1 * (p.j : ℝ)) := by ring
          _ ≤ p.A * p.B * p.C * ((p.g : ℝ) * (p.j : ℝ)) :=
              mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hB_ge1 hA_pos.le) hC_ge1 zero_le_one (by positivity))
                (mul_le_mul_of_nonneg_right hg1 hj_pos.le) (by positivity) (by positivity)
      refine h1.trans ?_
      calc (p.A * p.B * p.C) * ((p.g * p.j : ℕ) : ℝ) ≤ (16 * (x / ((p.g * p.j : ℕ) : ℝ))) * ((p.g * p.j : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right p.hABC_hi (by positivity)
        _ = 16 * x := by field_simp [(by linarith only [hgj_ge1] : ((p.g * p.j : ℕ) : ℝ) ≠ 0)]
    have hsq : Real.sqrt (1 / (16 * x)) ≤ Real.sqrt (F_tot * M_tot * (h₁ : ℝ) / (p.A * (p.j : ℝ))) :=
      Real.sqrt_le_sqrt (div_le_div₀ (by positivity) hF1 (by positivity) hAj)
    have hX1 : 2 * Real.pi * Real.sqrt (1 / (16 * x)) / (8 * Real.sqrt x) ≤ X_eval := by
      dsimp only [X_eval]
      exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hsq (by positivity)) hQ₀_pos hQ₀_x
    have hX2 : (3 / (16 * x)) ≤ 2 * Real.pi * Real.sqrt (1 / (16 * x)) / (8 * Real.sqrt x) := by
      rw [Real.sqrt_div (by norm_num), Real.sqrt_one, show (16 * x : ℝ) = 4 ^ 2 * x by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
      have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have hrew : 2 * Real.pi * (1 / (4 * Real.sqrt x)) / (8 * Real.sqrt x) =
          Real.pi / (16 * (Real.sqrt x * Real.sqrt x)) := by ring
      rw [hrew, Real.mul_self_sqrt hx_pos.le]
      rw [show (4 : ℝ) ^ 2 * x = 16 * x by ring]
      exact div_le_div_of_nonneg_right hpi3.le (mul_nonneg (by norm_num) hx_pos.le)
    have hx_inv : x ^ (-2 : ℝ) ≤ 3 / (16 * x) := by
      rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hx_pos.le, Real.rpow_natCast,
        inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hx_ge18]
    exact hx_inv.trans (hX2.trans hX1)
  have hneg : |Real.log X_eval| ≤ 2 * Real.log x := by
    have hX_le1 : X_eval ≤ 1 := hX_eval_le.trans (Real.exp_le_one_iff.mpr (by norm_num))
    rw [abs_of_nonpos (Real.log_nonpos hX_eval_pos.le hX_le1)]
    have h1 := Real.log_le_log (Real.rpow_pos_of_pos hx_pos (-2 : ℝ)) hX_lb
    rw [Real.log_rpow hx_pos] at h1
    linarith
  have hlog1 := one_add_log_le_rpow hx1 hδ
  have hx_rpow_1 : 1 ≤ x ^ δ := Real.one_le_rpow hx1 hδ.le
  have hpos : 0 ≤ Real.log x := Real.log_nonneg hx1
  calc 1 + |Real.log X_eval| ≤ 2 * (1 + Real.log x) := by linarith
    _ ≤ 2 * ((1 + 1 / δ) * x ^ δ) := by linarith [hlog1]
    _ = 2 * (1 + 1 / δ) * x ^ δ := by ring

def scsHighKlVal (j r₃ h₁' : ℕ) (ε : ℤ) (p_idx : ℕ × ℕ × ℕ × ℕ) : ℂ :=
  let a := p_idx.1; let k' := p_idx.2.1; let l' := p_idx.2.2.1; let c := p_idx.2.2.2
  if hc : (a * j * r₃).Coprime c ∧ c ≠ 0 then
    have : NeZero c := ⟨hc.2⟩
    kloostermanSum c (h₁' : ZMod c)
      ((↑(ZMod.unitOfCoprime (a * j * r₃) hc.1)⁻¹ : ZMod c) * ((ε : ZMod c) * ((k' * l' : ℕ) : ZMod c)))
  else 0

def scsHighPrefK {x : ℝ} {h : ℕ} (p : ScsSmoothBoxParams x h)
    (rk rl : Fin 3) (d r_k r_l r₃ h₁' : ℕ) (ε : ℤ)
    (K_r L_r F_orig M_orig X_eval : ℝ)
    (f_wq f_ry f_rz f_D : ℝ → ℂ)
    (p_idx : ℕ × ℕ × ℕ × ℕ) (q4 : ℝ × ℝ × ℝ × ℝ) : ℂ :=
  let a := p_idx.1; let k' := p_idx.2.1; let l' := p_idx.2.2.1; let c := p_idx.2.2.2
  let μ := q4.1; let η_y := q4.2.1; let η_z := q4.2.2.1; let ξ_D := q4.2.2.2
  let q' := d * r_k * r_l * r₃ * c
  let q_geom : ℝ := (c : ℝ) * Real.sqrt ((a * p.j * r₃ : ℕ) : ℝ)
  let w_geom : ℝ := 4 * Real.pi * Real.sqrt ((h₁' : ℝ) * ((k' * l' : ℕ) : ℝ)) / q_geom
  let u_geom : ℝ := (1 / 2 : ℝ) * Real.log (((d * r_k * k' : ℕ) : ℝ) / K_r) +
    (1 / 2 : ℝ) * Real.log (((d * r_l * l' : ℕ) : ℝ) / L_r) +
    (1 / 2 : ℝ) * Real.log (p.A / (a : ℝ)) - Real.log ((q' : ℝ) / p.Q₀)
  (𝓕 f_wq μ * 𝓕 f_ry η_y * 𝓕 f_rz η_z * 𝓕 f_D ξ_D) *
    (((Real.sqrt (p.A * (p.j : ℝ)) / (p.Q₀ * Real.sqrt (r₃ : ℝ)) : ℝ) : ℂ) *
      ((scsDyadW0 ((a : ℝ) / p.A) : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((Real.pi * (μ - ξ_D + η_y + η_z) * Real.log (p.A / (a : ℝ)) : ℝ) : ℂ)) *
      ((scsSubW rk (((d * r_k * k' : ℕ) : ℝ) / K_r) * ((k' : ℝ) / F_orig) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((Real.pi * (μ - ξ_D - η_y + η_z) * Real.log ((k' : ℝ) / F_orig) : ℝ) : ℂ)) *
      ((scsSubW rl (((d * r_l * l' : ℕ) : ℝ) / L_r) * ((l' : ℝ) / M_orig) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((Real.pi * (μ - ξ_D + η_y - η_z) * Real.log ((l' : ℝ) / M_orig) : ℝ) : ℂ)) *
      ((scsBumpLog 7 (Real.log (w_geom / X_eval)) : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((2 * Real.pi * (ξ_D - μ) * u_geom : ℝ) : ℂ)) *
      (Real.exp u_geom : ℂ) * ((q_geom : ℂ)⁻¹) * scsHighKlVal p.j r₃ h₁' ε p_idx)

def scsHighG4 {x : ℝ} {h : ℕ} (p : ScsSmoothBoxParams x h)
    (rk rl : Fin 3) (d r_k r_l r₃ h₁' : ℕ) (ε : ℤ)
    (K_r L_r F_orig M_orig B_r C_r T₀ V_a V_b X_eval c_lam sgn : ℝ)
    (f_wq f_ry f_rz f_D : ℝ → ℂ)
    (p_idx : ℕ × ℕ × ℕ × ℕ) (q4 : ℝ × ℝ × ℝ × ℝ) : ℂ :=
  let a := p_idx.1; let k' := p_idx.2.1; let l' := p_idx.2.2.1; let c := p_idx.2.2.2
  let η_y := q4.2.1; let η_z := q4.2.2.1; let ξ_D := q4.2.2.2
  let q' := d * r_k * r_l * r₃ * c
  let u_geom : ℝ := (1 / 2 : ℝ) * Real.log (((d * r_k * k' : ℕ) : ℝ) / K_r) +
    (1 / 2 : ℝ) * Real.log (((d * r_l * l' : ℕ) : ℝ) / L_r) +
    (1 / 2 : ℝ) * Real.log (p.A / (a : ℝ)) - Real.log ((q' : ℝ) / p.Q₀)
  let γ_v : ℝ := η_y + η_z + 2 * ξ_D
  let γ_t : ℝ := 2 * Real.pi * (η_y - η_z)
  let W_t : ℝ → ℂ := fun t => ((scsBumpPos (T₀ / 8) (8 * T₀) t : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((γ_t * Real.log (t / T₀) : ℝ) : ℂ)) * ((t⁻¹ : ℝ) : ℂ)
  scsHighPrefK p rk rl d r_k r_l r₃ h₁' ε K_r L_r F_orig M_orig X_eval f_wq f_ry f_rz f_D p_idx q4 *
    ∫ v' in V_a..V_b, scsIBPFv p.A B_r C_r p.Z₀ p.P γ_v v' *
      scsG0 W_t sgn (c_lam * Real.sqrt v' * Real.exp u_geom) *
      Complex.exp (Complex.I * ((sgn * 2 * (c_lam * Real.sqrt v') * Real.exp u_geom : ℝ) : ℂ))

lemma scsHigh_kl_eq_rv {x : ℝ} {h : ℕ} (p : ScsSmoothBoxParams x h)
    (d r_k r_l r₃ : ℕ) (K_r L_r : ℝ)
    (hA_pos : 0 < p.A) (hj_pos : 0 < (p.j : ℝ)) (hQ₀_pos : 0 < p.Q₀)
    (hKr_pos : 0 < K_r) (hLr_pos : 0 < L_r)
    (hh₁_pos_nat : 1 ≤ p.h₁) (hd_pos : 1 ≤ d) (hrk_pos : 1 ≤ r_k) (hrl_pos : 1 ≤ r_l) (hr₃_pos : 1 ≤ r₃)
    (hrkl3_dvd : r_k * r_l * r₃ ∣ p.h₁)
    {a k' l' c : ℕ} (ha1 : 1 ≤ a) (hk'1 : 1 ≤ k') (hl'1 : 1 ≤ l') (hc1 : 1 ≤ c) :
    let h₁' := p.h₁ / (r_k * r_l * r₃)
    let F_orig := K_r / ((d * r_k : ℕ) : ℝ)
    let M_orig := L_r / ((d * r_l : ℕ) : ℝ)
    let X_eval := 2 * Real.pi * Real.sqrt ((2 * K_r) * (2 * L_r) * (p.h₁ : ℝ) / (p.A * (p.j : ℝ))) / p.Q₀
    let q' := d * r_k * r_l * r₃ * c
    let q_geom : ℝ := (c : ℝ) * Real.sqrt ((a * p.j * r₃ : ℕ) : ℝ)
    let w_geom : ℝ := 4 * Real.pi * Real.sqrt ((h₁' : ℝ) * ((k' * l' : ℕ) : ℝ)) / q_geom
    let u_geom : ℝ := (1 / 2 : ℝ) * Real.log (((d * r_k * k' : ℕ) : ℝ) / K_r) +
      (1 / 2 : ℝ) * Real.log (((d * r_l * l' : ℕ) : ℝ) / L_r) +
      (1 / 2 : ℝ) * Real.log (p.A / (a : ℝ)) - Real.log ((q' : ℝ) / p.Q₀)
    ((r_k * r_l * d : ℕ) : ℂ) * ((q' : ℂ) ^ 2)⁻¹ * ((p.A / (a : ℝ) : ℝ) : ℂ) =
      ((Real.sqrt (p.A * (p.j : ℝ)) / (p.Q₀ * Real.sqrt (r₃ : ℝ)) : ℝ) : ℂ) *
        ((((k' : ℝ) / F_orig) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        ((((l' : ℝ) / M_orig) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        ((Real.exp u_geom : ℝ) : ℂ) * ((q_geom : ℝ) : ℂ)⁻¹ ∧
    Real.log (w_geom / X_eval) = u_geom ∧
    Real.log ((q' : ℝ) / p.Q₀) =
      -u_geom + (1 / 2 : ℝ) * Real.log ((k' : ℝ) / F_orig) +
        (1 / 2 : ℝ) * Real.log ((l' : ℝ) / M_orig) -
        (1 / 2 : ℝ) * Real.log ((a : ℝ) / p.A) := by
  intro h₁' F_orig M_orig X_eval q' q_geom w_geom u_geom
  let h₁ := p.h₁
  let F_tot := 2 * K_r
  let M_tot := 2 * L_r
  have hF_orig_pos : 0 < F_orig := div_pos hKr_pos (by exact_mod_cast Nat.mul_pos hd_pos hrk_pos)
  have hM_orig_pos : 0 < M_orig := div_pos hLr_pos (by exact_mod_cast Nat.mul_pos hd_pos hrl_pos)
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
  have hw_ratio := scs_low_osc_w_geom_ratio_exact hA_pos hj_pos hQ₀_pos hKr_pos hLr_pos
    hh₁_pos_nat hd_pos hrk_pos hrl_pos hr₃_pos ha1 hk'1 hl'1 hc1 hrkl3_dvd
  have hk_ratio : (((d * r_k * k' : ℕ) : ℝ) / K_r) = (k' : ℝ) / F_orig := by
    dsimp only [F_orig]; push_cast; field_simp [hKr_pos.ne', (by positivity : (d : ℝ) ≠ 0), (by positivity : (r_k : ℝ) ≠ 0)]
  have hl_ratio : (((d * r_l * l' : ℕ) : ℝ) / L_r) = (l' : ℝ) / M_orig := by
    dsimp only [M_orig]; push_cast; field_simp [hLr_pos.ne', (by positivity : (d : ℝ) ≠ 0), (by positivity : (r_l : ℝ) ≠ 0)]
  have hh₁'_pos : 0 < h₁' := Nat.div_pos (Nat.le_of_dvd hh₁_pos_nat hrkl3_dvd) (by positivity)
  have ha_nat : 0 < a := ha1
  have hk_nat : 0 < k' := hk'1
  have hl_nat : 0 < l' := hl'1
  have hc_nat : 0 < c := hc1
  have hj_nat : 0 < p.j := p.hj_pos
  have hw_pos : 0 < 4 * Real.pi * Real.sqrt ((h₁' : ℝ) * ((k' * l' : ℕ) : ℝ)) /
      ((c : ℝ) * Real.sqrt ((a * p.j * r₃ : ℕ) : ℝ)) := by positivity
  have hq'_pos : (0 : ℝ) < ((d * r_k * r_l * r₃ * c : ℕ) : ℝ) := by positivity
  have hw_arg_eq : 4 * Real.pi * Real.sqrt ((h₁' : ℝ) * ((k' * l' : ℕ) : ℝ)) /
      ((c : ℝ) * Real.sqrt ((a * p.j * r₃ : ℕ) : ℝ)) / X_eval =
      Real.exp ((1 / 2 : ℝ) * Real.log (((d * r_k * k' : ℕ) : ℝ) / K_r) +
        (1 / 2 : ℝ) * Real.log (((d * r_l * l' : ℕ) : ℝ) / L_r) +
        (1 / 2 : ℝ) * Real.log (p.A / (a : ℝ)) - Real.log (((d * r_k * r_l * r₃ * c : ℕ) : ℝ) / p.Q₀)) := by
    have h1 : (4 * Real.pi * Real.sqrt ((h₁' : ℝ) * ((k' * l' : ℕ) : ℝ)) /
        ((c : ℝ) * Real.sqrt ((a * p.j * r₃ : ℕ) : ℝ)) / X_eval) =
        (p.Q₀ / ((d * r_k * r_l * r₃ * c : ℕ) : ℝ)) *
          Real.sqrt (((d * r_k * k' : ℕ) : ℝ) / K_r) *
          Real.sqrt (((d * r_l * l' : ℕ) : ℝ) / L_r) * Real.sqrt (p.A / (a : ℝ)) := by
      convert hw_ratio using 2; push_cast; rfl
    rw [h1, sub_eq_add_neg, add_assoc, add_assoc, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_neg,
      show Real.exp ((1 / 2 : ℝ) * Real.log (((d * r_k * k' : ℕ) : ℝ) / K_r)) =
        Real.sqrt (((d * r_k * k' : ℕ) : ℝ) / K_r) by
        rw [mul_comm, ← Real.rpow_def_of_pos (by positivity), ← Real.sqrt_eq_rpow],
      show Real.exp ((1 / 2 : ℝ) * Real.log (((d * r_l * l' : ℕ) : ℝ) / L_r)) =
        Real.sqrt (((d * r_l * l' : ℕ) : ℝ) / L_r) by
        rw [mul_comm, ← Real.rpow_def_of_pos (by positivity), ← Real.sqrt_eq_rpow],
      show Real.exp ((1 / 2 : ℝ) * Real.log (p.A / (a : ℝ))) = Real.sqrt (p.A / (a : ℝ)) by
        rw [mul_comm, ← Real.rpow_def_of_pos (by positivity), ← Real.sqrt_eq_rpow],
      Real.exp_log (div_pos hq'_pos hQ₀_pos)]
    field_simp [hQ₀_pos.ne', hq'_pos.ne']
  have hu_log : Real.log (4 * Real.pi * Real.sqrt ((h₁' : ℝ) * ((k' * l' : ℕ) : ℝ)) /
      ((c : ℝ) * Real.sqrt ((a * p.j * r₃ : ℕ) : ℝ)) / X_eval) =
      (1 / 2 : ℝ) * Real.log (((d * r_k * k' : ℕ) : ℝ) / K_r) +
        (1 / 2 : ℝ) * Real.log (((d * r_l * l' : ℕ) : ℝ) / L_r) +
        (1 / 2 : ℝ) * Real.log (p.A / (a : ℝ)) - Real.log (((d * r_k * r_l * r₃ * c : ℕ) : ℝ) / p.Q₀) := by
    rw [hw_arg_eq, Real.log_exp]
  have hu_exp : Real.exp ((1 / 2 : ℝ) * Real.log (((d * r_k * k' : ℕ) : ℝ) / K_r) +
        (1 / 2 : ℝ) * Real.log (((d * r_l * l' : ℕ) : ℝ) / L_r) +
        (1 / 2 : ℝ) * Real.log (p.A / (a : ℝ)) - Real.log (((d * r_k * r_l * r₃ * c : ℕ) : ℝ) / p.Q₀)) =
      (p.Q₀ / ((d * r_k * r_l * r₃ * c : ℕ) : ℝ)) *
        Real.sqrt ((k' : ℝ) / F_orig) * Real.sqrt ((l' : ℝ) / M_orig) * Real.sqrt (p.A / (a : ℝ)) := by
    rw [← hw_arg_eq, ← hk_ratio, ← hl_ratio]
    convert hw_ratio using 2; push_cast; rfl
  have hlogq : Real.log (((d * r_k * r_l * r₃ * c : ℕ) : ℝ) / p.Q₀) =
      -((1 / 2 : ℝ) * Real.log (((d * r_k * k' : ℕ) : ℝ) / K_r) +
        (1 / 2 : ℝ) * Real.log (((d * r_l * l' : ℕ) : ℝ) / L_r) +
        (1 / 2 : ℝ) * Real.log (p.A / (a : ℝ)) - Real.log (((d * r_k * r_l * r₃ * c : ℕ) : ℝ) / p.Q₀)) +
      (1 / 2 : ℝ) * Real.log ((k' : ℝ) / F_orig) +
      (1 / 2 : ℝ) * Real.log ((l' : ℝ) / M_orig) - (1 / 2 : ℝ) * Real.log ((a : ℝ) / p.A) := by
    rw [← hk_ratio, ← hl_ratio, show p.A / (a : ℝ) = ((a : ℝ) / p.A)⁻¹ by rw [inv_div], Real.log_inv]; ring
  refine ⟨?_, hu_log, hlogq⟩
  have hek : ((k' : ℝ) / F_orig) ^ (-(1 / 2 : ℝ)) = (Real.sqrt ((k' : ℝ) / F_orig))⁻¹ := by
    rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
  have hel : ((l' : ℝ) / M_orig) ^ (-(1 / 2 : ℝ)) = (Real.sqrt ((l' : ℝ) / M_orig))⁻¹ := by
    rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
  rw [hek, hel, hu_exp]
  simp only [← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
  congr 1
  dsimp only [q', q_geom]
  have hsq1 : Real.sqrt (p.A * (p.j : ℝ)) * Real.sqrt (p.A / (a : ℝ)) /
      (Real.sqrt (r₃ : ℝ) * Real.sqrt ((a * p.j * r₃ : ℕ) : ℝ)) = p.A / ((a : ℝ) * (r₃ : ℝ)) := by
    have hsq : (Real.sqrt (p.A * (p.j : ℝ)) * Real.sqrt (p.A / (a : ℝ)) /
        (Real.sqrt (r₃ : ℝ) * Real.sqrt ((a * p.j * r₃ : ℕ) : ℝ))) ^ 2 =
        (p.A / ((a : ℝ) * (r₃ : ℝ))) ^ 2 := by
      simp only [div_pow, mul_pow]; repeat rw [Real.sq_sqrt (by positivity)]
      push_cast; field_simp [hA_pos.ne', ha_pos.ne', hj_pos.ne', (by positivity : (r₃ : ℝ) ≠ 0)]
    exact (pow_left_inj₀ (by positivity) (by positivity) (by norm_num : 2 ≠ 0)).mp hsq
  have hsk_ne : Real.sqrt ((k' : ℝ) / F_orig) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsl_ne : Real.sqrt ((l' : ℝ) / M_orig) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  calc ((r_k * r_l * d : ℕ) : ℝ) * (((d * r_k * r_l * r₃ * c : ℕ) : ℝ) ^ 2)⁻¹ * (p.A / (a : ℝ))
      = (p.A / ((a : ℝ) * (r₃ : ℝ))) / (((d * r_k * r_l * r₃ * c : ℕ) : ℝ) * (c : ℝ)) := by
        push_cast; field_simp [ha_pos.ne', (by positivity : (r₃ : ℝ) ≠ 0), (by positivity : (d : ℝ) ≠ 0),
          (by positivity : (r_k : ℝ) ≠ 0), (by positivity : (r_l : ℝ) ≠ 0), (by positivity : (c : ℝ) ≠ 0)]
    _ = _ := by
        rw [← hsq1]; push_cast
        field_simp [hQ₀_pos.ne', ha_pos.ne', hj_pos.ne', hsk_ne, hsl_ne,
          (by positivity : (r₃ : ℝ) ≠ 0), (by positivity : (d : ℝ) ≠ 0),
          (by positivity : (r_k : ℝ) ≠ 0), (by positivity : (r_l : ℝ) ≠ 0),
          (by positivity : (c : ℝ) ≠ 0), (by positivity : Real.sqrt (r₃ : ℝ) ≠ 0),
          (by positivity : Real.sqrt ((a * p.j * r₃ : ℕ) : ℝ) ≠ 0)]
lemma scsHigh_prefk_cont {x : ℝ} {h : ℕ} (p : ScsSmoothBoxParams x h)
    (rk rl : Fin 3) (d r_k r_l r₃ h₁' : ℕ) (ε : ℤ)
    (K_r L_r F_orig M_orig X_eval : ℝ)
    (f_wq f_ry f_rz f_D : ℝ → ℂ)
    (hf_wq_cont : Continuous (𝓕 f_wq)) (hry_c : Continuous (𝓕 f_ry))
    (hrz_c : Continuous (𝓕 f_rz)) (hD_c : Continuous (𝓕 f_D))
    (p_idx : ℕ × ℕ × ℕ × ℕ) :
    Continuous (scsHighPrefK p rk rl d r_k r_l r₃ h₁' ε K_r L_r F_orig M_orig X_eval f_wq f_ry f_rz f_D p_idx) := by
  change Continuous (fun q4 => scsHighPrefK p rk rl d r_k r_l r₃ h₁' ε K_r L_r F_orig M_orig X_eval f_wq f_ry f_rz f_D p_idx q4)
  dsimp only [scsHighPrefK]
  have c1 : Continuous (fun q4 : ℝ × ℝ × ℝ × ℝ => q4.1) := continuous_fst
  have c2 : Continuous (fun q4 : ℝ × ℝ × ℝ × ℝ => q4.2.1) := continuous_snd.fst
  have c3 : Continuous (fun q4 : ℝ × ℝ × ℝ × ℝ => q4.2.2.1) := continuous_snd.snd.fst
  have c4 : Continuous (fun q4 : ℝ × ℝ × ℝ × ℝ => q4.2.2.2) := continuous_snd.snd.snd
  have cf : Continuous (fun q4 : ℝ × ℝ × ℝ × ℝ =>
      𝓕 f_wq q4.1 * 𝓕 f_ry q4.2.1 * 𝓕 f_rz q4.2.2.1 * 𝓕 f_D q4.2.2.2) :=
    (((hf_wq_cont.comp c1).mul (hry_c.comp c2)).mul (hrz_c.comp c3)).mul (hD_c.comp c4)
  refine cf.mul ?_
  exact ((((((((((continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul
    (Complex.continuous_ofReal.comp (((continuous_const.mul (((c1.sub c4).add c2).add c3))).mul continuous_const))))).mul
    continuous_const).mul
    (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (((continuous_const.mul (((c1.sub c4).sub c2).add c3))).mul continuous_const))))).mul
    continuous_const).mul
    (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (((continuous_const.mul (((c1.sub c4).add c2).sub c3))).mul continuous_const))))).mul
    continuous_const).mul
    (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      ((continuous_const.mul (c4.sub c1)).mul continuous_const))))).mul continuous_const).mul continuous_const).mul continuous_const)

set_option maxHeartbeats 1600000 in
lemma scsHigh_g4_cont {x : ℝ} {h : ℕ} (p : ScsSmoothBoxParams x h)
    (rk rl : Fin 3) (d r_k r_l r₃ h₁' : ℕ) (ε : ℤ)
    (K_r L_r F_orig M_orig B_r C_r T₀ V_a V_b X_eval c_lam sgn : ℝ)
    (f_wq f_ry f_rz f_D : ℝ → ℂ)
    (hf_wq_cont : Continuous (𝓕 f_wq)) (hry_c : Continuous (𝓕 f_ry))
    (hrz_c : Continuous (𝓕 f_rz)) (hD_c : Continuous (𝓕 f_D))
    (hBCr_pos : 0 < B_r * C_r) (hT0_pos : 0 < T₀)
    (hVa_pos : 0 < V_a) (hV_le : V_a ≤ V_b)
    (p_idx : ℕ × ℕ × ℕ × ℕ) :
    Continuous (scsHighG4 p rk rl d r_k r_l r₃ h₁' ε K_r L_r F_orig M_orig B_r C_r T₀ V_a V_b X_eval c_lam sgn f_wq f_ry f_rz f_D p_idx) := by
  let a := p_idx.1; let k' := p_idx.2.1; let l' := p_idx.2.2.1; let c := p_idx.2.2.2
  let q' := d * r_k * r_l * r₃ * c
  let u_geom : ℝ := (1 / 2 : ℝ) * Real.log (((d * r_k * k' : ℕ) : ℝ) / K_r) +
    (1 / 2 : ℝ) * Real.log (((d * r_l * l' : ℕ) : ℝ) / L_r) +
    (1 / 2 : ℝ) * Real.log (p.A / (a : ℝ)) - Real.log ((q' : ℝ) / p.Q₀)
  let g4_safe : ℝ × ℝ × ℝ × ℝ → ℂ := fun q4 =>
    let η_y := q4.2.1; let η_z := q4.2.2.1; let ξ_D := q4.2.2.2
    let γ_v : ℝ := η_y + η_z + 2 * ξ_D
    let γ_t : ℝ := 2 * Real.pi * (η_y - η_z)
    let W_t_s : ℝ → ℂ := fun t => ((scsBumpPos (T₀ / 8) (8 * T₀) t : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((γ_t * Real.log (max (1 / 200 : ℝ) t / T₀) : ℝ) : ℂ)) *
      (((max (1 / 200 : ℝ) t)⁻¹ : ℝ) : ℂ)
    scsHighPrefK p rk rl d r_k r_l r₃ h₁' ε K_r L_r F_orig M_orig X_eval f_wq f_ry f_rz f_D p_idx q4 *
      ∫ v' in V_a..V_b,
        ((scsBumpPos (B_r * C_r / 16) (16 * B_r * C_r) v' * scsCutP p.P (p.A * v' / p.Z₀) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((Real.pi * γ_v * Real.log (max (V_a / 2) v' / (B_r * C_r)) : ℝ) : ℂ)) *
          (∫ t in (1 / 100 : ℝ)..(100 : ℝ), W_t_s t *
            Complex.exp (Complex.I * ((sgn * (c_lam * Real.sqrt (max (V_a / 2) v') * Real.exp u_geom) *
              (t - 1) ^ 2 / max (1 / 200 : ℝ) t : ℝ) : ℂ))) *
          Complex.exp (Complex.I * ((sgn * 2 * (c_lam * Real.sqrt (max (V_a / 2) v')) * Real.exp u_geom : ℝ) : ℂ))
  have hg4_eq : ∀ q4, scsHighG4 p rk rl d r_k r_l r₃ h₁' ε K_r L_r F_orig M_orig B_r C_r T₀ V_a V_b X_eval c_lam sgn f_wq f_ry f_rz f_D p_idx q4 = g4_safe q4 := fun q4 => by
    dsimp only [scsHighG4, g4_safe]
    refine congrArg (scsHighPrefK p rk rl d r_k r_l r₃ h₁' ε K_r L_r F_orig M_orig X_eval f_wq f_ry f_rz f_D p_idx q4 * ·) ?_
    dsimp only [a, k', l', c, q', u_geom]
    refine intervalIntegral.integral_congr fun v' hv' => ?_
    rw [Set.uIcc_of_le hV_le] at hv'
    have hv_m : max (V_a / 2) v' = v' := max_eq_right (by linarith [hv'.1, hVa_pos])
    rw [hv_m]; unfold scsIBPFv scsG0
    refine congrArg (· * _) (congrArg (_ * ·) (intervalIntegral.integral_congr fun t ht => ?_))
    rw [Set.uIcc_of_le (by norm_num : (1 / 100 : ℝ) ≤ 100)] at ht
    have ht_m : max (1 / 200 : ℝ) t = t := max_eq_right (by linarith [ht.1])
    rw [ht_m]
  have hg4_s_cont : Continuous g4_safe := by
    have c_pref := scsHigh_prefk_cont p rk rl d r_k r_l r₃ h₁' ε K_r L_r F_orig M_orig X_eval f_wq f_ry f_rz f_D hf_wq_cont hry_c hrz_c hD_c p_idx
    let F_vt : ((ℝ × ℝ × ℝ × ℝ) × ℝ) → ℝ → ℂ := fun p5 t =>
      ((scsBumpPos (B_r * C_r / 16) (16 * B_r * C_r) p5.2 * scsCutP p.P (p.A * p5.2 / p.Z₀) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((Real.pi * (p5.1.2.1 + p5.1.2.2.1 + 2 * p5.1.2.2.2) *
          Real.log (max (V_a / 2) p5.2 / (B_r * C_r)) : ℝ) : ℂ)) *
        (((scsBumpPos (T₀ / 8) (8 * T₀) t : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((2 * Real.pi * (p5.1.2.1 - p5.1.2.2.1) *
            Real.log (max (1 / 200 : ℝ) t / T₀) : ℝ) : ℂ)) * (((max (1 / 200 : ℝ) t)⁻¹ : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((sgn * (c_lam * Real.sqrt (max (V_a / 2) p5.2) * Real.exp u_geom) *
            (t - 1) ^ 2 / max (1 / 200 : ℝ) t : ℝ) : ℂ))) *
        Complex.exp (Complex.I * ((sgn * 2 * (c_lam * Real.sqrt (max (V_a / 2) p5.2)) * Real.exp u_geom : ℝ) : ℂ))
    have c_vt : Continuous (Function.uncurry F_vt) := by
      have q_v : Continuous (fun p6 : ((ℝ × ℝ × ℝ × ℝ) × ℝ) × ℝ => p6.1.2) := continuous_fst.snd
      have q_t : Continuous (fun p6 : ((ℝ × ℝ × ℝ × ℝ) × ℝ) × ℝ => p6.2) := continuous_snd
      have q_e1 : Continuous (fun p6 : ((ℝ × ℝ × ℝ × ℝ) × ℝ) × ℝ => p6.1.1.2.1) := continuous_fst.fst.snd.fst
      have q_e2 : Continuous (fun p6 : ((ℝ × ℝ × ℝ × ℝ) × ℝ) × ℝ => p6.1.1.2.2.1) := continuous_fst.fst.snd.snd.fst
      have q_D : Continuous (fun p6 : ((ℝ × ℝ × ℝ × ℝ) × ℝ) × ℝ => p6.1.1.2.2.2) := continuous_fst.fst.snd.snd.snd
      have hv_pos_c : Continuous (fun p6 : ((ℝ × ℝ × ℝ × ℝ) × ℝ) × ℝ => max (V_a / 2) p6.1.2) :=
        continuous_const.max q_v
      have ht_pos_c : Continuous (fun p6 : ((ℝ × ℝ × ℝ × ℝ) × ℝ) × ℝ => max (1 / 200 : ℝ) p6.2) :=
        continuous_const.max q_t
      have ht_inv_c : Continuous (fun p6 : ((ℝ × ℝ × ℝ × ℝ) × ℝ) × ℝ => (max (1 / 200 : ℝ) p6.2)⁻¹) :=
        ht_pos_c.inv₀ fun _ => (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 200) (le_max_left _ _)).ne'
      have hlog_v : Continuous (fun p6 : ((ℝ × ℝ × ℝ × ℝ) × ℝ) × ℝ => Real.log (max (V_a / 2) p6.1.2 / (B_r * C_r))) :=
        (hv_pos_c.div_const _).log fun _ => (div_pos (lt_of_lt_of_le (by positivity) (le_max_left _ _)) hBCr_pos).ne'
      have hlog_t : Continuous (fun p6 : ((ℝ × ℝ × ℝ × ℝ) × ℝ) × ℝ => Real.log (max (1 / 200 : ℝ) p6.2 / T₀)) :=
        (ht_pos_c.div_const _).log fun _ => (div_pos (lt_of_lt_of_le (by norm_num) (le_max_left _ _)) hT0_pos).ne'
      have h_exp_ofReal : ∀ {f : ((ℝ × ℝ × ℝ × ℝ) × ℝ) × ℝ → ℝ},
          Continuous f → Continuous (fun p6 => Complex.exp (Complex.I * ((f p6 : ℝ) : ℂ))) := fun hf =>
        Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp hf).const_mul Complex.I)
      have hph_v := h_exp_ofReal ((((q_e1.add q_e2).add (q_D.const_mul 2)).const_mul Real.pi).mul hlog_v)
      have hph_t := h_exp_ofReal (((q_e1.sub q_e2).const_mul (2 * Real.pi)).mul hlog_t)
      have hph_osc := h_exp_ofReal (((((hv_pos_c.sqrt.const_mul c_lam).mul_const (Real.exp u_geom)).const_mul sgn).mul
        ((q_t.sub (continuous_const (y := (1 : ℝ)))).pow 2)).div ht_pos_c fun _ =>
          (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 200) (le_max_left _ _)).ne')
      have hph_0 := h_exp_ofReal (((hv_pos_c.sqrt.const_mul c_lam).const_mul (sgn * 2)).mul_const (Real.exp u_geom))
      have hbv := Complex.continuous_ofReal.comp (((scsBumpPos_contDiff (B_r * C_r / 16) (16 * B_r * C_r)).continuous.comp q_v).mul
        ((scsCutP_contDiff p.P).continuous.comp ((q_v.const_mul p.A).div_const p.Z₀)))
      have hbt := Complex.continuous_ofReal.comp ((scsBumpPos_contDiff (T₀ / 8) (8 * T₀)).continuous.comp q_t)
      dsimp only [Function.uncurry, F_vt]
      exact ((hbv.mul hph_v).mul (((hbt.mul hph_t).mul (Complex.continuous_ofReal.comp ht_inv_c)).mul hph_osc)).mul hph_0
    have hc_t : Continuous (fun p5 : (ℝ × ℝ × ℝ × ℝ) × ℝ =>
        ((scsBumpPos (B_r * C_r / 16) (16 * B_r * C_r) p5.2 * scsCutP p.P (p.A * p5.2 / p.Z₀) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((Real.pi * (p5.1.2.1 + p5.1.2.2.1 + 2 * p5.1.2.2.2) *
            Real.log (max (V_a / 2) p5.2 / (B_r * C_r)) : ℝ) : ℂ)) *
          (∫ t in (1 / 100 : ℝ)..(100 : ℝ),
            ((scsBumpPos (T₀ / 8) (8 * T₀) t : ℝ) : ℂ) *
              Complex.exp (Complex.I * ((2 * Real.pi * (p5.1.2.1 - p5.1.2.2.1) *
                Real.log (max (1 / 200 : ℝ) t / T₀) : ℝ) : ℂ)) * (((max (1 / 200 : ℝ) t)⁻¹ : ℝ) : ℂ) *
              Complex.exp (Complex.I * ((sgn * (c_lam * Real.sqrt (max (V_a / 2) p5.2) * Real.exp u_geom) *
                (t - 1) ^ 2 / max (1 / 200 : ℝ) t : ℝ) : ℂ))) *
          Complex.exp (Complex.I * ((sgn * 2 * (c_lam * Real.sqrt (max (V_a / 2) p5.2)) * Real.exp u_geom : ℝ) : ℂ))) := by
      have ht_int_c := continuous_intervalIntegral_of_continuous (by norm_num : (1 / 100 : ℝ) ≤ 100) c_vt
      exact ht_int_c.congr fun p5 => by
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_mul_const]
    exact c_pref.mul (continuous_intervalIntegral_of_continuous hV_le hc_t)
  exact hg4_s_cont.congr fun q4 => (hg4_eq q4).symm

end Bfi47Scs
