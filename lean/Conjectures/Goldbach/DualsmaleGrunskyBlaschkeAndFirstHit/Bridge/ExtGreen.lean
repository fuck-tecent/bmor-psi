import Mathlib
import Conjectures.Goldbach.DualsmaleGrunskyBlaschkeAndFirstHit.Bridge.Foundations
import Conjectures.Goldbach.DualsmaleGrunskyBlaschkeAndFirstHit.Bridge.RiemannMap
import Conjectures.Goldbach.DualsmaleGrunskyBlaschkeAndFirstHit.Bridge.Reflection

/-
Copyright (C) Dave Goel 2026–now.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Adapted from v1.11, lean/DualSmale/Proofs/MixedGrunsky.lean.
This version selects dependencies, reorganizes declarations and updates them for version 4.36.
-/

noncomputable section

namespace DualSmale.Proofs
open DualSmale Polynomial Filter Set MeasureTheory
open scoped Topology BigOperators Classical

set_option maxHeartbeats 1600000 in
lemma exterior_green_radial_lower {d : ℕ} (hd : 2 ≤ d) {P : ℂ[X]} (hdeg : P.natDegree = d)
    {w₀ z : ℂ} {r : ℝ} (hr : 0 < r)
    {Ur : Set ℂ} (_hUr_sub : Ur ⊆ {u : ℂ | ‖P.eval u - w₀‖ < r})
    (hUr_front : ∀ b ∈ frontier Ur, ‖P.eval b - w₀‖ = r)
    {g : ℂ → ℂ} (hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hg_inj : InjOn g (Metric.ball 0 1)) (hg0 : g 0 = 0)
    (hψ_bij : BijOn (fun w => z + (g w)⁻¹) (Metric.ball 0 1 \ {0}) (closure Ur)ᶜ) :
    ∀ w ∈ Metric.ball (0 : ℂ) 1, w ≠ 0 →
      ‖w‖ ^ d * (‖P.eval (z + (g w)⁻¹) - w₀‖ / r) ≤ 1 := by
  set ψ : ℂ → ℂ := fun w => z + (g w)⁻¹
  let F0 : ℂ → ℂ := fun w => w ^ d * ((P.eval (ψ w) - w₀) / (r : ℂ))
  have hg'_ne : deriv g 0 ≠ 0 :=
    deriv_ne_zero_of_injOn Metric.isOpen_ball hg_diff hg_inj 0 (Metric.mem_ball_self zero_lt_one)
  have hF0_diff : DifferentiableOn ℂ F0 (Metric.ball 0 1 \ {0}) := by
    intro w hw
    have hgw_ne : g w ≠ 0 := fun h0 => hw.2 (hg_inj hw.1 (Metric.mem_ball_self zero_lt_one) (h0.trans hg0.symm))
    have hψ_d : DifferentiableAt ℂ ψ w :=
      (differentiableAt_const z).add ((hg_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hw.1)).inv hgw_ne)
    exact ((differentiableAt_id.pow d).mul
      (((P.differentiableAt.comp w hψ_d).sub (differentiableAt_const w₀)).div_const (r : ℂ))).differentiableWithinAt
  -- `F0` is bounded near `0` because `g w ~ g'(0) w` and `deg P = d`, so `0` is a removable singularity!
  have hF0_bdd0 : ∃ δ > 0, ∃ M : ℝ, ∀ w ∈ Metric.ball (0 : ℂ) δ, w ≠ 0 → ‖F0 w‖ ≤ M := by
    have hsl : Tendsto (fun w : ℂ => g w / w) (𝓝[≠] 0) (𝓝 (deriv g 0)) := by
      have h1 := hasDerivAt_iff_tendsto_slope_zero.mp
        (hg_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))).hasDerivAt
      refine h1.congr' (Filter.eventually_of_mem self_mem_nhdsWithin (fun w hw => ?_))
      simp [hg0, div_eq_inv_mul]
    have hev_lb : ∀ᶠ w : ℂ in 𝓝[≠] 0, ‖deriv g 0‖ / 2 ≤ ‖g w / w‖ :=
      ((continuous_norm.tendsto _).comp hsl).eventually (Ici_mem_nhds (half_lt_self (norm_pos_iff.mpr hg'_ne)))
    obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.eventually_nhds_iff_ball.mp (eventually_nhdsWithin_iff.mp hev_lb)
    set δ : ℝ := min δ₁ (1 / 2)
    have hδ_pos : 0 < δ := lt_min hδ₁ (by norm_num)
    -- Bound `‖w^d * P(z + (g w)⁻¹)‖` using `‖w / g w‖ ≤ 2 / ‖g' 0‖`
    set c₀ : ℝ := 2 / ‖deriv g 0‖
    set MP : ℝ := ∑ j ∈ Finset.range (d + 1), ‖P.coeff j‖ * (‖z‖ + c₀) ^ j
    refine ⟨δ, hδ_pos, (MP + ‖w₀‖) / r, ?_⟩
    intro w hw hw_ne
    have hw_1 : ‖w‖ ≤ 1 := by
      have := Metric.ball_subset_ball (min_le_right _ _) hw
      rw [Metric.mem_ball, dist_zero_right] at this; linarith
    have hgw_lb : ‖deriv g 0‖ / 2 ≤ ‖g w / w‖ :=
      hball₁ w (Metric.ball_subset_ball (min_le_left _ _) hw) hw_ne
    have hw_g_le : ‖w * (g w)⁻¹‖ ≤ c₀ := by
      rw [norm_mul, norm_inv]
      have hgw_pos : 0 < ‖g w‖ := by
        have h1 : 0 < ‖g w / w‖ := lt_of_lt_of_le (half_pos (norm_pos_iff.mpr hg'_ne)) hgw_lb
        rw [norm_div] at h1
        exact pos_of_mul_pos_left (by rw [div_eq_mul_inv] at h1; exact h1) (inv_nonneg.mpr (norm_nonneg w))
      rw [norm_div] at hgw_lb
      have h1 := (le_div_iff₀ (norm_pos_iff.mpr hw_ne)).mp hgw_lb
      dsimp [c₀]
      rw [← div_eq_mul_inv, div_le_div_iff₀ hgw_pos (norm_pos_iff.mpr hg'_ne)]
      linarith
    have hsum : P.eval (ψ w) = ∑ j ∈ Finset.range (d + 1), P.coeff j * (ψ w) ^ j :=
      Polynomial.eval_eq_sum_range' (p := P) (by omega) (ψ w)
    have hwdP : ‖w ^ d * P.eval (ψ w)‖ ≤ MP := by
      rw [hsum, Finset.mul_sum]
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun j hj => ?_))
      have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hpow_split : w ^ d * (P.coeff j * (ψ w) ^ j) = P.coeff j * w ^ (d - j) * (w * ψ w) ^ j := by
        conv_lhs => rw [← Nat.sub_add_cancel hjd, pow_add]
        rw [mul_pow]; ring
      rw [hpow_split, norm_mul, norm_mul, norm_pow, norm_pow]
      have hw_dj : ‖w‖ ^ (d - j) ≤ 1 := pow_le_one₀ (norm_nonneg w) hw_1
      have hwψ : ‖w * ψ w‖ ≤ ‖z‖ + c₀ := by
        dsimp [ψ]; rw [mul_add]
        calc
          ‖w * z + w * (g w)⁻¹‖ ≤ ‖w * z‖ + ‖w * (g w)⁻¹‖ := norm_add_le _ _
          _ = ‖w‖ * ‖z‖ + ‖w * (g w)⁻¹‖ := by rw [norm_mul]
          _ ≤ 1 * ‖z‖ + c₀ := add_le_add (mul_le_mul_of_nonneg_right hw_1 (norm_nonneg z)) hw_g_le
          _ = ‖z‖ + c₀ := by ring
      calc
        ‖P.coeff j‖ * ‖w‖ ^ (d - j) * ‖w * ψ w‖ ^ j
            ≤ ‖P.coeff j‖ * 1 * (‖z‖ + c₀) ^ j :=
              mul_le_mul (mul_le_mul_of_nonneg_left hw_dj (norm_nonneg _))
                (pow_le_pow_left₀ (norm_nonneg _) hwψ j) (pow_nonneg (norm_nonneg _) j)
                (mul_nonneg (norm_nonneg _) zero_le_one)
        _ = ‖P.coeff j‖ * (‖z‖ + c₀) ^ j := by ring
    dsimp [F0]
    rw [← mul_div_assoc, norm_div, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr), mul_sub]
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hr)
    calc
      ‖w ^ d * P.eval (ψ w) - w ^ d * w₀‖ ≤ ‖w ^ d * P.eval (ψ w)‖ + ‖w ^ d * w₀‖ := norm_sub_le _ _
      _ ≤ MP + ‖w₀‖ := by
            refine add_le_add hwdP ?_
            rw [norm_mul, norm_pow]
            exact mul_le_of_le_one_left (norm_nonneg w₀) (pow_le_one₀ (norm_nonneg w) hw_1)
  obtain ⟨δ, hδ_pos, M0, hM0⟩ := hF0_bdd0
  have hF0_zero : F0 0 = 0 := by dsimp [F0]; rw [zero_pow (by omega), zero_mul]
  have hF0_lo : (fun w => F0 w - F0 0) =o[𝓝[≠] (0 : ℂ)] fun w : ℂ => (w - 0)⁻¹ := by
    simp only [hF0_zero, sub_zero]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hrad : 0 < min δ (c / (max M0 0 + 1)) := lt_min hδ_pos (div_pos hc (by linarith [le_max_right M0 0]))
    refine Filter.eventually_of_mem (inter_mem_nhdsWithin _ (Metric.ball_mem_nhds 0 hrad)) ?_
    rintro w ⟨hw_ne, hw_ball⟩
    have hw_δ : w ∈ Metric.ball (0 : ℂ) δ := Metric.ball_subset_ball (min_le_left _ _) hw_ball
    have hw_c : ‖w‖ < c / (max M0 0 + 1) := by
      have := Metric.ball_subset_ball (min_le_right _ _) hw_ball
      simpa [Metric.mem_ball, dist_zero_right] using this
    have h1 := (lt_div_iff₀ (by linarith [le_max_right M0 0])).mp hw_c
    rw [norm_inv, ← div_eq_mul_inv, le_div_iff₀ (norm_pos_iff.mpr hw_ne)]
    have hle := le_trans (hM0 w hw_δ hw_ne) (le_max_left M0 0)
    nlinarith [le_max_right M0 0, norm_nonneg w]
  let F : ℂ → ℂ := Function.update F0 0 (limUnder (𝓝[≠] (0 : ℂ)) F0)
  have hF_diff : DifferentiableOn ℂ F (Metric.ball 0 1) := by
    have h1 := Complex.differentiableOn_update_limUnder_insert_of_isLittleO
      (s := Metric.ball (0 : ℂ) 1 \ {0}) (c := 0)
      (by
        rw [mem_nhdsWithin]
        exact ⟨Metric.ball 0 1, Metric.isOpen_ball, Metric.mem_ball_self zero_lt_one, fun x hx => ⟨hx.1, hx.2⟩⟩)
      hF0_diff hF0_lo
    rwa [Set.insert_sdiff_self_of_mem (Metric.mem_ball_self zero_lt_one)] at h1
  -- Show `limsup_{‖w‖ → 1⁻} ‖F w‖ ≤ 1`: for every `ε > 0`, `∃ R₀ < 1`, `∀ w ∈ ball 0 1, R₀ ≤ ‖w‖ → ‖F w‖ ≤ 1 + ε`!
  have hbdry_limsup : ∀ ε : ℝ, 0 < ε → ∃ R₀ : ℝ, 0 < R₀ ∧ R₀ < 1 ∧
      ∀ w ∈ Metric.ball (0 : ℂ) 1, R₀ ≤ ‖w‖ → ‖F w‖ ≤ 1 + ε := by
    intro ε hε
    by_contra hno
    push Not at hno
    have hseq : ∀ n : ℕ, ∃ w ∈ Metric.ball (0 : ℂ) 1, 1 - 1 / ((n : ℝ) + 2) ≤ ‖w‖ ∧ 1 + ε < ‖F w‖ := by
      intro n
      have hpos : (0 : ℝ) < 1 - 1 / ((n : ℝ) + 2) := by
        have : 1 / ((n : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
        linarith
      have hlt1 : 1 - 1 / ((n : ℝ) + 2) < 1 := by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]
      exact hno _ hpos hlt1
    choose w hw_ball hw_ge hw_gt using hseq
    -- `g (w n)` is bounded away from `0` (since `w n ∉ ball 0 (1/2)` and `g` is injective with `g 0 = 0`)!
    have hgw_lb : ∃ η > 0, ∀ n : ℕ, η ≤ ‖g (w n)‖ := by
      have hg_open : IsOpen (g '' Metric.ball (0 : ℂ) (1 / 2)) := by
        have hnot_c : ¬ ∃ c : ℂ, ∀ u ∈ Metric.ball (0 : ℂ) 1, g u = c := by
          rintro ⟨c, hc⟩
          have h1 := (hc 0 (Metric.mem_ball_self zero_lt_one)).trans
            (hc (1 / 2) (by rw [Metric.mem_ball, dist_zero_right]; norm_num)).symm
          have := hg_inj (Metric.mem_ball_self zero_lt_one)
            (by rw [Metric.mem_ball, dist_zero_right]; norm_num) h1
          norm_num at this
        exact ((hg_diff.analyticOnNhd Metric.isOpen_ball).is_constant_or_isOpen
          (convex_ball (0 : ℂ) 1).isPreconnected).resolve_left hnot_c
          (Metric.ball 0 (1 / 2)) (Metric.ball_subset_ball (by norm_num)) Metric.isOpen_ball
      obtain ⟨η, hη, hball_η⟩ := Metric.isOpen_iff.mp hg_open 0 ⟨0, Metric.mem_ball_self (by norm_num), hg0⟩
      refine ⟨η, hη, fun n => ?_⟩
      by_contra hlt
      push Not at hlt
      obtain ⟨u, hu, hgu⟩ := hball_η (by simpa [Metric.mem_ball, dist_zero_right] using hlt)
      have hu1 : u ∈ Metric.ball (0 : ℂ) 1 := Metric.ball_subset_ball (by norm_num) hu
      have heq := hg_inj hu1 (hw_ball n) hgu
      have hu_lt : ‖w n‖ < 1 / 2 := by rw [← heq]; simpa [Metric.mem_ball, dist_zero_right] using hu
      have hge_half : 1 / 2 ≤ 1 - 1 / ((n : ℝ) + 2) := by
        have : 1 / ((n : ℝ) + 2) ≤ 1 / 2 :=
          div_le_div_of_nonneg_left zero_le_one zero_lt_two (by linarith [Nat.cast_nonneg (α := ℝ) n])
        linarith
      linarith [hw_ge n]
    obtain ⟨η, hη, hgw_η⟩ := hgw_lb
    have hψ_bdd : ∀ n : ℕ, ψ (w n) ∈ Metric.closedBall z η⁻¹ := fun n => by
      rw [Metric.mem_closedBall, dist_eq_norm]
      dsimp [ψ]; rw [add_sub_cancel_left, norm_inv]
      exact inv_anti₀ hη (hgw_η n)
    obtain ⟨b, _, φ, hφ_mono, hφ_lim⟩ := (isCompact_closedBall z η⁻¹).tendsto_subseq hψ_bdd
    -- `b` cannot lie in the open set `(closure Ur)ᶜ`, because `ψ⁻¹` is continuous on `(closure Ur)ᶜ`
    -- and would send `ψ (w (φ k)) → b` to `w (φ k) → ψ⁻¹ b ∈ ball 0 1`, contradicting `‖w (φ k)‖ → 1`!
    have hb_cl : b ∈ closure Ur := by
      by_contra hb_out
      have hψ_open : IsOpen (Metric.ball (0 : ℂ) 1 \ {0}) := Metric.isOpen_ball.sdiff isClosed_singleton
      have hψ_diff : DifferentiableOn ℂ ψ (Metric.ball 0 1 \ {0}) := by
        intro u hu
        have hgu : g u ≠ 0 := fun h0 => hu.2 (hg_inj hu.1 (Metric.mem_ball_self zero_lt_one) (h0.trans hg0.symm))
        exact ((differentiableAt_const z).add ((hg_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hu.1)).inv hgu)).differentiableWithinAt
      have hinv := differentiableOn_invFunOn_of_bijOn hψ_open isClosed_closure.isOpen_compl hψ_diff hψ_bij
      set ψinv := Function.invFunOn ψ (Metric.ball 0 1 \ {0})
      have hlim_w : Tendsto (fun k => w (φ k)) atTop (𝓝 (ψinv b)) := by
        have h1 : Tendsto (fun k => ψinv (ψ (w (φ k)))) atTop (𝓝 (ψinv b)) :=
          ((hinv.1.differentiableAt (isClosed_closure.isOpen_compl.mem_nhds hb_out)).continuousAt.tendsto).comp hφ_lim
        refine h1.congr (fun k => ?_)
        have hne : w (φ k) ≠ 0 := by
          have hge_half : (1 / 2 : ℝ) ≤ ‖w (φ k)‖ := by
            have : 1 / ((φ k : ℝ) + 2) ≤ 1 / 2 :=
              div_le_div_of_nonneg_left zero_le_one zero_lt_two (by linarith [Nat.cast_nonneg (α := ℝ) (φ k)])
            linarith [hw_ge (φ k)]
          exact norm_pos_iff.mp (by linarith)
        exact hinv.2.1 (w (φ k)) ⟨hw_ball (φ k), hne⟩
      have hnorm_lim1 : Tendsto (fun k => ‖w (φ k)‖) atTop (𝓝 ‖ψinv b‖) :=
        (continuous_norm.tendsto _).comp hlim_w
      have hnorm_lim2 : Tendsto (fun k => ‖w (φ k)‖) atTop (𝓝 1) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds
          (fun k => hw_ge (φ k)) (fun k => le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hw_ball (φ k)))
        have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
          have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
          refine h1.congr (fun n => by push_cast; ring_nf)
        simpa [sub_zero] using tendsto_const_nhds.sub (h0.comp hφ_mono.tendsto_atTop)
      have hnorm_eq : ‖ψinv b‖ = 1 := tendsto_nhds_unique hnorm_lim1 hnorm_lim2
      have hmem := (hinv.2.2.2 b hb_out).1
      rw [Metric.mem_ball, dist_zero_right, hnorm_eq] at hmem
      exact lt_irrefl 1 hmem
    have hb_front : b ∈ frontier Ur := by
      refine ⟨hb_cl, ?_⟩
      intro hb_int
      have hmem_compl : ∀ k : ℕ, ψ (w (φ k)) ∈ (closure Ur)ᶜ := fun k => by
        have hne : w (φ k) ≠ 0 := by
          have : 1 / ((φ k : ℝ) + 2) ≤ 1 / 2 :=
            div_le_div_of_nonneg_left zero_le_one zero_lt_two (by linarith [Nat.cast_nonneg (α := ℝ) (φ k)])
          exact norm_pos_iff.mp (by linarith [hw_ge (φ k)])
        exact hψ_bij.mapsTo ⟨hw_ball (φ k), hne⟩
      obtain ⟨k, hk⟩ := (hφ_lim.eventually (isOpen_interior.mem_nhds hb_int)).exists
      exact hmem_compl k (subset_closure (interior_subset hk))
    have hPb : ‖P.eval b - w₀‖ = r := hUr_front b hb_front
    have hF_lim : Tendsto (fun k => ‖F (w (φ k))‖) atTop (𝓝 1) := by
      have hnorm_w : Tendsto (fun k => ‖w (φ k)‖) atTop (𝓝 1) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds
          (fun k => hw_ge (φ k)) (fun k => le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hw_ball (φ k)))
        have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
          have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
          refine h1.congr (fun n => by push_cast; ring_nf)
        simpa [sub_zero] using tendsto_const_nhds.sub (h0.comp hφ_mono.tendsto_atTop)
      have hP_lim : Tendsto (fun k => ‖P.eval (ψ (w (φ k))) - w₀‖) atTop (𝓝 r) := by
        have h1 := ((P.continuous.sub (continuous_const (y := w₀))).norm.tendsto b).comp hφ_lim
        simpa only [Function.comp_def, Pi.sub_apply, hPb] using h1
      have hprod := (hnorm_w.pow d).mul (hP_lim.div_const r)
      have hval : (1 : ℝ) ^ d * (r / r) = 1 := by rw [one_pow, div_self (ne_of_gt hr), mul_one]
      rw [hval] at hprod
      refine hprod.congr (fun k => ?_)
      have hne : w (φ k) ≠ 0 := by
        have : 1 / ((φ k : ℝ) + 2) ≤ 1 / 2 :=
          div_le_div_of_nonneg_left zero_le_one zero_lt_two (by linarith [Nat.cast_nonneg (α := ℝ) (φ k)])
        exact norm_pos_iff.mp (by linarith [hw_ge (φ k)])
      rw [show F (w (φ k)) = F0 (w (φ k)) from Function.update_of_ne hne _ _]
      dsimp [F0]
      rw [norm_mul, norm_pow, norm_div, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr)]
    have hge_lim : 1 + ε ≤ 1 := ge_of_tendsto hF_lim (Filter.Eventually.of_forall (fun k => le_of_lt (hw_gt (φ k))))
    linarith
  -- Apply Maximum Modulus Principle on `ball 0 R` for `R ∈ (max R₀ ‖w‖, 1)` and let `ε ↓ 0`!
  intro w hw hw_ne
  have hle_eps : ∀ ε : ℝ, 0 < ε → ‖F w‖ ≤ 1 + ε := by
    intro ε hε
    obtain ⟨R₀, _, hR₀1, hR₀_le⟩ := hbdry_limsup ε hε
    set R : ℝ := (max R₀ ‖w‖ + 1) / 2
    have hw_lt1 : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw
    have hR_lt1 : R < 1 := by dsimp [R]; linarith [max_lt hR₀1 hw_lt1]
    have hR_gt_R₀ : R₀ < R := by dsimp [R]; linarith [le_max_left R₀ ‖w‖, max_lt hR₀1 hw_lt1]
    have hR_gt_w : ‖w‖ < R := by dsimp [R]; linarith [le_max_right R₀ ‖w‖, max_lt hR₀1 hw_lt1]
    have hdiff_R : DiffContOnCl ℂ F (Metric.ball 0 R) :=
      (hF_diff.mono (Metric.closedBall_subset_ball hR_lt1)).mono Metric.closure_ball_subset_closedBall
        |>.diffContOnCl
    refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hdiff_R ?_
      (subset_closure (by simpa [Metric.mem_ball, dist_zero_right] using hR_gt_w))
    intro u hu
    have hu_sph : u ∈ Metric.sphere (0 : ℂ) R := Metric.frontier_ball_subset_sphere hu
    have hu_norm : ‖u‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hu_sph
    exact hR₀_le u (by rw [Metric.mem_ball, dist_zero_right, hu_norm]; exact hR_lt1) (by linarith)
  have hFw_le : ‖F w‖ ≤ 1 := by
    by_contra hgt; push Not at hgt
    have := hle_eps ((‖F w‖ - 1) / 2) (by linarith)
    linarith
  rw [show F w = F0 w from Function.update_of_ne hw_ne _ _] at hFw_le
  simpa [F0, norm_mul, norm_pow, norm_div, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr)] using hFw_le

set_option maxHeartbeats 1600000 in
lemma cor_2_2_gs_semicircle_identity
    {P : ℂ[X]} {v : ℂ} (hv : 0 < ‖v‖) {s : ℝ} (hs_pos : 0 < s)
    {Us : Set ℂ}
    (hUs_comp : ∃ p₀ ∈ P.eval ⁻¹' tangentDisc v s, Us = connectedComponentIn (P.eval ⁻¹' tangentDisc v s) p₀)
    (hUs_open : IsOpen Us) (hUs_sub : Us ⊆ P.eval ⁻¹' tangentDisc v s)
    {ξ : ℂ → ℂ} (_hξ_diff : DifferentiableOn ℂ ξ Us) (hξ_bij : BijOn ξ Us {w : ℂ | 0 < w.re})
    (hξ_asymp : Tendsto (fun w => ((s : ℂ) * v / P.eval w - (1 / 2 : ℂ)) / ξ w) (𝓝[Us] 0) (𝓝 1))
    {z : ℂ} (hz : z ∈ Us) (hz_ne0 : z ≠ 0)
    {loc : ℂ → ℂ} {δ₀ δ₁ : ℝ} (_hδ₀ : 0 < δ₀)
    (hloc_diff : DifferentiableOn ℂ loc (Metric.ball 0 δ₀)) (hloc0 : loc 0 = 0)
    (hloc_inv : ∀ w ∈ Metric.ball (0 : ℂ) δ₀, P.eval (loc w) = w)
    (hloc_Us : ∀ t : ℝ, 0 < t → t * ‖v‖ < δ₀ → t < 2 * s → loc ((t : ℂ) * v) ∈ Us)
    (hloc_cont0 : ContinuousAt loc 0)
    (hloc_away_z : ∀ ⦃x : ℂ⦄, dist x 0 < δ₁ → dist (loc x) (loc 0) < ‖z‖ / 2)
    {η r₀ : ℝ} (hη_pos : 0 < η) (hη_lt : η ≤ 1 / 4) (hr₀_lt : r₀ < s * ‖v‖)
    (harg_small : ∀ (r : ℝ) (u : ℂ), r₀ ≤ r → r ≤ s * ‖v‖ → u ∈ Metric.closedBall (0 : ℂ) η →
      (s : ℂ) * v + (r : ℂ) * ((-v / (‖v‖ : ℂ)) * ((1 - u) / (1 + u))) ∈ Metric.ball (0 : ℂ) (min δ₀ δ₁))
    {rot : ℂ} (hrot_norm : ‖rot‖ = 1)
    (hφs_norm_lt1 : ∀ w ∈ Us, ‖rot * ((ξ w - ξ z) / (ξ w + star (ξ z)))‖ < 1)
    (hφs_diff : DifferentiableOn ℂ (fun w => rot * ((ξ w - ξ z) / (ξ w + star (ξ z)))) Us)
    (hφs_bij : BijOn (fun w => rot * ((ξ w - ξ z) / (ξ w + star (ξ z)))) Us (Metric.ball 0 1))
    (hφs_z : rot * ((ξ z - ξ z) / (ξ z + star (ξ z))) = 0) :
    4 * (ξ z).re = (2 / (Real.pi * η)) *
      ∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
        Real.cos θ * (if 0 < (((η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re then
          -Real.log ‖rot * ((ξ (loc ((s : ℂ) * v + ((s * ‖v‖ : ℝ) : ℂ) *
            ((-v / (‖v‖ : ℂ)) * ((1 - ((η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) /
              (1 + ((η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))))))) - ξ z) /
            (ξ (loc ((s : ℂ) * v + ((s * ‖v‖ : ℝ) : ℂ) *
            ((-v / (‖v‖ : ℂ)) * ((1 - ((η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) /
              (1 + ((η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))))))) + star (ξ z)))‖ else 0) := by
  set ρ : ℝ := ‖v‖
  have hsρ_pos : 0 < s * ρ := mul_pos hs_pos hv
  set ζ₀ : ℂ := -v / (ρ : ℂ)
  have hζ₀_norm : ‖ζ₀‖ = 1 := by
    dsimp [ζ₀]; rw [norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hv), div_self (ne_of_gt hv)]
  have hζ₀_mul_ρ : (ρ : ℂ) * ζ₀ = -v := by
    dsimp [ζ₀]; field_simp [show (ρ : ℂ) ≠ 0 by exact_mod_cast ne_of_gt hv]
  let M : ℂ → ℂ := fun u => ζ₀ * ((1 - u) / (1 + u))
  have hM_cont (u : ℂ) (hu : u ∈ Metric.closedBall (0 : ℂ) η) : ContinuousAt M u := by
    have hden : 1 + u ≠ 0 := by
      intro h0
      have hu_eq : u = -1 := eq_neg_of_add_eq_zero_right (by simpa only [add_comm] using h0)
      have hu_norm : ‖u‖ ≤ η := by simpa only [Metric.mem_closedBall, dist_zero_right] using hu
      rw [hu_eq, norm_neg, norm_one] at hu_norm
      linarith
    have hnum_c : ContinuousAt (fun w : ℂ => 1 - w) u := by fun_prop
    have hden_c : ContinuousAt (fun w : ℂ => 1 + w) u := by fun_prop
    exact continuousAt_const.mul (hnum_c.div hden_c hden)
  have hM_norm_lt1 : ∀ u : ℂ, 0 < u.re → ‖M u‖ < 1 := by
    intro u hu; dsimp [M]; rw [norm_mul, hζ₀_norm, one_mul, norm_div]
    have hden_pos : 0 < ‖1 + u‖ := norm_pos_iff.mpr (by
      intro h0; have := congr_arg Complex.re h0; simp at this; linarith)
    rw [div_lt_one hden_pos]
    have hsq : ‖1 - u‖ ^ 2 < ‖1 + u‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
        Complex.one_re, Complex.one_im]; nlinarith
    nlinarith [norm_nonneg (1 - u), norm_nonneg (1 + u)]
  have hM0 : M 0 = ζ₀ := by simp [M]
  have hsv_add : (s : ℂ) * v + ((s * ρ : ℝ) : ℂ) * ζ₀ = 0 := by
    push_cast; rw [mul_assoc, hζ₀_mul_ρ]; ring
  let wr : ℝ → ℂ → ℂ := fun r u => loc ((s : ℂ) * v + (r : ℂ) * M u)
  let φs : ℂ → ℂ := fun w => rot * ((ξ w - ξ z) / (ξ w + star (ξ z)))
  let gs : ℂ → ℝ := fun u => if 0 < u.re then -Real.log ‖φs (wr (s * ρ) u)‖ else 0
  have hξz_re : 0 < (ξ z).re := hξ_bij.mapsTo hz
  -- Exact radial derivative of `gs` at `0⁺`: `gs t / t → 4 * (ξ z).re`!
  have hgs_deriv : Tendsto (fun t : ℝ => gs (t : ℂ) / t) (𝓝[>] 0) (𝓝 (4 * (ξ z).re)) := by
    -- Along `u = t > 0` (`t < η`): `wr (s ρ) t = loc (s v * (2 t / (1 + t))) ∈ Us`,
    -- `W(wr (s ρ) t) = (1 + t) / (2 t) - 1/2 = 1 / (2 t)`, so `t * ξ(wr (s ρ) t) → 1 / 2`!
    have hwr_Us : ∀ᶠ t : ℝ in 𝓝[>] 0, wr (s * ρ) (t : ℂ) ∈ Us ∧ P.eval (wr (s * ρ) (t : ℂ)) =
        (((2 * t / (1 + t) : ℝ) : ℂ) * ((s : ℂ) * v)) := by
      filter_upwards [Ioo_mem_nhdsGT hη_pos] with t ht
      have harg : (s : ℂ) * v + ((s * ρ : ℝ) : ℂ) * M (t : ℂ) =
          (((2 * t / (1 + t) : ℝ) : ℂ) * ((s : ℂ) * v)) := by
        dsimp [M]
        have h1t : (1 : ℂ) + (t : ℂ) ≠ 0 := by
          intro h0; have := congr_arg Complex.re h0; simp at this; linarith [ht.1]
        have h1 : (s : ℂ) * v + ((s * ρ : ℝ) : ℂ) * (ζ₀ * ((1 - (t : ℂ)) / (1 + (t : ℂ)))) =
            (s : ℂ) * v * (1 - (1 - (t : ℂ)) / (1 + (t : ℂ))) := by
          have hsv' := hsv_add
          push_cast at hsv' ⊢
          linear_combination ((1 - (t : ℂ)) / (1 + (t : ℂ))) * hsv'
        rw [h1]
        push_cast; field_simp [h1t]; ring
      have hmem_ball : (s : ℂ) * v + ((s * ρ : ℝ) : ℂ) * M (t : ℂ) ∈ Metric.ball (0 : ℂ) δ₀ :=
        Metric.ball_subset_ball (min_le_left _ _)
          (harg_small (s * ρ) (t : ℂ) (le_of_lt hr₀_lt) le_rfl
            (by rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real,
              Real.norm_of_nonneg (le_of_lt ht.1)]; exact le_of_lt ht.2))
      have hP_eq : P.eval (wr (s * ρ) (t : ℂ)) = (((2 * t / (1 + t) : ℝ) : ℂ) * ((s : ℂ) * v)) := by
        dsimp [wr]; rw [hloc_inv _ hmem_ball, harg]
      have ht1 : 0 < t := ht.1
      have hτ_pos : 0 < 2 * t * s / (1 + t) := by positivity
      have hτ_lt : (2 * t * s / (1 + t)) * ρ < δ₀ := by
        have hnorm := Metric.mem_ball.mp hmem_ball
        rw [dist_zero_right, harg, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (le_of_lt hs_pos)] at hnorm
        have heq : 2 * t * s / (1 + t) * ρ = 2 * t / (1 + t) * (s * ‖v‖) := by dsimp [ρ]; ring
        linarith
      have hτ_2s : 2 * t * s / (1 + t) < 2 * s := by
        rw [div_lt_iff₀ (by linarith [ht.1])]; nlinarith [ht.1, ht.2, hη_lt, hs_pos]
      have hwr_in : wr (s * ρ) (t : ℂ) ∈ Us := by
        dsimp [wr]; rw [harg]
        have hEq : (((2 * t / (1 + t) : ℝ) : ℂ) * ((s : ℂ) * v)) = (((2 * t * s / (1 + t) : ℝ) : ℂ) * v) := by
          push_cast; ring
        rw [hEq]
        exact hloc_Us _ hτ_pos hτ_lt hτ_2s
      exact ⟨hwr_in, hP_eq⟩
    have hwr_lim0 : Tendsto (fun t : ℝ => wr (s * ρ) (t : ℂ)) (𝓝[>] 0) (𝓝[Us] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, hwr_Us.mono (fun _ h => h.1)⟩
      have h1 : Tendsto (fun t : ℝ => (s : ℂ) * v + ((s * ρ : ℝ) : ℂ) * M (t : ℂ)) (𝓝[>] 0) (𝓝 0) := by
        have hc : ContinuousAt (fun t : ℝ => (s : ℂ) * v + ((s * ρ : ℝ) : ℂ) * M (t : ℂ)) 0 := by
          dsimp [M]
          refine continuousAt_const.add (continuousAt_const.mul (continuousAt_const.mul
            ((continuousAt_const.sub Complex.continuous_ofReal.continuousAt).div
              (continuousAt_const.add Complex.continuous_ofReal.continuousAt) (by simp))))
        have hsv' : (s : ℂ) * v + (s : ℂ) * (ρ : ℂ) * ζ₀ = 0 := by
          simpa [Complex.ofReal_mul] using hsv_add
        have h2 := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
        simpa [hM0, hsv'] using h2
      have h3 := hloc_cont0.tendsto.comp h1
      rw [hloc0] at h3
      exact h3
    have hratio_lim : Tendsto (fun t : ℝ => (2 * (t : ℂ)) * ξ (wr (s * ρ) (t : ℂ))) (𝓝[>] 0) (𝓝 1) := by
      have h1 := hξ_asymp.comp hwr_lim0
      have hW_eq : ∀ᶠ t : ℝ in 𝓝[>] 0,
          ((s : ℂ) * v / P.eval (wr (s * ρ) (t : ℂ)) - (1 / 2 : ℂ)) = (2 * (t : ℂ))⁻¹ := by
        filter_upwards [hwr_Us, self_mem_nhdsWithin] with t ht ht0
        rw [ht.2]
        have hs_ne : (s : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hs_pos
        have hv_ne : v ≠ 0 := norm_pos_iff.mp hv
        have ht0' : 0 < t := ht0
        have ht_ne : (t : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt ht0'
        have h1t_ne : (1 : ℂ) + (t : ℂ) ≠ 0 := by
          intro h0; have := congr_arg Complex.re h0; simp at this; linarith
        push_cast; field_simp [hs_ne, hv_ne, ht_ne, h1t_ne]; ring
      have hinv_lim : Tendsto (fun t : ℝ => ((2 * (t : ℂ)) * ξ (wr (s * ρ) (t : ℂ)))⁻¹) (𝓝[>] 0) (𝓝 1) := by
        refine h1.congr' (hW_eq.mono (fun t ht => ?_))
        dsimp only [Function.comp_apply]
        rw [ht, div_eq_mul_inv, ← mul_inv, mul_comm]
      have h2 := (tendsto_inv₀ (one_ne_zero : (1 : ℂ) ≠ 0)).comp hinv_lim
      rw [inv_one] at h2
      exact h2.congr (fun t => by simp [Function.comp_apply])
    -- Now `gs t / t = -log ‖(ξ - ξ z)/(ξ + star(ξ z))‖ / t = log ‖1 + 2 Re(ξ z) / (ξ - ξ z)‖ / t → 4 Re(ξ z)`!
    have hlog_lim : Tendsto (fun t : ℝ =>
        Real.log ‖(1 : ℂ) + ((2 * (ξ z).re : ℝ) : ℂ) / (ξ (wr (s * ρ) (t : ℂ)) - ξ z)‖ / t)
        (𝓝[>] 0) (𝓝 (4 * (ξ z).re)) := by
      have hinvξ : Tendsto (fun t : ℝ => (ξ (wr (s * ρ) (t : ℂ)) - ξ z)⁻¹ / (t : ℂ)) (𝓝[>] 0) (𝓝 2) := by
        have h2 : Tendsto (fun t : ℝ => (2 * (t : ℂ)) * (ξ (wr (s * ρ) (t : ℂ)) - ξ z)) (𝓝[>] 0) (𝓝 1) := by
          have hsub : Tendsto (fun t : ℝ => (2 * (t : ℂ)) * ξ z) (𝓝[>] 0) (𝓝 0) := by
            have hc : Continuous (fun t : ℝ => (2 * (t : ℂ)) * ξ z) := by fun_prop
            simpa using hc.tendsto 0 |>.mono_left nhdsWithin_le_nhds
          have hd := hratio_lim.sub hsub
          simpa [mul_sub, sub_zero] using hd
        have hinv := (tendsto_inv₀ one_ne_zero).comp h2 |>.const_mul (2 : ℂ)
        simpa [inv_one, mul_one] using hinv.congr' (by
          filter_upwards [self_mem_nhdsWithin] with t ht
          have ht_ne : (t : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt ht
          simp only [Function.comp_apply, mul_inv]
          field_simp [ht_ne])
      set u : ℝ → ℂ := fun t => ((2 * (ξ z).re : ℝ) : ℂ) / (ξ (wr (s * ρ) (t : ℂ)) - ξ z)
      have hu_div : Tendsto (fun t : ℝ => u t / (t : ℂ)) (𝓝[>] 0) (𝓝 ((4 * (ξ z).re : ℝ) : ℂ)) := by
        have h1 := hinvξ.const_mul ((2 * (ξ z).re : ℝ) : ℂ)
        have hval : ((2 * (ξ z).re : ℝ) : ℂ) * 2 = ((4 * (ξ z).re : ℝ) : ℂ) := by push_cast; ring
        rw [hval] at h1
        refine h1.congr (fun t => by dsimp [u]; ring)
      have hu_zero : Tendsto u (𝓝[>] 0) (𝓝 0) := by
        have h1 := hu_div.mul ((Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds)
        simpa using h1.congr' (Filter.eventually_of_mem self_mem_nhdsWithin (fun t ht => by
          rw [div_mul_cancel₀ _ (by exact_mod_cast ne_of_gt ht)]))
      have hnorm_sq : Tendsto (fun t : ℝ => (‖(1 : ℂ) + u t‖ ^ 2 - 1) / t) (𝓝[>] 0) (𝓝 (8 * (ξ z).re)) := by
        have hid_pos : ∀ᶠ t : ℝ in 𝓝[>] 0,
            (‖(1 : ℂ) + u t‖ ^ 2 - 1) / t = 2 * (u t / (t : ℂ)).re + (‖u t / (t : ℂ)‖ * ‖u t‖) := by
          filter_upwards [self_mem_nhdsWithin] with t ht
          have h1 : ‖(1 : ℂ) + u t‖ ^ 2 - 1 = 2 * (u t).re + ‖u t‖ ^ 2 := by
            rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
            simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]
            ring
          rw [h1, add_div, Complex.div_ofReal_re, norm_div (u t), Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht)]
          ring
        have hlim := ((Complex.continuous_re.tendsto _).comp hu_div |>.const_mul (2 : ℝ)).add
          (((continuous_norm.tendsto _).comp hu_div).mul ((continuous_norm.tendsto 0).comp hu_zero))
        have hval : 2 * (((4 * (ξ z).re : ℝ) : ℂ)).re + ‖((4 * (ξ z).re : ℝ) : ℂ)‖ * ‖(0 : ℂ)‖ = 8 * (ξ z).re := by
          simp; ring
        rw [hval] at hlim
        exact hlim.congr' (hid_pos.mono (fun _ h => h.symm))
      -- `log ‖1 + u t‖ / t = (1/2) * (log(‖1 + u t‖²) / (‖1 + u t‖² - 1)) * ((‖1 + u t‖² - 1) / t) → (1/2) * 1 * 8 Re(ξ z) = 4 Re(ξ z)`
      have hlog1 : HasDerivAt Real.log 1 1 := by simpa using Real.hasDerivAt_log one_ne_zero
      have hlog_slope : Tendsto (fun x : ℝ => if x = 1 then 1 else Real.log x / (x - 1)) (𝓝 1) (𝓝 1) := by
        have h1 := hasDerivAt_iff_tendsto_slope.mp hlog1
        rw [Metric.tendsto_nhds] at h1 ⊢
        intro ε hε
        obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp (eventually_nhdsWithin_iff.mp (h1 ε hε))
        refine Filter.eventually_of_mem (Metric.ball_mem_nhds 1 hδ) (fun x hx => ?_)
        split_ifs with hx1
        · simpa using hε
        · have := hball x hx hx1
          simpa [slope_def_field, Real.log_one] using this
      have hnsq_lim : Tendsto (fun t : ℝ => ‖(1 : ℂ) + u t‖ ^ 2) (𝓝[>] 0) (𝓝 1) := by
        have hsum : Tendsto (fun t : ℝ => (1 : ℂ) + u t) (𝓝[>] 0) (𝓝 (1 : ℂ)) := by
          simpa [add_zero] using (tendsto_const_nhds (x := (1 : ℂ))).add hu_zero
        have h1 := ((continuous_norm.tendsto (1 : ℂ)).comp hsum).pow 2
        simpa using h1
      have hcomb := (hlog_slope.comp hnsq_lim).mul hnorm_sq |>.const_mul (1 / 2 : ℝ)
      have hval : (1 / 2 : ℝ) * (1 * (8 * (ξ z).re)) = 4 * (ξ z).re := by ring
      rw [hval] at hcomb
      refine hcomb.congr' ?_
      filter_upwards [hnsq_lim.eventually (Ioi_mem_nhds zero_lt_one), self_mem_nhdsWithin] with t ht_pos ht0
      simp only [Function.comp_apply]
      split_ifs with h1
      · have hnorm1 : ‖(1 : ℂ) + u t‖ = 1 := by nlinarith [norm_nonneg ((1 : ℂ) + u t)]
        rw [h1, hnorm1, Real.log_one, zero_div, sub_self, zero_div, mul_zero, mul_zero]
      · rw [Real.log_pow]
        have hne : ‖(1 : ℂ) + u t‖ ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr h1
        have hcancel : (1 / 2 : ℝ) * ((2 : ℕ) * Real.log ‖(1 : ℂ) + u t‖ / (‖(1 : ℂ) + u t‖ ^ 2 - 1) *
            ((‖(1 : ℂ) + u t‖ ^ 2 - 1) / t)) = Real.log ‖(1 : ℂ) + u t‖ / t := by
          push_cast; field_simp [hne, ne_of_gt (show 0 < t from ht0)]
        rw [hcancel]
    refine hlog_lim.congr' ?_
    filter_upwards [hwr_Us, Ioo_mem_nhdsGT hη_pos] with t ht ht_Ioo
    dsimp [gs]; rw [ite_eq_left ht_Ioo.1]
    dsimp [φs]; rw [norm_mul, hrot_norm, one_mul, norm_div]
    have hξw_ne : ξ (wr (s * ρ) (t : ℂ)) ≠ ξ z := fun h0 => by
      have heq := hξ_bij.injOn ht.1 hz h0
      have hmem := Metric.mem_ball.mp (Metric.ball_subset_ball (min_le_right _ _)
        (harg_small (s * ρ) (t : ℂ) (le_of_lt hr₀_lt) le_rfl
          (by rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real,
            Real.norm_of_nonneg (le_of_lt ht_Ioo.1)]; exact le_of_lt ht_Ioo.2)))
      have hnear := hloc_away_z hmem
      rw [dist_eq_norm, hloc0, sub_zero] at hnear
      change ‖wr (s * ρ) (t : ℂ)‖ < ‖z‖ / 2 at hnear
      rw [heq] at hnear; linarith [norm_pos_iff.mpr hz_ne0]
    have hden_ne : ξ (wr (s * ρ) (t : ℂ)) - ξ z ≠ 0 := sub_ne_zero.mpr hξw_ne
    have hadd_ne : ξ (wr (s * ρ) (t : ℂ)) + star (ξ z) ≠ 0 := fun h0 => by
      have := congr_arg Complex.re h0; simp at this
      linarith [show 0 < (ξ (wr (s * ρ) (t : ℂ))).re from hξ_bij.mapsTo ht.1]
    have hquot_eq : (ξ (wr (s * ρ) (t : ℂ)) + star (ξ z)) / (ξ (wr (s * ρ) (t : ℂ)) - ξ z) =
        1 + ((2 * (ξ z).re : ℝ) : ℂ) / (ξ (wr (s * ρ) (t : ℂ)) - ξ z) := by
      have h2re : ξ z + star (ξ z) = ((2 * (ξ z).re : ℝ) : ℂ) := by
        apply Complex.ext <;> simp; ring
      field_simp [hden_ne]
      linear_combination h2re
    simp only [Complex.star_def] at hadd_ne hquot_eq ⊢
    rw [Real.log_div (norm_ne_zero_iff.mpr hden_ne) (norm_ne_zero_iff.mpr hadd_ne), neg_sub,
      ← Real.log_div (norm_ne_zero_iff.mpr hadd_ne) (norm_ne_zero_iff.mpr hden_ne), ← norm_div, hquot_eq]
  -- Also apply `odd_reflection_radial_deriv_eq_semicircle_integral` to `gs` to express `4 Re(ξ z)` as the semicircle integral!
  have hgs_semi :
      4 * (ξ z).re = (2 / (Real.pi * η)) *
        ∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
          Real.cos θ * gs ((η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
    have hwr_Us_cl : ∀ u ∈ Metric.closedBall (0 : ℂ) η ∩ {u : ℂ | 0 < u.re}, wr (s * ρ) u ∈ Us := by
      intro u hu
      have hu_in : (s : ℂ) * v + ((s * ρ : ℝ) : ℂ) * M u ∈ tangentDisc v s := by
        change ‖(s : ℂ) * v + ((s * ρ : ℝ) : ℂ) * M u - (s : ℂ) * v‖ < s * ρ
        rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hsρ_pos)]
        have hlt := hM_norm_lt1 u hu.2
        nlinarith
      have hseg_in : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
          wr (s * ρ) (((1 - τ : ℝ) : ℂ) * (η / 2 : ℂ) + (τ : ℂ) * u) ∈ P.eval ⁻¹' tangentDisc v s := by
        intro τ hτ
        set uτ := ((1 - τ : ℝ) : ℂ) * (η / 2 : ℂ) + (τ : ℂ) * u
        have huτ_cb : uτ ∈ Metric.closedBall (0 : ℂ) η := by
          rw [Metric.mem_closedBall, dist_zero_right]
          have hu_le : ‖u‖ ≤ η := by simpa [Metric.mem_closedBall, dist_zero_right] using hu.1
          calc
            ‖uτ‖ ≤ ‖((1 - τ : ℝ) : ℂ) * (η / 2 : ℂ)‖ + ‖(τ : ℂ) * u‖ := norm_add_le _ _
            _ = (1 - τ) * (η / 2) + τ * ‖u‖ := by
                  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
                    Real.norm_of_nonneg (by linarith [hτ.2]), Real.norm_of_nonneg hτ.1,
                    show ‖(η / 2 : ℂ)‖ = η / 2 by
                      have : (η / 2 : ℂ) = (((η / 2 : ℝ)) : ℂ) := by push_cast; rfl
                      rw [this, Complex.norm_real, Real.norm_of_nonneg (by linarith)]]
            _ ≤ (1 - τ) * η + τ * η := by nlinarith [hτ.1, hτ.2, hη_pos]
            _ = η := by ring
        have huτ_re : 0 < uτ.re := by
          have hcast : (η / 2 : ℂ) = ((η / 2 : ℝ) : ℂ) := by push_cast; rfl
          simp only [uτ, hcast, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero]
          have : (0 : ℝ) < (1 - τ) * (η / 2) + τ * u.re := by
            have hu2 : 0 < u.re := hu.2
            rcases eq_or_lt_of_le hτ.1 with rfl | hpos
            · simp; linarith
            · nlinarith [hτ.2, hη_pos, hu2]
          simpa using this
        have harg_b := Metric.ball_subset_ball (min_le_left _ _)
          (harg_small (s * ρ) uτ (le_of_lt hr₀_lt) le_rfl huτ_cb)
        change ‖P.eval (wr (s * ρ) uτ) - (s : ℂ) * v‖ < s * ρ
        dsimp [wr]; rw [hloc_inv _ harg_b, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (le_of_lt hsρ_pos)]
        nlinarith [hM_norm_lt1 uτ huτ_re]
      -- Connect `wr (s ρ) (η/2) ∈ Us` to `wr (s ρ) u` along the segment in `P⁻¹(Δ_s)`!
      have hbase_in : wr (s * ρ) (η / 2 : ℂ) ∈ Us := by
        have harg : (s : ℂ) * v + ((s * ρ : ℝ) : ℂ) * M (η / 2 : ℂ) =
            (((2 * (η / 2) * s / (1 + η / 2) : ℝ) : ℂ) * v) := by
          dsimp [M]
          have h1 : (1 : ℂ) + (η / 2 : ℂ) ≠ 0 := by
            intro h0; have := congr_arg Complex.re h0; simp at this; linarith
          have h2η : (2 : ℂ) + (η : ℂ) ≠ 0 := by
            intro h0; have := congr_arg Complex.re h0; simp at this; linarith
          have h2 : (s : ℂ) * v + ((s * ρ : ℝ) : ℂ) * (ζ₀ * ((1 - (η / 2 : ℂ)) / (1 + (η / 2 : ℂ)))) =
              (s : ℂ) * v * (1 - (1 - (η / 2 : ℂ)) / (1 + (η / 2 : ℂ))) := by
            have hsv' := hsv_add
            push_cast at hsv' ⊢
            linear_combination ((1 - (η / 2 : ℂ)) / (1 + (η / 2 : ℂ))) * hsv'
          rw [h2]; push_cast; field_simp [h1, h2η]; ring
        have hmem_b := Metric.ball_subset_ball (min_le_left _ _)
          (harg_small (s * ρ) (η / 2 : ℂ) (le_of_lt hr₀_lt) le_rfl
            (by rw [Metric.mem_closedBall, dist_zero_right, show (η / 2 : ℂ) = (((η / 2 : ℝ)) : ℂ) by push_cast; rfl,
              Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith))
        dsimp [wr]; rw [harg]
        refine hloc_Us _ (by positivity) ?_ ?_
        · have hnorm := Metric.mem_ball.mp hmem_b
          rw [dist_zero_right, harg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hnorm
          exact hnorm
        · rw [div_lt_iff₀ (by linarith)]; nlinarith [hη_pos, hη_lt, hs_pos]
      have hseg_conn : IsPreconnected
          ((fun τ : ℝ => wr (s * ρ) (((1 - τ : ℝ) : ℂ) * (η / 2 : ℂ) + (τ : ℂ) * u)) '' Set.Icc 0 1) := by
        refine isPreconnected_Icc.image _ ?_
        have hlin : Continuous (fun τ : ℝ => ((1 - τ : ℝ) : ℂ) * (η / 2 : ℂ) + (τ : ℂ) * u) := by fun_prop
        have hM_c : ContinuousOn M (Metric.closedBall 0 η) :=
          fun u hu => (hM_cont u hu).continuousWithinAt
        have hseg_cb : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
            ((1 - τ : ℝ) : ℂ) * (η / 2 : ℂ) + (τ : ℂ) * u ∈ Metric.closedBall (0 : ℂ) η := by
          intro τ hτ
          rw [Metric.mem_closedBall, dist_zero_right]
          have hu_le : ‖u‖ ≤ η := by simpa [Metric.mem_closedBall, dist_zero_right] using hu.1
          calc
            ‖((1 - τ : ℝ) : ℂ) * (η / 2 : ℂ) + (τ : ℂ) * u‖
                ≤ (1 - τ) * (η / 2) + τ * ‖u‖ := by
                  refine le_trans (norm_add_le _ _) ?_
                  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
                    Real.norm_of_nonneg (by linarith [hτ.2]), Real.norm_of_nonneg hτ.1,
                    show ‖(η / 2 : ℂ)‖ = η / 2 by
                      have : (η / 2 : ℂ) = (((η / 2 : ℝ)) : ℂ) := by push_cast; rfl
                      rw [this, Complex.norm_real, Real.norm_of_nonneg (by linarith)]]
            _ ≤ η := by nlinarith [hτ.1, hτ.2, hη_pos]
        have hM_comp : ContinuousOn (fun τ : ℝ => M (((1 - τ : ℝ) : ℂ) * (η / 2 : ℂ) + (τ : ℂ) * u)) (Set.Icc 0 1) :=
          hM_c.comp hlin.continuousOn hseg_cb
        have harg_c : ContinuousOn (fun τ : ℝ => (s : ℂ) * v + ((s * ρ : ℝ) : ℂ) * M (((1 - τ : ℝ) : ℂ) * (η / 2 : ℂ) + (τ : ℂ) * u)) (Set.Icc 0 1) :=
          continuousOn_const.add (continuousOn_const.mul hM_comp)
        exact hloc_diff.continuousOn.comp harg_c (fun τ hτ =>
          Metric.ball_subset_ball (min_le_left _ _) (harg_small (s * ρ) _ (le_of_lt hr₀_lt) le_rfl (hseg_cb τ hτ)))
      rcases hUs_comp with ⟨p₀, hp₀, hUs_eq⟩
      rw [hUs_eq] at hbase_in ⊢
      have heq_comp : connectedComponentIn (P.eval ⁻¹' tangentDisc v s) p₀ =
          connectedComponentIn (P.eval ⁻¹' tangentDisc v s) (wr (s * ρ) (η / 2 : ℂ)) :=
        connectedComponentIn_eq hbase_in
      rw [heq_comp]
      exact hseg_conn.subset_connectedComponentIn ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
        (by rintro _ ⟨τ, hτ, rfl⟩; exact hseg_in τ hτ) ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩
    have hgs_harm : InnerProductSpace.HarmonicOnNhd gs (Metric.ball 0 η ∩ {u : ℂ | 0 < u.re}) := by
      intro u hu
      have hopen_h : IsOpen (Metric.ball (0 : ℂ) η ∩ {u : ℂ | 0 < u.re}) :=
        Metric.isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_re)
      have hφs_wr_an : AnalyticAt ℂ (fun w => φs (wr (s * ρ) w)) u := by
        have hwr_in : wr (s * ρ) u ∈ Us := hwr_Us_cl u ⟨Metric.ball_subset_closedBall hu.1, hu.2⟩
        have hM_an : AnalyticAt ℂ M u := by
          dsimp [M]
          refine analyticAt_const.mul ((analyticAt_const.sub analyticAt_id).div
            (analyticAt_const.add analyticAt_id) (by
              intro h0; have := congr_arg Complex.re h0; simp at this; linarith [show 0 < u.re from hu.2]))
        have harg_b := Metric.ball_subset_ball (min_le_left _ _)
          (harg_small (s * ρ) u (le_of_lt hr₀_lt) le_rfl (Metric.ball_subset_closedBall hu.1))
        have harg_an : AnalyticAt ℂ (fun w => (s : ℂ) * v + ((s * ρ : ℝ) : ℂ) * M w) u :=
          analyticAt_const.add (analyticAt_const.mul hM_an)
        have hwr_an : AnalyticAt ℂ (wr (s * ρ)) u :=
          AnalyticAt.comp (g := loc) (f := fun w => (s : ℂ) * v + ((s * ρ : ℝ) : ℂ) * M w)
            ((hloc_diff.analyticOnNhd Metric.isOpen_ball) _ harg_b) harg_an
        exact ((hφs_diff.analyticOnNhd hUs_open) _ hwr_in).comp hwr_an
      have hφs_ne0 : φs (wr (s * ρ) u) ≠ 0 := by
        intro h0
        have heq := hφs_bij.injOn (hwr_Us_cl u ⟨Metric.ball_subset_closedBall hu.1, hu.2⟩) hz (h0.trans hφs_z.symm)
        have hmem := Metric.mem_ball.mp (Metric.ball_subset_ball (min_le_right _ _)
          (harg_small (s * ρ) u (le_of_lt hr₀_lt) le_rfl (Metric.ball_subset_closedBall hu.1)))
        have hnear := hloc_away_z hmem
        rw [dist_eq_norm, hloc0, sub_zero] at hnear
        change ‖wr (s * ρ) u‖ < ‖z‖ / 2 at hnear
        rw [heq] at hnear; linarith [norm_pos_iff.mpr hz_ne0]
      have hev : gs =ᶠ[𝓝 u] fun w => -Real.log ‖φs (wr (s * ρ) w)‖ :=
        Filter.eventually_of_mem (hopen_h.mem_nhds hu) (fun w hw => by dsimp [gs]; rw [ite_eq_left (show 0 < w.re from hw.2)])
      exact (InnerProductSpace.harmonicAt_congr_nhds hev).mpr (hφs_wr_an.harmonicAt_log_norm hφs_ne0).neg
    have hgs_cont : ContinuousOn gs (Metric.closedBall 0 η ∩ {u : ℂ | 0 ≤ u.re}) := by
      intro u hu
      by_cases hre : 0 < u.re
      · have hwr_in : wr (s * ρ) u ∈ Us := hwr_Us_cl u ⟨hu.1, hre⟩
        have harg_b := Metric.ball_subset_ball (min_le_left _ _)
          (harg_small (s * ρ) u (le_of_lt hr₀_lt) le_rfl hu.1)
        have hM_c : ContinuousAt M u := hM_cont u hu.1
        have harg_c : ContinuousAt (fun w => (s : ℂ) * v + ((s * ρ : ℝ) : ℂ) * M w) u :=
          continuousAt_const.add (continuousAt_const.mul hM_c)
        have hwr_c : ContinuousAt (wr (s * ρ)) u :=
          ContinuousAt.comp (g := loc) (f := fun w => (s : ℂ) * v + ((s * ρ : ℝ) : ℂ) * M w)
            (hloc_diff.differentiableAt (Metric.isOpen_ball.mem_nhds harg_b)).continuousAt harg_c
        have hφs_c : ContinuousAt (fun w => φs (wr (s * ρ) w)) u :=
          (hφs_diff.differentiableAt (hUs_open.mem_nhds hwr_in)).continuousAt.comp hwr_c
        have hφs_ne0 : φs (wr (s * ρ) u) ≠ 0 := by
          intro h0
          have heq := hφs_bij.injOn hwr_in hz (h0.trans hφs_z.symm)
          have hmem := Metric.mem_ball.mp (Metric.ball_subset_ball (min_le_right _ _)
            (harg_small (s * ρ) u (le_of_lt hr₀_lt) le_rfl hu.1))
          have hnear := hloc_away_z hmem
          rw [dist_eq_norm, hloc0, sub_zero] at hnear
          change ‖wr (s * ρ) u‖ < ‖z‖ / 2 at hnear
          rw [heq] at hnear; linarith [norm_pos_iff.mpr hz_ne0]
        have hhalf_open : IsOpen {w : ℂ | 0 < w.re} :=
          isOpen_lt continuous_const Complex.continuous_re
        have hhalf_mem : u ∈ {w : ℂ | 0 < w.re} := hre
        have hev : gs =ᶠ[𝓝 u] fun w => -Real.log ‖φs (wr (s * ρ) w)‖ :=
          Filter.eventually_of_mem (hhalf_open.mem_nhds hhalf_mem)
            (fun w hw => by dsimp [gs]; rw [ite_eq_left (show 0 < w.re from hw)])
        exact ((hφs_c.norm.log (norm_ne_zero_iff.mpr hφs_ne0)).neg.congr hev.symm).continuousWithinAt
      · -- At `u.re = 0`: `wr (s ρ) w → wr (s ρ) u ∈ frontier Us`, so `‖φs (wr (s ρ) w)‖ → 1` and `gs w → 0`!
        have hgu0 : gs u = 0 := by dsimp [gs]; rw [ite_eq_right hre]
        rw [ContinuousWithinAt, hgu0, Metric.tendsto_nhds]
        intro ε hε
        -- Since `φs : Us ≃ 𝔻` is a homeomorphism and `wr (s ρ) u ∉ Us` (because `‖P(wr (s ρ) u) - s v‖ = s ρ`),
        -- for any `R₁ < 1`, `φs⁻¹(closedBall 0 R₁)` is compact in `Us`, hence bounded away from `wr (s ρ) u`!
        set R₁ : ℝ := Real.exp (-ε / 2)
        have hR₁_lt1 : R₁ < 1 := Real.exp_lt_one_iff.mpr (by linarith)
        have hR₁_pos : 0 < R₁ := Real.exp_pos _
        have hinv_s := differentiableOn_invFunOn_of_bijOn hUs_open Metric.isOpen_ball hφs_diff hφs_bij
        set φsinv := Function.invFunOn φs Us
        have hK_comp : IsCompact (φsinv '' Metric.closedBall 0 R₁) :=
          (isCompact_closedBall (0 : ℂ) R₁).image_of_continuousOn
            (hinv_s.1.continuousOn.mono (Metric.closedBall_subset_ball hR₁_lt1))
        have hK_sub_Us : φsinv '' Metric.closedBall 0 R₁ ⊆ Us := by
          rintro _ ⟨w, hw, rfl⟩
          exact hinv_s.2.2.2 w (Metric.closedBall_subset_ball hR₁_lt1 hw)
        have harg_b := Metric.ball_subset_ball (min_le_left _ _)
          (harg_small (s * ρ) u (le_of_lt hr₀_lt) le_rfl hu.1)
        have hwr_u_notin : wr (s * ρ) u ∉ Us := by
          intro hmem
          have hlt : ‖P.eval (wr (s * ρ) u) - (s : ℂ) * v‖ < s * ρ := hUs_sub hmem
          dsimp [wr] at hlt; rw [hloc_inv _ harg_b, add_sub_cancel_left, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (le_of_lt hsρ_pos)] at hlt
          have hu_re0 : u.re = 0 := le_antisymm (not_lt.mp hre) hu.2
          have hMu1 : ‖M u‖ = 1 := by
            dsimp [M]; rw [norm_mul, hζ₀_norm, one_mul, norm_div]
            have hsq : ‖1 - u‖ ^ 2 = ‖1 + u‖ ^ 2 := by
              rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
              simp [Complex.normSq_apply, hu_re0]
            have hne : ‖1 + u‖ ≠ 0 := norm_ne_zero_iff.mpr (by
              intro h0; have := congr_arg Complex.re h0; simp [hu_re0] at this)
            have heq : ‖1 - u‖ = ‖1 + u‖ := by nlinarith [norm_nonneg (1 - u), norm_nonneg (1 + u)]
            rw [heq, div_self hne]
          rw [hMu1, mul_one] at hlt
          exact lt_irrefl _ hlt
        have hwr_u_notK : wr (s * ρ) u ∉ φsinv '' Metric.closedBall 0 R₁ := fun h => hwr_u_notin (hK_sub_Us h)
        have hM_c : ContinuousAt M u := hM_cont u hu.1
        have harg_c : ContinuousAt (fun w => (s : ℂ) * v + ((s * ρ : ℝ) : ℂ) * M w) u :=
          continuousAt_const.add (continuousAt_const.mul hM_c)
        have hwr_c : ContinuousAt (wr (s * ρ)) u :=
          ContinuousAt.comp (g := loc) (f := fun w => (s : ℂ) * v + ((s * ρ : ℝ) : ℂ) * M w)
            (hloc_diff.differentiableAt (Metric.isOpen_ball.mem_nhds harg_b)).continuousAt harg_c
        have hev_out : ∀ᶠ w in 𝓝 u, wr (s * ρ) w ∉ φsinv '' Metric.closedBall 0 R₁ :=
          hwr_c.eventually (hK_comp.isClosed.isOpen_compl.mem_nhds hwr_u_notK)
        filter_upwards [nhdsWithin_le_nhds hev_out, self_mem_nhdsWithin] with w hw_out hw_set
        rw [Real.dist_eq, sub_zero]
        by_cases hw_re : 0 < w.re
        · dsimp [gs]; rw [ite_eq_left hw_re]
          have hwr_in : wr (s * ρ) w ∈ Us := hwr_Us_cl w ⟨hw_set.1, hw_re⟩
          have hnorm_lt1 : ‖φs (wr (s * ρ) w)‖ < 1 := hφs_norm_lt1 _ hwr_in
          have hnorm_gt : R₁ < ‖φs (wr (s * ρ) w)‖ := by
            by_contra hle; push Not at hle
            exact hw_out ⟨φs (wr (s * ρ) w), by simpa [Metric.mem_closedBall, dist_zero_right] using hle,
              hinv_s.2.1 _ hwr_in⟩
          have hlog_neg : Real.log ‖φs (wr (s * ρ) w)‖ < 0 :=
            Real.log_neg (lt_trans hR₁_pos hnorm_gt) hnorm_lt1
          have hlog_gt : -ε / 2 < Real.log ‖φs (wr (s * ρ) w)‖ := by
            rw [← Real.log_exp (-ε / 2)]
            exact Real.log_lt_log hR₁_pos hnorm_gt
          rw [abs_of_pos (by linarith)]
          linarith
        · dsimp [gs]; rw [ite_eq_right hw_re, abs_zero]; exact hε
    have hgs_zero : ∀ y : ℝ, |y| ≤ η → gs ((y : ℂ) * Complex.I) = 0 := fun y _ => by
      dsimp [gs]; rw [ite_eq_right (by simp)]
    have hsemi_lim := odd_reflection_radial_deriv_eq_semicircle_integral hη_pos hgs_harm hgs_cont hgs_zero
    exact tendsto_nhds_unique hgs_deriv hsemi_lim
  exact hgs_semi

end DualSmale.Proofs
end
