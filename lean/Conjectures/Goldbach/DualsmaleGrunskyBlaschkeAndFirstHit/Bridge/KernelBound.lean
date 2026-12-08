import Mathlib
import Conjectures.Goldbach.DualsmaleGrunskyBlaschkeAndFirstHit.Bridge.Foundations
import Conjectures.Goldbach.DualsmaleGrunskyBlaschkeAndFirstHit.Bridge.ExtGreen
import Conjectures.Goldbach.DualsmaleGrunskyBlaschkeAndFirstHit.Bridge.ExtLimits
import Conjectures.Goldbach.DualsmaleGrunskyBlaschkeAndFirstHit.Bridge.Cauchy
import Conjectures.Goldbach.DualsmaleGrunskyBlaschkeAndFirstHit.Bridge.LevelKernel
import Conjectures.Goldbach.DualsmaleGrunskyBlaschkeAndFirstHit.Bridge.RiemannMap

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
theorem cor_2_2_kernel_secant_bound {d : ℕ} (hd : 2 ≤ d) {P : ℂ[X]} (hP : IsNormalized d P)
    {v : ℂ} (hv : 0 < ‖v‖) {s : ℝ} (hs : 1 / 2 < s)
    {Us : Set ℂ}
    (hUs_comp : ∃ p₀ ∈ P.eval ⁻¹' tangentDisc v s, Us = connectedComponentIn (P.eval ⁻¹' tangentDisc v s) p₀)
    (hUs_local : ∃ (loc : ℂ → ℂ) (δ₀ : ℝ), 0 < δ₀ ∧
      DifferentiableOn ℂ loc (Metric.ball 0 δ₀) ∧ loc 0 = 0 ∧
      (∀ w ∈ Metric.ball (0 : ℂ) δ₀, P.eval (loc w) = w) ∧
      (∀ t : ℝ, 0 < t → t * ‖v‖ < δ₀ → t < 2 * s → loc ((t : ℂ) * v) ∈ Us))
    {ξ : ℂ → ℂ}
    (hξ_diff : DifferentiableOn ℂ ξ Us)
    (hξ_bij : BijOn ξ Us {w : ℂ | 0 < w.re})
    (hξ_asymp : Tendsto (fun w => ((s : ℂ) * v / P.eval w - (1 / 2 : ℂ)) / ξ w) (𝓝[Us] 0) (𝓝 1))
    {z : ℂ} (hz : z ∈ Us) :
    2 * (ξ z).re / ((d : ℝ) * s ^ 2) ≤ ‖v‖ ^ 2 / ‖z‖ ^ 2 ∧
    (2 * (ξ z).re / (d : ℝ)) * (‖P.eval z‖ / (s * ‖v‖)) ^ 2 ≤ ‖P.eval z / z‖ ^ 2 := by
  set ρ : ℝ := ‖v‖
  have hs_pos : 0 < s := by linarith
  have hsρ_pos : 0 < s * ρ := mul_pos hs_pos hv
  have hUs_open : IsOpen Us := by
    rcases hUs_comp with ⟨p₀, _, rfl⟩
    have hΔ_open : IsOpen (tangentDisc v s) :=
      isOpen_lt (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const
    exact (hΔ_open.preimage P.continuous).connectedComponentIn
  have hUs_sub : Us ⊆ P.eval ⁻¹' tangentDisc v s := by
    rcases hUs_comp with ⟨p₀, _, rfl⟩
    exact connectedComponentIn_subset _ p₀
  have hUs_conn : IsConnected Us := by
    rcases hUs_comp with ⟨p₀, hp₀, rfl⟩
    exact ⟨⟨p₀, mem_connectedComponentIn hp₀⟩, isPreconnected_connectedComponentIn⟩
  have hPz_mem : P.eval z ∈ tangentDisc v s := hUs_sub hz
  have hz_ne0 : z ≠ 0 := by
    intro h0; subst h0
    have h1 : ‖P.eval 0 - (s : ℂ) * v‖ < s * ρ := hPz_mem
    rw [hP.2.1, zero_sub, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hs_pos)] at h1
    exact lt_irrefl _ h1
  -- Deduce the second inequality once the first is proved!
  suffices hfirst : 2 * (ξ z).re / ((d : ℝ) * s ^ 2) ≤ ρ ^ 2 / ‖z‖ ^ 2 by
    refine ⟨hfirst, ?_⟩
    rw [norm_div, div_pow, div_pow, mul_pow]
    have h1 := mul_le_mul_of_nonneg_left hfirst (sq_nonneg ‖P.eval z‖)
    have hρ_ne : ρ ≠ 0 := ne_of_gt hv
    have hs_ne : s ≠ 0 := ne_of_gt hs_pos
    have hz_ne : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz_ne0
    have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    have hlhs : ‖P.eval z‖ ^ 2 * (2 * (ξ z).re / ((d : ℝ) * s ^ 2)) =
        2 * (ξ z).re / (d : ℝ) * (‖P.eval z‖ ^ 2 / (s ^ 2 * ρ ^ 2)) * ρ ^ 2 := by
      field_simp [hρ_ne, hs_ne, hd_ne]
    have hrhs : ‖P.eval z‖ ^ 2 * (ρ ^ 2 / ‖z‖ ^ 2) = ‖P.eval z‖ ^ 2 / ‖z‖ ^ 2 * ρ ^ 2 := by ring
    rw [hlhs, hrhs] at h1
    exact le_of_mul_le_mul_right h1 (sq_pos_of_pos hv)
  -- Setup local inverse `loc` near `0`, unit direction `ζ₀ = -v / ρ`, and Möbius map `M(u) = ζ₀ * (1 - u) / (1 + u)`
  obtain ⟨loc, δ₀, hδ₀, hloc_diff, hloc0, hloc_inv, hloc_Us⟩ := hUs_local
  set ζ₀ : ℂ := -v / (ρ : ℂ)
  have hζ₀_norm : ‖ζ₀‖ = 1 := by
    dsimp [ζ₀]
    rw [norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hv), div_self (ne_of_gt hv)]
  have hζ₀_mul_ρ : (ρ : ℂ) * ζ₀ = -v := by
    dsimp [ζ₀]; field_simp [show (ρ : ℂ) ≠ 0 by exact_mod_cast ne_of_gt hv]
  let M : ℂ → ℂ := fun u => ζ₀ * ((1 - u) / (1 + u))
  have hM_norm_lt1 : ∀ u : ℂ, 0 < u.re → ‖M u‖ < 1 := by
    intro u hu
    dsimp [M]; rw [norm_mul, hζ₀_norm, one_mul, norm_div]
    have hden_pos : 0 < ‖1 + u‖ := norm_pos_iff.mpr (by
      intro h0; have := congr_arg Complex.re h0; simp at this; linarith)
    rw [div_lt_one hden_pos]
    have hsq : ‖1 - u‖ ^ 2 < ‖1 + u‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
        Complex.one_re, Complex.one_im]
      nlinarith
    nlinarith [norm_nonneg (1 - u), norm_nonneg (1 + u)]
  -- Choose `η ∈ (0, 1/4)` small enough that for `r ∈ [r_min, s ρ]` and `u ∈ closedBall 0 η`:
  -- `s v + r * M u ∈ ball 0 δ₀` and `loc (s v + r * M u) ≠ z`!
  have hM0 : M 0 = ζ₀ := by simp [M]
  have hsv_add : (s : ℂ) * v + ((s * ρ : ℝ) : ℂ) * ζ₀ = 0 := by
    push_cast; rw [mul_assoc, hζ₀_mul_ρ]; ring
  have hloc_cont0 : ContinuousAt loc 0 :=
    (hloc_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ₀))).continuousAt
  obtain ⟨δ₁, hδ₁, hloc_away_z⟩ := Metric.continuousAt_iff.mp hloc_cont0 (‖z‖ / 2)
    (half_pos (norm_pos_iff.mpr hz_ne0))
  set δ_ball : ℝ := min δ₀ δ₁
  have hδ_ball_pos : 0 < δ_ball := lt_min hδ₀ hδ₁
  -- Choose `η` and `r_min < s ρ` so that:
  -- (i) `‖s v + r M u‖ < δ_ball` for all `r ∈ [r_min, s ρ]` and `u ∈ closedBall 0 η`,
  -- (ii) `z ∈ U^{(r)}` for all `r ∈ [r_min, s ρ)`!
  -- First show `∃ r_z < s ρ` such that `z` lies in the same component of `{‖P - s v‖ < r}` as points near `0`!
  have hex_rz : ∃ r_z : ℝ, 0 < r_z ∧ r_z < s * ρ ∧ s * ρ - r_z < δ_ball ∧
      ∀ r : ℝ, r_z < r → r < s * ρ →
        z ∈ connectedComponentIn {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ < r}
          (loc (((s * ρ - r + (r - r_z) / 2 : ℝ) / ρ : ℂ) * v)) := by
    -- Take a fixed basepoint `p₁ = loc (t₁ * v) ∈ Us` with `t₁` tiny!
    set t₁ : ℝ := min (min (δ_ball / (2 * ρ)) s) (1 / 4)
    have ht₁_pos : 0 < t₁ := lt_min (lt_min (div_pos hδ_ball_pos (by positivity)) hs_pos) (by norm_num)
    have ht₁_ball : t₁ * ρ < δ₀ := by
      have h1 : t₁ ≤ δ_ball / (2 * ρ) := le_trans (min_le_left _ _) (min_le_left _ _)
      have h2 : t₁ * ρ ≤ δ_ball / 2 := by
        have := mul_le_mul_of_nonneg_right h1 (le_of_lt hv)
        have hEq : δ_ball / (2 * ρ) * ρ = δ_ball / 2 := by field_simp [ne_of_gt hv]
        linarith
      linarith [min_le_left δ₀ δ₁]
    have ht₁_2s : t₁ < 2 * s := by
      have : t₁ ≤ s := le_trans (min_le_left _ _) (min_le_right _ _)
      linarith
    set p₁ : ℂ := loc ((t₁ : ℂ) * v)
    have hp₁_Us : p₁ ∈ Us := hloc_Us t₁ ht₁_pos ht₁_ball ht₁_2s
    have hUs_pconn : IsPathConnected Us :=
      hUs_open.isConnected_iff_isPathConnected.mp hUs_conn
    obtain ⟨γ, hγ_mem⟩ := hUs_pconn.joinedIn p₁ hp₁_Us z hz
    have hcomp_img : IsCompact ((fun w => ‖P.eval w - (s : ℂ) * v‖) '' Set.range γ) :=
      (isCompact_range γ.continuous).image
        (continuous_norm.comp (P.continuous.sub continuous_const))
    obtain ⟨rmax, hrmax_mem, hrmax⟩ :=
      hcomp_img.exists_isMaxOn ⟨_, ⟨p₁, ⟨0, γ.source⟩, rfl⟩⟩ continuousOn_id
    rcases hrmax_mem with ⟨_, ⟨t_m, rfl⟩, hrmax_eq⟩
    have hrmax_nn : 0 ≤ rmax := by rw [← hrmax_eq]; exact norm_nonneg _
    have hrmax_lt : rmax < s * ρ := by rw [← hrmax_eq]; exact hUs_sub (hγ_mem t_m)
    set r_z : ℝ := max ((rmax + s * ρ) / 2) ((s - t₁ / 2) * ρ)
    have hr_z_lt : r_z < s * ρ := max_lt (by linarith) (by nlinarith)
    have hr_z_pos : 0 < r_z := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hr_z_gap : s * ρ - r_z < δ_ball := by
      have h1 : t₁ ≤ δ_ball / (2 * ρ) := le_trans (min_le_left _ _) (min_le_left _ _)
      have h2 : t₁ * ρ ≤ δ_ball / 2 := by
        have := mul_le_mul_of_nonneg_right h1 (le_of_lt hv)
        have hEq : δ_ball / (2 * ρ) * ρ = δ_ball / 2 := by field_simp [ne_of_gt hv]
        linarith
      have h3 : (s - t₁ / 2) * ρ ≤ r_z := le_max_right _ _
      nlinarith [hδ_ball_pos]
    refine ⟨r_z, hr_z_pos, hr_z_lt, hr_z_gap, ?_⟩
    intro r hrz hr_lt
    -- Both `z` and `p₁` lie on `Set.range γ ⊆ {‖P - s v‖ < r}` (connected!),
    -- and the straight segment in target plane from `(t₁ * v)` to `((s ρ - r + (r - r_z)/2)/ρ * v)` lies in `ball 0 δ₀ ∩ {‖w - s v‖ < r}`!
    have hγ_in : Set.range γ ⊆ {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ < r} := by
      rintro _ ⟨u, rfl⟩
      have hle : ‖P.eval (γ u) - (s : ℂ) * v‖ ≤ rmax :=
        hrmax ⟨γ u, ⟨u, rfl⟩, rfl⟩
      have hrz_gt : rmax < r_z := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      change ‖P.eval (γ u) - (s : ℂ) * v‖ < r
      linarith
    set t₂ : ℝ := (s * ρ - r + (r - r_z) / 2) / ρ
    have ht₂_pos : 0 < t₂ := div_pos (by linarith) hv
    have ht₂_le_t₁ : t₂ ≤ t₁ := by
      have h1 : (s - t₁ / 2) * ρ ≤ r_z := le_max_right _ _
      dsimp [t₂]; rw [div_le_iff₀ hv]; nlinarith
    -- Segment `τ ↦ loc (τ * v)` for `τ ∈ [t₂, t₁]` is connected inside `{‖P - s v‖ < r}`!
    have hseg_in : (fun τ : ℝ => loc ((τ : ℂ) * v)) '' Set.Icc t₂ t₁ ⊆
        {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ < r} := by
      rintro _ ⟨τ, hτ, rfl⟩
      have hτ_ball : (τ : ℂ) * v ∈ Metric.ball (0 : ℂ) δ₀ := by
        rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (le_trans (le_of_lt ht₂_pos) hτ.1)]
        nlinarith [hτ.2, ht₁_ball]
      change ‖P.eval (loc ((τ : ℂ) * v)) - (s : ℂ) * v‖ < r
      rw [hloc_inv _ hτ_ball]
      have hfac : (τ : ℂ) * v - (s : ℂ) * v = ((τ - s : ℝ) : ℂ) * v := by push_cast; ring
      rw [hfac, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hτ_lt_s : τ < s := lt_of_le_of_lt hτ.2 (lt_of_le_of_lt (min_le_right _ _) (by linarith))
      rw [abs_of_neg (by linarith)]
      have h1 : (s - τ) * ρ ≤ (s - t₂) * ρ := by nlinarith [hτ.1]
      have h2 : (s - t₂) * ρ = r - (r - r_z) / 2 := by dsimp [t₂]; field_simp [ne_of_gt hv]; ring
      have h0 : -(τ - s) * ‖v‖ = (s - τ) * ρ := by dsimp [ρ]; ring
      linarith
    have hseg_conn : IsPreconnected ((fun τ : ℝ => loc ((τ : ℂ) * v)) '' Set.Icc t₂ t₁) := by
      refine (isPreconnected_Icc).image _ ?_
      refine hloc_diff.continuousOn.comp (Complex.continuous_ofReal.mul continuous_const).continuousOn ?_
      intro τ hτ
      rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (le_trans (le_of_lt ht₂_pos) hτ.1)]
      nlinarith [hτ.2, ht₁_ball]
    have hγ_conn : IsPreconnected (Set.range γ) := isPreconnected_range γ.continuous
    have hunion_conn : IsPreconnected ((fun τ : ℝ => loc ((τ : ℂ) * v)) '' Set.Icc t₂ t₁ ∪ Set.range γ) :=
      hseg_conn.union p₁ ⟨t₁, ⟨ht₂_le_t₁, le_rfl⟩, rfl⟩ ⟨0, γ.source⟩ hγ_conn
    have hbase : loc (((s * ρ - r + (r - r_z) / 2 : ℝ) / ρ : ℂ) * v) = loc ((t₂ : ℂ) * v) := by
      dsimp [t₂]; push_cast; rfl
    rw [hbase]
    exact hunion_conn.subset_connectedComponentIn (Or.inl ⟨t₂, ⟨le_rfl, ht₂_le_t₁⟩, rfl⟩)
      (union_subset hseg_in hγ_in) (Or.inr ⟨1, γ.target⟩)
  obtain ⟨r_z, hr_z_pos, hr_z_lt, hr_z_gap, hz_in_Ur⟩ := hex_rz
  -- Choose `η > 0` and `r₀ ∈ [r_z, s ρ)` so `w_r(M u) = loc (s v + r M u)` is well-defined and disjoint from `z`
  set η : ℝ := min (1 / 4) (δ_ball / (12 * s * ρ))
  have hη_pos : 0 < η := lt_min (by norm_num) (div_pos hδ_ball_pos (by positivity))
  have hη_lt : η ≤ 1 / 4 := min_le_left _ _
  set r₀ : ℝ := max r_z (s * ρ - δ_ball / 4)
  have hr₀_lt : r₀ < s * ρ := max_lt hr_z_lt (by linarith)
  have hr₀_pos : 0 < r₀ := lt_of_lt_of_le hr_z_pos (le_max_left _ _)
  have harg_small : ∀ (r : ℝ) (u : ℂ), r₀ ≤ r → r ≤ s * ρ → u ∈ Metric.closedBall (0 : ℂ) η →
      (s : ℂ) * v + (r : ℂ) * M u ∈ Metric.ball (0 : ℂ) δ_ball := by
    intro r u hr1 hr2 hu
    have hu_le : ‖u‖ ≤ η := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
    have hM_diff : ‖M u - ζ₀‖ ≤ 3 * ‖u‖ := by
      dsimp [M]
      have h1 : ζ₀ * ((1 - u) / (1 + u)) - ζ₀ = ζ₀ * (-2 * u / (1 + u)) := by
        have hne : 1 + u ≠ 0 := by
          intro h0; have := congr_arg norm (eq_neg_of_add_eq_zero_right h0)
          simp at this; linarith
        field_simp [hne]; ring
      rw [h1, norm_mul, hζ₀_norm, one_mul, norm_div, norm_mul, norm_neg, Complex.norm_ofNat]
      have hden : 3 / 4 ≤ ‖1 + u‖ := by
        have := norm_sub_norm_le (1 : ℂ) (-u); simp at this; linarith
      rw [div_le_iff₀ (by linarith)]
      nlinarith [norm_nonneg u]
    have hsplit : (s : ℂ) * v + (r : ℂ) * M u =
        (((r - s * ρ : ℝ) : ℂ)) * ζ₀ + (r : ℂ) * (M u - ζ₀) := by
      have hsv' := hsv_add
      push_cast at hsv' ⊢
      linear_combination hsv'
    rw [Metric.mem_ball, dist_zero_right, hsplit]
    have h1 : ‖(((r - s * ρ : ℝ) : ℂ)) * ζ₀‖ ≤ δ_ball / 4 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hζ₀_norm, mul_one, abs_of_nonpos (by linarith)]
      linarith [le_max_right r_z (s * ρ - δ_ball / 4)]
    have h2 : ‖(r : ℂ) * (M u - ζ₀)‖ ≤ δ_ball / 4 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt (lt_of_lt_of_le hr₀_pos hr1))]
      have hη_le : η ≤ δ_ball / (12 * s * ρ) := min_le_right _ _
      have h3 : 3 * η * (s * ρ) ≤ δ_ball / 4 := by
        have := mul_le_mul_of_nonneg_right hη_le (by positivity : 0 ≤ 3 * (s * ρ))
        have heq : δ_ball / (12 * s * ρ) * (3 * (s * ρ)) = δ_ball / 4 := by field_simp [ne_of_gt hsρ_pos]; ring
        linarith
      calc
        r * ‖M u - ζ₀‖ ≤ (s * ρ) * (3 * η) :=
          mul_le_mul hr2 (le_trans hM_diff (by linarith)) (norm_nonneg _) (le_of_lt hsρ_pos)
        _ = 3 * η * (s * ρ) := by ring
        _ ≤ δ_ball / 4 := h3
    calc
      ‖(((r - s * ρ : ℝ) : ℂ)) * ζ₀ + (r : ℂ) * (M u - ζ₀)‖
          ≤ ‖(((r - s * ρ : ℝ) : ℂ)) * ζ₀‖ + ‖(r : ℂ) * (M u - ζ₀)‖ := norm_add_le _ _
      _ ≤ δ_ball / 4 + δ_ball / 4 := add_le_add h1 h2
      _ < δ_ball := by linarith
  -- Define `wr r u := loc (s v + r M u)` and the normalized Riemann map `φ_s : U_s → 𝔻` (`φ_s z = 0`, `φ_s' z > 0`)!
  let wr : ℝ → ℂ → ℂ := fun r u => loc ((s : ℂ) * v + (r : ℂ) * M u)
  have hξz_re : 0 < (ξ z).re := hξ_bij.mapsTo hz
  have hξ'_z : deriv ξ z ≠ 0 := deriv_ne_zero_of_injOn hUs_open hξ_diff hξ_bij.injOn z hz
  -- Normalized Riemann map `φs : U_s → 𝔻` with `φs z = 0` and `(deriv φs z).re > 0, (deriv φs z).im = 0`
  let rot : ℂ := star (deriv ξ z) / (‖deriv ξ z‖ : ℂ)
  have hrot_norm : ‖rot‖ = 1 := by
    dsimp [rot]; rw [norm_div, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr hξ'_z)]
  let φs : ℂ → ℂ := fun w => rot * ((ξ w - ξ z) / (ξ w + star (ξ z)))
  have hφs_norm_lt1 : ∀ w ∈ Us, ‖φs w‖ < 1 := by
    intro w hw
    have hw_re : 0 < (ξ w).re := hξ_bij.mapsTo hw
    dsimp [φs]; rw [norm_mul, hrot_norm, one_mul, norm_div]
    have hden_pos : 0 < ‖ξ w + (starRingEnd ℂ) (ξ z)‖ := norm_pos_iff.mpr (by
      intro h0; have := congr_arg Complex.re h0; simp at this; linarith)
    rw [div_lt_one hden_pos]
    have hsq : ‖ξ w - ξ z‖ ^ 2 < ‖ξ w + (starRingEnd ℂ) (ξ z)‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
        Complex.conj_re, Complex.conj_im]
      nlinarith
    nlinarith [norm_nonneg (ξ w - ξ z), norm_nonneg (ξ w + (starRingEnd ℂ) (ξ z))]
  have hφs_diff : DifferentiableOn ℂ φs Us := by
    refine (differentiableOn_const rot).mul ((hξ_diff.sub (differentiableOn_const (ξ z))).div
      (hξ_diff.add (differentiableOn_const (star (ξ z)))) (fun w hw h0 => ?_))
    have hw_re : 0 < (ξ w).re := hξ_bij.mapsTo hw
    have := congr_arg Complex.re h0; simp at this; linarith
  have hφs_bij : BijOn φs Us (Metric.ball 0 1) := by
    refine ⟨fun w hw => by rw [Metric.mem_ball, dist_zero_right]; exact hφs_norm_lt1 w hw, ?_, ?_⟩
    · intro w₁ hw₁ w₂ hw₂ heq
      have hrot_ne : rot ≠ 0 := norm_pos_iff.mp (by rw [hrot_norm]; exact zero_lt_one)
      have hq := mul_left_cancel₀ hrot_ne heq
      have hd1 : ξ w₁ + star (ξ z) ≠ 0 := fun h0 => by
        have := congr_arg Complex.re h0; simp at this
        linarith [show 0 < (ξ w₁).re from hξ_bij.mapsTo hw₁]
      have hd2 : ξ w₂ + star (ξ z) ≠ 0 := fun h0 => by
        have := congr_arg Complex.re h0; simp at this
        linarith [show 0 < (ξ w₂).re from hξ_bij.mapsTo hw₂]
      have hcross : (ξ w₁ - ξ z) * (ξ w₂ + star (ξ z)) = (ξ w₂ - ξ z) * (ξ w₁ + star (ξ z)) :=
        (div_eq_div_iff hd1 hd2).mp hq
      have hdiff : (ξ w₁ - ξ w₂) * (ξ z + star (ξ z)) = 0 := by linear_combination hcross
      have hre_ne : ξ z + star (ξ z) ≠ 0 := fun h0 => by
        have := congr_arg Complex.re h0; simp at this; linarith
      exact hξ_bij.injOn hw₁ hw₂ (sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hre_ne))
    · intro u hu
      have hu1 : ‖u‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hu
      set u' : ℂ := rot⁻¹ * u
      have hu'1 : ‖u'‖ < 1 := by dsimp [u']; rw [norm_mul, norm_inv, hrot_norm, inv_one, one_mul]; exact hu1
      have h1mu' : 1 - u' ≠ 0 := fun h0 => by
        have : u' = 1 := (sub_eq_zero.mp h0).symm
        rw [this, norm_one] at hu'1; exact lt_irrefl 1 hu'1
      set ζw : ℂ := (ξ z + u' * star (ξ z)) / (1 - u')
      have hζw_re : 0 < ζw.re := by
        dsimp [ζw]
        rw [Complex.div_re]
        have hpos_den : 0 < Complex.normSq (1 - u') := Complex.normSq_pos.mpr h1mu'
        have hnum : ((ξ z + u' * (starRingEnd ℂ) (ξ z)).re * (1 - u').re + (ξ z + u' * (starRingEnd ℂ) (ξ z)).im * (1 - u').im) =
            (ξ z).re * (1 - ‖u'‖ ^ 2) := by
          rw [← Complex.normSq_eq_norm_sq]
          simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
            Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im,
            Complex.conj_re, Complex.conj_im]
          ring
        rw [← add_div, hnum]
        exact div_pos (mul_pos hξz_re (by nlinarith [norm_nonneg u'])) hpos_den
      obtain ⟨w, hw, hξw⟩ := hξ_bij.surjOn hζw_re
      refine ⟨w, hw, ?_⟩
      dsimp [φs]
      rw [hξw]
      have hrot_ne : rot ≠ 0 := norm_pos_iff.mp (by rw [hrot_norm]; exact zero_lt_one)
      have hden_ne : ζw + (starRingEnd ℂ) (ξ z) ≠ 0 := fun h0 => by
        have := congr_arg Complex.re h0; simp at this; linarith
      have hnum_eq : ζw - ξ z = u' * (ξ z + (starRingEnd ℂ) (ξ z)) / (1 - u') := by
        dsimp [ζw]; field_simp [h1mu']; ring
      have hden_eq : ζw + (starRingEnd ℂ) (ξ z) = (ξ z + (starRingEnd ℂ) (ξ z)) / (1 - u') := by
        dsimp [ζw]; field_simp [h1mu']; ring
      have hre_ne : ξ z + (starRingEnd ℂ) (ξ z) ≠ 0 := fun h0 => by
        have := congr_arg Complex.re h0; simp at this; linarith
      rw [hnum_eq, hden_eq]
      dsimp [u']
      have hrot_sub_ne : rot - u ≠ 0 := fun h0 => by
        have h1 : rot = u := sub_eq_zero.mp h0
        have h2 : ‖rot‖ = ‖u‖ := congr_arg norm h1
        rw [hrot_norm] at h2; linarith
      field_simp [h1mu', hre_ne, hrot_ne, hrot_sub_ne]
  have hφs_z : φs z = 0 := by simp [φs]
  have hφs'_z : deriv φs z = (((‖deriv ξ z‖ / (2 * (ξ z).re) : ℝ)) : ℂ) := by
    have h1 : HasDerivAt (fun w => ξ w - ξ z) (deriv ξ z) z :=
      (hξ_diff.differentiableAt (hUs_open.mem_nhds hz)).hasDerivAt.sub_const (ξ z)
    have h2 : HasDerivAt (fun w => ξ w + star (ξ z)) (deriv ξ z) z :=
      (hξ_diff.differentiableAt (hUs_open.mem_nhds hz)).hasDerivAt.add_const (star (ξ z))
    have hden_eq : ξ z + star (ξ z) = ((2 * (ξ z).re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp; ring
    have hden_ne : ξ z + star (ξ z) ≠ 0 := by
      rw [hden_eq]; exact_mod_cast (by linarith : (2 * (ξ z).re : ℝ) ≠ 0)
    have hq : HasDerivAt φs
        (rot * ((deriv ξ z * (ξ z + star (ξ z)) - (ξ z - ξ z) * deriv ξ z) / (ξ z + star (ξ z)) ^ 2)) z :=
      (h1.div h2 hden_ne).const_mul rot
    rw [hq.deriv, sub_self, zero_mul, sub_zero]
    dsimp [rot]
    simp only [Complex.star_def] at hden_eq ⊢
    rw [hden_eq]
    have hcs : (starRingEnd ℂ) (deriv ξ z) * deriv ξ z = ((‖deriv ξ z‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm]; have h := Complex.mul_conj (deriv ξ z); rw [Complex.normSq_eq_norm_sq] at h; exact h
    have hne1 : ((‖deriv ξ z‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hξ'_z
    have hne2 : ((2 * (ξ z).re : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (2 * (ξ z).re : ℝ) ≠ 0)
    calc
      (starRingEnd ℂ) (deriv ξ z) / ((‖deriv ξ z‖ : ℝ) : ℂ) * (deriv ξ z * ((2 * (ξ z).re : ℝ) : ℂ) / ((2 * (ξ z).re : ℝ) : ℂ) ^ 2)
          = ((starRingEnd ℂ) (deriv ξ z) * deriv ξ z) / (((‖deriv ξ z‖ : ℝ) : ℂ) * ((2 * (ξ z).re : ℝ) : ℂ)) := by
              field_simp [hne1, hne2]
      _ = ((‖deriv ξ z‖ ^ 2 : ℝ) : ℂ) / (((‖deriv ξ z‖ : ℝ) : ℂ) * ((2 * (ξ z).re : ℝ) : ℂ)) := by rw [hcs]
      _ = (((‖deriv ξ z‖ / (2 * (ξ z).re) : ℝ)) : ℂ) := by
            push_cast; field_simp [hne1, hne2]
  -- Define `gs(u) := -Real.log ‖φs (wr (s * ρ) u)‖` on `closedBall 0 η ∩ {Re u ≥ 0}` (0 on `Re u = 0`)
  let gs : ℂ → ℝ := fun u => if 0 < u.re then -Real.log ‖φs (wr (s * ρ) u)‖ else 0
  have hgs_semi :
      4 * (ξ z).re = (2 / (Real.pi * η)) *
        ∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
          Real.cos θ * gs ((η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) :=
    cor_2_2_gs_semicircle_identity hv hs_pos hUs_comp hUs_open hUs_sub hξ_diff hξ_bij hξ_asymp
      hz hz_ne0 hδ₀ hloc_diff hloc0 hloc_inv hloc_Us hloc_cont0 hloc_away_z
      hη_pos hη_lt hr₀_lt harg_small hrot_norm hφs_norm_lt1 hφs_diff hφs_bij hφs_z
  -- Now for every regular level `r ∈ [r₀, s ρ)`, construct `U^{(r)}`, `φ_r`, `Ω_r*`, `ψ_r`,
  -- apply `mixed_grunsky_inequality` at `a_t = wr r t` and `a'_t = wr r (-t)`, and take `t ↓ 0`!
  -- Regular levels: `r ∈ (r₀, s ρ)` avoiding the finite set of critical values `{‖P c - s v‖ | P' c = 0}`
  have hcrit_fin : (criticalPoints P).Finite := by
    rw [criticalPoints_eq_coe_finset hd hP.1]; exact Finset.finite_toSet _
  set bad_r : Set ℝ := (fun c : ℂ => ‖P.eval c - (s : ℂ) * v‖) '' criticalPoints P
  have hbad_fin : bad_r.Finite := hcrit_fin.image _
  -- Because `bad_r` is finite, there exists `r_reg ∈ [r₀, s ρ)` with NO bad levels in `(r_reg, s ρ)`!
  have hex_rreg : ∃ r_reg : ℝ, r₀ ≤ r_reg ∧ r_reg < s * ρ ∧
      ∀ r : ℝ, r_reg < r → r < s * ρ → ∀ c : ℂ, P.derivative.eval c = 0 → ‖P.eval c - (s : ℂ) * v‖ ≠ r := by
    set below : Finset ℝ := hbad_fin.toFinset.filter (fun x => x < s * ρ)
    by_cases hne : below.Nonempty
    · obtain ⟨rmax, hrmax_mem, hrmax_max⟩ := below.exists_max_image id hne
      have hrmax_lt : rmax < s * ρ := (Finset.mem_filter.mp hrmax_mem).2
      refine ⟨max r₀ rmax, le_max_left _ _, max_lt hr₀_lt hrmax_lt, ?_⟩
      intro r hr1 hr2 c hc heq
      have hmem : ‖P.eval c - (s : ℂ) * v‖ ∈ below :=
        Finset.mem_filter.mpr ⟨hbad_fin.mem_toFinset.mpr ⟨c, hc, rfl⟩, by rw [heq]; exact hr2⟩
      have hle := hrmax_max _ hmem
      dsimp only [id] at hle
      linarith [le_max_right r₀ rmax, heq]
    · refine ⟨r₀, le_rfl, hr₀_lt, ?_⟩
      intro r _ hr2 c hc heq
      exact hne ⟨‖P.eval c - (s : ℂ) * v‖,
        Finset.mem_filter.mpr ⟨hbad_fin.mem_toFinset.mpr ⟨c, hc, rfl⟩, by rw [heq]; exact hr2⟩⟩
  obtain ⟨r_reg, hr_reg_ge, hr_reg_lt, hreg_all⟩ := hex_rreg
  -- For EVERY `r ∈ (r_reg, s ρ)`, define `Ur r` = component of `{‖P - s v‖ < r}` containing `z`
  let Ur : ℝ → Set ℂ := fun r => connectedComponentIn {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ < r} z
  have hUr_props : ∀ r : ℝ, r_reg < r → r < s * ρ →
      IsOpen (Ur r) ∧ IsConnected (Ur r) ∧ Ur r ⊆ Us ∧
      z ∈ Ur r ∧ (∀ b ∈ frontier (Ur r), ‖P.eval b - (s : ℂ) * v‖ = r) ∧
      HasNoHoles (Ur r) := by
    intro r hr1 hr2
    have hPz_lt : ‖P.eval z - (s : ℂ) * v‖ < r := by
      have hz_in := hz_in_Ur r (lt_of_le_of_lt (le_max_left _ _) (lt_of_le_of_lt hr_reg_ge hr1)) hr2
      exact connectedComponentIn_subset {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ < r} _ hz_in
    have hS_open : IsOpen {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ < r} :=
      isOpen_lt (continuous_norm.comp (P.continuous.sub continuous_const)) continuous_const
    have hopen : IsOpen (Ur r) := hS_open.connectedComponentIn
    have hconn : IsConnected (Ur r) := ⟨⟨z, mem_connectedComponentIn hPz_lt⟩, isPreconnected_connectedComponentIn⟩
    have hsub_Us : Ur r ⊆ Us := by
      rcases hUs_comp with ⟨p₀, _, hUs_eq⟩
      rw [hUs_eq] at hz ⊢
      rw [connectedComponentIn_eq hz]
      exact hconn.isPreconnected.subset_connectedComponentIn (mem_connectedComponentIn hPz_lt)
        (fun w hw => lt_trans (show ‖P.eval w - (s : ℂ) * v‖ < r from connectedComponentIn_subset _ z hw) hr2)
    have hfront : ∀ b ∈ frontier (Ur r), ‖P.eval b - (s : ℂ) * v‖ = r := by
      intro b hb
      have hle : ‖P.eval b - (s : ℂ) * v‖ ≤ r := by
        have hcl : closure (Ur r) ⊆ {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ ≤ r} :=
          closure_minimal (fun w hw => le_of_lt (show ‖P.eval w - (s : ℂ) * v‖ < r from connectedComponentIn_subset _ z hw))
            (isClosed_le (continuous_norm.comp (P.continuous.sub continuous_const)) continuous_const)
        exact hcl hb.1
      rcases lt_or_eq_of_le hle with hlt | heq
      · exfalso
        -- If `‖P b - s v‖ < r`, then a small ball around `b` lies in `{‖P - s v‖ < r}` and meets `Ur r`, so `b ∈ Ur r`!
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hS_open b hlt
        obtain ⟨y, hyU, hy_dist⟩ := Metric.mem_closure_iff.mp hb.1 ε hε
        have hy_ball : y ∈ Metric.ball b ε := Metric.mem_ball.mpr (by rwa [dist_comm])
        have hu_conn := hconn.isPreconnected.union y hyU hy_ball (convex_ball b ε).isPreconnected
        have hbU : b ∈ Ur r :=
          hu_conn.subset_connectedComponentIn (Or.inl (mem_connectedComponentIn hPz_lt))
            (union_subset (connectedComponentIn_subset _ z) hball) (Or.inr (Metric.mem_ball_self hε))
        exact hb.2 (by rwa [hopen.interior_eq])
      · exact heq
    have hnh : HasNoHoles (Ur r) :=
      hasNoHoles_polySublevel_component P ((s : ℂ) * v) r (by rw [hP.1]; omega) hPz_lt
    exact ⟨hopen, hconn, hsub_Us, mem_connectedComponentIn hPz_lt, hfront, hnh⟩
  have hex_maps : ∀ r : ℝ, r_reg < r → r < s * ρ →
      ∃ (φr ψr_in : ℂ → ℂ),
        DifferentiableOn ℂ φr (Ur r) ∧ DifferentiableOn ℂ ψr_in (Metric.ball 0 1) ∧
        BijOn φr (Ur r) (Metric.ball 0 1) ∧ BijOn ψr_in (Metric.ball 0 1) (Ur r) ∧
        (∀ w ∈ Ur r, ψr_in (φr w) = w) ∧ (∀ w ∈ Metric.ball (0 : ℂ) 1, φr (ψr_in w) = w) ∧
        φr z = 0 ∧ 0 < (deriv φr z).re ∧ (deriv φr z).im = 0 ∧
        (∀ w ∈ Ur r, ‖φs w‖ ≤ ‖φr w‖) ∧
        (2 / (Real.pi * η) *
          ∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
            Real.cos θ * (-Real.log ‖φr (wr r ((η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))‖)) / (2 * (d : ℝ)) ≤
          (r / (‖P.derivative.eval (wr r 0)‖ * ‖wr r 0 - z‖)) ^ 2 := fun r hr1 hr2 => by
    obtain ⟨hUr_open, hUr_conn, hUr_sub_Us, hz_Ur, hUr_front, hUr_nh⟩ := hUr_props r hr1 hr2
    exact cor_2_2_regular_level_bound hd hP hv hs_pos hz_ne0 hδ₀ hloc_diff hloc0 hloc_inv hloc_away_z
      hr_z_pos hr_z_gap hz_in_Ur hη_pos hη_lt hr₀_pos hr₀_lt harg_small (le_max_left _ _)
      hφs_norm_lt1 hφs_diff hφs_z hr_reg_ge hr1 hr2 hreg_all hUr_open hUr_conn hUr_sub_Us hz_Ur hUr_front hUr_nh
  -- Pick a sequence `r_n ↑ s * ρ` in `(r_reg, s * ρ)` and apply Montel + Hurwitz + Schwarz equality + Dominated Convergence!
  let rn : ℕ → ℝ := fun n => s * ρ - (s * ρ - r_reg) / ((n : ℝ) + 2)
  have hrn_in : ∀ n : ℕ, r_reg < rn n ∧ rn n < s * ρ := fun n => by
    have hdiff : 0 < s * ρ - r_reg := sub_pos.mpr hr_reg_lt
    have hden : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hlt : (s * ρ - r_reg) / ((n : ℝ) + 2) < s * ρ - r_reg := (div_lt_self hdiff hden)
    dsimp [rn]; constructor <;> linarith [div_pos hdiff (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
  have hrn_mono : Monotone rn := fun m n hmn => by
    dsimp [rn]
    have hdiff : 0 < s * ρ - r_reg := sub_pos.mpr hr_reg_lt
    have hle : (s * ρ - r_reg) / ((n : ℝ) + 2) ≤ (s * ρ - r_reg) / ((m : ℝ) + 2) :=
      div_le_div_of_nonneg_left (le_of_lt hdiff) (by positivity) (by linarith [show (m : ℝ) ≤ (n : ℝ) by exact_mod_cast hmn])
    linarith
  have hrn_lim : Tendsto rn atTop (𝓝 (s * ρ)) := by
    have h0 : Tendsto (fun n : ℕ => (s * ρ - r_reg) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      have h2 := h1.const_mul (s * ρ - r_reg)
      simpa [mul_zero] using h2.congr (fun n => by push_cast; ring)
    simpa [rn, sub_zero] using tendsto_const_nhds.sub h0
  choose φn ψn hφn_diff hψn_diff hφn_bij hψn_bij hleft_n hright_n hφn_z hφn'_re hφn'_im hdom_n hineq_n using
    fun n => hex_maps (rn n) (hrn_in n).1 (hrn_in n).2
  -- Step 5: Quantitative Harnack-Schwarz convergence `φn n (wr (rn n) u) → φs (wr (s ρ) u)` + Dominated Convergence!
  -- Define `fn n := φs ∘ ψn n : 𝔻 → 𝔻` (`fn n 0 = 0`, `deriv (fn n) 0 ∈ (0, 1]`).
  let fn : ℕ → ℂ → ℂ := fun n w => φs (ψn n w)
  have hfn_diff : ∀ n : ℕ, DifferentiableOn ℂ (fn n) (Metric.ball 0 1) := fun n =>
    hφs_diff.comp (hψn_diff n) (fun w hw => (hUr_props (rn n) (hrn_in n).1 (hrn_in n).2).2.2.1 ((hψn_bij n).mapsTo hw))
  have hfn_maps : ∀ n : ℕ, MapsTo (fn n) (Metric.ball 0 1) (Metric.closedBall 0 1) := fun n w hw =>
    Metric.ball_subset_closedBall (by
      rw [Metric.mem_ball, dist_zero_right]
      exact hφs_norm_lt1 _ ((hUr_props (rn n) (hrn_in n).1 (hrn_in n).2).2.2.1 ((hψn_bij n).mapsTo hw)))
  have hfn0 : ∀ n : ℕ, fn n 0 = 0 := fun n => by
    calc fn n 0 = φs (ψn n (φn n z)) := by dsimp [fn]; rw [hφn_z n]
      _ = φs z := by rw [hleft_n n z (hUr_props (rn n) (hrn_in n).1 (hrn_in n).2).2.2.2.1]
      _ = 0 := hφs_z
  -- Every compact subset `K ⊆ Us` is contained in `Ur (rn n)` for all large `n`!
  have hexhaust : ∀ K : Set ℂ, IsCompact K → K ⊆ Us → ∃ N : ℕ, ∀ n ≥ N, K ⊆ Ur (rn n) := by
    intro K hK hK_sub
    have hUr_open_n : ∀ n : ℕ, IsOpen (Ur (rn n)) := fun n => (hUr_props (rn n) (hrn_in n).1 (hrn_in n).2).1
    have hUr_mono : ∀ m n : ℕ, m ≤ n → Ur (rn m) ⊆ Ur (rn n) := by
      intro m n hmn
      have hm := hUr_props (rn m) (hrn_in m).1 (hrn_in m).2
      have hrm_le : rn m ≤ rn n := hrn_mono hmn
      exact hm.2.1.isPreconnected.subset_connectedComponentIn hm.2.2.2.1
        (fun w hw => lt_of_lt_of_le (show ‖P.eval w - (s : ℂ) * v‖ < rn m from connectedComponentIn_subset _ z hw) hrm_le)
    have hcov : K ⊆ ⋃ n : ℕ, Ur (rn n) := by
      intro w hw
      have hw_Us : w ∈ Us := hK_sub hw
      have hUs_pconn : IsPathConnected Us := hUs_open.isConnected_iff_isPathConnected.mp hUs_conn
      obtain ⟨γ, hγ⟩ := hUs_pconn.joinedIn z hz w hw_Us
      have hcomp_img : IsCompact ((fun x => ‖P.eval x - (s : ℂ) * v‖) '' Set.range γ) :=
        (isCompact_range γ.continuous).image (continuous_norm.comp (P.continuous.sub continuous_const))
      obtain ⟨rm, ⟨_, ⟨t_m, rfl⟩, hrm_eq⟩, hrm_max⟩ :=
        hcomp_img.exists_isMaxOn ⟨_, ⟨z, ⟨0, γ.source⟩, rfl⟩⟩ continuousOn_id
      have hrm_lt : rm < s * ρ := by rw [← hrm_eq]; exact hUs_sub (hγ t_m)
      obtain ⟨n, hn⟩ := (hrn_lim.eventually (Ioi_mem_nhds hrm_lt)).exists
      refine Set.mem_iUnion.mpr ⟨n, ?_⟩
      exact (isPreconnected_range γ.continuous).subset_connectedComponentIn ⟨0, γ.source⟩
        (by
          rintro _ ⟨u, rfl⟩
          exact lt_of_le_of_lt (hrm_max ⟨_, ⟨u, rfl⟩, rfl⟩) hn)
        ⟨1, γ.target⟩
    obtain ⟨F, hF_cov⟩ := hK.elim_finite_subcover (fun n => Ur (rn n)) hUr_open_n hcov
    set N : ℕ := F.sup id
    refine ⟨N, fun n hn w hw => ?_⟩
    rcases Set.mem_iUnion₂.mp (hF_cov hw) with ⟨m, hmF, hwm⟩
    exact hUr_mono m n (le_trans (Finset.le_sup (f := id) hmF) hn) hwm
  -- Prove `(deriv (fn n) 0).re → 1` as `n → ∞`!
  have hfn'_real : ∀ n : ℕ, (deriv (fn n) 0).im = 0 ∧ 0 < (deriv (fn n) 0).re ∧ (deriv (fn n) 0).re ≤ 1 := by
    intro n
    have hz_Ur := (hUr_props (rn n) (hrn_in n).1 (hrn_in n).2).2.2.2.1
    have hUr_open := (hUr_props (rn n) (hrn_in n).1 (hrn_in n).2).1
    have hψ0 : ψn n 0 = z := by
      calc ψn n 0 = ψn n (φn n z) := by rw [hφn_z n]
        _ = z := hleft_n n z hz_Ur
    have hmul_inv : deriv (φn n) z * deriv (ψn n) 0 = 1 := by
      have h1 : HasDerivAt (fun u => φn n (ψn n u)) (deriv (φn n) z * deriv (ψn n) 0) 0 := by
        have hf : HasDerivAt (φn n) (deriv (φn n) z) (ψn n 0) := by
          rw [hψ0]; exact (hφn_diff n |>.differentiableAt (hUr_open.mem_nhds hz_Ur)).hasDerivAt
        have hg : HasDerivAt (ψn n) (deriv (ψn n) 0) 0 :=
          (hψn_diff n |>.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))).hasDerivAt
        exact hf.comp 0 hg
      have h2 : HasDerivAt (fun u => φn n (ψn n u)) 1 0 :=
        (hasDerivAt_id 0).congr_of_eventuallyEq (Filter.eventually_of_mem (Metric.ball_mem_nhds 0 zero_lt_one) (hright_n n))
      exact h1.unique h2
    have hchain : deriv (fn n) 0 = deriv φs z * deriv (ψn n) 0 := by
      have h1 : HasDerivAt (fn n) (deriv φs z * deriv (ψn n) 0) 0 := by
        have hf : HasDerivAt φs (deriv φs z) (ψn n 0) := by
          rw [hψ0]; exact (hφs_diff.differentiableAt (hUs_open.mem_nhds hz)).hasDerivAt
        have hg : HasDerivAt (ψn n) (deriv (ψn n) 0) 0 :=
          (hψn_diff n |>.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))).hasDerivAt
        exact hf.comp 0 hg
      exact h1.deriv
    have hφn'_eq : deriv (φn n) z = (((deriv (φn n) z).re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [hφn'_im n]
    have hψ'_eq : deriv (ψn n) 0 = ((((deriv (φn n) z).re)⁻¹ : ℝ) : ℂ) := by
      rw [hφn'_eq] at hmul_inv
      have hne : (((deriv (φn n) z).re : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt (hφn'_re n)
      have := eq_inv_of_mul_eq_one_right hmul_inv
      simpa [Complex.ofReal_inv] using this
    have hfn'_val : deriv (fn n) 0 = (((‖deriv ξ z‖ / (2 * (ξ z).re) * ((deriv (φn n) z).re)⁻¹ : ℝ)) : ℂ) := by
      rw [hchain, hφs'_z, hψ'_eq, ← Complex.ofReal_mul]
    have hnorm_le1 : ‖deriv (fn n) 0‖ ≤ 1 :=
      Complex.norm_deriv_le_one_of_mapsTo_ball (hfn_diff n) (by simpa [hfn0 n] using hfn_maps n) zero_lt_one
    rw [hfn'_val] at hnorm_le1 ⊢
    have hpos : 0 < ‖deriv ξ z‖ / (2 * (ξ z).re) * ((deriv (φn n) z).re)⁻¹ :=
      mul_pos (div_pos (norm_pos_iff.mpr hξ'_z) (by linarith)) (inv_pos.mpr (hφn'_re n))
    rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt hpos)] at hnorm_le1
    refine ⟨Complex.ofReal_im _, ?_, ?_⟩
    · rwa [Complex.ofReal_re]
    · rwa [Complex.ofReal_re]
  have hfn'_lim : Tendsto (fun n => (deriv (fn n) 0).re) atTop (𝓝 1) :=
    cor_2_2_fn_deriv_tendsto_one hz hUs_open hφs_diff hφs_bij hφs_z hφn_diff hφn_bij hleft_n hφn_z
      hexhaust hfn_diff hfn'_real
  have hfn_quant : ∀ (n : ℕ) (w : ℂ) (hw : w ∈ Metric.ball (0 : ℂ) 1),
      ‖fn n w - w‖ ^ 2 ≤ 2 * ((1 + ‖w‖) / (1 - ‖w‖)) * (1 - (deriv (fn n) 0).re) :=
    fun n _ hw => cor_2_2_harnack_schwarz_quant (hfn_diff n) (hfn_maps n) (hfn0 n) hw
  -- Apply Dominated Convergence to the semicircle integral in `hineq_n` as `n → ∞`!
  -- Dominating constant: for ALL `n` and ALL `θ ∈ (-π/2, π/2)`, `0 ≤ -log ‖φn n (wr (rn n) (η e^{iθ}))‖ ≤ -log ‖φs (wr (rn n) (η e^{iθ}))‖ ≤ C_dom`!
  have hdom_const : ∃ C_dom : ℝ, 0 ≤ C_dom ∧ ∀ n : ℕ, ∀ θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2),
      0 ≤ -Real.log ‖φn n (wr (rn n) ((η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))‖ ∧
      -Real.log ‖φn n (wr (rn n) ((η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))‖ ≤ C_dom ∧
      wr (rn n) ((η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ∈ Ur (rn n) ∧
      ‖φn n (wr (rn n) ((η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))‖ ≠ 0 := by
    -- `wr r u` for `r ∈ [r₀, s ρ]` and `u ∈ closedBall 0 η` stays in `closedBall 0 (‖z‖ / 2)`,
    -- so on compact `K_arc := {w ∈ closedBall 0 (‖z‖/2) | w ∈ Us}`, wait: `φs` is continuous on `Us` and `φs w = 0 ↔ w = z`,
    -- and `‖φs w‖ ≥ c₀ > 0` for all `w ∈ Us ∩ closedBall 0 (‖z‖ / 2)`!
    -- Even cleaner: `‖φs w‖ = ‖(ξ w - ξ z)/(ξ w + star(ξ z))‖`, and `φsinv '' ball 0 c₀ ⊂ ball z (‖z‖/2)` for small `c₀ > 0`!
    have hinv_s := differentiableOn_invFunOn_of_bijOn hUs_open Metric.isOpen_ball hφs_diff hφs_bij
    set φsinv := Function.invFunOn φs Us
    have hφsinv0 : φsinv 0 = z := by
      calc φsinv 0 = φsinv (φs z) := by rw [hφs_z]
        _ = z := hinv_s.2.1 z hz
    have hc_inv0 : ContinuousAt φsinv 0 :=
      (hinv_s.1.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))).continuousAt
    obtain ⟨c₁, hc₁_pos, hc₁_ball⟩ := Metric.continuousAt_iff.mp hc_inv0 (‖z‖ / 2) (half_pos (norm_pos_iff.mpr hz_ne0))
    set c₀ : ℝ := min c₁ (1 / 2)
    have hc₀_pos : 0 < c₀ := lt_min hc₁_pos (by norm_num)
    have hc₀_lt1 : c₀ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    refine ⟨-Real.log c₀, by linarith [Real.log_neg hc₀_pos hc₀_lt1], fun n θ hθ => ?_⟩
    set u := (η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    have hu_cb : u ∈ Metric.closedBall (0 : ℂ) η := by
      rw [Metric.mem_closedBall, dist_zero_right]; dsimp [u]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hη_pos),
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hu_re : 0 < u.re := by
      dsimp [u]; simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
        zero_mul, sub_zero]
      exact mul_pos hη_pos (Real.cos_pos_of_mem_Ioo hθ)
    have hwr_Ur : wr (rn n) u ∈ Ur (rn n) :=
      cor_2_2_wr_r_in_Ur hv hs_pos hloc_diff hloc_inv hr_z_pos hr_z_gap hz_in_Ur hη_pos hη_lt hr₀_pos
        (le_max_left _ _) hr_reg_ge (hrn_in n).1 (hrn_in n).2 harg_small u ⟨hu_cb, hu_re⟩
    have hφs_ge : c₀ ≤ ‖φs (wr (rn n) u)‖ := by
      by_contra hlt; push Not at hlt
      have hlt1 : dist (φs (wr (rn n) u)) 0 < c₁ := by
        rw [dist_zero_right]; exact lt_of_lt_of_le hlt (min_le_left _ _)
      have hnear := hc₁_ball hlt1
      have hwr_Us : wr (rn n) u ∈ Us := (hUr_props (rn n) (hrn_in n).1 (hrn_in n).2).2.2.1 hwr_Ur
      rw [hinv_s.2.1 _ hwr_Us, hφsinv0, dist_eq_norm] at hnear
      have hmem := Metric.mem_ball.mp (Metric.ball_subset_ball (min_le_right _ _)
        (harg_small (rn n) u (le_trans hr_reg_ge (le_of_lt (hrn_in n).1)) (le_of_lt (hrn_in n).2) hu_cb))
      have hnear0 := hloc_away_z hmem
      rw [dist_eq_norm, hloc0, sub_zero] at hnear0
      change ‖wr (rn n) u‖ < ‖z‖ / 2 at hnear0
      have htri : ‖z‖ ≤ ‖wr (rn n) u - z‖ + ‖wr (rn n) u‖ := by
        calc ‖z‖ = ‖wr (rn n) u - (wr (rn n) u - z)‖ := by ring_nf
          _ ≤ ‖wr (rn n) u‖ + ‖wr (rn n) u - z‖ := norm_sub_le _ _
          _ = ‖wr (rn n) u - z‖ + ‖wr (rn n) u‖ := add_comm _ _
      linarith
    have hφn_ge : c₀ ≤ ‖φn n (wr (rn n) u)‖ := le_trans hφs_ge (hdom_n n _ hwr_Ur)
    have hφn_lt1 : ‖φn n (wr (rn n) u)‖ < 1 := by
      simpa [Metric.mem_ball, dist_zero_right] using (hφn_bij n).mapsTo hwr_Ur
    exact ⟨by linarith [Real.log_neg (lt_of_lt_of_le hc₀_pos hφn_ge) hφn_lt1],
      by linarith [Real.log_le_log hc₀_pos hφn_ge],
      hwr_Ur,
      ne_of_gt (lt_of_lt_of_le hc₀_pos hφn_ge)⟩
  have hptwise_lim : ∀ θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2),
      Tendsto (fun n => Real.cos θ * (-Real.log ‖φn n (wr (rn n) ((η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))‖))
        atTop (𝓝 (Real.cos θ * gs ((η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) :=
    fun _ hθ => cor_2_2_ptwise_lim hv hs_pos hUs_comp hUs_open hz hz_ne0 hloc_diff hloc0 hloc_inv hloc_Us
      hloc_away_z hη_pos hη_lt hr₀_lt harg_small hφs_diff hφs_bij hφs_z hrn_in hrn_mono hrn_lim
      hUr_props hφn_diff hψn_diff hφn_bij hψn_bij hleft_n hφn_z hexhaust hfn'_real hfn'_lim hfn_quant hθ
  -- Dominated Convergence on `[-π/2, π/2]` gives LHS → `4 Re(ξ z) / (2 d) = 2 Re(ξ z) / d`!
  obtain ⟨C_dom, hC_dom_nn, hC_dom⟩ := hdom_const
  have hlhs_lim :
      Tendsto (fun n => (2 / (Real.pi * η) *
          ∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
            Real.cos θ * (-Real.log ‖φn n (wr (rn n) ((η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))‖)) / (2 * (d : ℝ)))
        atTop (𝓝 (2 * (ξ z).re / (d : ℝ))) := by
    have hint_lim :
        Tendsto (fun n => ∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
            Real.cos θ * (-Real.log ‖φn n (wr (rn n) ((η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))‖))
          atTop
          (𝓝 (∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
            Real.cos θ * gs ((η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (bound := fun _ => C_dom) ?_ ?_ intervalIntegrable_const ?_
      · refine Filter.Eventually.of_forall (fun n => ?_)
        -- Continuous on `(-π/2, π/2)` (hence a.e. strongly measurable on `uIoc (-π/2) (π/2)`)
        have hcont_ae : ContinuousOn
            (fun θ : ℝ => Real.cos θ * (-Real.log ‖φn n (wr (rn n) ((η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))‖))
            (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) := by
          intro θ hθ
          have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo hθ
          set u := (η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
          have hu_cb : u ∈ Metric.closedBall (0 : ℂ) η := by
            rw [Metric.mem_closedBall, dist_zero_right]; dsimp [u]
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hη_pos),
              Complex.norm_exp_ofReal_mul_I, mul_one]
          have harg_b := Metric.ball_subset_ball (min_le_left _ _)
            (harg_small (rn n) u (le_trans hr_reg_ge (le_of_lt (hrn_in n).1)) (le_of_lt (hrn_in n).2) hu_cb)
          have hφn_ne : ‖φn n (wr (rn n) u)‖ ≠ 0 := (hC_dom n θ hθ).2.2.2
          have hM_c : ContinuousAt M u := by
            have hden : 1 + u ≠ 0 := by
              intro h0
              have hu_eq : u = -1 := eq_neg_of_add_eq_zero_right (by simpa only [add_comm] using h0)
              have hu_norm : ‖u‖ ≤ η := by simpa only [Metric.mem_closedBall, dist_zero_right] using hu_cb
              rw [hu_eq, norm_neg, norm_one] at hu_norm
              linarith
            have hnum_c : ContinuousAt (fun w : ℂ => 1 - w) u := by fun_prop
            have hden_c : ContinuousAt (fun w : ℂ => 1 + w) u := by fun_prop
            exact continuousAt_const.mul (hnum_c.div hden_c hden)
          have harg_c : ContinuousAt (fun w => (s : ℂ) * v + (rn n : ℂ) * M w) u :=
            continuousAt_const.add (continuousAt_const.mul hM_c)
          have hwr_c : ContinuousAt (wr (rn n)) u :=
            ContinuousAt.comp (g := loc) (f := fun w => (s : ℂ) * v + (rn n : ℂ) * M w)
              (hloc_diff.differentiableAt (Metric.isOpen_ball.mem_nhds harg_b)).continuousAt harg_c
          have hφn_c : ContinuousAt (φn n) (wr (rn n) u) :=
            ((hφn_diff n).differentiableAt
              ((hUr_props (rn n) (hrn_in n).1 (hrn_in n).2).1.mem_nhds (hC_dom n θ hθ).2.2.1)).continuousAt
          have hu_c : Continuous (fun φ : ℝ => (η : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) := by fun_prop
          have hcomp_c : ContinuousAt (fun φ : ℝ => φn n (wr (rn n) ((η : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)))) θ :=
            ContinuousAt.comp (g := fun w => φn n (wr (rn n) w)) (f := fun φ : ℝ => (η : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))
              (hφn_c.comp hwr_c) hu_c.continuousAt
          have hlog_c : ContinuousAt (fun φ : ℝ => Real.log ‖φn n (wr (rn n) ((η : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)))‖) θ :=
            ContinuousAt.comp (g := Real.log)
              (f := fun φ : ℝ => ‖φn n (wr (rn n) ((η : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)))‖)
              (Real.continuousAt_log hφn_ne) hcomp_c.norm
          exact (Real.continuous_cos.continuousAt.mul hlog_c.neg).continuousWithinAt
        have hIoo_ae : Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) =ᵐ[volume] Set.uIoc (-(Real.pi / 2)) (Real.pi / 2) := by
          rw [Set.uIoc_of_le (by linarith [Real.pi_pos])]
          exact MeasureTheory.Ioo_ae_eq_Ioc
        rw [← MeasureTheory.Measure.restrict_congr_set hIoo_ae]
        exact hcont_ae.aestronglyMeasurable isOpen_Ioo.measurableSet
      · refine Filter.Eventually.of_forall (fun n => ?_)
        have hne_ae : ∀ᵐ θ ∂volume, θ ≠ Real.pi / 2 :=
          ae_iff.mpr (by simp)
        have hIoo_ae : ∀ᵐ θ ∂volume, θ ∈ Set.uIoc (-(Real.pi / 2)) (Real.pi / 2) →
            θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
          rw [Set.uIoc_of_le (by linarith [Real.pi_pos])]
          filter_upwards [hne_ae] with θ hθ hmem
          exact ⟨hmem.1, lt_of_le_of_ne hmem.2 hθ⟩
        filter_upwards [hIoo_ae] with θ hθ hmem
        have hIoo := hθ hmem
        have hcos_nn : 0 ≤ Real.cos θ := le_of_lt (Real.cos_pos_of_mem_Ioo hIoo)
        have hcos_le1 : Real.cos θ ≤ 1 := Real.cos_le_one θ
        have hbd := hC_dom n θ hIoo
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hcos_nn hbd.1)]
        nlinarith [hC_dom_nn, hbd.2.1]
      · have hne_ae : ∀ᵐ θ ∂volume, θ ≠ Real.pi / 2 :=
          ae_iff.mpr (by simp)
        have hIoo_ae : ∀ᵐ θ ∂volume, θ ∈ Set.uIoc (-(Real.pi / 2)) (Real.pi / 2) →
            θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
          rw [Set.uIoc_of_le (by linarith [Real.pi_pos])]
          filter_upwards [hne_ae] with θ hθ hmem
          exact ⟨hmem.1, lt_of_le_of_ne hmem.2 hθ⟩
        filter_upwards [hIoo_ae] with θ hθ hmem
        exact hptwise_lim θ (hθ hmem)
    have hcomb := (hint_lim.const_mul (2 / (Real.pi * η))).div_const (2 * (d : ℝ))
    rw [← hgs_semi] at hcomb
    have hval : 4 * (ξ z).re / (2 * (d : ℝ)) = 2 * (ξ z).re / (d : ℝ) := by ring
    rwa [hval] at hcomb
  -- RHS converges to `(s * ρ / (1 * ‖z‖)) ^ 2 = s ^ 2 * ρ ^ 2 / ‖z‖ ^ 2`!
  have hrhs_lim :
      Tendsto (fun n => (rn n / (‖P.derivative.eval (wr (rn n) 0)‖ * ‖wr (rn n) 0 - z‖)) ^ 2)
        atTop (𝓝 ((s * ρ / ‖z‖) ^ 2)) := by
    have hwr0_lim : Tendsto (fun n => wr (rn n) 0) atTop (𝓝 0) := by
      have harg_lim : Tendsto (fun n => (s : ℂ) * v + (rn n : ℂ) * M 0) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n => (s : ℂ) * v + (rn n : ℂ) * M 0) atTop (𝓝 ((s : ℂ) * v + ((s * ρ : ℝ) : ℂ) * M 0)) :=
          tendsto_const_nhds.add (((Complex.continuous_ofReal.tendsto (s * ρ)).comp hrn_lim).mul tendsto_const_nhds)
        have hlim0 : (s : ℂ) * v + ((s * ρ : ℝ) : ℂ) * M 0 = 0 := by rw [hM0, hsv_add]
        rwa [hlim0] at h1
      have h2 := hloc_cont0.tendsto.comp harg_lim
      rw [hloc0] at h2
      exact h2
    have hP'_lim : Tendsto (fun n => ‖P.derivative.eval (wr (rn n) 0)‖) atTop (𝓝 1) := by
      have h1 := (P.derivative.continuous.norm.tendsto 0).comp hwr0_lim
      rw [hP.2.2, norm_one] at h1
      exact h1
    have hdist_lim : Tendsto (fun n => ‖wr (rn n) 0 - z‖) atTop (𝓝 ‖z‖) := by
      have h1 := (hwr0_lim.sub (tendsto_const_nhds (x := z))).norm
      rwa [zero_sub, norm_neg] at h1
    have hden_lim := hP'_lim.mul hdist_lim
    rw [one_mul] at hden_lim
    exact (hrn_lim.div hden_lim (norm_ne_zero_iff.mpr hz_ne0)).pow 2
  have hle_final := le_of_tendsto_of_tendsto hlhs_lim hrhs_lim (Filter.Eventually.of_forall hineq_n)
  rw [div_pow, mul_pow] at hle_final
  have hdiv := div_le_div_of_nonneg_right hle_final (sq_nonneg s)
  have hlhs_eq : 2 * (ξ z).re / (d : ℝ) / s ^ 2 = 2 * (ξ z).re / ((d : ℝ) * s ^ 2) := by rw [div_div]
  have hrhs_eq : s ^ 2 * ρ ^ 2 / ‖z‖ ^ 2 / s ^ 2 = ρ ^ 2 / ‖z‖ ^ 2 := by
    field_simp [ne_of_gt hs_pos, norm_ne_zero_iff.mpr hz_ne0]
  linarith [hdiv, hlhs_eq, hrhs_eq]

end DualSmale.Proofs
end
