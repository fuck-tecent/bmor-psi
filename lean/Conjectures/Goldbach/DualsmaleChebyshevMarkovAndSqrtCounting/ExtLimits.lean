import Mathlib
import Conjectures.Goldbach.DualsmaleChebyshevMarkovAndSqrtCounting.BasicCore
import Conjectures.Goldbach.DualsmaleChebyshevMarkovAndSqrtCounting.HomCauchy
import Conjectures.Goldbach.DualsmaleChebyshevMarkovAndSqrtCounting.RiemannMap

section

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
lemma cor_2_2_exterior_riemann_map
    {d : ℕ} (hd : 2 ≤ d) {P : ℂ[X]} (hP : IsNormalized d P)
    {v : ℂ} (_hv : 0 < ‖v‖) {s : ℝ} (hs_pos : 0 < s)
    {z : ℂ} {r_reg r : ℝ} (hr1 : r_reg < r) (hr2 : r < s * ‖v‖)
    (hreg_all : ∀ r : ℝ, r_reg < r → r < s * ‖v‖ → ∀ c : ℂ, P.derivative.eval c = 0 → ‖P.eval c - (s : ℂ) * v‖ ≠ r)
    (hUr_open : IsOpen (connectedComponentIn {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ < r} z))
    (hz_Ur : z ∈ connectedComponentIn {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ < r} z)
    (hUr_front : ∀ b ∈ frontier (connectedComponentIn {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ < r} z), ‖P.eval b - (s : ℂ) * v‖ = r)
    {φr ψr_in : ℂ → ℂ}
    (hψr_diff : DifferentiableOn ℂ ψr_in (Metric.ball 0 1))
    (hφr_bij : BijOn φr (connectedComponentIn {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ < r} z) (Metric.ball 0 1))
    (hψr_bij : BijOn ψr_in (Metric.ball 0 1) (connectedComponentIn {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ < r} z))
    (hleft_in : ∀ w ∈ connectedComponentIn {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ < r} z, ψr_in (φr w) = w)
    (hright_in : ∀ w ∈ Metric.ball (0 : ℂ) 1, φr (ψr_in w) = w)
    (hφrz : φr z = 0) :
    ∃ g_ext : ℂ → ℂ,
      DifferentiableOn ℂ g_ext (Metric.ball 0 1) ∧ InjOn g_ext (Metric.ball 0 1) ∧ g_ext 0 = 0 ∧
      BijOn (fun w => z + (g_ext w)⁻¹) (Metric.ball 0 1 \ {0})
        (closure (connectedComponentIn {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ < r} z))ᶜ := by
  set ρ : ℝ := ‖v‖
  let Ur : ℝ → Set ℂ := fun r' => connectedComponentIn {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ < r'} z
  -- Construct exterior Riemann map `g_ext : 𝔻 ≃ E_r = {0} ∪ {(w - z)⁻¹ | w ∈ (closure (Ur r))ᶜ}`!
  set Ωstar : Set ℂ := (closure (Ur r))ᶜ
  set Er : Set ℂ := {0} ∪ (fun w : ℂ => (w - z)⁻¹) '' Ωstar
  -- `Ur r` is bounded (since `‖P w - s v‖ < r` is bounded for `deg P ≥ 2`), so `0 ∈ interior Er` and `Er` is open!
  have hUr_bdd : Bornology.IsBounded (Ur r) := by
    have hlead_ne : P.leadingCoeff ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr (by intro h0; have := hP.1; rw [h0, Polynomial.natDegree_zero] at this; omega)
    set B : ℝ := ∑ j ∈ Finset.range d, ‖P.coeff j‖
    set M : ℝ := max 1 (max (2 * B / ‖P.leadingCoeff‖) (2 * (r + s * ρ) / ‖P.leadingCoeff‖ + 1))
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨M, fun w hw => ?_⟩
    have hPw : ‖P.eval w‖ ≤ r + s * ρ := by
      have h1 : ‖P.eval w - (s : ℂ) * v‖ < r := connectedComponentIn_subset _ z hw
      have h2 := norm_sub_norm_le (P.eval w) ((s : ℂ) * v)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hs_pos)] at h2
      linarith
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt; push Not at hgt
    have hw1 : 1 ≤ ‖w‖ := le_trans (le_max_left _ _) (le_of_lt hgt)
    have hsum : P.eval w = ∑ j ∈ Finset.range (d + 1), P.coeff j * w ^ j :=
      Polynomial.eval_eq_sum_range' (p := P) (by rw [hP.1]; omega) w
    have htail : ‖P.eval w - P.leadingCoeff * w ^ d‖ ≤ B * ‖w‖ ^ (d - 1) := by
      rw [hsum, Finset.sum_range_succ, ← hP.1, ← Polynomial.leadingCoeff, hP.1, add_sub_cancel_right]
      calc
        ‖∑ j ∈ Finset.range d, P.coeff j * w ^ j‖ ≤ ∑ j ∈ Finset.range d, ‖P.coeff j * w ^ j‖ := norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.range d, ‖P.coeff j‖ * ‖w‖ ^ (d - 1) :=
              Finset.sum_le_sum (fun j hj => by
                rw [norm_mul, norm_pow]
                exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hw1 (by have := Finset.mem_range.mp hj; omega)) (norm_nonneg _))
        _ = B * ‖w‖ ^ (d - 1) := (Finset.sum_mul _ _ _).symm
    have htri : ‖P.leadingCoeff‖ * ‖w‖ ^ d - B * ‖w‖ ^ (d - 1) ≤ ‖P.eval w‖ := by
      have h1 := norm_sub_norm_le (P.leadingCoeff * w ^ d) (P.leadingCoeff * w ^ d - P.eval w)
      rw [sub_sub_cancel, norm_mul, norm_pow, norm_sub_rev] at h1; linarith
    have hlead_pos : 0 < ‖P.leadingCoeff‖ := norm_pos_iff.mpr hlead_ne
    have h1 : 2 * B ≤ ‖P.leadingCoeff‖ * ‖w‖ := by
      have := (div_lt_iff₀ hlead_pos).mp (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hgt)
      linarith
    have h2 : 2 * (r + s * ρ) < ‖P.leadingCoeff‖ * ‖w‖ := by
      have hgt2 : 2 * (r + s * ρ) / ‖P.leadingCoeff‖ < ‖w‖ := by
        linarith [lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hgt]
      have hmul := (div_lt_iff₀ hlead_pos).mp hgt2; linarith
    have hpow : ‖w‖ ^ d = ‖w‖ ^ (d - 1) * ‖w‖ := by
      conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
    have hpow_ge1 : 1 ≤ ‖w‖ ^ (d - 1) := one_le_pow₀ hw1
    have h3 : (‖P.leadingCoeff‖ / 2) * ‖w‖ ≤ ‖P.eval w‖ := by
      have ha : (‖P.leadingCoeff‖ / 2) * ‖w‖ * ‖w‖ ^ (d - 1) ≤ ‖P.leadingCoeff‖ * ‖w‖ ^ d - B * ‖w‖ ^ (d - 1) := by
        rw [hpow]; nlinarith [pow_nonneg (norm_nonneg w) (d - 1)]
      have hb : (‖P.leadingCoeff‖ / 2) * ‖w‖ ≤ (‖P.leadingCoeff‖ / 2) * ‖w‖ * ‖w‖ ^ (d - 1) := by
        nlinarith [mul_pos (half_pos hlead_pos) (lt_of_lt_of_le zero_lt_one hw1)]
      linarith
    linarith
  have hEr_open : IsOpen Er := by
    rw [isOpen_iff_mem_nhds]
    intro u hu
    rcases hu with rfl | ⟨w, hw, rfl⟩
    · obtain ⟨MR, hMR⟩ := hUr_bdd.closure.subset_closedBall z
      set δe : ℝ := (max MR 1 + 1)⁻¹
      refine Filter.mem_of_superset (Metric.ball_mem_nhds 0 (by positivity : 0 < δe)) (fun x hx => ?_)
      by_cases hx0 : x = 0
      · exact Or.inl hx0
      · right
        refine ⟨z + x⁻¹, ?_, by simp⟩
        intro hcl
        have hle : ‖z + x⁻¹ - z‖ ≤ MR := by simpa [Metric.mem_closedBall, dist_eq_norm] using hMR hcl
        rw [add_sub_cancel_left, norm_inv] at hle
        have hx_lt : ‖x‖ < δe := by simpa [Metric.mem_ball, dist_zero_right] using hx
        have hinv_gt : max MR 1 + 1 < ‖x‖⁻¹ := by
          have hm : ‖x‖ * (max MR 1 + 1) < 1 := by
            have hpos : 0 < max MR 1 + 1 := by positivity
            have h1 : ‖x‖ < 1 / (max MR 1 + 1) := by dsimp [δe] at hx_lt; rwa [inv_eq_one_div] at hx_lt
            exact (lt_div_iff₀ hpos).mp h1
          rw [inv_eq_one_div]
          exact (lt_div_iff₀ (norm_pos_iff.mpr hx0)).mpr (by linarith)
        linarith [le_max_left MR 1]
    · have hw_ne : w - z ≠ 0 := sub_ne_zero.mpr (fun h0 => hw (subset_closure (h0 ▸ hz_Ur)))
      have hc : ContinuousAt (fun y : ℂ => z + y⁻¹) (w - z)⁻¹ :=
        continuousAt_const.add (continuousAt_inv₀ (inv_ne_zero hw_ne))
      have hval : z + ((w - z)⁻¹)⁻¹ = w := by simp
      have hmem := hc.eventually ((isClosed_closure (s := Ur r)).isOpen_compl.mem_nhds
        (by change z + ((w - z)⁻¹)⁻¹ ∈ Ωstar; rwa [hval]))
      filter_upwards [hmem, isClosed_singleton.isOpen_compl.mem_nhds (inv_ne_zero hw_ne)] with y hy hy0
      exact Or.inr ⟨z + y⁻¹, hy, by simp⟩
  -- Take the connected component `Er0` of `0` in `Er`!
  -- Since `Er` is bounded (`z ∈ interior (Ur r)`), `Er0` is open, connected, bounded, and has `HasNoHoles`!
  set Er0 : Set ℂ := connectedComponentIn Er 0
  have hEr0_open : IsOpen Er0 := hEr_open.connectedComponentIn
  have hEr0_conn : IsConnected Er0 := ⟨⟨0, mem_connectedComponentIn (Or.inl rfl)⟩, isPreconnected_connectedComponentIn⟩
  have hEr0_sub : Er0 ⊆ Er := connectedComponentIn_subset Er 0
  have hEr0_bdd : Bornology.IsBounded Er0 := by
    obtain ⟨δz, hδz, hball_z⟩ := Metric.isOpen_iff.mp hUr_open z hz_Ur
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨δz⁻¹, fun u hu => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    rcases hEr0_sub hu with rfl | ⟨w, hw, rfl⟩
    · simp; positivity
    · have hge : δz ≤ ‖w - z‖ := by
        by_contra hlt; push Not at hlt
        exact hw (subset_closure (hball_z (by simpa [Metric.mem_ball, dist_eq_norm] using hlt)))
      rw [norm_inv]
      exact inv_anti₀ hδz hge
  have hEr0_proper : Er0 ≠ Set.univ := by
    intro huniv
    obtain ⟨M, hM⟩ := hEr0_bdd.subset_closedBall (0 : ℂ)
    have hbig : ((max M 0 + 1 : ℝ) : ℂ) ∈ Er0 := by rw [huniv]; trivial
    have hle : ‖((max M 0 + 1 : ℝ) : ℂ)‖ ≤ M := by simpa [Metric.mem_closedBall, dist_zero_right] using hM hbig
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hle; linarith [le_max_left M 0]
  -- `HasNoHoles Er0`: if `W` is bounded connected open with `frontier W ⊆ Er0`, then `W ⊆ Er0`!
  -- Why? Because `Erᶜ = (fun w => (w - z)⁻¹) '' (closure (Ur r) \ {z})` is CONNECTED (closure of connected `Ur r`, punctured at `z` — wait, `Ur r \ {z}` is connected because `φr : Ur r ≃ 𝔻` maps `Ur r \ {z}` onto `𝔻 \ {0}`, which IS connected!!), and `Er0ᶜ` has NO bounded component separated from `∞`!
  have hEr0_nh : HasNoHoles Er0 := by
    refine ⟨hEr0_open, hEr0_conn, fun W hW_open hW_conn hW_bdd hW_front => ?_⟩
    -- Show `W ⊆ Er`: otherwise `∃ u ∈ W \ Er`, so `u ∈ Erᶜ = ι '' (closure (Ur r) \ {z})`.
    -- Since `Erᶜ` is connected and unbounded (contains points of norm `→ ∞` as `w → z`!), `Erᶜ` meets `W` and `Wᶜ`,
    -- so `Erᶜ` MUST meet `frontier W ⊆ Er0 ⊆ Er`, contradiction!
    have hUr_punc_conn : IsConnected (Ur r \ {z}) := by
      have hD_punc : IsConnected (Metric.ball (0 : ℂ) 1 \ {0}) := by
        refine ⟨⟨1 / 2, by rw [Metric.mem_ball, dist_zero_right]; norm_num, by norm_num⟩, ?_⟩
        -- `ball 0 1 \ {0}` is the continuous image of `Ioo 0 1 × ℝ` under `(ρ, θ) ↦ ρ e^{i θ}`!
        have himg : (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) ''
            (Set.Ioo 0 1 ×ˢ Set.univ) = Metric.ball (0 : ℂ) 1 \ {0} := by
          ext w; constructor
          · rintro ⟨⟨ρ, θ⟩, ⟨⟨h1, h2⟩, _⟩, rfl⟩
            refine ⟨by rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (le_of_lt h1), Complex.norm_exp_ofReal_mul_I, mul_one]; exact h2,
              mul_ne_zero (by exact_mod_cast ne_of_gt h1) (Complex.exp_ne_zero _)⟩
          · rintro ⟨hw1, hw0⟩
            have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
            have hlt1 : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw1
            exact ⟨(‖w‖, w.arg), ⟨⟨hpos, hlt1⟩, Set.mem_univ _⟩, Complex.norm_mul_exp_arg_mul_I w⟩
        rw [← himg]
        exact (isPreconnected_Ioo.prod isPreconnected_univ).image _ (by fun_prop : Continuous _).continuousOn
      have himg_ψ : ψr_in '' (Metric.ball 0 1 \ {0}) = Ur r \ {z} := by
        ext w; constructor
        · rintro ⟨u, ⟨hu1, hu0⟩, rfl⟩
          refine ⟨hψr_bij.mapsTo hu1, fun heq => hu0 ?_⟩
          have heq' : ψr_in u = z := heq
          rw [← hright_in u hu1, heq', hφrz]; rfl
        · rintro ⟨hwU, hwz⟩
          exact ⟨φr w, ⟨hφr_bij.mapsTo hwU, fun h0 => hwz (hφr_bij.injOn hwU hz_Ur (h0.trans hφrz.symm))⟩,
            hleft_in w hwU⟩
      rw [← himg_ψ]
      exact hD_punc.image ψr_in (hψr_diff.continuousOn.mono Set.sdiff_subset)
    have hcl_punc_conn : IsConnected (closure (Ur r) \ {z}) := by
      have hsubset : Ur r \ {z} ⊆ closure (Ur r) \ {z} :=
        fun _ hw => ⟨subset_closure hw.1, hw.2⟩
      refine ⟨hUr_punc_conn.nonempty.mono hsubset, ?_⟩
      refine hUr_punc_conn.isPreconnected.subset_closure hsubset ?_
      rintro w ⟨hw_cl, hwz⟩
      rw [Metric.mem_closure_iff] at hw_cl ⊢
      intro ε hε
      obtain ⟨y, hyU, hyd⟩ := hw_cl (min ε (‖w - z‖ / 2)) (lt_min hε (half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hwz))))
      refine ⟨y, ⟨hyU, ?_⟩, lt_of_lt_of_le hyd (min_le_left _ _)⟩
      intro hyz; subst hyz
      have hlt := lt_of_lt_of_le hyd (min_le_right _ _)
      rw [dist_eq_norm] at hlt; linarith [norm_pos_iff.mpr (sub_ne_zero.mpr hwz)]
    have hEr_compl_eq : Erᶜ = (fun w : ℂ => (w - z)⁻¹) '' (closure (Ur r) \ {z}) := by
      ext u; constructor
      · intro hu
        have hu0 : u ≠ 0 := fun h0 => hu (Or.inl h0)
        refine ⟨z + u⁻¹, ⟨?_, by simp [hu0]⟩, by simp⟩
        by_contra hnot
        exact hu (Or.inr ⟨z + u⁻¹, hnot, by simp⟩)
      · rintro ⟨w, ⟨hw_cl, hwz⟩, rfl⟩
        rintro (h0 | ⟨w', hw', heq⟩)
        · exact inv_ne_zero (sub_ne_zero.mpr hwz) h0
        · have hww' : w = w' := by
            have h1 := inv_injective heq
            linear_combination -h1
          exact hw' (hww' ▸ hw_cl)
    have hEr_compl_conn : IsConnected Erᶜ := by
      rw [hEr_compl_eq]
      exact hcl_punc_conn.image (fun w => (w - z)⁻¹)
        ((continuousOn_id.sub continuousOn_const).inv₀ (fun w hw => sub_ne_zero.mpr hw.2))
    have hW_sub_Er : W ⊆ Er := by
      intro u hu
      by_contra hu_out
      obtain ⟨MR, hMR⟩ := hW_bdd.subset_closedBall (0 : ℂ)
      -- Pick `y ∈ Erᶜ \ W` by taking `w ∈ Ur r` very close to `z` so `‖(w - z)⁻¹‖ > max MR 0 + 1`!
      obtain ⟨δz, hδz, hball_z⟩ := Metric.isOpen_iff.mp hUr_open z hz_Ur
      set step : ℝ := min (δz / 2) ((max MR 0 + 2)⁻¹)
      have hstep_pos : 0 < step := lt_min (half_pos hδz) (by positivity)
      set w_far : ℂ := z + (step : ℂ)
      have hw_far_mem : w_far ∈ closure (Ur r) \ {z} :=
        ⟨subset_closure (hball_z (by
          rw [Metric.mem_ball, dist_eq_norm]; dsimp [w_far]
          rw [add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hstep_pos)]
          exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδz))),
          by
            dsimp [w_far]; intro h0
            have h0' : z + (step : ℂ) = z := h0
            have h1 : (step : ℂ) = 0 := by linear_combination h0'
            exact (by exact_mod_cast ne_of_gt hstep_pos : (step : ℂ) ≠ 0) h1⟩
      have hy_out_Er : (w_far - z)⁻¹ ∈ Erᶜ := by rw [hEr_compl_eq]; exact ⟨w_far, hw_far_mem, rfl⟩
      have hy_out_W : (w_far - z)⁻¹ ∉ W := by
        intro hmem
        have hle : ‖(w_far - z)⁻¹‖ ≤ MR := by simpa [Metric.mem_closedBall, dist_zero_right] using hMR hmem
        dsimp [w_far] at hle; rw [add_sub_cancel_left, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (le_of_lt hstep_pos)] at hle
        have hstep_le : step ≤ (max MR 0 + 2)⁻¹ := min_le_right _ _
        have hinv_ge : max MR 0 + 2 ≤ step⁻¹ := by
          have hm : step * (max MR 0 + 2) ≤ 1 := by
            rw [inv_eq_one_div] at hstep_le
            exact (le_div_iff₀ (by positivity : 0 < max MR 0 + 2)).mp hstep_le
          rw [inv_eq_one_div]
          exact (le_div_iff₀ hstep_pos).mpr (by linarith)
        linarith [le_max_left MR 0]
      -- Since `Erᶜ` is connected and meets both `W` (`u`) and `Wᶜ` (`(w_far - z)⁻¹`), it meets `frontier W ⊆ Er0 ⊆ Er`!
      have hmeet : (Erᶜ ∩ frontier W).Nonempty := by
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty] at hempty
        have hcov : Erᶜ ⊆ W ∪ (closure W)ᶜ := fun x hx => by
          by_cases h1 : x ∈ W
          · exact Or.inl h1
          · right; intro hcl
            have hf : x ∈ frontier W := ⟨hcl, by rwa [hW_open.interior_eq]⟩
            have : x ∈ (∅ : Set ℂ) := hempty ▸ ⟨hx, hf⟩
            exact this
        rcases hEr_compl_conn.isPreconnected W (closure W)ᶜ hW_open isClosed_closure.isOpen_compl hcov
            ⟨u, hu_out, hu⟩ ⟨(w_far - z)⁻¹, hy_out_Er, by
              intro hcl
              have hf : (w_far - z)⁻¹ ∈ frontier W := ⟨hcl, by rwa [hW_open.interior_eq]⟩
              have : (w_far - z)⁻¹ ∈ (∅ : Set ℂ) := hempty ▸ ⟨hy_out_Er, hf⟩
              exact this⟩ with ⟨x, _, hxW, hxnc⟩
        exact hxnc (subset_closure hxW)
      rcases hmeet with ⟨x, hx_out, hx_front⟩
      exact hx_out (hEr0_sub (hW_front hx_front))
    -- Since `W` is connected, `W ⊆ Er`, and `frontier W` is nonempty and meets `Er0`, `W ⊆ Er0`!
    have hfront_ne : (frontier W).Nonempty := by
      by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hcl_W : IsClosed W := isClosed_of_closure_subset (fun x hx => by
        by_contra hnot; exact (Set.eq_empty_iff_forall_notMem.mp hempty x) ⟨hx, by rwa [hW_open.interior_eq]⟩)
      have hclopen : IsClopen W := ⟨hcl_W, hW_open⟩
      have hW_univ : W = Set.univ := isClopen_iff.mp hclopen |>.resolve_left hW_conn.nonempty.ne_empty
      obtain ⟨M, hM⟩ := hW_bdd.subset_closedBall (0 : ℂ)
      have hbig : ((max M 0 + 1 : ℝ) : ℂ) ∈ W := by rw [hW_univ]; trivial
      have hle : ‖((max M 0 + 1 : ℝ) : ℂ)‖ ≤ M := by simpa [Metric.mem_closedBall, dist_zero_right] using hM hbig
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hle; linarith [le_max_left M 0]
    obtain ⟨b, hb_front⟩ := hfront_ne
    have hW_cl_conn : IsPreconnected (W ∪ {b}) :=
      hW_conn.isPreconnected.subset_closure subset_union_left
        (union_subset subset_closure (singleton_subset_iff.mpr hb_front.1))
    have hunion := hW_cl_conn.union b (Or.inr rfl) (hW_front hb_front) hEr0_conn.isPreconnected
    intro w hw
    exact hunion.subset_connectedComponentIn (Or.inr (mem_connectedComponentIn (Or.inl rfl)))
      (union_subset (union_subset hW_sub_Er (singleton_subset_iff.mpr (hEr0_sub (hW_front hb_front)))) hEr0_sub)
      (Or.inl (Or.inl hw))
  -- Apply Riemann Mapping Theorem to `Er0` at `0`!
  obtain ⟨φ_ext, g_ext, _, hg_diff, hφe_bij, hg_bij, hleft_e, hright_e, hφe0, _, _⟩ :=
    riemann_mapping_of_hasSqrt (isAnalyticallySimplyConnected_of_hasNoHoles hEr0_nh) hEr0_proper
      (mem_connectedComponentIn (Or.inl rfl))
  have hg0 : g_ext 0 = 0 := by
    calc g_ext 0 = g_ext (φ_ext 0) := by rw [hφe0]
      _ = 0 := hleft_e 0 (mem_connectedComponentIn (Or.inl rfl))
  -- Notice `Ωstar_0 := (fun u => z + u⁻¹) '' (Er0 \ {0})` is the unbounded component of `(closure (Ur r))ᶜ`,
  -- and every `wr r (-t)` for small `t > 0` lies in `Ωstar_0`!
  -- Wait: let's check `wr r (-t) ∈ Ωstar_0` for small `t > 0`!
  -- Because `b_r = wr r 0 ∈ frontier (Ur r)` is accessible from `∞`? Wait: `b_r` is near `0`!
  -- Is `0 ∈ (closure (Ur r))ᶜ` in the SAME component as `∞`?
  -- YES! Look at `0`: `0 ∉ closure (Ur r)` (since `‖P 0 - s v‖ = s ρ > r`), and along the ray `t ↦ wr r (-t)` (`t ≥ 0`),
  -- `‖P(wr r (-t)) - s v‖ = r * (1 + t)/(1 - t) > r`!
  -- Wait: could `(closure (Ur r))ᶜ` even have ANY bounded component?
  -- NO!! Because `Ur r` has `HasNoHoles`, so `(closure (Ur r))ᶜ` IS CONNECTED (if `Ω_b` were a bounded component of `(closure (Ur r))ᶜ`,
  -- then `frontier Ω_b ⊆ closure (Ur r)` — wait, `Ur r` is a component of `{‖P - s v‖ < r}`, and on `Ω_b`, `‖P - s v‖ ≤ r` on `frontier Ω_b`
  -- forces `‖P - s v‖ < r` on `Ω_b` by Maximum Modulus Principle (`P` is nonconstant!), so `Ω_b ⊆ {‖P - s v‖ < r}` is disjoint from `Ur r`,
  -- wait: if `‖P - s v‖ = r` on `frontier Ω_b` and `‖P - s v‖ < r` on `Ω_b`, then `Ω_b` would be another component of `{‖P - s v‖ < r}` whose frontier meets `frontier (Ur r)` at a point where `P' = 0` — IMPOSSIBLE because `r` is a REGULAR level `∀ c, P' c = 0 → ‖P c - s v‖ ≠ r`!!)
  have hΩstar_eq : Er0 = Er := by
    -- Prove `Ωstar = (closure (Ur r))ᶜ` is connected, hence `Er` is connected, so `Er0 = Er`!
    have hEr_conn : IsConnected Er := by
      refine ⟨⟨0, Or.inl rfl⟩, ?_⟩
      -- Every component of `Er` not containing `0` corresponds to a bounded component `Ω_b` of `(closure (Ur r))ᶜ`!
      -- By MMP on `P - s v`, `Ω_b ⊆ {‖P - s v‖ < r}` has `frontier Ω_b ⊆ frontier (Ur r)` where `‖P - s v‖ = r`.
      -- At any `b ∈ frontier Ω_b ⊆ frontier (Ur r)`, since `r` is regular (`P' b ≠ 0`), `P` is a local diffeomorphism at `b`,
      -- so `P⁻¹({‖w - s v‖ < r})` near `b` is a CONNECTED half-disc, forcing `Ω_b` and `Ur r` to meet — contradiction!
      by_contra hnot
      have hEr0_sub' : Er0 ⊆ Er := hEr0_sub
      have hEr_diff_open : IsOpen (Er \ Er0) := by
        -- Every component of open `Er` is open, so `Er \ Er0` is a union of open components!
        rw [isOpen_iff_mem_nhds]
        rintro u ⟨huE, hu0⟩
        have hcomp_open : IsOpen (connectedComponentIn Er u) := hEr_open.connectedComponentIn
        refine Filter.mem_of_superset (hcomp_open.mem_nhds (mem_connectedComponentIn huE)) (fun x hx => ?_)
        refine ⟨connectedComponentIn_subset Er u hx, fun hx0 => hu0 ?_⟩
        have hx0' : x ∈ connectedComponentIn Er 0 := hx0
        have heq : connectedComponentIn Er 0 = connectedComponentIn Er u :=
          (connectedComponentIn_eq hx0').trans (connectedComponentIn_eq hx).symm
        change u ∈ connectedComponentIn Er 0
        rw [heq]; exact mem_connectedComponentIn huE
      have hdiff_ne : (Er \ Er0).Nonempty := by
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty] at hempty
        have heq : Er = Er0 := subset_antisymm (fun x hx => by
          by_contra hx0; exact (Set.eq_empty_iff_forall_notMem.mp hempty x) ⟨hx, hx0⟩) hEr0_sub
        exact hnot (heq ▸ hEr0_conn.isPreconnected)
      obtain ⟨u₁, hu₁E, hu₁0⟩ := hdiff_ne
      have hu₁_ne0 : u₁ ≠ 0 := fun h0 => hu₁0 (h0 ▸ mem_connectedComponentIn (Or.inl rfl))
      rcases hu₁E with rfl | ⟨w₁, hw₁, rfl⟩
      · exact hu₁_ne0 rfl
      -- `Ω_b := connectedComponentIn Ωstar w₁` is bounded (otherwise `ι '' Ω_b` contains points near `0`, meeting `Er0`!)
      set Ωb : Set ℂ := connectedComponentIn Ωstar w₁
      have hΩb_open : IsOpen Ωb := isClosed_closure.isOpen_compl.connectedComponentIn
      have hΩb_conn : IsConnected Ωb := ⟨⟨w₁, mem_connectedComponentIn hw₁⟩, isPreconnected_connectedComponentIn⟩
      have hΩb_sub : Ωb ⊆ Ωstar := connectedComponentIn_subset Ωstar w₁
      have hΩb_bdd : Bornology.IsBounded Ωb := by
        obtain ⟨δe, hδe, hball_e⟩ := Metric.isOpen_iff.mp hEr0_open 0 (mem_connectedComponentIn (Or.inl rfl))
        rw [Metric.isBounded_iff_subset_closedBall z]
        refine ⟨δe⁻¹, fun w hw => ?_⟩
        rw [Metric.mem_closedBall, dist_eq_norm]
        by_contra hgt; push Not at hgt
        have hinv_mem : (w - z)⁻¹ ∈ Metric.ball (0 : ℂ) δe := by
          rw [Metric.mem_ball, dist_zero_right, norm_inv]
          exact (inv_lt_iff_one_lt_mul₀ (lt_trans (by positivity) hgt)).mpr
            (by have := (inv_lt_iff_one_lt_mul₀ hδe).mp hgt; linarith)
        have hinv_Er0 : (w - z)⁻¹ ∈ Er0 := hball_e hinv_mem
        have hι_conn : IsPreconnected ((fun y : ℂ => (y - z)⁻¹) '' Ωb) :=
          hΩb_conn.isPreconnected.image _ ((continuousOn_id.sub continuousOn_const).inv₀
            (fun y hy => sub_ne_zero.mpr (fun h0 => hΩb_sub hy (subset_closure (by have h0' : y = z := h0; rwa [h0'])))))
        have hι_sub : (fun y : ℂ => (y - z)⁻¹) '' Ωb ⊆ Er := by
          rintro _ ⟨y, hy, rfl⟩; exact Or.inr ⟨y, hΩb_sub hy, rfl⟩
        have hmem_Er0 : (w₁ - z)⁻¹ ∈ Er0 := by
          have heq := connectedComponentIn_eq hinv_Er0
          change (w₁ - z)⁻¹ ∈ connectedComponentIn Er 0
          rw [heq]
          exact hι_conn.subset_connectedComponentIn ⟨w, hw, rfl⟩ hι_sub ⟨w₁, mem_connectedComponentIn hw₁, rfl⟩
        exact hu₁0 hmem_Er0
      -- `frontier Ωb ⊆ frontier (Ur r)` (so `‖P - s v‖ = r` on `frontier Ωb`!)
      have hΩb_front : ∀ b ∈ frontier Ωb, b ∈ frontier (Ur r) := by
        intro b hb
        have hb_cl : b ∈ closure (Ur r) := by
          by_contra hb_out
          obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl b hb_out
          obtain ⟨y, hyΩ, hy_dist⟩ := Metric.mem_closure_iff.mp hb.1 ε hε
          have hy_b : y ∈ Metric.ball b ε := Metric.mem_ball.mpr (by rwa [dist_comm])
          have hb_in : b ∈ Ωb :=
            (hΩb_conn.isPreconnected.union y hyΩ hy_b (convex_ball b ε).isPreconnected).subset_connectedComponentIn
              (Or.inl (mem_connectedComponentIn hw₁)) (union_subset hΩb_sub hball) (Or.inr (Metric.mem_ball_self hε))
          exact hb.2 (by rwa [hΩb_open.interior_eq])
        refine ⟨hb_cl, ?_⟩
        intro hb_int
        obtain ⟨y, hy_in, hyΩ⟩ := mem_closure_iff_nhds.mp hb.1 (interior (Ur r)) (isOpen_interior.mem_nhds hb_int)
        exact hΩb_sub hyΩ (subset_closure (interior_subset hy_in))
      -- By MMP on `Ωb`, `‖P w - s v‖ ≤ r` on `Ωb`, and since `P` is nonconstant, `‖P w - s v‖ < r` on `Ωb`!
      have hΩb_lt : ∀ w ∈ Ωb, ‖P.eval w - (s : ℂ) * v‖ < r := by
        intro w hw
        have hdiff : DiffContOnCl ℂ (fun y => P.eval y - (s : ℂ) * v) Ωb :=
          (P.differentiable.sub (differentiable_const _)).diffContOnCl
        have hle : ∀ y ∈ Ωb, ‖P.eval y - (s : ℂ) * v‖ ≤ r := fun y hy =>
          Complex.norm_le_of_forall_mem_frontier_norm_le hΩb_bdd hdiff
            (fun b hb => le_of_eq (hUr_front b (hΩb_front b hb))) (subset_closure hy)
        rcases lt_or_eq_of_le (hle w hw) with hlt | heq
        · exact hlt
        · exfalso
          have hmax : IsMaxOn (norm ∘ fun y => P.eval y - (s : ℂ) * v) Ωb w :=
            fun y hy => by simp only [Function.comp_apply, heq]; exact hle y hy
          have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
            hΩb_conn.isPreconnected hΩb_open (P.differentiable.sub (differentiable_const _)).differentiableOn hw hmax
          have hP_const : ∀ y ∈ Ωb, P.eval y = P.eval w := fun y hy => by
            have h1 := hconst hy
            simp only [Pi.sub_apply, Function.const_apply] at h1
            linear_combination h1
          have hd0 : P.derivative.eval w = 0 := by
            have hev : (fun y => P.eval y) =ᶠ[𝓝 w] fun _ => P.eval w :=
              Filter.eventually_of_mem (hΩb_open.mem_nhds hw) hP_const
            rw [← (P.hasDerivAt w).deriv, hev.deriv_eq, deriv_const]
          exact hreg_all r hr1 hr2 w hd0 heq
      -- Pick ANY `b ∈ frontier Ωb ⊆ frontier (Ur r)`. Since `r` is regular, `P'(b) ≠ 0`, so `P` is a local diffeomorphism at `b`,
      -- which forces `Ωb` and `Ur r` to meet near `b` — contradiction!
      have hfront_ne : (frontier Ωb).Nonempty := by
        by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
        have hcl_Ωb : IsClosed Ωb := isClosed_of_closure_subset (fun x hx => by
          by_contra hnot; exact (Set.eq_empty_iff_forall_notMem.mp hempty x) ⟨hx, by rwa [hΩb_open.interior_eq]⟩)
        have hclopen : IsClopen Ωb := ⟨hcl_Ωb, hΩb_open⟩
        have hΩb_univ : Ωb = Set.univ := isClopen_iff.mp hclopen |>.resolve_left hΩb_conn.nonempty.ne_empty
        obtain ⟨M, hM⟩ := hΩb_bdd.subset_closedBall (0 : ℂ)
        have hbig : ((max M 0 + 1 : ℝ) : ℂ) ∈ Ωb := by rw [hΩb_univ]; trivial
        have hle : ‖((max M 0 + 1 : ℝ) : ℂ)‖ ≤ M := by simpa [Metric.mem_closedBall, dist_zero_right] using hM hbig
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hle; linarith [le_max_left M 0]
      obtain ⟨b, hb_front⟩ := hfront_ne
      have hb_front_Ur : b ∈ frontier (Ur r) := hΩb_front b hb_front
      have hPb_eq : ‖P.eval b - (s : ℂ) * v‖ = r := hUr_front b hb_front_Ur
      have hP'b_ne : P.derivative.eval b ≠ 0 := fun h0 => hreg_all r hr1 hr2 b h0 hPb_eq
      have hP_an : AnalyticAt ℂ (fun y => P.eval y) b :=
        (P.differentiable.differentiableOn.analyticOnNhd isOpen_univ) b (Set.mem_univ b)
      have hderiv_ne : deriv (fun y => P.eval y) b ≠ 0 := by rwa [(P.hasDerivAt b).deriv]
      set loc_b := hP_an.hasStrictDerivAt.localInverse _ _ _ hderiv_ne
      have hloc_b_an := hP_an.analyticAt_localInverse hderiv_ne
      have hright_b : ∀ᶠ y in 𝓝 (P.eval b), P.eval (loc_b y) = y :=
        hP_an.hasStrictDerivAt.eventually_right_inverse hderiv_ne
      have hleft_b : ∀ᶠ x in 𝓝 b, loc_b (P.eval x) = x :=
        hP_an.hasStrictDerivAt.eventually_left_inverse hderiv_ne
      obtain ⟨εw, hεw, hball_w⟩ := Metric.eventually_nhds_iff_ball.mp
        ((hloc_b_an.eventually_analyticAt.mono (fun y hy => hy.continuousAt)).and hright_b)
      have hev_in_w : ∀ᶠ x in 𝓝 b, P.eval x ∈ Metric.ball (P.eval b) εw :=
        (P.continuous.tendsto b).eventually (Metric.ball_mem_nhds _ hεw)
      obtain ⟨εx, hεx, hball_x⟩ := Metric.eventually_nhds_iff_ball.mp (hev_in_w.and hleft_b)
      -- Pick `x₁ ∈ Ur r ∩ ball b εx` and `x₂ ∈ Ωb ∩ ball b εx`!
      obtain ⟨x₁, hx₁_Ur, hx₁_dist⟩ := Metric.mem_closure_iff.mp hb_front_Ur.1 εx hεx
      have hx₁_ball : x₁ ∈ Metric.ball b εx := Metric.mem_ball.mpr (by rwa [dist_comm])
      obtain ⟨x₂, hx₂_Ωb, hx₂_dist⟩ := Metric.mem_closure_iff.mp hb_front.1 εx hεx
      have hx₂_ball : x₂ ∈ Metric.ball b εx := Metric.mem_ball.mpr (by rwa [dist_comm])
      have hconv_w : IsPreconnected (Metric.ball (P.eval b) εw ∩ Metric.ball ((s : ℂ) * v) r) :=
        ((convex_ball (P.eval b) εw).inter (convex_ball ((s : ℂ) * v) r)).isPreconnected
      have himg_conn : IsPreconnected (loc_b '' (Metric.ball (P.eval b) εw ∩ Metric.ball ((s : ℂ) * v) r)) :=
        hconv_w.image loc_b (fun y hy => (hball_w y hy.1).1.continuousWithinAt)
      have himg_sub : loc_b '' (Metric.ball (P.eval b) εw ∩ Metric.ball ((s : ℂ) * v) r) ⊆
          {y : ℂ | ‖P.eval y - (s : ℂ) * v‖ < r} := by
        rintro _ ⟨y, ⟨hy1, hy2⟩, rfl⟩
        change ‖P.eval (loc_b y) - (s : ℂ) * v‖ < r
        rw [(hball_w y hy1).2]
        simpa [Metric.mem_ball, dist_eq_norm] using hy2
      have hx₁_in : x₁ ∈ loc_b '' (Metric.ball (P.eval b) εw ∩ Metric.ball ((s : ℂ) * v) r) :=
        ⟨P.eval x₁, ⟨(hball_x x₁ hx₁_ball).1, by
          rw [Metric.mem_ball, dist_eq_norm]; exact connectedComponentIn_subset _ z hx₁_Ur⟩,
          (hball_x x₁ hx₁_ball).2⟩
      have hx₂_in : x₂ ∈ loc_b '' (Metric.ball (P.eval b) εw ∩ Metric.ball ((s : ℂ) * v) r) :=
        ⟨P.eval x₂, ⟨(hball_x x₂ hx₂_ball).1, by
          rw [Metric.mem_ball, dist_eq_norm]; exact hΩb_lt x₂ hx₂_Ωb⟩,
          (hball_x x₂ hx₂_ball).2⟩
      have hx₂_Ur : x₂ ∈ Ur r := by
        have heq := connectedComponentIn_eq hx₁_Ur
        change x₂ ∈ connectedComponentIn {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ < r} z
        rw [heq]
        exact himg_conn.subset_connectedComponentIn hx₁_in himg_sub hx₂_in
      exact hΩb_sub hx₂_Ωb (subset_closure hx₂_Ur)
    exact subset_antisymm hEr0_sub (hEr_conn.isPreconnected.subset_connectedComponentIn (Or.inl rfl) subset_rfl)
  -- Therefore `ψ_ext(w) := z + (g_ext w)⁻¹` is a bijection `𝔻 \ {0} → Ωstar = (closure (Ur r))ᶜ`!
  have hψ_ext_bij : BijOn (fun w => z + (g_ext w)⁻¹) (Metric.ball 0 1 \ {0}) (closure (Ur r))ᶜ := by
    have hg_bij_Er : BijOn g_ext (Metric.ball 0 1) Er := hΩstar_eq ▸ hg_bij
    refine ⟨?_, ?_, ?_⟩
    · rintro w ⟨hw1, hw0⟩
      have hgw_ne : g_ext w ≠ 0 := fun h0 => hw0 (hg_bij_Er.injOn hw1 (Metric.mem_ball_self zero_lt_one) (h0.trans hg0.symm))
      rcases hg_bij_Er.mapsTo hw1 with h0 | ⟨y, hy, heq⟩
      · exact absurd h0 hgw_ne
      · have hy_eq : z + (g_ext w)⁻¹ = y := by rw [← heq]; simp
        dsimp only; rwa [hy_eq]
    · rintro w₁ ⟨h1, _⟩ w₂ ⟨h2, _⟩ heq
      have hinv_eq : (g_ext w₁)⁻¹ = (g_ext w₂)⁻¹ := by linear_combination heq
      exact hg_bij_Er.injOn h1 h2 (inv_injective hinv_eq)
    · intro y hy
      obtain ⟨w, hw1, hgw⟩ := hg_bij_Er.surjOn (Or.inr ⟨y, hy, rfl⟩)
      have hw0 : w ≠ 0 := fun h0 => by
        rw [h0, hg0] at hgw
        exact inv_ne_zero (sub_ne_zero.mpr (fun h => hy (subset_closure (by rw [h]; exact hz_Ur)))) hgw.symm
      exact ⟨w, ⟨hw1, hw0⟩, by dsimp only; rw [hgw]; simp⟩
  exact ⟨g_ext, hg_diff, hg_bij.injOn, hg0, hψ_ext_bij⟩

set_option maxHeartbeats 1600000 in
lemma cor_2_2_wr_r_in_Ur
    {P : ℂ[X]} {v : ℂ} (hv : 0 < ‖v‖) {s : ℝ} (_hs_pos : 0 < s) {z : ℂ}
    {loc : ℂ → ℂ} {δ₀ δ₁ : ℝ}
    (hloc_diff : DifferentiableOn ℂ loc (Metric.ball 0 δ₀))
    (hloc_inv : ∀ w ∈ Metric.ball (0 : ℂ) δ₀, P.eval (loc w) = w)
    {r_z η r₀ r_reg r : ℝ}
    (hr_z_pos : 0 < r_z) (hr_z_gap : s * ‖v‖ - r_z < min δ₀ δ₁)
    (hz_in_Ur : ∀ r' : ℝ, r_z < r' → r' < s * ‖v‖ →
      z ∈ connectedComponentIn {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ < r'}
        (loc (((s * ‖v‖ - r' + (r' - r_z) / 2 : ℝ) / ‖v‖ : ℂ) * v)))
    (hη_pos : 0 < η) (hη_lt : η ≤ 1 / 4)
    (hr₀_pos : 0 < r₀) (hr_z_le_r₀ : r_z ≤ r₀)
    (hr_reg_ge : r₀ ≤ r_reg) (hr1 : r_reg < r) (hr2 : r < s * ‖v‖)
    (harg_small : ∀ (r' : ℝ) (u : ℂ), r₀ ≤ r' → r' ≤ s * ‖v‖ → u ∈ Metric.closedBall (0 : ℂ) η →
      (s : ℂ) * v + (r' : ℂ) * ((-v / (‖v‖ : ℂ)) * ((1 - u) / (1 + u))) ∈ Metric.ball (0 : ℂ) (min δ₀ δ₁)) :
    ∀ u ∈ Metric.closedBall (0 : ℂ) η ∩ {u : ℂ | 0 < u.re},
      loc ((s : ℂ) * v + (r : ℂ) * ((-v / (‖v‖ : ℂ)) * ((1 - u) / (1 + u)))) ∈
        connectedComponentIn {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ < r} z := by
  set ρ : ℝ := ‖v‖
  set ζ₀ : ℂ := -v / (ρ : ℂ)
  have hζ₀_norm : ‖ζ₀‖ = 1 := by
    dsimp [ζ₀]; rw [norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hv), div_self (ne_of_gt hv)]
  let M : ℂ → ℂ := fun u => ζ₀ * ((1 - u) / (1 + u))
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
  let wr : ℝ → ℂ → ℂ := fun r' u => loc ((s : ℂ) * v + (r' : ℂ) * M u)
  let Ur : ℝ → Set ℂ := fun r' => connectedComponentIn {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ < r'} z
  intro u hu
  have harg_b := Metric.ball_subset_ball (min_le_left _ _)
    (harg_small r u (le_trans hr_reg_ge (le_of_lt hr1)) (le_of_lt hr2) hu.1)
  -- Connect `wr r (η/2)` (which is `loc (t_mid * v)`) to `wr r u` inside `{‖P - s v‖ < r}`!
  have hbase_mem : wr r (η / 2 : ℂ) ∈ Ur r := by
    -- `wr r (η/2)` lies on the ray `τ ↦ loc (τ * v)` at `τ = (s ρ - r + r * (2*(η/2)/(1+η/2))) / ρ`,
    -- connected inside `{‖P - s v‖ < r}` to `loc (((s ρ - r + (r - r_z)/2)/ρ) * v)` which is in `Ur r` by `hz_in_Ur`!
    have harg_base : (s : ℂ) * v + (r : ℂ) * M (η / 2 : ℂ) =
        ((((s * ρ - r * ((1 - η / 2) / (1 + η / 2))) / ρ : ℝ) : ℂ) * v) := by
      dsimp [M]
      have h1 : (1 : ℂ) + (η / 2 : ℂ) ≠ 0 := by
        intro h0; have := congr_arg Complex.re h0; simp at this; linarith
      have h2 : (r : ℂ) * (ζ₀ * ((1 - (η / 2 : ℂ)) / (1 + (η / 2 : ℂ)))) =
          -(((r * ((1 - η / 2) / (1 + η / 2)) / ρ : ℝ) : ℂ) * v) := by
        have hζ : ζ₀ = -v / (ρ : ℂ) := rfl
        rw [hζ]; push_cast; field_simp [show (ρ : ℂ) ≠ 0 by exact_mod_cast ne_of_gt hv, h1]
      rw [h2]; push_cast; field_simp [show (ρ : ℂ) ≠ 0 by exact_mod_cast ne_of_gt hv]; ring
    set τ₁ : ℝ := (s * ρ - r * ((1 - η / 2) / (1 + η / 2))) / ρ
    set τ₂ : ℝ := (s * ρ - r + (r - r_z) / 2) / ρ
    have hτ₁_pos : 0 < τ₁ := by
      dsimp [τ₁]; refine div_pos ?_ hv
      have hlt1 : (1 - η / 2) / (1 + η / 2) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      nlinarith [hr1, hr2, hr_reg_ge, hr₀_pos]
    have hτ₂_pos : 0 < τ₂ := div_pos (by linarith [le_trans hr_z_le_r₀ hr_reg_ge]) hv
    have hseg_in : ∀ τ ∈ Set.uIcc τ₁ τ₂,
        loc ((τ : ℂ) * v) ∈ {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ < r} := by
      intro τ hτ
      have hτ_pos : 0 < τ := lt_of_lt_of_le (lt_min hτ₁_pos hτ₂_pos) (Set.mem_uIcc.mp hτ |>.elim
        (fun h => le_trans (min_le_left _ _) h.1) (fun h => le_trans (min_le_right _ _) h.1))
      have hτ₁_ball : τ₁ * ρ < δ₀ := by
        have hnorm := Metric.mem_ball.mp (Metric.ball_subset_ball (min_le_left _ _)
          (harg_small r (η / 2 : ℂ) (le_trans hr_reg_ge (le_of_lt hr1)) (le_of_lt hr2)
            (by rw [Metric.mem_closedBall, dist_zero_right, show (η / 2 : ℂ) = (((η / 2 : ℝ)) : ℂ) by push_cast; rfl,
              Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith)))
        rw [dist_zero_right, harg_base, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hτ₁_pos)] at hnorm
        exact hnorm
      have hτ₂_ball : τ₂ * ρ < δ₀ := by
        dsimp [τ₂]
        have h1 : (s * ρ - r + (r - r_z) / 2) / ρ * ρ = s * ρ - r + (r - r_z) / 2 := by field_simp [ne_of_gt hv]
        rw [h1]
        linarith [hr_z_gap, min_le_left δ₀ δ₁, lt_of_le_of_lt hr_z_le_r₀ (lt_of_le_of_lt hr_reg_ge hr1)]
      have hτ_ball : (τ : ℂ) * v ∈ Metric.ball (0 : ℂ) δ₀ := by
        rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hτ_pos)]
        rcases Set.mem_uIcc.mp hτ with ⟨_, h2⟩ | ⟨_, h2⟩
        · linarith [mul_le_mul_of_nonneg_right h2 (le_of_lt hv)]
        · linarith [mul_le_mul_of_nonneg_right h2 (le_of_lt hv)]
      change ‖P.eval (loc ((τ : ℂ) * v)) - (s : ℂ) * v‖ < r
      rw [hloc_inv _ hτ_ball]
      have hfac : (τ : ℂ) * v - (s : ℂ) * v = ((τ - s : ℝ) : ℂ) * v := by push_cast; ring
      rw [hfac, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hτ₁_lt : s * ρ - τ₁ * ρ < r := by
        dsimp [τ₁]; have : (s * ρ - r * ((1 - η / 2) / (1 + η / 2))) / ρ * ρ = s * ρ - r * ((1 - η / 2) / (1 + η / 2)) := by field_simp [ne_of_gt hv]
        rw [this]
        have hlt1 : (1 - η / 2) / (1 + η / 2) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
        nlinarith [hr1, hr_reg_ge, hr₀_pos]
      have hτ₂_lt : s * ρ - τ₂ * ρ < r := by
        dsimp [τ₂]; have : (s * ρ - r + (r - r_z) / 2) / ρ * ρ = s * ρ - r + (r - r_z) / 2 := by field_simp [ne_of_gt hv]
        rw [this]; linarith [le_trans hr_z_le_r₀ hr_reg_ge]
      have hτ_lt_s : τ * ρ < s * ρ := by
        have h1 : τ₁ * ρ < s * ρ := by
          dsimp [τ₁]; have : (s * ρ - r * ((1 - η / 2) / (1 + η / 2))) / ρ * ρ = s * ρ - r * ((1 - η / 2) / (1 + η / 2)) := by field_simp [ne_of_gt hv]
          rw [this]; have hpos : 0 < (1 - η / 2) / (1 + η / 2) := div_pos (by linarith) (by linarith)
          nlinarith [hr1, hr_reg_ge, hr₀_pos]
        have h2 : τ₂ * ρ < s * ρ := by
          dsimp [τ₂]; have : (s * ρ - r + (r - r_z) / 2) / ρ * ρ = s * ρ - r + (r - r_z) / 2 := by field_simp [ne_of_gt hv]
          rw [this]; linarith [hr_z_pos, hr₀_pos, hr_reg_ge, hr1]
        rcases Set.mem_uIcc.mp hτ with ⟨_, hb⟩ | ⟨_, hb⟩
        · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hb (le_of_lt hv)) h2
        · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hb (le_of_lt hv)) h1
      have hτ_s : τ < s := lt_of_mul_lt_mul_right hτ_lt_s (le_of_lt hv)
      rw [abs_of_neg (by linarith)]
      rcases Set.mem_uIcc.mp hτ with ⟨ha, _⟩ | ⟨ha, _⟩
      · nlinarith [mul_le_mul_of_nonneg_right ha (le_of_lt hv)]
      · nlinarith [mul_le_mul_of_nonneg_right ha (le_of_lt hv)]
    have hseg_conn : IsPreconnected ((fun τ : ℝ => loc ((τ : ℂ) * v)) '' Set.uIcc τ₁ τ₂) := by
      refine isPreconnected_uIcc.image _ ?_
      refine hloc_diff.continuousOn.comp (Complex.continuous_ofReal.mul continuous_const).continuousOn ?_
      intro τ hτ
      have h := hseg_in τ hτ
      -- Same ball membership
      have hτ_pos : 0 < τ := lt_of_lt_of_le (lt_min hτ₁_pos hτ₂_pos) (Set.mem_uIcc.mp hτ |>.elim
        (fun h => le_trans (min_le_left _ _) h.1) (fun h => le_trans (min_le_right _ _) h.1))
      have hτ₁_ball : τ₁ * ρ < δ₀ := by
        have hnorm := Metric.mem_ball.mp (Metric.ball_subset_ball (min_le_left _ _)
          (harg_small r (η / 2 : ℂ) (le_trans hr_reg_ge (le_of_lt hr1)) (le_of_lt hr2)
            (by rw [Metric.mem_closedBall, dist_zero_right, show (η / 2 : ℂ) = (((η / 2 : ℝ)) : ℂ) by push_cast; rfl,
              Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith)))
        rw [dist_zero_right, harg_base, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hτ₁_pos)] at hnorm
        exact hnorm
      rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hτ_pos)]
      rcases Set.mem_uIcc.mp hτ with ⟨_, h2⟩ | ⟨_, h2⟩
      · have hτ₂_lt : τ₂ * ρ < δ₀ := by
          dsimp [τ₂]; have : (s * ρ - r + (r - r_z) / 2) / ρ * ρ = s * ρ - r + (r - r_z) / 2 := by field_simp [ne_of_gt hv]
          rw [this]; linarith [hr_z_gap, min_le_left δ₀ δ₁]
        linarith [mul_le_mul_of_nonneg_right h2 (le_of_lt hv)]
      · linarith [mul_le_mul_of_nonneg_right h2 (le_of_lt hv)]
    have hz_in' := hz_in_Ur r (lt_of_le_of_lt hr_z_le_r₀ (lt_of_le_of_lt hr_reg_ge hr1)) hr2
    have hτ₂_eq : loc (((s * ρ - r + (r - r_z) / 2 : ℝ) / ρ : ℂ) * v) = loc ((τ₂ : ℂ) * v) := by
      dsimp [τ₂]; push_cast; rfl
    rw [hτ₂_eq] at hz_in'
    have heq_comp : Ur r = connectedComponentIn {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ < r} (loc ((τ₂ : ℂ) * v)) :=
      (connectedComponentIn_eq hz_in').symm
    rw [heq_comp]
    dsimp [wr]; rw [harg_base]
    exact hseg_conn.subset_connectedComponentIn ⟨τ₂, Set.right_mem_uIcc, rfl⟩
      (by rintro _ ⟨τ, hτ, rfl⟩; exact hseg_in τ hτ) ⟨τ₁, Set.left_mem_uIcc, rfl⟩
  have hlin_cb (τ : ℝ) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
      ((1 - τ : ℝ) : ℂ) * (η / 2 : ℂ) + (τ : ℂ) * u ∈ Metric.closedBall (0 : ℂ) η := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hu_le : ‖u‖ ≤ η := by simpa [Metric.mem_closedBall, dist_zero_right] using hu.1
    calc
      ‖((1 - τ : ℝ) : ℂ) * (η / 2 : ℂ) + (τ : ℂ) * u‖ ≤ (1 - τ) * (η / 2) + τ * ‖u‖ := by
        refine le_trans (norm_add_le _ _) ?_
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (by linarith [hτ.2]), Real.norm_of_nonneg hτ.1,
          show ‖(η / 2 : ℂ)‖ = η / 2 by
            have : (η / 2 : ℂ) = (((η / 2 : ℝ)) : ℂ) := by push_cast; rfl
            rw [this, Complex.norm_real, Real.norm_of_nonneg (by linarith)]]
      _ ≤ η := by nlinarith [hτ.1, hτ.2, hη_pos]
  have hseg_u : IsPreconnected
      ((fun τ : ℝ => wr r (((1 - τ : ℝ) : ℂ) * (η / 2 : ℂ) + (τ : ℂ) * u)) '' Set.Icc 0 1) := by
    refine isPreconnected_Icc.image _ ?_
    have hlin : Continuous (fun τ : ℝ => ((1 - τ : ℝ) : ℂ) * (η / 2 : ℂ) + (τ : ℂ) * u) := by fun_prop
    have hM_c : ContinuousOn M (Metric.closedBall 0 η) := by
      have hnum : ContinuousOn (fun w : ℂ => 1 - w) (Metric.closedBall 0 η) := by fun_prop
      have hden : ContinuousOn (fun w : ℂ => 1 + w) (Metric.closedBall 0 η) := by fun_prop
      refine continuousOn_const.mul (hnum.div hden (fun w hw hzero => ?_))
      have h1 : w = -1 := eq_neg_of_add_eq_zero_right (by simpa only [add_comm] using hzero)
      rw [Metric.mem_closedBall, dist_zero_right, h1, norm_neg, norm_one] at hw
      linarith
    have hM_comp := hM_c.comp hlin.continuousOn hlin_cb
    have harg_c : ContinuousOn (fun τ : ℝ => (s : ℂ) * v +
        (r : ℂ) * M (((1 - τ : ℝ) : ℂ) * (η / 2 : ℂ) + (τ : ℂ) * u)) (Set.Icc 0 1) :=
      continuousOn_const.add (continuousOn_const.mul hM_comp)
    exact hloc_diff.continuousOn.comp harg_c (fun τ hτ => Metric.ball_subset_ball (min_le_left _ _)
      (harg_small r _ (le_trans hr_reg_ge (le_of_lt hr1)) (le_of_lt hr2) (hlin_cb τ hτ)))
  have heq_c : Ur r = connectedComponentIn {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ < r} (wr r (η / 2 : ℂ)) :=
    connectedComponentIn_eq hbase_mem
  change wr r u ∈ Ur r
  rw [heq_c]
  refine hseg_u.subset_connectedComponentIn ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩ ?_ ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩
  rintro _ ⟨τ, hτ, rfl⟩
  set uτ := ((1 - τ : ℝ) : ℂ) * (η / 2 : ℂ) + (τ : ℂ) * u
  have huτ_cb : uτ ∈ Metric.closedBall (0 : ℂ) η := hlin_cb τ hτ
  have huτ_re : 0 < uτ.re := by
    have hcast : (η / 2 : ℂ) = ((η / 2 : ℝ) : ℂ) := by push_cast; rfl
    simp only [uτ, hcast, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    have hu2 : 0 < u.re := hu.2
    rcases eq_or_lt_of_le hτ.1 with rfl | hpos
    · simp; linarith
    · nlinarith [hτ.2, hη_pos, hu2]
  have harg_b' := Metric.ball_subset_ball (min_le_left _ _)
    (harg_small r uτ (le_trans hr_reg_ge (le_of_lt hr1)) (le_of_lt hr2) huτ_cb)
  change ‖P.eval (wr r uτ) - (s : ℂ) * v‖ < r
  dsimp [wr]; rw [hloc_inv _ harg_b', add_sub_cancel_left, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (le_of_lt (lt_trans hr₀_pos (lt_of_le_of_lt hr_reg_ge hr1)))]
  nlinarith [hM_norm_lt1 uτ huτ_re, lt_trans hr₀_pos (lt_of_le_of_lt hr_reg_ge hr1)]

end DualSmale.Proofs
end
end


section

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
lemma cor_2_2_harnack_schwarz_quant
    {f : ℂ → ℂ} (hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hf_maps : MapsTo f (Metric.ball 0 1) (Metric.closedBall 0 1)) (hf0 : f 0 = 0)
    {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    ‖f w - w‖ ^ 2 ≤ 2 * ((1 + ‖w‖) / (1 - ‖w‖)) * (1 - (deriv f 0).re) := by
  have hw1 : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw
  set q : ℂ → ℂ := dslope (f) 0
  have hq_diff : DifferentiableOn ℂ q (Metric.ball 0 1) :=
    (Complex.differentiableOn_dslope (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))).mpr (hf_diff)
  have hq_le1 : ∀ u ∈ Metric.ball (0 : ℂ) 1, ‖q u‖ ≤ 1 := fun u hu => by
    simpa [q] using Complex.norm_dslope_le_div_of_mapsTo_ball (hf_diff) (by simpa [hf0] using hf_maps) hu
  have hq0 : q 0 = deriv (f) 0 := dslope_same (f) 0
  -- Apply Poisson formula on `ball 0 R` (`‖w‖ < R < 1`) to nonnegative harmonic function `u ↦ 1 - (q u).re`!
  have hre_bound : ∀ R : ℝ, ‖w‖ < R → R < 1 →
      1 - (q w).re ≤ ((R + ‖w‖) / (R - ‖w‖)) * (1 - (deriv (f) 0).re) := by
    intro R hwR hR1
    have hR0 : 0 < R := lt_of_le_of_lt (norm_nonneg w) hwR
    set hharm : ℂ → ℝ := fun u => 1 - (q u).re
    have hh_harm : InnerProductSpace.HarmonicOnNhd hharm (Metric.closedBall 0 R) := by
      intro u hu
      have hu1 : u ∈ Metric.ball (0 : ℂ) 1 := Metric.closedBall_subset_ball hR1 hu
      exact (InnerProductSpace.harmonicAt_const (1 : ℝ)).sub ((hq_diff.analyticOnNhd Metric.isOpen_ball) u hu1).harmonicAt_re
    have hpois := hh_harm.circleAverage_re_herglotzRieszKernel_smul (by simpa [Metric.mem_ball, dist_zero_right] using hwR)
    have hmean : Real.circleAverage hharm 0 R = 1 - (deriv (f) 0).re := by
      have h0 := hh_harm.circleAverage_re_herglotzRieszKernel_smul (Metric.mem_ball_self hR0)
      have hker0 : ∀ z ∈ Metric.sphere (0 : ℂ) R, (Complex.re ∘ herglotzRieszKernel 0 0) z = 1 := fun z hz => by
        have hz_ne : z ≠ 0 := norm_pos_iff.mp (by rw [show ‖z‖ = R by simpa [Metric.mem_sphere, dist_zero_right] using hz]; exact hR0)
        simp [herglotzRieszKernel_def, div_self hz_ne]
      rw [Real.circleAverage_congr_sphere (f₂ := hharm) (fun z hz => by
        rw [abs_of_pos hR0] at hz
        have hk := hker0 z hz
        change (Complex.re ∘ herglotzRieszKernel 0 0) z * hharm z = hharm z
        rw [hk, one_mul])] at h0
      simpa [hharm, hq0] using h0
    change hharm w ≤ ((R + ‖w‖) / (R - ‖w‖)) * (1 - (deriv f 0).re)
    rw [← hpois, ← hmean]
    have hptwise : ∀ z ∈ Metric.sphere (0 : ℂ) R,
        ((Complex.re ∘ herglotzRieszKernel 0 w) • hharm) z ≤ ((R + ‖w‖) / (R - ‖w‖)) * hharm z := by
      intro z hz
      have hhh_nn : 0 ≤ hharm z := by
        dsimp [hharm]
        have h1 := le_trans (Complex.re_le_norm (q z)) (hq_le1 z (Metric.closedBall_subset_ball hR1 (Metric.sphere_subset_closedBall hz)))
        linarith
      have hker_le := re_herglotzRieszKernel_le hz (by simpa [Metric.mem_ball, dist_zero_right] using hwR)
      simp only [sub_zero] at hker_le
      change (herglotzRieszKernel 0 w z).re * hharm z ≤ ((R + ‖w‖) / (R - ‖w‖)) * hharm z
      rw [herglotzRieszKernel_def, sub_zero, sub_zero]
      exact mul_le_mul_of_nonneg_right hker_le hhh_nn
    simp only [Real.circleAverage, smul_eq_mul]
    have h2pi_nn : 0 ≤ (2 * Real.pi)⁻¹ := inv_nonneg.mpr (by positivity)
    conv_rhs => rw [mul_left_comm, ← intervalIntegral.integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ h2pi_nn
    refine intervalIntegral.integral_mono_on (by positivity) ?_ ?_ (fun θ _ => hptwise _ (by simp [abs_of_pos hR0]))
    · refine Continuous.intervalIntegrable ?_ _ _
      have hc : Continuous (fun θ : ℝ => circleMap 0 R θ) := by fun_prop
      have hcm_sph : ∀ θ : ℝ, circleMap 0 R θ ∈ Metric.sphere (0 : ℂ) R := fun θ => by simp [abs_of_pos hR0]
      have hker_c : Continuous (fun θ : ℝ => (herglotzRieszKernel 0 w (circleMap 0 R θ)).re) := by
        simp only [herglotzRieszKernel_def, sub_zero]
        refine Complex.continuous_re.comp ((hc.add continuous_const).div (hc.sub continuous_const) (fun θ h0 => ?_))
        have h1 : circleMap 0 R θ = w := sub_eq_zero.mp h0
        have h2 := hcm_sph θ; rw [Metric.mem_sphere, dist_zero_right, h1] at h2; linarith
      have hh_c : Continuous (fun θ : ℝ => hharm (circleMap 0 R θ)) :=
        (hh_harm.continuousOn.mono Metric.sphere_subset_closedBall).comp_continuous hc hcm_sph
      exact hker_c.mul hh_c
    · refine Continuous.intervalIntegrable ?_ _ _
      have hc : Continuous (fun θ : ℝ => circleMap 0 R θ) := by fun_prop
      exact continuous_const.mul ((hh_harm.continuousOn.mono Metric.sphere_subset_closedBall).comp_continuous hc
        (fun θ => by simp [abs_of_pos hR0]))
  have hre_1 : 1 - (q w).re ≤ ((1 + ‖w‖) / (1 - ‖w‖)) * (1 - (deriv (f) 0).re) := by
    have htend : Tendsto (fun R : ℝ => ((R + ‖w‖) / (R - ‖w‖)) * (1 - (deriv (f) 0).re))
        (𝓝[<] 1) (𝓝 (((1 + ‖w‖) / (1 - ‖w‖)) * (1 - (deriv (f) 0).re))) := by
      have hc : ContinuousAt (fun R : ℝ => ((R + ‖w‖) / (R - ‖w‖)) * (1 - (deriv (f) 0).re)) 1 :=
        ((continuousAt_id.add continuousAt_const).div (continuousAt_id.sub continuousAt_const) (by
          change 1 - ‖w‖ ≠ 0
          exact (sub_pos.mpr hw1).ne')).mul continuousAt_const
      exact hc.tendsto.mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto htend (Filter.eventually_of_mem (Ioo_mem_nhdsLT hw1) (fun R hR => hre_bound R hR.1 hR.2))
  have hfn_sub : f w - w = w * (q w - 1) := by
    by_cases hw0 : w = 0
    · simp [hw0, hf0]
    · simp [q, dslope_of_ne _ hw0, slope_def_field, hf0, mul_sub, mul_div_cancel₀ _ hw0]
  have hq_sq : ‖q w - 1‖ ^ 2 ≤ 2 * (1 - (q w).re) := by
    have h1 : ‖q w - 1‖ ^ 2 = ‖q w‖ ^ 2 - 2 * (q w).re + 1 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]; ring
    have h2 := hq_le1 w hw
    nlinarith [norm_nonneg (q w)]
  rw [hfn_sub, norm_mul, mul_pow]
  have hw_sq : ‖w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w]
  calc
    ‖w‖ ^ 2 * ‖q w - 1‖ ^ 2 ≤ 1 * (2 * (1 - (q w).re)) :=
      mul_le_mul hw_sq hq_sq (sq_nonneg _) zero_le_one
    _ = 2 * (1 - (q w).re) := one_mul _
    _ ≤ 2 * (((1 + ‖w‖) / (1 - ‖w‖)) * (1 - (deriv (f) 0).re)) := by linarith
    _ = 2 * ((1 + ‖w‖) / (1 - ‖w‖)) * (1 - (deriv (f) 0).re) := by ring

set_option maxHeartbeats 1600000 in
lemma cor_2_2_fn_deriv_tendsto_one
    {Us : Set ℂ} {z : ℂ} (hz : z ∈ Us) (hUs_open : IsOpen Us)
    {φs : ℂ → ℂ} (hφs_diff : DifferentiableOn ℂ φs Us)
    (hφs_bij : BijOn φs Us (Metric.ball 0 1)) (hφs_z : φs z = 0)
    {Ur : ℝ → Set ℂ} {rn : ℕ → ℝ} {φn ψn : ℕ → ℂ → ℂ}
    (hφn_diff : ∀ n, DifferentiableOn ℂ (φn n) (Ur (rn n)))
    (hφn_bij : ∀ n, BijOn (φn n) (Ur (rn n)) (Metric.ball 0 1))
    (hleft_n : ∀ n, ∀ w ∈ Ur (rn n), ψn n (φn n w) = w)
    (hφn_z : ∀ n, φn n z = 0)
    (hexhaust : ∀ K : Set ℂ, IsCompact K → K ⊆ Us → ∃ N : ℕ, ∀ n ≥ N, K ⊆ Ur (rn n))
    (hfn_diff : ∀ n, DifferentiableOn ℂ (fun w => φs (ψn n w)) (Metric.ball 0 1))
    (hfn'_real : ∀ n, (deriv (fun w => φs (ψn n w)) 0).im = 0 ∧
      0 < (deriv (fun w => φs (ψn n w)) 0).re ∧ (deriv (fun w => φs (ψn n w)) 0).re ≤ 1) :
    Tendsto (fun n => (deriv (fun w => φs (ψn n w)) 0).re) atTop (𝓝 1) := by
  let fn : ℕ → ℂ → ℂ := fun n w => φs (ψn n w)
  rw [Metric.tendsto_atTop]
  intro ε hε
  set R : ℝ := max (1 / 2) (1 - ε / 2)
  have hR0 : 0 < R := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hR1 : R < 1 := max_lt (by norm_num) (by linarith)
  have hinv_s := differentiableOn_invFunOn_of_bijOn hUs_open Metric.isOpen_ball hφs_diff hφs_bij
  set φsinv := Function.invFunOn φs Us
  have hK_comp : IsCompact (φsinv '' Metric.closedBall 0 R) :=
    (isCompact_closedBall (0 : ℂ) R).image_of_continuousOn
      (hinv_s.1.continuousOn.mono (Metric.closedBall_subset_ball hR1))
  have hK_sub : φsinv '' Metric.closedBall 0 R ⊆ Us := by
    rintro _ ⟨w, hw, rfl⟩; exact hinv_s.2.2.2 w (Metric.closedBall_subset_ball hR1 hw)
  obtain ⟨N, hN⟩ := hexhaust _ hK_comp hK_sub
  refine ⟨N, fun n hn => ?_⟩
  -- On `ball 0 1`, `u ↦ φn n (φsinv (R * u))` maps `𝔻 → 𝔻` fixing `0` with derivative `R / (deriv (fn n) 0)`!
  let gn : ℂ → ℂ := fun u => φn n (φsinv ((R : ℂ) * u))
  have hgn_diff : DifferentiableOn ℂ gn (Metric.ball 0 1) := by
    have hmaps1 : MapsTo (fun u : ℂ => (R : ℂ) * u) (Metric.ball 0 1) (Metric.ball 0 R) := fun u hu => by
      rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hR0)]
      rw [Metric.mem_ball, dist_zero_right] at hu; nlinarith
    have hmaps2 : MapsTo (fun u : ℂ => φsinv ((R : ℂ) * u)) (Metric.ball 0 1) (Ur (rn n)) := fun u hu =>
      hN n hn ⟨(R : ℂ) * u, Metric.ball_subset_closedBall (hmaps1 hu), rfl⟩
    exact (hφn_diff n).comp ((hinv_s.1.mono (Metric.ball_subset_ball (le_of_lt hR1))).comp
      ((differentiableOn_const (R : ℂ)).mul differentiableOn_id) hmaps1) hmaps2
  have hgn_maps : MapsTo gn (Metric.ball 0 1) (Metric.closedBall 0 1) := fun u hu => by
    have hmem : φsinv ((R : ℂ) * u) ∈ Ur (rn n) :=
      hN n hn ⟨(R : ℂ) * u, Metric.ball_subset_closedBall (by
        rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hR0)]
        rw [Metric.mem_ball, dist_zero_right] at hu; nlinarith), rfl⟩
    exact Metric.ball_subset_closedBall ((hφn_bij n).mapsTo hmem)
  have hgn0 : gn 0 = 0 := by
    calc gn 0 = φn n (φsinv (φs z)) := by dsimp [gn]; rw [mul_zero, hφs_z]
      _ = φn n z := by rw [hinv_s.2.1 z hz]
      _ = 0 := hφn_z n
  have hgn'_le1 : ‖deriv gn 0‖ ≤ 1 :=
    Complex.norm_deriv_le_one_of_mapsTo_ball hgn_diff (by simpa [hgn0] using hgn_maps) zero_lt_one
  -- Show `deriv gn 0 * deriv (fn n) 0 = R` by differentiating `fn n (gn u) = R * u` at `0`!
  have hfn_gn : ∀ u ∈ Metric.ball (0 : ℂ) 1, fn n (gn u) = (R : ℂ) * u := by
    intro u hu
    have hmem : φsinv ((R : ℂ) * u) ∈ Ur (rn n) :=
      hN n hn ⟨(R : ℂ) * u, Metric.ball_subset_closedBall (by
        rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hR0)]
        rw [Metric.mem_ball, dist_zero_right] at hu; nlinarith), rfl⟩
    dsimp [fn, gn]
    rw [hleft_n n _ hmem, hinv_s.2.2.1 _ (by
      rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hR0)]
      rw [Metric.mem_ball, dist_zero_right] at hu; nlinarith)]
  have hprod_R : deriv (fn n) 0 * deriv gn 0 = (R : ℂ) := by
    have h1 : HasDerivAt (fun u => fn n (gn u)) (deriv (fn n) 0 * deriv gn 0) 0 := by
      have hf : HasDerivAt (fn n) (deriv (fn n) 0) (gn 0) := by
        rw [hgn0]; exact ((hfn_diff n).differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))).hasDerivAt
      have hg : HasDerivAt gn (deriv gn 0) 0 :=
        (hgn_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))).hasDerivAt
      exact hf.comp 0 hg
    have h2 : HasDerivAt (fun u => fn n (gn u)) (R : ℂ) 0 := by
      have hlin : HasDerivAt (fun u : ℂ => (R : ℂ) * u) (R : ℂ) 0 := by simpa [mul_one] using (hasDerivAt_id (0 : ℂ)).const_mul (R : ℂ)
      exact hlin.congr_of_eventuallyEq (Filter.eventually_of_mem (Metric.ball_mem_nhds 0 zero_lt_one) hfn_gn)
    exact h1.unique h2
  have hR_le : R ≤ (deriv (fn n) 0).re := by
    have hnorm := congr_arg norm hprod_R
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hR0)] at hnorm
    have hfn_norm : ‖deriv (fn n) 0‖ = (deriv (fn n) 0).re := by
      have h1 : deriv (fn n) 0 = (((deriv (fn n) 0).re : ℝ) : ℂ) := by
        apply Complex.ext
        · simp
        · simpa [fn] using (hfn'_real n).1
      have hre_pos : 0 < (deriv (fn n) 0).re := hfn'_real n |>.2.1
      conv_lhs => rw [h1]
      rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt hre_pos)]
    rw [hfn_norm] at hnorm
    nlinarith [(hfn'_real n).2.1, norm_nonneg (deriv gn 0)]
  rw [Real.dist_eq, abs_of_nonpos (by linarith [(hfn'_real n).2.2])]
  linarith [le_max_right (1 / 2 : ℝ) (1 - ε / 2)]

set_option maxHeartbeats 1600000 in
lemma cor_2_2_ptwise_lim
    {P : ℂ[X]} {v : ℂ} (hv : 0 < ‖v‖) {s : ℝ} (hs_pos : 0 < s)
    {Us : Set ℂ}
    (hUs_comp : ∃ p₀ ∈ P.eval ⁻¹' tangentDisc v s, Us = connectedComponentIn (P.eval ⁻¹' tangentDisc v s) p₀)
    (hUs_open : IsOpen Us) {z : ℂ} (hz : z ∈ Us) (hz_ne0 : z ≠ 0)
    {loc : ℂ → ℂ} {δ₀ δ₁ : ℝ}
    (hloc_diff : DifferentiableOn ℂ loc (Metric.ball 0 δ₀)) (hloc0 : loc 0 = 0)
    (hloc_inv : ∀ w ∈ Metric.ball (0 : ℂ) δ₀, P.eval (loc w) = w)
    (hloc_Us : ∀ t : ℝ, 0 < t → t * ‖v‖ < δ₀ → t < 2 * s → loc ((t : ℂ) * v) ∈ Us)
    (hloc_away_z : ∀ ⦃x : ℂ⦄, dist x 0 < δ₁ → dist (loc x) (loc 0) < ‖z‖ / 2)
    {η r₀ r_reg : ℝ} (hη_pos : 0 < η) (hη_lt : η ≤ 1 / 4) (hr₀_lt : r₀ < s * ‖v‖)
    (harg_small : ∀ (r' : ℝ) (u : ℂ), r₀ ≤ r' → r' ≤ s * ‖v‖ → u ∈ Metric.closedBall (0 : ℂ) η →
      (s : ℂ) * v + (r' : ℂ) * ((-v / (‖v‖ : ℂ)) * ((1 - u) / (1 + u))) ∈ Metric.ball (0 : ℂ) (min δ₀ δ₁))
    {φs : ℂ → ℂ} (hφs_diff : DifferentiableOn ℂ φs Us)
    (hφs_bij : BijOn φs Us (Metric.ball 0 1)) (hφs_z : φs z = 0)
    {rn : ℕ → ℝ} (hrn_in : ∀ n, r_reg < rn n ∧ rn n < s * ‖v‖)
    (hrn_mono : Monotone rn) (hrn_lim : Tendsto rn atTop (𝓝 (s * ‖v‖)))
    (hUr_props : ∀ r : ℝ, r_reg < r → r < s * ‖v‖ →
      IsOpen (connectedComponentIn {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ < r} z) ∧
      IsConnected (connectedComponentIn {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ < r} z) ∧
      connectedComponentIn {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ < r} z ⊆ Us ∧
      z ∈ connectedComponentIn {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ < r} z ∧
      (∀ b ∈ frontier (connectedComponentIn {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ < r} z), ‖P.eval b - (s : ℂ) * v‖ = r) ∧
      HasNoHoles (connectedComponentIn {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ < r} z))
    {φn ψn : ℕ → ℂ → ℂ}
    (hφn_diff : ∀ n, DifferentiableOn ℂ (φn n) (connectedComponentIn {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ < rn n} z))
    (hψn_diff : ∀ n, DifferentiableOn ℂ (ψn n) (Metric.ball 0 1))
    (hφn_bij : ∀ n, BijOn (φn n) (connectedComponentIn {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ < rn n} z) (Metric.ball 0 1))
    (hψn_bij : ∀ n, BijOn (ψn n) (Metric.ball 0 1) (connectedComponentIn {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ < rn n} z))
    (hleft_n : ∀ n, ∀ w ∈ connectedComponentIn {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ < rn n} z, ψn n (φn n w) = w)
    (hφn_z : ∀ n, φn n z = 0)
    (hexhaust : ∀ K : Set ℂ, IsCompact K → K ⊆ Us → ∃ N : ℕ, ∀ n ≥ N, K ⊆ connectedComponentIn {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ < rn n} z)
    (hfn'_real : ∀ n, (deriv (fun w => φs (ψn n w)) 0).im = 0 ∧
      0 < (deriv (fun w => φs (ψn n w)) 0).re ∧ (deriv (fun w => φs (ψn n w)) 0).re ≤ 1)
    (hfn'_lim : Tendsto (fun n => (deriv (fun w => φs (ψn n w)) 0).re) atTop (𝓝 1))
    (hfn_quant : ∀ (n : ℕ) (w : ℂ) (_hw : w ∈ Metric.ball (0 : ℂ) 1),
      ‖φs (ψn n w) - w‖ ^ 2 ≤ 2 * ((1 + ‖w‖) / (1 - ‖w‖)) * (1 - (deriv (fun u => φs (ψn n u)) 0).re))
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    Tendsto (fun n => Real.cos θ * (-Real.log ‖φn n (loc ((s : ℂ) * v + (rn n : ℂ) *
        ((-v / (‖v‖ : ℂ)) * ((1 - ((η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) /
          (1 + ((η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))))))‖))
      atTop (𝓝 (Real.cos θ * (if 0 < (((η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re then
        -Real.log ‖φs (loc ((s : ℂ) * v + ((s * ‖v‖ : ℝ) : ℂ) *
          ((-v / (‖v‖ : ℂ)) * ((1 - ((η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) /
            (1 + ((η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))))))‖ else 0))) := by
  set ρ : ℝ := ‖v‖
  have hsρ_pos : 0 < s * ρ := mul_pos hs_pos hv
  set ζ₀ : ℂ := -v / (ρ : ℂ)
  have hζ₀_norm : ‖ζ₀‖ = 1 := by
    dsimp [ζ₀]; rw [norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hv), div_self (ne_of_gt hv)]
  have hζ₀_mul_ρ : (ρ : ℂ) * ζ₀ = -v := by
    dsimp [ζ₀]; field_simp [show (ρ : ℂ) ≠ 0 by exact_mod_cast ne_of_gt hv]
  let M : ℂ → ℂ := fun u => ζ₀ * ((1 - u) / (1 + u))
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
  have hsv_add : (s : ℂ) * v + ((s * ρ : ℝ) : ℂ) * ζ₀ = 0 := by
    push_cast; rw [mul_assoc, hζ₀_mul_ρ]; ring
  let wr : ℝ → ℂ → ℂ := fun r' u => loc ((s : ℂ) * v + (r' : ℂ) * M u)
  let Ur : ℝ → Set ℂ := fun r' => connectedComponentIn {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ < r'} z
  let fn : ℕ → ℂ → ℂ := fun n w => φs (ψn n w)
  let gs : ℂ → ℝ := fun u => if 0 < u.re then -Real.log ‖φs (wr (s * ρ) u)‖ else 0
  set u : ℂ := (η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hu_cb : u ∈ Metric.closedBall (0 : ℂ) η := by
    rw [Metric.mem_closedBall, dist_zero_right]; dsimp [u]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hη_pos),
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hu_re : 0 < u.re := by
    dsimp [u]; simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
      zero_mul, sub_zero]
    exact mul_pos hη_pos (Real.cos_pos_of_mem_Ioo hθ)
  have hwr_lim : Tendsto (fun n => wr (rn n) u) atTop (𝓝 (wr (s * ρ) u)) := by
    have harg_b := Metric.ball_subset_ball (min_le_left _ _)
      (harg_small (s * ρ) u (le_of_lt hr₀_lt) le_rfl hu_cb)
    have hc_loc := (hloc_diff.differentiableAt (Metric.isOpen_ball.mem_nhds harg_b)).continuousAt
    have harg_lim : Tendsto (fun n => (s : ℂ) * v + (rn n : ℂ) * M u) atTop (𝓝 ((s : ℂ) * v + ((s * ρ : ℝ) : ℂ) * M u)) :=
      tendsto_const_nhds.add (((Complex.continuous_ofReal.tendsto _).comp hrn_lim).mul tendsto_const_nhds)
    exact hc_loc.tendsto.comp harg_lim
  -- `wr (s ρ) u ∈ Us`, so a closed ball `closedBall (wr (s ρ) u) δu ⊂ Us` lies in `Ur (rn N₀)` for some `N₀`!
  -- Therefore for all `n ≥ N₀`, `wr (rn n) u ∈ closedBall (wr (s ρ) u) δu ⊆ Ur (rn N₀) ⊆ Ur (rn n)`,
  -- so by Schwarz lemma on `φn n ∘ ψn N₀ : 𝔻 → 𝔻`, `‖φn n (wr (rn n) u)‖ ≤ R_u < 1` uniformly!
  have hwr_s_Us : wr (s * ρ) u ∈ Us := by
    -- Same check as `hwr_Us_cl`: `wr (s ρ) u ∈ Us` because `u.re > 0`
    have hbase_in : wr (s * ρ) (η / 2 : ℂ) ∈ Us := by
      have harg : (s : ℂ) * v + ((s * ρ : ℝ) : ℂ) * M (η / 2 : ℂ) =
          (((2 * (η / 2) * s / (1 + η / 2) : ℝ) : ℂ) * v) := by
        dsimp [M]
        have h1 : (1 : ℂ) + (η / 2 : ℂ) ≠ 0 := by intro h0; have := congr_arg Complex.re h0; simp at this; linarith
        have h2η : (2 : ℂ) + (η : ℂ) ≠ 0 := by intro h0; have := congr_arg Complex.re h0; simp at this; linarith
        have h2 : (s : ℂ) * v + ((s * ρ : ℝ) : ℂ) * (ζ₀ * ((1 - (η / 2 : ℂ)) / (1 + (η / 2 : ℂ)))) =
            (s : ℂ) * v * (1 - (1 - (η / 2 : ℂ)) / (1 + (η / 2 : ℂ))) := by
          have hsv' := hsv_add; push_cast at hsv' ⊢
          linear_combination ((1 - (η / 2 : ℂ)) / (1 + (η / 2 : ℂ))) * hsv'
        rw [h2]; push_cast; field_simp [h1, h2η]; ring
      have hmem_b := Metric.ball_subset_ball (min_le_left _ _)
        (harg_small (s * ρ) (η / 2 : ℂ) (le_of_lt hr₀_lt) le_rfl
          (by rw [Metric.mem_closedBall, dist_zero_right, show (η / 2 : ℂ) = (((η / 2 : ℝ)) : ℂ) by push_cast; rfl,
            Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith))
      dsimp [wr]; rw [harg]
      refine hloc_Us _ (by positivity) ?_ (by rw [div_lt_iff₀ (by linarith)]; nlinarith [hη_pos, hη_lt, hs_pos])
      have hnorm := Metric.mem_ball.mp hmem_b
      rw [dist_zero_right, harg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hnorm; exact hnorm
    have hlin_cb (τ : ℝ) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
        ((1 - τ : ℝ) : ℂ) * (η / 2 : ℂ) + (τ : ℂ) * u ∈ Metric.closedBall (0 : ℂ) η := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hu_le : ‖u‖ ≤ η := by simpa [Metric.mem_closedBall, dist_zero_right] using hu_cb
      calc ‖((1 - τ : ℝ) : ℂ) * (η / 2 : ℂ) + (τ : ℂ) * u‖ ≤ (1 - τ) * (η / 2) + τ * ‖u‖ := by
            refine le_trans (norm_add_le _ _) ?_
            rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg (by linarith [hτ.2]), Real.norm_of_nonneg hτ.1,
              show ‖(η / 2 : ℂ)‖ = η / 2 by
                have : (η / 2 : ℂ) = (((η / 2 : ℝ)) : ℂ) := by push_cast; rfl
                rw [this, Complex.norm_real, Real.norm_of_nonneg (by linarith)]]
        _ ≤ η := by nlinarith [hτ.1, hτ.2, hη_pos]
    have hseg_conn : IsPreconnected
        ((fun τ : ℝ => wr (s * ρ) (((1 - τ : ℝ) : ℂ) * (η / 2 : ℂ) + (τ : ℂ) * u)) '' Set.Icc 0 1) := by
      refine isPreconnected_Icc.image _ ?_
      have hlin : Continuous (fun τ : ℝ => ((1 - τ : ℝ) : ℂ) * (η / 2 : ℂ) + (τ : ℂ) * u) := by fun_prop
      have hM_c : ContinuousOn M (Metric.closedBall 0 η) := by
        have hnum : ContinuousOn (fun w : ℂ => 1 - w) (Metric.closedBall 0 η) := by fun_prop
        have hden : ContinuousOn (fun w : ℂ => 1 + w) (Metric.closedBall 0 η) := by fun_prop
        refine continuousOn_const.mul (hnum.div hden (fun w hw hzero => ?_))
        have h1 : w = -1 := eq_neg_of_add_eq_zero_right (by simpa only [add_comm] using hzero)
        rw [Metric.mem_closedBall, dist_zero_right, h1, norm_neg, norm_one] at hw
        linarith
      have hM_comp := hM_c.comp hlin.continuousOn hlin_cb
      have harg_c : ContinuousOn (fun τ : ℝ => (s : ℂ) * v +
          ((s * ρ : ℝ) : ℂ) * M (((1 - τ : ℝ) : ℂ) * (η / 2 : ℂ) + (τ : ℂ) * u)) (Set.Icc 0 1) :=
        continuousOn_const.add (continuousOn_const.mul hM_comp)
      exact hloc_diff.continuousOn.comp harg_c (fun τ hτ => Metric.ball_subset_ball (min_le_left _ _)
        (harg_small (s * ρ) _ (le_of_lt hr₀_lt) le_rfl (hlin_cb τ hτ)))
    rcases hUs_comp with ⟨p₀, _, hUs_eq⟩
    rw [hUs_eq] at hbase_in ⊢
    rw [connectedComponentIn_eq hbase_in]
    refine hseg_conn.subset_connectedComponentIn ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩ ?_ ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩
    rintro _ ⟨τ, hτ, rfl⟩
    set uτ := ((1 - τ : ℝ) : ℂ) * (η / 2 : ℂ) + (τ : ℂ) * u
    have huτ_cb : uτ ∈ Metric.closedBall (0 : ℂ) η := hlin_cb τ hτ
    have huτ_re : 0 < uτ.re := by
      have hcast : (η / 2 : ℂ) = ((η / 2 : ℝ) : ℂ) := by push_cast; rfl
      simp only [uτ, hcast, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      rcases eq_or_lt_of_le hτ.1 with rfl | hpos
      · simp; linarith
      · nlinarith [hτ.2, hη_pos, hu_re]
    have harg_b' := Metric.ball_subset_ball (min_le_left _ _)
      (harg_small (s * ρ) uτ (le_of_lt hr₀_lt) le_rfl huτ_cb)
    change ‖P.eval (wr (s * ρ) uτ) - (s : ℂ) * v‖ < s * ρ
    dsimp [wr]; rw [hloc_inv _ harg_b', add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (le_of_lt hsρ_pos)]
    nlinarith [hM_norm_lt1 uτ huτ_re]
  obtain ⟨δu, hδu, hball_u⟩ := Metric.isOpen_iff.mp hUs_open (wr (s * ρ) u) hwr_s_Us
  have hcb_u_sub : Metric.closedBall (wr (s * ρ) u) (δu / 2) ⊆ Us :=
    (Metric.closedBall_subset_ball (half_lt_self hδu)).trans hball_u
  obtain ⟨N₀, hN₀⟩ := hexhaust _ (isCompact_closedBall _ _) hcb_u_sub
  have hUr_mono : ∀ m n : ℕ, m ≤ n → Ur (rn m) ⊆ Ur (rn n) := fun m n hmn =>
    (hUr_props (rn m) (hrn_in m).1 (hrn_in m).2).2.1.isPreconnected.subset_connectedComponentIn
      (hUr_props (rn m) (hrn_in m).1 (hrn_in m).2).2.2.2.1
      (fun w hw => lt_of_lt_of_le (show ‖P.eval w - (s : ℂ) * v‖ < rn m from connectedComponentIn_subset _ z hw) (hrn_mono hmn))
  -- Max of `‖φn N₀‖` on compact `closedBall (wr (s ρ) u) (δu / 2) ⊆ Ur (rn N₀)` is some `Ru < 1`!
  have hcont_N₀ : ContinuousOn (fun w => ‖φn N₀ w‖) (Metric.closedBall (wr (s * ρ) u) (δu / 2)) :=
    ((hφn_diff N₀).continuousOn.mono (hN₀ N₀ le_rfl)).norm
  obtain ⟨wmax, hwmax_cb, hwmax_max⟩ :=
    (isCompact_closedBall (wr (s * ρ) u) (δu / 2)).exists_isMaxOn
      ⟨wr (s * ρ) u, Metric.mem_closedBall_self (le_of_lt (half_pos hδu))⟩ hcont_N₀
  set Ru : ℝ := ‖φn N₀ wmax‖
  have hRu_lt1 : Ru < 1 := by
    simpa [Ru, Metric.mem_ball, dist_zero_right] using (hφn_bij N₀).mapsTo (hN₀ N₀ le_rfl hwmax_cb)
  -- For all `n ≥ N₀` with `wr (rn n) u ∈ closedBall (wr (s ρ) u) (δu / 2)`, `‖φn n (wr (rn n) u)‖ ≤ Ru`!
  have hwn_le_Ru : ∀ᶠ n : ℕ in atTop, wr (rn n) u ∈ Ur (rn n) ∧ ‖φn n (wr (rn n) u)‖ ≤ Ru := by
    filter_upwards [Filter.eventually_ge_atTop N₀,
      hwr_lim.eventually (Metric.ball_mem_nhds _ (half_pos hδu))] with n hn hnear
    have hcb_mem : wr (rn n) u ∈ Metric.closedBall (wr (s * ρ) u) (δu / 2) := Metric.ball_subset_closedBall hnear
    have hin_N₀ : wr (rn n) u ∈ Ur (rn N₀) := hN₀ N₀ le_rfl hcb_mem
    have hin_n : wr (rn n) u ∈ Ur (rn n) := hUr_mono N₀ n hn hin_N₀
    refine ⟨hin_n, ?_⟩
    -- Schwarz lemma on `φn n ∘ ψn N₀ : 𝔻 → 𝔻` fixing `0`!
    have hcomp_diff : DifferentiableOn ℂ (fun w => φn n (ψn N₀ w)) (Metric.ball 0 1) :=
      (hφn_diff n).comp (hψn_diff N₀) (fun w hw => hUr_mono N₀ n hn ((hψn_bij N₀).mapsTo hw))
    have hcomp_maps : MapsTo (fun w => φn n (ψn N₀ w)) (Metric.ball 0 1) (Metric.closedBall 0 1) :=
      fun w hw => Metric.ball_subset_closedBall ((hφn_bij n).mapsTo (hUr_mono N₀ n hn ((hψn_bij N₀).mapsTo hw)))
    have hcomp0 : φn n (ψn N₀ 0) = 0 := by
      calc φn n (ψn N₀ 0) = φn n (ψn N₀ (φn N₀ z)) := by rw [hφn_z N₀]
        _ = φn n z := by rw [hleft_n N₀ z (hUr_props (rn N₀) (hrn_in N₀).1 (hrn_in N₀).2).2.2.2.1]
        _ = 0 := hφn_z n
    have hsch := Complex.norm_le_norm_of_mapsTo_ball hcomp_diff hcomp_maps hcomp0
      (by simpa [Metric.mem_ball, dist_zero_right] using (hφn_bij N₀).mapsTo hin_N₀)
    rw [hleft_n N₀ _ hin_N₀] at hsch
    exact le_trans hsch (hwmax_max hcb_mem)
  -- Hence `‖φs (wr (rn n) u) - φn n (wr (rn n) u)‖ → 0` by `hfn_quant`!
  have hdiff_zero : Tendsto (fun n => ‖φs (wr (rn n) u) - φn n (wr (rn n) u)‖) atTop (𝓝 0) := by
    have hbound_lim : Tendsto (fun n => Real.sqrt (2 * ((1 + Ru) / (1 - Ru)) * (1 - (deriv (fn n) 0).re)))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun n => 2 * ((1 + Ru) / (1 - Ru)) * (1 - (deriv (fn n) 0).re)) atTop (𝓝 0) := by
        simpa [fn, sub_self, mul_zero] using (tendsto_const_nhds (x := 2 * ((1 + Ru) / (1 - Ru)))).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hfn'_lim)
      simpa [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp h1
    refine squeeze_zero' (Filter.Eventually.of_forall (fun _ => norm_nonneg _)) ?_ hbound_lim
    filter_upwards [hwn_le_Ru] with n ⟨hin_n, hle_Ru⟩
    have hq := hfn_quant n (φn n (wr (rn n) u)) ((hφn_bij n).mapsTo hin_n)
    rw [hleft_n n _ hin_n] at hq
    have hmono_frac : (1 + ‖φn n (wr (rn n) u)‖) / (1 - ‖φn n (wr (rn n) u)‖) ≤ (1 + Ru) / (1 - Ru) := by
      rw [div_le_div_iff₀ (by linarith [norm_nonneg (φn n (wr (rn n) u))]) (by linarith)]
      nlinarith [hle_Ru]
    have h1m_nn : 0 ≤ 1 - (deriv (fn n) 0).re := by linarith [(hfn'_real n).2.2]
    have hsq_le : ‖φs (wr (rn n) u) - φn n (wr (rn n) u)‖ ^ 2 ≤
        2 * ((1 + Ru) / (1 - Ru)) * (1 - (deriv (fn n) 0).re) :=
      le_trans hq (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmono_frac (by norm_num)) h1m_nn)
    exact Real.le_sqrt_of_sq_le hsq_le
  have hφs_lim : Tendsto (fun n => ‖φs (wr (rn n) u)‖) atTop (𝓝 ‖φs (wr (s * ρ) u)‖) :=
    (((hφs_diff.differentiableAt (hUs_open.mem_nhds hwr_s_Us)).continuousAt.norm).tendsto).comp hwr_lim
  have hφn_norm_lim : Tendsto (fun n => ‖φn n (wr (rn n) u)‖) atTop (𝓝 ‖φs (wr (s * ρ) u)‖) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hφs_lim (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hdiff_zero (ε / 2) (half_pos hε)
    refine ⟨max N₁ N₂, fun n hn => ?_⟩
    have h1 := hN₁ n (le_trans (le_max_left _ _) hn)
    have h2 := hN₂ n (le_trans (le_max_right _ _) hn)
    rw [Real.dist_eq] at h1 h2 ⊢
    rw [sub_zero, abs_of_nonneg (norm_nonneg _)] at h2
    have htri : |‖φn n (wr (rn n) u)‖ - ‖φs (wr (rn n) u)‖| ≤ ‖φs (wr (rn n) u) - φn n (wr (rn n) u)‖ := by
      rw [abs_sub_comm]; exact abs_norm_sub_norm_le _ _
    have htri2 := abs_sub_le ‖φn n (wr (rn n) u)‖ ‖φs (wr (rn n) u)‖ ‖φs (wr (s * ρ) u)‖
    linarith
  have hφs_u_ne0 : ‖φs (wr (s * ρ) u)‖ ≠ 0 := by
    refine norm_ne_zero_iff.mpr (fun h0 => ?_)
    have heq := hφs_bij.injOn hwr_s_Us hz (h0.trans hφs_z.symm)
    have hmem := Metric.mem_ball.mp (Metric.ball_subset_ball (min_le_right _ _)
      (harg_small (s * ρ) u (le_of_lt hr₀_lt) le_rfl hu_cb))
    have hnear := hloc_away_z hmem
    rw [dist_eq_norm, hloc0, sub_zero] at hnear
    change ‖wr (s * ρ) u‖ < ‖z‖ / 2 at hnear; rw [heq] at hnear; linarith [norm_pos_iff.mpr hz_ne0]
  have hlog_lim := ((Real.continuousAt_log hφs_u_ne0).tendsto.comp hφn_norm_lim).neg.const_mul (Real.cos θ)
  change Tendsto (fun n => Real.cos θ * (-Real.log ‖φn n (wr (rn n) u)‖)) atTop (𝓝 (Real.cos θ * gs u))
  have hgs_u : gs u = -Real.log ‖φs (wr (s * ρ) u)‖ := by dsimp [gs]; rw [ite_eq_left hu_re]
  rw [hgs_u]
  exact hlog_lim

end DualSmale.Proofs
end
end
