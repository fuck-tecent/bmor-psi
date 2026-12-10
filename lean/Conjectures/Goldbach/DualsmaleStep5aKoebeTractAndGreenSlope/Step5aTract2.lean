import Conjectures.Goldbach.DualsmaleStep5aKoebeTractAndGreenSlope.Step5aTract1

noncomputable section

namespace DualSmale.Step5a

open DualSmale DualSmale.Proofs Polynomial Complex Filter Metric Set Topology
open scoped Topology BigOperators Interval Classical

set_option maxHeartbeats 1600000 in
theorem level_tangent_uniformization
    {d : ℕ} (hd2 : 2 ≤ d) {P : ℂ[X]} (hP : IsNormalized d P)
    {f_c : ℂ → ℂ} {A_d c₁ : ℂ}
    (hfc_inv : IsFirstInverseBranch P f_c 1)
    (hfc_sing : IsFirstSingularTarget P f_c 1 A_d c₁)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    let b_r : ℂ := f_c (((1 - r : ℝ) : ℂ) * A_d)
    let p₀_r : ℂ := f_c (((1 - r / 2 : ℝ) : ℂ) * A_d)
    let U_r : Set ℂ := connectedComponentIn (P.eval ⁻¹' Metric.ball A_d r) p₀_r
    P.derivative.eval b_r ≠ 0 ∧
    P.eval b_r = ((1 - r : ℝ) : ℂ) * A_d ∧
    P.eval p₀_r ∈ Metric.ball A_d r ∧
    b_r ∈ frontier U_r ∧
    HasNoHoles U_r ∧
    ∃ ξ : ℂ → ℂ,
      DifferentiableOn ℂ ξ U_r ∧
      BijOn ξ U_r rightHalfPlane ∧
      Tendsto (fun z => ((((r : ℂ) * A_d) / (P.eval z - P.eval b_r)) - (1 / 2 : ℂ)) / ξ z)
        (𝓝[U_r] b_r) (𝓝 1) ∧
      ∀ z ∈ U_r, 2 * (ξ z).re ≤ (d : ℝ) * (r / ‖P.derivative.eval b_r‖) ^ 2 / ‖z - b_r‖ ^ 2 := by
  intro b_r p₀_r U_r
  have hA : ‖A_d‖ = 1 := hfc_sing.1
  have hwB : ((1 - r : ℝ) : ℂ) * A_d ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith only [hr1]),
      hA, mul_one]; linarith only [hr0]
  have hP'br_ne : P.derivative.eval b_r ≠ 0 := by
    have h1 := (P.hasDerivAt b_r).comp (((1 - r : ℝ) : ℂ) * A_d)
      ((hfc_inv.2.1.differentiableAt (isOpen_ball.mem_nhds hwB)).hasDerivAt)
    have hid : HasDerivAt (fun u => P.eval (f_c u)) 1 (((1 - r : ℝ) : ℂ) * A_d) :=
      (hasDerivAt_id _).congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_ball.mem_nhds hwB) hfc_inv.2.2.2.1)
    have hmul := h1.unique hid
    exact fun h0 => by rw [h0, zero_mul] at hmul; exact zero_ne_one hmul
  have hP_br : P.eval b_r = ((1 - r : ℝ) : ℂ) * A_d := hfc_inv.2.2.2.1 _ hwB
  have hp₀_ball : P.eval p₀_r ∈ Metric.ball A_d r := by
    have hwB2 : ((1 - r / 2 : ℝ) : ℂ) * A_d ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith only [hr1]),
        hA, mul_one]; linarith only [hr0]
    rw [hfc_inv.2.2.2.1 _ hwB2, mem_ball, dist_eq_norm]
    have hsub : ((1 - r / 2 : ℝ) : ℂ) * A_d - A_d = -(((r / 2 : ℝ) : ℂ) * A_d) := by push_cast; ring
    rw [hsub, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (half_pos hr0).le, hA, mul_one]
    exact half_lt_self hr0
  let Q := normalizePoly P b_r
  have hQ : IsNormalized d Q := affine_invariance_norm hd2 hP.1 b_r hP'br_ne
  let α := P.derivative.eval b_r
  have hα_ne : α ≠ 0 := hP'br_ne
  let v := (r : ℂ) * A_d / α
  have hv_norm : ‖v‖ = r / ‖α‖ := by
    dsimp [v]; rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le, hA, mul_one]
  have hv_pos : 0 < ‖v‖ := by rw [hv_norm]; exact div_pos hr0 (norm_pos_iff.mpr hα_ne)
  have hQ_eval : ∀ w : ℂ, Q.eval w = (P.eval (b_r + w) - ((1 - r : ℝ) : ℂ) * A_d) / α := fun w => by
    dsimp [Q, normalizePoly, α]
    simp [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_comp, hP_br, div_eq_inv_mul, add_comm]
  have hpre_iff : ∀ w : ℂ, Q.eval w ∈ tangentDisc v 1 ↔ P.eval (b_r + w) ∈ Metric.ball A_d r := fun w => by
    rw [tangentDisc, mem_setOf_eq, mem_ball, dist_eq_norm, hQ_eval w]
    have hsub : (P.eval (b_r + w) - ((1 - r : ℝ) : ℂ) * A_d) / α - (1 : ℝ) * v =
        (P.eval (b_r + w) - A_d) / α := by
      dsimp [v]; push_cast; field_simp [hα_ne]; ring
    rw [hsub, norm_div, one_mul, hv_norm, div_lt_div_iff_of_pos_right (norm_pos_iff.mpr hα_ne)]
  let loc : ℂ → ℂ := fun u => f_c (((1 - r : ℝ) : ℂ) * A_d + α * u) - b_r
  have hloc_maps : MapsTo (fun u : ℂ => ((1 - r : ℝ) : ℂ) * A_d + α * u) (Metric.ball 0 ‖v‖) (Metric.ball 0 1) := fun u hu => by
    rw [mem_ball_zero_iff] at hu ⊢
    have h1 : ‖α * u‖ < r := by
      rw [hv_norm] at hu; rw [norm_mul]; exact (lt_div_iff₀' (norm_pos_iff.mpr hα_ne)).mp hu
    have h2 : ‖((1 - r : ℝ) : ℂ) * A_d‖ = 1 - r := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith only [hr1]), hA, mul_one]
    exact lt_of_le_of_lt (norm_add_le _ _) (by linarith only [h1, h2])
  have hloc_diff : DifferentiableOn ℂ loc (Metric.ball 0 ‖v‖) :=
    (hfc_inv.2.1.comp ((differentiableOn_const _).add ((differentiableOn_const α).mul differentiableOn_id)) hloc_maps).sub
      (differentiableOn_const _)
  have hloc0 : loc 0 = 0 := by simp [loc, b_r]
  have hloc_inv : ∀ u ∈ Metric.ball (0 : ℂ) ‖v‖, Q.eval (loc u) = u := fun u hu => by
    rw [hQ_eval]; dsimp [loc]
    rw [add_sub_cancel, hfc_inv.2.2.2.1 _ (hloc_maps hu), add_sub_cancel_left, mul_div_cancel_left₀ _ hα_ne]
  let U_Q : Set ℂ := connectedComponentIn (Q.eval ⁻¹' tangentDisc v 1) (p₀_r - b_r)
  have htrans_eq : ∀ z : ℂ, z ∈ U_r ↔ z - b_r ∈ U_Q := by
    have himg : (fun w : ℂ => b_r + w) '' U_Q = U_r := by
      let hhomeo : Homeomorph ℂ ℂ := Homeomorph.addLeft b_r
      have hpre : hhomeo '' (Q.eval ⁻¹' tangentDisc v 1) = P.eval ⁻¹' Metric.ball A_d r := by
        ext z; simp only [mem_image, mem_preimage, hhomeo, Homeomorph.coe_addLeft]
        exact ⟨fun ⟨w, hw, hzw⟩ => by rw [← hzw]; exact (hpre_iff w).mp hw,
               fun hz => ⟨z - b_r, (hpre_iff _).mpr (by simpa [add_sub_cancel] using hz), add_sub_cancel _ _⟩⟩
      have hcc := hhomeo.image_connectedComponentIn (s := Q.eval ⁻¹' tangentDisc v 1)
        ((hpre_iff (p₀_r - b_r)).mpr (by simpa [add_sub_cancel] using hp₀_ball))
      rw [hpre] at hcc
      change (fun w : ℂ => b_r + w) '' U_Q =
        connectedComponentIn (P.eval ⁻¹' Metric.ball A_d r) (b_r + (p₀_r - b_r)) at hcc
      rwa [add_sub_cancel] at hcc
    intro z; rw [← himg]; simp only [mem_image]
    exact ⟨fun ⟨w, hw, hzw⟩ => by rwa [← hzw, add_sub_cancel_left], fun hz => ⟨z - b_r, hz, add_sub_cancel _ _⟩⟩
  have hloc_in : ∀ t : ℝ, 0 < t → t * ‖v‖ < ‖v‖ → t < 2 → loc ((t : ℂ) * v) ∈ U_Q := by
    intro t ht0 htv _
    have ht1 : t < 1 := by nlinarith only [htv, hv_pos]
    let γ : ℝ → ℂ := fun s => loc ((s : ℂ) * v)
    have hγ_cont : ContinuousOn γ (Set.Icc (min t (1 / 2)) (max t (1 / 2))) :=
      hloc_diff.continuousOn.comp (Complex.continuous_ofReal.mul continuous_const).continuousOn (fun s hs => by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (le_trans (le_min ht0.le (by norm_num)) hs.1)]
        have hs1 : s < 1 := lt_of_le_of_lt hs.2 (max_lt ht1 (by norm_num))
        nlinarith only [hs1, hv_pos])
    have hγ_pre : γ '' Set.Icc (min t (1 / 2)) (max t (1 / 2)) ⊆ Q.eval ⁻¹' tangentDisc v 1 := by
      rintro _ ⟨s, hs, rfl⟩
      have hs0 : 0 < s := lt_of_lt_of_le (lt_min ht0 (by norm_num)) hs.1
      have hs1 : s < 1 := lt_of_le_of_lt hs.2 (max_lt ht1 (by norm_num))
      have hsv_B : (s : ℂ) * v ∈ Metric.ball (0 : ℂ) ‖v‖ := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le]
        nlinarith only [hs1, hv_pos]
      change Q.eval (loc ((s : ℂ) * v)) ∈ tangentDisc v 1
      rw [hloc_inv _ hsv_B, tangentDisc, mem_setOf_eq]
      have hsub : (s : ℂ) * v - (1 : ℝ) * v = -(((1 - s : ℝ) : ℂ) * v) := by push_cast; ring
      rw [hsub, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith only [hs1]), one_mul]
      nlinarith only [hs0, hv_pos]
    have hγ_half : γ (1 / 2) = p₀_r - b_r := by
      dsimp [γ, loc, v, p₀_r]; congr 2; push_cast; field_simp [hα_ne]; ring
    have hsub_UQ := ((convex_Icc (min t (1 / 2)) (max t (1 / 2))).isPreconnected.image γ hγ_cont).subset_connectedComponentIn
      ⟨1 / 2, ⟨min_le_right _ _, le_max_right _ _⟩, hγ_half⟩ hγ_pre
    exact hsub_UQ ⟨t, ⟨min_le_left _ _, le_max_left _ _⟩, rfl⟩
  obtain ⟨hUQ_noHoles, ξ_Q, hξQ_diff, hξQ_bij, hξQ_asymp, hξQ_bd⟩ :=
    exists_tangentDisc_unit_uniformization hd2 hQ hv_pos
      ((hpre_iff (p₀_r - b_r)).mpr (by simpa [add_sub_cancel] using hp₀_ball))
      hv_pos hloc_diff hloc0 hloc_inv hloc_in
  let ξ : ℂ → ℂ := fun z => ξ_Q (z - b_r)
  have hUr_noHoles : HasNoHoles U_r := by
    have hsub_eq : (fun z : ℂ => z - b_r) ⁻¹' U_Q = U_r := Set.ext fun z => (htrans_eq z).symm
    rw [← hsub_eq]
    refine ⟨hUQ_noHoles.1.preimage (continuous_id.sub continuous_const), ?_, ?_⟩
    · have himg : (fun w : ℂ => w + b_r) '' U_Q = (fun z : ℂ => z - b_r) ⁻¹' U_Q := by
        ext z; simp only [mem_image, mem_preimage]
        exact ⟨fun ⟨w, hw, hzw⟩ => by rwa [← hzw, add_sub_cancel_right], fun hz => ⟨z - b_r, hz, sub_add_cancel _ _⟩⟩
      rw [← himg]; exact hUQ_noHoles.2.1.image _ (continuous_id.add continuous_const).continuousOn
    · intro W hW_open hW_conn hW_bdd hW_fr z hzW
      let W' : Set ℂ := (fun u : ℂ => u - b_r) '' W
      have hW'_open : IsOpen W' := (Homeomorph.subRight b_r).isOpenMap W hW_open
      have hW'_conn : IsConnected W' := hW_conn.image _ (continuous_id.sub continuous_const).continuousOn
      have hW'_bdd : Bornology.IsBounded W' := by
        obtain ⟨R, hR⟩ := hW_bdd.subset_closedBall (0 : ℂ)
        exact (isBounded_closedBall (x := (0 : ℂ)) (r := max R 0 + ‖b_r‖)).subset (by
          rintro _ ⟨u, hu, rfl⟩; rw [mem_closedBall_zero_iff]
          have h1 := (mem_closedBall_zero_iff.mp (hR hu)).trans (le_max_left R 0)
          exact (norm_sub_le u b_r).trans (by linarith only [h1]))
      have hW'_fr : frontier W' ⊆ U_Q := by
        have hfr_eq : frontier W' = (fun u : ℂ => u - b_r) '' frontier W :=
          (Homeomorph.subRight b_r).image_frontier W |>.symm
        rw [hfr_eq]; rintro _ ⟨u, hu, rfl⟩; exact hW_fr hu
      exact hUQ_noHoles.2.2 W' hW'_open hW'_conn hW'_bdd hW'_fr ⟨z, hzW, rfl⟩
  have hbr_fr : b_r ∈ frontier U_r := by
    have hnotU : b_r ∉ U_r := fun hU => by
      have hlt : ‖P.eval b_r - A_d‖ < r := by
        simpa [mem_ball, dist_eq_norm] using connectedComponentIn_subset (P.eval ⁻¹' Metric.ball A_d r) _ hU
      rw [hP_br] at hlt
      have hsub : ((1 - r : ℝ) : ℂ) * A_d - A_d = -((r : ℂ) * A_d) := by push_cast; ring
      rw [hsub, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le, hA, mul_one] at hlt
      exact lt_irrefl _ hlt
    refine ⟨?_, by rwa [hUr_noHoles.1.interior_eq]⟩
    rw [Metric.mem_closure_iff]; intro ρ hρ
    have hfc := hfc_inv.2.1.continuousOn.continuousAt (isOpen_ball.mem_nhds hwB)
    obtain ⟨δf, hδf, hbf⟩ := Metric.continuousAt_iff.mp hfc ρ hρ
    let s_t : ℝ := min (δf / 2) (r / 2)
    have hst0 : 0 < s_t := lt_min (half_pos hδf) (half_pos hr0)
    have hst_le : s_t ≤ r / 2 := min_le_right _ _
    set w_s : ℂ := ((1 - r + s_t : ℝ) : ℂ) * A_d
    refine ⟨f_c w_s, ?_, by
      rw [dist_comm]; refine hbf ?_
      rw [dist_eq_norm]; dsimp [w_s]
      have hsub : ((1 - r + s_t : ℝ) : ℂ) * A_d - ((1 - r : ℝ) : ℂ) * A_d = (s_t : ℂ) * A_d := by push_cast; ring
      rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hst0.le, hA, mul_one]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδf)⟩
    let γ : ℝ → ℂ := fun u => f_c (((1 - r + u : ℝ) : ℂ) * A_d)
    have hγ_c : ContinuousOn γ (Set.Icc s_t (r / 2)) :=
      hfc_inv.2.1.continuousOn.comp ((Complex.continuous_ofReal.comp (continuous_const.add continuous_id)).mul continuous_const).continuousOn
        (fun u hu => by
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith only [hu.1, hr1, hst0]), hA, mul_one]
          linarith only [hu.2, hr0])
    have hγ_pre : γ '' Set.Icc s_t (r / 2) ⊆ P.eval ⁻¹' Metric.ball A_d r := by
      rintro _ ⟨u, hu, rfl⟩
      rw [mem_preimage, mem_ball, dist_eq_norm]
      rw [hfc_inv.2.2.2.1 _ (by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith only [hu.1, hr1, hst0]), hA, mul_one]
        linarith only [hu.2, hr0])]
      have hsub : ((1 - r + u : ℝ) : ℂ) * A_d - A_d = -(((r - u : ℝ) : ℂ) * A_d) := by push_cast; ring
      rw [hsub, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith only [hu.2, hr0]), hA, mul_one]
      linarith only [hu.1, hst0]
    exact ((convex_Icc s_t (r / 2)).isPreconnected.image γ hγ_c).subset_connectedComponentIn
      ⟨r / 2, ⟨hst_le, le_rfl⟩, by dsimp [γ, p₀_r]; congr 2; push_cast; ring⟩ hγ_pre ⟨s_t, ⟨le_rfl, hst_le⟩, rfl⟩
  refine ⟨hP'br_ne, hP_br, hp₀_ball, hbr_fr, hUr_noHoles, ξ,
    hξQ_diff.comp (differentiableOn_id.sub (differentiableOn_const _)) (fun z hz => (htrans_eq z).mp hz),
    ?_, ?_, ?_⟩
  · refine ⟨fun z hz => hξQ_bij.mapsTo ((htrans_eq z).mp hz),
      fun z₁ hz₁ z₂ hz₂ heq => sub_left_inj.mp (hξQ_bij.injOn ((htrans_eq z₁).mp hz₁) ((htrans_eq z₂).mp hz₂) heq),
      fun W hW => ?_⟩
    obtain ⟨w, hw, rfl⟩ := hξQ_bij.surjOn hW
    exact ⟨w + b_r, (htrans_eq _).mpr (by simpa [add_sub_cancel_right] using hw), by simp [ξ]⟩
  · have hmap : Tendsto (fun z : ℂ => z - b_r) (𝓝[U_r] b_r) (𝓝[U_Q] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨by
        have hsub_t : Tendsto (fun z : ℂ => z - b_r) (𝓝 b_r) (𝓝 (b_r - b_r)) :=
          (continuous_id.sub continuous_const).tendsto b_r
        rw [sub_self] at hsub_t
        exact hsub_t.mono_left nhdsWithin_le_nhds,
        Filter.eventually_of_mem self_mem_nhdsWithin (fun z hz => (htrans_eq z).mp hz)⟩
    refine (hξQ_asymp.comp hmap).congr fun z => ?_
    simp only [Function.comp_apply, ξ]
    congr 2; rw [hQ_eval, add_sub_cancel, hP_br]; dsimp [v]; field_simp [hα_ne]
  · intro z hz
    have h1 := hξQ_bd (z - b_r) ((htrans_eq z).mp hz)
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_le_iff₀ hd_pos, hv_norm] at h1
    have hrew : (r / ‖α‖) ^ 2 / ‖z - b_r‖ ^ 2 * (d : ℝ) = (d : ℝ) * (r / ‖α‖) ^ 2 / ‖z - b_r‖ ^ 2 := by ring
    linarith only [h1, hrew]

theorem blaschke_green_lower_at_Y
    {d : ℕ} (hd2 : 2 ≤ d) {P : ℂ[X]} (hP : IsNormalized d P)
    (hweak_crit : ∀ z : ℂ, P.derivative.eval z = 0 → ‖P.eval z‖ ≤ ‖z‖ / (d : ℝ))
    (hcount : ∀ s : ℝ, 0 < s →
      (((criticalCopies P).filter (fun z => ‖z‖ ≤ s)).card : ℝ) ≤ 14 * Real.sqrt ((d : ℝ) * s))
    {f_c : ℂ → ℂ} {A_d c₁ : ℂ}
    (hfc_inv : IsFirstInverseBranch P f_c 1)
    (hfc_sing : IsFirstSingularTarget P f_c 1 A_d c₁)
    {S u : ℝ} (hS : 100 ≤ S) (hu : 100 ≤ u)
    (hd_big : Real.exp (35000 * (S + u)) ≤ (d : ℝ))
    {U : Set ℂ} {ξ : ℂ → ℂ}
    (hV_sub_U : connectedComponentIn (P.eval ⁻¹' Metric.ball A_d (Real.exp (-S)))
      (f_c (((1 - Real.exp (-(S + u)) : ℝ) : ℂ) * A_d)) ⊆ U)
    (hξ_diff : DifferentiableOn ℂ ξ U)
    (hξ_bij : BijOn ξ U rightHalfPlane) :
    let δ : ℝ := Real.exp (-S)
    let x : ℝ := S + u
    let Y : ℂ := f_c (((1 - Real.exp (-x) : ℝ) : ℂ) * A_d)
    let V : Set ℂ := connectedComponentIn (P.eval ⁻¹' Metric.ball A_d δ) Y
    let K₁ : Multiset ℂ := (criticalCopies P).filter (fun z => z ∈ V)
    u - Real.log (8 * u) ≤
      (K₁.map (fun ck => -Real.log ‖(ξ Y - ξ ck) / (ξ Y + star (ξ ck))‖)).sum := by
  intro δ x Y V K₁
  have hA : ‖A_d‖ = 1 := hfc_sing.1
  have hδ_pos : 0 < δ := Real.exp_pos _
  have hδ_lt1 : δ < 1 := Real.exp_lt_one_iff.mpr (by linarith only [hS])
  have hx_ge : 200 ≤ x := by dsimp [x]; linarith only [hS, hu]
  set w₀ : ℂ := ((1 - Real.exp (-x) : ℝ) : ℂ) * A_d
  have hw₀_B : w₀ ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, hA, mul_one,
      Real.norm_of_nonneg (by linarith [Real.exp_lt_one_iff.mpr (by linarith only [hx_ge] : -x < 0)])]
    linarith [Real.exp_pos (-x)]
  have hPY : P.eval Y = w₀ := hfc_inv.2.2.2.1 w₀ hw₀_B
  have hPY_sub : P.eval Y - A_d = -(A_d * ((Real.exp (-x) : ℝ) : ℂ)) := by
    rw [hPY]; dsimp [w₀]; push_cast; ring
  have hPY_norm : ‖P.eval Y - A_d‖ = Real.exp (-x) := by
    rw [hPY_sub, norm_neg, norm_mul, hA, one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hPY_in_V : ‖P.eval Y - A_d‖ < δ := by
    rw [hPY_norm]; dsimp [δ, x]; exact Real.exp_lt_exp.mpr (by linarith only [hu])
  have hY_in_V : Y ∈ V := mem_connectedComponentIn (by simpa [mem_ball, dist_eq_norm] using hPY_in_V)
  have hPY'_ne : P.derivative.eval Y ≠ 0 := by
    have h1 := (P.hasDerivAt Y).comp w₀ ((hfc_inv.2.1.differentiableAt (isOpen_ball.mem_nhds hw₀_B)).hasDerivAt)
    have hid : HasDerivAt (fun w => P.eval (f_c w)) 1 w₀ :=
      (hasDerivAt_id w₀).congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_ball.mem_nhds hw₀_B) hfc_inv.2.2.2.1)
    have hmul := h1.unique hid
    exact fun h0 => by rw [h0, zero_mul] at hmul; exact zero_ne_one hmul
  have hV_noHoles : HasNoHoles V := by
    have hV_eq : V = connectedComponentIn {z : ℂ | ‖P.eval z - A_d‖ < δ} Y := by
      dsimp only [V]; congr 1; ext z; simp [mem_ball, dist_eq_norm]
    rw [hV_eq]; exact hasNoHoles_polySublevel_component P A_d δ (by rw [hP.1]; omega) hPY_in_V
  have hV_ne_univ : V ≠ Set.univ := fun huniv => by
    have h0V : (0 : ℂ) ∈ V := huniv ▸ Set.mem_univ 0
    have h0b := connectedComponentIn_subset _ _ h0V
    rw [Set.mem_preimage, Metric.mem_ball, dist_eq_norm, hP.2.1, zero_sub, norm_neg, hA] at h0b
    linarith only [h0b, hδ_lt1]
  obtain ⟨φ_V, ψ_V, hφV_diff, hψV_diff, hφV_bij, hψV_bij, hψφ, hφψ, hφV_Y0, _, _⟩ :=
    riemann_mapping_of_hasSqrt (isAnalyticallySimplyConnected_of_hasNoHoles hV_noHoles) hV_ne_univ hY_in_V
  have hψV_0 : ψ_V 0 = Y := by rw [← hφV_Y0]; exact hψφ Y hY_in_V
  let B : ℂ → ℂ := fun ζ => (P.eval (ψ_V ζ) - A_d) / (δ : ℂ)
  have hB_diff : DifferentiableOn ℂ B (Metric.ball 0 1) :=
    ((P.differentiable.differentiableOn.comp hψV_diff (mapsTo_univ _ _)).sub (differentiableOn_const A_d)).div_const _
  have hB_lt1 : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, ‖B ζ‖ < 1 := fun ζ hζ => by
    dsimp [B]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le, div_lt_one hδ_pos]
    simpa [mem_ball, dist_eq_norm] using connectedComponentIn_subset _ _ (hψV_bij.mapsTo hζ)
  have hB0_norm : ‖B 0‖ = Real.exp (-u) := by
    dsimp [B]; rw [hψV_0, norm_div, hPY_norm, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]
    dsimp [δ, x]; rw [← Real.exp_sub]; congr 1; ring
  have hB_nz := blaschke_zero_free_on_half_ball hP hweak_crit hcount hfc_inv hfc_sing hS hu hd_big
    hφV_diff hψV_diff hφV_bij hψV_bij hψφ hφψ hφV_Y0
  have hB'_le : ‖deriv B 0‖ ≤ 4 * u * Real.exp (-u) :=
    halfplane_schwarz_pick_blaschke (by linarith only [hu]) hB_diff hB_lt1 hB_nz hB0_norm
  have hB'_0 : deriv B 0 = P.derivative.eval Y * deriv ψ_V 0 / (δ : ℂ) := by
    have hψ0_da := hψV_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
    have h1 := ((P.hasDerivAt (ψ_V 0)).comp (0 : ℂ) hψ0_da.hasDerivAt).sub_const A_d
    rw [hψV_0] at h1
    exact (h1.div_const (δ : ℂ)).deriv
  have hψV'_ne : deriv ψ_V 0 ≠ 0 :=
    deriv_ne_zero_of_injOn isOpen_ball hψV_diff hψV_bij.injOn 0 (mem_ball_self zero_lt_one)
  have hderiv_inv : deriv ψ_V 0 * deriv φ_V Y = 1 := by
    have hψ0_da := hψV_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
    have hφY_da := hφV_diff.differentiableAt (hV_noHoles.1.mem_nhds hY_in_V)
    have hφ0 : HasDerivAt φ_V (deriv φ_V (ψ_V 0)) (ψ_V 0) := by rw [hψV_0]; exact hφY_da.hasDerivAt
    have hcomp : HasDerivAt (fun ζ => φ_V (ψ_V ζ)) (deriv φ_V Y * deriv ψ_V 0) 0 := by
      have h := hφ0.comp 0 hψ0_da.hasDerivAt; rwa [hψV_0] at h
    have hid : id =ᶠ[𝓝 0] (fun ζ => φ_V (ψ_V ζ)) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)) (fun ζ hζ => (hφψ ζ hζ).symm)
    rw [mul_comm]; exact (hcomp.congr_of_eventuallyEq hid).unique (hasDerivAt_id 0)
  have hφY'_ne : deriv φ_V Y ≠ 0 := right_ne_zero_of_mul_eq_one hderiv_inv
  have hψV'_norm : ‖deriv ψ_V 0‖ = ‖deriv φ_V Y‖⁻¹ := by
    have h1 := congrArg norm hderiv_inv; rw [norm_mul, norm_one] at h1
    exact eq_inv_of_mul_eq_one_left h1
  have hblaschke := blaschke_hyperbolic_deriv_le_green_sum hd2 hP hδ_pos hPY_in_V
    hV_sub_U hξ_diff hξ_bij.injOn (fun z hz => hξ_bij.mapsTo hz)
    hφV_diff hψV_diff hφV_bij hψV_bij hψφ hφψ hY_in_V hPY'_ne
  have hβ_eq : (1 - ‖φ_V Y‖ ^ 2) * ‖P.derivative.eval Y‖ /
      (δ * ‖deriv φ_V Y‖ * (1 - ‖(P.eval Y - A_d) / (δ : ℂ)‖ ^ 2)) =
      ‖deriv B 0‖ / (1 - Real.exp (-u) ^ 2) := by
    rw [hφV_Y0, norm_zero, sq, mul_zero, sub_zero, one_mul]
    have hB0_eq : ‖(P.eval Y - A_d) / (δ : ℂ)‖ = Real.exp (-u) := by simpa [B, hψV_0] using hB0_norm
    rw [hB0_eq, hB'_0, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le, hψV'_norm]
    have h2 : 0 < ‖deriv φ_V Y‖ := norm_pos_iff.mpr hφY'_ne
    have h3 : 1 - Real.exp (-u) ^ 2 ≠ 0 := by
      have hlt1 : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (by linarith only [hu])
      nlinarith only [hlt1, Real.exp_pos (-u)]
    field_simp [hδ_pos.ne', h2.ne', h3]
  have h1 : -Real.log (‖deriv B 0‖ / (1 - Real.exp (-u) ^ 2)) ≤
      (K₁.map (fun ck => -Real.log ‖(ξ Y - ξ ck) / (ξ Y + star (ξ ck))‖)).sum := by
    simpa only [hβ_eq] using hblaschke
  have hB'_pos : 0 < ‖deriv B 0‖ := by
    rw [hB'_0, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]
    exact div_pos (mul_pos (norm_pos_iff.mpr hPY'_ne) (norm_pos_iff.mpr hψV'_ne)) hδ_pos
  have hden_ge : (2 / 3 : ℝ) ≤ 1 - Real.exp (-u) ^ 2 := by
    have hlt : Real.exp (-u) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      have := Real.add_one_le_exp u; linarith only [this, hu]
    have hsq : Real.exp (-u) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le hlt 2
    linarith only [hsq]
  have hden_pos : 0 < 1 - Real.exp (-u) ^ 2 := lt_of_lt_of_le (by norm_num) hden_ge
  have hratio : ‖deriv B 0‖ / (1 - Real.exp (-u) ^ 2) ≤ 8 * u * Real.exp (-u) := by
    rw [div_le_iff₀ hden_pos]
    have hpos : 0 ≤ u * Real.exp (-u) := mul_nonneg (by linarith only [hu]) (Real.exp_pos _).le
    calc ‖deriv B 0‖ ≤ 4 * u * Real.exp (-u) := hB'_le
      _ ≤ (8 * (2 / 3 : ℝ)) * (u * Real.exp (-u)) := by nlinarith only [hpos]
      _ ≤ (8 * (1 - Real.exp (-u) ^ 2)) * (u * Real.exp (-u)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hden_ge (by norm_num)) hpos
      _ = 8 * u * Real.exp (-u) * (1 - Real.exp (-u) ^ 2) := by ring
  have hlog_le : Real.log (‖deriv B 0‖ / (1 - Real.exp (-u) ^ 2)) ≤ Real.log (8 * u) - u := by
    have h8_pos : 0 < 8 * u := by linarith only [hu]
    calc Real.log (‖deriv B 0‖ / (1 - Real.exp (-u) ^ 2))
        ≤ Real.log (8 * u * Real.exp (-u)) := Real.log_le_log (div_pos hB'_pos hden_pos) hratio
      _ = Real.log (8 * u) + Real.log (Real.exp (-u)) := Real.log_mul h8_pos.ne' (Real.exp_pos _).ne'
      _ = Real.log (8 * u) - u := by rw [Real.log_exp]; ring
  linarith only [h1, hlog_le]

set_option maxHeartbeats 2400000 in
theorem shifted_tract_harnack_slope
    {d : ℕ} (hd2 : 2 ≤ d) {c : Fin (d - 1) → ℂ} (hc_ne : ∀ j, c j ≠ 0)
    (hweak : ∀ j, ‖(criticalPolynomial c).eval (c j)‖ ≤ ‖c j‖ / (d : ℝ))
    (hcount : ∀ s : ℝ, 0 < s →
      (((criticalCopies (criticalPolynomial c)).filter (fun z => ‖z‖ ≤ s)).card : ℝ) ≤ 14 * Real.sqrt ((d : ℝ) * s))
    {f_c : ℂ → ℂ} {A_d c₁ : ℂ}
    (hfc_inv : IsFirstInverseBranch (criticalPolynomial c) f_c 1)
    (hfc_sing : IsFirstSingularTarget (criticalPolynomial c) f_c 1 A_d c₁)
    {S : ℝ} (hS : 1000 ≤ S)
    (hd_big : Real.exp ((10 : ℝ) ^ 8 * (Real.exp (3 * S)) ^ 2) ≤ (d : ℝ))
    {Ψ : ℂ → ℂ}
    (hΨ0 : Ψ 0 = 0)
    (hΨ_diff : DifferentiableOn ℂ Ψ
      (Metric.ball ((Real.exp (3 * S) : ℝ) : ℂ) (Real.exp (3 * S)) ∪ Metric.ball (0 : ℂ) (7 / 16)))
    (hΨ_P : ∀ s ∈ Metric.ball ((Real.exp (3 * S) : ℝ) : ℂ) (Real.exp (3 * S)) ∪ Metric.ball (0 : ℂ) (7 / 16),
      (criticalPolynomial c).eval (Ψ s) = A_d * (1 - Complex.exp (-s)))
    (hΨ_real : ∀ t : ℝ, 0 < t → t < 2 * Real.exp (3 * S) →
      Ψ (t : ℂ) = f_c (((1 - Real.exp (-t) : ℝ) : ℂ) * A_d))
    (hΨ_norm : ∀ s ∈ Metric.ball ((Real.exp (3 * S) : ℝ) : ℂ) (Real.exp (3 * S)), ‖Ψ s‖ < (d : ℝ) / 2)
    {r : ℝ} (hr_lo : 1 - 2 * Real.exp (-S) ≤ r) (hr_hi : r ≤ 1)
    {ξ_r : ℂ → ℂ}
    (hUr_open : IsOpen (connectedComponentIn ((criticalPolynomial c).eval ⁻¹' Metric.ball A_d r)
      (f_c (((1 - r / 2 : ℝ) : ℂ) * A_d))))
    (hξ_diff : DifferentiableOn ℂ ξ_r
      (connectedComponentIn ((criticalPolynomial c).eval ⁻¹' Metric.ball A_d r)
        (f_c (((1 - r / 2 : ℝ) : ℂ) * A_d))))
    (hξ_bij : BijOn ξ_r
      (connectedComponentIn ((criticalPolynomial c).eval ⁻¹' Metric.ball A_d r)
        (f_c (((1 - r / 2 : ℝ) : ℂ) * A_d))) rightHalfPlane)
    (hξ_asymp : Tendsto
      (fun z => ((((r : ℂ) * A_d) /
        ((criticalPolynomial c).eval z - (criticalPolynomial c).eval (f_c (((1 - r : ℝ) : ℂ) * A_d)))) - (1 / 2 : ℂ)) / ξ_r z)
      (𝓝[connectedComponentIn ((criticalPolynomial c).eval ⁻¹' Metric.ball A_d r)
        (f_c (((1 - r / 2 : ℝ) : ℂ) * A_d))] (f_c (((1 - r : ℝ) : ℂ) * A_d))) (𝓝 1)) :
    let P := criticalPolynomial c
    let δ := Real.exp (-S)
    let u := Real.exp (2 * S)
    let x := S + u
    let Y := f_c (((1 - Real.exp (-x) : ℝ) : ℂ) * A_d)
    let V := connectedComponentIn (P.eval ⁻¹' Metric.ball A_d δ) Y
    let U_r := connectedComponentIn (P.eval ⁻¹' Metric.ball A_d r) (f_c (((1 - r / 2 : ℝ) : ℂ) * A_d))
    let K₁ := (criticalCopies P).filter (fun z => z ∈ V)
    V ⊆ U_r ∧ 1 - 2 * δ ≤ (K₁.map (fun ck => 2 * (ξ_r ck).re)).sum := by
  intro P δ u x Y V U_r K₁
  have hP_norm : IsNormalized d P := normalized_criticalPolynomial hd2 c hc_ne
  have hA : ‖A_d‖ = 1 := hfc_sing.1
  have hA_ne : A_d ≠ 0 := fun h0 => by rw [h0, norm_zero] at hA; norm_num at hA
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hP'_ne : P.derivative ≠ 0 := fun h0 => by
    have := congrArg (fun q : ℂ[X] => q.eval 0) h0; simp [hP_norm.2.2] at this
  have hweak_crit : ∀ z : ℂ, P.derivative.eval z = 0 → ‖P.eval z‖ ≤ ‖z‖ / (d : ℝ) := fun z hz => by
    have hmem : z ∈ criticalCopies P := (Polynomial.mem_roots hP'_ne).mpr hz
    rw [criticalCopies_criticalPolynomial c hc_ne] at hmem
    obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp hmem
    exact hweak j
  have hδ_pos : 0 < δ := Real.exp_pos _
  have heS_ge : 1000 * S ≤ Real.exp S := by
    have h1 := Real.add_one_le_exp (S / 4)
    have h2 : (250 : ℝ) ^ 2 ≤ (S / 4 + 1) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith only [hS]) 2
    have h3 : (Real.exp (S / 4)) ^ 4 = Real.exp S := by rw [← Real.exp_nat_mul]; congr 1; ring
    have h4 : (S / 4 + 1) ^ 4 ≤ (Real.exp (S / 4)) ^ 4 := pow_le_pow_left₀ (by linarith only [hS]) h1 4
    have h5 : ((S / 4 + 1) ^ 2) * ((S / 4 + 1) ^ 2) = (S / 4 + 1) ^ 4 := by ring
    rw [← h3]; nlinarith only [h2, h4, h5, hS]
  have hδ_lt : δ < 1 / 1000 := by
    dsimp [δ]; rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith only [heS_ge, hS]
  have hr_pos : 0 < r := by linarith only [hr_lo, hδ_lt]
  set s₀ : ℝ := -Real.log r
  have hs₀_nn : 0 ≤ s₀ := by
    dsimp [s₀]; exact neg_nonneg.mpr (Real.log_nonpos hr_pos.le hr_hi)
  have hs₀_le : s₀ ≤ 4 * δ := by
    dsimp [s₀]
    rw [neg_le_iff_add_nonneg, ← Real.log_exp (4 * δ), ← Real.log_mul (Real.exp_pos _).ne' hr_pos.ne']
    refine Real.log_nonneg ?_
    have h1 : 1 + 4 * δ ≤ Real.exp (4 * δ) := by linarith [Real.add_one_le_exp (4 * δ)]
    have h2 : (1 + 4 * δ) * (1 - 2 * δ) ≤ Real.exp (4 * δ) * r :=
      mul_le_mul h1 hr_lo (by linarith only [hδ_lt]) (Real.exp_pos _).le
    nlinarith only [h2, hδ_pos, hδ_lt]
  have hexp_neg_s0 : Real.exp (-s₀) = r := by dsimp [s₀]; rw [neg_neg, Real.exp_log hr_pos]
  set L : ℝ := Real.exp (3 * S)
  set L' : ℝ := L - 1
  have hu_ge : 1000 ≤ u := by
    dsimp [u]
    have h1 : Real.exp S ≤ Real.exp (2 * S) := Real.exp_le_exp.mpr (by linarith only [hS])
    linarith only [heS_ge, hS, h1]
  have hL_eq : L = u * Real.exp S := by dsimp [L, u]; rw [← Real.exp_add]; congr 1; ring
  have hL_ge : 1000 ≤ L := by
    have : Real.exp (2 * S) ≤ Real.exp (3 * S) := Real.exp_le_exp.mpr (by linarith only [hS])
    dsimp [L]; dsimp [u] at hu_ge; linarith only [hu_ge, this]
  have hL'_pos : 0 < L' := by dsimp [L']; linarith only [hL_ge]
  let Ψ_r : ℂ → ℂ := fun s => Ψ (s + (s₀ : ℂ))
  have hBL'_re : ∀ s ∈ Metric.ball (L' : ℂ) L', 0 < s.re := fun s hs => by
    rw [mem_ball, dist_eq_norm] at hs
    have hsq : (s.re - L') ^ 2 + s.im ^ 2 < L' ^ 2 := by
      have := sq_lt_sq' (by linarith [norm_nonneg (s - (L' : ℂ)), hL'_pos]) hs
      rwa [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.ofReal_re, Complex.ofReal_im, sub_zero, ← sq, ← sq] at this
    nlinarith only [hsq, sq_nonneg s.im, hL'_pos]
  have hshift_BL : ∀ s ∈ Metric.ball (L' : ℂ) L', s + (s₀ : ℂ) ∈ Metric.ball (L : ℂ) L := fun s hs => by
    have hs_re := hBL'_re s hs
    rw [mem_ball, dist_eq_norm] at hs ⊢
    have hsq : (s.re - L') ^ 2 + s.im ^ 2 < L' ^ 2 := by
      have := sq_lt_sq' (by linarith [norm_nonneg (s - (L' : ℂ)), hL'_pos]) hs
      rwa [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.ofReal_re, Complex.ofReal_im, sub_zero, ← sq, ← sq] at this
    have hsq2 : ((s + (s₀ : ℂ)) - (L : ℂ)).re ^ 2 + ((s + (s₀ : ℂ)) - (L : ℂ)).im ^ 2 < L ^ 2 := by
      simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.ofReal_re, Complex.ofReal_im, add_zero, sub_zero]
      dsimp [L'] at hsq
      have hs0_lt1 : s₀ < 1 := by linarith only [hs₀_le, hδ_lt]
      nlinarith only [hsq, hs_re, hs₀_nn, hs0_lt1, hL_ge]
    have hnorm_sq : ‖(s + (s₀ : ℂ)) - (L : ℂ)‖ ^ 2 < L ^ 2 := by
      rwa [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq]
    nlinarith only [hnorm_sq, norm_nonneg ((s + (s₀ : ℂ)) - (L : ℂ)), hL_ge]
  have hshift_B0 : ∀ s ∈ Metric.ball (0 : ℂ) (1 / 4), s + (s₀ : ℂ) ∈ Metric.ball (0 : ℂ) (7 / 16) := fun s hs => by
    rw [mem_ball_zero_iff] at hs ⊢
    have hs0_n : ‖(s₀ : ℂ)‖ = s₀ := by rw [Complex.norm_real, Real.norm_of_nonneg hs₀_nn]
    calc ‖s + (s₀ : ℂ)‖ ≤ ‖s‖ + ‖(s₀ : ℂ)‖ := norm_add_le _ _
      _ < 7 / 16 := by rw [hs0_n]; linarith only [hs, hs₀_le, hδ_lt]
  let D' : Set ℂ := Metric.ball (L' : ℂ) L' ∪ Metric.ball (0 : ℂ) (1 / 4)
  have hshift_D : MapsTo (fun s : ℂ => s + (s₀ : ℂ)) D'
      (Metric.ball (L : ℂ) L ∪ Metric.ball (0 : ℂ) (7 / 16)) := fun s hs => by
    rcases hs with hs1 | hs2
    · exact Or.inl (hshift_BL s hs1)
    · exact Or.inr (hshift_B0 s hs2)
  have hΨr_diff : DifferentiableOn ℂ Ψ_r D' :=
    hΨ_diff.comp (differentiableOn_id.add (differentiableOn_const _)) hshift_D
  set b_r : ℂ := f_c (((1 - r : ℝ) : ℂ) * A_d)
  set p₀_r : ℂ := f_c (((1 - r / 2 : ℝ) : ℂ) * A_d)
  have hΨr_0 : Ψ_r 0 = b_r := by
    dsimp [Ψ_r]; rw [zero_add]
    rcases eq_or_lt_of_le hs₀_nn with hs0_eq | hs0_pos
    · rw [← hs0_eq, Complex.ofReal_zero, hΨ0]
      have hr1 : r = 1 := by rw [← hexp_neg_s0, ← hs0_eq, neg_zero, Real.exp_zero]
      dsimp [b_r]; rw [hr1, sub_self, Complex.ofReal_zero, zero_mul, hfc_inv.2.2.1]
    · rw [hΨ_real s₀ hs0_pos (by linarith only [hs₀_le, hδ_lt, hL_ge]), hexp_neg_s0]
  have hΨr_P : ∀ s ∈ D', P.eval (Ψ_r s) = A_d * (1 - (r : ℂ) * Complex.exp (-s)) := fun s hs => by
    dsimp [Ψ_r]
    rw [hΨ_P _ (hshift_D hs)]
    have hexp_s : Complex.exp (-(s + (s₀ : ℂ))) = (r : ℂ) * Complex.exp (-s) := by
      rw [neg_add, Complex.exp_add, mul_comm, ← Complex.ofReal_neg, ← Complex.ofReal_exp, hexp_neg_s0]
    rw [hexp_s]
  have ht_in_BL' : ∀ t : ℝ, 0 < t → t < 2 * L' → (t : ℂ) ∈ Metric.ball (L' : ℂ) L' := fun t ht0 ht2 => by
    rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith only [ht0, ht2]
  have hΨr_sub_Ur : ∀ s ∈ Metric.ball (L' : ℂ) L', Ψ_r s ∈ U_r := by
    have hconn : IsPreconnected (Ψ_r '' Metric.ball (L' : ℂ) L') :=
      (convex_ball (L' : ℂ) L').isPreconnected.image Ψ_r (hΨr_diff.continuousOn.mono Set.subset_union_left)
    have hsub : Ψ_r '' Metric.ball (L' : ℂ) L' ⊆ P.eval ⁻¹' Metric.ball A_d r := by
      rintro _ ⟨s, hs, rfl⟩
      rw [mem_preimage, mem_ball, dist_eq_norm, hΨr_P s (Or.inl hs)]
      have hsub_a : A_d * (1 - (r : ℂ) * Complex.exp (-s)) - A_d = -(A_d * ((r : ℂ) * Complex.exp (-s))) := by ring
      rw [hsub_a, norm_neg, norm_mul, hA, one_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
        Complex.norm_exp, Complex.neg_re]
      have : Real.exp (-s.re) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (hBL'_re s hs))
      nlinarith only [this, hr_pos]
    set t_star : ℝ := Real.log 2
    have ht_star_pos : 0 < t_star := Real.log_pos (by norm_num)
    have ht_star_lt1 : t_star < 1 := by linarith [Real.log_two_lt_d9]
    have ht_star_B : (t_star : ℂ) ∈ Metric.ball (L' : ℂ) L' :=
      ht_in_BL' t_star ht_star_pos (by dsimp [L']; linarith only [ht_star_lt1, hL_ge])
    have hΨr_tstar : Ψ_r (t_star : ℂ) = p₀_r := by
      dsimp [Ψ_r]
      rw [← Complex.ofReal_add, hΨ_real (t_star + s₀) (by linarith only [ht_star_pos, hs₀_nn])
        (by linarith only [ht_star_lt1, hs₀_le, hδ_lt, hL_ge])]
      have hexp_t : Real.exp (-(t_star + s₀)) = r / 2 := by
        rw [neg_add, Real.exp_add, hexp_neg_s0, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
        ring
      dsimp [p₀_r]; rw [hexp_t]
    have hcc := hconn.subset_connectedComponentIn ⟨(t_star : ℂ), ht_star_B, hΨr_tstar⟩ hsub
    exact fun s hs => hcc ⟨s, hs, rfl⟩
  set x_r : ℝ := x - s₀
  have hS_le_u : 3 * S ≤ u := by
    have : Real.exp S ≤ u := by dsimp [u]; exact Real.exp_le_exp.mpr (by linarith only [hS])
    linarith only [heS_ge, hS, this]
  have hx_lt_L' : x < L' := by
    dsimp [x, L']
    have h1 : S + u ≤ 2 * u := by linarith only [hS_le_u, hS]
    have h2 : 2 * u + 1 < L := by rw [hL_eq]; nlinarith only [heS_ge, hS, hu_ge]
    linarith only [h1, h2]
  have hxr_pos : 0 < x_r := by dsimp [x_r, x]; linarith only [hS, hu_ge, hs₀_le, hδ_lt]
  have hxr_lt_2L' : x_r < 2 * L' := by dsimp [x_r]; linarith only [hx_lt_L', hs₀_nn, hL'_pos]
  have hxr_BL' : (x_r : ℂ) ∈ Metric.ball (L' : ℂ) L' := ht_in_BL' x_r hxr_pos hxr_lt_2L'
  have hΨr_xr : Ψ_r (x_r : ℂ) = Y := by
    dsimp [Ψ_r, x_r]
    have hadd : ((x - s₀ : ℝ) : ℂ) + (s₀ : ℂ) = (x : ℂ) := by push_cast; ring
    rw [hadd, hΨ_real x (by dsimp [x]; linarith only [hS, hu_ge]) (by dsimp [L'] at hx_lt_L'; linarith only [hx_lt_L', hL_ge])]
  have hY_in_Ur : Y ∈ U_r := hΨr_xr ▸ hΨr_sub_Ur (x_r : ℂ) hxr_BL'
  have hV_sub_Ur : V ⊆ U_r := by
    have hPY_in_V : P.eval Y ∈ Metric.ball A_d δ := by
      have hw₀_B : ((1 - Real.exp (-x) : ℝ) : ℂ) * A_d ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, hA, mul_one,
          Real.norm_of_nonneg (by linarith [Real.exp_lt_one_iff.mpr (show -x < 0 by dsimp [x]; linarith only [hS, hu_ge])])]
        linarith [Real.exp_pos (-x)]
      rw [mem_ball, dist_eq_norm, hfc_inv.2.2.2.1 _ hw₀_B]
      have hsub : ((1 - Real.exp (-x) : ℝ) : ℂ) * A_d - A_d = -(((Real.exp (-x) : ℝ) : ℂ) * A_d) := by push_cast; ring
      rw [hsub, norm_neg, norm_mul, hA, mul_one, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      dsimp [δ, x]; exact Real.exp_lt_exp.mpr (by linarith only [hu_ge])
    have hY_in_V : Y ∈ V := mem_connectedComponentIn hPY_in_V
    have hδ_le_r : δ ≤ r := by linarith only [hr_lo, hδ_lt]
    have hV_pre : V ⊆ P.eval ⁻¹' Metric.ball A_d r :=
      (connectedComponentIn_subset _ _).trans (Set.preimage_mono (Metric.ball_subset_ball hδ_le_r))
    have hUr_eq : connectedComponentIn (P.eval ⁻¹' Metric.ball A_d r) Y = U_r :=
      (connectedComponentIn_eq hY_in_Ur).symm
    rw [← hUr_eq]
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn hY_in_V hV_pre
  refine ⟨hV_sub_Ur, ?_⟩
  have hd_35000 : Real.exp (35000 * (S + u)) ≤ (d : ℝ) := by
    refine (Real.exp_le_exp.mpr ?_).trans hd_big
    have h1 : S + u ≤ L := by dsimp [L'] at hx_lt_L'; dsimp [x] at hx_lt_L'; linarith only [hx_lt_L']
    dsimp [L] at h1 ⊢
    nlinarith only [h1, hL_ge]
  let u_green : ℂ → ℝ := fun z =>
    (K₁.map (fun ck => -Real.log ‖(ξ_r z - ξ_r ck) / (ξ_r z + star (ξ_r ck))‖)).sum
  have huY_lower : u - Real.log (8 * u) ≤ u_green Y :=
    blaschke_green_lower_at_Y hd2 hP_norm hweak_crit hcount hfc_inv hfc_sing
      (by linarith only [hS]) (by linarith only [hu_ge]) hd_35000 hV_sub_Ur hξ_diff hξ_bij
  have hΨr_avoids_K : ∀ s ∈ Metric.ball (L' : ℂ) L', ∀ ck ∈ K₁, Ψ_r s ≠ ck := by
    intro s hs ck hck heq
    have hck_crit : ck ∈ criticalCopies P := (Multiset.mem_filter.mp hck).1
    have hck_V : ck ∈ V := (Multiset.mem_filter.mp hck).2
    rw [criticalCopies_criticalPolynomial c hc_ne] at hck_crit
    obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp hck_crit
    have hball : ‖P.eval (c j) - A_d‖ < δ := by
      simpa [mem_ball, dist_eq_norm] using connectedComponentIn_subset _ _ hck_V
    have htri := norm_sub_norm_le A_d (P.eval (c j))
    rw [norm_sub_rev, hA] at htri
    have hP_lo : 1 / 2 < ‖P.eval (c j)‖ := by linarith only [htri, hball, hδ_lt]
    have hc_lo : (d : ℝ) / 2 < ‖c j‖ := by
      have := (lt_div_iff₀ hd_pos).mp (lt_of_lt_of_le hP_lo (hweak j))
      linarith only [this]
    have hΨ_lt : ‖Ψ_r s‖ < (d : ℝ) / 2 := hΨ_norm (s + (s₀ : ℂ)) (hshift_BL s hs)
    rw [heq] at hΨ_lt; linarith only [hΨ_lt, hc_lo]
  have hP_br : P.eval b_r = ((1 - r : ℝ) : ℂ) * A_d := by
    refine hfc_inv.2.2.2.1 _ ?_
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith only [hr_hi]), hA, mul_one]
    linarith only [hr_pos]
  set h'0 : ℝ := (K₁.map (fun ck => 2 * (ξ_r ck).re)).sum
  have hharnack : (1 - x_r / (2 * L')) * (u_green Y / x_r) ≤ h'0 := by
    by_cases hK0 : K₁ = 0
    · simp [u_green, h'0, hK0]
    · obtain ⟨lK, hlK⟩ := Quotient.exists_rep K₁
      have hlK_mem : ∀ ck ∈ lK, ck ∈ K₁ := fun ck h => hlK ▸ Multiset.mem_coe.mpr h
      have hex_log : ∀ ck ∈ K₁, ∃ Hc : ℂ → ℂ,
          DifferentiableOn ℂ Hc (Metric.ball (L' : ℂ) L') ∧
          ∀ s ∈ Metric.ball (L' : ℂ) L',
            (Hc s).re = -Real.log ‖(ξ_r (Ψ_r s) - ξ_r ck) / (ξ_r (Ψ_r s) + star (ξ_r ck))‖ := by
        intro ck hck
        have hckU : ck ∈ U_r := hV_sub_Ur (Multiset.mem_filter.mp hck).2
        have hck_re : 0 < (ξ_r ck).re := hξ_bij.mapsTo hckU
        let q : ℂ → ℂ := fun s => (ξ_r (Ψ_r s) - ξ_r ck) / (ξ_r (Ψ_r s) + star (ξ_r ck))
        have hq_diff : DifferentiableOn ℂ q (Metric.ball (L' : ℂ) L') := fun s hs => by
          have hsU : Ψ_r s ∈ U_r := hΨr_sub_Ur s hs
          have hξΨ_d : DifferentiableAt ℂ (fun w => ξ_r (Ψ_r w)) s :=
            (hξ_diff.differentiableAt (hUr_open.mem_nhds hsU)).comp s
              (hΨr_diff.differentiableAt ((isOpen_ball.union isOpen_ball).mem_nhds (Or.inl hs)))
          have hden : ξ_r (Ψ_r s) + star (ξ_r ck) ≠ 0 := fun h0 => by
            have hre := congrArg Complex.re h0; simp only [Complex.add_re, Complex.star_def, Complex.conj_re, Complex.zero_re] at hre
            have h1 : 0 < (ξ_r (Ψ_r s)).re := hξ_bij.mapsTo hsU
            linarith only [hre, h1, hck_re]
          exact ((hξΨ_d.sub (differentiableAt_const _)).div (hξΨ_d.add (differentiableAt_const _)) hden).differentiableWithinAt
        have hq_nz : ∀ s ∈ Metric.ball (L' : ℂ) L', q s ≠ 0 := fun s hs => by
          have hsU : Ψ_r s ∈ U_r := hΨr_sub_Ur s hs
          have hnum : ξ_r (Ψ_r s) - ξ_r ck ≠ 0 := sub_ne_zero.mpr fun h0 =>
            hΨr_avoids_K s hs ck hck (hξ_bij.injOn hsU hckU h0)
          have hden : ξ_r (Ψ_r s) + star (ξ_r ck) ≠ 0 := fun h0 => by
            have hre := congrArg Complex.re h0; simp only [Complex.add_re, Complex.star_def, Complex.conj_re, Complex.zero_re] at hre
            have h1 : 0 < (ξ_r (Ψ_r s)).re := hξ_bij.mapsTo hsU
            linarith only [hre, h1, hck_re]
          exact div_ne_zero hnum hden
        obtain ⟨Lc, hLc_diff, _, hLc_exp⟩ :=
          exists_holomorphic_log_on_ball hL'_pos (mem_ball_self hL'_pos) hq_diff hq_nz
            (Complex.exp_log (hq_nz (L' : ℂ) (mem_ball_self hL'_pos)))
        refine ⟨fun s => -Lc s, hLc_diff.neg, fun s hs => ?_⟩
        rw [Complex.neg_re]
        have h1 : Real.exp (Lc s).re = ‖q s‖ := by rw [← Complex.norm_exp, hLc_exp s hs]
        rw [← Real.log_exp (Lc s).re, h1]
      let L_of : ℂ → ℂ → ℂ := fun ck s => if h : ck ∈ K₁ then (hex_log ck h).choose s else 0
      let H_ext : ℂ → ℂ := fun s => if 0 < s.re then (lK.map (fun ck => L_of ck s)).sum else 0
      have hH_diff : DifferentiableOn ℂ H_ext (Metric.ball (L' : ℂ) L') := by
        have hsum_d : ∀ (l : List ℂ), (∀ ck ∈ l, ck ∈ K₁) →
            DifferentiableOn ℂ (fun s => (l.map (fun ck => L_of ck s)).sum) (Metric.ball (L' : ℂ) L') := by
          intro l hl
          induction l with
          | nil => simpa using differentiableOn_const (0 : ℂ)
          | cons ck cs ih =>
            have hck : ck ∈ K₁ := hl ck List.mem_cons_self
            have h1 : DifferentiableOn ℂ (L_of ck) (Metric.ball (L' : ℂ) L') := by
              dsimp [L_of]; simp only [dif_pos hck]; exact (hex_log ck hck).choose_spec.1
            change DifferentiableOn ℂ (fun s => L_of ck s + (cs.map (fun ck => L_of ck s)).sum) (Metric.ball (L' : ℂ) L')
            exact h1.add (ih (fun c' hc' => hl c' (List.mem_cons_of_mem ck hc')))
        exact (hsum_d lK hlK_mem).congr (fun s hs => if_pos (hBL'_re s hs))
      have hH_re : ∀ s ∈ Metric.ball (L' : ℂ) L', (H_ext s).re = u_green (Ψ_r s) := fun s hs => by
        dsimp [H_ext]; rw [if_pos (hBL'_re s hs)]
        have hsum_re : ∀ (l : List ℂ), (∀ ck ∈ l, ck ∈ K₁) →
            ((l.map (fun ck => L_of ck s)).sum).re =
              (l.map (fun ck => -Real.log ‖(ξ_r (Ψ_r s) - ξ_r ck) / (ξ_r (Ψ_r s) + star (ξ_r ck))‖)).sum := by
          intro l hl
          induction l with
          | nil => simp
          | cons ck cs ih =>
            have hck := hl ck List.mem_cons_self
            simp only [List.map_cons, List.sum_cons, Complex.add_re, ih (fun c' hc' => hl c' (List.mem_cons_of_mem ck hc'))]
            congr 1; dsimp [L_of]; rw [dif_pos hck]; exact (hex_log ck hck).choose_spec.2 s hs
        rw [hsum_re lK hlK_mem]; dsimp [u_green]; rw [← hlK]; rfl
      have hH_pos : ∀ s ∈ Metric.ball (L' : ℂ) L', 0 < (H_ext s).re := fun s hs => by
        rw [hH_re s hs]
        have hterm : ∀ ck ∈ K₁, 0 < -Real.log ‖(ξ_r (Ψ_r s) - ξ_r ck) / (ξ_r (Ψ_r s) + star (ξ_r ck))‖ := fun ck hck => by
          have hckU : ck ∈ U_r := hV_sub_Ur (Multiset.mem_filter.mp hck).2
          have ha_re : 0 < (ξ_r (Ψ_r s)).re := hξ_bij.mapsTo (hΨr_sub_Ur s hs)
          have hb_re : 0 < (ξ_r ck).re := hξ_bij.mapsTo hckU
          have hden : ξ_r (Ψ_r s) + star (ξ_r ck) ≠ 0 := fun h0 => by
            have := congrArg Complex.re h0; simp only [Complex.add_re, Complex.star_def, Complex.conj_re, Complex.zero_re] at this; linarith
          have hnum : ξ_r (Ψ_r s) - ξ_r ck ≠ 0 := sub_ne_zero.mpr fun h0 =>
            hΨr_avoids_K s hs ck hck (hξ_bij.injOn (hΨr_sub_Ur s hs) hckU h0)
          have hlt1 : ‖(ξ_r (Ψ_r s) - ξ_r ck) / (ξ_r (Ψ_r s) + star (ξ_r ck))‖ < 1 := by
            rw [norm_div, div_lt_one (norm_pos_iff.mpr hden)]
            have hsq : ‖ξ_r (Ψ_r s) + star (ξ_r ck)‖ ^ 2 - ‖ξ_r (Ψ_r s) - ξ_r ck‖ ^ 2 = 4 * (ξ_r (Ψ_r s)).re * (ξ_r ck).re := by
              simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
                Complex.sub_re, Complex.sub_im, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
            nlinarith only [hsq, ha_re, hb_re, norm_nonneg (ξ_r (Ψ_r s) + star (ξ_r ck)), norm_nonneg (ξ_r (Ψ_r s) - ξ_r ck)]
          exact neg_pos.mpr (Real.log_neg (norm_pos_iff.mpr (div_ne_zero hnum hden)) hlt1)
        obtain ⟨c₀, hc₀⟩ := Multiset.exists_mem_of_ne_zero hK0
        obtain ⟨M', hM'⟩ := Multiset.exists_cons_of_mem hc₀
        dsimp [u_green]; rw [hM', Multiset.map_cons, Multiset.sum_cons]
        have h1 := hterm c₀ hc₀
        have h2 : 0 ≤ (M'.map (fun ck => -Real.log ‖(ξ_r (Ψ_r s) - ξ_r ck) / (ξ_r (Ψ_r s) + star (ξ_r ck))‖)).sum :=
          Multiset.sum_nonneg fun y hy => by
            rcases Multiset.mem_map.mp hy with ⟨ck, hckM, rfl⟩
            exact (hterm ck (by rw [hM']; exact Multiset.mem_cons_of_mem hckM)).le
        exact add_pos_of_pos_of_nonneg h1 h2
      let H_sym : ℂ → ℂ := fun s => if 0 < s.re then H_ext s else -H_ext (-s)
      have hHsym_eq : ∀ s ∈ Metric.ball (L' : ℂ) L', H_sym s = H_ext s := fun s hs => if_pos (hBL'_re s hs)
      have hHsym_diff : DifferentiableOn ℂ H_sym (Metric.ball (L' : ℂ) L') := hH_diff.congr hHsym_eq
      have hHsym_pos : ∀ s ∈ Metric.ball (L' : ℂ) L', 0 < (H_sym s).re := fun s hs => by
        rw [hHsym_eq s hs]; exact hH_pos s hs
      have hHsym0 : (H_sym 0).re = 0 := by simp [H_sym, H_ext]
      have hW_asymp : Tendsto (fun t : ℝ => (t : ℂ) * ξ_r (Ψ_r (t : ℂ))) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
        have hΨ_t0 : Tendsto (fun t : ℝ => Ψ_r (t : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝[U_r] b_r) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨?_, ?_⟩
          · have hΨ0_c : ContinuousAt Ψ_r ((0 : ℝ) : ℂ) := by
              rw [Complex.ofReal_zero]
              exact hΨr_diff.continuousOn.continuousAt ((isOpen_ball.union isOpen_ball).mem_nhds (Or.inr (mem_ball_self (by norm_num))))
            have hc_t : ContinuousAt (fun t : ℝ => Ψ_r (t : ℂ)) (0 : ℝ) :=
              hΨ0_c.comp Complex.continuous_ofReal.continuousAt
            simpa [hΨr_0] using hc_t.tendsto.mono_left nhdsWithin_le_nhds
          · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 2 * L' by positivity)] with t ht
            exact hΨr_sub_Ur (t : ℂ) (ht_in_BL' t ht.1 ht.2)
        have hcomp := hξ_asymp.comp hΨ_t0
        have hr_cne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
        have ht_num : Tendsto
            (fun t : ℝ => (t : ℂ) * ((((r : ℂ) * A_d) / (P.eval (Ψ_r (t : ℂ)) - P.eval b_r)) - (1 / 2 : ℂ)))
            (𝓝[>] (0 : ℝ)) (𝓝 1) := by
          have hexp_d : HasDerivAt (fun t : ℝ => (1 : ℂ) - Complex.exp (-(t : ℂ))) 1 (0 : ℝ) := by
            have h1 : HasDerivAt (fun t : ℝ => -(t : ℂ)) (-1) (0 : ℝ) :=
              (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).neg
            have h2 := h1.cexp
            have h3 := (hasDerivAt_const (0 : ℝ) (1 : ℂ)).fun_sub h2
            convert h3 using 1; simp
          have hslope := (hasDerivAt_iff_tendsto_slope_zero.mp hexp_d).mono_left
            (nhdsWithin_mono 0 (show Set.Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ from fun t ht => ne_of_gt ht))
          have hinv := hslope.inv₀ (by norm_num : (1 : ℂ) ≠ 0)
          simp only [inv_one] at hinv
          have hhalf : Tendsto (fun t : ℝ => (t : ℂ) * (1 / 2 : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
            have hc_h : Continuous (fun t : ℝ => (t : ℂ) * (1 / 2 : ℂ)) :=
              Complex.continuous_ofReal.mul continuous_const
            simpa using (hc_h.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
          have hdiff_lim := hinv.sub hhalf
          rw [sub_zero] at hdiff_lim
          refine hdiff_lim.congr' ?_
          filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 2 * L' by positivity)] with t ht
          have htB := ht_in_BL' t ht.1 ht.2
          rw [hΨr_P (t : ℂ) (Or.inl htB), hP_br, mul_sub]
          have h1me_ne : (1 : ℂ) - Complex.exp (-(t : ℂ)) ≠ 0 := by
            intro h0
            have h1 := congrArg norm (sub_eq_zero.mp h0)
            rw [norm_one, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re] at h1
            linarith only [h1, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht.1)]
          have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1.ne'
          simp only [zero_add, Complex.ofReal_zero, neg_zero, Complex.exp_zero, sub_self, sub_zero,
            Complex.real_smul, Complex.ofReal_inv, mul_inv, inv_inv]
          push_cast
          have hden_eq : A_d * (1 - (r : ℂ) * Complex.exp (-(t : ℂ))) - (1 - (r : ℂ)) * A_d =
              ((r : ℂ) * A_d) * (1 - Complex.exp (-(t : ℂ))) := by ring
          rw [hden_eq]
          field_simp [hA_ne, hr_cne, h1me_ne, ht_ne]
        have hdiv := ht_num.div hcomp (by norm_num : (1 : ℂ) ≠ 0)
        rw [div_one] at hdiv
        refine hdiv.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 2 * L' by positivity),
          hcomp.eventually (Metric.ball_mem_nhds (1 : ℂ) zero_lt_one)] with t ht hball
        have htB := ht_in_BL' t ht.1 ht.2
        have hnum_ne : (((r : ℂ) * A_d) / (P.eval (Ψ_r (t : ℂ)) - P.eval b_r)) - (1 / 2 : ℂ) ≠ 0 := fun h0 => by
          simp only [Function.comp_apply] at hball
          rw [h0, zero_div, dist_eq_norm, zero_sub, norm_neg, norm_one] at hball
          exact lt_irrefl 1 hball
        change ((t : ℂ) * ((((r : ℂ) * A_d) / (P.eval (Ψ_r (t : ℂ)) - P.eval b_r)) - (1 / 2 : ℂ))) /
          (((((r : ℂ) * A_d) / (P.eval (Ψ_r (t : ℂ)) - P.eval b_r)) - (1 / 2 : ℂ)) / ξ_r (Ψ_r (t : ℂ))) =
          (t : ℂ) * ξ_r (Ψ_r (t : ℂ))
        rw [div_div_eq_mul_div, mul_assoc,
          mul_comm ((((r : ℂ) * A_d) / (P.eval (Ψ_r (t : ℂ)) - P.eval b_r)) - (1 / 2 : ℂ)),
          ← mul_assoc, mul_div_cancel_right₀ _ hnum_ne]
      have hW_rhp : ∀ᶠ (t : ℝ) in 𝓝[>] (0 : ℝ), 0 < (ξ_r (Ψ_r (t : ℂ))).re := by
        filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 2 * L' by positivity)] with t ht
        exact hξ_bij.mapsTo (hΨr_sub_Ur (t : ℂ) (ht_in_BL' t ht.1 ht.2))
      have hright_lim : Tendsto (fun t : ℝ => (H_ext (t : ℂ)).re / t) (𝓝[>] (0 : ℝ)) (𝓝 h'0) := by
        have hsum_lim : ∀ (l : List ℂ), (∀ ck ∈ l, ck ∈ K₁) →
            Tendsto (fun t : ℝ =>
              ((l.map (fun ck => -Real.log ‖(ξ_r (Ψ_r (t : ℂ)) - ξ_r ck) / (ξ_r (Ψ_r (t : ℂ)) + star (ξ_r ck))‖)).sum) / t)
              (𝓝[>] (0 : ℝ)) (𝓝 ((l.map (fun ck => 2 * (ξ_r ck).re)).sum)) := by
          intro l hl
          induction l with
          | nil => simp
          | cons ck cs ih =>
            have hck := hl ck List.mem_cons_self
            have hck_re : 0 < (ξ_r ck).re := hξ_bij.mapsTo (hV_sub_Ur (Multiset.mem_filter.mp hck).2)
            have h1 := tendsto_rhp_green_div_t hck_re hW_rhp hW_asymp
            have h2 := ih (fun c' hc' => hl c' (List.mem_cons_of_mem ck hc'))
            simpa only [List.map_cons, List.sum_cons, add_div] using h1.add h2
        have hlim := hsum_lim lK hlK_mem
        have hh'0_eq : (lK.map (fun ck => 2 * (ξ_r ck).re)).sum = h'0 := by dsimp [h'0]; rw [← hlK]; rfl
        rw [hh'0_eq] at hlim
        refine hlim.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 2 * L' by positivity)] with t ht
        rw [hH_re (t : ℂ) (ht_in_BL' t ht.1 ht.2)]; dsimp [u_green]; rw [← hlK]; rfl
      have hHsym_deriv0 : HasDerivAt (fun t : ℝ => (H_sym (t : ℂ)).re) h'0 0 := by
        rw [hasDerivAt_iff_tendsto_slope_zero]
        have hleft_lim : Tendsto (fun t : ℝ => t⁻¹ • ((H_sym (t : ℂ)).re - (H_sym 0).re)) (𝓝[<] (0 : ℝ)) (𝓝 h'0) := by
          have hneg : Tendsto (fun t : ℝ => -t) (𝓝[<] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
            rw [tendsto_nhdsWithin_iff]
            refine ⟨by simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds, ?_⟩
            filter_upwards [self_mem_nhdsWithin] with t ht
            exact neg_pos.mpr (Set.mem_Iio.mp ht)
          refine (hright_lim.comp hneg).congr' ?_
          filter_upwards [self_mem_nhdsWithin] with t ht
          have ht0 : t < 0 := Set.mem_Iio.mp ht
          rw [hHsym0, sub_zero, smul_eq_mul]
          dsimp [Function.comp_def, H_sym]
          rw [if_neg (by linarith only [ht0]), Complex.neg_re,
            show -((t : ℂ)) = ((-t : ℝ) : ℂ) by push_cast; ring]
          field_simp [ht0.ne]
        have hright_slope : Tendsto (fun t : ℝ => t⁻¹ • ((H_sym (t : ℂ)).re - (H_sym 0).re)) (𝓝[>] (0 : ℝ)) (𝓝 h'0) := by
          refine hright_lim.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with t ht
          have ht0 : 0 < t := Set.mem_Ioi.mp ht
          rw [hHsym0, sub_zero, smul_eq_mul, div_eq_inv_mul]
          dsimp [H_sym]; rw [if_pos ht0]
        have hnhds : 𝓝[≠] (0 : ℝ) = 𝓝[<] (0 : ℝ) ⊔ 𝓝[>] (0 : ℝ) := by
          rw [← nhdsWithin_union, Set.Iio_union_Ioi]
        rw [hnhds, tendsto_sup]
        exact ⟨by simpa only [zero_add, Complex.ofReal_zero] using hleft_lim,
               by simpa only [zero_add, Complex.ofReal_zero] using hright_slope⟩
      have hres := harnack_tangent_disc_origin hL'_pos hxr_pos hxr_lt_2L' hHsym_diff hHsym_pos hHsym0 hHsym_deriv0
      rwa [hHsym_eq (x_r : ℂ) hxr_BL', hH_re (x_r : ℂ) hxr_BL', hΨr_xr] at hres
  have hδu : δ * u = Real.exp S := by dsimp [δ, u]; rw [← Real.exp_add]; congr 1; ring
  have hδL : δ * L = u := by dsimp [δ, L, u]; rw [← Real.exp_add]; congr 1; ring
  have hlog8u : Real.log (8 * u) ≤ 2 * S + 3 := by
    dsimp [u]
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
    have h8 : Real.log 8 ≤ 3 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have h1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h2 : (2.7 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) h1 3
      rw [← Real.exp_nat_mul] at h2; norm_num at h2; linarith only [h2]
    linarith only [h8]
  have hfac2 : 1 - δ / 2 ≤ (u - Real.log (8 * u)) / x_r := by
    rw [le_div_iff₀ hxr_pos]
    have h1 : x_r ≤ S + u := by dsimp [x_r, x]; linarith only [hs₀_nn]
    have h2 : (1 - δ / 2) * x_r ≤ (1 - δ / 2) * (S + u) :=
      mul_le_mul_of_nonneg_left h1 (by linarith only [hδ_lt])
    have h3 : (1 - δ / 2) * (S + u) = S + u - (δ / 2) * S - (1 / 2) * (δ * u) := by ring
    rw [h3, hδu] at h2
    have h4 : 0 ≤ (δ / 2) * S := mul_nonneg (by positivity) (by linarith only [hS])
    linarith only [h2, h4, heS_ge, hS, hlog8u]
  have hfac1 : 1 - δ ≤ 1 - x_r / (2 * L') := by
    have h1 : x_r ≤ (4 / 3 : ℝ) * u := by dsimp [x_r, x]; linarith only [hS_le_u, hs₀_nn]
    have h2 : (4 / 3 : ℝ) * L ≤ 2 * L' := by dsimp [L']; linarith only [hL_ge]
    have h3 : x_r ≤ δ * (2 * L') := by
      calc x_r ≤ (4 / 3 : ℝ) * u := h1
        _ = (4 / 3 : ℝ) * (δ * L) := by rw [hδL]
        _ = δ * ((4 / 3 : ℝ) * L) := by ring
        _ ≤ δ * (2 * L') := mul_le_mul_of_nonneg_left h2 hδ_pos.le
    have h4 : x_r / (2 * L') ≤ δ := (div_le_iff₀ (by positivity)).mpr (by linarith only [h3])
    linarith only [h4]
  have hprod : 1 - 2 * δ ≤ (1 - x_r / (2 * L')) * (u_green Y / x_r) := by
    have h1 : (1 - δ) * (1 - δ / 2) ≤ (1 - x_r / (2 * L')) * ((u - Real.log (8 * u)) / x_r) :=
      mul_le_mul hfac1 hfac2 (by linarith only [hδ_lt]) (by linarith only [hfac1, hδ_lt])
    have h2 : (1 - x_r / (2 * L')) * ((u - Real.log (8 * u)) / x_r) ≤ (1 - x_r / (2 * L')) * (u_green Y / x_r) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right huY_lower hxr_pos.le) (by linarith only [hfac1, hδ_lt])
    have h3 : 1 - 2 * δ ≤ (1 - δ) * (1 - δ / 2) := by nlinarith only [hδ_pos]
    exact h3.trans (h1.trans h2)
  exact hprod.trans hharnack

set_option maxHeartbeats 2400000 in
theorem step5a_koebe_tract_and_green_slope_core
    {d : ℕ} (hd2 : 2 ≤ d) {c : Fin (d - 1) → ℂ} (hc_ne : ∀ j, c j ≠ 0)
    (hweak : ∀ j, ‖(criticalPolynomial c).eval (c j)‖ ≤ ‖c j‖ / (d : ℝ))
    (hcount : ∀ s : ℝ, 0 < s →
      (((criticalCopies (criticalPolynomial c)).filter (fun z => ‖z‖ ≤ s)).card : ℝ) ≤ 14 * Real.sqrt ((d : ℝ) * s))
    {f_c : ℂ → ℂ} {A_d c₁ : ℂ}
    (hfc_inv : IsFirstInverseBranch (criticalPolynomial c) f_c 1)
    (hfc_sing : IsFirstSingularTarget (criticalPolynomial c) f_c 1 A_d c₁)
    {S : ℝ} (hS : 1000 ≤ S)
    (hd_big : Real.exp ((10 : ℝ) ^ 8 * (Real.exp (3 * S)) ^ 2) ≤ (d : ℝ)) :
    let P := criticalPolynomial c
    let δ := Real.exp (-S)
    let x := S + Real.exp (2 * S)
    let Y := f_c (((1 - Real.exp (-x) : ℝ) : ℂ) * A_d)
    let V := connectedComponentIn (P.eval ⁻¹' Metric.ball A_d δ) Y
    let K_idx : Finset (Fin (d - 1)) := Finset.univ.filter (fun j => c j ∈ V)
    let K₁ : Multiset ℂ := (criticalCopies P).filter (fun z => z ∈ V)
    K₁ = K_idx.val.map c ∧
    (∀ j ∈ K_idx, ‖P.eval (c j) - A_d‖ < δ ∧ (1 - δ) * (d : ℝ) < ‖c j‖) ∧
    (1 - 4 * δ) * (d : ℝ) ≤ (K_idx.card : ℝ) ∧
    ∃ r_d ∈ Set.Ioo (1 - 2 * δ) (1 - δ),
      (∀ z : ℂ, P.derivative.eval z = 0 → ‖P.eval z - A_d‖ ≠ r_d) ∧
      let b_d := f_c (((1 - r_d : ℝ) : ℂ) * A_d)
      let p₀_d := f_c (((1 - r_d / 2 : ℝ) : ℂ) * A_d)
      let U_d := connectedComponentIn (P.eval ⁻¹' Metric.ball A_d r_d) p₀_d
      ‖b_d‖ ≤ 4 * δ ∧
      1 - 16 * δ ≤ ‖P.derivative.eval b_d‖ ∧
      ‖P.derivative.eval b_d‖ ≤ 1 + 16 * δ ∧
      P.eval b_d = ((1 - r_d : ℝ) : ℂ) * A_d ∧
      P.eval p₀_d ∈ Metric.ball A_d r_d ∧
      b_d ∈ frontier U_d ∧
      HasNoHoles U_d ∧
      V ⊆ U_d ∧
      ∃ ξ_d : ℂ → ℂ,
        DifferentiableOn ℂ ξ_d U_d ∧
        BijOn ξ_d U_d rightHalfPlane ∧
        Tendsto (fun z => ((((r_d : ℂ) * A_d) / (P.eval z - P.eval b_d)) - (1 / 2 : ℂ)) / ξ_d z)
          (𝓝[U_d] b_d) (𝓝 1) ∧
        1 - 2 * δ ≤ (K₁.map (fun ck => 2 * (ξ_d ck).re)).sum := by
  intro P δ x Y V K_idx K₁
  have hP_norm : IsNormalized d P := normalized_criticalPolynomial hd2 c hc_ne
  have hA : ‖A_d‖ = 1 := hfc_sing.1
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hP'_ne : P.derivative ≠ 0 := fun h0 => by
    have := congrArg (fun q : ℂ[X] => q.eval 0) h0; simp [hP_norm.2.2] at this
  have hweak_crit : ∀ z : ℂ, P.derivative.eval z = 0 → ‖P.eval z‖ ≤ ‖z‖ / (d : ℝ) := fun z hz => by
    have hmem : z ∈ criticalCopies P := (Polynomial.mem_roots hP'_ne).mpr hz
    rw [criticalCopies_criticalPolynomial c hc_ne] at hmem
    obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp hmem
    exact hweak j
  have hδ_pos : 0 < δ := Real.exp_pos _
  have heS_ge : 1000 * S ≤ Real.exp S := by
    have h1 := Real.add_one_le_exp (S / 4)
    have h2 : (250 : ℝ) ^ 2 ≤ (S / 4 + 1) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith only [hS]) 2
    have h3 : (Real.exp (S / 4)) ^ 4 = Real.exp S := by rw [← Real.exp_nat_mul]; congr 1; ring
    have h4 : (S / 4 + 1) ^ 4 ≤ (Real.exp (S / 4)) ^ 4 := pow_le_pow_left₀ (by linarith only [hS]) h1 4
    have h5 : ((S / 4 + 1) ^ 2) * ((S / 4 + 1) ^ 2) = (S / 4 + 1) ^ 4 := by ring
    rw [← h3]; nlinarith only [h2, h4, h5, hS]
  have hδ_lt : δ < 1 / 1000 := by
    dsimp [δ]; rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith only [heS_ge, hS]
  have hL_ge : 100 ≤ Real.exp (3 * S) := by
    have : Real.exp S ≤ Real.exp (3 * S) := Real.exp_le_exp.mpr (by linarith only [hS])
    linarith only [heS_ge, hS, this]
  obtain ⟨Ψ, hΨ0, hΨ_diff, hΨ_P, hΨ_real, hΨ_norm⟩ :=
    exists_koebe_tract_on_tangent_disc hP_norm hweak_crit hcount hfc_inv hfc_sing hL_ge hd_big
  have hK₁_eq : K₁ = K_idx.val.map c := by
    dsimp [K₁, K_idx]
    rw [criticalCopies_criticalPolynomial c hc_ne, Multiset.filter_map]
    rfl
  have hK_props : ∀ j ∈ K_idx, ‖P.eval (c j) - A_d‖ < δ ∧ (1 - δ) * (d : ℝ) < ‖c j‖ := fun j hj => by
    have hjV : c j ∈ V := (Finset.mem_filter.mp hj).2
    have hball : ‖P.eval (c j) - A_d‖ < δ := by
      simpa [mem_ball, dist_eq_norm] using connectedComponentIn_subset _ _ hjV
    have htri := norm_sub_norm_le A_d (P.eval (c j))
    rw [norm_sub_rev, hA] at htri
    have h1 : 1 - δ < ‖P.eval (c j)‖ := by linarith only [htri, hball]
    exact ⟨hball, (lt_div_iff₀ hd_pos).mp (lt_of_lt_of_le h1 (hweak j))⟩
  have hK_card : (1 - 4 * δ) * (d : ℝ) ≤ (K_idx.card : ℝ) := by
    obtain ⟨_, _, _, _, hU1_nh, ξ₁, hξ1_d, hξ1_b, hξ1_as, hξ1_gr⟩ :=
      level_tangent_uniformization hd2 hP_norm hfc_inv hfc_sing zero_lt_one le_rfl
    obtain ⟨hV_sub_U1, hsl1⟩ := shifted_tract_harnack_slope hd2 hc_ne hweak hcount hfc_inv hfc_sing
      hS hd_big hΨ0 hΨ_diff hΨ_P hΨ_real hΨ_norm (by linarith only [hδ_pos] : 1 - 2 * δ ≤ 1) le_rfl
      hU1_nh.1 hξ1_d hξ1_b hξ1_as
    have hb1_0 : f_c (((1 - (1 : ℝ) : ℝ) : ℂ) * A_d) = 0 := by
      rw [sub_self, Complex.ofReal_zero, zero_mul, hfc_inv.2.2.1]
    have hP'b1 : ‖P.derivative.eval (f_c (((1 - (1 : ℝ) : ℝ) : ℂ) * A_d))‖ = 1 := by
      rw [hb1_0, hP_norm.2.2, norm_one]
    have h1mδ_pos : 0 < 1 - δ := by linarith only [hδ_lt]
    have hsum_le : (K₁.map (fun ck => 2 * (ξ₁ ck).re)).sum ≤ (K_idx.card : ℝ) / ((d : ℝ) * (1 - δ) ^ 2) := by
      rw [hK₁_eq, Multiset.map_map]
      change (∑ j ∈ K_idx, 2 * (ξ₁ (c j)).re) ≤ _
      have hterm : ∀ j ∈ K_idx, 2 * (ξ₁ (c j)).re ≤ 1 / ((d : ℝ) * (1 - δ) ^ 2) := fun j hj => by
        have hjU : c j ∈ connectedComponentIn (P.eval ⁻¹' Metric.ball A_d 1)
            (f_c (((1 - (1 : ℝ) / 2 : ℝ) : ℂ) * A_d)) := hV_sub_U1 (Finset.mem_filter.mp hj).2
        have hg := hξ1_gr (c j) hjU
        rw [hP'b1, hb1_0, sub_zero, div_one, one_pow, mul_one] at hg
        have hc_lo := (hK_props j hj).2
        have hsq : ((1 - δ) * (d : ℝ)) ^ 2 ≤ ‖c j‖ ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg h1mδ_pos.le hd_pos.le) hc_lo.le 2
        have hden_pos : 0 < ((1 - δ) * (d : ℝ)) ^ 2 := sq_pos_of_pos (mul_pos h1mδ_pos hd_pos)
        calc 2 * (ξ₁ (c j)).re ≤ (d : ℝ) / ‖c j‖ ^ 2 := hg
          _ ≤ (d : ℝ) / ((1 - δ) * (d : ℝ)) ^ 2 := div_le_div_of_nonneg_left hd_pos.le hden_pos hsq
          _ = 1 / ((d : ℝ) * (1 - δ) ^ 2) := by field_simp [hd_pos.ne']
      calc (∑ j ∈ K_idx, 2 * (ξ₁ (c j)).re)
          ≤ ∑ _j ∈ K_idx, (1 / ((d : ℝ) * (1 - δ) ^ 2)) := Finset.sum_le_sum hterm
        _ = (K_idx.card : ℝ) / ((d : ℝ) * (1 - δ) ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    have hmul := (le_div_iff₀ (mul_pos hd_pos (sq_pos_of_pos h1mδ_pos))).mp (hsl1.trans hsum_le)
    have hpoly : 1 - 4 * δ ≤ (1 - 2 * δ) * (1 - δ) ^ 2 := by
      have hdiff : (1 - 2 * δ) * (1 - δ) ^ 2 - (1 - 4 * δ) = δ ^ 2 * (5 - 2 * δ) := by ring
      have hnn : 0 ≤ δ ^ 2 * (5 - 2 * δ) := mul_nonneg (sq_nonneg δ) (by linarith only [hδ_lt])
      linarith only [hdiff, hnn]
    have hmul2 := mul_le_mul_of_nonneg_right hpoly hd_pos.le
    have hmul' : (1 - 2 * δ) * ((d : ℝ) * (1 - δ) ^ 2) ≤ (K_idx.card : ℝ) := hmul
    nlinarith only [hmul', hmul2]
  obtain ⟨r_d, hr_Ioo, hr_reg⟩ :=
    exists_regular_level_in_Ioo hd2 hP_norm A_d (by linarith only [hδ_pos] : 1 - 2 * δ < 1 - δ)
  have hrd_pos : 0 < r_d := by linarith only [hr_Ioo.1, hδ_lt]
  have hrd_le1 : r_d ≤ 1 := by linarith only [hr_Ioo.2, hδ_pos]
  obtain ⟨hP'bd_ne, hP_bd, hp₀_bd, hbd_fr, hUd_nh, ξ_d, hξd_d, hξd_b, hξd_as, _⟩ :=
    level_tangent_uniformization hd2 hP_norm hfc_inv hfc_sing hrd_pos hrd_le1
  obtain ⟨hV_sub_Ud, hsl_d⟩ := shifted_tract_harnack_slope hd2 hc_ne hweak hcount hfc_inv hfc_sing
    hS hd_big hΨ0 hΨ_diff hΨ_P hΨ_real hΨ_norm hr_Ioo.1.le hrd_le1 hUd_nh.1 hξd_d hξd_b hξd_as
  set w_b : ℂ := ((1 - r_d : ℝ) : ℂ) * A_d
  set b_d : ℂ := f_c w_b
  have hwb_norm : ‖w_b‖ = 1 - r_d := by
    dsimp [w_b]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith only [hrd_le1]), hA, mul_one]
  have hwb_le : ‖w_b‖ ≤ 2 * δ := by rw [hwb_norm]; linarith only [hr_Ioo.1]
  have hwb_B : w_b ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; linarith only [hwb_le, hδ_lt]
  have hfc_inj : InjOn f_c (Metric.ball 0 1) := fun u₁ hu₁ u₂ hu₂ heq => by
    rw [← hfc_inv.2.2.2.1 u₁ hu₁, ← hfc_inv.2.2.2.1 u₂ hu₂, heq]
  have hdf_c0 : deriv f_c 0 = 1 := by
    have h1 := (P.hasDerivAt (f_c 0)).comp (0 : ℂ)
      ((hfc_inv.2.1.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).hasDerivAt)
    have h2 : HasDerivAt (fun w => P.eval (f_c w)) 1 0 :=
      (hasDerivAt_id (0 : ℂ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)) hfc_inv.2.2.2.1)
    simpa [Function.comp_def, hfc_inv.2.2.1, hP_norm.2.2] using h1.unique h2
  have hbd_norm : ‖b_d‖ ≤ 4 * δ := by
    have hgr := (koebe_growth hfc_inv.2.1 hfc_inj hfc_inv.2.2.1 hdf_c0 hwb_B).2
    have h1 : (1 / 2 : ℝ) ≤ (1 - ‖w_b‖) ^ 2 := by nlinarith only [hwb_le, hδ_lt]
    have h2 : ‖w_b‖ / (1 - ‖w_b‖) ^ 2 ≤ (2 * δ) / (1 / 2) :=
      div_le_div₀ (by positivity) hwb_le (by norm_num) h1
    linarith only [hgr, h2]
  have hP'_df : ‖P.derivative.eval b_d‖ * ‖deriv f_c w_b‖ = 1 := by
    have h1 := (P.hasDerivAt b_d).comp w_b ((hfc_inv.2.1.differentiableAt (isOpen_ball.mem_nhds hwb_B)).hasDerivAt)
    have h2 : HasDerivAt (fun w => P.eval (f_c w)) 1 w_b :=
      (hasDerivAt_id w_b).congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_ball.mem_nhds hwb_B) hfc_inv.2.2.2.1)
    have h3 := congrArg norm (h1.unique h2)
    simpa [Function.comp_def, norm_mul] using h3
  have hdf_pos : 0 < ‖deriv f_c w_b‖ := by
    by_contra h0; push Not at h0
    have h1 : ‖deriv f_c w_b‖ = 0 := le_antisymm h0 (norm_nonneg _)
    rw [h1, mul_zero] at hP'_df; norm_num at hP'_df
  have hdist := koebe_distortion hfc_inv.2.1 hfc_inj hfc_inv.2.2.1 hdf_c0 hwb_B
  have h1m_pos : 0 < 1 - ‖w_b‖ := sub_pos.mpr (mem_ball_zero_iff.mp hwb_B)
  have h1p_pos : 0 < 1 + ‖w_b‖ := add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg w_b)
  have hP'bd_lo : 1 - 16 * δ ≤ ‖P.derivative.eval b_d‖ := by
    have h1 : (1 - ‖w_b‖) ^ 3 * ‖deriv f_c w_b‖ ≤ 1 + ‖w_b‖ := by
      have h0 := (le_div_iff₀ (pow_pos h1m_pos 3)).mp hdist.2
      linarith only [h0]
    have h2 : (1 - 16 * δ) * (1 + ‖w_b‖) ≤ (1 - ‖w_b‖) ^ 3 := by
      have hs0 : 0 ≤ ‖w_b‖ := norm_nonneg w_b
      generalize ‖w_b‖ = s at hs0 hwb_le ⊢
      generalize δ = d0 at hwb_le hδ_pos hδ_lt ⊢
      have hcub : 1 - 3 * s ≤ (1 - s) ^ 3 := by
        have hd : (1 - s) ^ 3 - (1 - 3 * s) = s ^ 2 * (3 - s) := by ring
        have hnn : 0 ≤ s ^ 2 * (3 - s) := mul_nonneg (sq_nonneg s) (by linarith only [hwb_le, hδ_lt])
        linarith only [hd, hnn]
      nlinarith only [hcub, hs0, hwb_le, hδ_pos, hδ_lt]
    have h3 : (1 - 16 * δ) * ((1 - ‖w_b‖) ^ 3 * ‖deriv f_c w_b‖) ≤
        (1 - 16 * δ) * (1 + ‖w_b‖) :=
      mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr (by have : δ < 1 / 1000 := hδ_lt; linarith))
    have h4 : (1 - 16 * δ) * ‖deriv f_c w_b‖ ≤ 1 := by
      have hp : 0 < (1 - ‖w_b‖) ^ 3 := pow_pos h1m_pos 3
      nlinarith only [h2, h3, hp, hdf_pos]
    nlinarith only [h4, hP'_df, hdf_pos]
  have hP'bd_hi : ‖P.derivative.eval b_d‖ ≤ 1 + 16 * δ := by
    have h1 : 1 - ‖w_b‖ ≤ ‖deriv f_c w_b‖ * (1 + ‖w_b‖) ^ 3 :=
      (div_le_iff₀ (pow_pos h1p_pos 3)).mp hdist.1
    have h2 : (1 + ‖w_b‖) ^ 3 ≤ (1 + 16 * δ) * (1 - ‖w_b‖) := by
      have hs0 : 0 ≤ ‖w_b‖ := norm_nonneg w_b
      generalize ‖w_b‖ = s at hs0 hwb_le ⊢
      generalize δ = d0 at hwb_le hδ_pos hδ_lt ⊢
      have hcub : (1 + s) ^ 3 ≤ 1 + 4 * s := by
        have hd : (1 + 4 * s) - (1 + s) ^ 3 = s * (1 - 3 * s - s ^ 2) := by ring
        have hnn : 0 ≤ s * (1 - 3 * s - s ^ 2) :=
          mul_nonneg hs0 (by nlinarith only [hs0, hwb_le, hδ_lt])
        linarith only [hd, hnn]
      nlinarith only [hcub, hs0, hwb_le, hδ_pos, hδ_lt]
    have h3 : 1 - ‖w_b‖ ≤ (1 + 16 * δ) * (1 - ‖w_b‖) * ‖deriv f_c w_b‖ := by
      nlinarith only [h1, h2, hdf_pos]
    have h4 : 1 ≤ (1 + 16 * δ) * ‖deriv f_c w_b‖ := by
      nlinarith only [h3, h1m_pos]
    nlinarith only [h4, hP'_df, norm_nonneg (P.derivative.eval b_d)]
  exact ⟨hK₁_eq, hK_props, hK_card, r_d, hr_Ioo, hr_reg, hbd_norm, hP'bd_lo, hP'bd_hi,
    hP_bd, hp₀_bd, hbd_fr, hUd_nh, hV_sub_Ud, ξ_d, hξd_d, hξd_b, hξd_as, hsl_d⟩

end DualSmale.Step5a
end
