import Mathlib
import Conjectures.Goldbach.Chen1978GoldbachUpperBoundConstant39171.Prop2Grid

/-!
# Variable-Level 1-Prime Bounds for Wu (2004) Proposition 2

Proves `sum_siftBand_var_upper` and `sum_siftBand_var_lower` bounding the Buchstab
1-prime sum `S(N, spec, s, s')` via `H_{k+1, N₀_ref}` and `h_{k+1, N₀_ref}`.
-/

open scoped BigOperators Classical
open Finset Filter Topology

namespace Chen1978

/-- Shared endpoint comparisons between `dBar N d` powers and the fine grid `gridAlpha`. -/
private lemma grid_dBar_bands {k N d : ℕ} {s s' δ : ℝ}
    (hN2 : 2 ≤ N) (hs : 2 ≤ s) (hss' : s < s')
    (spec : FactorSpec k N) (hgr : GridReady k N spec s s' δ)
    (hw : sigmaWeight N spec.Vs d ≠ 0) :
    let Vbar := Qlevel N / spec.Vs.prod
    let α := gridAlpha N Vbar s'
    let r := gridTopIdx N Vbar s s'
    α 0 ≤ (dBar N d) ^ (1 / s') ∧ (dBar N d) ^ (1 / s') ≤ α k ∧
    α k ≤ α r ∧ α r ≤ (dBar N d) ^ (1 / s) ∧ (dBar N d) ^ (1 / s) ≤ α r * (Δgrid N) ^ (k + 1) := by
  intro Vbar α r
  have hV_gt1 : 1 < Vbar := hgr.hV_gt1
  have hdb := spec.dBar_bounds hN2 hw
  have hΔk1 : 1 ≤ (Δgrid N) ^ k := one_le_pow₀ (Δgrid_gt_one hN2).le
  have hr_ge : k + 2 ≤ r := hgr.hr_ge
  have hs'_nn : 0 ≤ 1 / s' := div_nonneg zero_le_one (by linarith)
  have hs_nn : 0 ≤ 1 / s := div_nonneg zero_le_one (by linarith)
  have hαr_nn : 0 ≤ α r :=
    mul_nonneg (Real.rpow_nonneg (by linarith) _) (pow_nonneg (Δgrid_pos hN2).le _)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [α]; rw [gridAlpha_zero]
    exact Real.rpow_le_rpow (by linarith) hdb.1 hs'_nn
  · calc (dBar N d) ^ (1 / s')
        ≤ (Vbar * (Δgrid N) ^ k) ^ (1 / s') :=
          Real.rpow_le_rpow (by linarith [hdb.1]) hdb.2 hs'_nn
      _ = Vbar ^ (1 / s') * ((Δgrid N) ^ k) ^ (1 / s') :=
          Real.mul_rpow (by linarith) (pow_nonneg (Δgrid_pos hN2).le _)
      _ ≤ Vbar ^ (1 / s') * (Δgrid N) ^ k :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_self_of_one_le hΔk1
            ((div_le_one (by linarith)).mpr (by linarith))) (Real.rpow_nonneg (by linarith) _)
  · exact (gridAlpha_strictMono hN2 (by linarith)).monotone (by omega)
  · exact hgr.hαr_le_V.trans (Real.rpow_le_rpow (by linarith) hdb.1 hs_nn)
  · have htop := gridAlpha_top_mul_Δ_gt hN2 hV_gt1 (by linarith) hss'
    calc (dBar N d) ^ (1 / s)
        ≤ (Vbar * (Δgrid N) ^ k) ^ (1 / s) :=
          Real.rpow_le_rpow (by linarith [hdb.1]) hdb.2 hs_nn
      _ = Vbar ^ (1 / s) * ((Δgrid N) ^ k) ^ (1 / s) :=
          Real.mul_rpow (by linarith) (pow_nonneg (Δgrid_pos hN2).le _)
      _ ≤ (α r * Δgrid N) * (Δgrid N) ^ k :=
          mul_le_mul htop.le (Real.rpow_le_self_of_one_le hΔk1
            ((div_le_one (by linarith)).mpr (by linarith)))
            (Real.rpow_nonneg (pow_nonneg (Δgrid_pos hN2).le _) _)
            (mul_nonneg hαr_nn (Δgrid_pos hN2).le)
      _ = α r * (Δgrid N) ^ (k + 1) := by rw [pow_succ']; ring

/-- Helper: per-`d` upper bound in `sum_siftBand_var_upper` turning the unfolded grid sum
`∑ j ∈ Icc 1 r, ∑ p ∈ primeBand, f (s_hi j) * ThetaTerm (d * p)` into an integral bound. -/
private lemma var_upper_per_d_Theta {k N d : ℕ} {s s' ε M δ : ℝ}
    {f : ℝ → ℝ}
    (hN2 : 2 ≤ N) (hs : 2 ≤ s) (hss' : s < s') (hs' : s' ≤ 10)
    (hε : 0 < ε) (hM_pos : 0 < M)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4) (hδss' : δ ≤ ((s' - 1) - (s - 1)) / 2)
    (hδM : 10 * M * δ ≤ ε / 4)
    (hf_mono : MonotoneOn f (Set.Icc 1 10))
    (hf_bd : ∀ t ∈ Set.Icc (1 : ℝ) 10, 0 ≤ f t ∧ f t ≤ M)
    (spec : FactorSpec k N) (hgr : GridReady k N spec s s' δ)
    (hd : d ∈ Finset.Icc 1 N) (hw : sigmaWeight N spec.Vs d ≠ 0)
    (hs_hi_bounds : ∀ j ∈ Finset.Icc 1 (gridTopIdx N (Qlevel N / spec.Vs.prod) s s'),
      let Vbar := Qlevel N / spec.Vs.prod
      let α := gridAlpha N Vbar s'
      let s_hi := fun j => Real.log (Vbar * (Δgrid N) ^ k / α (j - 1)) / Real.log (α (j - 1))
      1 ≤ s_hi j ∧ s_hi j ≤ 10)
    (hsum_d : ∀ g φ : ℝ → ℝ,
      AntitoneOn g (Set.Icc (1 / s') (1 / s)) →
      (∀ t ∈ Set.Icc (1 / s') (1 / s), 0 ≤ g t ∧ g t ≤ M) →
      MonotoneOn φ (Set.Icc (1 / s') (1 / s)) →
      (∀ t ∈ Set.Icc (1 / s') (1 / s), 0 ≤ φ t ∧ φ t ≤ 2) →
      |∑ p ∈ siftBand N d ((dBar N d) ^ (1 / s')) ((dBar N d) ^ (1 / s)),
          g (Real.log (p : ℝ) / Real.log (dBar N d)) *
            φ (Real.log (p : ℝ) / Real.log (dBar N d)) / ((p : ℝ) - 2) -
        ∫ t in (1 / s')..(1 / s), g t * φ t / t| ≤ ε / 4)
    (hstrip_r3 : ∑ p ∈ (Finset.Ico (Nat.ceil (gridAlpha N (Qlevel N / spec.Vs.prod) s' 0))
        (Nat.ceil (gridAlpha N (Qlevel N / spec.Vs.prod) s' 0 * (Δgrid N) ^ k))).filter Nat.Prime,
        (1 : ℝ) / (p : ℝ) ≤ (ε / (32 * M)) / (Real.log (N : ℝ)) ^ 2)
    (hNdvd : (1 : ℝ) ≤ ε / (32 * M * ((k : ℝ) + 1)) * (N : ℝ) ^ (δ₀ ^ (1 + k) / 10)) :
    let Vbar := Qlevel N / spec.Vs.prod
    let α := gridAlpha N Vbar s'
    let r := gridTopIdx N Vbar s s'
    let s_hi := fun j => Real.log (Vbar * (Δgrid N) ^ k / α (j - 1)) / Real.log (α (j - 1))
    ∑ j ∈ Finset.Icc 1 r, ∑ p ∈ primeBand N (α j / Δgrid N) (α j),
      f (s_hi j) * ThetaTerm N (d * p) ≤
    ((∫ t in (s - 1)..(s' - 1), f t / t) + 7 * ε / 8) * ThetaTerm N d := by
  intro Vbar α r s_hi
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hV_gt1 : 1 < Vbar := hgr.hV_gt1
  have hlogV_pos : 0 < Real.log Vbar := Real.log_pos hV_gt1
  have hlogΔ_pos : 0 < Real.log (Δgrid N) := Real.log_pos (Δgrid_gt_one hN2)
  have hr_ge : k + 2 ≤ r := hgr.hr_ge
  have hr_ge1 : 1 ≤ r := by omega
  obtain ⟨hα0_d, hd_αk, hαk_r, hαr_d, _⟩ := grid_dBar_bands hN2 hs hss' spec hgr hw
  have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
  have hdb := spec.dBar_bounds hN2 hw
  have hdBar_gt1 : 1 < dBar N d := lt_of_lt_of_le hV_gt1 hdb.1
  have hlogdBar_pos : 0 < Real.log (dBar N d) := Real.log_pos hdBar_gt1
  have hT_nn : 0 ≤ ThetaTerm N d := ThetaTerm_nonneg hN2 spec hw
  have hinv_s'_pos : 0 < 1 / s' := div_pos one_pos (by linarith)
  set g_p : ℕ → ℝ := fun p =>
    if p ∣ d then M * ThetaTerm N (d * p)
    else if (p : ℝ) < (dBar N d) ^ (1 / s') then 4 * M * ThetaTerm N d * ((1 : ℝ) / (p : ℝ))
    else f (Real.log (dBar N d) / Real.log (p : ℝ) - 1 + δ) * ThetaTerm N (d * p)
  have hpw_gp : ∑ j ∈ Finset.Icc 1 r, ∑ p ∈ primeBand N (α j / Δgrid N) (α j),
        f (s_hi j) * ThetaTerm N (d * p) ≤
      ∑ p ∈ primeBand N (α 0) (α r), g_p p := by
    rw [← sum_grid_primeBand_eq hN2 (by linarith) le_rfl hr_ge1 g_p]
    refine Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun p hp => ?_
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hjr⟩
    rcases Finset.mem_filter.mp hp with ⟨_, hpP, hp2, hpndN, hplo, hphi⟩
    have hplo' : α (j - 1) ≤ (p : ℝ) := by
      have := hplo; dsimp only [α] at this ⊢
      rw [show j = (j - 1) + 1 by omega, gridAlpha_div_Δ N hN2] at this; exact this
    have hf_j := hf_bd (s_hi j) (hs_hi_bounds j hj)
    have hαj_le : α j ≤ α r := (gridAlpha_strictMono hN2 (by linarith)).monotone hjr
    have hdp_gt1 : 1 < dBar N (d * p) := by
      unfold dBar; rw [Nat.cast_mul, ← div_div, one_lt_div (by exact_mod_cast hpP.pos)]
      have hp_lt_V : (p : ℝ) < Vbar := lt_of_lt_of_le (lt_of_lt_of_le hphi hαj_le)
        (hgr.hαr_le_V.trans (Real.rpow_le_self_of_one_le hV_gt1.le
          ((div_le_one (by linarith)).mpr (by linarith))))
      have : dBar N d = Qlevel N / (d : ℝ) := rfl
      linarith [hdb.1]
    have hTdp_nn : 0 ≤ ThetaTerm N (d * p) := by
      unfold ThetaTerm
      have := PrimeBV.li2_nonneg (N : ℝ)
      have := (ChenCore.singularFactor_pos N (d * p)).le
      have := Real.log_pos hdp_gt1
      positivity
    dsimp only [g_p]
    by_cases hpd : p ∣ d
    · simp only [hpd, ↓reduceIte]
      exact mul_le_mul_of_nonneg_right hf_j.2 hTdp_nn
    · simp only [hpd, ↓reduceIte]
      have hpnd : ¬ p ∣ N * d := by
        rw [hpP.dvd_mul]; rintro (h | h) <;> [exact hpndN h; exact hpd h]
      have hT_eq := ThetaTerm_mul_prime_eq hN2 hd1 hpP hp2 hpnd hdp_gt1
      by_cases hlt : (p : ℝ) < (dBar N d) ^ (1 / s')
      · simp only [hlt, ↓reduceIte]
        have hp4 : (4 : ℝ) ≤ (p : ℝ) :=
          hgr.hα0_ge4.trans (((gridAlpha_strictMono hN2 (by linarith)).monotone (Nat.zero_le _)).trans hplo')
        have hlogp_lt : Real.log (p : ℝ) / Real.log (dBar N d) ≤ 1 / 2 := by
          have h1 : Real.log (p : ℝ) ≤ Real.log ((dBar N d) ^ (1 / s')) :=
            Real.log_le_log (by linarith) hlt.le
          rw [Real.log_rpow (by linarith)] at h1
          have h2 : Real.log (p : ℝ) / Real.log (dBar N d) ≤ 1 / s' :=
            (div_le_iff₀ hlogdBar_pos).mpr (by linarith)
          exact h2.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
        have hinv : 1 / (((p : ℝ) - 2) * (1 - Real.log (p : ℝ) / Real.log (dBar N d))) ≤
            4 * ((1 : ℝ) / (p : ℝ)) := by
          rw [show 4 * ((1 : ℝ) / (p : ℝ)) = 4 / (p : ℝ) by ring,
            div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)]
          nlinarith only [hp4, hlogp_lt]
        calc f (s_hi j) * ThetaTerm N (d * p)
            ≤ M * ThetaTerm N (d * p) := mul_le_mul_of_nonneg_right hf_j.2 hTdp_nn
          _ = M * ThetaTerm N d * (1 / (((p : ℝ) - 2) * (1 - Real.log (p : ℝ) / Real.log (dBar N d)))) := by
              rw [hT_eq]; ring
          _ ≤ M * ThetaTerm N d * (4 * ((1 : ℝ) / (p : ℝ))) :=
              mul_le_mul_of_nonneg_left hinv (mul_nonneg hM_pos.le hT_nn)
          _ = 4 * M * ThetaTerm N d * ((1 : ℝ) / (p : ℝ)) := by ring
      · simp only [hlt, ↓reduceIte]
        push Not at hlt
        refine mul_le_mul_of_nonneg_right ?_ hTdp_nn
        set s_star : ℝ := Real.log (dBar N d) / Real.log (p : ℝ) - 1
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpP.pos
        have hα_gt1 : 1 < α (j - 1) := lt_of_lt_of_le (by linarith [hgr.hα0_ge4])
          ((gridAlpha_strictMono hN2 (by linarith)).monotone (Nat.zero_le _))
        have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (lt_of_lt_of_le hα_gt1 hplo')
        have hs_star_lo : s - 1 ≤ s_star := by
          have h1 : Real.log (p : ℝ) ≤ Real.log (dBar N d) / s := by
            have hp_le : (p : ℝ) ≤ (dBar N d) ^ (1 / s) := (hphi.le.trans hαj_le).trans hαr_d
            have := Real.log_le_log hp_pos hp_le
            rw [Real.log_rpow (by linarith), one_div_mul_eq_div] at this; exact this
          have h2 : s ≤ Real.log (dBar N d) / Real.log (p : ℝ) :=
            (le_div_iff₀ hlogp_pos).mpr (by
              have := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ s)
              rwa [mul_div_cancel₀ _ (by linarith : s ≠ 0)] at this)
          dsimp [s_star]; linarith
        have hs_star_hi : s_star ≤ s' - 1 := by
          have h1 : Real.log (dBar N d) / s' ≤ Real.log (p : ℝ) := by
            have := Real.log_le_log (Real.rpow_pos_of_pos (by linarith) _) hlt
            rw [Real.log_rpow (by linarith), one_div_mul_eq_div] at this; exact this
          have h2 : Real.log (dBar N d) / Real.log (p : ℝ) ≤ s' :=
            (div_le_iff₀ hlogp_pos).mpr (by
              have := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ s')
              rwa [mul_div_cancel₀ _ (by linarith : s' ≠ 0)] at this)
          dsimp [s_star]; linarith
        have hs_hi_le : s_hi j ≤ s_star + δ := by
          have hlogα_pos : 0 < Real.log (α (j - 1)) := Real.log_pos hα_gt1
          have hlogα_ge : Real.log Vbar / s' ≤ Real.log (α (j - 1)) := by
            calc Real.log Vbar / s' = Real.log (α 0) := by
                  dsimp only [α]; rw [gridAlpha_zero, Real.log_rpow (by linarith)]; ring
              _ ≤ Real.log (α (j - 1)) := Real.log_le_log (by linarith [hgr.hα0_ge4])
                  ((gridAlpha_strictMono hN2 (by linarith)).monotone (Nat.zero_le _))
          have hlogp_le : Real.log (p : ℝ) ≤ Real.log (α (j - 1)) + Real.log (Δgrid N) := by
            have h1 : (p : ℝ) ≤ α (j - 1) * Δgrid N := by
              dsimp only [α]; rw [← gridAlpha_succ, show j - 1 + 1 = j by omega]; exact hphi.le
            have h2 := Real.log_le_log hp_pos h1
            rwa [Real.log_mul (by linarith) (Δgrid_pos hN2).ne'] at h2
          have hshi_eq : s_hi j = (Real.log Vbar + (k : ℝ) * Real.log (Δgrid N)) / Real.log (α (j - 1)) - 1 := by
            dsimp [s_hi]
            rw [Real.log_div (mul_pos (by linarith) (pow_pos (Δgrid_pos hN2) k)).ne' (by linarith),
              Real.log_mul (by linarith) (pow_pos (Δgrid_pos hN2) k).ne', Real.log_pow,
              sub_div, div_self hlogα_pos.ne']
          have hstar_ge : Real.log Vbar / (Real.log (α (j - 1)) + Real.log (Δgrid N)) - 1 ≤ s_star := by
            dsimp [s_star]
            have h1 := div_le_div₀ hlogdBar_pos.le (Real.log_le_log (by linarith) hdb.1)
              hlogp_pos hlogp_le
            linarith
          have hgap := s_gap_le_delta hlogV_pos hlogα_ge hlogΔ_pos.le (by linarith) hs' hgr.hlog_ratio
          linarith
        exact hf_mono (hs_hi_bounds j hj) ⟨by linarith, by linarith⟩ hs_hi_le
  rw [primeBand_split_dvd hgr.hαr_le_N g_p] at hpw_gp
  have h_dvd_part : ∑ p ∈ (primeBand N (α 0) (α r)).filter (fun p => p ∣ d), g_p p ≤
      (ε / 8) * ThetaTerm N d := by
    have heq : ∑ p ∈ (primeBand N (α 0) (α r)).filter (fun p => p ∣ d), g_p p =
        M * ∑ p ∈ (primeBand N (α 0) (α r)).filter (fun p => p ∣ d), ThetaTerm N (d * p) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => by simp [g_p, (Finset.mem_filter.mp hp).2]
    rw [heq]
    have h1 := sum_dvd_ThetaTerm_le hN2 spec hd hw hgr.hα0_ge4 hgr.hα0_ge_N
      (hgr.hαr_sq_le_V.trans hdb.1)
    have hNα_pos : 0 < (N : ℝ) ^ (δ₀ ^ (1 + k) / 10) := Real.rpow_pos_of_pos hNpos _
    have h3 : M * (4 * (k : ℝ) / (N : ℝ) ^ (δ₀ ^ (1 + k) / 10)) ≤ ε / 8 := by
      have h4 : 4 * M * (k : ℝ) ≤ (ε / 8) * (N : ℝ) ^ (δ₀ ^ (1 + k) / 10) := by
        have h6 := mul_le_mul_of_nonneg_left hNdvd (by positivity : 0 ≤ 4 * M * ((k : ℝ) + 1))
        have hid : 4 * M * ((k : ℝ) + 1) * (ε / (32 * M * ((k : ℝ) + 1)) * (N : ℝ) ^ (δ₀ ^ (1 + k) / 10)) =
            (ε / 8) * (N : ℝ) ^ (δ₀ ^ (1 + k) / 10) := by
          field_simp [hM_pos.ne', (show (k : ℝ) + 1 ≠ 0 by positivity)]; ring
        have hkk : 4 * M * (k : ℝ) ≤ 4 * M * ((k : ℝ) + 1) := by nlinarith only [hM_pos]
        linarith
      rw [show M * (4 * (k : ℝ) / (N : ℝ) ^ (δ₀ ^ (1 + k) / 10)) =
          4 * M * (k : ℝ) / (N : ℝ) ^ (δ₀ ^ (1 + k) / 10) by ring, div_le_iff₀ hNα_pos]
      exact h4
    calc M * ∑ p ∈ (primeBand N (α 0) (α r)).filter (fun p => p ∣ d), ThetaTerm N (d * p)
        ≤ M * ((4 * (k : ℝ) / (N : ℝ) ^ (δ₀ ^ (1 + k) / 10)) * ThetaTerm N d) :=
          mul_le_mul_of_nonneg_left h1 hM_pos.le
      _ = (M * (4 * (k : ℝ) / (N : ℝ) ^ (δ₀ ^ (1 + k) / 10))) * ThetaTerm N d := by ring
      _ ≤ (ε / 8) * ThetaTerm N d := mul_le_mul_of_nonneg_right h3 hT_nn
  have h_sift_split : ∑ p ∈ siftBand N d (α 0) (α r), g_p p =
      (∑ p ∈ siftBand N d (α 0) ((dBar N d) ^ (1 / s')), g_p p) +
      (∑ p ∈ siftBand N d ((dBar N d) ^ (1 / s')) (α r), g_p p) := by
    rw [siftBand_union N d hα0_d (hd_αk.trans hαk_r), Finset.sum_union (siftBand_disjoint N d _ _ _)]
  have hR3_part : ∑ p ∈ siftBand N d (α 0) ((dBar N d) ^ (1 / s')), g_p p ≤
      (ε / 8) * ThetaTerm N d := by
    have heq : ∑ p ∈ siftBand N d (α 0) ((dBar N d) ^ (1 / s')), g_p p =
        (4 * M * ThetaTerm N d) *
          ∑ p ∈ siftBand N d (α 0) ((dBar N d) ^ (1 / s')), (1 : ℝ) / (p : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      rcases mem_siftBand.mp hp with ⟨_, _, hpnd, _, hlt⟩
      have hndd : ¬ p ∣ d := fun h => hpnd (dvd_mul_of_dvd_right h N)
      simp only [g_p, hndd, hlt, ↓reduceIte]
    rw [heq]
    have hsub : siftBand N d (α 0) ((dBar N d) ^ (1 / s')) ⊆
        (Finset.Ico (Nat.ceil (α 0)) (Nat.ceil (α 0 * (Δgrid N) ^ k))).filter Nat.Prime :=
      siftBand_subset_Ico_primes (by simpa [α, gridAlpha] using hd_αk)
    have hlog1 : (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ 2 := by nlinarith only [hgr.hlogN_ge4]
    calc (4 * M * ThetaTerm N d) * ∑ p ∈ siftBand N d (α 0) ((dBar N d) ^ (1 / s')), (1 : ℝ) / (p : ℝ)
        ≤ (4 * M * ThetaTerm N d) * (ε / (32 * M) / (Real.log (N : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left
            ((Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans hstrip_r3)
            (mul_nonneg (by positivity) hT_nn)
      _ ≤ (4 * M * ThetaTerm N d) * (ε / (32 * M)) :=
          mul_le_mul_of_nonneg_left (div_le_self (by positivity) hlog1) (mul_nonneg (by positivity) hT_nn)
      _ = (ε / 8) * ThetaTerm N d := by field_simp [hM_pos.ne']; ring
  have hmain_part : ∑ p ∈ siftBand N d ((dBar N d) ^ (1 / s')) (α r), g_p p ≤
      ((∫ t in (s - 1)..(s' - 1), f t / t) + ε / 2) * ThetaTerm N d := by
    set g_fn : ℝ → ℝ := fun u => f (1 / u - 1 + δ)
    set φ_fn : ℝ → ℝ := fun u => 1 / (1 - u)
    have hdom : ∀ u ∈ Set.Icc (1 / s') (1 / s), 1 ≤ 1 / u - 1 + δ ∧ 1 / u - 1 + δ ≤ 10 := fun u hu => by
      have hu_pos : 0 < u := lt_of_lt_of_le hinv_s'_pos hu.1
      have ha : s ≤ 1 / u := (le_div_iff₀ hu_pos).mpr (by
        have := mul_le_mul_of_nonneg_left hu.2 (by linarith : 0 ≤ s)
        rwa [mul_one_div_cancel (by linarith : s ≠ 0)] at this)
      have hb : 1 / u ≤ s' := (div_le_iff₀ hu_pos).mpr (by
        have := mul_le_mul_of_nonneg_left hu.1 (by linarith : 0 ≤ s')
        rwa [mul_one_div_cancel (by linarith : s' ≠ 0)] at this)
      exact ⟨by linarith, by linarith⟩
    have hg_anti : AntitoneOn g_fn (Set.Icc (1 / s') (1 / s)) := fun u₁ hu₁ u₂ hu₂ h12 => by
      have hu₁_pos : 0 < u₁ := lt_of_lt_of_le hinv_s'_pos hu₁.1
      have h1 : 1 / u₂ ≤ 1 / u₁ := one_div_le_one_div_of_le hu₁_pos h12
      exact hf_mono (hdom u₂ hu₂) (hdom u₁ hu₁) (by linarith)
    have hg_bd : ∀ u ∈ Set.Icc (1 / s') (1 / s), 0 ≤ g_fn u ∧ g_fn u ≤ M := fun u hu =>
      hf_bd _ (hdom u hu)
    have hφ_mono : MonotoneOn φ_fn (Set.Icc (1 / s') (1 / s)) := fun u₁ _ u₂ hu₂ h12 => by
      have h2 : u₂ ≤ 1 / 2 := hu₂.2.trans (one_div_le_one_div_of_le (by norm_num) hs)
      exact one_div_le_one_div_of_le (by linarith) (by linarith)
    have hφ_bd : ∀ u ∈ Set.Icc (1 / s') (1 / s), 0 ≤ φ_fn u ∧ φ_fn u ≤ 2 := fun u hu => by
      have h2 : u ≤ 1 / 2 := hu.2.trans (one_div_le_one_div_of_le (by norm_num) hs)
      exact ⟨div_nonneg zero_le_one (by linarith), by dsimp [φ_fn]; rw [div_le_iff₀ (by linarith)]; linarith⟩
    have hsub : siftBand N d ((dBar N d) ^ (1 / s')) (α r) ⊆
        siftBand N d ((dBar N d) ^ (1 / s')) ((dBar N d) ^ (1 / s)) := fun p hp => by
      rcases mem_siftBand.mp hp with ⟨a, b, c, d1, d2⟩
      exact mem_siftBand.mpr ⟨a, b, c, d1, lt_of_lt_of_le d2 hαr_d⟩
    have hgp_eq : ∑ p ∈ siftBand N d ((dBar N d) ^ (1 / s')) (α r), g_p p =
        ThetaTerm N d * ∑ p ∈ siftBand N d ((dBar N d) ^ (1 / s')) (α r),
          g_fn (Real.log (p : ℝ) / Real.log (dBar N d)) *
            φ_fn (Real.log (p : ℝ) / Real.log (dBar N d)) / ((p : ℝ) - 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      rcases mem_siftBand.mp hp with ⟨hpP, hp2, hpnd, hlo, hhi⟩
      have hndd : ¬ p ∣ d := fun h => hpnd (dvd_mul_of_dvd_right h N)
      have hdp_gt1 : 1 < dBar N (d * p) := by
        unfold dBar; rw [Nat.cast_mul, ← div_div, one_lt_div (by exact_mod_cast hpP.pos)]
        have hp_lt_V : (p : ℝ) < Vbar := lt_of_lt_of_le hhi
          (hgr.hαr_le_V.trans (Real.rpow_le_self_of_one_le hV_gt1.le
            ((div_le_one (by linarith)).mpr (by linarith))))
        have : dBar N d = Qlevel N / (d : ℝ) := rfl
        linarith [hdb.1]
      have hT_eq := ThetaTerm_mul_prime_eq hN2 hd1 hpP hp2 hpnd hdp_gt1
      simp only [g_p, hndd, not_lt.mpr hlo, ↓reduceIte, g_fn, φ_fn, hT_eq]
      rw [one_div_div]; simp only [div_eq_mul_inv, mul_inv]; ring
    have hasymp := (abs_le.mp (hsum_d g_fn φ_fn hg_anti hg_bd hφ_mono hφ_bd)).2
    have hint_sub : ∫ u in (1 / s')..(1 / s), g_fn u * φ_fn u / u =
        ∫ t in (s - 1)..(s' - 1), f (t + δ) / t := by
      have hcongr : ∫ u in (1 / s')..(1 / s), g_fn u * φ_fn u / u =
          ∫ u in (1 / s')..(1 / s), f (1 / u - 1 + δ) / (u * (1 - u)) :=
        intervalIntegral.integral_congr fun u _ => by
          dsimp [g_fn, φ_fn]; simp only [div_eq_mul_inv, mul_inv]; ring
      rw [hcongr]
      exact integral_inv_sub_one_eq hs hss' (fun t => f (t + δ))
    have hshift := integral_shift_add_div_le (a := s - 1) (b := s' - 1) (by linarith)
      (by linarith) (by linarith) hδ0 hδ1 hδss' hf_mono hf_bd
    have hsum_nonneg_ext :
        ∑ p ∈ siftBand N d ((dBar N d) ^ (1 / s')) (α r),
          g_fn (Real.log (p : ℝ) / Real.log (dBar N d)) *
            φ_fn (Real.log (p : ℝ) / Real.log (dBar N d)) / ((p : ℝ) - 2) ≤
        ∑ p ∈ siftBand N d ((dBar N d) ^ (1 / s')) ((dBar N d) ^ (1 / s)),
          g_fn (Real.log (p : ℝ) / Real.log (dBar N d)) *
            φ_fn (Real.log (p : ℝ) / Real.log (dBar N d)) / ((p : ℝ) - 2) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => ?_
      rcases mem_siftBand.mp hp with ⟨hpP, hp2, _, hlo, hhi⟩
      have hp2R : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
      have hu_mem : Real.log (p : ℝ) / Real.log (dBar N d) ∈ Set.Icc (1 / s') (1 / s) := by
        constructor
        · rw [le_div_iff₀ hlogdBar_pos]
          have := Real.log_le_log (Real.rpow_pos_of_pos (by linarith) _) hlo
          rw [Real.log_rpow (by linarith)] at this; linarith
        · rw [div_le_iff₀ hlogdBar_pos]
          have := Real.log_le_log (by exact_mod_cast hpP.pos) hhi.le
          rw [Real.log_rpow (by linarith)] at this; linarith
      exact div_nonneg (mul_nonneg (hg_bd _ hu_mem).1 (hφ_bd _ hu_mem).1) (by linarith)
    rw [hgp_eq]
    have hbound : ∑ p ∈ siftBand N d ((dBar N d) ^ (1 / s')) (α r),
          g_fn (Real.log (p : ℝ) / Real.log (dBar N d)) *
            φ_fn (Real.log (p : ℝ) / Real.log (dBar N d)) / ((p : ℝ) - 2) ≤
        (∫ t in (s - 1)..(s' - 1), f t / t) + ε / 2 := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hbound hT_nn
    linarith
  have hεT : 0 ≤ ε * ThetaTerm N d := mul_nonneg hε.le hT_nn
  linarith only [hpw_gp, h_dvd_part, h_sift_split, hR3_part, hmain_part, hεT]

/-- Upper bound on the Buchstab 1-prime sum `S(N, spec, s, s')` via `H_{k+1, N₀_ref}`. -/
theorem sum_siftBand_var_upper (k N₀_ref : ℕ) {s s' ε : ℝ}
    (hs : 2 ≤ s) (hss' : s < s') (hs' : s' ≤ 10) (hε : 0 < ε) :
    ∃ N₁ : ℕ, 4 ≤ N₁ ∧ ∀ N : ℕ, N₁ ≤ N → Even N → ∀ spec : FactorSpec k N,
      ∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
        ∑ p ∈ siftBand N d ((dBar N d) ^ (1 / s')) ((dBar N d) ^ (1 / s)),
          siftCount N (d * p) (p : ℝ) ≤
        ((∫ t in (s - 1)..(s' - 1), (A_sieve t - H_kN (k + 1) N₀_ref t) / t) + ε) *
          Theta N spec.Vs := by
  set f : ℝ → ℝ := fun t => A_sieve t - H_kN (k + 1) N₀_ref t
  have hf_mono : MonotoneOn f (Set.Icc 1 10) := A_sub_H_kN_monotoneOn (k + 1) N₀_ref
  set M : ℝ := f 10 + 1
  have hf_bd : ∀ t ∈ Set.Icc (1 : ℝ) 10, 0 ≤ f t ∧ f t ≤ M := fun t ht =>
    ⟨A_sub_H_kN_nonneg (k + 1) N₀_ref ht.1 ht.2,
      (hf_mono ht ⟨by norm_num, le_rfl⟩ ht.2).trans (by dsimp [M]; linarith)⟩
  have hM_pos : 0 < M := lt_of_le_of_lt (A_sub_H_kN_nonneg (k + 1) N₀_ref (by norm_num) le_rfl)
    (by dsimp [M]; linarith)
  set δ : ℝ := min (min (1 / 4) ((s' - s) / 2)) (ε / (40 * M))
  have hδ0 : 0 < δ := lt_min (lt_min (by norm_num) (by linarith)) (by positivity)
  have hδ1 : δ ≤ 1 / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hδss' : δ ≤ ((s' - 1) - (s - 1)) / 2 := by
    have : δ ≤ (s' - s) / 2 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hδM : 10 * M * δ ≤ ε / 4 := by
    have h1 : δ ≤ ε / (40 * M) := min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 10 * M)
    have h3 : 10 * M * (ε / (40 * M)) = ε / 4 := by field_simp [hM_pos.ne']; ring
    linarith
  set α_w : ℝ := δ₀ ^ (1 + k)
  have hαw_pos : 0 < α_w := pow_pos δ₀_pos _
  set α_p : ℝ := α_w / 10
  have hαp_pos : 0 < α_p := by dsimp [α_p]; positivity
  obtain ⟨N_Th, hNTh4, hTh_pos⟩ := Theta_pos_of_lower (k + 1)
  obtain ⟨N_sum, _, hsum_asymp⟩ := prime_weighted_sum_asymp_anti_mul_mono
    (α := α_w) (a := 1 / s') (b := 1 / s) (Mg := M) (Mφ := 2) (ε := ε / 4)
    hαw_pos (div_pos one_pos (by linarith)) (one_div_lt_one_div_of_lt (by linarith) hss')
    ((div_le_one (by linarith)).mpr (by linarith)) hM_pos.le (by norm_num) (by positivity)
  obtain ⟨N_r1, _, hr1⟩ := thin_strip_prime_recip_le hαp_pos (k + 1) (ε := ε / 8) (by positivity)
  obtain ⟨N_r3, _, hr3⟩ := thin_strip_prime_recip_le hαp_pos k (ε := ε / (32 * M)) (by positivity)
  obtain ⟨N_dvd, _, hNdvd⟩ := SieveDirect.exists_nat_log_pow_le_rpow
    (c := ε / (32 * M * ((k : ℝ) + 1))) (α := α_p) (by positivity) hαp_pos 0
  obtain ⟨N_grid, _, hgrid⟩ := exists_gridReady k hs hss' hs' hδ0 hδ1
  set N₁ : ℕ := max (max N₀_ref N_Th) (max (max N_sum N_r1) (max (max N_r3 N_dvd) N_grid))
  refine ⟨N₁, le_trans hNTh4 ((le_max_right _ _).trans (le_max_left _ _)), fun N hN hEven spec => ?_⟩
  have hN_ref : N₀_ref ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hN_Th : N_Th ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hN_sum : N_sum ≤ N := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hN
  have hN_r1 : N_r1 ≤ N := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hN
  have hN_r3 : N_r3 ≤ N :=
    ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hN
  have hN_dvd : N_dvd ≤ N :=
    ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hN
  have hN_grid : N_grid ≤ N := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hN
  have hN4 : 4 ≤ N := hNTh4.trans hN_Th
  have hN1 : 1 ≤ N := by omega
  have hN2 : 2 ≤ N := by omega
  have hgr := hgrid N hN_grid spec
  set Vbar : ℝ := Qlevel N / spec.Vs.prod
  set α : ℕ → ℝ := gridAlpha N Vbar s'
  set r : ℕ := gridTopIdx N Vbar s s'
  have hV_gt1 : 1 < Vbar := hgr.hV_gt1
  have hlogV_pos : 0 < Real.log Vbar := Real.log_pos hV_gt1
  have hlogΔ_pos : 0 < Real.log (Δgrid N) := Real.log_pos (Δgrid_gt_one hN2)
  have hr_ge : k + 2 ≤ r := hgr.hr_ge
  have hr_ge1 : 1 ≤ r := by omega
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith [hgr.hlogN_ge4]
  set s_hi : ℕ → ℝ := fun j =>
    Real.log (Vbar * (Δgrid N) ^ k / α (j - 1)) / Real.log (α (j - 1))
  have hs_hi_bounds : ∀ j ∈ Finset.Icc 1 r, 1 ≤ s_hi j ∧ s_hi j ≤ 10 := fun j hj => by
    rcases Finset.mem_Icc.mp hj with ⟨_, hjr⟩
    have hα_ge : α 0 ≤ α (j - 1) := (gridAlpha_strictMono hN2 (by linarith)).monotone (Nat.zero_le _)
    have hα_le : α (j - 1) ≤ α r := (gridAlpha_strictMono hN2 (by linarith)).monotone (by omega)
    have hα_gt1 : 1 < α (j - 1) := by linarith [hgr.hα0_ge4]
    have hlogα_pos : 0 < Real.log (α (j - 1)) := Real.log_pos hα_gt1
    have hlogα_ge : Real.log Vbar / s' ≤ Real.log (α (j - 1)) := by
      calc Real.log Vbar / s' = Real.log (α 0) := by
            dsimp only [α]; rw [gridAlpha_zero, Real.log_rpow (by linarith)]; ring
        _ ≤ Real.log (α (j - 1)) := Real.log_le_log (by linarith [hgr.hα0_ge4]) hα_ge
    constructor
    · dsimp [s_hi]; rw [one_le_div hlogα_pos]
      refine Real.log_le_log (by linarith) ?_
      rw [le_div_iff₀ (by linarith)]
      have hsq : α (j - 1) * α (j - 1) ≤ Vbar := by
        rw [← sq]; exact (pow_le_pow_left₀ (by linarith) hα_le 2).trans hgr.hαr_sq_le_V
      have hΔk : 1 ≤ (Δgrid N) ^ k := one_le_pow₀ (Δgrid_gt_one hN2).le
      nlinarith only [hsq, hΔk, hV_gt1]
    · dsimp [s_hi]
      rw [Real.log_div (mul_pos (by linarith) (pow_pos (Δgrid_pos hN2) k)).ne' (by linarith),
        Real.log_mul (by linarith) (pow_pos (Δgrid_pos hN2) k).ne', Real.log_pow,
        sub_div, div_self hlogα_pos.ne']
      have h1 : (Real.log Vbar + (k : ℝ) * Real.log (Δgrid N)) / Real.log (α (j - 1)) ≤
          (Real.log Vbar + (k : ℝ) * Real.log (Δgrid N)) / (Real.log Vbar / s') :=
        div_le_div_of_nonneg_left (by positivity) (div_pos hlogV_pos (by linarith)) hlogα_ge
      have h2 : (Real.log Vbar + (k : ℝ) * Real.log (Δgrid N)) / (Real.log Vbar / s') =
          s' + s' * (k : ℝ) * Real.log (Δgrid N) / Real.log Vbar := by
        field_simp [hlogV_pos.ne', (show s' ≠ 0 by linarith)]
      have h3 : s' * (k : ℝ) * Real.log (Δgrid N) / Real.log Vbar ≤ δ := by
        refine le_trans ?_ hgr.hlog_ratio
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by nlinarith only [hs', Nat.cast_nonneg (α := ℝ) k]) hlogΔ_pos.le)
          hlogV_pos.le
      linarith
  have hsplit_main :
      ∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
        ∑ p ∈ siftBand N d ((dBar N d) ^ (1 / s')) ((dBar N d) ^ (1 / s)),
          siftCount N (d * p) (p : ℝ) =
      (∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
        ∑ p ∈ siftBand N d ((dBar N d) ^ (1 / s')) (α r), siftCount N (d * p) (p : ℝ)) +
      (∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
        ∑ p ∈ siftBand N d (α r) ((dBar N d) ^ (1 / s)), siftCount N (d * p) (p : ℝ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases hw : sigmaWeight N spec.Vs d = 0
    · simp [hw]
    · obtain ⟨_, h2, h3, h4, _⟩ := grid_dBar_bands hN2 hs hss' spec hgr hw
      rw [siftBand_union N d (h2.trans h3) h4,
        Finset.sum_union (siftBand_disjoint N d _ _ _), mul_add]
  have hR1_le :
      ∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
        ∑ p ∈ siftBand N d (α r) ((dBar N d) ^ (1 / s)), siftCount N (d * p) (p : ℝ) ≤
      (ε / 8) * Theta N spec.Vs := by
    rw [Theta_eq_sum_ThetaTerm, Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd => ?_
    by_cases hw : sigmaWeight N spec.Vs d = 0
    · simp [hw]
    · rw [← mul_assoc, mul_comm (ε / 8), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (sigmaWeight_nonneg N spec.Vs d)
      obtain ⟨_, _, _, _, h5⟩ := grid_dBar_bands hN2 hs hss' spec hgr hw
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
      have hT_ge := ThetaTerm_ge_N_div hN4 spec hd hw
      have hαr_ge_N : (N : ℝ) ^ α_p ≤ α r :=
        hgr.hα0_ge_N.trans ((gridAlpha_strictMono hN2 (by linarith)).monotone (Nat.zero_le r))
      have hstrip := hr1 N hN_r1 (α r) hαr_ge_N hgr.hαr_mul_le_N
      calc ∑ p ∈ siftBand N d (α r) ((dBar N d) ^ (1 / s)), siftCount N (d * p) (p : ℝ)
          ≤ ∑ p ∈ siftBand N d (α r) ((dBar N d) ^ (1 / s)),
              ((Real.log (N : ℝ)) ^ 2 * ThetaTerm N d) * ((1 : ℝ) / (p : ℝ)) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hpP : p.Prime := (mem_siftBand.mp hp).1
            calc siftCount N (d * p) (p : ℝ)
                ≤ (N : ℝ) / ((d * p : ℕ) : ℝ) := siftCount_le_N_div hN4 (Nat.mul_pos hd1 hpP.pos) _
              _ = ((N : ℝ) / ((d : ℝ) * (Real.log (N : ℝ)) ^ 2)) *
                    ((Real.log (N : ℝ)) ^ 2 * ((1 : ℝ) / (p : ℝ))) := by
                  rw [Nat.cast_mul]; field_simp [hd_pos.ne', hlogN_pos.ne',
                    (show (p : ℝ) ≠ 0 by exact_mod_cast hpP.ne_zero)]
              _ ≤ ThetaTerm N d * ((Real.log (N : ℝ)) ^ 2 * ((1 : ℝ) / (p : ℝ))) :=
                  mul_le_mul_of_nonneg_right hT_ge (by positivity)
              _ = ((Real.log (N : ℝ)) ^ 2 * ThetaTerm N d) * ((1 : ℝ) / (p : ℝ)) := by ring
        _ = ((Real.log (N : ℝ)) ^ 2 * ThetaTerm N d) *
              ∑ p ∈ siftBand N d (α r) ((dBar N d) ^ (1 / s)), (1 : ℝ) / (p : ℝ) := by
            rw [Finset.mul_sum]
        _ ≤ ((Real.log (N : ℝ)) ^ 2 * ThetaTerm N d) * (ε / 8 / (Real.log (N : ℝ)) ^ 2) := by
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (sq_nonneg _) (ThetaTerm_nonneg hN2 spec hw))
            exact (Finset.sum_le_sum_of_subset_of_nonneg (siftBand_subset_Ico_primes h5)
              fun _ _ _ => by positivity).trans hstrip
        _ = (ε / 8) * ThetaTerm N d := by field_simp [hlogN_pos.ne']
  have hmain_le_Theta :
      ∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
        ∑ p ∈ siftBand N d ((dBar N d) ^ (1 / s')) (α r), siftCount N (d * p) (p : ℝ) ≤
      ∑ j ∈ Finset.Icc 1 r, f (s_hi j) * Theta N (α j :: spec.Vs) := by
    have hstep1 :
        ∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
          ∑ p ∈ siftBand N d ((dBar N d) ^ (1 / s')) (α r), siftCount N (d * p) (p : ℝ) ≤
        ∑ j ∈ Finset.Icc 1 r, Phi N (α j :: spec.Vs) (s_hi j) := by
      have hrhs_eq : ∑ j ∈ Finset.Icc 1 r, Phi N (α j :: spec.Vs) (s_hi j) =
          ∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
            ∑ j ∈ Finset.Icc 1 r, ∑ p ∈ primeBand N (α j / Δgrid N) (α j),
              siftCount N (d * p) ((dBar N (d * p)) ^ (1 / s_hi j)) := by
        have h1 : ∀ j ∈ Finset.Icc 1 r, Phi N (α j :: spec.Vs) (s_hi j) =
            ∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
              ∑ p ∈ primeBand N (α j / Δgrid N) (α j),
                siftCount N (d * p) ((dBar N (d * p)) ^ (1 / s_hi j)) := fun j hj =>
          Phi_cons_unfold spec (α j) (s_hi j) hN2
            (gridAlpha_ge_W_succ hN2 spec (by linarith) hs' j)
            (gridAlpha_prod_sq_le_Q hN2 spec hs hss' (Finset.mem_Icc.mp hj).2)
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ => by rw [← Finset.mul_sum]
      rw [hrhs_eq]
      refine Finset.sum_le_sum fun d _ => ?_
      by_cases hw : sigmaWeight N spec.Vs d = 0
      · simp [hw]
      · refine mul_le_mul_of_nonneg_left ?_ (sigmaWeight_nonneg N spec.Vs d)
        obtain ⟨h1, _, _, _, _⟩ := grid_dBar_bands hN2 hs hss' spec hgr hw
        have hsub : siftBand N d ((dBar N d) ^ (1 / s')) (α r) ⊆ primeBand N (α 0) (α r) := by
          intro p hp
          have hp' : p ∈ siftBand N d (α 0) (α r) := by
            rcases mem_siftBand.mp hp with ⟨a, b, c, d1, d2⟩
            exact mem_siftBand.mpr ⟨a, b, c, h1.trans d1, d2⟩
          rw [siftBand_eq_primeBand_filter hgr.hαr_le_N] at hp'
          exact (Finset.mem_filter.mp hp').1
        calc ∑ p ∈ siftBand N d ((dBar N d) ^ (1 / s')) (α r), siftCount N (d * p) (p : ℝ)
            ≤ ∑ p ∈ primeBand N (α 0) (α r), siftCount N (d * p) (p : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => siftCount_nonneg _ _ _
          _ = ∑ j ∈ Finset.Icc 1 r, ∑ p ∈ primeBand N (α j / Δgrid N) (α j),
                siftCount N (d * p) (p : ℝ) :=
              (sum_grid_primeBand_eq hN2 (by linarith) le_rfl hr_ge1 _).symm
          _ ≤ ∑ j ∈ Finset.Icc 1 r, ∑ p ∈ primeBand N (α j / Δgrid N) (α j),
                siftCount N (d * p) ((dBar N (d * p)) ^ (1 / s_hi j)) := by
              refine Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun p hp => ?_
              rcases Finset.mem_Icc.mp hj with ⟨hj1, hjr⟩
              have hpb := (Finset.mem_filter.mp hp).2.2.2.2
              have hpb1 : α (j - 1) ≤ (p : ℝ) := by
                have := hpb.1; dsimp only [α] at this ⊢
                rw [show j = (j - 1) + 1 by omega, gridAlpha_div_Δ N hN2] at this; exact this
              have hdb := spec.dBar_bounds hN2 hw
              have hp_pos : (0 : ℝ) < (p : ℝ) := by
                exact_mod_cast (Finset.mem_filter.mp hp).2.1.pos
              have hα_pos : 0 < α (j - 1) := lt_of_lt_of_le (by linarith [hgr.hα0_ge4])
                ((gridAlpha_strictMono hN2 (by linarith)).monotone (Nat.zero_le _))
              have hdp_eq : dBar N (d * p) = dBar N d / (p : ℝ) := by
                unfold dBar; rw [Nat.cast_mul, div_div]
              have hdp_gt1 : 1 < dBar N (d * p) := by
                rw [hdp_eq, one_lt_div hp_pos]
                have hαj_le : α j ≤ α r := (gridAlpha_strictMono hN2 (by linarith)).monotone hjr
                have hp_lt_V : (p : ℝ) < Vbar := lt_of_lt_of_le (lt_of_lt_of_le hpb.2 hαj_le)
                  (hgr.hαr_le_V.trans (Real.rpow_le_self_of_one_le hV_gt1.le
                    ((div_le_one (by linarith)).mpr (by linarith))))
                linarith [hdb.1]
              have hdp_le : dBar N (d * p) ≤ Vbar * (Δgrid N) ^ k / α (j - 1) := by
                rw [hdp_eq]
                exact div_le_div₀ (mul_nonneg (by linarith) (pow_nonneg (Δgrid_pos hN2).le _))
                  hdb.2 hα_pos hpb1
              have hlogα_pos : 0 < Real.log (α (j - 1)) :=
                Real.log_pos (lt_of_lt_of_le (by linarith [hgr.hα0_ge4])
                  ((gridAlpha_strictMono hN2 (by linarith)).monotone (Nat.zero_le _)))
              have hlogp_ge : Real.log (α (j - 1)) ≤ Real.log (p : ℝ) :=
                Real.log_le_log hα_pos hpb1
              have hshi_pos : 0 < s_hi j := lt_of_lt_of_le zero_lt_one (hs_hi_bounds j hj).1
              have hz_le : (dBar N (d * p)) ^ (1 / s_hi j) ≤ (p : ℝ) := by
                rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos (by linarith) _) hp_pos,
                  Real.log_rpow (by linarith), one_div, mul_comm, ← div_eq_mul_inv,
                  div_le_iff₀ hshi_pos]
                have h1 : Real.log (dBar N (d * p)) ≤ Real.log (Vbar * (Δgrid N) ^ k / α (j - 1)) :=
                  Real.log_le_log (by linarith) hdp_le
                have h2 : Real.log (Vbar * (Δgrid N) ^ k / α (j - 1)) = Real.log (α (j - 1)) * s_hi j := by
                  dsimp [s_hi]; field_simp [hlogα_pos.ne']
                have h3 : Real.log (α (j - 1)) * s_hi j ≤ Real.log (p : ℝ) * s_hi j :=
                  mul_le_mul_of_nonneg_right hlogp_ge hshi_pos.le
                linarith
              exact siftCount_antitone_z N (d * p) hz_le
    refine hstep1.trans (Finset.sum_le_sum fun j hj => ?_)
    have hαW := gridAlpha_ge_W_succ hN2 spec (by linarith) hs' j
    have hαsq := gridAlpha_prod_sq_le_Q hN2 spec hs hss' (Finset.mem_Icc.mp hj).2
    have hThj : 0 < Theta N (α j :: spec.Vs) :=
      Theta_cons_pos_of_insert hN2 spec (α j) hαW hαsq (hTh_pos N hN_Th)
    exact Phi_cons_le_of_H_kN (hs_hi_bounds j hj).1 (hs_hi_bounds j hj).2 hN2 hN_ref hEven
      spec hαW hαsq hThj
  have hTheta_ub :
      ∑ j ∈ Finset.Icc 1 r, f (s_hi j) * Theta N (α j :: spec.Vs) ≤
        ((∫ t in (s - 1)..(s' - 1), f t / t) + 7 * ε / 8) * Theta N spec.Vs := by
    have hunfold : ∑ j ∈ Finset.Icc 1 r, f (s_hi j) * Theta N (α j :: spec.Vs) =
        ∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
          ∑ j ∈ Finset.Icc 1 r, ∑ p ∈ primeBand N (α j / Δgrid N) (α j),
            f (s_hi j) * ThetaTerm N (d * p) := by
      have h1 : ∀ j ∈ Finset.Icc 1 r, f (s_hi j) * Theta N (α j :: spec.Vs) =
          ∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
            ∑ p ∈ primeBand N (α j / Δgrid N) (α j), f (s_hi j) * ThetaTerm N (d * p) := fun j hj => by
        rw [Theta_cons_unfold spec (α j) hN2
          (gridAlpha_ge_W_succ hN2 spec (by linarith) hs' j)
          (gridAlpha_prod_sq_le_Q hN2 spec hs hss' (Finset.mem_Icc.mp hj).2), Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => by rw [mul_left_comm, Finset.mul_sum]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => by rw [← Finset.mul_sum]
    rw [hunfold, Theta_eq_sum_ThetaTerm, Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd => ?_
    by_cases hw : sigmaWeight N spec.Vs d = 0
    · simp [hw]
    · rw [← mul_assoc, mul_comm ((∫ t in (s - 1)..(s' - 1), f t / t) + 7 * ε / 8), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (sigmaWeight_nonneg N spec.Vs d)
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      have hdN : d ≤ N := (Finset.mem_Icc.mp hd).2
      have hdBar_ge_N : (N : ℝ) ^ α_w ≤ dBar N d := dBar_ge_W hN2 spec hw
      have hdBar_leN : dBar N d ≤ (N : ℝ) := by
        unfold dBar
        exact (div_le_self (Qlevel_pos hN1).le (by exact_mod_cast hd1)).trans (Qlevel_le_self hN1)
      have hNdvd' : (1 : ℝ) ≤ ε / (32 * M * ((k : ℝ) + 1)) * (N : ℝ) ^ (δ₀ ^ (1 + k) / 10) := by
        have := hNdvd N hN_dvd; rwa [pow_zero] at this
      exact var_upper_per_d_Theta hN2 hs hss' hs' hε hM_pos hδ0 hδ1 hδss' hδM hf_mono hf_bd
        spec hgr hd hw hs_hi_bounds
        (fun g φ hg1 hg2 hφ1 hφ2 =>
          hsum_asymp N d (dBar N d) g φ hN_sum hd1 hdN hdBar_ge_N hdBar_leN hg1 hg2 hφ1 hφ2)
        (hr3 N hN_r3 (α 0) hgr.hα0_ge_N hgr.hα0_mul_le_N) hNdvd'
  linarith

/-- Helper: Step 1 of `sum_siftBand_var_lower`, bounding the grid `Phi` sum by `S_var + E_dvd`. -/
private lemma var_lower_Phi_le_S {k N : ℕ} {s s' δ : ℝ}
    (hN2 : 2 ≤ N) (hs : 2 ≤ s) (hss' : s < s') (hs' : s' ≤ 10)
    (spec : FactorSpec k N) (hgr : GridReady k N spec s s' δ)
    (hs_lo_bounds : ∀ j ∈ Finset.Icc (k + 1) (gridTopIdx N (Qlevel N / spec.Vs.prod) s s'),
      let Vbar := Qlevel N / spec.Vs.prod
      let α := gridAlpha N Vbar s'
      let s_lo := fun j => Real.log (Vbar / α j) / Real.log (α j)
      1 ≤ s_lo j ∧ s_lo j ≤ 10) :
    let Vbar := Qlevel N / spec.Vs.prod
    let α := gridAlpha N Vbar s'
    let r := gridTopIdx N Vbar s s'
    let s_lo := fun j => Real.log (Vbar / α j) / Real.log (α j)
    ∑ j ∈ Finset.Icc (k + 1) r, Phi N (α j :: spec.Vs) (s_lo j) ≤
      (∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
        ∑ p ∈ siftBand N d ((dBar N d) ^ (1 / s')) ((dBar N d) ^ (1 / s)),
          siftCount N (d * p) (p : ℝ)) +
      (∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
        ∑ p ∈ (primeBand N (α k) (α r)).filter (fun p => p ∣ d),
          siftCount N (d * p) (p : ℝ)) := by
  intro Vbar α r s_lo
  have hV_gt1 : 1 < Vbar := hgr.hV_gt1
  have hr_ge : k + 2 ≤ r := hgr.hr_ge
  have hk1_le_r : k + 1 ≤ r := by omega
  have hlhs_eq : ∑ j ∈ Finset.Icc (k + 1) r, Phi N (α j :: spec.Vs) (s_lo j) =
      ∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
        ∑ j ∈ Finset.Icc (k + 1) r, ∑ p ∈ primeBand N (α j / Δgrid N) (α j),
          siftCount N (d * p) ((dBar N (d * p)) ^ (1 / s_lo j)) := by
    have h1 : ∀ j ∈ Finset.Icc (k + 1) r, Phi N (α j :: spec.Vs) (s_lo j) =
        ∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
          ∑ p ∈ primeBand N (α j / Δgrid N) (α j),
            siftCount N (d * p) ((dBar N (d * p)) ^ (1 / s_lo j)) := fun j hj =>
      Phi_cons_unfold spec (α j) (s_lo j) hN2
        (gridAlpha_ge_W_succ hN2 spec (by linarith) hs' j)
        (gridAlpha_prod_sq_le_Q hN2 spec hs hss' (Finset.mem_Icc.mp hj).2)
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => by rw [← Finset.mul_sum]
  rw [hlhs_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun d _ => ?_
  by_cases hw : sigmaWeight N spec.Vs d = 0
  · simp [hw]
  · rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (sigmaWeight_nonneg N spec.Vs d)
    obtain ⟨_, hd_αk, _, hαr_d, _⟩ := grid_dBar_bands hN2 hs hss' spec hgr hw
    have hsub : siftBand N d (α k) (α r) ⊆
        siftBand N d ((dBar N d) ^ (1 / s')) ((dBar N d) ^ (1 / s)) := fun p hp => by
      rcases mem_siftBand.mp hp with ⟨a, b, c, d1, d2⟩
      exact mem_siftBand.mpr ⟨a, b, c, hd_αk.trans d1, lt_of_lt_of_le d2 hαr_d⟩
    have hstep1 : ∑ j ∈ Finset.Icc (k + 1) r, ∑ p ∈ primeBand N (α j / Δgrid N) (α j),
          siftCount N (d * p) ((dBar N (d * p)) ^ (1 / s_lo j)) ≤
        ∑ j ∈ Finset.Icc (k + 1) r, ∑ p ∈ primeBand N (α j / Δgrid N) (α j),
          siftCount N (d * p) (p : ℝ) := by
      refine Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun p hp => ?_
      have hpb := (Finset.mem_filter.mp hp).2.2.2.2
      have hdb := spec.dBar_bounds hN2 hw
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.1.pos
      have hαj_gt1 : 1 < α j := lt_of_lt_of_le (by linarith [hgr.hα0_ge4])
        ((gridAlpha_strictMono hN2 (by linarith)).monotone (Nat.zero_le j))
      have hdp_eq : dBar N (d * p) = dBar N d / (p : ℝ) := by
        unfold dBar; rw [Nat.cast_mul, div_div]
      have hdp_ge : Vbar / α j ≤ dBar N (d * p) := by
        rw [hdp_eq]; exact div_le_div₀ (by linarith [hdb.1]) hdb.1 hp_pos hpb.2.le
      have hslo_pos : 0 < s_lo j := lt_of_lt_of_le zero_lt_one (hs_lo_bounds j hj).1
      have hlogα_pos : 0 < Real.log (α j) := Real.log_pos hαj_gt1
      have hdp_pos : 0 < dBar N (d * p) := lt_of_lt_of_le (div_pos (by linarith) (by linarith)) hdp_ge
      have hp_le_z : (p : ℝ) ≤ (dBar N (d * p)) ^ (1 / s_lo j) := by
        rw [← Real.log_le_log_iff hp_pos (Real.rpow_pos_of_pos hdp_pos _),
          Real.log_rpow hdp_pos, one_div, mul_comm, ← div_eq_mul_inv, le_div_iff₀ hslo_pos]
        have h1 : Real.log (p : ℝ) ≤ Real.log (α j) := Real.log_le_log hp_pos hpb.2.le
        have h2 : Real.log (α j) * s_lo j = Real.log (Vbar / α j) := by
          dsimp [s_lo]; field_simp [hlogα_pos.ne']
        have h3 : Real.log (Vbar / α j) ≤ Real.log (dBar N (d * p)) :=
          Real.log_le_log (div_pos (by linarith) (by linarith)) hdp_ge
        have h4 := mul_le_mul_of_nonneg_right h1 hslo_pos.le
        linarith
      exact siftCount_antitone_z N (d * p) hp_le_z
    refine hstep1.trans ?_
    rw [sum_grid_primeBand_eq hN2 (by linarith) (by omega : 1 ≤ k + 1) hk1_le_r,
      Nat.add_sub_cancel, primeBand_split_dvd hgr.hαr_le_N]
    exact add_le_add
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => siftCount_nonneg _ _ _) le_rfl

/-- Helper: per-`d` lower bound in `sum_siftBand_var_lower`. -/
private lemma var_lower_per_d_Theta {k N d : ℕ} {s s' ε M δ : ℝ}
    {g : ℝ → ℝ}
    (hN2 : 2 ≤ N) (hs : 2 ≤ s) (hss' : s < s') (hs' : s' ≤ 10)
    (hε : 0 < ε) (hM_pos : 0 < M)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4) (hδss' : δ ≤ ((s' - 1) - (s - 1)) / 2)
    (hδM : 10 * M * δ ≤ ε / 4)
    (hg_mono : MonotoneOn g (Set.Icc 1 10))
    (hg_bd : ∀ t ∈ Set.Icc (1 : ℝ) 10, 0 ≤ g t ∧ g t ≤ M)
    (spec : FactorSpec k N) (hgr : GridReady k N spec s s' δ)
    (hd : d ∈ Finset.Icc 1 N) (hw : sigmaWeight N spec.Vs d ≠ 0)
    (hs_lo_bounds : ∀ j ∈ Finset.Icc (k + 1) (gridTopIdx N (Qlevel N / spec.Vs.prod) s s'),
      let Vbar := Qlevel N / spec.Vs.prod
      let α := gridAlpha N Vbar s'
      let s_lo := fun j => Real.log (Vbar / α j) / Real.log (α j)
      1 ≤ s_lo j ∧ s_lo j ≤ 10)
    (hsum_d : ∀ g_fn φ : ℝ → ℝ,
      AntitoneOn g_fn (Set.Icc (1 / s') (1 / s)) →
      (∀ t ∈ Set.Icc (1 / s') (1 / s), 0 ≤ g_fn t ∧ g_fn t ≤ M) →
      MonotoneOn φ (Set.Icc (1 / s') (1 / s)) →
      (∀ t ∈ Set.Icc (1 / s') (1 / s), 0 ≤ φ t ∧ φ t ≤ 2) →
      |∑ p ∈ siftBand N d ((dBar N d) ^ (1 / s')) ((dBar N d) ^ (1 / s)),
          g_fn (Real.log (p : ℝ) / Real.log (dBar N d)) *
            φ (Real.log (p : ℝ) / Real.log (dBar N d)) / ((p : ℝ) - 2) -
        ∫ t in (1 / s')..(1 / s), g_fn t * φ t / t| ≤ ε / 4)
    (hstrip_r3 : ∑ p ∈ (Finset.Ico (Nat.ceil (gridAlpha N (Qlevel N / spec.Vs.prod) s' 0))
        (Nat.ceil (gridAlpha N (Qlevel N / spec.Vs.prod) s' 0 * (Δgrid N) ^ k))).filter Nat.Prime,
        (1 : ℝ) / (p : ℝ) ≤ (ε / (32 * M)) / (Real.log (N : ℝ)) ^ 2)
    (hstrip_r1 : ∑ p ∈ (Finset.Ico
        (Nat.ceil (gridAlpha N (Qlevel N / spec.Vs.prod) s' (gridTopIdx N (Qlevel N / spec.Vs.prod) s s')))
        (Nat.ceil (gridAlpha N (Qlevel N / spec.Vs.prod) s' (gridTopIdx N (Qlevel N / spec.Vs.prod) s s') *
          (Δgrid N) ^ (k + 1)))).filter Nat.Prime,
        (1 : ℝ) / (p : ℝ) ≤ (ε / (32 * M)) / (Real.log (N : ℝ)) ^ 2) :
    let Vbar := Qlevel N / spec.Vs.prod
    let α := gridAlpha N Vbar s'
    let r := gridTopIdx N Vbar s s'
    let s_lo := fun j => Real.log (Vbar / α j) / Real.log (α j)
    ((∫ t in (s - 1)..(s' - 1), g t / t) - 7 * ε / 8) * ThetaTerm N d ≤
      ∑ j ∈ Finset.Icc (k + 1) r, ∑ p ∈ primeBand N (α j / Δgrid N) (α j),
        g (s_lo j) * ThetaTerm N (d * p) := by
  intro Vbar α r s_lo
  have hV_gt1 : 1 < Vbar := hgr.hV_gt1
  have hlogV_pos : 0 < Real.log Vbar := Real.log_pos hV_gt1
  have hlogΔ_pos : 0 < Real.log (Δgrid N) := Real.log_pos (Δgrid_gt_one hN2)
  have hr_ge : k + 2 ≤ r := hgr.hr_ge
  have hk1_le_r : k + 1 ≤ r := by omega
  obtain ⟨hα0_d, hd_αk, hαk_r, hαr_d, hd_hi⟩ := grid_dBar_bands hN2 hs hss' spec hgr hw
  have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
  have hdb := spec.dBar_bounds hN2 hw
  have hdBar_gt1 : 1 < dBar N d := lt_of_lt_of_le hV_gt1 hdb.1
  have hlogdBar_pos : 0 < Real.log (dBar N d) := Real.log_pos hdBar_gt1
  have hT_nn : 0 ≤ ThetaTerm N d := ThetaTerm_nonneg hN2 spec hw
  have hinv_s'_pos : 0 < 1 / s' := div_pos one_pos (by linarith)
  set h_p : ℕ → ℝ := fun p =>
    if p ∣ d then 0 else g (max 1 (Real.log (dBar N d) / Real.log (p : ℝ) - 1 - δ)) * ThetaTerm N (d * p)
  have hpw_hp : ∑ p ∈ siftBand N d (α k) (α r), h_p p ≤
      ∑ j ∈ Finset.Icc (k + 1) r, ∑ p ∈ primeBand N (α j / Δgrid N) (α j),
        g (s_lo j) * ThetaTerm N (d * p) := by
    have h1 : ∑ p ∈ siftBand N d (α k) (α r), h_p p =
        ∑ p ∈ primeBand N (α k) (α r), h_p p := by
      rw [primeBand_split_dvd hgr.hαr_le_N h_p]
      have h0 : ∑ p ∈ (primeBand N (α k) (α r)).filter (fun p => p ∣ d), h_p p = 0 :=
        Finset.sum_eq_zero fun p hp => by simp [h_p, (Finset.mem_filter.mp hp).2]
      linarith
    rw [h1, ← Nat.add_sub_cancel k 1,
      ← sum_grid_primeBand_eq hN2 (by linarith) (by omega : 1 ≤ k + 1) hk1_le_r h_p]
    refine Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun p hp => ?_
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hjr⟩
    rcases Finset.mem_filter.mp hp with ⟨_, hpP, _, _, hplo, hphi⟩
    have hplo' : α (j - 1) ≤ (p : ℝ) := by
      have := hplo; dsimp only [α] at this ⊢
      rw [show j = (j - 1) + 1 by omega, gridAlpha_div_Δ N hN2] at this; exact this
    have hαj_le : α j ≤ α r := (gridAlpha_strictMono hN2 (by linarith)).monotone hjr
    have hdp_gt1 : 1 < dBar N (d * p) := by
      unfold dBar; rw [Nat.cast_mul, ← div_div, one_lt_div (by exact_mod_cast hpP.pos)]
      have hp_lt_V : (p : ℝ) < Vbar := lt_of_lt_of_le (lt_of_lt_of_le hphi hαj_le)
        (hgr.hαr_le_V.trans (Real.rpow_le_self_of_one_le hV_gt1.le
          ((div_le_one (by linarith)).mpr (by linarith))))
      have : dBar N d = Qlevel N / (d : ℝ) := rfl
      linarith [hdb.1]
    have hTdp_nn : 0 ≤ ThetaTerm N (d * p) := by
      unfold ThetaTerm
      have := PrimeBV.li2_nonneg (N : ℝ)
      have := (ChenCore.singularFactor_pos N (d * p)).le
      have := Real.log_pos hdp_gt1
      positivity
    dsimp only [h_p]
    by_cases hpd : p ∣ d
    · simp only [hpd, ↓reduceIte]
      exact mul_nonneg (hg_bd (s_lo j) (hs_lo_bounds j hj)).1 hTdp_nn
    · simp only [hpd, ↓reduceIte]
      refine mul_le_mul_of_nonneg_right ?_ hTdp_nn
      have hα_gt1 : 1 < α (j - 1) := lt_of_lt_of_le (by linarith [hgr.hα0_ge4])
        ((gridAlpha_strictMono hN2 (by linarith)).monotone (Nat.zero_le _))
      have hαj_gt1 : 1 < α j := lt_of_lt_of_le hα_gt1
        ((gridAlpha_strictMono hN2 (by linarith)).monotone (by omega : j - 1 ≤ j))
      have hlogα_pos : 0 < Real.log (α (j - 1)) := Real.log_pos hα_gt1
      have hlogα_ge : Real.log Vbar / s' ≤ Real.log (α (j - 1)) := by
        calc Real.log Vbar / s' = Real.log (α 0) := by
              dsimp only [α]; rw [gridAlpha_zero, Real.log_rpow (by linarith)]; ring
          _ ≤ Real.log (α (j - 1)) := Real.log_le_log (by linarith [hgr.hα0_ge4])
              ((gridAlpha_strictMono hN2 (by linarith)).monotone (Nat.zero_le _))
      have hlogαj_eq : Real.log (α j) = Real.log (α (j - 1)) + Real.log (Δgrid N) := by
        dsimp only [α]
        conv_lhs => rw [show j = (j - 1) + 1 by omega]
        rw [gridAlpha_succ, Real.log_mul (by linarith) (Δgrid_pos hN2).ne']
      have hslo_eq : s_lo j = Real.log Vbar / (Real.log (α (j - 1)) + Real.log (Δgrid N)) - 1 := by
        dsimp [s_lo]
        rw [Real.log_div (by linarith) (by linarith), sub_div,
          div_self (Real.log_pos hαj_gt1).ne', hlogαj_eq]
      have hstar_le : Real.log (dBar N d) / Real.log (p : ℝ) - 1 ≤
          (Real.log Vbar + (k : ℝ) * Real.log (Δgrid N)) / Real.log (α (j - 1)) - 1 := by
        have hnum : Real.log (dBar N d) ≤ Real.log Vbar + (k : ℝ) * Real.log (Δgrid N) := by
          have h1 := Real.log_le_log (by linarith) hdb.2
          rwa [Real.log_mul (by linarith) (pow_pos (Δgrid_pos hN2) k).ne', Real.log_pow] at h1
        have hden : Real.log (α (j - 1)) ≤ Real.log (p : ℝ) := Real.log_le_log (by linarith) hplo'
        have := div_le_div₀ (add_nonneg hlogV_pos.le (mul_nonneg (Nat.cast_nonneg k) hlogΔ_pos.le))
          hnum hlogα_pos hden
        linarith
      have hgap := s_gap_le_delta hlogV_pos hlogα_ge hlogΔ_pos.le (by linarith) hs' hgr.hlog_ratio
      have hle_slo : max 1 (Real.log (dBar N d) / Real.log (p : ℝ) - 1 - δ) ≤ s_lo j :=
        max_le (hs_lo_bounds j hj).1 (by linarith)
      exact hg_mono ⟨le_max_left _ _, hle_slo.trans (hs_lo_bounds j hj).2⟩ (hs_lo_bounds j hj) hle_slo
  set g_fn : ℝ → ℝ := fun u => g (max 1 (1 / u - 1 - δ))
  set φ_fn : ℝ → ℝ := fun u => 1 / (1 - u)
  have hhp_eq_sift : ∀ a b : ℝ, (dBar N d) ^ (1 / s') ≤ a → a ≤ b → b ≤ (dBar N d) ^ (1 / s) →
      ∑ p ∈ siftBand N d a b, h_p p =
        ThetaTerm N d * ∑ p ∈ siftBand N d a b,
          g_fn (Real.log (p : ℝ) / Real.log (dBar N d)) *
            φ_fn (Real.log (p : ℝ) / Real.log (dBar N d)) / ((p : ℝ) - 2) := fun a b _ _ hb => by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rcases mem_siftBand.mp hp with ⟨hpP, hp2, hpnd, _, hhi⟩
    have hndd : ¬ p ∣ d := fun h => hpnd (dvd_mul_of_dvd_right h N)
    have hdp_gt1 : 1 < dBar N (d * p) := by
      unfold dBar; rw [Nat.cast_mul, ← div_div, one_lt_div (by exact_mod_cast hpP.pos)]
      have hp_lt_d : (p : ℝ) < dBar N d := lt_of_lt_of_le (lt_of_lt_of_le hhi hb)
        (Real.rpow_le_self_of_one_le hdBar_gt1.le ((div_le_one (by linarith)).mpr (by linarith)))
      have : dBar N d = Qlevel N / (d : ℝ) := rfl
      linarith
    have hT_eq := ThetaTerm_mul_prime_eq hN2 hd1 hpP hp2 hpnd hdp_gt1
    simp only [h_p, hndd, ↓reduceIte, g_fn, φ_fn, hT_eq]
    rw [one_div_div]; simp only [div_eq_mul_inv, mul_inv]; ring
  have hfull_split :
      ∑ p ∈ siftBand N d ((dBar N d) ^ (1 / s')) ((dBar N d) ^ (1 / s)), h_p p =
        (∑ p ∈ siftBand N d ((dBar N d) ^ (1 / s')) (α k), h_p p) +
        (∑ p ∈ siftBand N d (α k) (α r), h_p p) +
        (∑ p ∈ siftBand N d (α r) ((dBar N d) ^ (1 / s)), h_p p) := by
    rw [siftBand_union N d hd_αk (hαk_r.trans hαr_d), Finset.sum_union (siftBand_disjoint N d _ _ _),
      siftBand_union N d hαk_r hαr_d, Finset.sum_union (siftBand_disjoint N d _ _ _), add_assoc]
  have hstrip_bound : ∀ a b Y : ℝ, ∀ m : ℕ, (dBar N d) ^ (1 / s') ≤ a → a ≤ b →
      b ≤ (dBar N d) ^ (1 / s) → Y ≤ a → b ≤ Y * (Δgrid N) ^ m →
      (∑ p ∈ (Finset.Ico (Nat.ceil Y) (Nat.ceil (Y * (Δgrid N) ^ m))).filter Nat.Prime,
        (1 : ℝ) / (p : ℝ)) ≤ (ε / (32 * M)) / (Real.log (N : ℝ)) ^ 2 →
      ∑ p ∈ siftBand N d a b, h_p p ≤ (ε / 8) * ThetaTerm N d := by
    intro a b Y m ha hab hb hYa hbY hst
    rw [hhp_eq_sift a b ha hab hb]
    have hsub : siftBand N d a b ⊆
        (Finset.Ico (Nat.ceil Y) (Nat.ceil (Y * (Δgrid N) ^ m))).filter Nat.Prime := fun p hp => by
      rcases mem_siftBand.mp hp with ⟨hpP, _, _, hlo, hhi⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr
        ⟨Nat.ceil_le.mpr (hYa.trans hlo), Nat.lt_ceil.mpr (lt_of_lt_of_le hhi hbY)⟩, hpP⟩
    have hsum_le : ∑ p ∈ siftBand N d a b,
          g_fn (Real.log (p : ℝ) / Real.log (dBar N d)) *
            φ_fn (Real.log (p : ℝ) / Real.log (dBar N d)) / ((p : ℝ) - 2) ≤
        4 * M * ∑ p ∈ siftBand N d a b, (1 : ℝ) / (p : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp => ?_
      rcases mem_siftBand.mp hp with ⟨_, _, _, hlo, hhi⟩
      have hp4 : (4 : ℝ) ≤ (p : ℝ) := hgr.hα0_ge4.trans (hα0_d.trans (ha.trans hlo))
      have hu_hi : Real.log (p : ℝ) / Real.log (dBar N d) ≤ 1 / s := by
        rw [div_le_iff₀ hlogdBar_pos]
        have := Real.log_le_log (by linarith) (hhi.le.trans hb)
        rw [Real.log_rpow (by linarith)] at this; linarith
      have hu_lo : 1 / s' ≤ Real.log (p : ℝ) / Real.log (dBar N d) := by
        rw [le_div_iff₀ hlogdBar_pos]
        have := Real.log_le_log (Real.rpow_pos_of_pos (by linarith) _) (ha.trans hlo)
        rw [Real.log_rpow (by linarith)] at this; linarith
      have h1u : 1 / (Real.log (p : ℝ) / Real.log (dBar N d)) ≤ s' := by
        rw [one_div_div, div_le_iff₀ (Real.log_pos (by linarith))]
        have := (le_div_iff₀ hlogdBar_pos).mp hu_lo
        have := mul_le_mul_of_nonneg_left this (by linarith : 0 ≤ s')
        rwa [← mul_assoc, mul_one_div_cancel (by linarith : s' ≠ 0), one_mul] at this
      have hgu := hg_bd (max 1 (1 / (Real.log (p : ℝ) / Real.log (dBar N d)) - 1 - δ))
        ⟨le_max_left _ _, max_le (by norm_num) (by linarith)⟩
      have hu_half : Real.log (p : ℝ) / Real.log (dBar N d) ≤ 1 / 2 :=
        hu_hi.trans (one_div_le_one_div_of_le (by norm_num) hs)
      have hφ_le2 : φ_fn (Real.log (p : ℝ) / Real.log (dBar N d)) ≤ 2 := by
        dsimp [φ_fn]; rw [div_le_iff₀ (by linarith)]; linarith
      have hφ_nn : 0 ≤ φ_fn (Real.log (p : ℝ) / Real.log (dBar N d)) :=
        div_nonneg zero_le_one (by linarith)
      have hp2_inv : 1 / ((p : ℝ) - 2) ≤ 2 / (p : ℝ) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
      calc g_fn (Real.log (p : ℝ) / Real.log (dBar N d)) *
            φ_fn (Real.log (p : ℝ) / Real.log (dBar N d)) / ((p : ℝ) - 2)
          ≤ (M * 2) * (2 / (p : ℝ)) := by
            rw [div_eq_mul_inv, ← one_div]
            exact mul_le_mul (mul_le_mul hgu.2 hφ_le2 hφ_nn hM_pos.le) hp2_inv
              (div_nonneg zero_le_one (by linarith)) (mul_nonneg hM_pos.le (by norm_num))
        _ = 4 * M * ((1 : ℝ) / (p : ℝ)) := by ring
    have hlog1 : (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ 2 := by nlinarith only [hgr.hlogN_ge4]
    calc ThetaTerm N d * ∑ p ∈ siftBand N d a b,
          g_fn (Real.log (p : ℝ) / Real.log (dBar N d)) *
            φ_fn (Real.log (p : ℝ) / Real.log (dBar N d)) / ((p : ℝ) - 2)
        ≤ ThetaTerm N d * (4 * M * ((ε / (32 * M)) / (Real.log (N : ℝ)) ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (hsum_le.trans (mul_le_mul_of_nonneg_left
              ((Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans hst)
              (by positivity))) hT_nn
      _ ≤ ThetaTerm N d * (4 * M * (ε / (32 * M))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (div_le_self (by positivity) hlog1) (by positivity)) hT_nn
      _ = (ε / 8) * ThetaTerm N d := by field_simp [hM_pos.ne']; ring
  have hstrip_lo : ∑ p ∈ siftBand N d ((dBar N d) ^ (1 / s')) (α k), h_p p ≤ (ε / 8) * ThetaTerm N d :=
    hstrip_bound _ _ (α 0) k le_rfl hd_αk (hαk_r.trans hαr_d) hα0_d
      (by simp [α, gridAlpha]) hstrip_r3
  have hstrip_hi : ∑ p ∈ siftBand N d (α r) ((dBar N d) ^ (1 / s)), h_p p ≤ (ε / 8) * ThetaTerm N d :=
    hstrip_bound _ _ (α r) (k + 1) (hd_αk.trans hαk_r) hαr_d le_rfl le_rfl hd_hi hstrip_r1
  have hmain_ge : ((∫ t in (s - 1)..(s' - 1), g t / t) - ε / 2) * ThetaTerm N d ≤
      ∑ p ∈ siftBand N d ((dBar N d) ^ (1 / s')) ((dBar N d) ^ (1 / s)), h_p p := by
    rw [hhp_eq_sift _ _ le_rfl (hd_αk.trans (hαk_r.trans hαr_d)) le_rfl]
    have hmem : ∀ u ∈ Set.Icc (1 / s') (1 / s), max 1 (1 / u - 1 - δ) ∈ Set.Icc (1 : ℝ) 10 := fun u hu => by
      have hu_pos : 0 < u := lt_of_lt_of_le hinv_s'_pos hu.1
      have hb : 1 / u ≤ s' := (div_le_iff₀ hu_pos).mpr (by
        have := mul_le_mul_of_nonneg_left hu.1 (by linarith : 0 ≤ s')
        rwa [mul_one_div_cancel (by linarith : s' ≠ 0)] at this)
      exact ⟨le_max_left _ _, max_le (by norm_num) (by linarith)⟩
    have hg_anti : AntitoneOn g_fn (Set.Icc (1 / s') (1 / s)) := fun u₁ hu₁ u₂ hu₂ h12 => by
      have hu₁_pos : 0 < u₁ := lt_of_lt_of_le hinv_s'_pos hu₁.1
      have h1 : 1 / u₂ ≤ 1 / u₁ := one_div_le_one_div_of_le hu₁_pos h12
      exact hg_mono (hmem u₂ hu₂) (hmem u₁ hu₁) (max_le_max_left 1 (by linarith))
    have hg_fn_bd : ∀ u ∈ Set.Icc (1 / s') (1 / s), 0 ≤ g_fn u ∧ g_fn u ≤ M := fun u hu =>
      hg_bd _ (hmem u hu)
    have hφ_mono : MonotoneOn φ_fn (Set.Icc (1 / s') (1 / s)) := fun u₁ _ u₂ hu₂ h12 => by
      have h2 : u₂ ≤ 1 / 2 := hu₂.2.trans (one_div_le_one_div_of_le (by norm_num) hs)
      exact one_div_le_one_div_of_le (by linarith) (by linarith)
    have hφ_bd : ∀ u ∈ Set.Icc (1 / s') (1 / s), 0 ≤ φ_fn u ∧ φ_fn u ≤ 2 := fun u hu => by
      have h2 : u ≤ 1 / 2 := hu.2.trans (one_div_le_one_div_of_le (by norm_num) hs)
      exact ⟨div_nonneg zero_le_one (by linarith), by dsimp [φ_fn]; rw [div_le_iff₀ (by linarith)]; linarith⟩
    have hasymp := (abs_le.mp (hsum_d g_fn φ_fn hg_anti hg_fn_bd hφ_mono hφ_bd)).1
    have hint_sub : ∫ u in (1 / s')..(1 / s), g_fn u * φ_fn u / u =
        ∫ t in (s - 1)..(s' - 1), g (max 1 (t - δ)) / t := by
      have hcongr : ∫ u in (1 / s')..(1 / s), g_fn u * φ_fn u / u =
          ∫ u in (1 / s')..(1 / s), g (max 1 (1 / u - 1 - δ)) / (u * (1 - u)) :=
        intervalIntegral.integral_congr fun u _ => by
          dsimp [g_fn, φ_fn]; simp only [div_eq_mul_inv, mul_inv]; ring
      rw [hcongr]
      exact integral_inv_sub_one_eq hs hss' (fun t => g (max 1 (t - δ)))
    have hshift := integral_shift_sub_max_div_ge (a := s - 1) (b := s' - 1) (by linarith)
      (by linarith) (by linarith) hδ0 hδ1 hδss' hg_mono hg_bd
    have hge : (∫ t in (s - 1)..(s' - 1), g t / t) - ε / 2 ≤
        ∑ p ∈ siftBand N d ((dBar N d) ^ (1 / s')) ((dBar N d) ^ (1 / s)),
          g_fn (Real.log (p : ℝ) / Real.log (dBar N d)) *
            φ_fn (Real.log (p : ℝ) / Real.log (dBar N d)) / ((p : ℝ) - 2) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hge hT_nn
    linarith
  have hεT : 0 ≤ ε * ThetaTerm N d := mul_nonneg hε.le hT_nn
  linarith only [hpw_hp, hfull_split, hstrip_lo, hstrip_hi, hmain_ge, hεT]

/-- Lower bound on the Buchstab 1-prime sum `S(N, spec, s, s')` via `h_{k+1, N₀_ref}`. -/
theorem sum_siftBand_var_lower (k N₀_ref : ℕ) {s s' ε : ℝ}
    (hs : 2 ≤ s) (hss' : s < s') (hs' : s' ≤ 10) (hε : 0 < ε) :
    ∃ N₁ : ℕ, 4 ≤ N₁ ∧ ∀ N : ℕ, N₁ ≤ N → Even N → ∀ spec : FactorSpec k N,
      ((∫ t in (s - 1)..(s' - 1), (a_sieve t + h_kN (k + 1) N₀_ref t) / t) - ε) *
          Theta N spec.Vs ≤
        ∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
          ∑ p ∈ siftBand N d ((dBar N d) ^ (1 / s')) ((dBar N d) ^ (1 / s)),
            siftCount N (d * p) (p : ℝ) := by
  set g : ℝ → ℝ := fun t => a_sieve t + h_kN (k + 1) N₀_ref t
  have hg_mono : MonotoneOn g (Set.Icc 1 10) := a_add_h_kN_monotoneOn (k + 1) N₀_ref
  set M : ℝ := g 10 + 1
  have hg_bd : ∀ t ∈ Set.Icc (1 : ℝ) 10, 0 ≤ g t ∧ g t ≤ M := fun t ht =>
    ⟨a_add_h_kN_nonneg (k + 1) N₀_ref t,
      (hg_mono ht ⟨by norm_num, le_rfl⟩ ht.2).trans (by dsimp [M]; linarith)⟩
  have hM_pos : 0 < M := lt_of_le_of_lt (a_add_h_kN_nonneg (k + 1) N₀_ref 10) (by dsimp [M]; linarith)
  set δ : ℝ := min (min (1 / 4) ((s' - s) / 2)) (ε / (40 * M))
  have hδ0 : 0 < δ := lt_min (lt_min (by norm_num) (by linarith)) (by positivity)
  have hδ1 : δ ≤ 1 / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hδss' : δ ≤ ((s' - 1) - (s - 1)) / 2 := by
    have : δ ≤ (s' - s) / 2 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hδM : 10 * M * δ ≤ ε / 4 := by
    have h1 : δ ≤ ε / (40 * M) := min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 10 * M)
    have h3 : 10 * M * (ε / (40 * M)) = ε / 4 := by field_simp [hM_pos.ne']; ring
    linarith
  set α_w : ℝ := δ₀ ^ (1 + k)
  have hαw_pos : 0 < α_w := pow_pos δ₀_pos _
  set α_p : ℝ := α_w / 10
  have hαp_pos : 0 < α_p := by dsimp [α_p]; positivity
  obtain ⟨N_Th, hNTh4, hTh_pos⟩ := Theta_pos_of_lower (k + 1)
  obtain ⟨N_sum, _, hsum_asymp⟩ := prime_weighted_sum_asymp_anti_mul_mono
    (α := α_w) (a := 1 / s') (b := 1 / s) (Mg := M) (Mφ := 2) (ε := ε / 4)
    hαw_pos (div_pos one_pos (by linarith)) (one_div_lt_one_div_of_lt (by linarith) hss')
    ((div_le_one (by linarith)).mpr (by linarith)) hM_pos.le (by norm_num) (by positivity)
  obtain ⟨N_r1, _, hr1⟩ := thin_strip_prime_recip_le hαp_pos (k + 1) (ε := ε / (32 * M)) (by positivity)
  obtain ⟨N_r3, _, hr3⟩ := thin_strip_prime_recip_le hαp_pos k (ε := ε / (32 * M)) (by positivity)
  obtain ⟨N_dvd, _, hNdvd⟩ := SieveDirect.exists_nat_log_pow_le_rpow
    (c := ε / (8 * ((k : ℝ) + 1))) (α := α_p) (by positivity) hαp_pos 2
  obtain ⟨N_grid, _, hgrid⟩ := exists_gridReady k hs hss' hs' hδ0 hδ1
  set N₁ : ℕ := max (max N₀_ref N_Th) (max (max N_sum N_r1) (max (max N_r3 N_dvd) N_grid))
  refine ⟨N₁, le_trans hNTh4 ((le_max_right _ _).trans (le_max_left _ _)), fun N hN hEven spec => ?_⟩
  have hN_ref : N₀_ref ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hN_Th : N_Th ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hN_sum : N_sum ≤ N := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hN
  have hN_r1 : N_r1 ≤ N := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hN
  have hN_r3 : N_r3 ≤ N :=
    ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hN
  have hN_dvd : N_dvd ≤ N :=
    ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hN
  have hN_grid : N_grid ≤ N := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hN
  have hN4 : 4 ≤ N := hNTh4.trans hN_Th
  have hN1 : 1 ≤ N := by omega
  have hN2 : 2 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hgr := hgrid N hN_grid spec
  set Vbar : ℝ := Qlevel N / spec.Vs.prod
  set α : ℕ → ℝ := gridAlpha N Vbar s'
  set r : ℕ := gridTopIdx N Vbar s s'
  have hV_gt1 : 1 < Vbar := hgr.hV_gt1
  have hαk_ge_N : (N : ℝ) ^ α_p ≤ α k :=
    hgr.hα0_ge_N.trans ((gridAlpha_strictMono hN2 (by linarith)).monotone (Nat.zero_le k))
  set s_lo : ℕ → ℝ := fun j => Real.log (Vbar / α j) / Real.log (α j)
  have hs_lo_bounds : ∀ j ∈ Finset.Icc (k + 1) r, 1 ≤ s_lo j ∧ s_lo j ≤ 10 := fun j hj => by
    rcases Finset.mem_Icc.mp hj with ⟨_, hjr⟩
    have hα_ge : α 0 ≤ α j := (gridAlpha_strictMono hN2 (by linarith)).monotone (Nat.zero_le j)
    have hα_le : α j ≤ α r := (gridAlpha_strictMono hN2 (by linarith)).monotone hjr
    have hα_gt1 : 1 < α j := by linarith [hgr.hα0_ge4]
    have hlogα_pos : 0 < Real.log (α j) := Real.log_pos hα_gt1
    have hlogα_ge : Real.log Vbar / s' ≤ Real.log (α j) := by
      calc Real.log Vbar / s' = Real.log (α 0) := by
            dsimp only [α]; rw [gridAlpha_zero, Real.log_rpow (by linarith)]; ring
        _ ≤ Real.log (α j) := Real.log_le_log (by linarith [hgr.hα0_ge4]) hα_ge
    constructor
    · dsimp [s_lo]; rw [one_le_div hlogα_pos]
      refine Real.log_le_log (by linarith) ?_
      rw [le_div_iff₀ (by linarith), ← sq]
      exact (pow_le_pow_left₀ (by linarith) hα_le 2).trans hgr.hαr_sq_le_V
    · dsimp [s_lo]
      rw [Real.log_div (by linarith) (by linarith), sub_div, div_self hlogα_pos.ne']
      have h1 : Real.log Vbar / Real.log (α j) ≤ s' :=
        (div_le_iff₀ hlogα_pos).mpr (by
          have := mul_le_mul_of_nonneg_left hlogα_ge (by linarith : 0 ≤ s')
          rwa [mul_div_cancel₀ _ (by linarith : s' ≠ 0)] at this)
      linarith
  set E_dvd : ℝ := ∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
    ∑ p ∈ (primeBand N (α k) (α r)).filter (fun p => p ∣ d), siftCount N (d * p) (p : ℝ)
  have hEdvd_le : E_dvd ≤ (ε / 8) * Theta N spec.Vs := by
    rw [Theta_eq_sum_ThetaTerm, Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd => ?_
    by_cases hw : sigmaWeight N spec.Vs d = 0
    · simp [hw]
    · rw [← mul_assoc, mul_comm (ε / 8), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (sigmaWeight_nonneg N spec.Vs d)
      have h1 := sum_dvd_siftCount_le_ThetaTerm (hi := α r) hN4 spec hd hw hαk_ge_N (fun p => (p : ℝ))
      have h2 := hNdvd N hN_dvd
      have hNα_pos : 0 < (N : ℝ) ^ α_p := Real.rpow_pos_of_pos hNpos α_p
      have h3 : (k : ℝ) * (Real.log (N : ℝ)) ^ 2 / (N : ℝ) ^ α_p ≤ ε / 8 := by
        rw [div_le_iff₀ hNα_pos]
        have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (k : ℝ) + 1)
        have hid : ((k : ℝ) + 1) * (ε / (8 * ((k : ℝ) + 1)) * (N : ℝ) ^ α_p) = (ε / 8) * (N : ℝ) ^ α_p := by
          field_simp [(show (k : ℝ) + 1 ≠ 0 by positivity)]
        have h5 : (k : ℝ) * (Real.log (N : ℝ)) ^ 2 ≤ ((k : ℝ) + 1) * (Real.log (N : ℝ)) ^ 2 := by
          nlinarith only [sq_nonneg (Real.log (N : ℝ))]
        linarith
      exact h1.trans (mul_le_mul_of_nonneg_right h3 (ThetaTerm_nonneg hN2 spec hw))
  have hPhi_le_S := var_lower_Phi_le_S hN2 hs hss' hs' spec hgr hs_lo_bounds
  have hTheta_lb :
      ((∫ t in (s - 1)..(s' - 1), g t / t) - 7 * ε / 8) * Theta N spec.Vs ≤
        ∑ j ∈ Finset.Icc (k + 1) r, g (s_lo j) * Theta N (α j :: spec.Vs) := by
    have hunfold : ∑ j ∈ Finset.Icc (k + 1) r, g (s_lo j) * Theta N (α j :: spec.Vs) =
        ∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
          ∑ j ∈ Finset.Icc (k + 1) r, ∑ p ∈ primeBand N (α j / Δgrid N) (α j),
            g (s_lo j) * ThetaTerm N (d * p) := by
      have h1 : ∀ j ∈ Finset.Icc (k + 1) r, g (s_lo j) * Theta N (α j :: spec.Vs) =
          ∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
            ∑ p ∈ primeBand N (α j / Δgrid N) (α j), g (s_lo j) * ThetaTerm N (d * p) := fun j hj => by
        rw [Theta_cons_unfold spec (α j) hN2
          (gridAlpha_ge_W_succ hN2 spec (by linarith) hs' j)
          (gridAlpha_prod_sq_le_Q hN2 spec hs hss' (Finset.mem_Icc.mp hj).2), Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => by rw [mul_left_comm, Finset.mul_sum]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => by rw [← Finset.mul_sum]
    rw [hunfold, Theta_eq_sum_ThetaTerm, Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd => ?_
    by_cases hw : sigmaWeight N spec.Vs d = 0
    · simp [hw]
    · rw [← mul_assoc, mul_comm ((∫ t in (s - 1)..(s' - 1), g t / t) - 7 * ε / 8), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (sigmaWeight_nonneg N spec.Vs d)
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      have hdN : d ≤ N := (Finset.mem_Icc.mp hd).2
      have hdBar_ge_N : (N : ℝ) ^ α_w ≤ dBar N d := dBar_ge_W hN2 spec hw
      have hdBar_leN : dBar N d ≤ (N : ℝ) := by
        unfold dBar
        exact (div_le_self (Qlevel_pos hN1).le (by exact_mod_cast hd1)).trans (Qlevel_le_self hN1)
      exact var_lower_per_d_Theta hN2 hs hss' hs' hε hM_pos hδ0 hδ1 hδss' hδM hg_mono hg_bd
        spec hgr hd hw hs_lo_bounds
        (fun g_fn φ hg1 hg2 hφ1 hφ2 =>
          hsum_asymp N d (dBar N d) g_fn φ hN_sum hd1 hdN hdBar_ge_N hdBar_leN hg1 hg2 hφ1 hφ2)
        (hr3 N hN_r3 (α 0) hgr.hα0_ge_N hgr.hα0_mul_le_N)
        (hr1 N hN_r1 (α r)
          (hgr.hα0_ge_N.trans ((gridAlpha_strictMono hN2 (by linarith)).monotone (Nat.zero_le r)))
          hgr.hαr_mul_le_N)
  have hTheta_le_Phi : ∑ j ∈ Finset.Icc (k + 1) r, g (s_lo j) * Theta N (α j :: spec.Vs) ≤
      ∑ j ∈ Finset.Icc (k + 1) r, Phi N (α j :: spec.Vs) (s_lo j) :=
    Finset.sum_le_sum fun j hj => by
      have hαW := gridAlpha_ge_W_succ hN2 spec (by linarith) hs' j
      have hαsq := gridAlpha_prod_sq_le_Q hN2 spec hs hss' (Finset.mem_Icc.mp hj).2
      have hThj : 0 < Theta N (α j :: spec.Vs) :=
        Theta_cons_pos_of_insert hN2 spec (α j) hαW hαsq (hTh_pos N hN_Th)
      exact Phi_cons_ge_of_h_kN hN2 hN_ref hEven spec hαW hαsq hThj
  linarith

end Chen1978
