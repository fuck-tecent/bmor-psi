import Mathlib
import Conjectures.Goldbach.Iwaniec1978QuadraticPolynomialAlmostPrimes.TwoStageSieveBounds
import Conjectures.Goldbach.Iwaniec1978QuadraticPolynomialAlmostPrimes.RichertP2Helpers

/-!
# Richert Upper-Sieve Bound over Primes `q ∈ [z, y)`

Proves `quad_richert_prime_upper_sieve_bound` by grouping splitting primes `q ∈ [z, y)` into
geometric boxes `Q = boxRoundUp η q`, applying the two-stage well-factorable upper sieve at
effective level `D_eff = D₁ / Q` and sifting limit `z_q = min ((1 + 2 η) z) D_eff`, and
summing the bilinear dispersion error `O(X^{19999/20000})` across `O(log X)` boxes.
-/

noncomputable section

open Finset Real
open scoped BigOperators Classical

namespace Iwaniec1978

set_option maxHeartbeats 600000 in
/-- Main-term comparison for a single box `Q = boxRoundUp η q`: covers BOTH regimes
`D_eff ≥ (1 + 2 η) z` (full list `L₁` with `sieveF ≤ sieveConst * richertFUb`) and
`D_eff < (1 + 2 η) z` (truncated list `L₁_Q` at `s = 1` with Mertens ratio `VQuad g w_Q / VQuad g z`). -/
lemma richert_box_main_factor_le (g : QuadPoly) {L_g C_lin : ℝ} (hLg : 1 ≤ L_g) (hClin : 0 ≤ C_lin)
    (hmert_V : ∀ w z : ℝ, 2 ≤ w → w ≤ z → VQuad g w / VQuad g z ≤ (Real.log z / Real.log w) * (1 + L_g / Real.log w))
    (hmain : ∀ (ω : GaussianInt → ℝ) (L : List GaussianInt),
      (∀ p ∈ L, 2 ≤ GaussianChen.gnorm p) → (∀ p ∈ L, 0 ≤ ω p ∧ ω p < 1) →
      L.Pairwise (fun a b => GaussianChen.gnorm b ≤ GaussianChen.gnorm a) →
      (∀ w₁ z₁ : ℝ, 2 ≤ w₁ → w₁ ≤ z₁ →
        ((L.filter (fun p => decide (w₁ ≤ (GaussianChen.gnorm p : ℝ) ∧ (GaussianChen.gnorm p : ℝ) ≤ z₁))).map
          (fun p => (1 - ω p)⁻¹)).prod ≤ (Real.log z₁ / Real.log w₁) * (1 + (80 * L_g + 20) / Real.log w₁)) →
      ∀ (D z : ℝ), 2 ≤ z → z ≤ D → (∀ p ∈ L, (GaussianChen.gnorm p : ℝ) ≤ z) →
        GaussianChen.sieveAPlus ω D L ≤ GaussianChen.sieveV ω L * (GaussianChen.sievePhi (Real.log D / Real.log z) +
          C_lin * (Real.log D) ^ (-(1 / 10 : ℝ)) * GaussianChen.sieveHPlus (Real.log D / Real.log z)) ∧
        GaussianChen.sieveAMinus ω D L ≤ GaussianChen.sieveV ω L * (GaussianChen.sievePsi (Real.log D / Real.log z) +
          C_lin * (Real.log D) ^ (-(1 / 10 : ℝ)) * GaussianChen.sieveHMinus (Real.log D / Real.log z)))
    {z₀ z D₁ : ℝ} {q Q : ℕ}
    (hz0 : (10 ^ 20 : ℝ) ≤ z₀) (hz0z : z₀ ≤ z) (hlogz : 100 ≤ Real.log z)
    (hq_ge : z ≤ (q : ℝ)) (hQ_eq : boxRoundUp (1 / (10 ^ 20 : ℝ)) q = Q)
    (hDeff_big : (1 + 2 * (1 / (10 ^ 20 : ℝ))) * z₀ ≤ D₁ / (Q : ℝ))
    (hlogwQ : 10 ^ 8 * L_g ≤ Real.log ((D₁ / (Q : ℝ)) / (1 + 2 * (1 / (10 ^ 20 : ℝ)))))
    (hs_lo : 1 / 3 ≤ Real.log (D₁ / (q : ℝ)) / Real.log z)
    (hs_hi : Real.log (D₁ / (q : ℝ)) / Real.log z ≤ 4)
    (hsum10 : ∑ p ∈ (Finset.Ico ⌈z₀⌉₊ ⌈z⌉₊).filter Nat.Prime, omegaQuad g p ≤ 10)
    (hrat10000 : VQuad g z₀ / VQuad g z ≤ 10000)
    (hC_err_Q : C_lin * (Real.log ((D₁ / (Q : ℝ)) ^ 2)) ^ (-(1 / 10 : ℝ)) ≤ 1 / (10 ^ 7 : ℝ)) :
    let η : ℝ := 1 / (10 ^ 20 : ℝ)
    let P_box := boxRoundUp η
    let D_eff : ℝ := D₁ / (Q : ℝ)
    let z_q : ℝ := min ((1 + 2 * η) * z) D_eff
    let L₁_Q := (splittingList g ⌈z₀⌉₊ ⌈z⌉₊ P_box).filter (fun p => decide ((P_box p : ℝ) ≤ z_q))
    VQuad g z₀ * (1 + 2 / (10 ^ 12 : ℝ)) * wfG P_box (omegaQuad g) true D_eff L₁_Q ≤
      VQuad g z * (GaussianChen.sieveConst * richertFUb (Real.log (D₁ / (q : ℝ)) / Real.log z) + 1 / 50000) := by
  intro η P_box D_eff z_q L₁_Q
  have hη0 : 0 < η := by positivity
  have hz_pos : 0 < z := by linarith
  have hq_pos : (0 : ℝ) < (q : ℝ) := lt_of_lt_of_le hz_pos hq_ge
  have hq2 : 2 ≤ q := by
    have h2q : (2 : ℝ) ≤ (q : ℝ) := by linarith
    exact_mod_cast h2q
  have hηq : 1 ≤ η * (q : ℝ) := by dsimp only [η]; rw [one_div_mul_eq_div, one_le_div (by positivity)]; linarith
  have hQ_ge_q : (q : ℝ) ≤ (Q : ℝ) := by
    rw [← hQ_eq]
    exact_mod_cast boxRoundUp_ge (show (0 : ℝ) < 1 / (10 ^ 20 : ℝ) by positivity) hq2
  have hQ_lt : (Q : ℝ) < (1 + 2 * η) * (q : ℝ) := by rw [← hQ_eq]; exact boxRoundUp_lt hη0 hq2 hηq
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := lt_of_lt_of_le hq_pos hQ_ge_q
  have hDeff_ge2 : 2 ≤ D_eff := by dsimp only [D_eff]; linarith
  have hD1_pos : 0 < D₁ := by
    have h1 : 0 < D₁ / (Q : ℝ) := by linarith
    exact (div_pos_iff_of_pos_right hQ_pos).mp h1
  have hzq_ge2 : 2 ≤ z_q := le_min (by dsimp only [η]; nlinarith) hDeff_ge2
  have hzq_leD : z_q ≤ D_eff := min_le_right _ _
  have hL1Q_nd : L₁_Q.Nodup := (splittingList_nodup g ⌈z₀⌉₊ ⌈z⌉₊ P_box).filter _
  have hL1Q_sort : L₁_Q.Pairwise (fun a b => P_box b ≤ P_box a) :=
    (splittingList_pairwise g ⌈z₀⌉₊ ⌈z⌉₊ P_box).filter _
  have hL1Q_prop : ∀ p ∈ L₁_Q, p ∈ Finset.Ico ⌈z₀⌉₊ ⌈z⌉₊ ∧ p.Prime ∧ ¬(p ∣ g.badMod) ∧ g.rho p = 2 ∧
      (P_box p : ℝ) ≤ z_q := by
    intro p hp
    have hmem := List.mem_filter.mp hp
    have hm := (splittingList_mem g ⌈z₀⌉₊ ⌈z⌉₊ P_box p).mp hmem.1
    exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2, of_decide_eq_true hmem.2⟩
  have hG1 := (wfG_L1_box_bounds g hLg hClin hmert_V hmain hz0 hz0z hzq_ge2 hzq_leD
    L₁_Q hL1Q_nd hL1Q_sort hL1Q_prop hsum10 hrat10000 hC_err_Q).1
  set s_q : ℝ := Real.log (D₁ / (q : ℝ)) / Real.log z
  have hVz_pos : 0 < VQuad g z := VQuad_pos g z
  have hVz0_pos : 0 < VQuad g z₀ := VQuad_pos g z₀
  have hsc := GaussianChen.sieveConst_bounds
  by_cases hcase : (1 + 2 * η) * z ≤ D_eff
  · -- Case 1: D_eff ≥ (1 + 2 η) * z, so z_q = (1 + 2 η) * z and L₁_Q = L₁
    have hzq_eq : z_q = (1 + 2 * η) * z := min_eq_left hcase
    have hL1Q_eq : L₁_Q = splittingList g ⌈z₀⌉₊ ⌈z⌉₊ P_box := by
      apply List.filter_eq_self.mpr
      intro p hp
      rw [decide_eq_true_iff, hzq_eq]
      have hm := (splittingList_mem g ⌈z₀⌉₊ ⌈z⌉₊ P_box p).mp hp
      have hp_ge : z₀ ≤ (p : ℝ) := (Nat.le_ceil z₀).trans (by exact_mod_cast (Finset.mem_Ico.mp hm.1).1)
      have hp_lt : (p : ℝ) < z := Nat.lt_ceil.mp (Finset.mem_Ico.mp hm.1).2
      have hηp : 1 ≤ η * (p : ℝ) := by dsimp only [η]; rw [one_div_mul_eq_div, one_le_div (by positivity)]; linarith
      exact ((boxRoundUp_lt hη0 hm.2.1.two_le hηp).trans (mul_lt_mul_of_pos_left hp_lt (by positivity))).le
    have hV_prod : VQuad g z₀ * wfV (omegaQuad g) L₁_Q = VQuad g z := by
      rw [hL1Q_eq, wfV_splitting_Ico_eq g (Nat.ceil_mono hz0z) _ (splittingList_nodup ..) (splittingList_mem g ⌈z₀⌉₊ ⌈z⌉₊ P_box)]
      unfold VQuad
      have hunion : (Finset.range ⌈z⌉₊).filter Nat.Prime =
          (Finset.range ⌈z₀⌉₊).filter Nat.Prime ∪ (Finset.Ico ⌈z₀⌉₊ ⌈z⌉₊).filter Nat.Prime := by
        have hle := Nat.ceil_mono hz0z
        ext p; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, Finset.mem_union]
        constructor
        · rintro ⟨h1, hpr⟩
          by_cases h0 : p < ⌈z₀⌉₊
          · exact Or.inl ⟨h0, hpr⟩
          · exact Or.inr ⟨⟨by omega, h1⟩, hpr⟩
        · rintro (⟨h1, hpr⟩ | ⟨⟨_, h1⟩, hpr⟩) <;> exact ⟨by omega, hpr⟩
      have hdisj : Disjoint ((Finset.range ⌈z₀⌉₊).filter Nat.Prime) ((Finset.Ico ⌈z₀⌉₊ ⌈z⌉₊).filter Nat.Prime) := by
        rw [Finset.disjoint_left]; intro p h1 h2
        have := Finset.mem_range.mp (Finset.mem_filter.mp h1).1
        have := (Finset.mem_Ico.mp (Finset.mem_filter.mp h2).1).1; omega
      rw [hunion, Finset.prod_union hdisj]
    set s_Q : ℝ := Real.log D_eff / Real.log z_q
    have hlogzq_pos : 0 < Real.log z_q := Real.log_pos (by linarith)
    have hlogz_pos : 0 < Real.log z := by linarith
    have hsQ_ge1 : 1 ≤ s_Q := (one_le_div hlogzq_pos).mpr (Real.log_le_log (by linarith) hzq_leD)
    have hsQ_le_sq : s_Q ≤ s_q := by
      have h1 : Real.log D_eff ≤ Real.log (D₁ / (q : ℝ)) :=
        Real.log_le_log (by linarith) (div_le_div_of_nonneg_left hD1_pos.le hq_pos hQ_ge_q)
      have h2 : Real.log z ≤ Real.log z_q := Real.log_le_log hz_pos (by rw [hzq_eq]; dsimp only [η]; nlinarith)
      have hnn : 0 ≤ Real.log D_eff := Real.log_nonneg (by linarith)
      exact (div_le_div_of_nonneg_left hnn hlogz_pos h2).trans (div_le_div_of_nonneg_right h1 hlogz_pos.le)
    have hsQ_le4 : s_Q ≤ 4 := hsQ_le_sq.trans hs_hi
    have hdiff_s : s_q - s_Q ≤ 1 / (10 ^ 18 : ℝ) := by
      have hlog_Q_q : Real.log (D₁ / (q : ℝ)) - Real.log D_eff ≤ 2 * η := by
        have heq : Real.log (D₁ / (q : ℝ)) - Real.log D_eff = Real.log ((Q : ℝ) / (q : ℝ)) := by
          dsimp only [D_eff]
          rw [Real.log_div hD1_pos.ne' hq_pos.ne', Real.log_div hD1_pos.ne' hQ_pos.ne',
            Real.log_div hQ_pos.ne' hq_pos.ne']; ring
        rw [heq]
        have hrat : (Q : ℝ) / (q : ℝ) ≤ 1 + 2 * η := (div_le_iff₀ hq_pos).mpr hQ_lt.le
        exact (Real.log_le_log (div_pos hQ_pos hq_pos) hrat).trans
          (by linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 2 * η)])
      have hlog_zq_z : Real.log z_q - Real.log z ≤ 2 * η := by
        rw [hzq_eq, Real.log_mul (by positivity) hz_pos.ne']
        linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 2 * η)]
      have hrew : s_q - s_Q =
          ((Real.log (D₁ / (q : ℝ)) - Real.log D_eff) * Real.log z +
            Real.log (D₁ / (q : ℝ)) * (Real.log z_q - Real.log z)) / (Real.log z * Real.log z_q) := by
        dsimp only [s_q, s_Q]; field_simp [hlogz_pos.ne', hlogzq_pos.ne']; ring
      rw [hrew, div_le_iff₀ (mul_pos hlogz_pos hlogzq_pos)]
      have hlogDq_le : Real.log (D₁ / (q : ℝ)) ≤ 4 * Real.log z := by
        dsimp only [s_q] at hs_hi; exact (div_le_iff₀ hlogz_pos).mp hs_hi
      have hlogzq_ge : Real.log z ≤ Real.log z_q := Real.log_le_log hz_pos (by rw [hzq_eq]; dsimp only [η]; nlinarith)
      have hnum : (Real.log (D₁ / (q : ℝ)) - Real.log D_eff) * Real.log z +
          Real.log (D₁ / (q : ℝ)) * (Real.log z_q - Real.log z) ≤ 10 * η * Real.log z := by
        have h1 : (Real.log (D₁ / (q : ℝ)) - Real.log D_eff) * Real.log z ≤ 2 * η * Real.log z :=
          mul_le_mul_of_nonneg_right hlog_Q_q hlogz_pos.le
        have h2 : Real.log (D₁ / (q : ℝ)) * (Real.log z_q - Real.log z) ≤ (4 * Real.log z) * (2 * η) := by
          have hnn1 : 0 ≤ Real.log (D₁ / (q : ℝ)) := by
            have := (le_div_iff₀ hlogz_pos).mp hs_lo; linarith
          have hnn2 : 0 ≤ Real.log z_q - Real.log z := sub_nonneg.mpr hlogzq_ge
          exact mul_le_mul hlogDq_le hlog_zq_z hnn2 (by positivity)
        linarith
      have hden : 10 * η * Real.log z ≤ 1 / (10 ^ 18 : ℝ) * (Real.log z * Real.log z_q) := by
        have h100 : (100 : ℝ) ≤ Real.log z_q := hlogz.trans hlogzq_ge
        have h10 : 10 * η ≤ 1 / (10 ^ 18 : ℝ) * 100 := by dsimp only [η]; norm_num
        have h1 := h10.trans (mul_le_mul_of_nonneg_left h100 (by norm_num))
        exact (mul_le_mul_of_nonneg_right h1 hlogz_pos.le).trans_eq (by ring)
      linarith
    have hF_le : GaussianChen.sieveF s_Q ≤ GaussianChen.sieveConst * richertFUb s_q + 1 / (10 ^ 15 : ℝ) := by
      have h1 := sieveF_le_const_mul_richertFUb hsQ_ge1 hsQ_le4
      have h2 := (abs_le.mp (abs_richertFUb_sub_le (by linarith) hsQ_le4 hs_lo hs_hi)).2
      have habs : |s_Q - s_q| ≤ 1 / (10 ^ 18 : ℝ) := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hsQ_le_sq)]; exact hdiff_s
      nlinarith only [h1, h2, habs, hsc.1, hsc.2]
    have hFub_le3 : richertFUb s_q ≤ 3 := by
      unfold richertFUb; split_ifs with h3
      · rw [div_le_iff₀ (by linarith only [hs_lo])]; linarith only [hs_lo]
      · push Not at h3; rw [div_le_iff₀ (by linarith only [hs_lo])]; nlinarith only [h3, hs_hi]
    have hFub_nn : 0 ≤ richertFUb s_q := by unfold richertFUb; split_ifs <;> positivity
    calc VQuad g z₀ * (1 + 2 / (10 ^ 12 : ℝ)) * wfG P_box (omegaQuad g) true D_eff L₁_Q
        ≤ VQuad g z₀ * (1 + 2 / (10 ^ 12 : ℝ)) * (wfV (omegaQuad g) L₁_Q * (GaussianChen.sieveF s_Q + 1 / (10 ^ 6 : ℝ))) :=
          mul_le_mul_of_nonneg_left hG1 (by positivity)
      _ = VQuad g z * ((1 + 2 / (10 ^ 12 : ℝ)) * (GaussianChen.sieveF s_Q + 1 / (10 ^ 6 : ℝ))) := by
          rw [← hV_prod]; ring
      _ ≤ VQuad g z * (GaussianChen.sieveConst * richertFUb s_q + 1 / 50000) := by
          refine mul_le_mul_of_nonneg_left ?_ hVz_pos.le
          have hF_bd : GaussianChen.sieveF s_Q + 1 / (10 ^ 6 : ℝ) ≤
              GaussianChen.sieveConst * richertFUb s_q + 2 / (10 ^ 6 : ℝ) := by linarith only [hF_le]
          have hsc4 : GaussianChen.sieveConst ≤ 4 := by linarith only [hsc.2]
          have hprod_bd : GaussianChen.sieveConst * richertFUb s_q ≤ 4 * 3 :=
            mul_le_mul hsc4 hFub_le3 hFub_nn (by norm_num)
          have ha := mul_le_mul_of_nonneg_left hF_bd (by norm_num : (0 : ℝ) ≤ 1 + 2 / (10 ^ 12 : ℝ))
          linarith only [ha, hprod_bd]
  · -- Case 2: D_eff < (1 + 2 η) * z, so z_q = D_eff, log D_eff / log z_q = 1, sieveF 1 = sieveConst
    push Not at hcase
    have hzq_eq : z_q = D_eff := min_eq_right hcase.le
    have hs1 : Real.log D_eff / Real.log z_q = 1 := by
      rw [hzq_eq, div_self (Real.log_pos (by linarith)).ne']
    rw [hs1, GaussianChen.sieveF_Icc_one_three le_rfl (by norm_num), div_one] at hG1
    set w_Q : ℝ := D_eff / (1 + 2 * η)
    have hwQ_ge_z0 : z₀ ≤ w_Q := (le_div_iff₀ (by positivity)).mpr (by dsimp only [D_eff, η]; rw [mul_comm]; exact hDeff_big)
    have hwQ_lt_z : w_Q < z := (div_lt_iff₀ (by positivity)).mpr (by linarith)
    have hV_Q_le : VQuad g z₀ * wfV (omegaQuad g) L₁_Q ≤ VQuad g w_Q := by
      -- Every splitting prime in [⌈z₀⌉₊, ⌈w_Q⌉₊) belongs to L₁_Q
      have hsub : ((Finset.Ico ⌈z₀⌉₊ ⌈w_Q⌉₊).filter (fun p => p.Prime ∧ ¬(p ∣ g.badMod) ∧ g.rho p = 2)) ⊆ L₁_Q.toFinset := by
        intro p hp
        have hm := Finset.mem_filter.mp hp
        have hpI := Finset.mem_Ico.mp hm.1
        have hp_lt_wQ : (p : ℝ) < w_Q := Nat.lt_ceil.mp hpI.2
        have hp_lt_z : p < ⌈z⌉₊ := Nat.lt_ceil.mpr (lt_trans hp_lt_wQ hwQ_lt_z)
        have hp_ge_z0 : z₀ ≤ (p : ℝ) := (Nat.le_ceil z₀).trans (by exact_mod_cast hpI.1)
        have hηp : 1 ≤ η * (p : ℝ) := by dsimp only [η]; rw [one_div_mul_eq_div, one_le_div (by positivity)]; linarith
        have hPp_le : (P_box p : ℝ) ≤ z_q := by
          rw [hzq_eq]
          have h1 := boxRoundUp_lt hη0 hm.2.1.two_le hηp
          have h2 : (1 + 2 * η) * (p : ℝ) < (1 + 2 * η) * w_Q := mul_lt_mul_of_pos_left hp_lt_wQ (by positivity)
          have h3 : (1 + 2 * η) * w_Q = D_eff := mul_div_cancel₀ _ (by positivity)
          linarith
        exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨(splittingList_mem g ⌈z₀⌉₊ ⌈z⌉₊ P_box p).mpr
          ⟨Finset.mem_Ico.mpr ⟨hpI.1, hp_lt_z⟩, hm.2.1, hm.2.2.1, hm.2.2.2⟩, decide_eq_true hPp_le⟩)
      have hprod_le : wfV (omegaQuad g) L₁_Q ≤
          ∏ p ∈ (Finset.Ico ⌈z₀⌉₊ ⌈w_Q⌉₊).filter (fun p => p.Prime ∧ ¬(p ∣ g.badMod) ∧ g.rho p = 2), (1 - omegaQuad g p) := by
        let S_w := (Finset.Ico ⌈z₀⌉₊ ⌈w_Q⌉₊).filter (fun p => p.Prime ∧ ¬(p ∣ g.badMod) ∧ g.rho p = 2)
        rw [wfV_eq_prod, ← List.prod_toFinset _ hL1Q_nd]
        have hpart : L₁_Q.toFinset = S_w ∪ (L₁_Q.toFinset \ S_w) :=
          (Finset.union_sdiff_of_subset hsub).symm
        rw [hpart, Finset.prod_union Finset.disjoint_sdiff]
        have hrest_le1 : ∏ p ∈ L₁_Q.toFinset \ S_w, (1 - omegaQuad g p) ≤ 1 := by
          refine Finset.induction_on (L₁_Q.toFinset \ S_w) (by simp) fun a s ha ih => ?_
          rw [Finset.prod_insert ha]
          exact mul_le_one₀ (by linarith [omegaQuad_nonneg g a])
            (Finset.prod_nonneg fun p _ => (sub_pos.mpr (omegaQuad_lt_one g p)).le) ih
        exact mul_le_of_le_one_right (Finset.prod_nonneg fun p _ => (sub_pos.mpr (omegaQuad_lt_one g p)).le) hrest_le1
      have hprod_eq : ∏ p ∈ (Finset.Ico ⌈z₀⌉₊ ⌈w_Q⌉₊).filter (fun p => p.Prime ∧ ¬(p ∣ g.badMod) ∧ g.rho p = 2), (1 - omegaQuad g p) =
          ∏ p ∈ (Finset.Ico ⌈z₀⌉₊ ⌈w_Q⌉₊).filter Nat.Prime, (1 - omegaQuad g p) := by
        rw [← wfV_splitting_Ico_eq g (Nat.ceil_mono hwQ_ge_z0) (splittingList g ⌈z₀⌉₊ ⌈w_Q⌉₊ id)
          (splittingList_nodup ..) (splittingList_mem g ⌈z₀⌉₊ ⌈w_Q⌉₊ id), wfV_eq_prod,
          ← List.prod_toFinset _ (splittingList_nodup ..)]
        congr 1; ext p; simp [splittingList_mem]
      have hVwQ_eq : VQuad g z₀ * ∏ p ∈ (Finset.Ico ⌈z₀⌉₊ ⌈w_Q⌉₊).filter Nat.Prime, (1 - omegaQuad g p) = VQuad g w_Q := by
        unfold VQuad
        have hunion : (Finset.range ⌈w_Q⌉₊).filter Nat.Prime =
            (Finset.range ⌈z₀⌉₊).filter Nat.Prime ∪ (Finset.Ico ⌈z₀⌉₊ ⌈w_Q⌉₊).filter Nat.Prime := by
          have hle := Nat.ceil_mono hwQ_ge_z0
          ext p; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, Finset.mem_union]
          constructor
          · rintro ⟨h1, hpr⟩
            by_cases h0 : p < ⌈z₀⌉₊
            · exact Or.inl ⟨h0, hpr⟩
            · exact Or.inr ⟨⟨by omega, h1⟩, hpr⟩
          · rintro (⟨h1, hpr⟩ | ⟨⟨_, h1⟩, hpr⟩) <;> exact ⟨by omega, hpr⟩
        have hdisj : Disjoint ((Finset.range ⌈z₀⌉₊).filter Nat.Prime) ((Finset.Ico ⌈z₀⌉₊ ⌈w_Q⌉₊).filter Nat.Prime) := by
          rw [Finset.disjoint_left]; intro p h1 h2
          have := Finset.mem_range.mp (Finset.mem_filter.mp h1).1
          have := (Finset.mem_Ico.mp (Finset.mem_filter.mp h2).1).1; omega
        rw [hunion, Finset.prod_union hdisj]
      rw [← hVwQ_eq, ← hprod_eq]
      exact mul_le_mul_of_nonneg_left hprod_le hVz0_pos.le
    -- Apply quad_mertens_V_ratio at (w_Q, z) and show richertFUb s_q = 1 / s_q
    have hmert := hmert_V w_Q z (by linarith) hwQ_lt_z.le
    rw [div_le_iff₀ hVz_pos] at hmert
    have hlogwQ_ge8 : (10 ^ 8 : ℝ) ≤ Real.log w_Q :=
      le_trans (le_mul_of_one_le_right (by positivity) hLg) hlogwQ
    have hlogwQ_pos : 0 < Real.log w_Q := lt_of_lt_of_le (by positivity) hlogwQ_ge8
    have hsq_le3 : s_q ≤ 3 := by
      have hDq_lt : D₁ / (q : ℝ) ≤ (1 + 2 * η) ^ 2 * z := by
        have h1 : D₁ / (q : ℝ) = D_eff * ((Q : ℝ) / (q : ℝ)) := by dsimp only [D_eff]; field_simp [hq_pos.ne', hQ_pos.ne']
        have h2 : (Q : ℝ) / (q : ℝ) ≤ 1 + 2 * η := (div_le_iff₀ hq_pos).mpr hQ_lt.le
        rw [h1]
        exact (mul_le_mul hcase.le h2 (div_nonneg hQ_pos.le hq_pos.le) (by positivity)).trans_eq (by ring)
      have h2z : (1 + 2 * η) ^ 2 * z ≤ z ^ 2 := by
        have h1 : (1 + 2 * η) ^ 2 ≤ z := by dsimp only [η]; linarith only [hz0, hz0z]
        nlinarith only [h1, hz_pos]
      have hlog_le : Real.log (D₁ / (q : ℝ)) ≤ 2 * Real.log z := by
        calc Real.log (D₁ / (q : ℝ)) ≤ Real.log (z ^ 2) := Real.log_le_log (div_pos hD1_pos hq_pos) (hDq_lt.trans h2z)
          _ = 2 * Real.log z := by rw [Real.log_pow]; push_cast; ring
      dsimp only [s_q]; rw [div_le_iff₀ (by linarith)]; linarith
    have hFub_eq : richertFUb s_q = 1 / s_q := by unfold richertFUb; rw [if_pos hsq_le3]
    have hinv_sq_le3 : 1 / s_q ≤ 3 := by rw [div_le_iff₀ (by linarith)]; linarith
    have hlog_ratio_cmp : Real.log z / Real.log w_Q ≤ (1 / s_q) * (1 + 1 / (10 ^ 8 : ℝ)) := by
      have hlog_diff : Real.log (D₁ / (q : ℝ)) ≤ Real.log w_Q + 4 * η := by
        have h1 : Real.log w_Q = Real.log D_eff - Real.log (1 + 2 * η) := Real.log_div (by linarith) (by positivity)
        have h2 : Real.log (D₁ / (q : ℝ)) - Real.log D_eff = Real.log ((Q : ℝ) / (q : ℝ)) := by
          dsimp only [D_eff]
          rw [Real.log_div hD1_pos.ne' hq_pos.ne', Real.log_div hD1_pos.ne' hQ_pos.ne',
            Real.log_div hQ_pos.ne' hq_pos.ne']; ring
        have h3 : Real.log ((Q : ℝ) / (q : ℝ)) ≤ 2 * η :=
          (Real.log_le_log (div_pos hQ_pos hq_pos) ((div_le_iff₀ hq_pos).mpr hQ_lt.le)).trans
            (by linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 2 * η)])
        have h4 : Real.log (1 + 2 * η) ≤ 2 * η := by
          linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 2 * η)]
        have hsum : Real.log (D₁ / (q : ℝ)) = Real.log w_Q + (Real.log ((Q : ℝ) / (q : ℝ)) + Real.log (1 + 2 * η)) := by
          linear_combination h2 - h1
        rw [hsum]
        exact (add_le_add le_rfl (add_le_add h3 h4)).trans_eq (by ring)
      have h1_sq : 1 / s_q = Real.log z / Real.log (D₁ / (q : ℝ)) := by dsimp only [s_q]; rw [one_div_div]
      rw [h1_sq, div_le_iff₀ hlogwQ_pos]
      have hlogDq_pos : 0 < Real.log (D₁ / (q : ℝ)) := by
        have := (le_div_iff₀ (by linarith : 0 < Real.log z)).mp hs_lo; linarith
      have hrew : Real.log z / Real.log (D₁ / (q : ℝ)) * (1 + 1 / (10 ^ 8 : ℝ)) * Real.log w_Q =
          Real.log z * ((1 + 1 / (10 ^ 8 : ℝ)) * Real.log w_Q / Real.log (D₁ / (q : ℝ))) := by ring
      rw [hrew]
      have hge1 : 1 ≤ (1 + 1 / (10 ^ 8 : ℝ)) * Real.log w_Q / Real.log (D₁ / (q : ℝ)) := by
        rw [one_le_div hlogDq_pos]
        have h4η : 4 * η ≤ (1 / (10 ^ 8 : ℝ)) * Real.log w_Q := by
          have h1 : 4 * η ≤ (1 / (10 ^ 8 : ℝ)) * (10 ^ 8 : ℝ) := by dsimp only [η]; norm_num
          exact h1.trans (mul_le_mul_of_nonneg_left hlogwQ_ge8 (by norm_num))
        linarith
      nlinarith
    have hLg_div : L_g / Real.log w_Q ≤ 1 / (10 ^ 8 : ℝ) := by
      rw [div_le_iff₀ hlogwQ_pos]; dsimp only [w_Q, D_eff, η] at hlogwQ ⊢; linarith
    have hVwQ_bd : VQuad g w_Q ≤ VQuad g z * ((1 / s_q) * ((1 + 1 / (10 ^ 8 : ℝ)) ^ 2)) := by
      refine hmert.trans ?_
      have hmul := mul_le_mul hlog_ratio_cmp (by linarith : 1 + L_g / Real.log w_Q ≤ 1 + 1 / (10 ^ 8 : ℝ))
        (by positivity) (by positivity)
      have hmulV := mul_le_mul_of_nonneg_right hmul hVz_pos.le
      have hrew : (1 / s_q) * (1 + 1 / (10 ^ 8 : ℝ)) * (1 + 1 / (10 ^ 8 : ℝ)) * VQuad g z =
          VQuad g z * ((1 / s_q) * (1 + 1 / (10 ^ 8 : ℝ)) ^ 2) := by ring
      linarith
    rw [hFub_eq]
    have hfac_nn : 0 ≤ (1 + 2 / (10 ^ 12 : ℝ)) * (GaussianChen.sieveConst + 1 / (10 ^ 6 : ℝ)) :=
      mul_nonneg (by norm_num) (by linarith only [hsc.1])
    calc VQuad g z₀ * (1 + 2 / (10 ^ 12 : ℝ)) * wfG P_box (omegaQuad g) true D_eff L₁_Q
        ≤ VQuad g z₀ * (1 + 2 / (10 ^ 12 : ℝ)) * (wfV (omegaQuad g) L₁_Q * (GaussianChen.sieveConst + 1 / (10 ^ 6 : ℝ))) :=
          mul_le_mul_of_nonneg_left hG1 (by positivity)
      _ = (VQuad g z₀ * wfV (omegaQuad g) L₁_Q) * ((1 + 2 / (10 ^ 12 : ℝ)) * (GaussianChen.sieveConst + 1 / (10 ^ 6 : ℝ))) := by ring
      _ ≤ VQuad g w_Q * ((1 + 2 / (10 ^ 12 : ℝ)) * (GaussianChen.sieveConst + 1 / (10 ^ 6 : ℝ))) :=
          mul_le_mul_of_nonneg_right hV_Q_le hfac_nn
      _ ≤ (VQuad g z * ((1 / s_q) * (1 + 1 / (10 ^ 8 : ℝ)) ^ 2)) *
            ((1 + 2 / (10 ^ 12 : ℝ)) * (GaussianChen.sieveConst + 1 / (10 ^ 6 : ℝ))) :=
          mul_le_mul_of_nonneg_right hVwQ_bd hfac_nn
      _ = VQuad g z * ((1 / s_q) * ((1 + 1 / (10 ^ 8 : ℝ)) ^ 2 * (1 + 2 / (10 ^ 12 : ℝ)) * (GaussianChen.sieveConst + 1 / (10 ^ 6 : ℝ)))) := by ring
      _ ≤ VQuad g z * (GaussianChen.sieveConst * (1 / s_q) + 1 / 50000) := by
          refine mul_le_mul_of_nonneg_left ?_ hVz_pos.le
          have h1 : (1 + 1 / (10 ^ 8 : ℝ)) ^ 2 * (1 + 2 / (10 ^ 12 : ℝ)) * (GaussianChen.sieveConst + 1 / (10 ^ 6 : ℝ)) ≤
              GaussianChen.sieveConst + 2 / (10 ^ 6 : ℝ) := by
            have hf1 : (1 + 1 / (10 ^ 8 : ℝ)) ^ 2 * (1 + 2 / (10 ^ 12 : ℝ)) ≤ 1 + 1 / (10 ^ 7 : ℝ) := by norm_num
            have hsc_nn : 0 ≤ GaussianChen.sieveConst + 1 / (10 ^ 6 : ℝ) := by linarith only [hsc.1]
            have ha := mul_le_mul_of_nonneg_right hf1 hsc_nn
            linarith only [ha, hsc.2]
          have h2 : (1 / s_q) * (GaussianChen.sieveConst + 2 / (10 ^ 6 : ℝ)) ≤
              GaussianChen.sieveConst * (1 / s_q) + 1 / 50000 := by
            have hinv_nn : 0 ≤ 1 / s_q := by positivity
            have h3 : (1 / s_q) * (2 / (10 ^ 6 : ℝ)) ≤ 3 * (2 / (10 ^ 6 : ℝ)) :=
              mul_le_mul_of_nonneg_right hinv_sq_le3 (by norm_num)
            linarith only [h3]
          have hinv_nn : 0 ≤ 1 / s_q := by positivity
          exact (mul_le_mul_of_nonneg_left h1 hinv_nn).trans h2

set_option maxHeartbeats 1200000 in
/-- Two-stage well-factorable Richert upper sieve bound over primes `q ∈ [z, y)` at
`D₁ = X^{1081/1000}`, `z = X^{1081/4500}`, `y = X^{1081/1090}`. -/
theorem quad_richert_prime_upper_sieve_bound (g : QuadPoly) (hb : Even g.b)
    (hcop : ∀ k : ℤ, Nat.Coprime (g.eval k).natAbs g.badMod) :
    ∃ X₀ : ℕ, 4 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      let D₁ : ℝ := (X : ℝ) ^ (1081 / 1000 : ℝ)
      let z : ℝ := (X : ℝ) ^ (1081 / 4500 : ℝ)
      let y : ℝ := (X : ℝ) ^ (1081 / 1090 : ℝ)
      ∑ q ∈ (Finset.Ico ⌈z⌉₊ ⌈y⌉₊).filter Nat.Prime,
        (1 - Real.log (q : ℝ) / Real.log y) *
          (((Finset.Icc 1 X).filter (fun (k : ℕ) =>
            ((q : ℤ) ∣ g.eval (k : ℤ)) ∧
            ∀ p : ℕ, p.Prime → (p : ℝ) < z → ¬((p : ℤ) ∣ g.eval (k : ℤ)))).card : ℝ) ≤
      (X : ℝ) * VQuad g z *
        (∑ q ∈ (Finset.Ico ⌈z⌉₊ ⌈y⌉₊).filter Nat.Prime,
          (1 - Real.log (q : ℝ) / Real.log y) * omegaQuad g q *
            (GaussianChen.sieveConst * richertFUb (Real.log (D₁ / (q : ℝ)) / Real.log z) + 1 / 50000)) +
      (X : ℝ) * VQuad g z * (1 / 50000) := by
  obtain ⟨X₀_err, C_err, hX₀_err, hCerr_pos, herr⟩ := wfSum_bilinear_error_bound g hb
  obtain ⟨Cm, hCm, hmert_sum⟩ := quad_mertens_sum_Ico g
  obtain ⟨L_g, hLg, hmert_V⟩ := quad_mertens_V_ratio g
  obtain ⟨C_lin, hClin, hmain⟩ := GaussianChen.linear_sieve_main_bounds (80 * L_g + 20) (by linarith)
  obtain ⟨c_V, hcV_pos, hV_low⟩ := quad_mertens_V_lower g
  set C_rem : ℝ := 50000 * (2 * (10 ^ 20 : ℝ) + 4) * (80000 : ℝ) ^ 2 * C_err / c_V
  set B_log : ℝ := max (max (20000 * (Cm + L_g + 100)) (1000 * (10 ^ 12 * C_lin) ^ (10 : ℕ)))
    (max (200 * (10 ^ 8 * L_g + 10)) (40000 * Real.log (max 2 C_rem)))
  obtain ⟨X₀_nat, hX₀_nat⟩ := exists_nat_gt (max (Real.exp B_log) (Real.exp (20000 * 50)))
  refine ⟨max (max X₀_nat X₀_err) (10 ^ 8), by omega, ?_⟩
  intro X hX D₁ z y
  have hX_err : X₀_err ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hX_ge8 : (10 ^ 8 : ℕ) ≤ X := le_trans (le_max_right _ _) hX
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX_ge2 : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 2 ≤ X)
  have hX_gt_exp : Real.exp B_log < (X : ℝ) ∧ Real.exp (20000 * 50) < (X : ℝ) := by
    have h1 : (X₀_nat : ℝ) ≤ (X : ℝ) := by exact_mod_cast (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX)
    exact ⟨lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hX₀_nat h1),
      lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hX₀_nat h1)⟩
  have hlogX_big : B_log ≤ Real.log (X : ℝ) := by
    have := Real.log_lt_log (Real.exp_pos _) hX_gt_exp.1; rw [Real.log_exp] at this; exact this.le
  have hlogX_50 : 20000 * 50 ≤ Real.log (X : ℝ) := by
    have := Real.log_lt_log (Real.exp_pos _) hX_gt_exp.2; rw [Real.log_exp] at this; exact this.le
  set η : ℝ := 1 / (10 ^ 20 : ℝ)
  set P_box := boxRoundUp η
  set z₀ : ℝ := (X : ℝ) ^ (1 / 20000 : ℝ)
  set D₀ : ℝ := (X : ℝ) ^ (10 / 10000 : ℝ)
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 := by dsimp only [η]; norm_num
  have hz0_pos : 0 < z₀ := by dsimp only [z₀]; positivity
  have hz_pos : 0 < z := by dsimp only [z]; positivity
  have hy_pos : 0 < y := by dsimp only [y]; positivity
  have hD0_pos : 0 < D₀ := by dsimp only [D₀]; positivity
  have hD1_pos : 0 < D₁ := by dsimp only [D₁]; positivity
  have hlogz0 : Real.log z₀ = (1 / 20000 : ℝ) * Real.log (X : ℝ) := Real.log_rpow hX_pos _
  have hlogD0 : Real.log D₀ = (10 / 10000 : ℝ) * Real.log (X : ℝ) := Real.log_rpow hX_pos _
  have hlogz : Real.log z = (1081 / 4500 : ℝ) * Real.log (X : ℝ) := Real.log_rpow hX_pos _
  have hlogy : Real.log y = (1081 / 1090 : ℝ) * Real.log (X : ℝ) := Real.log_rpow hX_pos _
  have hlogD1 : Real.log D₁ = (1081 / 1000 : ℝ) * Real.log (X : ℝ) := Real.log_rpow hX_pos _
  have hlogz0_ge50 : 50 ≤ Real.log z₀ := by rw [hlogz0]; linarith
  have hlogz_ge100 : 100 ≤ Real.log z := by rw [hlogz]; linarith
  have hz0_ge20 : (10 ^ 20 : ℝ) ≤ z₀ := by
    have hlog10 : Real.log 10 ≤ 5 / 2 := by
      have h1 : Real.log (10 : ℝ) = Real.log (10 / 4 : ℝ) + 2 * Real.log 2 := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ← Real.log_pow,
          ← Real.log_mul (by norm_num) (by norm_num)]; norm_num
      have h2a : Real.log 2 ≤ 3 / 4 := by linarith [Real.log_two_lt_d9]
      have h2b : Real.log (10 / 4 : ℝ) ≤ 1 := by
        have : (10 / 4 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have h := Real.log_le_log (by norm_num) this; rwa [Real.log_exp] at h
      linarith
    have h1 : (20 : ℝ) * Real.log 10 ≤ Real.log z₀ := by nlinarith
    have h2 : Real.exp ((20 : ℝ) * Real.log 10) ≤ z₀ := by
      rw [← Real.exp_log hz0_pos]; exact Real.exp_le_exp.mpr h1
    have h3 : Real.exp ((20 : ℝ) * Real.log 10) = (10 ^ 20 : ℝ) := by
      rw [show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, ← Real.log_pow, Real.exp_log (by positivity)]
    linarith
  have hz0_le_z : z₀ ≤ z := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hz0_le_D0 : z₀ ≤ D₀ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hz_le_y : z ≤ y := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hlog_D0z0 : Real.log D₀ / Real.log z₀ = 20 := by
    rw [hlogD0, hlogz0]; field_simp [show Real.log (X : ℝ) ≠ 0 by linarith]; ring
  have hC_err0 : C_lin * (Real.log (D₀ ^ 2)) ^ (-(1 / 10 : ℝ)) ≤ 1 / (10 ^ 12 : ℝ) := by
    have hlogD0_sq : 1000 * (10 ^ 12 * C_lin) ^ (10 : ℕ) * (2 / 1000 : ℝ) ≤ Real.log (D₀ ^ 2) := by
      rw [Real.log_pow, hlogD0]; push_cast
      have h1 : 1000 * (10 ^ 12 * C_lin) ^ (10 : ℕ) ≤ Real.log (X : ℝ) :=
        le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hlogX_big
      nlinarith
    have hge : (10 ^ 12 * C_lin) ^ (10 : ℕ) ≤ Real.log (D₀ ^ 2) := by
      have : (0 : ℝ) ≤ (10 ^ 12 * C_lin) ^ (10 : ℕ) := by positivity
      linarith
    have hlog_pos : 0 < Real.log (D₀ ^ 2) := by rw [Real.log_pow, hlogD0]; push_cast; linarith
    have hrpow : (10 ^ 12 * C_lin) ≤ (Real.log (D₀ ^ 2)) ^ (1 / 10 : ℝ) := by
      have h1 := Real.rpow_le_rpow (by positivity) hge (by norm_num : (0 : ℝ) ≤ 1 / 10)
      have h10 : ((10 : ℕ) : ℝ) * (1 / 10 : ℝ) = 1 := by norm_num
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), h10, Real.rpow_one] at h1
      exact h1
    rw [Real.rpow_neg hlog_pos.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hlog_pos _)]
    have hrew : 1 / (10 ^ 12 : ℝ) * (Real.log (D₀ ^ 2)) ^ (1 / 10 : ℝ) = (Real.log (D₀ ^ 2)) ^ (1 / 10 : ℝ) / 10 ^ 12 := by ring
    rw [hrew, le_div_iff₀ (by positivity)]; linarith
  have hsum10 : ∑ p ∈ (Finset.Ico ⌈z₀⌉₊ ⌈z⌉₊).filter Nat.Prime, omegaQuad g p ≤ 10 := by
    have hm := (abs_le.mp (hmert_sum z₀ z (by linarith) hz0_le_z)).2
    have hlog_rat : Real.log (Real.log z / Real.log z₀) ≤ 9 := by
      have hrat : Real.log z / Real.log z₀ = 43240 / 9 := by
        rw [hlogz, hlogz0]; field_simp [show Real.log (X : ℝ) ≠ 0 by linarith]; ring
      rw [hrat]
      have h1 : (43240 / 9 : ℝ) ≤ Real.exp 9 := by
        have he1 : (27 / 10 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have he3 : (19 : ℝ) ≤ Real.exp 3 := by
          have hcube : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
          rw [hcube]; exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) he1 3)
        have he9 : (19 : ℝ) ^ 3 ≤ Real.exp 9 := by
          have : Real.exp 9 = (Real.exp 3) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
          rw [this]; exact pow_le_pow_left₀ (by norm_num) he3 3
        linarith [show (43240 / 9 : ℝ) ≤ (19 : ℝ) ^ 3 by norm_num]
      have h2 := Real.log_le_log (by norm_num) h1; rwa [Real.log_exp] at h2
    have hcm_le1 : Cm / Real.log z₀ ≤ 1 := by
      rw [div_le_one (by linarith), hlogz0]
      have h1 : 20000 * (Cm + L_g + 100) ≤ Real.log (X : ℝ) :=
        le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hlogX_big
      linarith
    linarith
  have hrat10000 : VQuad g z₀ / VQuad g z ≤ 10000 := by
    have hm := hmert_V z₀ z (by linarith) hz0_le_z
    have hrat : Real.log z / Real.log z₀ = 43240 / 9 := by
      rw [hlogz, hlogz0]; field_simp [show Real.log (X : ℝ) ≠ 0 by linarith]; ring
    have hlg_le1 : L_g / Real.log z₀ ≤ 1 := by
      rw [div_le_one (by linarith), hlogz0]
      have h1 : 20000 * (Cm + L_g + 100) ≤ Real.log (X : ℝ) :=
        le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hlogX_big
      linarith
    rw [hrat] at hm; nlinarith
  -- Restrict to splitting primes Q_all ⊆ (Ico ⌈z⌉₊ ⌈y⌉₊).filter Nat.Prime
  let Q_all := (Finset.Ico ⌈z⌉₊ ⌈y⌉₊).filter (fun q => q.Prime ∧ ¬(q ∣ g.badMod) ∧ g.rho q = 2)
  have hQ_sub : Q_all ⊆ (Finset.Ico ⌈z⌉₊ ⌈y⌉₊).filter Nat.Prime := fun q hq => by
    have hm := Finset.mem_filter.mp hq; exact Finset.mem_filter.mpr ⟨hm.1, hm.2.1⟩
  have hLHS_eq_Qall :
      ∑ q ∈ (Finset.Ico ⌈z⌉₊ ⌈y⌉₊).filter Nat.Prime,
        (1 - Real.log (q : ℝ) / Real.log y) *
          (((Finset.Icc 1 X).filter (fun (k : ℕ) =>
            ((q : ℤ) ∣ g.eval (k : ℤ)) ∧
            ∀ p : ℕ, p.Prime → (p : ℝ) < z → ¬((p : ℤ) ∣ g.eval (k : ℤ)))).card : ℝ) =
      ∑ q ∈ Q_all,
        (1 - Real.log (q : ℝ) / Real.log y) *
          (((Finset.Icc 1 X).filter (fun (k : ℕ) =>
            ((q : ℤ) ∣ g.eval (k : ℤ)) ∧
            ∀ p : ℕ, p.Prime → (p : ℝ) < z → ¬((p : ℤ) ∣ g.eval (k : ℤ)))).card : ℝ) := by
    symm
    refine Finset.sum_subset hQ_sub fun q hq hnot => ?_
    have hm := Finset.mem_filter.mp hq
    have hemp : (Finset.Icc 1 X).filter (fun (k : ℕ) =>
        ((q : ℤ) ∣ g.eval (k : ℤ)) ∧
        ∀ p : ℕ, p.Prime → (p : ℝ) < z → ¬((p : ℤ) ∣ g.eval (k : ℤ))) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro k _ ⟨hqd, _⟩
      have hnbad : ¬(q ∣ g.badMod) := fun hbad =>
        hm.2.not_dvd_one ((hcop (k : ℤ)).gcd_eq_one ▸ Nat.dvd_gcd (Int.natCast_dvd.mp hqd) hbad)
      have hrho2 : g.rho q = 2 := by
        rcases rho_prime_zero_or_two g hm.2 hnbad with h0 | h2
        · exact absurd h0 (rho_ne_zero_of_dvd_eval g hm.2 hqd)
        · exact h2
      exact hnot (Finset.mem_filter.mpr ⟨hm.1, hm.2, hnbad, hrho2⟩)
    rw [hemp]; simp
  have hRHS_ge_Qall :
      ∑ q ∈ Q_all,
        (1 - Real.log (q : ℝ) / Real.log y) * omegaQuad g q *
          (GaussianChen.sieveConst * richertFUb (Real.log (D₁ / (q : ℝ)) / Real.log z) + 1 / 50000) ≤
      ∑ q ∈ (Finset.Ico ⌈z⌉₊ ⌈y⌉₊).filter Nat.Prime,
        (1 - Real.log (q : ℝ) / Real.log y) * omegaQuad g q *
          (GaussianChen.sieveConst * richertFUb (Real.log (D₁ / (q : ℝ)) / Real.log z) + 1 / 50000) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg hQ_sub fun q hq _ => ?_
    have hqI := Finset.mem_Ico.mp (Finset.mem_filter.mp hq).1
    have hq_lo : z ≤ (q : ℝ) := (Nat.le_ceil z).trans (by exact_mod_cast hqI.1)
    have hq_hi : (q : ℝ) < y := Nat.lt_ceil.mp hqI.2
    have h1y : 0 ≤ 1 - Real.log (q : ℝ) / Real.log y := by
      have h1 : Real.log (q : ℝ) / Real.log y ≤ 1 :=
        (div_le_one (by rw [hlogy]; linarith)).mpr (Real.log_le_log (by linarith) hq_hi.le)
      linarith
    have hF_nn : 0 ≤ richertFUb (Real.log (D₁ / (q : ℝ)) / Real.log z) := by
      have hDq_gt1 : 1 < D₁ / (q : ℝ) := by
        rw [one_lt_div (by linarith)]
        exact lt_of_lt_of_le hq_hi (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
      have hs_pos : 0 < Real.log (D₁ / (q : ℝ)) / Real.log z := div_pos (Real.log_pos hDq_gt1) (by linarith)
      unfold richertFUb; split_ifs <;> positivity
    exact mul_nonneg (mul_nonneg h1y (omegaQuad_nonneg g q)) (by linarith [mul_nonneg GaussianChen.sieveConst_pos.le hF_nn])
  -- Setup L₀, L₁, and box partition Q_all = Q_boxes.biUnion B
  let L₀ := splittingList g 0 ⌈z₀⌉₊ id
  let L₁ := splittingList g ⌈z₀⌉₊ ⌈z⌉₊ P_box
  let ind : ℕ → ℕ → ℝ := fun k d => if (d : ℤ) ∣ g.eval (k : ℤ) then 1 else 0
  let Act₀ := L₀.toFinset.powerset.filter (fun T => wfActive true D₀ (T.val.sort (· ≥ ·)))
  have hL0_pr : ∀ p ∈ L₀, p.Prime := fun p hp => ((splittingList_mem g 0 ⌈z₀⌉₊ id p).mp hp).2.1
  have hL0_nbad : ∀ p ∈ L₀, p.Prime ∧ ¬(p ∣ g.badMod) := fun p hp =>
    let hm := (splittingList_mem g 0 ⌈z₀⌉₊ id p).mp hp; ⟨hm.2.1, hm.2.2.1⟩
  have hG0 := wfG_L0_bounds g hLg (by linarith) hmert_V hmain (by linarith) hz0_le_D0 hlog_D0z0 hC_err0
  let Q_boxes := Q_all.image P_box
  let B : ℕ → Finset ℕ := fun Q => Q_all.filter (fun q => P_box q = Q)
  let c : ℕ → ℝ := fun q => 1 - Real.log (q : ℝ) / Real.log y
  have hQ_part : Q_all = Q_boxes.biUnion B := by
    ext q; simp only [Q_boxes, B, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
    exact ⟨fun hq => ⟨P_box q, ⟨q, hq, rfl⟩, hq, rfl⟩, fun ⟨_, _, hq, _⟩ => hq⟩
  have hQ_disj : Set.PairwiseDisjoint (↑Q_boxes : Set ℕ) B := by
    intro Q₁ _ Q₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro q h1 h2; exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  -- Per-box bound for every Q ∈ Q_boxes
  have hbox_bound : ∀ Q ∈ Q_boxes,
      ∑ q ∈ B Q, c q *
        (((Finset.Icc 1 X).filter (fun (k : ℕ) =>
          ((q : ℤ) ∣ g.eval (k : ℤ)) ∧
          ∀ p : ℕ, p.Prime → (p : ℝ) < z → ¬((p : ℤ) ∣ g.eval (k : ℤ)))).card : ℝ) ≤
      (X : ℝ) * VQuad g z *
        (∑ q ∈ B Q, c q * omegaQuad g q *
          (GaussianChen.sieveConst * richertFUb (Real.log (D₁ / (q : ℝ)) / Real.log z) + 1 / 50000)) +
      C_err * (X : ℝ) ^ (19999 / 20000 : ℝ) := by
    intro Q hQ
    obtain ⟨q₀, hq₀_all, hQ_eq0⟩ := Finset.mem_image.mp hQ
    have hq₀_I := Finset.mem_Ico.mp (Finset.mem_filter.mp hq₀_all).1
    have hq₀_pr := (Finset.mem_filter.mp hq₀_all).2.1
    have hq₀_lo : z ≤ (q₀ : ℝ) := (Nat.le_ceil z).trans (by exact_mod_cast hq₀_I.1)
    have hq₀_hi : (q₀ : ℝ) < y := Nat.lt_ceil.mp hq₀_I.2
    have hηq₀ : 1 ≤ η * (q₀ : ℝ) := by dsimp only [η]; rw [one_div_mul_eq_div, one_le_div (by positivity)]; linarith
    have hQ_ge_z : z ≤ (Q : ℝ) := hq₀_lo.trans (by rw [← hQ_eq0]; exact_mod_cast boxRoundUp_ge hη0 hq₀_pr.two_le)
    have hQ_lt_y : (Q : ℝ) < (1 + 2 * η) * y := by
      rw [← hQ_eq0]; exact (boxRoundUp_lt hη0 hq₀_pr.two_le hηq₀).trans (mul_lt_mul_of_pos_left hq₀_hi (by positivity))
    have hQ_le_995 : (Q : ℝ) ≤ (X : ℝ) ^ (995 / 1000 : ℝ) := by
      have h2_le : (1 + 2 * η) ≤ (X : ℝ) ^ (995 / 1000 - 1081 / 1090 : ℝ) := by
        have h1 : (1 : ℝ) ≤ (995 / 1000 - 1081 / 1090 : ℝ) * Real.log (X : ℝ) := by linarith
        have h2 : (1 + 2 * η) ≤ Real.exp 1 := by dsimp only [η]; linarith [Real.add_one_le_exp (1 : ℝ)]
        calc 1 + 2 * η ≤ Real.exp 1 := h2
          _ ≤ Real.exp ((995 / 1000 - 1081 / 1090 : ℝ) * Real.log (X : ℝ)) := Real.exp_le_exp.mpr h1
          _ = (X : ℝ) ^ (995 / 1000 - 1081 / 1090 : ℝ) := by rw [Real.rpow_def_of_pos hX_pos, mul_comm]
      calc (Q : ℝ) ≤ (1 + 2 * η) * y := hQ_lt_y.le
        _ ≤ (X : ℝ) ^ (995 / 1000 - 1081 / 1090 : ℝ) * y := mul_le_mul_of_nonneg_right h2_le hy_pos.le
        _ = (X : ℝ) ^ (995 / 1000 : ℝ) := by dsimp only [y]; rw [← Real.rpow_add hX_pos]; norm_num
    set D_eff : ℝ := D₁ / (Q : ℝ)
    set z_q : ℝ := min ((1 + 2 * η) * z) D_eff
    let L₁_Q := L₁.filter (fun p => decide ((P_box p : ℝ) ≤ z_q))
    have hDeff_ge : (1 / 2 : ℝ) * (X : ℝ) ^ (9729 / 109000 : ℝ) ≤ D_eff := by
      have hQ_le_2y : (Q : ℝ) ≤ 2 * y := hQ_lt_y.le.trans (by dsimp only [η]; nlinarith)
      have h1 : D₁ / (2 * y) ≤ D_eff := div_le_div_of_nonneg_left hD1_pos.le (by linarith) hQ_le_2y
      have h2 : D₁ / (2 * y) = (1 / 2 : ℝ) * (X : ℝ) ^ (9729 / 109000 : ℝ) := by
        have hrew : D₁ / (2 * y) = (1 / 2 : ℝ) * (D₁ / y) := by ring
        rw [hrew]; dsimp only [D₁, y]; rw [← Real.rpow_sub hX_pos]; norm_num
      linarith
    have hDeff_ge_D0 : D₀ ≤ D_eff := by
      have h1 : (2 : ℝ) * D₀ ≤ (X : ℝ) ^ (9729 / 109000 : ℝ) := by
        have h2 : (2 : ℝ) ≤ (X : ℝ) ^ (9729 / 109000 - 10 / 10000 : ℝ) := by
          have ha : (1 : ℝ) ≤ (9729 / 109000 - 10 / 10000 : ℝ) * Real.log (X : ℝ) := by linarith
          calc (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
            _ ≤ Real.exp ((9729 / 109000 - 10 / 10000 : ℝ) * Real.log (X : ℝ)) := Real.exp_le_exp.mpr ha
            _ = (X : ℝ) ^ (9729 / 109000 - 10 / 10000 : ℝ) := by rw [Real.rpow_def_of_pos hX_pos, mul_comm]
        calc 2 * D₀ ≤ (X : ℝ) ^ (9729 / 109000 - 10 / 10000 : ℝ) * D₀ := mul_le_mul_of_nonneg_right h2 hD0_pos.le
          _ = (X : ℝ) ^ (9729 / 109000 : ℝ) := by dsimp only [D₀]; rw [← Real.rpow_add hX_pos]; norm_num
      linarith
    have hDeff_big : (1 + 2 * η) * z₀ ≤ D_eff := by
      have h2z0 : (1 + 2 * η) * z₀ ≤ D₀ := by
        have h2 : (1 + 2 * η) ≤ (X : ℝ) ^ (10 / 10000 - 1 / 20000 : ℝ) := by
          have ha : (1 : ℝ) ≤ (10 / 10000 - 1 / 20000 : ℝ) * Real.log (X : ℝ) := by linarith
          calc 1 + 2 * η ≤ Real.exp 1 := by dsimp only [η]; linarith [Real.add_one_le_exp (1 : ℝ)]
            _ ≤ Real.exp ((10 / 10000 - 1 / 20000 : ℝ) * Real.log (X : ℝ)) := Real.exp_le_exp.mpr ha
            _ = (X : ℝ) ^ (10 / 10000 - 1 / 20000 : ℝ) := by rw [Real.rpow_def_of_pos hX_pos, mul_comm]
        calc (1 + 2 * η) * z₀ ≤ (X : ℝ) ^ (10 / 10000 - 1 / 20000 : ℝ) * z₀ := mul_le_mul_of_nonneg_right h2 hz0_pos.le
          _ = D₀ := by dsimp only [z₀, D₀]; rw [← Real.rpow_add hX_pos]; norm_num
      exact h2z0.trans hDeff_ge_D0
    have hlogwQ : 10 ^ 8 * L_g ≤ Real.log (D_eff / (1 + 2 * η)) := by
      have hge4 : (1 / 4 : ℝ) * (X : ℝ) ^ (9729 / 109000 : ℝ) ≤ D_eff / (1 + 2 * η) := by
        rw [le_div_iff₀ (by positivity)]
        have h1 : (1 + 2 * η) ≤ 2 := by dsimp only [η]; norm_num
        nlinarith [Real.rpow_pos_of_pos hX_pos (9729 / 109000 : ℝ)]
      have hlog_le : Real.log ((1 / 4 : ℝ) * (X : ℝ) ^ (9729 / 109000 : ℝ)) ≤ Real.log (D_eff / (1 + 2 * η)) :=
        Real.log_le_log (by positivity) hge4
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hX_pos] at hlog_le
      have hlog14 : -4 ≤ Real.log (1 / 4 : ℝ) := by
        rw [one_div, Real.log_inv]; linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
      have hB2 : 200 * (10 ^ 8 * L_g + 10) ≤ Real.log (X : ℝ) :=
        le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hlogX_big
      linarith
    have hC_err_Q : C_lin * (Real.log (D_eff ^ 2)) ^ (-(1 / 10 : ℝ)) ≤ 1 / (10 ^ 7 : ℝ) := by
      have hlog0_pos : 0 < Real.log (D₀ ^ 2) := by rw [Real.log_pow, hlogD0]; push_cast; linarith
      have hlog_le : Real.log (D₀ ^ 2) ≤ Real.log (D_eff ^ 2) :=
        Real.log_le_log (by positivity) (pow_le_pow_left₀ hD0_pos.le hDeff_ge_D0 2)
      have hrpow : (Real.log (D_eff ^ 2)) ^ (-(1 / 10 : ℝ)) ≤ (Real.log (D₀ ^ 2)) ^ (-(1 / 10 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hlog0_pos hlog_le (by norm_num)
      exact (mul_le_mul_of_nonneg_left hrpow (by linarith)).trans (hC_err0.trans (by norm_num))
    -- Pointwise upper sieve bound for each q ∈ B Q
    have hL1Q_nd : L₁_Q.Nodup := (splittingList_nodup ..).filter _
    have hL1Q_sort : L₁_Q.Pairwise (fun a b => P_box b ≤ P_box a) := (splittingList_pairwise ..).filter _
    have hL1Q_pr : ∀ p ∈ L₁_Q, p.Prime := fun p hp =>
      ((splittingList_mem g ⌈z₀⌉₊ ⌈z⌉₊ P_box p).mp (List.mem_filter.mp hp).1).2.1
    have hL1Q_nbad : ∀ p ∈ L₁_Q, p.Prime ∧ ¬(p ∣ g.badMod) := fun p hp =>
      let hm := (splittingList_mem g ⌈z₀⌉₊ ⌈z⌉₊ P_box p).mp (List.mem_filter.mp hp).1; ⟨hm.2.1, hm.2.2.1⟩
    have hdisj01Q : ∀ p ∈ L₀, ∀ r ∈ L₁_Q, p ≠ r := by
      intro p hp r hr heq; subst heq
      have h1 := (Finset.mem_Ico.mp ((splittingList_mem g 0 ⌈z₀⌉₊ id p).mp hp).1).2
      have h2 := (Finset.mem_Ico.mp ((splittingList_mem g ⌈z₀⌉₊ ⌈z⌉₊ P_box p).mp (List.mem_filter.mp hr).1).1).1; omega
    have hq_upper : ∀ q ∈ B Q,
        (((Finset.Icc 1 X).filter (fun (k : ℕ) =>
          ((q : ℤ) ∣ g.eval (k : ℤ)) ∧
          ∀ p : ℕ, p.Prime → (p : ℝ) < z → ¬((p : ℤ) ∣ g.eval (k : ℤ)))).card : ℝ) ≤
        (X : ℝ) * omegaQuad g q * wfG id (omegaQuad g) true D₀ L₀ * wfG P_box (omegaQuad g) true D_eff L₁_Q +
        ∑ T ∈ Act₀, (-1 : ℝ) ^ T.card * wfSum P_box (quadRem g X) true D_eff (q * ∏ p ∈ T, p) L₁_Q := by
      intro q hq
      have hq_all := (Finset.mem_filter.mp hq).1
      have hq_I := Finset.mem_Ico.mp (Finset.mem_filter.mp hq_all).1
      have hq_pr := (Finset.mem_filter.mp hq_all).2.1
      have hq_nbad := (Finset.mem_filter.mp hq_all).2.2.1
      have hq_lo : z ≤ (q : ℝ) := (Nat.le_ceil z).trans (by exact_mod_cast hq_I.1)
      have hcop_q0 : ∀ p ∈ L₀, ¬(p ∣ q) := by
        intro p hp hdiv
        have hlt : (p : ℝ) < z₀ := Nat.lt_ceil.mp (Finset.mem_Ico.mp ((splittingList_mem g 0 ⌈z₀⌉₊ id p).mp hp).1).2
        have hpeq := (Nat.prime_dvd_prime_iff_eq (hL0_pr p hp) hq_pr).mp hdiv
        subst hpeq; linarith
      have hcop_q1 : ∀ p ∈ L₁_Q, ¬(p ∣ q) := by
        intro p hp hdiv
        have hlt : (p : ℝ) < z := Nat.lt_ceil.mp (Finset.mem_Ico.mp ((splittingList_mem g ⌈z₀⌉₊ ⌈z⌉₊ P_box p).mp (List.mem_filter.mp hp).1).1).2
        have hpeq := (Nat.prime_dvd_prime_iff_eq (hL1Q_pr p hp) hq_pr).mp hdiv
        subst hpeq; linarith
      have hpt : ∀ k ∈ Finset.Icc 1 X,
          (if ((q : ℤ) ∣ g.eval (k : ℤ)) ∧ ∀ p : ℕ, p.Prime → (p : ℝ) < z → ¬((p : ℤ) ∣ g.eval (k : ℤ)) then (1 : ℝ) else 0) ≤
          wfSum id (ind k) true D₀ 1 L₀ * wfSum P_box (ind k) true D_eff q L₁_Q := by
        intro k _
        let I₀ : ℝ := if ∀ p ∈ L₀, ¬(p ∣ (g.eval (k : ℤ)).natAbs) then 1 else 0
        let I₁ : ℝ := if q ∣ (g.eval (k : ℤ)).natAbs ∧ ∀ p ∈ L₁_Q, ¬(p ∣ (g.eval (k : ℤ)).natAbs) then 1 else 0
        have hs0 := wfSum_sift_bounds id ({k} : Finset ℕ) (fun _ => (1 : ℝ)) (fun _ _ => zero_le_one)
          (fun (x : ℕ) => (g.eval (x : ℤ)).natAbs) D₀ 1 L₀ hL0_pr (splittingList_nodup ..) (fun p hp => (hL0_pr p hp).not_dvd_one)
        have hs1 := wfSum_sift_bounds P_box ({k} : Finset ℕ) (fun _ => (1 : ℝ)) (fun _ _ => zero_le_one)
          (fun (x : ℕ) => (g.eval (x : ℤ)).natAbs) D_eff q L₁_Q hL1Q_pr hL1Q_nd hcop_q1
        have hA : (fun d => ∑ _x ∈ ({k} : Finset ℕ).filter (fun (x : ℕ) => d ∣ (g.eval (x : ℤ)).natAbs), (1 : ℝ)) = ind k := by
          ext d; rw [Finset.sum_filter, Finset.sum_singleton]; dsimp only [ind]; simp only [Int.natCast_dvd]
        have hS0 : (∑ _x ∈ ({k} : Finset ℕ).filter (fun (x : ℕ) => 1 ∣ (g.eval (x : ℤ)).natAbs ∧ ∀ p ∈ L₀, ¬p ∣ (g.eval (x : ℤ)).natAbs), (1 : ℝ)) = I₀ := by
          rw [Finset.sum_filter, Finset.sum_singleton]; dsimp only [I₀]; simp only [one_dvd, true_and]
        have hS1 : (∑ _x ∈ ({k} : Finset ℕ).filter (fun (x : ℕ) => q ∣ (g.eval (x : ℤ)).natAbs ∧ ∀ p ∈ L₁_Q, ¬p ∣ (g.eval (x : ℤ)).natAbs), (1 : ℝ)) = I₁ := by
          rw [Finset.sum_filter, Finset.sum_singleton]
        rw [hA, hS0] at hs0; rw [hA, hS1] at hs1
        have hle_I : (if ((q : ℤ) ∣ g.eval (k : ℤ)) ∧ ∀ p : ℕ, p.Prime → (p : ℝ) < z → ¬((p : ℤ) ∣ g.eval (k : ℤ)) then (1 : ℝ) else 0) ≤ I₀ * I₁ := by
          by_cases hcond : ((q : ℤ) ∣ g.eval (k : ℤ)) ∧ ∀ p : ℕ, p.Prime → (p : ℝ) < z → ¬((p : ℤ) ∣ g.eval (k : ℤ))
          · rw [if_pos hcond]
            have hsp := (sift_splitting_iff g hcop P_box hz0_pos.le hz0_le_z k).mp hcond.2
            have h0 : I₀ = 1 := if_pos hsp.1
            have h1 : I₁ = 1 := if_pos ⟨Int.natCast_dvd.mp hcond.1, fun p hp => hsp.2 p (List.mem_filter.mp hp).1⟩
            rw [h0, h1, mul_one]
          · rw [if_neg hcond]; dsimp only [I₀, I₁]; split_ifs <;> norm_num
        exact hle_I.trans (two_stage_pointwise_bounds
          (by change 0 ≤ if _ then (1 : ℝ) else 0; split_ifs <;> norm_num)
          (by change 0 ≤ if _ then (1 : ℝ) else 0; split_ifs <;> norm_num)
          (by change (if _ then (1 : ℝ) else 0) ≤ 1; split_ifs <;> norm_num)
          hs0.1 hs0.2 hs1.1 hs1.2).2
      have hsum_le : (((Finset.Icc 1 X).filter (fun (k : ℕ) =>
            ((q : ℤ) ∣ g.eval (k : ℤ)) ∧
            ∀ p : ℕ, p.Prime → (p : ℝ) < z → ¬((p : ℤ) ∣ g.eval (k : ℤ)))).card : ℝ) ≤
          ∑ k ∈ Finset.Icc 1 X, wfSum id (ind k) true D₀ 1 L₀ * wfSum P_box (ind k) true D_eff q L₁_Q := by
        rw [← Finset.sum_boole]; exact Finset.sum_le_sum hpt
      have htwo := sum_two_stage_wfSum_eq g X q P_box true true D₀ D_eff L₀ L₁_Q
        (splittingList_nodup ..) (splittingList_pairwise ..) hL0_nbad (fun h => by cases h)
        hL1Q_pr hdisj01Q hcop_q0 hcop_q1 hq_pr.pos
      dsimp only at htwo
      set A₀_q := Act₀.image (fun T => q * ∏ p ∈ T, p)
      set w₀_q : ℕ → ℝ := fun a => if h : ∃ T ∈ Act₀, q * ∏ p ∈ T, p = a then (-1 : ℝ) ^ h.choose.card else 0
      have hinj_q : Set.InjOn (fun T : Finset ℕ => q * ∏ p ∈ T, p) ↑Act₀ := by
        intro T₁ h1 T₂ h2 heq
        exact (prod_disjoint_primes_inj (U := L₀.toFinset)
          (fun p hp => hL0_pr p (List.mem_toFinset.mp hp)) hq_pr.pos hq_pr.pos
          (fun p hp => hcop_q0 p (List.mem_toFinset.mp hp))
          (fun p hp => hcop_q0 p (List.mem_toFinset.mp hp))
          (Finset.mem_powerset.mp (Finset.mem_filter.mp h1).1)
          (Finset.mem_powerset.mp (Finset.mem_filter.mp h2).1) heq).2
      have hwq_val : ∀ T ∈ Act₀, w₀_q (q * ∏ p ∈ T, p) = (-1 : ℝ) ^ T.card := by
        intro T hT; have hex : ∃ T' ∈ Act₀, q * ∏ p ∈ T', p = q * ∏ p ∈ T, p := ⟨T, hT, rfl⟩
        dsimp only [w₀_q]; rw [dif_pos hex, hinj_q hex.choose_spec.1 hT hex.choose_spec.2]
      have hqc_split : (fun d => (quadCount g X d : ℝ)) = fun d => (X : ℝ) * ((g.rho d : ℝ) / (d : ℝ)) + quadRem g X d := by
        ext d; unfold quadRem; ring
      have hsplit_q : ∑ a ∈ A₀_q, w₀_q a * wfSum P_box (fun d => (quadCount g X d : ℝ)) true D_eff a L₁_Q =
          (X : ℝ) * omegaQuad g q * wfG id (omegaQuad g) true D₀ L₀ * wfG P_box (omegaQuad g) true D_eff L₁_Q +
          ∑ T ∈ Act₀, (-1 : ℝ) ^ T.card * wfSum P_box (quadRem g X) true D_eff (q * ∏ p ∈ T, p) L₁_Q := by
        rw [hqc_split]
        have hlin : ∀ a ∈ A₀_q, w₀_q a * wfSum P_box (fun d => (X : ℝ) * ((g.rho d : ℝ) / (d : ℝ)) + quadRem g X d) true D_eff a L₁_Q =
            (X : ℝ) * (w₀_q a * ((g.rho a : ℝ) / (a : ℝ))) * wfG P_box (omegaQuad g) true D_eff L₁_Q +
            w₀_q a * wfSum P_box (quadRem g X) true D_eff a L₁_Q := by
          intro a ha
          rw [wfSum_linear, wfSum_rho_div_eq_mul_wfG g P_box true D_eff a L₁_Q hL1Q_nbad hL1Q_nd
            (fun p hp => ((hL1Q_pr p hp).coprime_iff_not_dvd.mpr ((htwo.1 a ha).2.2.1 p hp)).symm)]
          ring
        rw [Finset.sum_congr rfl hlin, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
        have hmain_q : ∑ a ∈ A₀_q, w₀_q a * ((g.rho a : ℝ) / (a : ℝ)) = omegaQuad g q * wfG id (omegaQuad g) true D₀ L₀ := by
          rw [sum_A0_w0_eq_wfSum q (fun d => (g.rho d : ℝ) / (d : ℝ)) true D₀ L₀ (splittingList_nodup ..)
            (splittingList_pairwise ..) hL0_pr (fun h => by cases h) hcop_q0 hq_pr.pos,
            wfSum_rho_div_eq_mul_wfG g id true D₀ q L₀ hL0_nbad (splittingList_nodup ..)
              (fun p hp => ((hL0_pr p hp).coprime_iff_not_dvd.mpr (hcop_q0 p hp)).symm)]
          congr 1; unfold omegaQuad; rw [if_pos ⟨hq_pr, hq_nbad⟩]
        have hrem_q : ∑ a ∈ A₀_q, w₀_q a * wfSum P_box (quadRem g X) true D_eff a L₁_Q =
            ∑ T ∈ Act₀, (-1 : ℝ) ^ T.card * wfSum P_box (quadRem g X) true D_eff (q * ∏ p ∈ T, p) L₁_Q := by
          rw [Finset.sum_image hinj_q]
          exact Finset.sum_congr rfl fun T hT => by rw [hwq_val T hT]
        rw [hmain_q, hrem_q]; ring
      rw [htwo.2, hsplit_q] at hsum_le; exact hsum_le
    -- Multiply by c q ≥ 0, sum over q ∈ B Q, and apply bilinear dispersion to the pooled remainder!
    have hc_bds : ∀ q ∈ B Q, 0 ≤ c q ∧ c q ≤ 1 := by
      intro q hq
      have hqI := Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      have hq_lo : z ≤ (q : ℝ) := (Nat.le_ceil z).trans (by exact_mod_cast hqI.1)
      have hq_hi : (q : ℝ) < y := Nat.lt_ceil.mp hqI.2
      have hlogy_pos : 0 < Real.log y := by rw [hlogy]; linarith
      have hlogq_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by linarith)
      have h1 : Real.log (q : ℝ) / Real.log y ≤ 1 := (div_le_one hlogy_pos).mpr (Real.log_le_log (by linarith) hq_hi.le)
      exact ⟨by dsimp only [c]; linarith, by dsimp only [c]; linarith [div_nonneg hlogq_nn hlogy_pos.le]⟩
    have hpool_rem :
        |∑ q ∈ B Q, c q * ∑ T ∈ Act₀, (-1 : ℝ) ^ T.card * wfSum P_box (quadRem g X) true D_eff (q * ∏ p ∈ T, p) L₁_Q| ≤
        C_err * (X : ℝ) ^ (19999 / 20000 : ℝ) := by
      let f_prod : ℕ × Finset ℕ → ℕ := fun x => x.1 * ∏ p ∈ x.2, p
      have hinj_BQ : Set.InjOn f_prod ↑(B Q ×ˢ Act₀) := by
        intro x₁ hx₁ x₂ hx₂ heq
        dsimp only [f_prod] at heq
        rcases Finset.mem_product.mp hx₁ with ⟨hq1, hT1⟩
        rcases Finset.mem_product.mp hx₂ with ⟨hq2, hT2⟩
        have hq1_pr := (Finset.mem_filter.mp (Finset.mem_filter.mp hq1).1).2.1
        have hq2_pr := (Finset.mem_filter.mp (Finset.mem_filter.mp hq2).1).2.1
        have hq1_lo : z ≤ (x₁.1 : ℝ) := (Nat.le_ceil z).trans (by exact_mod_cast (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq1).1).1).1)
        have hq2_lo : z ≤ (x₂.1 : ℝ) := (Nat.le_ceil z).trans (by exact_mod_cast (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq2).1).1).1)
        have hnot_T2 : ¬(x₁.1 ∣ ∏ p ∈ x₂.2, p) := by
          intro hdiv
          obtain ⟨p, hp, hqp⟩ := prime_dvd_finset_prod hq1_pr x₂.2 hdiv
          have hpL := List.mem_toFinset.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hT2).1 hp)
          have hpeq := (Nat.prime_dvd_prime_iff_eq hq1_pr (hL0_pr p hpL)).mp hqp
          have hlt : (p : ℝ) < z₀ := Nat.lt_ceil.mp (Finset.mem_Ico.mp ((splittingList_mem g 0 ⌈z₀⌉₊ id p).mp hpL).1).2
          rw [hpeq] at hq1_lo; linarith
        have hq_eq : x₁.1 = x₂.1 := by
          have hdvd : x₁.1 ∣ x₂.1 * ∏ p ∈ x₂.2, p := heq ▸ dvd_mul_right x₁.1 _
          rcases hq1_pr.dvd_mul.mp hdvd with h12 | h1T
          · exact (Nat.prime_dvd_prime_iff_eq hq1_pr hq2_pr).mp h12
          · exact absurd h1T hnot_T2
        have hcop_x1 : ∀ p ∈ L₀.toFinset, ¬(p ∣ x₁.1) := by
          intro p hp hdiv
          have hpL := List.mem_toFinset.mp hp
          have hlt : (p : ℝ) < z₀ := Nat.lt_ceil.mp (Finset.mem_Ico.mp ((splittingList_mem g 0 ⌈z₀⌉₊ id p).mp hpL).1).2
          have hpeq := (Nat.prime_dvd_prime_iff_eq (hL0_pr p hpL) hq1_pr).mp hdiv
          rw [hpeq] at hlt; linarith
        have hT_eq : x₁.2 = x₂.2 := (prod_disjoint_primes_inj (U := L₀.toFinset)
          (fun p hp => hL0_pr p (List.mem_toFinset.mp hp)) hq1_pr.pos hq1_pr.pos hcop_x1 hcop_x1
          (Finset.mem_powerset.mp (Finset.mem_filter.mp hT1).1)
          (Finset.mem_powerset.mp (Finset.mem_filter.mp hT2).1) (hq_eq ▸ heq)).2
        exact Prod.ext hq_eq hT_eq
      let A_Q := (B Q ×ˢ Act₀).image f_prod
      let w_Q : ℕ → ℝ := fun a => if h : ∃ x ∈ B Q ×ˢ Act₀, f_prod x = a then c h.choose.1 * (-1 : ℝ) ^ h.choose.2.card else 0
      have hwQ_val : ∀ x ∈ B Q ×ˢ Act₀, w_Q (f_prod x) = c x.1 * (-1 : ℝ) ^ x.2.card := by
        intro x hx; have hex : ∃ y ∈ B Q ×ˢ Act₀, f_prod y = f_prod x := ⟨x, hx, rfl⟩
        dsimp only [w_Q]; rw [dif_pos hex, hinj_BQ hex.choose_spec.1 hx hex.choose_spec.2]
      have hrew_sum : ∑ q ∈ B Q, c q * ∑ T ∈ Act₀, (-1 : ℝ) ^ T.card * wfSum P_box (quadRem g X) true D_eff (q * ∏ p ∈ T, p) L₁_Q =
          ∑ a ∈ A_Q, w_Q a * wfSum P_box (quadRem g X) true D_eff a L₁_Q := by
        rw [Finset.sum_image hinj_BQ, Finset.sum_product]
        refine Finset.sum_congr rfl fun q hq => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun T hT => ?_
        rw [hwQ_val (q, T) (Finset.mem_product.mpr ⟨hq, hT⟩)]; dsimp only [f_prod]; ring
      rw [hrew_sum]
      have hAQ_props : ∀ a ∈ A_Q, 1 ≤ a ∧ Squarefree a ∧ Nat.Coprime a g.badMod ∧
          (a : ℝ) ≤ (Q : ℝ) * (X : ℝ) ^ (10 / 10000 : ℝ) ∧ (∀ p ∈ L₁_Q, ¬(p ∣ a)) ∧ |w_Q a| ≤ 1 := by
        intro a ha
        rcases Finset.mem_image.mp ha with ⟨⟨q, T⟩, hqT, rfl⟩
        rcases Finset.mem_product.mp hqT with ⟨hq, hT⟩
        have hq_all := (Finset.mem_filter.mp hq).1
        have hq_pr := (Finset.mem_filter.mp hq_all).2.1
        have hq_nbad := (Finset.mem_filter.mp hq_all).2.2.1
        have hq_Peq : P_box q = Q := (Finset.mem_filter.mp hq).2
        have hq_lo : z ≤ (q : ℝ) := (Nat.le_ceil z).trans (by exact_mod_cast (Finset.mem_Ico.mp (Finset.mem_filter.mp hq_all).1).1)
        have hcop_q0 : ∀ p ∈ L₀, ¬(p ∣ q) := by
          intro p hp hdiv
          have hlt : (p : ℝ) < z₀ := Nat.lt_ceil.mp (Finset.mem_Ico.mp ((splittingList_mem g 0 ⌈z₀⌉₊ id p).mp hp).1).2
          have hpeq := (Nat.prime_dvd_prime_iff_eq (hL0_pr p hp) hq_pr).mp hdiv; rw [hpeq] at hlt; linarith
        have hcop_q1 : ∀ p ∈ L₁_Q, ¬(p ∣ q) := by
          intro p hp hdiv
          have hlt : (p : ℝ) < z := Nat.lt_ceil.mp (Finset.mem_Ico.mp ((splittingList_mem g ⌈z₀⌉₊ ⌈z⌉₊ P_box p).mp (List.mem_filter.mp hp).1).1).2
          have hpeq := (Nat.prime_dvd_prime_iff_eq (hL1Q_pr p hp) hq_pr).mp hdiv; rw [hpeq] at hlt; linarith
        have ht0 := (sum_two_stage_wfSum_eq g X q P_box true true D₀ D_eff L₀ L₁_Q
          (splittingList_nodup ..) (splittingList_pairwise ..) hL0_nbad (fun h => by cases h)
          hL1Q_pr hdisj01Q hcop_q0 hcop_q1 hq_pr.pos).1 (q * ∏ p ∈ T, p) (Finset.mem_image.mpr ⟨T, hT, rfl⟩)
        have hTsf : Squarefree (∏ p ∈ T, p) := by simpa [Nat.mul_div_cancel_left _ hq_pr.pos] using ht0.2.1
        have hcop_qT : Nat.Coprime q (∏ p ∈ T, p) :=
          Nat.Coprime.prod_right fun p hp =>
            ((hL0_pr p (List.mem_toFinset.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1 hp))).coprime_iff_not_dvd.mpr
              (hcop_q0 p (List.mem_toFinset.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1 hp)))).symm
        have hsf_qT : Squarefree (q * ∏ p ∈ T, p) :=
          (Nat.squarefree_mul hcop_qT).mpr ⟨hq_pr.squarefree, hTsf⟩
        have hcop_bad : Nat.Coprime (q * ∏ p ∈ T, p) g.badMod :=
          (hq_pr.coprime_iff_not_dvd.mpr hq_nbad).mul_left (Nat.Coprime.prod_left fun p hp => by
            have hm := hL0_nbad p (List.mem_toFinset.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1 hp))
            exact hm.1.coprime_iff_not_dvd.mpr hm.2)
        have hT_le : ((∏ p ∈ T, p : ℕ) : ℝ) ≤ D₀ := by
          rw [Nat.cast_prod]
          exact (ht0.2.2.2.2 T hT rfl).trans (max_le (by linarith) le_rfl)
        have hq_leQ : (q : ℝ) ≤ (Q : ℝ) := by rw [← hq_Peq]; exact_mod_cast boxRoundUp_ge hη0 hq_pr.two_le
        have hprod_le : ((q * ∏ p ∈ T, p : ℕ) : ℝ) ≤ (Q : ℝ) * D₀ := by
          rw [Nat.cast_mul]; exact mul_le_mul hq_leQ hT_le (Nat.cast_nonneg _) (by linarith)
        have hw_le1 : |w_Q (f_prod (q, T))| ≤ 1 := by
          rw [hwQ_val (q, T) hqT, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one,
            abs_of_nonneg (hc_bds q hq).1]
          exact (hc_bds q hq).2
        exact ⟨ht0.1, hsf_qT, hcop_bad, hprod_le, ht0.2.2.1, hw_le1⟩
      have hL1Q_spec : ∀ p ∈ L₁_Q, p.Prime ∧ Nat.Coprime p g.badMod ∧ z₀ ≤ (p : ℝ) ∧ (p : ℝ) < z := by
        intro p hp
        have hm := (splittingList_mem g ⌈z₀⌉₊ ⌈z⌉₊ P_box p).mp (List.mem_filter.mp hp).1
        exact ⟨hm.2.1, hm.2.1.coprime_iff_not_dvd.mpr hm.2.2.1,
          (Nat.le_ceil z₀).trans (by exact_mod_cast (Finset.mem_Ico.mp hm.1).1), Nat.lt_ceil.mp (Finset.mem_Ico.mp hm.1).2⟩
      have hQ_ge1 : (1 : ℝ) ≤ (Q : ℝ) := (by norm_num : (1 : ℝ) ≤ 10 ^ 20).trans (hz0_ge20.trans (hz0_le_z.trans hQ_ge_z))
      exact herr X true (Q : ℝ) A_Q w_Q L₁_Q hX_err hQ_ge1 hQ_le_995 hL1Q_nd hL1Q_sort hL1Q_spec (fun h => by cases h) hAQ_props
    -- Bound the main term at each q ∈ B Q using richert_box_main_factor_le!
    have hmain_q_bd : ∀ q ∈ B Q,
        c q * ((X : ℝ) * omegaQuad g q * wfG id (omegaQuad g) true D₀ L₀ * wfG P_box (omegaQuad g) true D_eff L₁_Q) ≤
        (X : ℝ) * VQuad g z * (c q * omegaQuad g q *
          (GaussianChen.sieveConst * richertFUb (Real.log (D₁ / (q : ℝ)) / Real.log z) + 1 / 50000)) := by
      intro q hq
      have hq_all := (Finset.mem_filter.mp hq).1
      have hq_I := Finset.mem_Ico.mp (Finset.mem_filter.mp hq_all).1
      have hq_lo : z ≤ (q : ℝ) := (Nat.le_ceil z).trans (by exact_mod_cast hq_I.1)
      have hq_hi : (q : ℝ) < y := Nat.lt_ceil.mp hq_I.2
      have hs_lo : 1 / 3 ≤ Real.log (D₁ / (q : ℝ)) / Real.log z := by
        rw [le_div_iff₀ (by linarith)]
        have h1 : Real.log (D₁ / y) ≤ Real.log (D₁ / (q : ℝ)) :=
          Real.log_le_log (div_pos hD1_pos hy_pos) (div_le_div_of_nonneg_left hD1_pos.le (by linarith) hq_hi.le)
        rw [Real.log_div hD1_pos.ne' hy_pos.ne', hlogD1, hlogy] at h1
        rw [hlogz]; linarith
      have hs_hi : Real.log (D₁ / (q : ℝ)) / Real.log z ≤ 4 := by
        rw [div_le_iff₀ (by linarith)]
        have h1 : Real.log (D₁ / (q : ℝ)) ≤ Real.log (D₁ / z) :=
          Real.log_le_log (div_pos hD1_pos (by linarith)) (div_le_div_of_nonneg_left hD1_pos.le hz_pos hq_lo)
        rw [Real.log_div hD1_pos.ne' hz_pos.ne', hlogD1, hlogz] at h1
        rw [hlogz]; linarith
      have hfac := richert_box_main_factor_le g hLg (by linarith) hmert_V hmain hz0_ge20 hz0_le_z hlogz_ge100
        hq_lo (Finset.mem_filter.mp hq).2 hDeff_big hlogwQ hs_lo hs_hi hsum10 hrat10000 hC_err_Q
      have hG1_nn : 0 ≤ wfG P_box (omegaQuad g) true D_eff L₁_Q := by
        have hsand := (wfV_wfG_sandwich P_box (omegaQuad g) D_eff L₁_Q fun p _ => ⟨omegaQuad_nonneg g p, (omegaQuad_lt_one g p).le⟩).1
        have hV_nn : 0 ≤ wfV (omegaQuad g) L₁_Q := by
          rw [wfV_eq_prod]; exact List.prod_nonneg fun x hx => by
            rcases List.mem_map.mp hx with ⟨p, _, rfl⟩; linarith [omegaQuad_lt_one g p]
        exact le_trans hV_nn hsand
      have hG01 : wfG id (omegaQuad g) true D₀ L₀ * wfG P_box (omegaQuad g) true D_eff L₁_Q ≤
          VQuad g z * (GaussianChen.sieveConst * richertFUb (Real.log (D₁ / (q : ℝ)) / Real.log z) + 1 / 50000) :=
        (mul_le_mul_of_nonneg_right hG0.2.2.1 hG1_nn).trans hfac
      have hcoeff_nn : 0 ≤ c q * ((X : ℝ) * omegaQuad g q) :=
        mul_nonneg (hc_bds q hq).1 (mul_nonneg hX_pos.le (omegaQuad_nonneg g q))
      have hmul := mul_le_mul_of_nonneg_left hG01 hcoeff_nn
      exact (by ring : _ = _).trans_le (hmul.trans_eq (by ring))
    calc ∑ q ∈ B Q, c q * (((Finset.Icc 1 X).filter (fun (k : ℕ) => ((q : ℤ) ∣ g.eval (k : ℤ)) ∧
            ∀ p : ℕ, p.Prime → (p : ℝ) < z → ¬((p : ℤ) ∣ g.eval (k : ℤ)))).card : ℝ)
        ≤ ∑ q ∈ B Q, c q * ((X : ℝ) * omegaQuad g q * wfG id (omegaQuad g) true D₀ L₀ * wfG P_box (omegaQuad g) true D_eff L₁_Q +
            ∑ T ∈ Act₀, (-1 : ℝ) ^ T.card * wfSum P_box (quadRem g X) true D_eff (q * ∏ p ∈ T, p) L₁_Q) :=
          Finset.sum_le_sum fun q hq => mul_le_mul_of_nonneg_left (hq_upper q hq) (hc_bds q hq).1
      _ = (∑ q ∈ B Q, c q * ((X : ℝ) * omegaQuad g q * wfG id (omegaQuad g) true D₀ L₀ * wfG P_box (omegaQuad g) true D_eff L₁_Q)) +
          (∑ q ∈ B Q, c q * ∑ T ∈ Act₀, (-1 : ℝ) ^ T.card * wfSum P_box (quadRem g X) true D_eff (q * ∏ p ∈ T, p) L₁_Q) := by
          simp_rw [mul_add]; rw [Finset.sum_add_distrib]
      _ ≤ (∑ q ∈ B Q, (X : ℝ) * VQuad g z * (c q * omegaQuad g q *
            (GaussianChen.sieveConst * richertFUb (Real.log (D₁ / (q : ℝ)) / Real.log z) + 1 / 50000))) +
          C_err * (X : ℝ) ^ (19999 / 20000 : ℝ) := by
          exact add_le_add (Finset.sum_le_sum hmain_q_bd) (abs_le.mp hpool_rem).2
      _ = (X : ℝ) * VQuad g z * (∑ q ∈ B Q, c q * omegaQuad g q *
            (GaussianChen.sieveConst * richertFUb (Real.log (D₁ / (q : ℝ)) / Real.log z) + 1 / 50000)) +
          C_err * (X : ℝ) ^ (19999 / 20000 : ℝ) := by rw [← Finset.mul_sum]
  -- Sum over all Q ∈ Q_boxes and bound Q_boxes.card * C_err * X^{19999/20000} ≤ X * VQuad g z * (1 / 50000)
  have hQboxes_card : (Q_boxes.card : ℝ) ≤ (2 * (10 ^ 20 : ℝ) + 4) * Real.log (X : ℝ) := by
    have h1 := boxRoundUp_image_card_le hη0 hη1 (by linarith : 2 ≤ y) Q_all fun q hq => by
      have hm := Finset.mem_filter.mp hq
      exact ⟨hm.2.1.two_le, (Nat.lt_ceil.mp (Finset.mem_Ico.mp hm.1).2).le⟩
    have hlogy_le : Real.log y ≤ Real.log (X : ℝ) := by rw [hlogy]; linarith
    have h2η : 2 / η = 2 * (10 ^ 20 : ℝ) := by dsimp only [η]; norm_num
    rw [h2η] at h1
    have hmul : 2 * (10 ^ 20 : ℝ) * Real.log y ≤ 2 * (10 ^ 20 : ℝ) * Real.log (X : ℝ) :=
      mul_le_mul_of_nonneg_left hlogy_le (by norm_num)
    have hlogX1 : 1 ≤ Real.log (X : ℝ) := by linarith
    linarith only [h1, hmul, hlogX1]
  have hrem_total : (Q_boxes.card : ℝ) * (C_err * (X : ℝ) ^ (19999 / 20000 : ℝ)) ≤
      (X : ℝ) * VQuad g z * (1 / 50000) := by
    have hVz_low := hV_low z (by linarith)
    have hlogz_le : Real.log z ≤ Real.log (X : ℝ) := by rw [hlogz]; linarith
    have hlogX_rpow : Real.log (X : ℝ) ≤ 80000 * (X : ℝ) ^ (1 / 80000 : ℝ) := by
      have h1 : Real.log ((X : ℝ) ^ (1 / 80000 : ℝ)) ≤ (X : ℝ) ^ (1 / 80000 : ℝ) := by
        linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hX_pos (1 / 80000 : ℝ))]
      rw [Real.log_rpow hX_pos] at h1; linarith
    have hlog2 : (Real.log (X : ℝ)) ^ 2 ≤ (80000 : ℝ) ^ 2 * (X : ℝ) ^ (1 / 40000 : ℝ) := by
      have h1 : (Real.log (X : ℝ)) ^ 2 ≤ (80000 * (X : ℝ) ^ (1 / 80000 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by linarith) hlogX_rpow 2
      have h2 : (80000 * (X : ℝ) ^ (1 / 80000 : ℝ)) ^ 2 = (80000 : ℝ) ^ 2 * (X : ℝ) ^ (1 / 40000 : ℝ) := by
        rw [mul_pow, sq ((X : ℝ) ^ (1 / 80000 : ℝ)), ← Real.rpow_add hX_pos]; norm_num
      linarith
    have hX40 : C_rem ≤ (X : ℝ) ^ (1 / 40000 : ℝ) := by
      have h1 : 40000 * Real.log (max 2 C_rem) ≤ Real.log (X : ℝ) :=
        le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hlogX_big
      have h2 : Real.log (max 2 C_rem) ≤ Real.log ((X : ℝ) ^ (1 / 40000 : ℝ)) := by
        rw [Real.log_rpow hX_pos]; linarith
      have h3 := Real.exp_le_exp.mpr h2
      rw [Real.exp_log (by positivity), Real.exp_log (Real.rpow_pos_of_pos hX_pos _)] at h3
      exact (le_max_right _ _).trans h3
    have hVz_ge : c_V / Real.log (X : ℝ) ≤ VQuad g z :=
      (div_le_div_of_nonneg_left hcV_pos.le (by linarith) hlogz_le).trans hVz_low
    have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith
    have hprodX : (X : ℝ) ^ (19999 / 20000 : ℝ) * (X : ℝ) ^ (1 / 40000 : ℝ) * (X : ℝ) ^ (1 / 40000 : ℝ) = (X : ℝ) := by
      rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]; norm_num
    have hstep1 : (Q_boxes.card : ℝ) * (C_err * (X : ℝ) ^ (19999 / 20000 : ℝ)) ≤
        (2 * (10 ^ 20 : ℝ) + 4) * Real.log (X : ℝ) * (C_err * (X : ℝ) ^ (19999 / 20000 : ℝ)) :=
      mul_le_mul_of_nonneg_right hQboxes_card (mul_nonneg hCerr_pos.le (Real.rpow_nonneg hX_pos.le _))
    have hstep2 : (2 * (10 ^ 20 : ℝ) + 4) * Real.log (X : ℝ) * (C_err * (X : ℝ) ^ (19999 / 20000 : ℝ)) ≤
        (X : ℝ) * (c_V / Real.log (X : ℝ)) * (1 / 50000) := by
      have hrewR : (X : ℝ) * (c_V / Real.log (X : ℝ)) * (1 / 50000) =
          ((X : ℝ) * c_V * (1 / 50000)) / Real.log (X : ℝ) := by ring
      rw [hrewR, le_div_iff₀ hlogX_pos]
      have hrewL : (2 * (10 ^ 20 : ℝ) + 4) * Real.log (X : ℝ) * (C_err * (X : ℝ) ^ (19999 / 20000 : ℝ)) * Real.log (X : ℝ) =
          (2 * (10 ^ 20 : ℝ) + 4) * C_err * (Real.log (X : ℝ)) ^ 2 * (X : ℝ) ^ (19999 / 20000 : ℝ) := by ring
      rw [hrewL]
      have h1 : (2 * (10 ^ 20 : ℝ) + 4) * C_err * (Real.log (X : ℝ)) ^ 2 ≤
          ((2 * (10 ^ 20 : ℝ) + 4) * (80000 : ℝ) ^ 2 * C_err) * (X : ℝ) ^ (1 / 40000 : ℝ) := by
        have hm := mul_le_mul_of_nonneg_left hlog2 (by positivity : (0 : ℝ) ≤ (2 * (10 ^ 20 : ℝ) + 4) * C_err)
        exact hm.trans_eq (by ring)
      have h2 : ((2 * (10 ^ 20 : ℝ) + 4) * (80000 : ℝ) ^ 2 * C_err) ≤
          (X : ℝ) ^ (1 / 40000 : ℝ) * c_V * (1 / 50000) := by
        dsimp only [C_rem] at hX40
        rw [div_le_iff₀ hcV_pos] at hX40
        have hm := mul_le_mul_of_nonneg_right hX40 (by norm_num : (0 : ℝ) ≤ 1 / 50000)
        have hL : ((2 * (10 ^ 20 : ℝ) + 4) * (80000 : ℝ) ^ 2 * C_err) =
            50000 * (2 * (10 ^ 20 : ℝ) + 4) * (80000 : ℝ) ^ 2 * C_err * (1 / 50000) := by ring
        rw [hL]; exact hm
      have h3 := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hX_pos.le (1 / 40000 : ℝ))
      have h4 := mul_le_mul_of_nonneg_right (h1.trans h3) (Real.rpow_nonneg hX_pos.le (19999 / 20000 : ℝ))
      calc (2 * (10 ^ 20 : ℝ) + 4) * C_err * (Real.log (X : ℝ)) ^ 2 * (X : ℝ) ^ (19999 / 20000 : ℝ)
          ≤ (X : ℝ) ^ (1 / 40000 : ℝ) * c_V * (1 / 50000) * (X : ℝ) ^ (1 / 40000 : ℝ) * (X : ℝ) ^ (19999 / 20000 : ℝ) := h4
        _ = ((X : ℝ) ^ (19999 / 20000 : ℝ) * (X : ℝ) ^ (1 / 40000 : ℝ) * (X : ℝ) ^ (1 / 40000 : ℝ)) * c_V * (1 / 50000) := by ring
        _ = (X : ℝ) * c_V * (1 / 50000) := by rw [hprodX]
    exact hstep1.trans (hstep2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hVz_ge hX_pos.le) (by norm_num)))
  rw [hLHS_eq_Qall]
  calc ∑ q ∈ Q_all, c q * (((Finset.Icc 1 X).filter (fun (k : ℕ) => ((q : ℤ) ∣ g.eval (k : ℤ)) ∧
          ∀ p : ℕ, p.Prime → (p : ℝ) < z → ¬((p : ℤ) ∣ g.eval (k : ℤ)))).card : ℝ)
      = ∑ Q ∈ Q_boxes, ∑ q ∈ B Q, c q * (((Finset.Icc 1 X).filter (fun (k : ℕ) => ((q : ℤ) ∣ g.eval (k : ℤ)) ∧
          ∀ p : ℕ, p.Prime → (p : ℝ) < z → ¬((p : ℤ) ∣ g.eval (k : ℤ)))).card : ℝ) := by
        conv_lhs => rw [hQ_part]
        exact Finset.sum_biUnion hQ_disj
    _ ≤ ∑ Q ∈ Q_boxes, ((X : ℝ) * VQuad g z * (∑ q ∈ B Q, c q * omegaQuad g q *
          (GaussianChen.sieveConst * richertFUb (Real.log (D₁ / (q : ℝ)) / Real.log z) + 1 / 50000)) +
          C_err * (X : ℝ) ^ (19999 / 20000 : ℝ)) := Finset.sum_le_sum hbox_bound
    _ = (X : ℝ) * VQuad g z * (∑ Q ∈ Q_boxes, ∑ q ∈ B Q, c q * omegaQuad g q *
          (GaussianChen.sieveConst * richertFUb (Real.log (D₁ / (q : ℝ)) / Real.log z) + 1 / 50000)) +
          (Q_boxes.card : ℝ) * (C_err * (X : ℝ) ^ (19999 / 20000 : ℝ)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    _ = (X : ℝ) * VQuad g z * (∑ q ∈ Q_all, c q * omegaQuad g q *
          (GaussianChen.sieveConst * richertFUb (Real.log (D₁ / (q : ℝ)) / Real.log z) + 1 / 50000)) +
          (Q_boxes.card : ℝ) * (C_err * (X : ℝ) ^ (19999 / 20000 : ℝ)) := by
        congr 2; conv_rhs => rw [hQ_part]
        exact (Finset.sum_biUnion hQ_disj).symm
    _ ≤ (X : ℝ) * VQuad g z * (∑ q ∈ (Finset.Ico ⌈z⌉₊ ⌈y⌉₊).filter Nat.Prime,
          (1 - Real.log (q : ℝ) / Real.log y) * omegaQuad g q *
            (GaussianChen.sieveConst * richertFUb (Real.log (D₁ / (q : ℝ)) / Real.log z) + 1 / 50000)) +
        (X : ℝ) * VQuad g z * (1 / 50000) := by
        exact add_le_add (mul_le_mul_of_nonneg_left hRHS_ge_Qall (mul_pos hX_pos (VQuad_pos g z)).le) hrem_total

end Iwaniec1978
