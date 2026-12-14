import Mathlib
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.K7BombieriVinogradov2
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.K7BoxSW

/-!
# Bombieri-Vinogradov on `boxW w` in `𝓞 K7`, Part 3: `gridSubBox` Cell Geometry and Discrepancies

This module establishes the geometric and Bombieri-Vinogradov discrepancy bounds on `boxW w`
and its `M0^3` grid cells `gridSubBox (boxWLo w) (boxWHi w) M0 r` for `IsBalancedTP w`:
1. Uniform coordinate scale and `(1 + 7 / M0)` norm-constancy / `(7 / M0)` log-constancy on each
   grid cell `embBox L_r U_r`.
2. `cell_sdiff_bv_bound`: BV discrepancy on cell boundaries `embBox L_r U_r \ gridSubBox ...`.
3. `embBox_pwt_sub_wt_bv_bound`: outer `pwt` vs `wt` BV discrepancy on `embBox L_r U_r`.
4. `typeII_pwt_sub_wt_bv_bound`: Vaughan Type-II `wt` vs `pwt` BV discrepancy on `embBox L_r U_r`.
5. `boxW_kTau_rem_bv_bound`: total `kTau` BV remainder over `boxW w` (for `S₁_rem`).
6. `boxW_straddle_bv_bound`: total Vaughan Type-II straddling prime-annulus BV error over `boxW w`.
7. `boxW_noncoprime_primes_bv_bound`: non-coprime primes `p ∈ boxWPrimes w` dividing `d`.
-/

open NumberField Finset CMGold
open scoped BigOperators Classical

noncomputable section

namespace Shanks7

/-! ### Part 1: Uniform cell coordinate scale and `(1 + 7 / M0)` norm constancy -/

def c_lo_boxW : ℝ := (4999 / 10000 : ℝ) * cmin7

def c_hi_boxW : ℝ := max 1 ((5001 / 10000 : ℝ) * cmax7)

lemma c_lo_boxW_pos : 0 < c_lo_boxW := by
  unfold c_lo_boxW
  have := cmin7_pos
  positivity

lemma one_le_c_hi_boxW : 1 ≤ c_hi_boxW :=
  le_max_left 1 _

lemma cube_rpow_one_third {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (1 / (3 : ℝ))) ^ 3 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

lemma boxWXtilde_le_two_nrm {w : 𝓞 K7} (hw : 1 ≤ CMGold.nrm w) :
    (boxWXtilde w : ℝ) ≤ 2 * (CMGold.nrm w : ℝ) := by
  have hw_r : (1 : ℝ) ≤ (CMGold.nrm w : ℝ) := by exact_mod_cast hw
  have hlt : (boxWXtilde w : ℝ) < (5001 / 10000 : ℝ) ^ 3 * (CMGold.nrm w : ℝ) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hfrac : (5001 / 10000 : ℝ) ^ 3 < (1 : ℝ) := by norm_num
  nlinarith

lemma boxW_coord_bounds {w : 𝓞 K7} (hw : IsBalancedTP w) (v : InfinitePlace K7) :
    c_lo_boxW * (CMGold.nrm w : ℝ) ^ (1 / (3 : ℝ)) ≤ boxWLo w v ∧
      boxWLo w v ≤ boxWHi w v ∧
      boxWHi w v ≤ (5001 / 4999 : ℝ) * boxWLo w v ∧
      boxWHi w v ≤ c_hi_boxW * (CMGold.nrm w : ℝ) ^ (1 / (3 : ℝ)) := by
  have hw_pos := hw.1 v
  obtain ⟨hlo, hhi⟩ := hw.2 v
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold c_lo_boxW boxWLo
    nlinarith
  · unfold boxWLo boxWHi
    linarith
  · unfold boxWLo boxWHi
    linarith
  · have h1 : boxWHi w v ≤ ((5001 / 10000 : ℝ) * cmax7) * (CMGold.nrm w : ℝ) ^ (1 / (3 : ℝ)) := by
      unfold boxWHi
      nlinarith
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right 1 _) (by positivity))

lemma grid_boxW_coord_bounds {w : 𝓞 K7} (hw : IsBalancedTP w)
    {M0 : ℕ} (hM0 : 1 ≤ M0) {r : InfinitePlace K7 → ℕ} (hr : r ∈ gridIdx M0)
    (v : InfinitePlace K7) :
    c_lo_boxW * (CMGold.nrm w : ℝ) ^ (1 / (3 : ℝ)) ≤
        gridLo (boxWLo w) (boxWHi w) M0 r v ∧
      gridLo (boxWLo w) (boxWHi w) M0 r v ≤ gridHi (boxWLo w) (boxWHi w) M0 r v ∧
      gridHi (boxWLo w) (boxWHi w) M0 r v ≤
        (5001 / 4999 : ℝ) * gridLo (boxWLo w) (boxWHi w) M0 r v ∧
      gridHi (boxWLo w) (boxWHi w) M0 r v ≤
        c_hi_boxW * (CMGold.nrm w : ℝ) ^ (1 / (3 : ℝ)) := by
  have hLU : ∀ u, boxWLo w u ≤ boxWHi w u := fun u => (boxW_coord_bounds hw u).2.1
  obtain ⟨hL_le, hLH, hH_le⟩ := gridLo_le_gridHi hLU hM0 hr v
  obtain ⟨hlo, _, hrat, hhi⟩ := boxW_coord_bounds hw v
  refine ⟨hlo.trans hL_le, hLH, ?_, hH_le.trans hhi⟩
  calc gridHi (boxWLo w) (boxWHi w) M0 r v
      ≤ boxWHi w v := hH_le
    _ ≤ (5001 / 4999 : ℝ) * boxWLo w v := hrat
    _ ≤ (5001 / 4999 : ℝ) * gridLo (boxWLo w) (boxWHi w) M0 r v :=
        mul_le_mul_of_nonneg_left hL_le (by norm_num)

lemma grid_boxW_subset_boxW {w : 𝓞 K7} (hw : IsBalancedTP w)
    {M0 : ℕ} (hM0 : 1 ≤ M0) {r : InfinitePlace K7 → ℕ} (hr : r ∈ gridIdx M0) :
    embBox (gridLo (boxWLo w) (boxWHi w) M0 r) (gridHi (boxWLo w) (boxWHi w) M0 r) ⊆ boxW w := by
  have hLU : ∀ u, boxWLo w u ≤ boxWHi w u := fun u => (boxW_coord_bounds hw u).2.1
  exact embBox_subset_of_le
    (fun v => (gridLo_le_gridHi hLU hM0 hr v).1)
    (fun v => (gridLo_le_gridHi hLU hM0 hr v).2.2)

lemma grid_boxW_nrm_bounds {w : 𝓞 K7} (hw : IsBalancedTP w)
    {M0 : ℕ} (hM0 : 1 ≤ M0) {r : InfinitePlace K7 → ℕ} (hr : r ∈ gridIdx M0) :
    let L_r := gridLo (boxWLo w) (boxWHi w) M0 r
    let U_r := gridHi (boxWLo w) (boxWHi w) M0 r
    let N_r := ∏ v : InfinitePlace K7, L_r v
    (4999 / 10000 : ℝ) ^ 3 * (CMGold.nrm w : ℝ) ≤ N_r ∧
      N_r ≤ (5001 / 10000 : ℝ) ^ 3 * (CMGold.nrm w : ℝ) ∧
      (∀ z ∈ embBox L_r U_r,
        N_r ≤ (CMGold.nrm z : ℝ) ∧
          (CMGold.nrm z : ℝ) ≤ (1 + 7 / (M0 : ℝ)) * N_r ∧
          |Real.log (CMGold.nrm z : ℝ) - Real.log N_r| ≤ 7 / (M0 : ℝ)) := by
  intro L_r U_r N_r
  have hM0_pos : (0 : ℝ) < (M0 : ℝ) := by exact_mod_cast hM0
  have hM0_ge1 : (1 : ℝ) ≤ (M0 : ℝ) := by exact_mod_cast hM0
  have hLU : ∀ u, boxWLo w u ≤ boxWHi w u := fun u => (boxW_coord_bounds hw u).2.1
  have hLr_pos : ∀ v, 0 < L_r v := fun v => by
    have hwv := hw.1 v
    have h1 : 0 < boxWLo w v := by unfold boxWLo; positivity
    exact h1.trans_le (gridLo_le_gridHi hLU hM0 hr v).1
  have hNr_pos : 0 < N_r := Finset.prod_pos fun v _ => hLr_pos v
  have hprod_lo : ∏ v : InfinitePlace K7, boxWLo w v =
      (4999 / 10000 : ℝ) ^ 3 * (CMGold.nrm w : ℝ) := by
    unfold boxWLo
    rw [Finset.prod_mul_distrib, prod_realVal_of_pos hw.1, Finset.prod_const,
      Finset.card_univ, card_inf_eq_deg, deg_K7]
  have hprod_hi : ∏ v : InfinitePlace K7, boxWHi w v =
      (5001 / 10000 : ℝ) ^ 3 * (CMGold.nrm w : ℝ) := by
    unfold boxWHi
    rw [Finset.prod_mul_distrib, prod_realVal_of_pos hw.1, Finset.prod_const,
      Finset.card_univ, card_inf_eq_deg, deg_K7]
  have hNr_lo : (4999 / 10000 : ℝ) ^ 3 * (CMGold.nrm w : ℝ) ≤ N_r := by
    rw [← hprod_lo]
    exact Finset.prod_le_prod₀
      (fun v _ => by have := hw.1 v; unfold boxWLo; positivity)
      (fun v _ => (gridLo_le_gridHi hLU hM0 hr v).1)
  have hNr_hi : N_r ≤ (5001 / 10000 : ℝ) ^ 3 * (CMGold.nrm w : ℝ) := by
    rw [← hprod_hi]
    exact Finset.prod_le_prod₀
      (fun v _ => (hLr_pos v).le)
      (fun v _ => (gridLo_le_gridHi hLU hM0 hr v).2.1.trans (gridLo_le_gridHi hLU hM0 hr v).2.2)
  have hUr_le : ∀ v, U_r v ≤ (1 + 1 / (M0 : ℝ)) * L_r v := by
    intro v
    have hdiff := gridHi_sub_gridLo (L := boxWLo w) (U := boxWHi w) hM0 hr v
    have hbw : boxWHi w v - boxWLo w v ≤ boxWLo w v := by
      unfold boxWHi boxWLo; linarith [hw.1 v]
    have hLr_ge : boxWLo w v ≤ L_r v := (gridLo_le_gridHi hLU hM0 hr v).1
    have hstep : U_r v - L_r v ≤ L_r v / (M0 : ℝ) := by
      rw [hdiff]
      exact div_le_div_of_nonneg_right (hbw.trans hLr_ge) hM0_pos.le
    have hid : (1 + 1 / (M0 : ℝ)) * L_r v = L_r v + L_r v / (M0 : ℝ) := by ring
    linarith only [hstep, hid]
  have hprod_Ur : ∏ v : InfinitePlace K7, U_r v ≤ (1 + 7 / (M0 : ℝ)) * N_r := by
    have h1 : ∏ v : InfinitePlace K7, U_r v ≤
        ∏ v : InfinitePlace K7, ((1 + 1 / (M0 : ℝ)) * L_r v) :=
      Finset.prod_le_prod₀
        (fun v _ => (hLr_pos v).le.trans (gridLo_le_gridHi hLU hM0 hr v).2.1)
        (fun v _ => hUr_le v)
    have h2 : ∏ v : InfinitePlace K7, ((1 + 1 / (M0 : ℝ)) * L_r v) =
        (1 + 1 / (M0 : ℝ)) ^ 3 * N_r := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, card_inf_eq_deg, deg_K7]
    have hinv_le1 : 1 / (M0 : ℝ) ≤ 1 := div_le_one_of_le₀ hM0_ge1 hM0_pos.le
    have hinv_pos : 0 < 1 / (M0 : ℝ) := one_div_pos.2 hM0_pos
    have hinv2 : (1 / (M0 : ℝ)) ^ 2 ≤ 1 / (M0 : ℝ) := by nlinarith
    have hinv3 : (1 / (M0 : ℝ)) ^ 3 ≤ 1 / (M0 : ℝ) := by nlinarith
    have hcube : (1 + 1 / (M0 : ℝ)) ^ 3 ≤ 1 + 7 / (M0 : ℝ) := by
      have hexp : (1 + 1 / (M0 : ℝ)) ^ 3 =
          1 + 3 * (1 / (M0 : ℝ)) + 3 * (1 / (M0 : ℝ)) ^ 2 + (1 / (M0 : ℝ)) ^ 3 := by ring
      have h7 : 1 + 7 / (M0 : ℝ) = 1 + 7 * (1 / (M0 : ℝ)) := by ring
      linarith only [hexp, h7, hinv2, hinv3]
    exact (h1.trans_eq h2).trans (mul_le_mul_of_nonneg_right hcube hNr_pos.le)
  refine ⟨hNr_lo, hNr_hi, fun z hz => ?_⟩
  obtain ⟨hz_lo, hz_hi⟩ := embBox_nrm_bounds hLr_pos hz
  have hz_hi' : (CMGold.nrm z : ℝ) ≤ (1 + 7 / (M0 : ℝ)) * N_r := hz_hi.trans hprod_Ur
  refine ⟨hz_lo, hz_hi', ?_⟩
  have hnz_pos : (0 : ℝ) < (CMGold.nrm z : ℝ) := hNr_pos.trans_le hz_lo
  have hlog_ge : Real.log N_r ≤ Real.log (CMGold.nrm z : ℝ) := Real.log_le_log hNr_pos hz_lo
  have hlog_sub : Real.log (CMGold.nrm z : ℝ) - Real.log N_r =
      Real.log ((CMGold.nrm z : ℝ) / N_r) := (Real.log_div hnz_pos.ne' hNr_pos.ne').symm
  have hlog_le : Real.log ((CMGold.nrm z : ℝ) / N_r) ≤ 7 / (M0 : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hnz_pos hNr_pos)
    have h2 : (CMGold.nrm z : ℝ) / N_r - 1 ≤ 7 / (M0 : ℝ) := by
      rw [sub_le_iff_le_add, div_le_iff₀ hNr_pos]
      linarith only [hz_hi']
    exact h1.trans h2
  rw [abs_of_nonneg (sub_nonneg.2 hlog_ge), hlog_sub]
  exact hlog_le

/-! ### Part 2: Pointwise `w - z` divisor bound and cell-boundary BV bound -/

lemma card_dvd_sub_boxW_le {w : 𝓞 K7} (hw : IsBalancedTP w) {Q : ℕ} :
    ∀ {z : 𝓞 K7}, z ∈ boxW w →
      ∀ {C_τ ε : ℝ}, 0 ≤ C_τ → 0 < ε →
        (∀ x : 𝓞 K7, x ≠ 0 → (kTau x : ℝ) ≤ C_τ * (CMGold.nrm x : ℝ) ^ ε) →
        (((kPrimaryBall Q).filter (fun d => d ∣ w - z)).card : ℝ) ≤
          C_τ * (CMGold.nrm w : ℝ) ^ ε := by
  intro z hz C_τ ε hC hε htau
  have hwz_mem : w - z ∈ boxW w := mem_boxW_sub_iff.2 hz
  have hwz0 : w - z ≠ 0 := by
    intro h0
    obtain ⟨v0⟩ := (inferInstance : Nonempty (InfinitePlace K7))
    have hpos := boxW_pos hw.1 hwz_mem v0
    rw [h0] at hpos; simp at hpos
  have hn_le : (CMGold.nrm (w - z) : ℝ) ≤ (CMGold.nrm w : ℝ) := by
    have h1 := (boxW_nrm_real_bounds hw.1 hwz_mem).2
    have hfrac : (5001 / 10000 : ℝ) ^ 3 ≤ 1 := by norm_num
    exact h1.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) hfrac)
  calc (((kPrimaryBall Q).filter (fun d => d ∣ w - z)).card : ℝ)
      ≤ (kTau (w - z) : ℝ) := by exact_mod_cast card_dvd_kPrimaryBall_le hwz0
    _ ≤ C_τ * (CMGold.nrm (w - z) : ℝ) ^ ε := htau (w - z) hwz0
    _ ≤ C_τ * (CMGold.nrm w : ℝ) ^ ε :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hn_le hε.le) hC

/-- Cell-boundary BV discrepancy bound on
`embBox L_r U_r \ gridSubBox (boxWLo w) (boxWHi w) M0 r` for any weight `|g z| ≤ Bg`. -/
lemma cell_sdiff_bv_bound :
    ∃ C : ℝ, 0 < C ∧
    ∀ {w : 𝓞 K7}, IsBalancedTP w → 2 ≤ CMGold.nrm w →
      ∀ {M0 Q : ℕ}, 1 ≤ M0 → 1 ≤ Q →
      ∀ {r : InfinitePlace K7 → ℕ}, r ∈ gridIdx M0 →
      ∀ (g : 𝓞 K7 → ℝ) (Bg : ℝ), 0 ≤ Bg → (∀ z ∈ boxW w, |g z| ≤ Bg) →
        let L_r := gridLo (boxWLo w) (boxWHi w) M0 r
        let U_r := gridHi (boxWLo w) (boxWHi w) M0 r
        let E_r := embBox L_r U_r \ gridSubBox (boxWLo w) (boxWHi w) M0 r
        ∑ d ∈ (kPrimaryBall Q).filter (fun d => IsCoprime w d),
          (|∑ z ∈ E_r.filter (fun z => d ∣ w - z), g z| +
            ((1 : ℝ) / (kPhi d : ℝ)) * |∑ z ∈ E_r.filter (fun z => IsCoprime z d), g z|) ≤
          C * Bg * (CMGold.nrm w : ℝ) ^ (2 / (3 : ℝ)) *
            ((CMGold.nrm w : ℝ) ^ (1 / (40 : ℝ)) + (Real.log (Q : ℝ) + 1) ^ 2) := by
  obtain ⟨C_τ, hC_τ1, htau⟩ := kTau_le_rpow (1 / (40 : ℝ)) (by norm_num)
  have hC_τ : 0 < C_τ := zero_lt_one.trans_le hC_τ1
  have hhi := one_le_c_hi_boxW
  have hkb := kBallConst_pos
  let C_card : ℝ := 3000 * c_hi_boxW ^ 2
  let C_tot : ℝ := C_card * (C_τ + (2 * kBallConst) ^ 2)
  refine ⟨C_tot, by dsimp [C_tot, C_card]; positivity, ?_⟩
  intro w hw hnw2 M0 Q hM0 hQ r hr g Bg hBg hg L_r U_r E_r
  let S : ℝ := (CMGold.nrm w : ℝ) ^ (1 / (3 : ℝ))
  have hS_ge1 : (1 : ℝ) ≤ S :=
    Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ CMGold.nrm w)) (by norm_num)
  have hS2 : S ^ 2 = (CMGold.nrm w : ℝ) ^ (2 / (3 : ℝ)) := by
    dsimp [S]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  have hE_sub : E_r ⊆ boxW w :=
    Finset.sdiff_subset.trans (grid_boxW_subset_boxW hw hM0 hr)
  have hE_card : (E_r.card : ℝ) ≤ C_card * (CMGold.nrm w : ℝ) ^ (2 / (3 : ℝ)) := by
    have hLU_w : ∀ v, L_r v ≤ U_r v ∧ U_r v - L_r v ≤ c_hi_boxW * S := fun v => by
      obtain ⟨h1, h2, _, h4⟩ := grid_boxW_coord_bounds hw hM0 hr v
      have h0 : 0 < L_r v := (mul_pos c_lo_boxW_pos (zero_lt_one.trans_le hS_ge1)).trans_le h1
      exact ⟨h2, by linarith only [h0, h4]⟩
    have hc := card_embBox_sdiff_subEmbBox_le (gridClosed M0 r)
      (by positivity : 0 ≤ c_hi_boxW * S) hLU_w
    have h1_le : (1 : ℝ) ≤ (c_hi_boxW * S) ^ 2 :=
      one_le_pow₀ (one_le_mul_of_one_le_of_one_le hhi hS_ge1)
    have hc2 : (E_r.card : ℝ) ≤ 3000 * c_hi_boxW ^ 2 * S ^ 2 := by
      dsimp [E_r, gridSubBox]; nlinarith [hc, h1_le]
    rwa [hS2] at hc2
  have hpart1 :
      ∑ d ∈ (kPrimaryBall Q).filter (fun d => IsCoprime w d),
          |∑ z ∈ E_r.filter (fun z => d ∣ w - z), g z| ≤
        Bg * (E_r.card : ℝ) * (C_τ * (CMGold.nrm w : ℝ) ^ (1 / (40 : ℝ))) := by
    calc ∑ d ∈ (kPrimaryBall Q).filter (fun d => IsCoprime w d),
            |∑ z ∈ E_r.filter (fun z => d ∣ w - z), g z|
        ≤ ∑ d ∈ kPrimaryBall Q, ∑ z ∈ E_r, if d ∣ w - z then Bg else 0 := by
          refine (Finset.sum_le_sum fun d _ => ?_).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity))
          calc |∑ z ∈ E_r.filter (fun z => d ∣ w - z), g z|
              ≤ ∑ z ∈ E_r.filter (fun z => d ∣ w - z), |g z| := abs_sum_le_sum_abs _ _
            _ ≤ ∑ _z ∈ E_r.filter (fun z => d ∣ w - z), Bg :=
                Finset.sum_le_sum fun z hz => hg z (hE_sub (Finset.mem_filter.1 hz).1)
            _ = ∑ z ∈ E_r, if d ∣ w - z then Bg else 0 := by rw [← Finset.sum_filter]
      _ = ∑ z ∈ E_r, Bg * (((kPrimaryBall Q).filter (fun d => d ∣ w - z)).card : ℝ) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ _z ∈ E_r, Bg * (C_τ * (CMGold.nrm w : ℝ) ^ (1 / (40 : ℝ))) :=
          Finset.sum_le_sum fun z hz => mul_le_mul_of_nonneg_left
            (card_dvd_sub_boxW_le hw (hE_sub hz) hC_τ.le (by norm_num) htau) hBg
      _ = Bg * (E_r.card : ℝ) * (C_τ * (CMGold.nrm w : ℝ) ^ (1 / (40 : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hpart2 :
      ∑ d ∈ (kPrimaryBall Q).filter (fun d => IsCoprime w d),
          ((1 : ℝ) / (kPhi d : ℝ)) * |∑ z ∈ E_r.filter (fun z => IsCoprime z d), g z| ≤
        Bg * (E_r.card : ℝ) * ((2 * kBallConst) ^ 2 * (Real.log (Q : ℝ) + 1) ^ 2) := by
    have hper_d : ∀ d, |∑ z ∈ E_r.filter (fun z => IsCoprime z d), g z| ≤ Bg * (E_r.card : ℝ) := by
      intro d
      calc |∑ z ∈ E_r.filter (fun z => IsCoprime z d), g z|
          ≤ ∑ z ∈ E_r.filter (fun z => IsCoprime z d), |g z| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _z ∈ E_r.filter (fun z => IsCoprime z d), Bg :=
            Finset.sum_le_sum fun z hz => hg z (hE_sub (Finset.mem_filter.1 hz).1)
        _ ≤ ∑ _z ∈ E_r, Bg :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => hBg)
        _ = Bg * (E_r.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    calc ∑ d ∈ (kPrimaryBall Q).filter (fun d => IsCoprime w d),
            ((1 : ℝ) / (kPhi d : ℝ)) * |∑ z ∈ E_r.filter (fun z => IsCoprime z d), g z|
        ≤ ∑ d ∈ kPrimaryBall Q, ((1 : ℝ) / (kPhi d : ℝ)) * (Bg * (E_r.card : ℝ)) := by
          refine (Finset.sum_le_sum fun d _ =>
            mul_le_mul_of_nonneg_left (hper_d d) (by positivity)).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => by positivity))
      _ = (Bg * (E_r.card : ℝ)) * ∑ d ∈ kPrimaryBall Q, (1 : ℝ) / (kPhi d : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ => by ring
      _ ≤ (Bg * (E_r.card : ℝ)) * (2 * kBallConst * (Real.log (Q : ℝ) + 1)) ^ 2 :=
          mul_le_mul_of_nonneg_left (sum_inv_kPhi_le hQ) (by positivity)
      _ = Bg * (E_r.card : ℝ) * ((2 * kBallConst) ^ 2 * (Real.log (Q : ℝ) + 1) ^ 2) := by ring
  rw [Finset.sum_add_distrib]
  have hsum := (add_le_add hpart1 hpart2)
  have hfactor :
      Bg * (E_r.card : ℝ) * (C_τ * (CMGold.nrm w : ℝ) ^ (1 / (40 : ℝ))) +
          Bg * (E_r.card : ℝ) * ((2 * kBallConst) ^ 2 * (Real.log (Q : ℝ) + 1) ^ 2) =
        Bg * (E_r.card : ℝ) *
          (C_τ * (CMGold.nrm w : ℝ) ^ (1 / (40 : ℝ)) +
            (2 * kBallConst) ^ 2 * (Real.log (Q : ℝ) + 1) ^ 2) := by ring
  rw [hfactor] at hsum
  have hX1 : 0 ≤ (CMGold.nrm w : ℝ) ^ (1 / (40 : ℝ)) := by positivity
  have hX2 : 0 ≤ (Real.log (Q : ℝ) + 1) ^ 2 := by positivity
  have hinner :
      C_τ * (CMGold.nrm w : ℝ) ^ (1 / (40 : ℝ)) +
          (2 * kBallConst) ^ 2 * (Real.log (Q : ℝ) + 1) ^ 2 ≤
        (C_τ + (2 * kBallConst) ^ 2) *
          ((CMGold.nrm w : ℝ) ^ (1 / (40 : ℝ)) + (Real.log (Q : ℝ) + 1) ^ 2) := by
    nlinarith [hC_τ.le, sq_nonneg (2 * kBallConst), hX1, hX2]
  calc ∑ d ∈ (kPrimaryBall Q).filter (fun d => IsCoprime w d),
          |∑ z ∈ E_r.filter (fun z => d ∣ w - z), g z| +
        ∑ d ∈ (kPrimaryBall Q).filter (fun d => IsCoprime w d),
          ((1 : ℝ) / (kPhi d : ℝ)) * |∑ z ∈ E_r.filter (fun z => IsCoprime z d), g z|
      ≤ Bg * (E_r.card : ℝ) *
          (C_τ * (CMGold.nrm w : ℝ) ^ (1 / (40 : ℝ)) +
            (2 * kBallConst) ^ 2 * (Real.log (Q : ℝ) + 1) ^ 2) := hsum
    _ ≤ Bg * (C_card * (CMGold.nrm w : ℝ) ^ (2 / (3 : ℝ))) *
          ((C_τ + (2 * kBallConst) ^ 2) *
            ((CMGold.nrm w : ℝ) ^ (1 / (40 : ℝ)) + (Real.log (Q : ℝ) + 1) ^ 2)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hE_card hBg) hinner
          (by positivity) (by dsimp [C_card]; positivity)
    _ = C_tot * Bg * (CMGold.nrm w : ℝ) ^ (2 / (3 : ℝ)) *
          ((CMGold.nrm w : ℝ) ^ (1 / (40 : ℝ)) + (Real.log (Q : ℝ) + 1) ^ 2) := by
        dsimp [C_tot]; ring

/-! ### Part 3: Outer and Vaughan Type-II prime-power (`pwt` vs `wt`) BV discrepancies -/

set_option maxHeartbeats 800000 in
/-- Outer `pwt` vs `wt` BV discrepancy on any cell `embBox L_r U_r ⊆ boxW w`. -/
lemma embBox_pwt_sub_wt_bv_bound :
    ∃ C : ℝ, 0 < C ∧
    ∀ {w : 𝓞 K7}, IsBalancedTP w → 2 ≤ CMGold.nrm w →
      ∀ {M0 Q : ℕ}, 1 ≤ M0 → 1 ≤ Q →
      ∀ {r : InfinitePlace K7 → ℕ}, r ∈ gridIdx M0 →
        let L_r := gridLo (boxWLo w) (boxWHi w) M0 r
        let U_r := gridHi (boxWLo w) (boxWHi w) M0 r
        ∑ d ∈ (kPrimaryBall Q).filter (fun d => IsCoprime w d),
          (|∑ z ∈ (embBox L_r U_r).filter (fun z => d ∣ w - z), (CMGold.pwt z - CMGold.wt z)| +
            ((1 : ℝ) / (kPhi d : ℝ)) *
              |∑ z ∈ (embBox L_r U_r).filter (fun z => IsCoprime z d),
                (CMGold.pwt z - CMGold.wt z)|) ≤
          C * (CMGold.nrm w : ℝ) ^ (1 / (2 : ℝ)) * (Real.log (CMGold.nrm w : ℝ) + 1) ^ 2 *
            ((CMGold.nrm w : ℝ) ^ (1 / (40 : ℝ)) + (Real.log (Q : ℝ) + 1) ^ 2) := by
  obtain ⟨C_τ, hC_τ1, htau⟩ := kTau_le_rpow (1 / (40 : ℝ)) (by norm_num)
  have hC_τ : 0 < C_τ := zero_lt_one.trans_le hC_τ1
  have hkb := kBallConst_pos
  let C_tot : ℝ := 16 * kBallConst * (C_τ + (2 * kBallConst) ^ 2)
  refine ⟨C_tot, by dsimp [C_tot]; positivity, ?_⟩
  intro w hw hnw2 M0 Q hM0 hQ r hr L_r U_r
  have hsub : embBox L_r U_r ⊆ boxW w := grid_boxW_subset_boxW hw hM0 hr
  have hLr_pos : ∀ v, 0 < L_r v := fun v => by
    have h1 := (grid_boxW_coord_bounds hw hM0 hr v).1
    have hpos : 0 < (CMGold.nrm w : ℝ) ^ (1 / (3 : ℝ)) :=
      Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < CMGold.nrm w)) _
    exact (mul_pos c_lo_boxW_pos hpos).trans_le h1
  have hUr_lt2 : ∀ v, U_r v < 2 * L_r v := fun v => by
    have h1 := (grid_boxW_coord_bounds hw hM0 hr v).2.2.1
    have h0 := hLr_pos v
    linarith
  let Y : ℕ := max 2 (boxWXtilde w)
  have hY2 : 2 ≤ Y := le_max_left 2 _
  have hn_Y : ∀ z ∈ embBox L_r U_r, CMGold.nrm z ≤ Y := fun z hz =>
    (boxW_nrm_bounds hw.1 (hsub hz)).2.trans (le_max_right 2 _)
  have hY_le : (Y : ℝ) ≤ 2 * (CMGold.nrm w : ℝ) := by
    dsimp [Y]
    rw [Nat.cast_max]; push_cast
    refine max_le ?_ (boxWXtilde_le_two_nrm (by omega))
    have : (2 : ℝ) ≤ (CMGold.nrm w : ℝ) := by exact_mod_cast hnw2
    linarith
  have hsum_pwt :
      ∑ z ∈ embBox L_r U_r, |CMGold.pwt z - CMGold.wt z| ≤
        16 * kBallConst * (CMGold.nrm w : ℝ) ^ (1 / (2 : ℝ)) *
          (Real.log (CMGold.nrm w : ℝ) + 1) ^ 2 := by
    have hb := sum_abs_pwt_sub_wt_embBox_le hLr_pos hUr_lt2 hY2 hn_Y
    have hsqrt_le : Real.sqrt (Y : ℝ) ≤ 2 * (CMGold.nrm w : ℝ) ^ (1 / (2 : ℝ)) := by
      rw [← Real.sqrt_eq_rpow]
      calc Real.sqrt (Y : ℝ)
          ≤ Real.sqrt (2 * (CMGold.nrm w : ℝ)) := Real.sqrt_le_sqrt hY_le
        _ = Real.sqrt 2 * Real.sqrt (CMGold.nrm w : ℝ) := Real.sqrt_mul (by norm_num) _
        _ ≤ 2 * Real.sqrt (CMGold.nrm w : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
            rw [Real.sqrt_le_iff]; norm_num
    have hlogY_le : Real.log (Y : ℝ) ≤ 2 * (Real.log (CMGold.nrm w : ℝ) + 1) := by
      have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
      have hnw_pos : (0 : ℝ) < (CMGold.nrm w : ℝ) := by
        exact_mod_cast (by omega : 0 < CMGold.nrm w)
      have h1 : Real.log (Y : ℝ) ≤ Real.log (2 * (CMGold.nrm w : ℝ)) :=
        Real.log_le_log hY_pos hY_le
      rw [Real.log_mul (by norm_num) hnw_pos.ne'] at h1
      have hlog2_le1 : Real.log (2 : ℝ) ≤ 1 := by
        have := Real.add_one_le_exp (1 : ℝ)
        have hexp : (2 : ℝ) ≤ Real.exp 1 := by linarith
        simpa using Real.log_le_log (by norm_num) hexp
      have hlogw_nn : 0 ≤ Real.log (CMGold.nrm w : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ CMGold.nrm w))
      linarith
    have hlogY_nn : 0 ≤ Real.log (Y : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Y))
    have hsq_log : (Real.log (Y : ℝ)) ^ 2 ≤ 4 * (Real.log (CMGold.nrm w : ℝ) + 1) ^ 2 := by
      calc (Real.log (Y : ℝ)) ^ 2
          ≤ (2 * (Real.log (CMGold.nrm w : ℝ) + 1)) ^ 2 :=
            pow_le_pow_left₀ hlogY_nn hlogY_le 2
        _ = 4 * (Real.log (CMGold.nrm w : ℝ) + 1) ^ 2 := by ring
    calc ∑ z ∈ embBox L_r U_r, |CMGold.pwt z - CMGold.wt z|
        ≤ 2 * kBallConst * Real.sqrt (Y : ℝ) * (Real.log (Y : ℝ)) ^ 2 := hb
      _ = 2 * kBallConst * (Real.sqrt (Y : ℝ) * (Real.log (Y : ℝ)) ^ 2) := by ring
      _ ≤ 2 * kBallConst *
            ((2 * (CMGold.nrm w : ℝ) ^ (1 / (2 : ℝ))) *
              (4 * (Real.log (CMGold.nrm w : ℝ) + 1) ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hsqrt_le hsq_log (sq_nonneg _) (by positivity)) (by positivity)
      _ = 16 * kBallConst * (CMGold.nrm w : ℝ) ^ (1 / (2 : ℝ)) *
            (Real.log (CMGold.nrm w : ℝ) + 1) ^ 2 := by ring
  have hpart1 :
      ∑ d ∈ (kPrimaryBall Q).filter (fun d => IsCoprime w d),
          |∑ z ∈ (embBox L_r U_r).filter (fun z => d ∣ w - z), (CMGold.pwt z - CMGold.wt z)| ≤
        (∑ z ∈ embBox L_r U_r, |CMGold.pwt z - CMGold.wt z|) *
          (C_τ * (CMGold.nrm w : ℝ) ^ (1 / (40 : ℝ))) := by
    calc ∑ d ∈ (kPrimaryBall Q).filter (fun d => IsCoprime w d),
            |∑ z ∈ (embBox L_r U_r).filter (fun z => d ∣ w - z), (CMGold.pwt z - CMGold.wt z)|
        ≤ ∑ d ∈ kPrimaryBall Q,
            ∑ z ∈ embBox L_r U_r, if d ∣ w - z then |CMGold.pwt z - CMGold.wt z| else 0 := by
          refine (Finset.sum_le_sum fun d _ => ?_).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity))
          rw [← Finset.sum_filter]
          exact abs_sum_le_sum_abs _ _
      _ = ∑ z ∈ embBox L_r U_r,
            |CMGold.pwt z - CMGold.wt z| *
              (((kPrimaryBall Q).filter (fun d => d ∣ w - z)).card : ℝ) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ z ∈ embBox L_r U_r,
            |CMGold.pwt z - CMGold.wt z| * (C_τ * (CMGold.nrm w : ℝ) ^ (1 / (40 : ℝ))) :=
          Finset.sum_le_sum fun z hz => mul_le_mul_of_nonneg_left
            (card_dvd_sub_boxW_le hw (hsub hz) hC_τ.le (by norm_num) htau) (abs_nonneg _)
      _ = (∑ z ∈ embBox L_r U_r, |CMGold.pwt z - CMGold.wt z|) *
            (C_τ * (CMGold.nrm w : ℝ) ^ (1 / (40 : ℝ))) := (Finset.sum_mul _ _ _).symm
  have hpart2 :
      ∑ d ∈ (kPrimaryBall Q).filter (fun d => IsCoprime w d),
          ((1 : ℝ) / (kPhi d : ℝ)) *
            |∑ z ∈ (embBox L_r U_r).filter (fun z => IsCoprime z d),
              (CMGold.pwt z - CMGold.wt z)| ≤
        (∑ z ∈ embBox L_r U_r, |CMGold.pwt z - CMGold.wt z|) *
          ((2 * kBallConst) ^ 2 * (Real.log (Q : ℝ) + 1) ^ 2) := by
    have hper_d : ∀ d,
        |∑ z ∈ (embBox L_r U_r).filter (fun z => IsCoprime z d), (CMGold.pwt z - CMGold.wt z)| ≤
          ∑ z ∈ embBox L_r U_r, |CMGold.pwt z - CMGold.wt z| := fun d =>
      (abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => abs_nonneg _))
    calc ∑ d ∈ (kPrimaryBall Q).filter (fun d => IsCoprime w d),
            ((1 : ℝ) / (kPhi d : ℝ)) *
              |∑ z ∈ (embBox L_r U_r).filter (fun z => IsCoprime z d),
                (CMGold.pwt z - CMGold.wt z)|
        ≤ ∑ d ∈ kPrimaryBall Q,
            ((1 : ℝ) / (kPhi d : ℝ)) * (∑ z ∈ embBox L_r U_r, |CMGold.pwt z - CMGold.wt z|) := by
          refine (Finset.sum_le_sum fun d _ =>
            mul_le_mul_of_nonneg_left (hper_d d) (by positivity)).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => by positivity))
      _ = (∑ z ∈ embBox L_r U_r, |CMGold.pwt z - CMGold.wt z|) *
            ∑ d ∈ kPrimaryBall Q, (1 : ℝ) / (kPhi d : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ => by ring
      _ ≤ (∑ z ∈ embBox L_r U_r, |CMGold.pwt z - CMGold.wt z|) *
            (2 * kBallConst * (Real.log (Q : ℝ) + 1)) ^ 2 :=
          mul_le_mul_of_nonneg_left (sum_inv_kPhi_le hQ)
            (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      _ = (∑ z ∈ embBox L_r U_r, |CMGold.pwt z - CMGold.wt z|) *
            ((2 * kBallConst) ^ 2 * (Real.log (Q : ℝ) + 1) ^ 2) := by ring
  rw [Finset.sum_add_distrib]
  have hsum := (add_le_add hpart1 hpart2)
  have hX1 : 0 ≤ (CMGold.nrm w : ℝ) ^ (1 / (40 : ℝ)) := by positivity
  have hX2 : 0 ≤ (Real.log (Q : ℝ) + 1) ^ 2 := by positivity
  have hinner :
      C_τ * (CMGold.nrm w : ℝ) ^ (1 / (40 : ℝ)) +
          (2 * kBallConst) ^ 2 * (Real.log (Q : ℝ) + 1) ^ 2 ≤
        (C_τ + (2 * kBallConst) ^ 2) *
          ((CMGold.nrm w : ℝ) ^ (1 / (40 : ℝ)) + (Real.log (Q : ℝ) + 1) ^ 2) := by
    nlinarith [hC_τ.le, sq_nonneg (2 * kBallConst), hX1, hX2]
  calc ∑ d ∈ (kPrimaryBall Q).filter (fun d => IsCoprime w d),
          |∑ z ∈ (embBox L_r U_r).filter (fun z => d ∣ w - z), (CMGold.pwt z - CMGold.wt z)| +
        ∑ d ∈ (kPrimaryBall Q).filter (fun d => IsCoprime w d),
          ((1 : ℝ) / (kPhi d : ℝ)) *
            |∑ z ∈ (embBox L_r U_r).filter (fun z => IsCoprime z d),
              (CMGold.pwt z - CMGold.wt z)|
      ≤ (∑ z ∈ embBox L_r U_r, |CMGold.pwt z - CMGold.wt z|) *
          (C_τ * (CMGold.nrm w : ℝ) ^ (1 / (40 : ℝ)) +
            (2 * kBallConst) ^ 2 * (Real.log (Q : ℝ) + 1) ^ 2) := by
        rw [mul_add]; exact hsum
    _ ≤ (16 * kBallConst * (CMGold.nrm w : ℝ) ^ (1 / (2 : ℝ)) *
            (Real.log (CMGold.nrm w : ℝ) + 1) ^ 2) *
          ((C_τ + (2 * kBallConst) ^ 2) *
            ((CMGold.nrm w : ℝ) ^ (1 / (40 : ℝ)) + (Real.log (Q : ℝ) + 1) ^ 2)) :=
        mul_le_mul hsum_pwt hinner (by positivity) (by positivity)
    _ = C_tot * (CMGold.nrm w : ℝ) ^ (1 / (2 : ℝ)) * (Real.log (CMGold.nrm w : ℝ) + 1) ^ 2 *
          ((CMGold.nrm w : ℝ) ^ (1 / (40 : ℝ)) + (Real.log (Q : ℝ) + 1) ^ 2) := by
        dsimp [C_tot]; ring

/-- Pointwise Vaughan Type-II `wt` vs `pwt` discrepancy at `z`. -/
def kTypeIIPrimePowDiff (U V : ℕ) (z : 𝓞 K7) : ℝ :=
  ∑ m ∈ (kDivisors z).filter (fun m => U < CMGold.nrm m ∧ V < CMGold.nrm (kDiv z m)),
    (kVaughanA U m : ℝ) * (CMGold.wt (kDiv z m) - CMGold.pwt (kDiv z m))

set_option maxHeartbeats 1200000 in
/-- Vaughan Type-II `wt` vs `pwt` BV discrepancy on `embBox L_r U_r ⊆ boxW w` (`1 ≤ V`):
gives `O(N(w)^(41/40) / √V * (log N(w) + 1)^2 * (N(w)^(1/80) + (log Q + 1)^2))`, which for
`V ≈ N(w)^(1/6)` (`S^(1/2)`) is `O(N(w)^(113/120))` power saving. -/
lemma typeII_pwt_sub_wt_bv_bound :
    ∃ C : ℝ, 0 < C ∧
    ∀ {w : 𝓞 K7}, IsBalancedTP w → 2 ≤ CMGold.nrm w →
      ∀ {M0 Q U V : ℕ}, 1 ≤ M0 → 1 ≤ Q → 1 ≤ V →
      ∀ {r : InfinitePlace K7 → ℕ}, r ∈ gridIdx M0 →
        let L_r := gridLo (boxWLo w) (boxWHi w) M0 r
        let U_r := gridHi (boxWLo w) (boxWHi w) M0 r
        ∑ d ∈ (kPrimaryBall Q).filter (fun d => IsCoprime w d),
          (|∑ z ∈ (embBox L_r U_r).filter (fun z => d ∣ w - z), kTypeIIPrimePowDiff U V z| +
            ((1 : ℝ) / (kPhi d : ℝ)) *
              |∑ z ∈ (embBox L_r U_r).filter (fun z => IsCoprime z d),
                kTypeIIPrimePowDiff U V z|) ≤
          C * ((CMGold.nrm w : ℝ) ^ (81 / (80 : ℝ)) / Real.sqrt (V : ℝ)) *
            (Real.log (CMGold.nrm w : ℝ) + 1) ^ 2 *
            ((CMGold.nrm w : ℝ) ^ (1 / (80 : ℝ)) + (Real.log (Q : ℝ) + 1) ^ 2) := by
  obtain ⟨C_τ, hC_τ1, htau⟩ := kTau_le_rpow (1 / (80 : ℝ)) (by norm_num)
  have hC_τ : 0 < C_τ := zero_lt_one.trans_le hC_τ1
  have hkb := kBallConst_pos
  let C_box : ℝ := 96 * C_τ * kBallConst ^ 2
  let C_tot : ℝ := C_box * (C_τ + (2 * kBallConst) ^ 2)
  refine ⟨C_tot, by dsimp [C_tot, C_box]; positivity, ?_⟩
  intro w hw hnw2 M0 Q U V hM0 hQ hV1 r hr L_r U_r
  have hsub : embBox L_r U_r ⊆ boxW w := grid_boxW_subset_boxW hw hM0 hr
  have hLr_pos : ∀ v, 0 < L_r v := fun v => by
    have h1 := (grid_boxW_coord_bounds hw hM0 hr v).1
    have hpos : 0 < (CMGold.nrm w : ℝ) ^ (1 / (3 : ℝ)) :=
      Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < CMGold.nrm w)) _
    exact (mul_pos c_lo_boxW_pos hpos).trans_le h1
  have hUr_lt2 : ∀ v, U_r v < 2 * L_r v := fun v => by
    have h1 := (grid_boxW_coord_bounds hw hM0 hr v).2.2.1
    have h0 := hLr_pos v
    linarith
  let M_hi : ℕ := boxWXtilde w / V
  have hXtilde_le : (boxWXtilde w : ℝ) ≤ 2 * (CMGold.nrm w : ℝ) :=
    boxWXtilde_le_two_nrm (by omega)
  have hV_pos : (0 : ℝ) < (V : ℝ) := by exact_mod_cast hV1
  have hM_hi_le : (M_hi : ℝ) ≤ 2 * (CMGold.nrm w : ℝ) / (V : ℝ) := by
    dsimp [M_hi]
    exact Nat.cast_div_le.trans (div_le_div_of_nonneg_right hXtilde_le hV_pos.le)
  have hsum_cell :
      ∑ z ∈ embBox L_r U_r, |kTypeIIPrimePowDiff U V z| ≤
        C_box * ((CMGold.nrm w : ℝ) ^ (81 / (80 : ℝ)) / Real.sqrt (V : ℝ)) *
          (Real.log (CMGold.nrm w : ℝ) + 1) ^ 2 := by
    have hpt : ∀ z ∈ embBox L_r U_r,
        |kTypeIIPrimePowDiff U V z| ≤
          ∑ m ∈ kPrimaryBall M_hi,
            if m ∣ z then
              (C_τ * (2 * (CMGold.nrm w : ℝ)) ^ (1 / (80 : ℝ))) *
                |CMGold.pwt (kDiv z m) - CMGold.wt (kDiv z m)|
            else 0 := by
      intro z hz
      have hz_nrm : CMGold.nrm z ≤ boxWXtilde w := (boxW_nrm_bounds hw.1 (hsub hz)).2
      unfold kTypeIIPrimePowDiff
      refine (abs_sum_le_sum_abs _ _).trans ?_
      rw [← Finset.sum_filter]
      have hsub_m :
          (kDivisors z).filter (fun m => U < CMGold.nrm m ∧ V < CMGold.nrm (kDiv z m)) ⊆
            (kPrimaryBall M_hi).filter (fun m => m ∣ z) := by
        intro m hm
        rcases Finset.mem_filter.1 hm with ⟨hmD, _, hVk⟩
        rcases mem_kDivisors.1 hmD with ⟨_, hpm, hmz⟩
        have hgn : CMGold.nrm m * CMGold.nrm (kDiv z m) = CMGold.nrm z := by
          rw [← CMGold.nrm_mul, mul_kDiv hmz]
        have hm_le : CMGold.nrm m ≤ M_hi := by
          dsimp [M_hi]
          rw [Nat.le_div_iff_mul_le hV1]
          have : CMGold.nrm m * V ≤ CMGold.nrm m * CMGold.nrm (kDiv z m) :=
            Nat.mul_le_mul_left _ hVk.le
          omega
        exact Finset.mem_filter.2 ⟨mem_kPrimaryBall.2 ⟨hpm, hm_le⟩, hmz⟩
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub_m
        (fun _ _ _ => by positivity)).trans ?_
      refine Finset.sum_le_sum fun m hm => ?_
      rcases Finset.mem_filter.1 hm with ⟨hmB, hmz⟩
      have hpm := (mem_kPrimaryBall.1 hmB).1
      have hm0 : m ≠ 0 := isPrimary_ne_zero hpm
      have hz0 : z ≠ 0 := embBox_ne_zero hLr_pos hz
      have hnm_le : (CMGold.nrm m : ℝ) ≤ 2 * (CMGold.nrm w : ℝ) :=
        (by exact_mod_cast (CMGold.nrm_le_of_dvd hz0 hmz).trans hz_nrm :
          (CMGold.nrm m : ℝ) ≤ _).trans hXtilde_le
      have htau_m : |(kVaughanA U m : ℝ)| ≤ C_τ * (2 * (CMGold.nrm w : ℝ)) ^ (1 / (80 : ℝ)) :=
        (abs_kVaughanA_le U m).trans ((htau m hm0).trans
          (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (Nat.cast_nonneg _) hnm_le (by norm_num)) hC_τ.le))
      rw [abs_mul, abs_sub_comm]
      exact mul_le_mul_of_nonneg_right htau_m (abs_nonneg _)
    calc ∑ z ∈ embBox L_r U_r, |kTypeIIPrimePowDiff U V z|
        ≤ ∑ z ∈ embBox L_r U_r, ∑ m ∈ kPrimaryBall M_hi,
            if m ∣ z then
              (C_τ * (2 * (CMGold.nrm w : ℝ)) ^ (1 / (80 : ℝ))) *
                |CMGold.pwt (kDiv z m) - CMGold.wt (kDiv z m)|
            else 0 := Finset.sum_le_sum hpt
      _ = (C_τ * (2 * (CMGold.nrm w : ℝ)) ^ (1 / (80 : ℝ))) *
            ∑ m ∈ kPrimaryBall M_hi,
              ∑ z ∈ (embBox L_r U_r).filter (fun z => m ∣ z),
                |CMGold.pwt (kDiv z m) - CMGold.wt (kDiv z m)| := by
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [← Finset.sum_filter, Finset.mul_sum]
      _ ≤ (C_τ * (2 * (CMGold.nrm w : ℝ)) ^ (1 / (80 : ℝ))) *
            ∑ m ∈ kPrimaryBall M_hi,
              (16 * kBallConst * Real.sqrt ((CMGold.nrm w : ℝ) / (CMGold.nrm m : ℝ)) *
                (Real.log (CMGold.nrm w : ℝ) + 1) ^ 2) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m hm => ?_) (by positivity)
          have hpm := (mem_kPrimaryBall.1 hm).1
          have hm_pos : ∀ v, 0 < realVal m v := realVal_pos_of_isPrimary hpm
          have hm0 : m ≠ 0 := isPrimary_ne_zero hpm
          have hnm_pos : (0 : ℝ) < (CMGold.nrm m : ℝ) := by exact_mod_cast (nrm_pos_iff m).2 hm0
          let Lm : InfinitePlace K7 → ℝ := fun v => L_r v / realVal m v
          let Um : InfinitePlace K7 → ℝ := fun v => U_r v / realVal m v
          have hbij :
              ∑ z ∈ (embBox L_r U_r).filter (fun z => m ∣ z),
                  |CMGold.pwt (kDiv z m) - CMGold.wt (kDiv z m)| =
                ∑ k ∈ embBox Lm Um, |CMGold.pwt k - CMGold.wt k| := by
            symm
            refine Finset.sum_nbij (fun k => m * k) ?_ ?_ ?_ ?_
            · intro k hk
              rw [mem_embBox] at hk
              refine Finset.mem_filter.2 ⟨mem_embBox.2 fun v => ?_, dvd_mul_right m k⟩
              have hv := hk v
              have h1 := (div_le_iff₀ (hm_pos v)).mp hv.1
              have h2 := (le_div_iff₀ (hm_pos v)).mp hv.2
              rw [realVal_mul]
              exact ⟨by linarith, by linarith⟩
            · intro k1 _ k2 _ heq
              exact mul_left_cancel₀ hm0 heq
            · intro z hz
              rw [Finset.mem_coe, Finset.mem_filter] at hz
              rcases hz with ⟨hzB, hmz⟩
              rw [mem_embBox] at hzB
              refine ⟨kDiv z m, Finset.mem_coe.2 (mem_embBox.2 fun v => ?_), mul_kDiv hmz⟩
              have hv := hzB v
              have hmul : realVal m v * realVal (kDiv z m) v = realVal z v := by
                rw [← realVal_mul, mul_kDiv hmz]
              exact ⟨(div_le_iff₀ (hm_pos v)).mpr (by linarith),
                (le_div_iff₀ (hm_pos v)).mpr (by linarith)⟩
            · intro k _
              rw [kDiv_mul_left hm0]
          rw [hbij]
          have hLm_pos : ∀ v, 0 < Lm v := fun v => div_pos (hLr_pos v) (hm_pos v)
          have hUm_lt2 : ∀ v, Um v < 2 * Lm v := fun v => by
            dsimp [Lm, Um]
            rw [show 2 * (L_r v / realVal m v) = (2 * L_r v) / realVal m v by ring]
            exact div_lt_div_of_pos_right (hUr_lt2 v) (hm_pos v)
          let Ym : ℕ := max 2 (boxWXtilde w / CMGold.nrm m)
          have hYm2 : 2 ≤ Ym := le_max_left 2 _
          have hn_Ym : ∀ k ∈ embBox Lm Um, CMGold.nrm k ≤ Ym := by
            intro k hk
            have hmk : m * k ∈ boxW w := by
              refine hsub (mem_embBox.2 fun v => ?_)
              have hv := (mem_embBox.1 hk) v
              have h1 := (div_le_iff₀ (hm_pos v)).mp hv.1
              have h2 := (le_div_iff₀ (hm_pos v)).mp hv.2
              rw [realVal_mul]
              exact ⟨by linarith, by linarith⟩
            have h1 : CMGold.nrm m * CMGold.nrm k ≤ boxWXtilde w := by
              rw [← CMGold.nrm_mul]
              exact (boxW_nrm_bounds hw.1 hmk).2
            have h2 : CMGold.nrm k ≤ boxWXtilde w / CMGold.nrm m :=
              (Nat.le_div_iff_mul_le ((nrm_pos_iff m).2 hm0)).2 (by rw [mul_comm]; exact h1)
            exact h2.trans (le_max_right 2 _)
          have hb_m := sum_abs_pwt_sub_wt_embBox_le hLm_pos hUm_lt2 hYm2 hn_Ym
          have hm_le_nw : (CMGold.nrm m : ℝ) ≤ 2 * (CMGold.nrm w : ℝ) := by
            have h1 : (CMGold.nrm m : ℝ) ≤ (M_hi : ℝ) :=
              by exact_mod_cast (mem_kPrimaryBall.1 hm).2
            have hV_ge1 : (1 : ℝ) ≤ (V : ℝ) := by exact_mod_cast hV1
            exact h1.trans (hM_hi_le.trans (div_le_self (by positivity) hV_ge1))
          have hYm_le_ratio : (Ym : ℝ) ≤ 4 * ((CMGold.nrm w : ℝ) / (CMGold.nrm m : ℝ)) := by
            dsimp [Ym]
            rw [Nat.cast_max]; push_cast
            refine max_le ?_ ?_
            · rw [← mul_div_assoc, le_div_iff₀' hnm_pos]
              linarith only [hm_le_nw]
            · calc ((boxWXtilde w / CMGold.nrm m : ℕ) : ℝ)
                  ≤ (boxWXtilde w : ℝ) / (CMGold.nrm m : ℝ) := Nat.cast_div_le
                _ ≤ (2 * (CMGold.nrm w : ℝ)) / (CMGold.nrm m : ℝ) :=
                    div_le_div_of_nonneg_right hXtilde_le hnm_pos.le
                _ ≤ 4 * ((CMGold.nrm w : ℝ) / (CMGold.nrm m : ℝ)) := by
                    have : 0 ≤ (CMGold.nrm w : ℝ) / (CMGold.nrm m : ℝ) := by positivity
                    rw [mul_div_assoc]
                    linarith only [this]
          have hsqrt_Ym : Real.sqrt (Ym : ℝ) ≤
              2 * Real.sqrt ((CMGold.nrm w : ℝ) / (CMGold.nrm m : ℝ)) := by
            calc Real.sqrt (Ym : ℝ)
                ≤ Real.sqrt (4 * ((CMGold.nrm w : ℝ) / (CMGold.nrm m : ℝ))) :=
                  Real.sqrt_le_sqrt hYm_le_ratio
              _ = Real.sqrt 4 * Real.sqrt ((CMGold.nrm w : ℝ) / (CMGold.nrm m : ℝ)) :=
                  Real.sqrt_mul (by norm_num) _
              _ = 2 * Real.sqrt ((CMGold.nrm w : ℝ) / (CMGold.nrm m : ℝ)) := by
                  have h4 : Real.sqrt (4 : ℝ) = 2 := by
                    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
                  rw [h4]
          have hYm_le_2nw : (Ym : ℝ) ≤ 2 * (CMGold.nrm w : ℝ) := by
            dsimp [Ym]
            rw [Nat.cast_max]; push_cast
            refine max_le ?_ ?_
            · have : (2 : ℝ) ≤ (CMGold.nrm w : ℝ) := by exact_mod_cast hnw2
              linarith
            · exact (by exact_mod_cast Nat.div_le_self _ _ :
                ((boxWXtilde w / CMGold.nrm m : ℕ) : ℝ) ≤ _).trans hXtilde_le
          have hlogYm_le : Real.log (Ym : ℝ) ≤ 2 * (Real.log (CMGold.nrm w : ℝ) + 1) := by
            have hYm_pos : (0 : ℝ) < (Ym : ℝ) := by exact_mod_cast (by omega : 0 < Ym)
            have hnw_pos : (0 : ℝ) < (CMGold.nrm w : ℝ) := by
              exact_mod_cast (by omega : 0 < CMGold.nrm w)
            have h1 := Real.log_le_log hYm_pos hYm_le_2nw
            rw [Real.log_mul (by norm_num) hnw_pos.ne'] at h1
            have hlog2_le1 : Real.log (2 : ℝ) ≤ 1 := by
              have hexp : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
              simpa using Real.log_le_log (by norm_num) hexp
            have hlogw_nn : 0 ≤ Real.log (CMGold.nrm w : ℝ) :=
              Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ CMGold.nrm w))
            linarith
          have hlogYm_nn : 0 ≤ Real.log (Ym : ℝ) :=
            Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Ym))
          have hsq_log : (Real.log (Ym : ℝ)) ^ 2 ≤ 4 * (Real.log (CMGold.nrm w : ℝ) + 1) ^ 2 := by
            calc (Real.log (Ym : ℝ)) ^ 2
                ≤ (2 * (Real.log (CMGold.nrm w : ℝ) + 1)) ^ 2 :=
                  pow_le_pow_left₀ hlogYm_nn hlogYm_le 2
              _ = 4 * (Real.log (CMGold.nrm w : ℝ) + 1) ^ 2 := by ring
          calc ∑ k ∈ embBox Lm Um, |CMGold.pwt k - CMGold.wt k|
              ≤ 2 * kBallConst * (Real.sqrt (Ym : ℝ) * (Real.log (Ym : ℝ)) ^ 2) := by
                linarith only [hb_m]
            _ ≤ 2 * kBallConst *
                  ((2 * Real.sqrt ((CMGold.nrm w : ℝ) / (CMGold.nrm m : ℝ))) *
                    (4 * (Real.log (CMGold.nrm w : ℝ) + 1) ^ 2)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul hsqrt_Ym hsq_log (sq_nonneg _) (by positivity)) (by positivity)
            _ = 16 * kBallConst * Real.sqrt ((CMGold.nrm w : ℝ) / (CMGold.nrm m : ℝ)) *
                  (Real.log (CMGold.nrm w : ℝ) + 1) ^ 2 := by ring
      _ ≤ C_box * ((CMGold.nrm w : ℝ) ^ (81 / (80 : ℝ)) / Real.sqrt (V : ℝ)) *
            (Real.log (CMGold.nrm w : ℝ) + 1) ^ 2 := by
          have hrw_m :
              ∑ m ∈ kPrimaryBall M_hi,
                  (16 * kBallConst * Real.sqrt ((CMGold.nrm w : ℝ) / (CMGold.nrm m : ℝ)) *
                    (Real.log (CMGold.nrm w : ℝ) + 1) ^ 2) =
                (16 * kBallConst * Real.sqrt (CMGold.nrm w : ℝ) *
                  (Real.log (CMGold.nrm w : ℝ) + 1) ^ 2) *
                  ∑ m ∈ kPrimaryBall M_hi, (1 : ℝ) / Real.sqrt (CMGold.nrm m : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [Real.sqrt_div (Nat.cast_nonneg _)]
            ring
          rw [hrw_m]
          have hsum_m : ∑ m ∈ kPrimaryBall M_hi, (1 : ℝ) / Real.sqrt (CMGold.nrm m : ℝ) ≤
              3 * kBallConst * (Real.sqrt 2 * Real.sqrt (CMGold.nrm w : ℝ) / Real.sqrt (V : ℝ)) := by
            calc ∑ m ∈ kPrimaryBall M_hi, (1 : ℝ) / Real.sqrt (CMGold.nrm m : ℝ)
                ≤ 3 * kBallConst * Real.sqrt (M_hi : ℝ) := sum_inv_sqrt_nrm_le M_hi
              _ ≤ 3 * kBallConst * Real.sqrt (2 * (CMGold.nrm w : ℝ) / (V : ℝ)) :=
                  mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hM_hi_le) (by positivity)
              _ = 3 * kBallConst *
                    (Real.sqrt 2 * Real.sqrt (CMGold.nrm w : ℝ) / Real.sqrt (V : ℝ)) := by
                  rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num)]
          have h2_80 : (2 : ℝ) ^ (1 / (80 : ℝ)) * Real.sqrt 2 ≤ 2 := by
            have h1 : (2 : ℝ) ^ (1 / (80 : ℝ)) ≤ (2 : ℝ) ^ (1 / (2 : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            rw [← Real.sqrt_eq_rpow] at h1
            calc (2 : ℝ) ^ (1 / (80 : ℝ)) * Real.sqrt 2
                ≤ Real.sqrt 2 * Real.sqrt 2 :=
                  mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
              _ = 2 := Real.mul_self_sqrt (by norm_num)
          have hnw_pos : (0 : ℝ) < (CMGold.nrm w : ℝ) := by
            exact_mod_cast (by omega : 0 < CMGold.nrm w)
          have hpow_id :
              (2 * (CMGold.nrm w : ℝ)) ^ (1 / (80 : ℝ)) *
                Real.sqrt (CMGold.nrm w : ℝ) * Real.sqrt (CMGold.nrm w : ℝ) =
              (2 : ℝ) ^ (1 / (80 : ℝ)) * (CMGold.nrm w : ℝ) ^ (81 / (80 : ℝ)) := by
            rw [Real.mul_rpow (by norm_num) hnw_pos.le, mul_assoc,
              Real.mul_self_sqrt hnw_pos.le, mul_assoc]
            congr 1
            rw [← Real.rpow_add_one hnw_pos.ne']
            congr 1; norm_num
          have hstep1 := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hsum_m
              (by positivity : 0 ≤ 16 * kBallConst * Real.sqrt (CMGold.nrm w : ℝ) *
                (Real.log (CMGold.nrm w : ℝ) + 1) ^ 2))
            (by positivity : 0 ≤ C_τ * (2 * (CMGold.nrm w : ℝ)) ^ (1 / (80 : ℝ)))
          refine hstep1.trans ?_
          have rearr :
              (C_τ * (2 * (CMGold.nrm w : ℝ)) ^ (1 / (80 : ℝ))) *
                ((16 * kBallConst * Real.sqrt (CMGold.nrm w : ℝ) *
                  (Real.log (CMGold.nrm w : ℝ) + 1) ^ 2) *
                  (3 * kBallConst *
                    (Real.sqrt 2 * Real.sqrt (CMGold.nrm w : ℝ) / Real.sqrt (V : ℝ)))) =
              (48 * C_τ * kBallConst ^ 2) *
                (((2 : ℝ) ^ (1 / (80 : ℝ)) * Real.sqrt 2)) *
                ((CMGold.nrm w : ℝ) ^ (81 / (80 : ℝ)) / Real.sqrt (V : ℝ)) *
                (Real.log (CMGold.nrm w : ℝ) + 1) ^ 2 := by
            have h := hpow_id
            calc (C_τ * (2 * (CMGold.nrm w : ℝ)) ^ (1 / (80 : ℝ))) *
                  ((16 * kBallConst * Real.sqrt (CMGold.nrm w : ℝ) *
                    (Real.log (CMGold.nrm w : ℝ) + 1) ^ 2) *
                    (3 * kBallConst *
                      (Real.sqrt 2 * Real.sqrt (CMGold.nrm w : ℝ) / Real.sqrt (V : ℝ))))
                = (48 * C_τ * kBallConst ^ 2 * Real.sqrt 2) *
                    ((2 * (CMGold.nrm w : ℝ)) ^ (1 / (80 : ℝ)) *
                      Real.sqrt (CMGold.nrm w : ℝ) * Real.sqrt (CMGold.nrm w : ℝ)) /
                    Real.sqrt (V : ℝ) * (Real.log (CMGold.nrm w : ℝ) + 1) ^ 2 := by ring
              _ = (48 * C_τ * kBallConst ^ 2) *
                    (((2 : ℝ) ^ (1 / (80 : ℝ)) * Real.sqrt 2)) *
                    ((CMGold.nrm w : ℝ) ^ (81 / (80 : ℝ)) / Real.sqrt (V : ℝ)) *
                    (Real.log (CMGold.nrm w : ℝ) + 1) ^ 2 := by rw [h]; ring
          rw [rearr]
          have h96 : (48 * C_τ * kBallConst ^ 2) * ((2 : ℝ) ^ (1 / (80 : ℝ)) * Real.sqrt 2) ≤
              C_box := by
            dsimp [C_box]
            have : 0 ≤ 48 * C_τ * kBallConst ^ 2 := by positivity
            nlinarith [h2_80, this]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h96 (by positivity)) (by positivity)
  have hpart1 :
      ∑ d ∈ (kPrimaryBall Q).filter (fun d => IsCoprime w d),
          |∑ z ∈ (embBox L_r U_r).filter (fun z => d ∣ w - z), kTypeIIPrimePowDiff U V z| ≤
        (∑ z ∈ embBox L_r U_r, |kTypeIIPrimePowDiff U V z|) *
          (C_τ * (CMGold.nrm w : ℝ) ^ (1 / (80 : ℝ))) := by
    calc ∑ d ∈ (kPrimaryBall Q).filter (fun d => IsCoprime w d),
            |∑ z ∈ (embBox L_r U_r).filter (fun z => d ∣ w - z), kTypeIIPrimePowDiff U V z|
        ≤ ∑ d ∈ kPrimaryBall Q,
            ∑ z ∈ embBox L_r U_r, if d ∣ w - z then |kTypeIIPrimePowDiff U V z| else 0 := by
          refine (Finset.sum_le_sum fun d _ => ?_).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity))
          rw [← Finset.sum_filter]
          exact abs_sum_le_sum_abs _ _
      _ = ∑ z ∈ embBox L_r U_r,
            |kTypeIIPrimePowDiff U V z| *
              (((kPrimaryBall Q).filter (fun d => d ∣ w - z)).card : ℝ) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ z ∈ embBox L_r U_r,
            |kTypeIIPrimePowDiff U V z| * (C_τ * (CMGold.nrm w : ℝ) ^ (1 / (80 : ℝ))) :=
          Finset.sum_le_sum fun z hz => mul_le_mul_of_nonneg_left
            (card_dvd_sub_boxW_le hw (hsub hz) hC_τ.le (by norm_num) htau) (abs_nonneg _)
      _ = (∑ z ∈ embBox L_r U_r, |kTypeIIPrimePowDiff U V z|) *
            (C_τ * (CMGold.nrm w : ℝ) ^ (1 / (80 : ℝ))) := (Finset.sum_mul _ _ _).symm
  have hpart2 :
      ∑ d ∈ (kPrimaryBall Q).filter (fun d => IsCoprime w d),
          ((1 : ℝ) / (kPhi d : ℝ)) *
            |∑ z ∈ (embBox L_r U_r).filter (fun z => IsCoprime z d), kTypeIIPrimePowDiff U V z| ≤
        (∑ z ∈ embBox L_r U_r, |kTypeIIPrimePowDiff U V z|) *
          ((2 * kBallConst) ^ 2 * (Real.log (Q : ℝ) + 1) ^ 2) := by
    have hper_d : ∀ d,
        |∑ z ∈ (embBox L_r U_r).filter (fun z => IsCoprime z d), kTypeIIPrimePowDiff U V z| ≤
          ∑ z ∈ embBox L_r U_r, |kTypeIIPrimePowDiff U V z| := fun d =>
      (abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => abs_nonneg _))
    calc ∑ d ∈ (kPrimaryBall Q).filter (fun d => IsCoprime w d),
            ((1 : ℝ) / (kPhi d : ℝ)) *
              |∑ z ∈ (embBox L_r U_r).filter (fun z => IsCoprime z d),
                kTypeIIPrimePowDiff U V z|
        ≤ ∑ d ∈ kPrimaryBall Q,
            ((1 : ℝ) / (kPhi d : ℝ)) * (∑ z ∈ embBox L_r U_r, |kTypeIIPrimePowDiff U V z|) := by
          refine (Finset.sum_le_sum fun d _ =>
            mul_le_mul_of_nonneg_left (hper_d d) (by positivity)).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => by positivity))
      _ = (∑ z ∈ embBox L_r U_r, |kTypeIIPrimePowDiff U V z|) *
            ∑ d ∈ kPrimaryBall Q, (1 : ℝ) / (kPhi d : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ => by ring
      _ ≤ (∑ z ∈ embBox L_r U_r, |kTypeIIPrimePowDiff U V z|) *
            (2 * kBallConst * (Real.log (Q : ℝ) + 1)) ^ 2 :=
          mul_le_mul_of_nonneg_left (sum_inv_kPhi_le hQ)
            (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      _ = (∑ z ∈ embBox L_r U_r, |kTypeIIPrimePowDiff U V z|) *
            ((2 * kBallConst) ^ 2 * (Real.log (Q : ℝ) + 1) ^ 2) := by ring
  rw [Finset.sum_add_distrib]
  have hsum := (add_le_add hpart1 hpart2)
  have hX1 : 0 ≤ (CMGold.nrm w : ℝ) ^ (1 / (80 : ℝ)) := by positivity
  have hX2 : 0 ≤ (Real.log (Q : ℝ) + 1) ^ 2 := by positivity
  have hinner :
      C_τ * (CMGold.nrm w : ℝ) ^ (1 / (80 : ℝ)) +
          (2 * kBallConst) ^ 2 * (Real.log (Q : ℝ) + 1) ^ 2 ≤
        (C_τ + (2 * kBallConst) ^ 2) *
          ((CMGold.nrm w : ℝ) ^ (1 / (80 : ℝ)) + (Real.log (Q : ℝ) + 1) ^ 2) := by
    nlinarith [hC_τ.le, sq_nonneg (2 * kBallConst), hX1, hX2]
  calc ∑ d ∈ (kPrimaryBall Q).filter (fun d => IsCoprime w d),
          |∑ z ∈ (embBox L_r U_r).filter (fun z => d ∣ w - z), kTypeIIPrimePowDiff U V z| +
        ∑ d ∈ (kPrimaryBall Q).filter (fun d => IsCoprime w d),
          ((1 : ℝ) / (kPhi d : ℝ)) *
            |∑ z ∈ (embBox L_r U_r).filter (fun z => IsCoprime z d),
              kTypeIIPrimePowDiff U V z|
      ≤ (∑ z ∈ embBox L_r U_r, |kTypeIIPrimePowDiff U V z|) *
          (C_τ * (CMGold.nrm w : ℝ) ^ (1 / (80 : ℝ)) +
            (2 * kBallConst) ^ 2 * (Real.log (Q : ℝ) + 1) ^ 2) := by
        rw [mul_add]; exact hsum
    _ ≤ (C_box * ((CMGold.nrm w : ℝ) ^ (81 / (80 : ℝ)) / Real.sqrt (V : ℝ)) *
            (Real.log (CMGold.nrm w : ℝ) + 1) ^ 2) *
          ((C_τ + (2 * kBallConst) ^ 2) *
            ((CMGold.nrm w : ℝ) ^ (1 / (80 : ℝ)) + (Real.log (Q : ℝ) + 1) ^ 2)) :=
        mul_le_mul hsum_cell hinner (by positivity) (by dsimp [C_box]; positivity)
    _ = C_tot * ((CMGold.nrm w : ℝ) ^ (81 / (80 : ℝ)) / Real.sqrt (V : ℝ)) *
          (Real.log (CMGold.nrm w : ℝ) + 1) ^ 2 *
          ((CMGold.nrm w : ℝ) ^ (1 / (80 : ℝ)) + (Real.log (Q : ℝ) + 1) ^ 2) := by
        dsimp [C_tot]; ring

/-! ### Part 4: Total `boxW w` divisor-moment (`S₁_rem`), straddling, and non-coprime bounds -/

set_option maxHeartbeats 800000 in
/-- Total `kTau` BV sum over `boxW w`: both congruence and main-term sums of `kTau z` over
`z ∈ boxW w` and `d ∈ kPrimaryBall Q` are `O(N(w) * (log N(w) + 1)^2 * ((log N(w) + 1)^2 + (log Q + 1)^2))`. -/
lemma boxW_kTau_rem_bv_bound :
    ∃ C : ℝ, 0 < C ∧
    ∀ {w : 𝓞 K7}, IsBalancedTP w → 2 ≤ CMGold.nrm w →
      ∀ {Q : ℕ}, 1 ≤ Q →
        ∑ d ∈ (kPrimaryBall Q).filter (fun d => IsCoprime w d),
          ((∑ z ∈ (boxW w).filter (fun z => d ∣ w - z), (kTau z : ℝ)) +
            ((1 : ℝ) / (kPhi d : ℝ)) * ∑ z ∈ boxW w, (kTau z : ℝ)) ≤
          C * (CMGold.nrm w : ℝ) * (Real.log (CMGold.nrm w : ℝ) + 1) ^ 2 *
            ((Real.log (CMGold.nrm w : ℝ) + 1) ^ 2 + (Real.log (Q : ℝ) + 1) ^ 2) := by
  have hkb := kBallConst_pos
  let C_tot : ℝ := 32 * (2 * kBallConst) ^ 4
  refine ⟨C_tot, by dsimp [C_tot]; positivity, ?_⟩
  intro w hw hnw2 Q hQ
  have hXt1 : 1 ≤ boxWXtilde w := by
    have hpos : (0 : ℝ) < (5001 / 10000 : ℝ) ^ 3 * (CMGold.nrm w : ℝ) := by
      have : (0 : ℝ) < (CMGold.nrm w : ℝ) := by exact_mod_cast (by omega : 0 < CMGold.nrm w)
      positivity
    exact Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 hpos).ne'
  have hXt_le : (boxWXtilde w : ℝ) ≤ 2 * (CMGold.nrm w : ℝ) :=
    boxWXtilde_le_two_nrm (by omega)
  have hlogXt_le : Real.log (boxWXtilde w : ℝ) + 1 ≤ 2 * (Real.log (CMGold.nrm w : ℝ) + 1) := by
    have hXt_pos : (0 : ℝ) < (boxWXtilde w : ℝ) := by exact_mod_cast hXt1
    have hnw_pos : (0 : ℝ) < (CMGold.nrm w : ℝ) := by
      exact_mod_cast (by omega : 0 < CMGold.nrm w)
    have h1 := Real.log_le_log hXt_pos hXt_le
    rw [Real.log_mul (by norm_num) hnw_pos.ne'] at h1
    have hlog2_le1 : Real.log (2 : ℝ) ≤ 1 := by
      have hexp : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      simpa using Real.log_le_log (by norm_num) hexp
    have hlogw_nn : 0 ≤ Real.log (CMGold.nrm w : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ CMGold.nrm w))
    linarith
  have hinj_p : Set.InjOn primary (boxW w : Set (𝓞 K7)) :=
    primary_injOn_embBox
      (fun v => by have := hw.1 v; unfold boxWLo; positivity)
      (fun v => by unfold boxWLo boxWHi; linarith [hw.1 v])
  have htau_moment : ∀ k : ℕ,
      ∑ z ∈ boxW w, (kTau z : ℝ) ^ k ≤
        (boxWXtilde w : ℝ) * (2 * kBallConst * (Real.log (boxWXtilde w : ℝ) + 1)) ^ (2 ^ k) := by
    intro k
    have h1 : ∑ z ∈ boxW w, (kTau z : ℝ) ^ k =
        ∑ z ∈ boxW w, (kTau (primary z) : ℝ) ^ k :=
      Finset.sum_congr rfl fun z _ => by rw [kTau_primary]
    rw [h1, ← Finset.sum_image (f := fun a => (kTau a : ℝ) ^ k) hinj_p]
    have hsub_img : (boxW w).image primary ⊆ kPrimaryBall (boxWXtilde w) := by
      intro a ha
      rcases Finset.mem_image.1 ha with ⟨z, hz, rfl⟩
      have hz0 : z ≠ 0 := by
        intro h0
        obtain ⟨v0⟩ := (inferInstance : Nonempty (InfinitePlace K7))
        have hpos := boxW_pos hw.1 hz v0
        rw [h0] at hpos; simp at hpos
      refine mem_kPrimaryBall.2 ⟨isPrimary_primary hz0, ?_⟩
      rw [nrm_primary]
      exact (boxW_nrm_bounds hw.1 hz).2
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub_img (fun _ _ _ => by positivity)).trans
      (sum_kTau_pow_le k hXt1)
  have hpart1 :
      ∑ d ∈ (kPrimaryBall Q).filter (fun d => IsCoprime w d),
          ∑ z ∈ (boxW w).filter (fun z => d ∣ w - z), (kTau z : ℝ) ≤
        32 * (2 * kBallConst) ^ 4 * (CMGold.nrm w : ℝ) *
          (Real.log (CMGold.nrm w : ℝ) + 1) ^ 4 := by
    have hswap :
        ∑ d ∈ (kPrimaryBall Q).filter (fun d => IsCoprime w d),
            ∑ z ∈ (boxW w).filter (fun z => d ∣ w - z), (kTau z : ℝ) ≤
          ∑ z ∈ boxW w, (kTau z : ℝ) * (kTau (w - z) : ℝ) := by
      calc ∑ d ∈ (kPrimaryBall Q).filter (fun d => IsCoprime w d),
              ∑ z ∈ (boxW w).filter (fun z => d ∣ w - z), (kTau z : ℝ)
          ≤ ∑ d ∈ kPrimaryBall Q, ∑ z ∈ boxW w, if d ∣ w - z then (kTau z : ℝ) else 0 := by
            refine (Finset.sum_le_sum fun d _ => ?_).trans
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun _ _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity))
            rw [← Finset.sum_filter]
        _ = ∑ z ∈ boxW w,
              (kTau z : ℝ) * (((kPrimaryBall Q).filter (fun d => d ∣ w - z)).card : ℝ) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ z ∈ boxW w, (kTau z : ℝ) * (kTau (w - z) : ℝ) := by
            refine Finset.sum_le_sum fun z hz => ?_
            have hwz0 : w - z ≠ 0 := by
              intro h0
              obtain ⟨v0⟩ := (inferInstance : Nonempty (InfinitePlace K7))
              have hpos := boxW_sub_pos hw.1 hz v0
              rw [h0] at hpos; simp at hpos
            exact mul_le_mul_of_nonneg_left
              (by exact_mod_cast card_dvd_kPrimaryBall_le hwz0) (Nat.cast_nonneg _)
    have hsym : ∑ z ∈ boxW w, (kTau (w - z) : ℝ) ^ 2 = ∑ z ∈ boxW w, (kTau z : ℝ) ^ 2 := by
      refine Finset.sum_nbij (fun z => w - z) ?_ ?_ ?_ ?_
      · intro z hz; exact mem_boxW_sub_iff.2 hz
      · intro z1 _ z2 _ heq; linear_combination -heq
      · intro y hy
        rw [Finset.mem_coe] at hy
        exact ⟨w - y, Finset.mem_coe.2 (mem_boxW_sub_iff.2 hy), by ring⟩
      · intro _ _; rfl
    have hamgm :
        ∑ z ∈ boxW w, (kTau z : ℝ) * (kTau (w - z) : ℝ) ≤
          ∑ z ∈ boxW w, (kTau z : ℝ) ^ 2 := by
      have h1 : ∑ z ∈ boxW w, (kTau z : ℝ) * (kTau (w - z) : ℝ) ≤
          ∑ z ∈ boxW w, ((kTau z : ℝ) ^ 2 + (kTau (w - z) : ℝ) ^ 2) / 2 :=
        Finset.sum_le_sum fun z _ => by nlinarith [sq_nonneg ((kTau z : ℝ) - (kTau (w - z) : ℝ))]
      rw [← Finset.sum_div, Finset.sum_add_distrib, hsym] at h1
      linarith only [h1]
    have hm2 := htau_moment 2
    have hpow4 : (2 * kBallConst * (Real.log (boxWXtilde w : ℝ) + 1)) ^ 4 ≤
        16 * (2 * kBallConst) ^ 4 * (Real.log (CMGold.nrm w : ℝ) + 1) ^ 4 := by
      calc (2 * kBallConst * (Real.log (boxWXtilde w : ℝ) + 1)) ^ 4
          ≤ (2 * kBallConst * (2 * (Real.log (CMGold.nrm w : ℝ) + 1))) ^ 4 :=
            pow_le_pow_left₀ (by have := Real.log_natCast_nonneg (boxWXtilde w); positivity)
              (mul_le_mul_of_nonneg_left hlogXt_le (by positivity)) 4
        _ = 16 * (2 * kBallConst) ^ 4 * (Real.log (CMGold.nrm w : ℝ) + 1) ^ 4 := by ring
    calc ∑ d ∈ (kPrimaryBall Q).filter (fun d => IsCoprime w d),
            ∑ z ∈ (boxW w).filter (fun z => d ∣ w - z), (kTau z : ℝ)
        ≤ ∑ z ∈ boxW w, (kTau z : ℝ) ^ 2 := hswap.trans hamgm
      _ ≤ (boxWXtilde w : ℝ) *
            (2 * kBallConst * (Real.log (boxWXtilde w : ℝ) + 1)) ^ 4 := hm2
      _ ≤ (2 * (CMGold.nrm w : ℝ)) *
            (16 * (2 * kBallConst) ^ 4 * (Real.log (CMGold.nrm w : ℝ) + 1) ^ 4) :=
          mul_le_mul hXt_le hpow4 (by positivity) (by positivity)
      _ = 32 * (2 * kBallConst) ^ 4 * (CMGold.nrm w : ℝ) *
            (Real.log (CMGold.nrm w : ℝ) + 1) ^ 4 := by ring
  have hpart2 :
      ∑ d ∈ (kPrimaryBall Q).filter (fun d => IsCoprime w d),
          ((1 : ℝ) / (kPhi d : ℝ)) * ∑ z ∈ boxW w, (kTau z : ℝ) ≤
        8 * (2 * kBallConst) ^ 4 * (CMGold.nrm w : ℝ) *
          (Real.log (CMGold.nrm w : ℝ) + 1) ^ 2 * (Real.log (Q : ℝ) + 1) ^ 2 := by
    have hm1 : ∑ z ∈ boxW w, (kTau z : ℝ) ≤
        8 * (2 * kBallConst) ^ 2 * (CMGold.nrm w : ℝ) *
          (Real.log (CMGold.nrm w : ℝ) + 1) ^ 2 := by
      have h1 : ∑ z ∈ boxW w, (kTau z : ℝ) = ∑ z ∈ boxW w, (kTau z : ℝ) ^ 1 := by simp
      have h2 := htau_moment 1
      rw [← h1] at h2
      have hpow2 : (2 * kBallConst * (Real.log (boxWXtilde w : ℝ) + 1)) ^ 2 ≤
          4 * (2 * kBallConst) ^ 2 * (Real.log (CMGold.nrm w : ℝ) + 1) ^ 2 := by
        calc (2 * kBallConst * (Real.log (boxWXtilde w : ℝ) + 1)) ^ 2
            ≤ (2 * kBallConst * (2 * (Real.log (CMGold.nrm w : ℝ) + 1))) ^ 2 :=
              pow_le_pow_left₀ (by have := Real.log_natCast_nonneg (boxWXtilde w); positivity)
                (mul_le_mul_of_nonneg_left hlogXt_le (by positivity)) 2
          _ = 4 * (2 * kBallConst) ^ 2 * (Real.log (CMGold.nrm w : ℝ) + 1) ^ 2 := by ring
      calc ∑ z ∈ boxW w, (kTau z : ℝ)
          ≤ (boxWXtilde w : ℝ) *
              (2 * kBallConst * (Real.log (boxWXtilde w : ℝ) + 1)) ^ 2 := h2
        _ ≤ (2 * (CMGold.nrm w : ℝ)) *
              (4 * (2 * kBallConst) ^ 2 * (Real.log (CMGold.nrm w : ℝ) + 1) ^ 2) :=
            mul_le_mul hXt_le hpow2 (by positivity) (by positivity)
        _ = 8 * (2 * kBallConst) ^ 2 * (CMGold.nrm w : ℝ) *
              (Real.log (CMGold.nrm w : ℝ) + 1) ^ 2 := by ring
    calc ∑ d ∈ (kPrimaryBall Q).filter (fun d => IsCoprime w d),
            ((1 : ℝ) / (kPhi d : ℝ)) * ∑ z ∈ boxW w, (kTau z : ℝ)
        ≤ (∑ d ∈ kPrimaryBall Q, (1 : ℝ) / (kPhi d : ℝ)) * (∑ z ∈ boxW w, (kTau z : ℝ)) := by
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => by positivity)
      _ ≤ ((2 * kBallConst * (Real.log (Q : ℝ) + 1)) ^ 2) *
            (8 * (2 * kBallConst) ^ 2 * (CMGold.nrm w : ℝ) *
              (Real.log (CMGold.nrm w : ℝ) + 1) ^ 2) :=
          mul_le_mul (sum_inv_kPhi_le hQ) hm1
            (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity)
      _ = 8 * (2 * kBallConst) ^ 4 * (CMGold.nrm w : ℝ) *
            (Real.log (CMGold.nrm w : ℝ) + 1) ^ 2 * (Real.log (Q : ℝ) + 1) ^ 2 := by ring
  rw [Finset.sum_add_distrib]
  have hsum := (add_le_add hpart1 hpart2)
  have hnn2 : 0 ≤ (CMGold.nrm w : ℝ) * (Real.log (CMGold.nrm w : ℝ) + 1) ^ 2 *
      (Real.log (Q : ℝ) + 1) ^ 2 := by
    have := Real.log_natCast_nonneg (CMGold.nrm w); have := Real.log_natCast_nonneg Q; positivity
  calc ∑ d ∈ (kPrimaryBall Q).filter (fun d => IsCoprime w d),
          ∑ z ∈ (boxW w).filter (fun z => d ∣ w - z), (kTau z : ℝ) +
        ∑ d ∈ (kPrimaryBall Q).filter (fun d => IsCoprime w d),
          ((1 : ℝ) / (kPhi d : ℝ)) * ∑ z ∈ boxW w, (kTau z : ℝ)
      ≤ 32 * (2 * kBallConst) ^ 4 * (CMGold.nrm w : ℝ) *
          (Real.log (CMGold.nrm w : ℝ) + 1) ^ 4 +
        8 * (2 * kBallConst) ^ 4 * (CMGold.nrm w : ℝ) *
          (Real.log (CMGold.nrm w : ℝ) + 1) ^ 2 * (Real.log (Q : ℝ) + 1) ^ 2 := hsum
    _ ≤ C_tot * (CMGold.nrm w : ℝ) * (Real.log (CMGold.nrm w : ℝ) + 1) ^ 2 *
          ((Real.log (CMGold.nrm w : ℝ) + 1) ^ 2 + (Real.log (Q : ℝ) + 1) ^ 2) := by
        dsimp [C_tot]
        have hpos_term : 0 ≤ (2 * kBallConst) ^ 4 *
            ((CMGold.nrm w : ℝ) * (Real.log (CMGold.nrm w : ℝ) + 1) ^ 2 *
              (Real.log (Q : ℝ) + 1) ^ 2) :=
          mul_nonneg (by positivity) hnn2
        have hrhs : 32 * (2 * kBallConst) ^ 4 * (CMGold.nrm w : ℝ) *
              (Real.log (CMGold.nrm w : ℝ) + 1) ^ 2 *
              ((Real.log (CMGold.nrm w : ℝ) + 1) ^ 2 + (Real.log (Q : ℝ) + 1) ^ 2) =
            32 * (2 * kBallConst) ^ 4 * (CMGold.nrm w : ℝ) *
              (Real.log (CMGold.nrm w : ℝ) + 1) ^ 4 +
            32 * ((2 * kBallConst) ^ 4 *
              ((CMGold.nrm w : ℝ) * (Real.log (CMGold.nrm w : ℝ) + 1) ^ 2 *
                (Real.log (Q : ℝ) + 1) ^ 2)) := by ring
        have hlhs2 : 8 * (2 * kBallConst) ^ 4 * (CMGold.nrm w : ℝ) *
              (Real.log (CMGold.nrm w : ℝ) + 1) ^ 2 * (Real.log (Q : ℝ) + 1) ^ 2 =
            8 * ((2 * kBallConst) ^ 4 *
              ((CMGold.nrm w : ℝ) * (Real.log (CMGold.nrm w : ℝ) + 1) ^ 2 *
                (Real.log (Q : ℝ) + 1) ^ 2)) := by ring
        rw [hrhs, hlhs2]
        linarith only [hpos_term]


end Shanks7
end
