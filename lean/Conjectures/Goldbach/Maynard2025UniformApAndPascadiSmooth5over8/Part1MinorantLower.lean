import Mathlib
import Conjectures.Goldbach.Maynard2025UniformApAndPascadiSmooth5over8.Part1MinorantLoss

/-!
`Part1MinorantLower`: Complete `q`-free main-term lower bound on the Harman minorant:
`∑ n ∈ Finset.Icc 1 (hNmax x), harmanMinorant x δ n ≥ (12 / 100) * x / Real.log x`.
-/

namespace MaynardPascadi.Part1MinorantLower

open Finset Filter Set Real Complex
open scoped BigOperators Classical
open MaynardPascadi
open MaynardPascadi.Smooth
open MaynardPascadi.Part1Fund
open MaynardPascadi.Part1Type1
open MaynardPascadi.Part1Type2S1Core
open MaynardPascadi.Part1Harman
open MaynardPascadi.Part1ModClean
open MaynardPascadi.Part1MinorantChar
open MaynardPascadi.Part1MinorantAp
open MaynardPascadi.Part1MinorantDef
open MaynardPascadi.Part1MinorantMain
open MaynardPascadi.Part1MinorantLoss

noncomputable section

/-! ### 2. Full `q`-free main-term lower bound (`≥ (12 / 100) * x / Real.log x`) -/

set_option maxHeartbeats 400000 in
/-- Complete `q`-free main-term lower bound on the Harman minorant:
`∑ n ∈ Finset.Icc 1 (hNmax x), harmanMinorant x δ n ≥ (12 / 100) * x / Real.log x`! -/
theorem harmanMinorant_main_lower (δ : ℝ) (hδ0 : 0 < δ) (hδ : δ ≤ 1e-8) :
    ∃ x₀ : ℝ, 10000 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
      (12 / 100 : ℝ) * x / Real.log x ≤ ∑ n ∈ Finset.Icc 1 (hNmax x), harmanMinorant x δ n := by
  obtain ⟨X_ok, hX_ok, hOK⟩ := eventually_harmanParamsOk δ hδ0 hδ
  obtain ⟨X_d2, hX_d2, hD2⟩ := drop2_sum_le
  obtain ⟨X_d4, hX_d4, hD4⟩ := drop4_sum_le
  obtain ⟨X_gl, hX_gl, hGL⟩ := gap_leaves_selberg_sum_le
  obtain ⟨X_s1g, hX_s1g, hS1G⟩ := step1_gap1B_selberg_sum_le
  obtain ⟨C_pi, hC_pi, hPI⟩ := grh_pi_Icc_bounds
  obtain ⟨C_M0, hC_M0, hMert⟩ := grh_mertens_upto_le
  have hpi_err := eventually_const_log_rpow_le_rpow (1000 * C_pi) 3 ((1 : ℝ) / 4) (by norm_num)
  have hll_big : ∀ᶠ x : ℝ in Filter.atTop, 2 * C_M0 + 100 ≤ Real.log (Real.log x) := by
    filter_upwards [Filter.eventually_ge_atTop (Real.exp (Real.exp (2 * C_M0 + 100)))] with x hx
    have h1 : Real.exp (2 * C_M0 + 100) ≤ Real.log x :=
      (Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos _) hx)).mpr hx
    exact (Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos _) h1)).mpr h1
  have hall : ∀ᶠ x : ℝ in Filter.atTop,
      X_ok ≤ x ∧ X_d2 ≤ x ∧ X_d4 ≤ x ∧ X_gl ≤ x ∧ X_s1g ≤ x ∧
      (1000 * C_pi) * (Real.log x) ^ (3 : ℝ) ≤ x ^ ((1 : ℝ) / 4) ∧
      2 * C_M0 + 100 ≤ Real.log (Real.log x) :=
    (Filter.eventually_ge_atTop X_ok).and ((Filter.eventually_ge_atTop X_d2).and
      ((Filter.eventually_ge_atTop X_d4).and ((Filter.eventually_ge_atTop X_gl).and
        ((Filter.eventually_ge_atTop X_s1g).and (hpi_err.and hll_big)))))
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp hall
  refine ⟨max X₀ 10000, le_max_right _ _, fun x hx => ?_⟩
  obtain ⟨hx_ok, hx_d2, hx_d4, hx_gl, hx_s1g, hx_pi, hllx⟩ := hX₀ x (le_trans (le_max_left _ _) hx)
  have hp := hOK x hx_ok
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hp.hx_exp
  have hx1 : 1 ≤ x := by linarith only [Real.add_one_le_exp (100000 : ℝ), hp.hx_exp]
  have hlogx : 100000 ≤ Real.log x := (Real.le_log_iff_exp_le hxpos).mpr hp.hx_exp
  have hx4 : 4 ≤ x := by linarith only [Real.add_one_le_exp (100000 : ℝ), hp.hx_exp]
  have hZ0_2 : 2 ≤ hZ0 x := by have := hp.hZ0_ge; omega
  -- 1. Lower bound on `π(I_n) ≥ (97 / 100) * x / Real.log x`:
  have hpi_lo : (97 / 100 : ℝ) * x / Real.log x ≤
      ∑ n ∈ Finset.Icc (hNlo x + 1) (hNhi x), if n.Prime then (1 : ℝ) else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hL2 : 2 ≤ hNlo x := by
      have := hp.hZ0_ge; have := hp.hZ0_lt_Ya; have := hp.hYa_lt_Ylo; have := hp.hYlo_lt_sqrt
      have := hp.hsqrt_lt_Yhi; have := hp.hYhi_lt_Yb; have := hp.hYb_lt_Nlo; omega
    have hpi := (hPI (hNlo x) (hNhi x) hL2 hp.hNlo_lt_Nhi.le).1
    refine le_trans ?_ hpi
    have hU_le : (hNhi x : ℝ) ≤ x := Nat.floor_le hxpos.le
    have hU_gt : x - 1 < (hNhi x : ℝ) := by unfold hNhi; linarith only [Nat.lt_floor_add_one x]
    have hL_le : (hNlo x : ℝ) ≤ x / (Real.log x) ^ 2 := Nat.floor_le (by positivity)
    have hdiff_ge : (98 / 100 : ℝ) * x ≤ (hNhi x : ℝ) - (hNlo x : ℝ) := by
      have h1 : x / (Real.log x) ^ 2 ≤ (1 / 100 : ℝ) * x := by
        rw [div_le_iff₀ (by positivity)]
        have h100 : (100 : ℝ) ≤ (Real.log x) ^ 2 := by nlinarith only [hlogx]
        nlinarith only [h100, hxpos]
      have h2 : (1 : ℝ) ≤ (1 / 100 : ℝ) * x := by linarith only [Real.add_one_le_exp (100000 : ℝ), hp.hx_exp]
      linarith only [hU_gt, hL_le, h1, h2]
    have hNhi_ge2 : 2 ≤ hNhi x := by have := hp.hNlo_lt_Nhi; omega
    have hNhi_pos : (0 : ℝ) < (hNhi x : ℝ) := by exact_mod_cast (show 0 < hNhi x by omega)
    have hlogU_le : Real.log (hNhi x : ℝ) ≤ Real.log x := Real.log_le_log hNhi_pos hU_le
    have hlogU_pos : 0 < Real.log (hNhi x : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < hNhi x by omega))
    have hmain_ge : (98 / 100 : ℝ) * x / Real.log x ≤ ((hNhi x : ℝ) - (hNlo x : ℝ)) / Real.log (hNhi x : ℝ) := by
      calc (98 / 100 : ℝ) * x / Real.log x ≤ ((hNhi x : ℝ) - (hNlo x : ℝ)) / Real.log x :=
            div_le_div_of_nonneg_right hdiff_ge (by linarith)
        _ ≤ ((hNhi x : ℝ) - (hNlo x : ℝ)) / Real.log (hNhi x : ℝ) :=
            div_le_div_of_nonneg_left (by linarith only [hdiff_ge, hxpos]) hlogU_pos hlogU_le
    have herr_le : C_pi * Real.sqrt (hNhi x : ℝ) * (Real.log (2 * (hNhi x : ℝ))) ^ 2 ≤ (1 / 100 : ℝ) * x / Real.log x := by
      rw [le_div_iff₀ (by linarith)]
      have hsqU : Real.sqrt (hNhi x : ℝ) ≤ x ^ ((1 : ℝ) / 2) := by
        rw [← Real.sqrt_eq_rpow]; exact Real.sqrt_le_sqrt hU_le
      have hlog2U : Real.log (2 * (hNhi x : ℝ)) ≤ 2 * Real.log x := by
        have h1 : 2 * (hNhi x : ℝ) ≤ x ^ 2 := by nlinarith only [hU_le, hx1, (by linarith only [Real.add_one_le_exp (100000 : ℝ), hp.hx_exp] : (2 : ℝ) ≤ x)]
        calc Real.log (2 * (hNhi x : ℝ)) ≤ Real.log (x ^ 2) := Real.log_le_log (by linarith only [hNhi_pos]) h1
          _ = 2 * Real.log x := by rw [Real.log_pow]; push_cast; ring
      have h1 : C_pi * Real.sqrt (hNhi x : ℝ) * (Real.log (2 * (hNhi x : ℝ))) ^ 2 * Real.log x ≤
          4 * C_pi * x ^ ((1 : ℝ) / 2) * (Real.log x) ^ (3 : ℝ) := by
        have hsq := pow_le_pow_left₀ (Real.log_nonneg (by
          have h1 : (1 : ℝ) ≤ (hNhi x : ℝ) := by exact_mod_cast (show 1 ≤ hNhi x by omega)
          linarith only [h1])) hlog2U 2
        have hpow3 : (Real.log x) ^ 2 * Real.log x = (Real.log x) ^ (3 : ℝ) := by
          rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
        calc _ ≤ C_pi * x ^ ((1 : ℝ) / 2) * (2 * Real.log x) ^ 2 * Real.log x :=
              mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hsqU hC_pi.le) hsq (sq_nonneg _) (by positivity)) (by linarith)
          _ = 4 * C_pi * x ^ ((1 : ℝ) / 2) * ((Real.log x) ^ 2 * Real.log x) := by ring
          _ = 4 * C_pi * x ^ ((1 : ℝ) / 2) * (Real.log x) ^ (3 : ℝ) := by rw [hpow3]
      refine h1.trans ?_
      have h2 : 4 * C_pi * (Real.log x) ^ (3 : ℝ) ≤ (1 / 100 : ℝ) * x ^ ((1 : ℝ) / 4) := by linarith only [hx_pi, (by positivity : 0 ≤ C_pi * (Real.log x) ^ (3 : ℝ))]
      calc 4 * C_pi * x ^ ((1 : ℝ) / 2) * (Real.log x) ^ (3 : ℝ)
          = (4 * C_pi * (Real.log x) ^ (3 : ℝ)) * x ^ ((1 : ℝ) / 2) := by ring
        _ ≤ ((1 / 100 : ℝ) * x ^ ((1 : ℝ) / 4)) * x ^ ((1 : ℝ) / 2) := mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = (1 / 100 : ℝ) * x ^ ((3 : ℝ) / 4) := by rw [mul_assoc (1 / 100 : ℝ), ← Real.rpow_add hxpos]; norm_num
        _ ≤ (1 / 100 : ℝ) * x := mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)).trans_eq (Real.rpow_one x)) (by norm_num)
    have hsp : (98 / 100 : ℝ) * x / Real.log x - (1 / 100 : ℝ) * x / Real.log x = (97 / 100 : ℝ) * x / Real.log x := by ring
    linarith only [hmain_ge, herr_le, hsp]
  -- 2. Exact Buchstab + Harman tree decomposition of `π(I_n)`!
  set L_drop := (hLeaves x δ).filter (fun S => hYb x δ < subsetProd S ∨
    (subsetProd S ≤ hYa x δ ∧ ∃ h : S.Nonempty, hYb x δ < subsetProd S * S.min' h))
  set L_gapEv := (hLeaves x δ).filter (fun S => Even S.card ∧ hYlo x δ < subsetProd S ∧ subsetProd S ≤ hYhi x δ)
  set L_gapOd := leavesGapOdd x δ
  set L_loEv := (hLeaves x δ).filter (fun S => Even S.card ∧ hYa x δ < subsetProd S ∧ subsetProd S ≤ hYlo x δ)
  set L_loOd := (hLeaves x δ).filter (fun S => Odd S.card ∧ hYa x δ < subsetProd S ∧ subsetProd S ≤ hYlo x δ)
  set L_hiEv := (hLeaves x δ).filter (fun S => Even S.card ∧ hYhi x δ < subsetProd S ∧ subsetProd S ≤ hYb x δ)
  set L_hiOd := (hLeaves x δ).filter (fun S => Odd S.card ∧ hYhi x δ < subsetProd S ∧ subsetProd S ≤ hYb x δ)
  let leafVal : ℕ → Finset ℕ → ℝ := fun n S =>
    if h : S.Nonempty then if subsetProd S ∣ n then roughInd (S.min' h - 1) (n / subsetProd S) else 0 else 0
  have hpi_decomp : (∑ n ∈ Finset.Icc (hNlo x + 1) (hNhi x), if n.Prime then (1 : ℝ) else 0) =
      (∑ n ∈ Finset.Icc (hNlo x + 1) (hNhi x),
        ∑ S ∈ hUnf x δ, (-1 : ℝ) ^ S.card * (if subsetProd S ∣ n then roughInd (hZ0 x) (n / subsetProd S) else 0)) -
      (∑ n ∈ Finset.Icc (hNlo x + 1) (hNhi x),
        ∑ p ∈ (Finset.Icc (hYa x δ + 1) (hYlo x δ)).filter Nat.Prime, if p ∣ n then roughInd (p - 1) (n / p) else 0) -
      (∑ n ∈ Finset.Icc (hNlo x + 1) (hNhi x),
        ∑ p ∈ pStep1Gap x δ, if p ∣ n then roughInd (p - 1) (n / p) else 0) +
      (∑ n ∈ Finset.Icc (hNlo x + 1) (hNhi x), ∑ S ∈ L_drop, leafVal n S) +
      (∑ n ∈ Finset.Icc (hNlo x + 1) (hNhi x), ∑ S ∈ L_gapEv, leafVal n S) -
      (∑ n ∈ Finset.Icc (hNlo x + 1) (hNhi x), ∑ S ∈ L_gapOd, leafVal n S) +
      (∑ n ∈ Finset.Icc (hNlo x + 1) (hNhi x), ∑ S ∈ L_loEv, leafVal n S) -
      (∑ n ∈ Finset.Icc (hNlo x + 1) (hNhi x), ∑ S ∈ L_loOd, leafVal n S) +
      (∑ n ∈ Finset.Icc (hNlo x + 1) (hNhi x), ∑ S ∈ L_hiEv, leafVal n S) -
      (∑ n ∈ Finset.Icc (hNlo x + 1) (hNhi x), ∑ S ∈ L_hiOd, leafVal n S) := by
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    obtain ⟨hnlo, hnhi⟩ := Finset.mem_Icc.mp hn
    have hsqrt_lt_n : ⌊Real.sqrt x⌋₊ < n := by
      have := hp.hsqrt_lt_Yhi; have := hp.hYhi_lt_Yb; have := hp.hYb_lt_Nlo; omega
    rw [← roughInd_sqrt_eq_prime hx4 (Finset.mem_Icc.mpr ⟨by omega, hnhi⟩)]
    have hstep1 := buchstab_step (show hYa x δ ≤ ⌊Real.sqrt x⌋₊ by have := hp.hYa_lt_Ylo; have := hp.hYlo_lt_sqrt; omega) (by omega : 1 ≤ n)
    have htree := harman_tree_identity (Y_b := hYb x δ) (show hZ0 x ≤ hYa x δ by have := hp.hZ0_lt_Ya; omega) (by omega : 1 ≤ n)
    dsimp only at htree
    have hsplit_s1 : (Finset.Icc (hYa x δ + 1) ⌊Real.sqrt x⌋₊).filter Nat.Prime =
        (Finset.Icc (hYa x δ + 1) (hYlo x δ)).filter Nat.Prime ∪ pStep1Gap x δ := by
      ext p; simp only [pStep1Gap, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
      have := hp.hYa_lt_Ylo; have := hp.hYlo_lt_sqrt
      by_cases hpr : p.Prime <;> simp [hpr]; omega
    have hdisj_s1 : Disjoint ((Finset.Icc (hYa x δ + 1) (hYlo x δ)).filter Nat.Prime) (pStep1Gap x δ) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h2).1).1; omega
    rw [hstep1, hsplit_s1, Finset.sum_union hdisj_s1, htree]
    have hleaves_split : (∑ S ∈ hLeaves x δ, (-1 : ℝ) ^ S.card * leafVal n S) =
        (∑ S ∈ L_drop, leafVal n S) + (∑ S ∈ L_gapEv, leafVal n S) - (∑ S ∈ L_gapOd, leafVal n S) +
        (∑ S ∈ L_loEv, leafVal n S) - (∑ S ∈ L_loOd, leafVal n S) +
        (∑ S ∈ L_hiEv, leafVal n S) - (∑ S ∈ L_hiOd, leafVal n S) := by
      have hdisj7 : ∀ S ∈ hLeaves x δ, (-1 : ℝ) ^ S.card * leafVal n S =
          (if S ∈ L_drop then leafVal n S else 0) + (if S ∈ L_gapEv then leafVal n S else 0) -
          (if S ∈ L_gapOd then leafVal n S else 0) + (if S ∈ L_loEv then leafVal n S else 0) -
          (if S ∈ L_loOd then leafVal n S else 0) + (if S ∈ L_hiEv then leafVal n S else 0) -
          (if S ∈ L_hiOd then leafVal n S else 0) := fun S hS => by
        have hLeaf : IsLeaf (hYa x δ) (hYb x δ) S := (Finset.mem_filter.mp hS).2
        have hne : S.Nonempty := hLeaf.1
        have hnot_unf_iff : hYa x δ < subsetProd S ∨ (Even S.card ∧ hYb x δ < subsetProd S * S.min' hne) := by
          by_contra h; push Not at h
          exact hLeaf.2.2 ((isUnfolded_nonempty_iff hne).mpr
            ⟨hLeaf.2.1, h.1, by by_cases ho : Odd S.card; exact Or.inl ho; exact Or.inr (h.2 (Nat.not_odd_iff_even.mp ho))⟩)
        have h1 := hp.hYa_lt_Ylo; have h2 := hp.hYlo_lt_sqrt; have h3 := hp.hsqrt_lt_Yhi; have h4 := hp.hYhi_lt_Yb
        by_cases hD : hYb x δ < subsetProd S ∨ (subsetProd S ≤ hYa x δ ∧ ∃ h : S.Nonempty, hYb x δ < subsetProd S * S.min' h)
        · have hDr' : hYb x δ < subsetProd S ∨ (subsetProd S ≤ hYa x δ ∧ hYb x δ < subsetProd S * S.min' hne) := by
            rcases hD with h' | ⟨h', _, h''⟩; exact Or.inl h'; exact Or.inr ⟨h', h''⟩
          have hev := leaf_drop_even_and_card (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1) hLeaf hDr'
          have hmD : S ∈ L_drop := Finset.mem_filter.mpr ⟨hS, hD⟩
          have hnot1 : S ∉ L_gapEv := fun h => by have := (Finset.mem_filter.mp h).2; omega
          have hnot2 : S ∉ L_gapOd := fun h => by have := (Finset.mem_filter.mp h).2; omega
          have hnot3 : S ∉ L_loEv := fun h => by have := (Finset.mem_filter.mp h).2; omega
          have hnot4 : S ∉ L_loOd := fun h => by have := (Finset.mem_filter.mp h).2; omega
          have hnot5 : S ∉ L_hiEv := fun h => by have := (Finset.mem_filter.mp h).2; omega
          have hnot6 : S ∉ L_hiOd := fun h => by have := (Finset.mem_filter.mp h).2; omega
          rw [hev.neg_one_pow, one_mul]; simp [hmD, hnot1, hnot2, hnot3, hnot4, hnot5, hnot6]
        · have hnotD : S ∉ L_drop := fun h => hD (Finset.mem_filter.mp h).2
          have hgt_Ya : hYa x δ < subsetProd S := by
            rcases hnot_unf_iff with hgt | ⟨_, hmul⟩; exact hgt; by_contra hle; exact hD (Or.inr ⟨by omega, hne, hmul⟩)
          have hle_Yb : subsetProd S ≤ hYb x δ := by by_contra hgt; exact hD (Or.inl (by omega))
          by_cases hlo : subsetProd S ≤ hYlo x δ
          · by_cases hev : Even S.card
            · have hnotO : ¬ Odd S.card := Nat.not_odd_iff_even.mpr hev
              have hm : S ∈ L_loEv := Finset.mem_filter.mpr ⟨hS, hev, hgt_Ya, hlo⟩
              have h1' : S ∉ L_gapEv := fun h => by have := (Finset.mem_filter.mp h).2; omega
              have h2' : S ∉ L_gapOd := fun h => by have := (Finset.mem_filter.mp h).2; omega
              have h3' : S ∉ L_loOd := fun h => hnotO (Finset.mem_filter.mp h).2.1
              have h4' : S ∉ L_hiEv := fun h => by have := (Finset.mem_filter.mp h).2; omega
              have h5' : S ∉ L_hiOd := fun h => by have := (Finset.mem_filter.mp h).2; omega
              rw [hev.neg_one_pow, one_mul]; simp [hnotD, hm, h1', h2', h3', h4', h5']
            · have hod : Odd S.card := Nat.not_even_iff_odd.mp hev
              have hm : S ∈ L_loOd := Finset.mem_filter.mpr ⟨hS, hod, hgt_Ya, hlo⟩
              have h1' : S ∉ L_gapEv := fun h => by have := (Finset.mem_filter.mp h).2; omega
              have h2' : S ∉ L_gapOd := fun h => by have := (Finset.mem_filter.mp h).2; omega
              have h3' : S ∉ L_loEv := fun h => hev (Finset.mem_filter.mp h).2.1
              have h4' : S ∉ L_hiEv := fun h => by have := (Finset.mem_filter.mp h).2; omega
              have h5' : S ∉ L_hiOd := fun h => by have := (Finset.mem_filter.mp h).2; omega
              rw [hod.neg_one_pow, neg_one_mul]; simp [hnotD, hm, h1', h2', h3', h4', h5']
          · by_cases hhi : subsetProd S ≤ hYhi x δ
            · by_cases hev : Even S.card
              · have hnotO : ¬ Odd S.card := Nat.not_odd_iff_even.mpr hev
                have hm : S ∈ L_gapEv := Finset.mem_filter.mpr ⟨hS, hev, by omega, hhi⟩
                have h1' : S ∉ L_gapOd := fun h => hnotO (Finset.mem_filter.mp h).2.1
                have h2' : S ∉ L_loEv := fun h => by have := (Finset.mem_filter.mp h).2; omega
                have h3' : S ∉ L_loOd := fun h => by have := (Finset.mem_filter.mp h).2; omega
                have h4' : S ∉ L_hiEv := fun h => by have := (Finset.mem_filter.mp h).2; omega
                have h5' : S ∉ L_hiOd := fun h => by have := (Finset.mem_filter.mp h).2; omega
                rw [hev.neg_one_pow, one_mul]; simp [hnotD, hm, h1', h2', h3', h4', h5']
              · have hod : Odd S.card := Nat.not_even_iff_odd.mp hev
                have hm : S ∈ L_gapOd := Finset.mem_filter.mpr ⟨hS, hod, by omega, hhi⟩
                have h1' : S ∉ L_gapEv := fun h => hev (Finset.mem_filter.mp h).2.1
                have h2' : S ∉ L_loEv := fun h => by have := (Finset.mem_filter.mp h).2; omega
                have h3' : S ∉ L_loOd := fun h => by have := (Finset.mem_filter.mp h).2; omega
                have h4' : S ∉ L_hiEv := fun h => by have := (Finset.mem_filter.mp h).2; omega
                have h5' : S ∉ L_hiOd := fun h => by have := (Finset.mem_filter.mp h).2; omega
                rw [hod.neg_one_pow, neg_one_mul]; simp [hnotD, hm, h1', h2', h3', h4', h5']
            · by_cases hev : Even S.card
              · have hnotO : ¬ Odd S.card := Nat.not_odd_iff_even.mpr hev
                have hm : S ∈ L_hiEv := Finset.mem_filter.mpr ⟨hS, hev, by omega, hle_Yb⟩
                have h1' : S ∉ L_gapEv := fun h => by have := (Finset.mem_filter.mp h).2; omega
                have h2' : S ∉ L_gapOd := fun h => by have := (Finset.mem_filter.mp h).2; omega
                have h3' : S ∉ L_loEv := fun h => by have := (Finset.mem_filter.mp h).2; omega
                have h4' : S ∉ L_loOd := fun h => by have := (Finset.mem_filter.mp h).2; omega
                have h5' : S ∉ L_hiOd := fun h => hnotO (Finset.mem_filter.mp h).2.1
                rw [hev.neg_one_pow, one_mul]; simp [hnotD, hm, h1', h2', h3', h4', h5']
              · have hod : Odd S.card := Nat.not_even_iff_odd.mp hev
                have hm : S ∈ L_hiOd := Finset.mem_filter.mpr ⟨hS, hod, by omega, hle_Yb⟩
                have h1' : S ∉ L_gapEv := fun h => by have := (Finset.mem_filter.mp h).2; omega
                have h2' : S ∉ L_gapOd := fun h => by have := (Finset.mem_filter.mp h).2; omega
                have h3' : S ∉ L_loEv := fun h => by have := (Finset.mem_filter.mp h).2; omega
                have h4' : S ∉ L_loOd := fun h => by have := (Finset.mem_filter.mp h).2; omega
                have h5' : S ∉ L_hiEv := fun h => hev (Finset.mem_filter.mp h).2.1
                rw [hod.neg_one_pow, neg_one_mul]; simp [hnotD, hm, h1', h2', h3', h4', h5']
      rw [Finset.sum_congr rfl hdisj7]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_filter]
      have hf : ∀ (A : Finset (Finset ℕ)), A ⊆ hLeaves x δ → (hLeaves x δ).filter (· ∈ A) = A := fun A hA => by
        ext S; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hA h, h⟩⟩
      rw [hf L_drop (Finset.filter_subset _ _), hf L_gapEv (Finset.filter_subset _ _),
        hf L_gapOd (Finset.filter_subset _ _), hf L_loEv (Finset.filter_subset _ _),
        hf L_loOd (Finset.filter_subset _ _), hf L_hiEv (Finset.filter_subset _ _),
        hf L_hiOd (Finset.filter_subset _ _)]
    change ((∑ S ∈ hUnf x δ, (-1 : ℝ) ^ S.card * (if subsetProd S ∣ n then roughInd (hZ0 x) (n / subsetProd S) else 0)) +
      (∑ S ∈ hLeaves x δ, (-1 : ℝ) ^ S.card * leafVal n S)) - _ = _
    rw [hleaves_split]; ring
  -- 3. Bound ALL 9 loss terms!
  -- Loss 1: Brun truncation loss (`≤ 0.001 x / log x`)
  have hLoss1 := sum_wUnf_loss_le hC_M0 hMert hp hllx
  -- Loss 2: Step-1 Type II boundary loss (`≤ 0.001 x / log x`)
  have hLoss2 := sum_wStep1T2_loss_le hp
  -- Loss 3: Step-1 Gap 1B (`≤ 3 * 0.005 = 0.015 x / log x`)
  have hLoss3 : (∑ n ∈ Finset.Icc 1 (hNmax x), wGapSmooth x δ (pStep1Gap x δ) n) -
      (∑ n ∈ Finset.Icc (hNlo x + 1) (hNhi x), ∑ p ∈ pStep1Gap x δ, if p ∣ n then roughInd (p - 1) (n / p) else 0) ≤
      (15 / 1000 : ℝ) * x / Real.log x := by
    have hnn : 0 ≤ ∑ n ∈ Finset.Icc (hNlo x + 1) (hNhi x), ∑ p ∈ pStep1Gap x δ, if p ∣ n then roughInd (p - 1) (n / p) else 0 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs; exact roughInd_nonneg _ _; exact le_rfl
    have hsub : pStep1Gap x δ ⊆ Finset.Icc (hYlo x δ + 1) (hYhi x δ) := fun p hp_m => by
      have hI := Finset.mem_Icc.mp (Finset.mem_filter.mp hp_m).1
      exact Finset.mem_Icc.mpr ⟨hI.1, hI.2.trans hp.hsqrt_lt_Yhi.le⟩
    have h1 := sum_wGapSmooth_le hp hsub
    have h2 := hS1G x δ hx_s1g hδ0 hδ
    change (∑ p ∈ pStep1Gap x δ, ∑ m ∈ Finset.Icc 1 (3 * (hNhi x / p) + 3), selbergWeight (hRsel x) m) ≤
      (5 / 1000 : ℝ) * x / Real.log x at h2
    have hsp : 3 * ((5 / 1000 : ℝ) * x / Real.log x) = (15 / 1000 : ℝ) * x / Real.log x := by ring
    linarith only [hnn, h1, h2, hsp]
  -- Loss 4: Drop2 + Drop4 (`≤ 0.785 + 0.005 = 0.790 x / log x`)
  have hLoss4 : (∑ n ∈ Finset.Icc (hNlo x + 1) (hNhi x), ∑ S ∈ L_drop, leafVal n S) ≤
      (790 / 1000 : ℝ) * x / Real.log x := by
    set Drop2 := (hLeaves x δ).filter (fun S => S.card = 2 ∧ (hYb x δ < subsetProd S ∨
      (subsetProd S ≤ hYa x δ ∧ ∃ h : S.Nonempty, hYb x δ < subsetProd S * S.min' h)))
    set Drop4 := (hLeaves x δ).filter (fun S => S.card = 4 ∧ hYb x δ < subsetProd S)
    have hsub_drop : L_drop ⊆ Drop2 ∪ Drop4 := by
      intro S hS
      obtain ⟨hSL, hDr⟩ := Finset.mem_filter.mp hS
      obtain ⟨hSP, hLeaf⟩ := Finset.mem_filter.mp hSL
      have hDr' : hYb x δ < subsetProd S ∨ (subsetProd S ≤ hYa x δ ∧ hYb x δ < subsetProd S * S.min' hLeaf.1) := by
        rcases hDr with h1 | ⟨h1, _, h2⟩; exact Or.inl h1; exact Or.inr ⟨h1, h2⟩
      have h24 := leaf_drop_card_2_or_4 ((Real.exp_le_exp.mpr (by norm_num)).trans hp.hx_exp) hδ0 hδ
        (Finset.mem_powerset.mp hSP) hLeaf hDr'
      rcases h24 with hc2 | ⟨hc4, hgt⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hSL, hc2, hDr⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hSL, hc4, hgt⟩)
    have hdisj24 : Disjoint Drop2 Drop4 := by
      rw [Finset.disjoint_left]; intro S h1 h2
      have := (Finset.mem_filter.mp h1).2.1; have := (Finset.mem_filter.mp h2).2.1; omega
    have hsub_n : Finset.Icc (hNlo x + 1) (hNhi x) ⊆ Finset.Icc (⌊Real.sqrt x⌋₊ + 1) (hNhi x) := fun n hn => by
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn
      have := hp.hsqrt_lt_Yhi; have := hp.hYhi_lt_Yb; have := hp.hYb_lt_Nlo
      exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
    have hnn_lv : ∀ n S, 0 ≤ leafVal n S := fun n S => by dsimp only [leafVal]; split_ifs; exact roughInd_nonneg _ _; exact le_rfl; exact le_rfl
    have h1 : (∑ n ∈ Finset.Icc (hNlo x + 1) (hNhi x), ∑ S ∈ L_drop, leafVal n S) ≤
        (∑ n ∈ Finset.Icc (⌊Real.sqrt x⌋₊ + 1) (hNhi x), ∑ S ∈ Drop2, leafVal n S) +
        (∑ n ∈ Finset.Icc (⌊Real.sqrt x⌋₊ + 1) (hNhi x), ∑ S ∈ Drop4, leafVal n S) := by
      rw [← Finset.sum_add_distrib]
      calc _ ≤ ∑ n ∈ Finset.Icc (hNlo x + 1) (hNhi x), (∑ S ∈ Drop2, leafVal n S + ∑ S ∈ Drop4, leafVal n S) := by
            refine Finset.sum_le_sum fun n _ => ?_
            rw [← Finset.sum_union hdisj24]
            exact Finset.sum_le_sum_of_subset_of_nonneg hsub_drop fun S _ _ => hnn_lv n S
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub_n fun n _ _ => by
            exact add_nonneg (Finset.sum_nonneg fun S _ => hnn_lv n S) (Finset.sum_nonneg fun S _ => hnn_lv n S)
    have h2 := hD2 x δ hx_d2 hδ0 hδ (hZ0 x) hZ0_2 hp.hZ0_le
    have h4 := hD4 x δ hx_d4 hδ0 hδ (hZ0 x) hZ0_2 hp.hZ0_le
    change (∑ n ∈ Finset.Icc (⌊Real.sqrt x⌋₊ + 1) (hNhi x), ∑ S ∈ Drop2, leafVal n S) ≤
      (785 / 1000 : ℝ) * x / Real.log x at h2
    change (∑ n ∈ Finset.Icc (⌊Real.sqrt x⌋₊ + 1) (hNhi x), ∑ S ∈ Drop4, leafVal n S) ≤
      (5 / 1000 : ℝ) * x / Real.log x at h4
    have hsp : (785 / 1000 : ℝ) * x / Real.log x + (5 / 1000 : ℝ) * x / Real.log x =
      (790 / 1000 : ℝ) * x / Real.log x := by ring
    linarith only [h1, h2, h4, hsp]
  -- Loss 5: `GapEven + wGapSmooth (pGapOdd) - GapOdd ≤ 3 * GapLeaves ≤ 0.030 x / log x`!
  have hLoss5 : (∑ n ∈ Finset.Icc (hNlo x + 1) (hNhi x), ∑ S ∈ L_gapEv, leafVal n S) +
      (∑ n ∈ Finset.Icc 1 (hNmax x), wGapSmooth x δ (pGapOdd x δ) n) -
      (∑ n ∈ Finset.Icc (hNlo x + 1) (hNhi x), ∑ S ∈ L_gapOd, leafVal n S) ≤
      (30 / 1000 : ℝ) * x / Real.log x := by
    have hnn_od : 0 ≤ ∑ n ∈ Finset.Icc (hNlo x + 1) (hNhi x), ∑ S ∈ L_gapOd, leafVal n S :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by dsimp only [leafVal]; split_ifs; exact roughInd_nonneg _ _; exact le_rfl; exact le_rfl
    have hsub_pgo : pGapOdd x δ ⊆ Finset.Icc (hYlo x δ + 1) (hYhi x δ) := fun d hd => by
      obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hd
      have := (Finset.mem_filter.mp hS).2.2; exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩
    have hOd_le : (∑ n ∈ Finset.Icc 1 (hNmax x), wGapSmooth x δ (pGapOdd x δ) n) ≤
        3 * ∑ S ∈ L_gapOd, ∑ m ∈ Finset.Icc 1 (3 * (hNhi x / subsetProd S) + 3), selbergWeight (hRsel x) m := by
      refine (sum_wGapSmooth_le hp hsub_pgo).trans_eq ?_
      congr 1; unfold pGapOdd
      exact Finset.sum_image (by exact (subsetProd_injOn_hPa x δ).mono (fun S hS => (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).1))
    have hEv_le : (∑ n ∈ Finset.Icc (hNlo x + 1) (hNhi x), ∑ S ∈ L_gapEv, leafVal n S) ≤
        3 * ∑ S ∈ L_gapEv, ∑ m ∈ Finset.Icc 1 (3 * (hNhi x / subsetProd S) + 3), selbergWeight (hRsel x) m := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun S hS => ?_
      obtain ⟨hSL, _, hlo, _⟩ := Finset.mem_filter.mp hS
      obtain ⟨hSP, hLeaf⟩ := Finset.mem_filter.mp hSL
      have hne : S.Nonempty := hLeaf.1
      have hd_pos : 1 ≤ subsetProd S := subsetProd_pos_of_mem_powerset hSP
      have hmin_ge : hRsel x ≤ S.min' hne - 1 := by
        have hpar_le : subsetProd (subsetParent S) ≤ hYa x δ := by
          by_cases hneP : (subsetParent S).Nonempty
          · exact ((isUnfolded_nonempty_iff hneP).mp hLeaf.2.1).2.1
          · rw [Finset.not_nonempty_iff_eq_empty.mp hneP]; unfold subsetProd; simp
            have := hp.hZ0_ge; have := hp.hZ0_lt_Ya; omega
        have hprod_eq : subsetProd S = subsetProd (subsetParent S) * S.min' hne := by
          unfold subsetProd subsetParent; rw [dite_eq_left hne, mul_comm]
          exact (Finset.mul_prod_erase S id (Finset.min'_mem S hne)).symm
        have h1 : hYlo x δ / hYa x δ ≤ S.min' hne := Nat.div_le_of_le_mul (by
          have := Nat.mul_le_mul_right (S.min' hne) hpar_le; omega)
        have := hp.hRsel_le_gap_min; omega
      have h1 : (∑ n ∈ Finset.Icc (hNlo x + 1) (hNhi x), leafVal n S) ≤
          ∑ m ∈ Finset.Icc 1 (hNhi x / subsetProd S), selbergWeight (hRsel x) m := by
        have hsub_n : Finset.Icc (hNlo x + 1) (hNhi x) ⊆ Finset.Icc 1 (hNhi x) := fun n hn =>
          Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hn).1; omega, (Finset.mem_Icc.mp hn).2⟩
        calc _ ≤ ∑ n ∈ Finset.Icc 1 (hNhi x), leafVal n S :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_n fun n _ _ => by dsimp only [leafVal]; rw [dite_eq_left hne]; split_ifs; exact roughInd_nonneg _ _; exact le_rfl
          _ = ∑ n ∈ (Finset.Icc 1 (hNhi x)).filter (fun n => subsetProd S ∣ n), roughInd (S.min' hne - 1) (n / subsetProd S) := by
              rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun n _ => by dsimp only [leafVal]; rw [dite_eq_left hne]
          _ = ∑ m ∈ Finset.Icc 1 (hNhi x / subsetProd S), roughInd (S.min' hne - 1) m := by
              refine Finset.sum_bij (fun n _ => n / subsetProd S) ?_ ?_ ?_ (fun _ _ => rfl)
              · intro n hn; obtain ⟨hnI, hdvd⟩ := Finset.mem_filter.mp hn
                exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (Finset.mem_Icc.mp hnI).1 hdvd) hd_pos,
                  Nat.div_le_div_right (Finset.mem_Icc.mp hnI).2⟩
              · intro n₁ h1 n₂ h2 heq
                rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp h1).2, ← Nat.mul_div_cancel' (Finset.mem_filter.mp h2).2, heq]
              · intro m hm; obtain ⟨hm1, hmU⟩ := Finset.mem_Icc.mp hm
                exact ⟨subsetProd S * m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hd_pos hm1,
                  by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd_pos).mp hmU⟩, dvd_mul_right _ m⟩,
                  Nat.mul_div_cancel_left m hd_pos⟩
          _ ≤ ∑ m ∈ Finset.Icc 1 (hNhi x / subsetProd S), selbergWeight (hRsel x) m :=
              Finset.sum_le_sum fun m hm => roughInd_le_selbergWeight hp.hRsel_pos (Finset.mem_Icc.mp hm).1 hmin_ge
      have h2 : (∑ m ∈ Finset.Icc 1 (hNhi x / subsetProd S), selbergWeight (hRsel x) m) ≤
          ∑ m ∈ Finset.Icc 1 (3 * (hNhi x / subsetProd S) + 3), selbergWeight (hRsel x) m :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (by omega)) (fun _ _ _ => selbergWeight_nonneg _ _)
      have hnn := Finset.sum_nonneg fun m (_ : m ∈ Finset.Icc 1 (3 * (hNhi x / subsetProd S) + 3)) => selbergWeight_nonneg (hRsel x) m
      linarith only [h1, h2, hnn]
    set GapAll := (hLeaves x δ).filter (fun S => hYlo x δ < subsetProd S ∧ subsetProd S ≤ hYhi x δ)
    have hdisj_eo : Disjoint L_gapEv L_gapOd := by
      rw [Finset.disjoint_left]; intro S h1 h2
      exact (Nat.not_odd_iff_even.mpr (Finset.mem_filter.mp h1).2.1) (Finset.mem_filter.mp h2).2.1
    have hunion_eo : L_gapEv ∪ L_gapOd = GapAll := by
      ext S; simp only [Finset.mem_union, L_gapEv, L_gapOd, leavesGapOdd, GapAll, Finset.mem_filter]
      by_cases hev : Even S.card
      · have hnotO : ¬ Odd S.card := Nat.not_odd_iff_even.mpr hev; tauto
      · have hod : Odd S.card := Nat.not_even_iff_odd.mp hev; tauto
    have hGL_bd := hGL x δ hx_gl hδ0 hδ (hZ0 x) hZ0_2 hp.hZ0_le
    change (∑ S ∈ GapAll, ∑ m ∈ Finset.Icc 1 (3 * (hNhi x / subsetProd S) + 3), selbergWeight (hRsel x) m) ≤
      (1 / 100 : ℝ) * x / Real.log x at hGL_bd
    have hcomb : (∑ S ∈ L_gapEv, ∑ m ∈ Finset.Icc 1 (3 * (hNhi x / subsetProd S) + 3), selbergWeight (hRsel x) m) +
        (∑ S ∈ L_gapOd, ∑ m ∈ Finset.Icc 1 (3 * (hNhi x / subsetProd S) + 3), selbergWeight (hRsel x) m) =
        ∑ S ∈ GapAll, ∑ m ∈ Finset.Icc 1 (3 * (hNhi x / subsetProd S) + 3), selbergWeight (hRsel x) m := by
      rw [← Finset.sum_union hdisj_eo, hunion_eo]
    have hsp : 3 * ((1 / 100 : ℝ) * x / Real.log x) = (30 / 1000 : ℝ) * x / Real.log x := by ring
    linarith only [hnn_od, hOd_le, hEv_le, hcomb, hGL_bd, hsp]
  -- Loss 6..9: `T2LoEven`, `T2LoOdd`, `T2HiEven`, `T2HiOdd` (`≤ 0.001 x / log x` each!)
  have hYa1 : 1 ≤ hYa x δ := by have := hp.hZ0_ge; have := hp.hZ0_lt_Ya; omega
  have hYhi1 : 1 ≤ hYhi x δ := by have := hp.hYa_lt_Ylo; have := hp.hYlo_lt_sqrt; have := hp.hsqrt_lt_Yhi; omega
  have hYlo_le_Yb : hYlo x δ ≤ hYb x δ := by have := hp.hYlo_lt_sqrt; have := hp.hsqrt_lt_Yhi; have := hp.hYhi_lt_Yb; omega
  have hLoss6 : (∑ n ∈ Finset.Icc (hNlo x + 1) (hNhi x), ∑ S ∈ L_loEv, leafVal n S) -
      (∑ n ∈ Finset.Icc 1 (hNmax x), wT2LoEven x δ n) ≤ (1 / 1000 : ℝ) * x / Real.log x := by
    have hbox_eq : ∀ i j, t2LoSbox x δ (fun T => Odd T.card) i j =
        (hLeaves x δ).filter (fun S => Odd (subsetParent S).card ∧
          (∀ h : S.Nonempty, gLo (hZ0 x : ℝ) (hEta x) i < S.min' h ∧
            S.min' h ≤ min (hYa x δ) (gHi (hZ0 x : ℝ) (hEta x) i)) ∧
          hYa x δ < subsetProd S ∧ subsetProd S ≤ hYlo x δ ∧
          gLo (hYa x δ : ℝ) (hEta x) j < subsetProd S ∧
            subsetProd S ≤ min (hYlo x δ) (gHi (hYa x δ : ℝ) (hEta x) j)) := fun i j => by
      ext S; simp only [mem_t2LoSbox, Finset.mem_filter]
    have hrew_w : (∑ n ∈ Finset.Icc 1 (hNmax x), wT2LoEven x δ n) =
        ∑ n ∈ Finset.Icc 1 (hNmax x), ∑ i ∈ Finset.range (hJgrid x), ∑ j ∈ Finset.range (hJgrid x),
          ∑ d ∈ ((hLeaves x δ).filter (fun S => Odd (subsetParent S).card ∧
            (∀ h : S.Nonempty, gLo (hZ0 x : ℝ) (hEta x) i < S.min' h ∧
              S.min' h ≤ min (hYa x δ) (gHi (hZ0 x : ℝ) (hEta x) i)) ∧
            hYa x δ < subsetProd S ∧ subsetProd S ≤ hYlo x δ ∧
            gLo (hYa x δ : ℝ) (hEta x) j < subsetProd S ∧
              subsetProd S ≤ min (hYlo x δ) (gHi (hYa x δ : ℝ) (hEta x) j))).image subsetProd,
            ∑ m ∈ t2LoMsetEven x δ i j, if d * m = n then (1 : ℝ) else 0 := by
      unfold wT2LoEven t2LoNset
      refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm, hbox_eq i j]
      exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun m _ => by rw [mul_comm]
    rw [hrew_w]
    exact sum_leaf_t2_even_loss_le hp hYa1 hp.hYa_lt_Ylo hYlo_le_Yb (t2LoMsetEven x δ) (fun i j m _ => by
      simp only [t2LoMsetEven, Finset.mem_filter, Finset.mem_Icc, and_assoc])
  have hLoss7 : (∑ n ∈ Finset.Icc 1 (hNmax x), wT2LoOdd x δ n) -
      (∑ n ∈ Finset.Icc (hNlo x + 1) (hNhi x), ∑ S ∈ L_loOd, leafVal n S) ≤ (1 / 1000 : ℝ) * x / Real.log x := by
    have hbox_eq : ∀ i j, t2LoSbox x δ (fun T => Even T.card) i j =
        (hLeaves x δ).filter (fun S => Even (subsetParent S).card ∧
          (∀ h : S.Nonempty, gLo (hZ0 x : ℝ) (hEta x) i < S.min' h ∧
            S.min' h ≤ min (hYa x δ) (gHi (hZ0 x : ℝ) (hEta x) i)) ∧
          hYa x δ < subsetProd S ∧ subsetProd S ≤ hYlo x δ ∧
          gLo (hYa x δ : ℝ) (hEta x) j < subsetProd S ∧
            subsetProd S ≤ min (hYlo x δ) (gHi (hYa x δ : ℝ) (hEta x) j)) := fun i j => by
      ext S; simp only [mem_t2LoSbox, Finset.mem_filter]
    have hrew_w : (∑ n ∈ Finset.Icc 1 (hNmax x), wT2LoOdd x δ n) =
        ∑ n ∈ Finset.Icc 1 (hNmax x), ∑ i ∈ Finset.range (hJgrid x), ∑ j ∈ Finset.range (hJgrid x),
          ∑ d ∈ ((hLeaves x δ).filter (fun S => Even (subsetParent S).card ∧
            (∀ h : S.Nonempty, gLo (hZ0 x : ℝ) (hEta x) i < S.min' h ∧
              S.min' h ≤ min (hYa x δ) (gHi (hZ0 x : ℝ) (hEta x) i)) ∧
            hYa x δ < subsetProd S ∧ subsetProd S ≤ hYlo x δ ∧
            gLo (hYa x δ : ℝ) (hEta x) j < subsetProd S ∧
              subsetProd S ≤ min (hYlo x δ) (gHi (hYa x δ : ℝ) (hEta x) j))).image subsetProd,
            ∑ m ∈ t2LoMsetOdd x δ i j, if d * m = n then (1 : ℝ) else 0 := by
      unfold wT2LoOdd t2LoNset
      refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm, hbox_eq i j]
      exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun m _ => by rw [mul_comm]
    rw [hrew_w]
    have hYapos : (0 : ℝ) < (hYa x δ : ℝ) := Nat.cast_pos.mpr hYa1
    have hη : 0 < hEta x := by unfold hEta; positivity
    exact sum_leaf_t2_odd_loss_le hp hYa1 hp.hYa_lt_Ylo hYlo_le_Yb (t2LoMsetOdd x δ)
      (fun i j m hm => by obtain ⟨hI, hr⟩ := Finset.mem_filter.mp hm; exact ⟨(Finset.mem_Icc.mp hI).1, (Finset.mem_Icc.mp hI).2, hr⟩)
      (fun i j d m hd1 hd2 _ hmlo hmhi hr => by
        have hd_pos : 1 ≤ d := by omega
        have hd_gt : gPt (hYa x δ : ℝ) (hEta x) j < (d : ℝ) := by
          have h1 : (gLo (hYa x δ : ℝ) (hEta x) j : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast hd1
          unfold gLo at h1; linarith only [Nat.lt_floor_add_one (gPt (hYa x δ : ℝ) (hEta x) j), h1]
        have hd_le : (d : ℝ) ≤ gPt (hYa x δ : ℝ) (hEta x) (j + 1) :=
          (by exact_mod_cast hd2 : (d : ℝ) ≤ _).trans (Nat.floor_le (gPt_pos hYapos hη.le _).le)
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, hr⟩
        · refine Nat.floor_le_of_le ((div_le_iff₀ (gPt_pos hYapos hη.le _)).mpr ?_)
          have hgt : hNlo x < m * d := (Nat.div_lt_iff_lt_mul hd_pos).mp (by omega)
          exact (by exact_mod_cast hgt.le : (hNlo x : ℝ) ≤ (m : ℝ) * (d : ℝ)).trans
            (mul_le_mul_of_nonneg_left hd_le (Nat.cast_nonneg m))
        · refine Nat.le_floor ((le_div_iff₀ (gPt_pos hYapos hη.le j)).mpr ?_)
          have hle : m * d ≤ hNhi x := (Nat.le_div_iff_mul_le hd_pos).mp hmhi
          exact (mul_le_mul_of_nonneg_left hd_gt.le (Nat.cast_nonneg m)).trans (by exact_mod_cast hle))
  have hLoss8 : (∑ n ∈ Finset.Icc (hNlo x + 1) (hNhi x), ∑ S ∈ L_hiEv, leafVal n S) -
      (∑ n ∈ Finset.Icc 1 (hNmax x), wT2HiEven x δ n) ≤ (1 / 1000 : ℝ) * x / Real.log x := by
    have hYhipos : (0 : ℝ) < (hYhi x δ : ℝ) := Nat.cast_pos.mpr hYhi1
    have hη : 0 < hEta x := by unfold hEta; positivity
    have hbox_eq : ∀ i j, t2HiSbox x δ (fun T => Odd T.card) i j =
        (hLeaves x δ).filter (fun S => Odd (subsetParent S).card ∧
          (∀ h : S.Nonempty, gLo (hZ0 x : ℝ) (hEta x) i < S.min' h ∧
            S.min' h ≤ min (hYa x δ) (gHi (hZ0 x : ℝ) (hEta x) i)) ∧
          hYhi x δ < subsetProd S ∧ subsetProd S ≤ hYb x δ ∧
          gLo (hYhi x δ : ℝ) (hEta x) j < subsetProd S ∧
            subsetProd S ≤ min (hYb x δ) (gHi (hYhi x δ : ℝ) (hEta x) j)) := fun i j => by
      ext S; simp only [mem_t2HiSbox, Finset.mem_filter]
    have hrew_w : (∑ n ∈ Finset.Icc 1 (hNmax x), wT2HiEven x δ n) =
        ∑ n ∈ Finset.Icc 1 (hNmax x), ∑ i ∈ Finset.range (hJgrid x), ∑ j ∈ Finset.range (hJgrid x),
          ∑ d ∈ ((hLeaves x δ).filter (fun S => Odd (subsetParent S).card ∧
            (∀ h : S.Nonempty, gLo (hZ0 x : ℝ) (hEta x) i < S.min' h ∧
              S.min' h ≤ min (hYa x δ) (gHi (hZ0 x : ℝ) (hEta x) i)) ∧
            hYhi x δ < subsetProd S ∧ subsetProd S ≤ hYb x δ ∧
            gLo (hYhi x δ : ℝ) (hEta x) j < subsetProd S ∧
              subsetProd S ≤ min (hYb x δ) (gHi (hYhi x δ : ℝ) (hEta x) j))).image subsetProd,
            ∑ m ∈ t2HiNsetEven x δ i j, if d * m = n then (1 : ℝ) else 0 := by
      unfold wT2HiEven t2HiMset
      refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hbox_eq i j]
    rw [hrew_w]
    refine sum_leaf_t2_even_loss_le hp hYhi1 hp.hYhi_lt_Yb le_rfl (t2HiNsetEven x δ) (fun i j m hj_lt => ?_)
    simp only [t2HiNsetEven, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, _, hr⟩; exact ⟨h1, h2, hr⟩
    · rintro ⟨h1, h2, hr⟩
      refine ⟨⟨h1, h2⟩, ?_, hr⟩
      have hpt_le : gPt (hYhi x δ : ℝ) (hEta x) j ≤ (hYb x δ : ℝ) := by
        have hlt : gPt (hYhi x δ : ℝ) (hEta x) j < (gLo (hYhi x δ : ℝ) (hEta x) j : ℝ) + 1 := by
          unfold gLo; exact Nat.lt_floor_add_one _
        have hle : (gLo (hYhi x δ : ℝ) (hEta x) j : ℝ) + 1 ≤ (hYb x δ : ℝ) := by exact_mod_cast hj_lt
        linarith only [hlt, hle]
      have hge1 : 1 ≤ ⌊(hNlo x : ℝ) / gPt (hYhi x δ : ℝ) (hEta x) j⌋₊ := by
        refine Nat.le_floor ((one_le_div (gPt_pos hYhipos hη.le j)).mpr ?_)
        exact hpt_le.trans (by exact_mod_cast hp.hYb_lt_Nlo.le)
      omega
  have hLoss9 : (∑ n ∈ Finset.Icc 1 (hNmax x), wT2HiOdd x δ n) -
      (∑ n ∈ Finset.Icc (hNlo x + 1) (hNhi x), ∑ S ∈ L_hiOd, leafVal n S) ≤ (1 / 1000 : ℝ) * x / Real.log x := by
    have hYhipos : (0 : ℝ) < (hYhi x δ : ℝ) := Nat.cast_pos.mpr hYhi1
    have hη : 0 < hEta x := by unfold hEta; positivity
    have hbox_eq : ∀ i j, t2HiSbox x δ (fun T => Even T.card) i j =
        (hLeaves x δ).filter (fun S => Even (subsetParent S).card ∧
          (∀ h : S.Nonempty, gLo (hZ0 x : ℝ) (hEta x) i < S.min' h ∧
            S.min' h ≤ min (hYa x δ) (gHi (hZ0 x : ℝ) (hEta x) i)) ∧
          hYhi x δ < subsetProd S ∧ subsetProd S ≤ hYb x δ ∧
          gLo (hYhi x δ : ℝ) (hEta x) j < subsetProd S ∧
            subsetProd S ≤ min (hYb x δ) (gHi (hYhi x δ : ℝ) (hEta x) j)) := fun i j => by
      ext S; simp only [mem_t2HiSbox, Finset.mem_filter]
    have hrew_w : (∑ n ∈ Finset.Icc 1 (hNmax x), wT2HiOdd x δ n) =
        ∑ n ∈ Finset.Icc 1 (hNmax x), ∑ i ∈ Finset.range (hJgrid x), ∑ j ∈ Finset.range (hJgrid x),
          ∑ d ∈ ((hLeaves x δ).filter (fun S => Even (subsetParent S).card ∧
            (∀ h : S.Nonempty, gLo (hZ0 x : ℝ) (hEta x) i < S.min' h ∧
              S.min' h ≤ min (hYa x δ) (gHi (hZ0 x : ℝ) (hEta x) i)) ∧
            hYhi x δ < subsetProd S ∧ subsetProd S ≤ hYb x δ ∧
            gLo (hYhi x δ : ℝ) (hEta x) j < subsetProd S ∧
              subsetProd S ≤ min (hYb x δ) (gHi (hYhi x δ : ℝ) (hEta x) j))).image subsetProd,
            ∑ m ∈ t2HiNsetOdd x δ i j, if d * m = n then (1 : ℝ) else 0 := by
      unfold wT2HiOdd t2HiMset
      refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hbox_eq i j]
    rw [hrew_w]
    exact sum_leaf_t2_odd_loss_le hp hYhi1 hp.hYhi_lt_Yb le_rfl (t2HiNsetOdd x δ)
      (fun i j m hm => by
        obtain ⟨hI, _, hr⟩ := Finset.mem_filter.mp hm
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hI
        exact ⟨le_trans (le_max_right _ _) h1, h2, hr⟩)
      (fun i j d m hd1 hd2 hdYb hmlo hmhi hr => by
        have hd_pos : 1 ≤ d := by omega
        have hd_gt : gPt (hYhi x δ : ℝ) (hEta x) j < (d : ℝ) := by
          have h1 : (gLo (hYhi x δ : ℝ) (hEta x) j : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast hd1
          unfold gLo at h1; linarith only [Nat.lt_floor_add_one (gPt (hYhi x δ : ℝ) (hEta x) j), h1]
        have hd_le : (d : ℝ) ≤ gPt (hYhi x δ : ℝ) (hEta x) (j + 1) :=
          (by exact_mod_cast hd2 : (d : ℝ) ≤ _).trans (Nat.floor_le (gPt_pos hYhipos hη.le _).le)
        have hm2 : 2 ≤ m := by
          have h1 : 10 ≤ hNlo x / hYb x δ := hp.hNlo_div_Yb_ge
          have h2 : hNlo x / hYb x δ ≤ hNlo x / d := Nat.div_le_div_left hdYb hd_pos
          omega
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨max_le hm2 ?_, ?_⟩, hm2, hr⟩
        · refine Nat.floor_le_of_le ((div_le_iff₀ (gPt_pos hYhipos hη.le _)).mpr ?_)
          have hgt : hNlo x < m * d := (Nat.div_lt_iff_lt_mul hd_pos).mp (by omega)
          exact (by exact_mod_cast hgt.le : (hNlo x : ℝ) ≤ (m : ℝ) * (d : ℝ)).trans
            (mul_le_mul_of_nonneg_left hd_le (Nat.cast_nonneg m))
        · refine Nat.le_floor ((le_div_iff₀ (gPt_pos hYhipos hη.le j)).mpr ?_)
          have hle : m * d ≤ hNhi x := (Nat.le_div_iff_mul_le hd_pos).mp hmhi
          exact (mul_le_mul_of_nonneg_left hd_gt.le (Nat.cast_nonneg m)).trans (by exact_mod_cast hle))
  -- 4. Combine `hpi_lo`, `hpi_decomp`, and `hLoss1..hLoss9`!
  have hsum_min : (∑ n ∈ Finset.Icc 1 (hNmax x), harmanMinorant x δ n) =
      (∑ n ∈ Finset.Icc 1 (hNmax x), wUnf x δ n) -
      (∑ n ∈ Finset.Icc 1 (hNmax x), wStep1T2 x δ n) -
      (∑ n ∈ Finset.Icc 1 (hNmax x), wGapSmooth x δ (pStep1Gap x δ) n) -
      (∑ n ∈ Finset.Icc 1 (hNmax x), wGapSmooth x δ (pGapOdd x δ) n) +
      (∑ n ∈ Finset.Icc 1 (hNmax x), wT2LoEven x δ n) -
      (∑ n ∈ Finset.Icc 1 (hNmax x), wT2LoOdd x δ n) +
      (∑ n ∈ Finset.Icc 1 (hNmax x), wT2HiEven x δ n) -
      (∑ n ∈ Finset.Icc 1 (hNmax x), wT2HiOdd x δ n) := by
    unfold harmanMinorant
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hpos_xlog : 0 ≤ x / Real.log x := by positivity
  have htot : (97 / 100 : ℝ) * x / Real.log x - (1 / 1000 : ℝ) * x / Real.log x -
      (1 / 1000 : ℝ) * x / Real.log x - (15 / 1000 : ℝ) * x / Real.log x -
      (790 / 1000 : ℝ) * x / Real.log x - (30 / 1000 : ℝ) * x / Real.log x -
      (1 / 1000 : ℝ) * x / Real.log x - (1 / 1000 : ℝ) * x / Real.log x -
      (1 / 1000 : ℝ) * x / Real.log x - (1 / 1000 : ℝ) * x / Real.log x =
      (129 / 1000 : ℝ) * x / Real.log x := by ring
  have h129 : (12 / 100 : ℝ) * x / Real.log x ≤ (129 / 1000 : ℝ) * x / Real.log x := by
    rw [mul_div_assoc, mul_div_assoc]; nlinarith only [hpos_xlog]
  linarith only [hpi_lo, hpi_decomp, hsum_min, hLoss1, hLoss2, hLoss3, hLoss4, hLoss5, hLoss6, hLoss7, hLoss8, hLoss9, htot, h129]

end
end MaynardPascadi.Part1MinorantLower
