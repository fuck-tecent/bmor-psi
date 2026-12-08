import Mathlib
import Conjectures.Goldbach.DualsmaleScaleInvariantCoherence.Core
import Conjectures.Goldbach.DualsmaleScaleInvariantCoherence.Regime7A

namespace DualsmaleCoherenceProof

open scoped BigOperators
open Complex Finset

private lemma part3_hdr_bound (n : ℕ) (τ : ℝ) (hτ_pos : 0 < τ)
    (hparam : (259 ≤ n ∧ τ ^ 2 ≤ (15 : ℝ) / 985) ∨ (169 ≤ n ∧ τ ^ 2 ≤ (1 : ℝ) / 99)) :
    (29 : ℝ) * (1 + Real.sqrt (n : ℝ) * τ) ^ 2 ≤ ((n + 1 : ℕ) : ℝ) := by
  have hd_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hn_le_d : Real.sqrt (n : ℝ) ≤ Real.sqrt ((n + 1 : ℕ) : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast (by omega : n ≤ n + 1))
  have hsub_le : (1 + Real.sqrt (n : ℝ) * τ) ≤
      Real.sqrt ((n + 1 : ℕ) : ℝ) * (1 / Real.sqrt ((n + 1 : ℕ) : ℝ) + τ) := by
    have hs_pos : 0 < Real.sqrt ((n + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hd_pos
    have h1s : Real.sqrt ((n + 1 : ℕ) : ℝ) * (1 / Real.sqrt ((n + 1 : ℕ) : ℝ)) = 1 :=
      mul_one_div_cancel hs_pos.ne'
    nlinarith
  have hstep1 : (29 : ℝ) * (1 + Real.sqrt (n : ℝ) * τ) ^ 2 ≤
      ((n + 1 : ℕ) : ℝ) * (29 * (1 / Real.sqrt ((n + 1 : ℕ) : ℝ) + τ) ^ 2) := by
    have hsq : (1 + Real.sqrt (n : ℝ) * τ) ^ 2 ≤
        ((n + 1 : ℕ) : ℝ) * (1 / Real.sqrt ((n + 1 : ℕ) : ℝ) + τ) ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity) hsub_le 2
      refine h1.trans_eq ?_
      rw [mul_pow, Real.sq_sqrt hd_pos.le]
    linarith
  suffices hfrac : 29 * (1 / Real.sqrt ((n + 1 : ℕ) : ℝ) + τ) ^ 2 ≤ 1 by
    calc
      (29 : ℝ) * (1 + Real.sqrt (n : ℝ) * τ) ^ 2
          ≤ ((n + 1 : ℕ) : ℝ) * (29 * (1 / Real.sqrt ((n + 1 : ℕ) : ℝ) + τ) ^ 2) := hstep1
      _ ≤ ((n + 1 : ℕ) : ℝ) * 1 := mul_le_mul_of_nonneg_left hfrac hd_pos.le
      _ = ((n + 1 : ℕ) : ℝ) := mul_one _
  rcases hparam with ⟨hn259, hτ259⟩ | ⟨hn169', hτ169⟩
  · have hs_ge : (1 / Real.sqrt ((n + 1 : ℕ) : ℝ)) ≤ (621 : ℝ) / 10000 := by
      have hd260 : (260 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 260 ≤ n + 1)
      have hsq : ((n + 1 : ℕ) : ℝ) * ((621 : ℝ) / 10000) ^ 2 ≥ 1 := by
        nlinarith [show (260 : ℝ) * ((621 : ℝ) / 10000) ^ 2 ≥ 1 by norm_num]
      have hs_ge' : 1 / ((621 : ℝ) / 10000) ≤ Real.sqrt ((n + 1 : ℕ) : ℝ) := by
        apply Real.le_sqrt_of_sq_le
        have : (1 / ((621 : ℝ) / 10000)) ^ 2 ≤ ((n + 1 : ℕ) : ℝ) := by
          rw [div_pow, one_pow, div_le_iff₀ (by positivity)]
          linarith
        exact this
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hd_pos)]
      calc
        1 = ((621 : ℝ) / 10000) * (1 / ((621 : ℝ) / 10000)) := by norm_num
        _ ≤ ((621 : ℝ) / 10000) * Real.sqrt ((n + 1 : ℕ) : ℝ) := by gcongr
    have hτ_le : τ ≤ (1235 : ℝ) / 10000 :=
      (sq_le_sq₀ hτ_pos.le (by norm_num)).mp (by linarith [hτ259])
    have hsum_le : 1 / Real.sqrt ((n + 1 : ℕ) : ℝ) + τ ≤ (1856 : ℝ) / 10000 := by linarith
    calc
      29 * (1 / Real.sqrt ((n + 1 : ℕ) : ℝ) + τ) ^ 2
          ≤ 29 * ((1856 : ℝ) / 10000) ^ 2 := by gcongr
      _ ≤ 1 := by norm_num
  · have hs_ge : (1 / Real.sqrt ((n + 1 : ℕ) : ℝ)) ≤ (767 : ℝ) / 10000 := by
      have hd170 : (170 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 170 ≤ n + 1)
      have hsq : ((n + 1 : ℕ) : ℝ) * ((767 : ℝ) / 10000) ^ 2 ≥ 1 := by
        nlinarith [show (170 : ℝ) * ((767 : ℝ) / 10000) ^ 2 ≥ 1 by norm_num]
      have hs_ge' : 1 / ((767 : ℝ) / 10000) ≤ Real.sqrt ((n + 1 : ℕ) : ℝ) := by
        apply Real.le_sqrt_of_sq_le
        have : (1 / ((767 : ℝ) / 10000)) ^ 2 ≤ ((n + 1 : ℕ) : ℝ) := by
          rw [div_pow, one_pow, div_le_iff₀ (by positivity)]
          linarith
        exact this
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hd_pos)]
      calc
        1 = ((767 : ℝ) / 10000) * (1 / ((767 : ℝ) / 10000)) := by norm_num
        _ ≤ ((767 : ℝ) / 10000) * Real.sqrt ((n + 1 : ℕ) : ℝ) := by gcongr
    have hτ_le : τ ≤ (1006 : ℝ) / 10000 :=
      (sq_le_sq₀ hτ_pos.le (by norm_num)).mp (by linarith [hτ169])
    have hsum_le : 1 / Real.sqrt ((n + 1 : ℕ) : ℝ) + τ ≤ (1773 : ℝ) / 10000 := by linarith
    calc
      29 * (1 / Real.sqrt ((n + 1 : ℕ) : ℝ) + τ) ^ 2
          ≤ 29 * ((1773 : ℝ) / 10000) ^ 2 := by gcongr
      _ ≤ 1 := by norm_num

theorem part3_coherence (n : ℕ) (w : Fin n → ℂ) (hn : 1 ≤ n) (hw : ∀ j, w j ≠ 0) :
    let d : ℕ := n + 1
    let μ : ℂ := (∑ j : Fin n, w j) / (n : ℂ)
    let S2 : ℝ := (∑ j : Fin n, ‖w j‖ ^ 2) / (n : ℝ)
    let κ : ℝ := ‖μ‖ ^ 2 / S2
    κ < 1 → ((260 ≤ d ∧ (985 : ℝ) / 1000 ≤ κ) ∨ (170 ≤ d ∧ (99 : ℝ) / 100 ≤ κ)) →
      ∃ k₀ : Fin n, (1 : ℝ) < ‖(d : ℂ) * ∫ t in (0 : ℝ)..1, ∏ j : Fin n, (1 - (t : ℂ) * (w j / w k₀))‖ := by
  dsimp only
  intro hκ_lt1 hcase
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hS2_pos : 0 < (∑ j : Fin n, ‖w j‖ ^ 2) / (n : ℝ) := by
    have j0 : Fin n := ⟨0, hn⟩
    have hw0 : 0 < ‖w j0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (hw j0))
    have hsum : 0 < ∑ j : Fin n, ‖w j‖ ^ 2 :=
      lt_of_lt_of_le hw0 (Finset.single_le_sum (fun j _ => sq_nonneg ‖w j‖) (Finset.mem_univ j0))
    exact div_pos hsum hn_pos
  set μ : ℂ := (∑ j : Fin n, w j) / (n : ℂ)
  set S2 : ℝ := (∑ j : Fin n, ‖w j‖ ^ 2) / (n : ℝ)
  set κ : ℝ := ‖μ‖ ^ 2 / S2
  have hκ_pos : 0 < κ := by
    rcases hcase with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
  have hμ_sq_pos : 0 < ‖μ‖ ^ 2 := by
    dsimp [κ] at hκ_pos
    exact (div_pos_iff_of_pos_right hS2_pos).mp hκ_pos
  have hμ_pos : 0 < ‖μ‖ := by
    by_contra h0
    have hle : ‖μ‖ = 0 := le_antisymm (not_lt.mp h0) (norm_nonneg _)
    rw [hle, zero_pow (by norm_num)] at hμ_sq_pos
    linarith
  have hμ0 : μ ≠ 0 := norm_pos_iff.mp hμ_pos
  set R : ℝ := Real.sqrt κ
  have hR_pos : 0 < R := Real.sqrt_pos.mpr hκ_pos
  have hR_sq : R ^ 2 = κ := Real.sq_sqrt hκ_pos.le
  set c : ℂ := starRingEnd ℂ μ / ((‖μ‖ * Real.sqrt S2 : ℝ) : ℂ)
  have hden_pos : 0 < ‖μ‖ * Real.sqrt S2 := mul_pos hμ_pos (Real.sqrt_pos.mpr hS2_pos)
  have hc0 : c ≠ 0 := by
    dsimp [c]
    apply div_ne_zero
    · exact (map_ne_zero _).mpr hμ0
    · exact_mod_cast hden_pos.ne'
  set wt : Fin n → ℂ := fun j => c * w j
  have hwt_div : ∀ k₀ : Fin n, ∀ j : Fin n, wt j / wt k₀ = w j / w k₀ := by
    intro k₀ j
    dsimp [wt]
    exact mul_div_mul_left _ _ hc0
  have hwt_sum : ∑ j : Fin n, wt j = (n : ℂ) * (R : ℂ) := by
    dsimp [wt]
    rw [← Finset.mul_sum]
    have hsum_w : ∑ j : Fin n, w j = (n : ℂ) * μ := by
      dsimp [μ]
      have hn_c : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      field_simp [hn_c]
    rw [hsum_w]
    dsimp [c]
    have hconj : starRingEnd ℂ μ * μ = ((‖μ‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hR_eq : R = ‖μ‖ / Real.sqrt S2 := by
      dsimp [R, κ]
      rw [Real.sqrt_div (sq_nonneg ‖μ‖), Real.sqrt_sq hμ_pos.le]
    calc
      starRingEnd ℂ μ / ((‖μ‖ * Real.sqrt S2 : ℝ) : ℂ) * ((n : ℂ) * μ)
          = (n : ℂ) * ((starRingEnd ℂ μ * μ) / ((‖μ‖ * Real.sqrt S2 : ℝ) : ℂ)) := by ring
      _ = (n : ℂ) * (((‖μ‖ ^ 2 : ℝ) : ℂ) / ((‖μ‖ * Real.sqrt S2 : ℝ) : ℂ)) := by rw [hconj]
      _ = (n : ℂ) * ((R : ℂ)) := by
          congr 1
          rw [hR_eq]
          push_cast
          field_simp [hμ_pos.ne', (Real.sqrt_pos.mpr hS2_pos).ne']
  have hwt_sq_sum : ∑ j : Fin n, ‖wt j‖ ^ 2 = (n : ℝ) := by
    dsimp [wt]
    simp_rw [norm_mul, mul_pow, ← Finset.mul_sum]
    have hsum_sq : ∑ j : Fin n, ‖w j‖ ^ 2 = (n : ℝ) * S2 := by
      dsimp [S2]
      field_simp [hn_pos.ne']
    have hc_sq : ‖c‖ ^ 2 = S2⁻¹ := by
      dsimp [c]
      rw [norm_div, Complex.norm_conj, Complex.norm_real,
        Real.norm_of_nonneg hden_pos.le, div_pow, mul_pow, Real.sq_sqrt hS2_pos.le]
      field_simp [hμ_pos.ne', hS2_pos.ne']
    rw [hsum_sq, hc_sq]
    field_simp [hS2_pos.ne']
  obtain ⟨k₀, _, hk₀_max⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin n)) (fun j => (wt j).re)
      ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  set w₀ : ℂ := wt k₀
  have hR_le_w₀ : R ≤ w₀.re := by
    have hsum_re : ∑ j : Fin n, (wt j).re = (n : ℝ) * R := by
      have hre := congrArg Complex.re hwt_sum
      simpa using hre
    have hsum_le : ∑ j : Fin n, (wt j).re ≤ (n : ℝ) * w₀.re := by
      calc
        ∑ j : Fin n, (wt j).re ≤ ∑ _ : Fin n, w₀.re :=
          Finset.sum_le_sum (fun j hj => hk₀_max j hj)
        _ = (n : ℝ) * w₀.re := by simp
    nlinarith
  have hw₀_re_pos : 0 < w₀.re := lt_of_lt_of_le hR_pos hR_le_w₀
  have hw₀_ne : w₀ ≠ 0 := by
    intro h0
    rw [h0, Complex.zero_re] at hw₀_re_pos
    linarith
  set u : ℂ := (R : ℂ) / w₀
  set δ : Fin n → ℂ := fun j => (wt j - (R : ℂ)) / w₀
  have hu0 : u ≠ 0 := div_ne_zero (by exact_mod_cast hR_pos.ne') hw₀_ne
  have hu_re : ‖u‖ ^ 2 ≤ u.re := by
    have hnorm_w₀ : 0 < ‖w₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw₀_ne)
    have hinv : u = (R : ℂ) * starRingEnd ℂ w₀ / ((‖w₀‖ ^ 2 : ℝ) : ℂ) := by
      dsimp [u]
      rw [div_eq_div_iff hw₀_ne (by exact_mod_cast hnorm_w₀.ne')]
      have hmul : w₀ * starRingEnd ℂ w₀ = ((‖w₀‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      calc
        (R : ℂ) * ((‖w₀‖ ^ 2 : ℝ) : ℂ) = (R : ℂ) * (w₀ * starRingEnd ℂ w₀) := by rw [hmul]
        _ = (R : ℂ) * starRingEnd ℂ w₀ * w₀ := by ring
    have hre : u.re = R * w₀.re / ‖w₀‖ ^ 2 := by
      rw [hinv, Complex.div_ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.conj_re, Complex.conj_im]
      ring
    have hsq : ‖u‖ ^ 2 = R ^ 2 / ‖w₀‖ ^ 2 := by
      dsimp [u]
      rw [norm_div, div_pow, Complex.norm_real, Real.norm_of_nonneg hR_pos.le]
    rw [hre, hsq, sq]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hR_le_w₀ hR_pos.le) hnorm_w₀.le
  have hsum_δ : ∑ j : Fin n, δ j = 0 := by
    dsimp [δ]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, hwt_sum]
    simp
  set τ : ℝ := Real.sqrt ((1 - κ) / κ)
  have hτ_pos : 0 < τ := Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hκ_lt1) hκ_pos)
  have hτ_sq : τ ^ 2 = (1 - κ) / κ := Real.sq_sqrt (div_pos (sub_pos.mpr hκ_lt1) hκ_pos).le
  have hwt_diff_sq : ∑ j : Fin n, ‖wt j - (R : ℂ)‖ ^ 2 = (n : ℝ) * (1 - κ) := by
    have hterm : ∀ j : Fin n, ‖wt j - (R : ℂ)‖ ^ 2 = ‖wt j‖ ^ 2 - 2 * R * (wt j).re + R ^ 2 := by
      intro j
      have h : wt j - (R : ℂ) = ⟨(wt j).re - R, (wt j).im⟩ := by apply Complex.ext <;> simp
      rw [h, Complex.sq_norm, Complex.normSq_mk]
      have hwtj : ‖wt j‖ ^ 2 = (wt j).re * (wt j).re + (wt j).im * (wt j).im := by
        rw [Complex.sq_norm, Complex.normSq_apply]
      rw [hwtj]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hsum_re : ∑ j : Fin n, (wt j).re = (n : ℝ) * R := by
      have hre := congrArg Complex.re hwt_sum
      simpa using hre
    rw [hwt_sq_sum, hsum_re, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← hR_sq]
    ring
  have hS_eq : ∑ j : Fin n, ‖δ j‖ ^ 2 = (n : ℝ) * τ ^ 2 * ‖u‖ ^ 2 := by
    have hterm : ∀ j : Fin n, ‖δ j‖ ^ 2 = (‖u‖ ^ 2 / κ) * ‖wt j - (R : ℂ)‖ ^ 2 := by
      intro j
      dsimp [δ, u]
      rw [norm_div, norm_div, div_pow, div_pow, Complex.norm_real,
        Real.norm_of_nonneg hR_pos.le, hR_sq]
      field_simp [hκ_pos.ne', (norm_pos_iff.mpr hw₀_ne).ne']
    simp_rw [hterm, ← Finset.mul_sum, hwt_diff_sq, hτ_sq]
    field_simp [hκ_pos.ne']
  have h1u_τ : ‖1 - u‖ ^ 2 ≤ (n : ℝ) * τ ^ 2 := by
    have h1u_eq : ‖1 - u‖ ^ 2 = ‖w₀ - (R : ℂ)‖ ^ 2 / ‖w₀‖ ^ 2 := by
      have h1 : 1 - u = (w₀ - (R : ℂ)) / w₀ := by
        dsimp [u]
        field_simp [hw₀_ne]
      rw [h1, norm_div, div_pow]
    have hw₀_le_sum : ‖w₀ - (R : ℂ)‖ ^ 2 ≤ (n : ℝ) * (1 - κ) := by
      rw [← hwt_diff_sq]
      exact Finset.single_le_sum (fun j _ => sq_nonneg ‖wt j - (R : ℂ)‖) (Finset.mem_univ k₀)
    have hR_le_w₀_norm : R ≤ ‖w₀‖ := hR_le_w₀.trans (Complex.re_le_norm w₀)
    have hκ_le_w₀ : κ ≤ ‖w₀‖ ^ 2 := by
      rw [← hR_sq]
      exact pow_le_pow_left₀ hR_pos.le hR_le_w₀_norm 2
    rw [h1u_eq, hτ_sq]
    calc
      ‖w₀ - (R : ℂ)‖ ^ 2 / ‖w₀‖ ^ 2 ≤ ((n : ℝ) * (1 - κ)) / κ :=
        div_le_div₀ (by positivity) hw₀_le_sum hκ_pos hκ_le_w₀
      _ = (n : ℝ) * ((1 - κ) / κ) := by ring
  have hprod_eq : ∀ t : ℝ,
      ∏ j : Fin n, (1 - (t : ℂ) * (w j / w k₀)) =
        ∏ j : Fin n, (1 - (t : ℂ) * (u + δ j)) := by
    intro t
    apply Finset.prod_congr rfl
    intro j _
    rw [← hwt_div k₀ j]
    have hsum_j : wt j / w₀ = u + δ j := by
      dsimp [w₀, u, δ]
      field_simp [hw₀_ne]
      ring
    rw [hsum_j]
  have hparam : (259 ≤ n ∧ τ ^ 2 ≤ (15 : ℝ) / 985) ∨ (169 ≤ n ∧ τ ^ 2 ≤ (1 : ℝ) / 99) := by
    rcases hcase with ⟨hd260, hκ260⟩ | ⟨hd170, hκ170⟩
    · left
      refine ⟨by omega, ?_⟩
      rw [hτ_sq, div_le_iff₀ hκ_pos]
      linarith
    · right
      refine ⟨by omega, ?_⟩
      rw [hτ_sq, div_le_iff₀ hκ_pos]
      linarith
  have hn169 : 169 ≤ n := by
    rcases hparam with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  refine ⟨k₀, ?_⟩
  have heq_int :
      ((n + 1 : ℕ) : ℂ) * ∫ t in (0 : ℝ)..1, ∏ j : Fin n, (1 - (t : ℂ) * (w j / w k₀)) =
        ((n + 1 : ℕ) : ℂ) * ∫ t in (0 : ℝ)..1, ∏ j : Fin n, (1 - (t : ℂ) * (u + δ j)) := by
    rw [show (fun t : ℝ => ∏ j : Fin n, (1 - (t : ℂ) * (w j / w k₀))) =
        (fun t : ℝ => ∏ j : Fin n, (1 - (t : ℂ) * (u + δ j))) from funext hprod_eq]
  rw [heq_int]
  by_cases hsplit_r : ‖u‖ < (4 : ℝ) / 5
  · have hdr : (29 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * ‖u‖ ^ 2 := by
      have h1_le : (1 : ℝ) ≤ ‖u‖ + ‖1 - u‖ := by
        have h := norm_add_le u (1 - u)
        have h1 : u + (1 - u) = 1 := by ring
        rw [h1, norm_one] at h
        exact h
      have h1u_le : ‖1 - u‖ ≤ Real.sqrt (n : ℝ) * τ := by
        have hsq : ‖1 - u‖ ^ 2 ≤ (Real.sqrt (n : ℝ) * τ) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hn_pos.le]
          exact h1u_τ
        exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
      have h1u_r : ‖1 - u‖ ≤ ‖u‖ * Real.sqrt (n : ℝ) * τ := by
        have h1u_eq : ‖1 - u‖ = ‖u‖ * (‖w₀ - (R : ℂ)‖ / R) := by
          have h1 : 1 - u = u * ((w₀ - (R : ℂ)) / (R : ℂ)) := by
            dsimp [u]
            field_simp [hw₀_ne, (by exact_mod_cast hR_pos.ne' : (R : ℂ) ≠ 0)]
          rw [h1, norm_mul]
          congr 1
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR_pos.le]
        have hwr_le : ‖w₀ - (R : ℂ)‖ / R ≤ Real.sqrt (n : ℝ) * τ := by
          have hsq : (‖w₀ - (R : ℂ)‖ / R) ^ 2 ≤ (Real.sqrt (n : ℝ) * τ) ^ 2 := by
            rw [div_pow, mul_pow, Real.sq_sqrt hn_pos.le, hR_sq, hτ_sq]
            have hw₀_le_sum : ‖w₀ - (R : ℂ)‖ ^ 2 ≤ (n : ℝ) * (1 - κ) := by
              rw [← hwt_diff_sq]
              exact Finset.single_le_sum (fun j _ => sq_nonneg ‖wt j - (R : ℂ)‖)
                (Finset.mem_univ k₀)
            calc
              ‖w₀ - (R : ℂ)‖ ^ 2 / κ ≤ ((n : ℝ) * (1 - κ)) / κ :=
                div_le_div_of_nonneg_right hw₀_le_sum hκ_pos.le
              _ = (n : ℝ) * ((1 - κ) / κ) := by ring
          exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq
        rw [h1u_eq, mul_assoc]
        exact mul_le_mul_of_nonneg_left hwr_le (norm_nonneg u)
      have hr_mul : (1 : ℝ) ≤ ‖u‖ * (1 + Real.sqrt (n : ℝ) * τ) := by linarith
      have hd_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hn_le_d : Real.sqrt (n : ℝ) ≤ Real.sqrt ((n + 1 : ℕ) : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast (by omega : n ≤ n + 1))
      have hprod_d : (29 : ℝ) * (1 + Real.sqrt (n : ℝ) * τ) ^ 2 ≤ ((n + 1 : ℕ) : ℝ) :=
        part3_hdr_bound n τ hτ_pos hparam
      have h1_sq : 1 ≤ ‖u‖ ^ 2 * (1 + Real.sqrt (n : ℝ) * τ) ^ 2 := by
        have := pow_le_pow_left₀ (by norm_num) hr_mul 2
        simpa [mul_pow] using this
      calc
        (29 : ℝ) ≤ 29 * (‖u‖ ^ 2 * (1 + Real.sqrt (n : ℝ) * τ) ^ 2) := by linarith
        _ = (29 * (1 + Real.sqrt (n : ℝ) * τ) ^ 2) * ‖u‖ ^ 2 := by ring
        _ ≤ ((n + 1 : ℕ) : ℝ) * ‖u‖ ^ 2 := by gcongr
    have hτ2 : τ ^ 2 ≤ (15 : ℝ) / 985 := by
      rcases hparam with ⟨_, ht⟩ | ⟨_, ht⟩
      · exact ht
      · linarith
    exact regime_7B_bound hn169 u δ hsum_δ hu0 hu_re hsplit_r τ hτ_pos hτ2 hS_eq hdr
  · have hr_ge : (4 : ℝ) / 5 ≤ ‖u‖ := not_lt.mp hsplit_r
    set A : ℝ := w₀.re / R - 1
    set η₀ : ℝ := w₀.im / R
    have hA0 : 0 ≤ A := by
      dsimp [A]
      have : 1 ≤ w₀.re / R := (one_le_div hR_pos).mpr hR_le_w₀
      linarith
    have hu_inv : u⁻¹ = ⟨1 + A, η₀⟩ := by
      dsimp [u, A, η₀]
      rw [inv_div]
      apply Complex.ext
      · simp only [Complex.div_ofReal_re]
        field_simp [hR_pos.ne']
        ring
      · simp [Complex.div_ofReal_im]
    set t_arr : Fin n → ℝ := fun j => (wt j).re / R - 1
    set η_arr : Fin n → ℝ := fun j => (wt j).im / R
    have hδ_eq : ∀ j : Fin n, δ j = u * ⟨t_arr j, η_arr j⟩ := by
      intro j
      have hnum : wt j - (R : ℂ) = (R : ℂ) * ⟨t_arr j, η_arr j⟩ := by
        dsimp [t_arr, η_arr]
        apply Complex.ext
        · simp
          field_simp [hR_pos.ne']
        · simp
          field_simp [hR_pos.ne']
      dsimp [δ, u]
      rw [hnum]
      ring
    have ht_sum : ∑ j : Fin n, t_arr j = 0 := by
      dsimp [t_arr]
      rw [Finset.sum_sub_distrib, ← Finset.sum_div]
      have hsum_re : ∑ j : Fin n, (wt j).re = (n : ℝ) * R := by
        have hre := congrArg Complex.re hwt_sum
        simpa using hre
      rw [hsum_re]
      simp [hR_pos.ne']
    have ht_le : ∀ j : Fin n, t_arr j ≤ A := by
      intro j
      dsimp [t_arr, A]
      have hre := hk₀_max j (Finset.mem_univ j)
      have hdiv : (wt j).re / R ≤ w₀.re / R := div_le_div_of_nonneg_right hre hR_pos.le
      linarith
    have htη_sq : (∑ j : Fin n, (t_arr j ^ 2 + η_arr j ^ 2)) / (n : ℝ) = τ ^ 2 := by
      have hterm : ∀ j : Fin n, t_arr j ^ 2 + η_arr j ^ 2 = ‖wt j - (R : ℂ)‖ ^ 2 / κ := by
        intro j
        dsimp [t_arr, η_arr]
        have h : wt j - (R : ℂ) = ⟨(wt j).re - R, (wt j).im⟩ := by apply Complex.ext <;> simp
        rw [h, Complex.sq_norm, Complex.normSq_mk, ← hR_sq]
        field_simp [hR_pos.ne']
      simp_rw [hterm, ← Finset.sum_div, hwt_diff_sq, hτ_sq]
      field_simp [hn_pos.ne', hκ_pos.ne']
    exact regime_7A_bound hn169 u δ hsum_δ hu0 hu_re hr_ge τ hτ_pos hparam hS_eq h1u_τ
      A η₀ hA0 hu_inv t_arr η_arr hδ_eq ht_sum ht_le htη_sq

end DualsmaleCoherenceProof

theorem Conjectures.Goldbach.DualsmaleScaleInvariantCoherence : ((∀ (n k : ℕ) (u : ℂ), 1 ≤ n → 1 ≤ k → k ≤ n → u ≠ 0 → let d : ℕ := n + 1; u * ((d : ℂ) * ∫ t in (0 : ℝ)..1, (t : ℂ) ^ k * (1 - u * (t : ℂ)) ^ (n - k)) = (((Nat.choose n k : ℂ) * u ^ k)⁻¹) * (1 - ∑ m ∈ Finset.range (k + 1), (Nat.choose d m : ℂ) * u ^ m * (1 - u) ^ (d - m))) ∧ (∀ (n k : ℕ) (u : ℂ), 1 ≤ n → 1 ≤ k → k ≤ n → ‖u‖ ^ 2 ≤ u.re → let d : ℕ := n + 1; ‖u * ((d : ℂ) * ∫ t in (0 : ℝ)..1, (t : ℂ) ^ k * (1 - u * (t : ℂ)) ^ (n - k))‖ ≤ (2 * (d : ℝ)) / ((n - k + 1 : ℕ) : ℝ)) ∧ (∀ (n : ℕ) (w : Fin n → ℂ), 1 ≤ n → (∀ j, w j ≠ 0) → let d : ℕ := n + 1; let μ : ℂ := (∑ j : Fin n, w j) / (n : ℂ); let S2 : ℝ := (∑ j : Fin n, ‖w j‖ ^ 2) / (n : ℝ); let κ : ℝ := ‖μ‖ ^ 2 / S2; κ < 1 → ((260 ≤ d ∧ (985 : ℝ) / 1000 ≤ κ) ∨ (170 ≤ d ∧ (99 : ℝ) / 100 ≤ κ)) → ∃ k₀ : Fin n, (1 : ℝ) < ‖(d : ℂ) * ∫ t in (0 : ℝ)..1, ∏ j : Fin n, (1 - (t : ℂ) * (w j / w k₀))‖)) := by
  refine ⟨?_, ?_, ?_⟩
  · exact DualsmaleCoherenceProof.part1_identity
  · exact DualsmaleCoherenceProof.part2_ibp_bound
  · exact DualsmaleCoherenceProof.part3_coherence
