import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Inner006
import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Inner007

/-
SPDX-License-Identifier: Apache-2.0
Adapted from famininoo/singmaster-lean (commit d645e6b0d695ce6121d4e5594a84c00d60c6ecdd),
Apache-2.0, including ports of razeghi71/SingmasterBounds (6bbbb938, Copyright 2026
Mohammad Razeghi, Apache-2.0) and AlexKontorovich/PrimeNumberTheoremAnd (471f10c8,
Apache-2.0). Changes: packed and adapted for v4.36.0 and static guard compliance.
Prime Number Theorem and More by Alex Kontorovich, Terence Tao and contributors.
Original formalization and exposition include contributions by GPT-6.3 Astra.
The analytic estimate now uses the Lixiang Bombieri-Vinogradov project.
-/

section

namespace Singmaster

theorem blk_cs_sum (B J : Finset ℕ) (β γ : ℕ → ℂ) (u : ℕ → ℕ → ℂ) (G : ℝ)
    (hβ : ∀ m, ‖β m‖ ≤ 1) (hγ : ∀ k, ‖γ k‖ ≤ G) :
    ‖∑ m ∈ B, ∑ k ∈ J, β m * γ k * u m k‖ ^ 2 ≤
      B.card * G ^ 2 * ∑ k ∈ J, ∑ k' ∈ J, ‖∑ m ∈ B, u m k * (starRingEnd ℂ) (u m k')‖ := by
  set T : ℕ → ℂ := fun m => ∑ k ∈ J, γ k * u m k with hT
  have hS : ∑ m ∈ B, ∑ k ∈ J, β m * γ k * u m k = ∑ m ∈ B, β m * T m := by
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hT, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have h1 : ‖∑ m ∈ B, ∑ k ∈ J, β m * γ k * u m k‖ ≤ ∑ m ∈ B, ‖T m‖ := by
    rw [hS]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
    rw [norm_mul]
    calc ‖β m‖ * ‖T m‖ ≤ 1 * ‖T m‖ := mul_le_mul_of_nonneg_right (hβ m) (norm_nonneg _)
      _ = ‖T m‖ := one_mul _
  have h2 : (∑ m ∈ B, ‖T m‖) ^ 2 ≤ B.card * ∑ m ∈ B, ‖T m‖ ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have h3 : (((∑ m ∈ B, ‖T m‖ ^ 2 : ℝ)) : ℂ) =
      ∑ k ∈ J, ∑ k' ∈ J, γ k * (starRingEnd ℂ) (γ k') *
        ∑ m ∈ B, u m k * (starRingEnd ℂ) (u m k') := by
    push_cast
    have : ∀ m ∈ B, ((‖T m‖ : ℂ)) ^ 2 =
        ∑ k ∈ J, ∑ k' ∈ J, γ k * (starRingEnd ℂ) (γ k') *
          (u m k * (starRingEnd ℂ) (u m k')) := by
      intro m _
      have := Complex.mul_conj' (T m)
      rw [← this, hT, map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => ?_
      rw [map_mul]
      ring
    rw [Finset.sum_congr rfl this, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k' _ => ?_
    rw [Finset.mul_sum]
  have h4 : ∑ m ∈ B, ‖T m‖ ^ 2 ≤
      G ^ 2 * ∑ k ∈ J, ∑ k' ∈ J, ‖∑ m ∈ B, u m k * (starRingEnd ℂ) (u m k')‖ := by
    have h5 : ∑ m ∈ B, ‖T m‖ ^ 2 =
        ‖∑ k ∈ J, ∑ k' ∈ J, γ k * (starRingEnd ℂ) (γ k') *
          ∑ m ∈ B, u m k * (starRingEnd ℂ) (u m k')‖ := by
      rw [← h3, Complex.norm_real, Real.norm_of_nonneg]
      exact Finset.sum_nonneg fun m _ => sq_nonneg _
    rw [h5, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k' _ => ?_)
    rw [norm_mul, norm_mul, Complex.norm_conj]
    have hG : 0 ≤ G := (norm_nonneg _).trans (hγ 0)
    have : ‖γ k‖ * ‖γ k'‖ ≤ G ^ 2 := by
      rw [sq]
      exact mul_le_mul (hγ k) (hγ k') (norm_nonneg _) hG
    exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
  calc ‖∑ m ∈ B, ∑ k ∈ J, β m * γ k * u m k‖ ^ 2 ≤ (∑ m ∈ B, ‖T m‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ B.card * ∑ m ∈ B, ‖T m‖ ^ 2 := h2
    _ ≤ B.card * (G ^ 2 * ∑ k ∈ J, ∑ k' ∈ J, ‖∑ m ∈ B, u m k * (starRingEnd ℂ) (u m k')‖) :=
        mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _)
    _ = _ := by ring

set_option maxHeartbeats 1600000 in

theorem blockBound_of_pairBound {ε A c B C P₁ : ℝ} (hp : PairBound ε A c B C P₁) (hc : 0 < c)
    (hc2 : c ≤ 1 / 2) (hB : 0 ≤ B) (hA : 1 ≤ A) (hC : 1 ≤ C) :
    ∃ C₃ P₂ : ℝ, BlockBound ε A c B C₃ P₂ := by
  obtain ⟨P₀, hP₀⟩ := blk_log_rpow_le 100
  obtain ⟨P₀', hP₀'⟩ := blk_log_rpow_le (B * A + A)
  obtain ⟨P₂, hP₂⟩ := Filter.eventually_atTop.1
    ((Filter.eventually_ge_atTop (max (max P₀ P₀') (max P₁ 1))).and
      (Real.tendsto_log_atTop.eventually_ge_atTop 4))
  refine ⟨384 * C, P₂, ?_⟩
  intro P N M K j m₀ m₁ β γ hP hj2 hjl hN hM hF hK1 hK2 hKm hm₁ hβ hγ
  obtain ⟨hPmax, hlog4⟩ := hP₂ P hP
  have hPP₀ : P₀ ≤ P := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hPmax
  have hPP₀' : P₀' ≤ P := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hPmax
  have hPP₁ : P₁ ≤ P := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hPmax
  have hP1 : 1 ≤ P := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hPmax
  have hP0 : 0 < P := by linarith
  have hC0 : 0 ≤ C := by linarith
  set ℓ := Real.log P with hℓ
  set D := ℓ ^ (100 : ℝ) with hDdef
  set Y := P ^ (1 / 3 : ℝ) with hYdef
  have hℓ0 : 0 < ℓ := by linarith
  have hD4 : 4 ≤ D := by
    have : ℓ ^ (1 : ℝ) ≤ ℓ ^ (100 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    rw [Real.rpow_one] at this; linarith
  have hD0 : 0 < D := by linarith
  have hDY : D ≤ Y / 2 := hP₀ P hPP₀
  have hEY : ℓ ^ (B * A + A) ≤ Y / 2 := hP₀' P hPP₀'
  have hY0 : 0 < Y := Real.rpow_pos_of_pos hP0 _
  have hY3 : Y * Y * Y = P := by
    rw [hYdef, ← Real.rpow_add hP0, ← Real.rpow_add hP0]; norm_num
  have hY23 : P ^ (2 / 3 : ℝ) = Y * Y := by
    rw [hYdef, ← Real.rpow_add hP0]; norm_num
  have hY8 : 8 ≤ Y := by linarith
  have hKpos : 0 < K := lt_of_lt_of_le hY0 hK1
  have hK2' : K ≤ 2 * (Y * Y) := by rw [← hY23]; exact hK2
  set N₀ := P / K with hN₀
  have hN0pos : 0 < N₀ := by positivity
  have hKN : K * N₀ = P := by rw [hN₀]; field_simp
  have hN₀Y : Y / 2 ≤ N₀ := by
    rw [hN₀, le_div_iff₀ hKpos]
    have := mul_le_mul_of_nonneg_left hK2' hY0.le
    nlinarith
  have hKP : K ≤ P := by
    nlinarith [mul_nonneg (mul_nonneg hY0.le hY0.le) (sub_nonneg.2 (by linarith : (2 : ℝ) ≤ Y))]
  by_cases hm : m₁ ≤ m₀
  · rw [Finset.Ico_eq_empty_of_le hm]
    simp only [Finset.sum_empty, norm_zero]
    have h1 : 0 ≤ (1 + sizeF P N M j) ^ (-(c / 2)) := Real.rpow_nonneg (by linarith) _
    have h2 : 0 ≤ ℓ ^ (B * A) := Real.rpow_nonneg hℓ0.le _
    have h3 : 0 ≤ 1 / ℓ ^ (A / 2) := by positivity
    have h4 : 0 ≤ P / D := by positivity
    positivity
  push Not at hm
  set F := sizeF P N M j with hFdef
  have hF0 : 0 < F := by linarith
  have hkd : 1 ≤ K / D := by
    rw [le_div_iff₀ hD0]; linarith
  have hBcard : (((Finset.Ico m₀ m₁).card : ℕ) : ℝ) ≤ 2 * K / D := by
    rw [Nat.card_Ico, Nat.cast_sub hm.le]
    have h1 : K * (1 + 1 / D) = K + K / D := by field_simp
    have h2 : 2 * K / D = K / D + K / D := by ring
    linarith
  set x := P / (K * (1 + 1 / D)) with hx
  set y := (P + winLen P) / K with hy
  have hwin : winLen P = P / D := rfl
  have hx0 : 0 ≤ x := by positivity
  have hy0 : 0 ≤ y := by rw [hy, hwin]; positivity
  have hyN : y = N₀ * (1 + 1 / D) := by rw [hy, hwin, hN₀]; field_simp
  have hxN : N₀ * (1 - 1 / D) ≤ x := by
    have : x = N₀ * (1 / (1 + 1 / D)) := by rw [hx, hN₀]; field_simp
    rw [this]
    apply mul_le_mul_of_nonneg_left _ hN0pos.le
    rw [le_div_iff₀ (by positivity)]
    have h5 : (1 - 1 / D) * (1 + 1 / D) = 1 - (1 / D) ^ 2 := by ring
    rw [h5]
    linarith [sq_nonneg (1 / D)]
  set J := Finset.Icc ⌈x⌉₊ ⌊y⌋₊ with hJ
  have hND : 1 ≤ N₀ / D := by rw [le_div_iff₀ hD0]; linarith
  have hJcard : ((J.card : ℕ) : ℝ) ≤ 3 * N₀ / D := by
    rw [hJ, Nat.card_Icc]
    by_cases hab : ⌈x⌉₊ ≤ ⌊y⌋₊ + 1
    · rw [Nat.cast_sub hab]
      push_cast
      have h1 : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le hy0
      have h2 : x ≤ ⌈x⌉₊ := Nat.le_ceil x
      have h3 : N₀ * (1 / D) = N₀ / D := by ring
      have h4 : 3 * N₀ / D = 3 * (N₀ / D) := by ring
      nlinarith
    · push Not at hab
      rw [Nat.sub_eq_zero_of_le hab.le]
      simp only [Nat.cast_zero]
      positivity
  have hJN : ((J.card : ℕ) : ℝ) ≤ N₀ := by
    have : 3 * N₀ / D ≤ N₀ := by
      rw [div_le_iff₀ hD0]; nlinarith
    linarith
  set U : ℕ → ℕ → ℂ := fun m k =>
    if P ≤ (m : ℝ) * k ∧ (m : ℝ) * k ≤ P + winLen P then eC (phaseF N M j ((m : ℝ) * k)) else 0
    with hU
  set E := ℓ ^ (B * A) with hE
  set e := 1 / ℓ ^ A with he
  set Q := (1 + F) ^ (-c) with hQ
  have hE1 : 1 ≤ E := Real.one_le_rpow (by linarith) (by positivity)
  have hℓA : 0 < ℓ ^ A := Real.rpow_pos_of_pos hℓ0 _
  have he0 : 0 ≤ e := by positivity
  have hQ0 : 0 ≤ Q := Real.rpow_nonneg (by linarith) _
  have hpair : ∀ k ∈ J, ∀ k' ∈ J,
      ‖∑ m ∈ Finset.Ico m₀ m₁, U m k * (starRingEnd ℂ) (U m k')‖ ≤
        C * (K * (1 + F / 4 * (|(k : ℝ) - k'| / N₀)) ^ (-c) * E + K * e) := by
    intro k hk k' hk'
    have hka : x ≤ k := (Nat.le_ceil x).trans (by exact_mod_cast (Finset.mem_Icc.1 hk).1)
    have hkb : (k : ℝ) ≤ y := (Nat.le_floor_iff hy0).1 (Finset.mem_Icc.1 hk).2
    have hka' : x ≤ k' := (Nat.le_ceil x).trans (by exact_mod_cast (Finset.mem_Icc.1 hk').1)
    have hkb' : (k' : ℝ) ≤ y := (Nat.le_floor_iff hy0).1 (Finset.mem_Icc.1 hk').2
    have hsum : ∑ m ∈ Finset.Ico m₀ m₁, U m k * (starRingEnd ℂ) (U m k') =
        ∑ m ∈ (Finset.Icc ⌈(m₀ : ℝ)⌉₊ ⌊(m₁ : ℝ) - 1⌋₊).filter (fun m : ℕ =>
          P ≤ (m : ℝ) * k ∧ (m : ℝ) * k ≤ P + winLen P ∧
          P ≤ (m : ℝ) * k' ∧ (m : ℝ) * k' ≤ P + winLen P),
          eC (phaseF N M j ((m : ℝ) * k) - phaseF N M j ((m : ℝ) * k')) := by
      have hI : Finset.Ico m₀ m₁ = Finset.Icc ⌈(m₀ : ℝ)⌉₊ ⌊(m₁ : ℝ) - 1⌋₊ := by
        rw [Nat.ceil_natCast, Nat.floor_sub_one, Nat.floor_natCast]
        ext m; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
      rw [hI, Finset.sum_filter]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [hU]
      by_cases a1 : P ≤ (m : ℝ) * k <;> by_cases a2 : (m : ℝ) * k ≤ P + winLen P <;>
        by_cases a3 : P ≤ (m : ℝ) * k' <;> by_cases a4 : (m : ℝ) * k' ≤ P + winLen P <;>
        simp [a1, a2, a3, a4, eC_sub]
    rw [hsum]
    have := hp P N M K (m₀ : ℝ) ((m₁ : ℝ) - 1) j k k' hPP₁ hj2 hjl hN hM hK1 hKP hKm
      (by have : (m₀ : ℝ) + 1 ≤ m₁ := by exact_mod_cast hm
          linarith) hm₁ hka hkb hka' hkb'
    rw [he, mul_one_div]
    exact this
  have hrow : ∀ k ∈ J, ∑ k' ∈ J, ‖∑ m ∈ Finset.Ico m₀ m₁, U m k * (starRingEnd ℂ) (U m k')‖ ≤
      C * (K * E * (1 + 16 * N₀ * Q) + K * (J.card : ℝ) * e) := by
    intro k hk
    have hs : 0 < F / 4 / N₀ := by positivity
    have hdist := blk_sum_dist hs hc hc2 (a := ⌈x⌉₊) (b := ⌊y⌋₊) hk
    have hb2 := blk_sum_bound2 hF hN0pos (Nat.cast_nonneg J.card) hJN hc hc2
    have hsumt : ∑ k' ∈ J, (1 + F / 4 / N₀ * |(k : ℝ) - k'|) ^ (-c) ≤ 1 + 16 * N₀ * Q := by
      linarith
    have hCKE : 0 ≤ C * K * E := mul_nonneg (mul_nonneg hC0 hKpos.le) (by linarith)
    calc ∑ k' ∈ J, ‖∑ m ∈ Finset.Ico m₀ m₁, U m k * (starRingEnd ℂ) (U m k')‖
        ≤ ∑ k' ∈ J, (C * K * E * (1 + F / 4 / N₀ * |(k : ℝ) - k'|) ^ (-c) + C * K * e) := by
          refine Finset.sum_le_sum fun k' hk' => (hpair k hk k' hk').trans (le_of_eq ?_)
          have : F / 4 * (|(k : ℝ) - k'| / N₀) = F / 4 / N₀ * |(k : ℝ) - k'| := by ring
          rw [this]; ring
      _ = C * K * E * ∑ k' ∈ J, (1 + F / 4 / N₀ * |(k : ℝ) - k'|) ^ (-c) +
            J.card * (C * K * e) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      _ ≤ C * K * E * (1 + 16 * N₀ * Q) + J.card * (C * K * e) := by
          have := mul_le_mul_of_nonneg_left hsumt hCKE
          linarith
      _ = _ := by ring
  have htot : ∑ k ∈ J, ∑ k' ∈ J, ‖∑ m ∈ Finset.Ico m₀ m₁,
      U m k * (starRingEnd ℂ) (U m k')‖ ≤
      J.card * (C * (K * E * (1 + 16 * N₀ * Q) + K * (J.card : ℝ) * e)) := by
    calc _ ≤ ∑ k ∈ J, C * (K * E * (1 + 16 * N₀ * Q) + K * (J.card : ℝ) * e) :=
          Finset.sum_le_sum hrow
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hcs := blk_cs_sum (Finset.Ico m₀ m₁) J β γ U (2 * ℓ) hβ hγ
  have hX := hcs.trans (mul_le_mul_of_nonneg_left htot (by positivity))
  have hKE : K * E ≤ P * e := by
    rw [he, mul_one_div, le_div_iff₀ hℓA]
    have h1 : E * ℓ ^ A = ℓ ^ (B * A + A) := by rw [hE, ← Real.rpow_add hℓ0]
    calc K * E * ℓ ^ A = K * (E * ℓ ^ A) := by ring
      _ ≤ K * N₀ := by rw [h1]; exact mul_le_mul_of_nonneg_left (hEY.trans hN₀Y) hKpos.le
      _ = P := hKN
  have hfin := blk_alg hX hBcard (Nat.cast_nonneg _) hJcard hD4 hE1 he0 hKpos hN0pos hKN.symm
    hKE hQ0 hC
  have hQ' : ((1 + F) ^ (-(c / 2))) ^ 2 = Q := by
    rw [hQ, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    congr 1; push_cast; ring
  have hw2 : (1 / ℓ ^ (A / 2)) ^ 2 = e := by
    rw [he, div_pow, one_pow, ← Real.rpow_natCast, ← Real.rpow_mul hℓ0.le]
    congr 2; push_cast; ring
  set Q' := (1 + F) ^ (-(c / 2)) with hQ'def
  set w := 1 / ℓ ^ (A / 2) with hw
  have hQ'0 : 0 ≤ Q' := Real.rpow_nonneg (by linarith) _
  have hw0 : 0 ≤ w := by positivity
  have hZ : 0 ≤ (P / D) ^ 2 * ℓ ^ 2 := by positivity
  have hT0 : 0 ≤ 384 * C * (P / D) * ℓ * (Q' * E + w) := by
    have : 0 ≤ P / D := by positivity
    have : 0 ≤ Q' * E + w := add_nonneg (mul_nonneg hQ'0 (by linarith)) hw0
    positivity
  change ‖∑ m ∈ Finset.Ico m₀ m₁, ∑ k ∈ J, β m * γ k * U m k‖ ≤
    384 * C * (P / D) * ℓ * (Q' * E + w)
  rw [← sq_le_sq₀ (norm_nonneg _) hT0]
  have h1 : Q * E + e ≤ (Q' * E + w) ^ 2 := by
    have h2 : (Q' * E + w) ^ 2 = Q * E ^ 2 + 2 * (Q' * E * w) + e := by
      rw [← hQ', ← hw2]; ring
    have h3 : 0 ≤ Q' * E * w := mul_nonneg (mul_nonneg hQ'0 (by linarith)) hw0
    nlinarith [mul_nonneg (mul_nonneg hQ0 (by linarith : (0 : ℝ) ≤ E)) (sub_nonneg.2 hE1)]
  have h384 : 384 * C ≤ (384 * C) ^ 2 := by nlinarith
  calc _ ≤ 384 * C * ((P / D) ^ 2 * ℓ ^ 2 * (Q * E + e)) := hfin
    _ ≤ (384 * C) ^ 2 * ((P / D) ^ 2 * ℓ ^ 2 * (Q' * E + w) ^ 2) :=
        mul_le_mul h384 (mul_le_mul_of_nonneg_left h1 hZ) (by positivity) (by positivity)
    _ = _ := by ring

end Singmaster

end

section

namespace Singmaster

open ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta

theorem t2_vB_apply (P : ℝ) (m : ℕ) :
    vB P m = (μ m : ℝ) - if (m : ℝ) ≤ vY P then (μ m : ℝ) else 0 := by
  simp [vB, sub_eq_add_neg]

theorem t2_vB_eq_zero {P : ℝ} {m : ℕ} (h : (m : ℝ) ≤ vY P) : vB P m = 0 := by
  rw [t2_vB_apply]
  simp [h]

theorem t2_abs_vB_le (P : ℝ) (m : ℕ) : |vB P m| ≤ 1 := by
  have h : |(μ m : ℝ)| ≤ 1 := by
    have := (abs_moebius_le_one (n := m))
    exact_mod_cast this
  rw [t2_vB_apply]
  split_ifs
  · simp
  · simpa using h

theorem t2_vC_apply (P : ℝ) (k : ℕ) :
    vC P k = ∑ d ∈ k.divisors, if (d : ℝ) ≤ vY P then 0 else Λ d := by
  unfold vC
  rw [coe_zeta_mul_apply]
  simp only [sub_eq_add_neg, ArithmeticFunction.add_apply, ArithmeticFunction.neg_apply,
    truncLE_apply]
  refine Finset.sum_congr rfl fun d _ => ?_
  split_ifs <;> simp

theorem t2_vC_eq_zero {P : ℝ} {k : ℕ} (h : (k : ℝ) ≤ vY P) : vC P k = 0 := by
  rw [t2_vC_apply]
  refine Finset.sum_eq_zero fun d hd => ?_
  have hdk : d ≤ k := Nat.divisor_le hd
  have hd' : (d : ℝ) ≤ vY P := le_trans (by exact_mod_cast hdk) h
  simp [hd']

theorem t2_vC_nonneg (P : ℝ) (k : ℕ) : 0 ≤ vC P k := by
  rw [t2_vC_apply]
  refine Finset.sum_nonneg fun d _ => ?_
  split_ifs
  · exact le_rfl
  · exact vonMangoldt_nonneg

theorem t2_vC_le (P : ℝ) (k : ℕ) : vC P k ≤ Real.log k := by
  rw [t2_vC_apply, ← vonMangoldt_sum]
  refine Finset.sum_le_sum fun d _ => ?_
  split_ifs
  · exact vonMangoldt_nonneg
  · exact le_rfl

noncomputable def t2_G (P N M : ℝ) (j : ℕ) (β γ : ℕ → ℂ) (m k : ℕ) : ℂ :=
  β m * γ k * (if P ≤ (m : ℝ) * k ∧ (m : ℝ) * k ≤ P + winLen P then
    eC (phaseF N M j ((m : ℝ) * k)) else 0)

theorem t2_G_eq_zero {P N M : ℝ} {j : ℕ} {β γ : ℕ → ℂ} {m k : ℕ}
    (h : ¬ (P ≤ (m : ℝ) * k ∧ (m : ℝ) * k ≤ P + winLen P)) : t2_G P N M j β γ m k = 0 := by
  simp [t2_G, h]

theorem t2_inner_eq {P N M K : ℝ} {j m : ℕ} {β γ : ℕ → ℂ} (hP : 1 ≤ P) (hK : 1 ≤ K)
    (hKm : K ≤ m) (hmK : (m : ℝ) ≤ K * (1 + 1 / Real.log P ^ (100 : ℝ))) :
    ∑ k ∈ Finset.Icc 1 ⌊P + winLen P⌋₊, t2_G P N M j β γ m k =
      ∑ k ∈ Finset.Icc ⌈P / (K * (1 + 1 / Real.log P ^ (100 : ℝ)))⌉₊ ⌊(P + winLen P) / K⌋₊,
        t2_G P N M j β γ m k := by
  have hL := winLen_nonneg hP
  have hδ : 0 ≤ 1 / Real.log P ^ (100 : ℝ) :=
    div_nonneg zero_le_one (Real.rpow_nonneg (Real.log_nonneg hP) _)
  have hK0 : 0 < K := by linarith
  have hKδ : 0 < K * (1 + 1 / Real.log P ^ (100 : ℝ)) := by positivity
  symm
  refine Finset.sum_subset ?_ ?_
  · intro k hk
    rw [Finset.mem_Icc] at hk ⊢
    refine ⟨?_, ?_⟩
    · refine le_trans (Nat.one_le_iff_ne_zero.2 ?_) hk.1
      have : 0 < P / (K * (1 + 1 / Real.log P ^ (100 : ℝ))) := by positivity
      exact (Nat.ceil_pos.2 this).ne'
    · refine le_trans hk.2 (Nat.floor_le_floor ?_)
      exact div_le_self (by linarith) hK
  · intro k _ hk
    refine t2_G_eq_zero fun ⟨h1, h2⟩ => hk ?_
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    rw [Finset.mem_Icc]
    refine ⟨Nat.ceil_le.2 ?_, Nat.le_floor ?_⟩
    · rw [div_le_iff₀ hKδ]
      calc P ≤ (m : ℝ) * k := h1
        _ ≤ K * (1 + 1 / Real.log P ^ (100 : ℝ)) * k := by gcongr
        _ = _ := by ring
    · rw [le_div_iff₀ hK0]
      calc (k : ℝ) * K ≤ k * m := by gcongr
        _ = m * k := by ring
        _ ≤ _ := h2

theorem t2_sum_Ico_telescope (a : ℕ → ℕ) (ha : Monotone a) (f : ℕ → ℂ) (n : ℕ) :
    ∑ m ∈ Finset.Ico (a 0) (a n), f m =
      ∑ r ∈ Finset.range n, ∑ m ∈ Finset.Ico (a r) (a (r + 1)), f m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    exact (Finset.sum_Ico_consecutive f (ha (Nat.zero_le n)) (ha n.le_succ)).symm

noncomputable def t2_beta (P : ℝ) (m : ℕ) : ℂ := ((vB P m : ℝ) : ℂ)

noncomputable def t2_gamma (P : ℝ) (k : ℕ) : ℂ :=
  if (k : ℝ) ≤ P + winLen P then ((vC P k : ℝ) : ℂ) else 0

noncomputable def t2_K (P : ℝ) (r : ℕ) : ℝ := vY P * (1 + 1 / Real.log P ^ (100 : ℝ)) ^ r

theorem t2_K_succ (P : ℝ) (r : ℕ) :
    t2_K P (r + 1) = t2_K P r * (1 + 1 / Real.log P ^ (100 : ℝ)) := by
  unfold t2_K; ring

theorem t2_vY_pos {P : ℝ} (hP : 0 < P) : 0 < vY P := Real.rpow_pos_of_pos hP _

theorem t2_vY_one_le {P : ℝ} (hP : 1 ≤ P) : 1 ≤ vY P :=
  Real.one_le_rpow hP (by norm_num)

theorem t2_vY_mul_vY {P : ℝ} (hP : 0 < P) : vY P * vY P = P ^ (2 / 3 : ℝ) := by
  unfold vY
  rw [← Real.rpow_add hP]; norm_num

theorem t2_vY_mul_rpow {P : ℝ} (hP : 0 < P) : P ^ (2 / 3 : ℝ) * vY P = P := by
  unfold vY
  rw [← Real.rpow_add hP]; norm_num

theorem t2_K_nonneg {P : ℝ} (hP : 1 ≤ P) (r : ℕ) : 0 ≤ t2_K P r := by
  have hδ : 0 ≤ 1 / Real.log P ^ (100 : ℝ) :=
    div_nonneg zero_le_one (Real.rpow_nonneg (Real.log_nonneg hP) _)
  have := t2_vY_pos (lt_of_lt_of_le zero_lt_one hP)
  unfold t2_K; positivity

theorem t2_K_mono {P : ℝ} (hP : 1 ≤ P) : Monotone (t2_K P) := by
  have hδ : 0 ≤ 1 / Real.log P ^ (100 : ℝ) :=
    div_nonneg zero_le_one (Real.rpow_nonneg (Real.log_nonneg hP) _)
  intro r s hrs
  have := t2_vY_pos (lt_of_lt_of_le zero_lt_one hP)
  unfold t2_K
  gcongr
  linarith

theorem t2_vY_le_K {P : ℝ} (hP : 1 ≤ P) (r : ℕ) : vY P ≤ t2_K P r := by
  have h := t2_K_mono hP (Nat.zero_le r)
  simpa [t2_K] using h

theorem t2_G_low {P N M : ℝ} {j m k : ℕ} (h : (m : ℝ) ≤ vY P) :
    t2_G P N M j (t2_beta P) (t2_gamma P) m k = 0 := by
  simp [t2_G, t2_beta, t2_vB_eq_zero h]

theorem t2_one_le_log {P : ℝ} (hP : 3 ≤ P) : 1 ≤ Real.log P := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  linarith [Real.exp_one_lt_d9]

theorem t2_winLen_le {P : ℝ} (hP : 3 ≤ P) : winLen P ≤ P :=
  div_le_self (by linarith) (Real.one_le_rpow (t2_one_le_log hP) (by norm_num))

theorem t2_G_high {P N M : ℝ} {j m k : ℕ} (hP : 3 ≤ P) (h : 2 * P ^ (2 / 3 : ℝ) ≤ m) :
    t2_G P N M j (t2_beta P) (t2_gamma P) m k = 0 := by
  have hL := winLen_nonneg (show 1 ≤ P by linarith)
  have hLP := t2_winLen_le hP
  by_cases hind : P ≤ (m : ℝ) * k ∧ (m : ℝ) * k ≤ P + winLen P
  swap
  · exact t2_G_eq_zero hind
  by_cases hk : (k : ℝ) ≤ vY P
  · have : t2_gamma P k = 0 := by
      unfold t2_gamma
      split_ifs
      · rw [t2_vC_eq_zero hk]; simp
      · rfl
    simp [t2_G, this]
  · exfalso
    rw [not_le] at hk
    have hq : 0 < P ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
    have h1 := t2_vY_mul_rpow (show 0 < P by linarith)
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have : 2 * P ^ (2 / 3 : ℝ) * k ≤ m * k := by gcongr
    nlinarith [hind.2]

theorem t2_G_out {P N M : ℝ} {j m k : ℕ} (hP : 3 ≤ P) (hm : ⌊P + winLen P⌋₊ < m) (hk : 1 ≤ k) :
    t2_G P N M j (t2_beta P) (t2_gamma P) m k = 0 := by
  have hL := winLen_nonneg (show 1 ≤ P by linarith)
  refine t2_G_eq_zero fun ⟨_, h2⟩ => ?_
  have h1 : P + winLen P < ⌊P + winLen P⌋₊ + 1 := Nat.lt_floor_add_one _
  have h3 : ((⌊P + winLen P⌋₊ : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast hm
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  nlinarith

theorem t2_winSum_eq_blocks {P N M : ℝ} {j : ℕ} (hP : 3 ≤ P) {R : ℕ}
    (hR : 2 * P ^ (2 / 3 : ℝ) ≤ t2_K P R) :
    winSum P N M j (vB P * vC P) =
      ∑ r ∈ Finset.range R, ∑ m ∈ Finset.Ico ⌈t2_K P r⌉₊ ⌈t2_K P (r + 1)⌉₊,
        ∑ k ∈ Finset.Icc ⌈P / (t2_K P r * (1 + 1 / Real.log P ^ (100 : ℝ)))⌉₊
          ⌊(P + winLen P) / t2_K P r⌋₊,
        t2_G P N M j (t2_beta P) (t2_gamma P) m k := by
  have hP1 : 1 ≤ P := by linarith
  set b := ⌊P + winLen P⌋₊ with hb
  rw [winSum_mul hP1]
  have h1 : ∑ m ∈ Finset.Icc 1 b, ∑ k ∈ Finset.Icc 1 b, ((vB P m * vC P k : ℝ) : ℂ) *
      (if P ≤ (m : ℝ) * k ∧ (m : ℝ) * k ≤ P + winLen P then
        eC (phaseF N M j ((m : ℝ) * k)) else 0) =
      ∑ m ∈ Finset.Icc 1 b, ∑ k ∈ Finset.Icc 1 b, t2_G P N M j (t2_beta P) (t2_gamma P) m k := by
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k hk => ?_
    have hkb : (k : ℝ) ≤ P + winLen P :=
      le_trans (Nat.floor_le (by linarith [winLen_nonneg hP1])
        |> fun h => le_trans (by exact_mod_cast (Finset.mem_Icc.1 hk).2) h) le_rfl
    simp [t2_G, t2_beta, t2_gamma, hkb]
  rw [h1]
  set F : ℕ → ℂ := fun m => ∑ k ∈ Finset.Icc 1 b,
    t2_G P N M j (t2_beta P) (t2_gamma P) m k with hF
  have hmono : Monotone (fun r => ⌈t2_K P r⌉₊) := fun r s h => Nat.ceil_mono (t2_K_mono hP1 h)
  have hy0 : 0 < vY P := t2_vY_pos (by linarith)
  have hFlow : ∀ m, m < ⌈t2_K P 0⌉₊ → F m = 0 := by
    intro m hm
    have : (m : ℝ) < t2_K P 0 := Nat.lt_ceil.1 hm
    simp only [t2_K, pow_zero, mul_one] at this
    exact Finset.sum_eq_zero fun k _ => t2_G_low this.le
  have hFhigh : ∀ m, ⌈t2_K P R⌉₊ ≤ m → F m = 0 := by
    intro m hm
    have : t2_K P R ≤ m := le_trans (Nat.le_ceil _) (by exact_mod_cast hm)
    exact Finset.sum_eq_zero fun k _ => t2_G_high hP (le_trans hR this)
  have hFout : ∀ m, m ∉ Finset.Icc 1 b → F m = 0 := by
    intro m hm
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hm
    rcases hm with hm | hm
    · have : m = 0 := by omega
      subst this
      exact Finset.sum_eq_zero fun k _ => t2_G_low (by simpa using hy0.le)
    · exact Finset.sum_eq_zero fun k hk => t2_G_out hP hm (Finset.mem_Icc.1 hk).1
  have hmain : ∑ m ∈ Finset.Icc 1 b, F m = ∑ m ∈ Finset.Ico ⌈t2_K P 0⌉₊ ⌈t2_K P R⌉₊, F m := by
    have e1 : ∑ m ∈ Finset.Icc 1 b ∩ Finset.Ico ⌈t2_K P 0⌉₊ ⌈t2_K P R⌉₊, F m =
        ∑ m ∈ Finset.Icc 1 b, F m := by
      refine Finset.sum_subset Finset.inter_subset_left fun m hm hn => ?_
      rw [Finset.mem_inter, not_and, Finset.mem_Ico, not_and_or, not_le, not_lt] at hn
      rcases hn hm with h | h
      · exact hFlow m h
      · exact hFhigh m h
    have e2 : ∑ m ∈ Finset.Icc 1 b ∩ Finset.Ico ⌈t2_K P 0⌉₊ ⌈t2_K P R⌉₊, F m =
        ∑ m ∈ Finset.Ico ⌈t2_K P 0⌉₊ ⌈t2_K P R⌉₊, F m := by
      refine Finset.sum_subset Finset.inter_subset_right fun m hm hn => ?_
      refine hFout m fun h => hn (Finset.mem_inter.2 ⟨h, hm⟩)
    rw [← e1, e2]
  rw [hmain, t2_sum_Ico_telescope (fun r => ⌈t2_K P r⌉₊) hmono F R]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun m hm => ?_
  rw [Finset.mem_Ico] at hm
  have hK1 : 1 ≤ t2_K P r := le_trans (t2_vY_one_le hP1) (t2_vY_le_K hP1 r)
  have hKm : t2_K P r ≤ m := le_trans (Nat.le_ceil _) (by exact_mod_cast hm.1)
  have hmK : (m : ℝ) ≤ t2_K P r * (1 + 1 / Real.log P ^ (100 : ℝ)) := by
    rw [← t2_K_succ]
    have h1 : ((m : ℕ) : ℝ) + 1 ≤ ⌈t2_K P (r + 1)⌉₊ := by exact_mod_cast hm.2
    have h2 := Nat.ceil_lt_add_one (t2_K_nonneg hP1 (r + 1))
    linarith
  exact t2_inner_eq hP1 hK1 hKm hmK

theorem t2_exists_R {P : ℝ} (hP : 3 ≤ P) : ∃ R : ℕ, 2 * P ^ (2 / 3 : ℝ) ≤ t2_K P R := by
  have hP1 : 1 ≤ P := by linarith
  have hD : 0 < Real.log P ^ (100 : ℝ) :=
    Real.rpow_pos_of_pos (by linarith [t2_one_le_log hP]) _
  have hy := t2_vY_pos (show 0 < P by linarith)
  have h1 : (1 : ℝ) < 1 + 1 / Real.log P ^ (100 : ℝ) := by
    have : 0 < 1 / Real.log P ^ (100 : ℝ) := by positivity
    linarith
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 * P ^ (2 / 3 : ℝ) / vY P) h1
  refine ⟨n, ?_⟩
  rw [div_lt_iff₀ hy] at hn
  unfold t2_K
  linarith

theorem t2_R_bound {P : ℝ} (hP : 3 ≤ P) {R : ℕ}
    (hmin : ∀ r < R, t2_K P r < 2 * P ^ (2 / 3 : ℝ)) :
    (R : ℝ) ≤ 4 * Real.log P * Real.log P ^ (100 : ℝ) := by
  have hl := t2_one_le_log hP
  have hD1 : 1 ≤ Real.log P ^ (100 : ℝ) := Real.one_le_rpow hl (by norm_num)
  have hlD : 1 ≤ Real.log P * Real.log P ^ (100 : ℝ) := by nlinarith
  rcases Nat.eq_zero_or_pos R with h0 | hpos
  · subst h0
    simp only [Nat.cast_zero]
    positivity
  obtain ⟨R', rfl⟩ : ∃ R', R = R' + 1 := ⟨R - 1, by omega⟩
  have h1 := hmin R' (Nat.lt_succ_self R')
  have hP0 : 0 < P := by linarith
  have hy := t2_vY_pos hP0
  have hq := t2_vY_mul_vY hP0
  set D := Real.log P ^ (100 : ℝ) with hDdef
  set δ : ℝ := 1 / D with hδdef
  have hD0 : 0 < D := by linarith
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by rw [hδdef, div_le_one hD0]; exact hD1
  have h2 : (1 + δ) ^ R' < 2 * vY P := by
    unfold t2_K at h1
    rw [← hq] at h1
    have : vY P * (1 + δ) ^ R' < vY P * (2 * vY P) := by linarith
    exact lt_of_mul_lt_mul_left this hy.le
  have h3 : (R' : ℝ) * Real.log (1 + δ) ≤ Real.log 2 + Real.log P / 3 := by
    rw [← Real.log_pow]
    refine le_trans (Real.log_le_log (by positivity) h2.le) ?_
    rw [Real.log_mul (by norm_num) hy.ne']
    unfold vY
    rw [Real.log_rpow hP0]
    linarith
  have h4 : δ / 2 ≤ Real.log (1 + δ) := by
    have := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + δ by positivity)
    have h5 : 1 - (1 + δ)⁻¹ = δ / (1 + δ) := by field_simp; ring
    rw [h5] at this
    refine le_trans ?_ this
    exact div_le_div_of_nonneg_left hδ0.le (by positivity) (by linarith)
  have h6 : (R' : ℝ) * (δ / 2) ≤ 4 / 3 * Real.log P := by
    have := Real.log_two_lt_d9
    calc (R' : ℝ) * (δ / 2) ≤ R' * Real.log (1 + δ) := by gcongr
      _ ≤ _ := h3
      _ ≤ _ := by linarith
  have h7 : (R' : ℝ) = R' * (δ / 2) * (2 * D) := by
    rw [hδdef]; field_simp
  have h8 : (R' : ℝ) ≤ 4 / 3 * Real.log P * (2 * D) := by
    rw [h7]; gcongr
  push_cast
  nlinarith

theorem t2_norm_gamma_le {P : ℝ} (hP : 3 ≤ P) (k : ℕ) :
    ‖t2_gamma P k‖ ≤ 2 * Real.log P := by
  have hl := t2_one_le_log hP
  have hP0 : 0 < P := by linarith
  unfold t2_gamma
  split_ifs with h
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (t2_vC_nonneg P k)]
    refine le_trans (t2_vC_le P k) ?_
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      simp
      linarith
    · have hk' : (0 : ℝ) < k := by exact_mod_cast hk
      have h1 := Real.log_le_log hk' h
      have h2 : Real.log (P + winLen P) ≤ Real.log (2 * P) :=
        Real.log_le_log (by linarith [winLen_nonneg (show 1 ≤ P by linarith)])
          (by linarith [t2_winLen_le hP])
      rw [Real.log_mul (by norm_num) hP0.ne'] at h2
      have := Real.log_two_lt_d9
      linarith
  · simp
    linarith

theorem t2_norm_beta_le (P : ℝ) (m : ℕ) : ‖t2_beta P m‖ ≤ 1 := by
  unfold t2_beta
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact t2_abs_vB_le P m

theorem typeII_of_blockBound {ε A c B C₃ P₂ : ℝ} (hc : 0 < c) (hB : 0 ≤ B) (hA : 1 ≤ A)
    (hbl : BlockBound ε A c B C₃ P₂) :
    ∃ C' P₃ : ℝ, 0 ≤ C' ∧ ∀ (P N M : ℝ) (j : ℕ), max P₂ P₃ ≤ P → 2 ≤ j →
      (j : ℝ) ≤ Real.log P ^ (1 / 2 : ℝ) →
      |N| ≤ Real.exp (Real.log P ^ (3 / 2 - ε)) → |M| ≤ Real.exp (Real.log P ^ (3 / 2 - ε)) →
      1 ≤ sizeF P N M j →
      ‖winSum P N M j (vB P * vC P)‖ ≤
        C' * P * Real.log P ^ 3 *
          ((1 + sizeF P N M j) ^ (-(c / 2)) * Real.log P ^ (B * A) +
            1 / Real.log P ^ (A / 2)) := by
  have _ := hc
  have _ := hB
  have _ := hA
  refine ⟨4 * |C₃|, 3, by positivity, ?_⟩
  intro P N M j hP hj2 hj hN hM hF
  have hP3 : 3 ≤ P := le_trans (le_max_right _ _) hP
  have hP2 : P₂ ≤ P := le_trans (le_max_left _ _) hP
  have hP1 : 1 ≤ P := by linarith
  have hP0 : 0 < P := by linarith
  have hl := t2_one_le_log hP3
  have hD1 : 1 ≤ Real.log P ^ (100 : ℝ) := Real.one_le_rpow hl (by norm_num)
  classical
  have hex := t2_exists_R hP3
  set R := Nat.find hex with hRdef
  have hR : 2 * P ^ (2 / 3 : ℝ) ≤ t2_K P R := Nat.find_spec hex
  have hmin : ∀ r < R, t2_K P r < 2 * P ^ (2 / 3 : ℝ) := fun r hr => not_le.1 (Nat.find_min hex hr)
  have hRb := t2_R_bound hP3 hmin
  set ℓ := Real.log P with hℓ
  set D := ℓ ^ (100 : ℝ) with hD
  set E : ℝ := (1 + sizeF P N M j) ^ (-(c / 2)) * ℓ ^ (B * A) + 1 / ℓ ^ (A / 2) with hE
  have hE0 : 0 ≤ E := by
    have h1 : 0 ≤ 1 + sizeF P N M j := by linarith
    have h2 : 0 ≤ ℓ := by linarith
    positivity
  rw [t2_winSum_eq_blocks hP3 hR]
  have hblock : ∀ r ∈ Finset.range R,
      ‖∑ m ∈ Finset.Ico ⌈t2_K P r⌉₊ ⌈t2_K P (r + 1)⌉₊,
        ∑ k ∈ Finset.Icc ⌈P / (t2_K P r * (1 + 1 / ℓ ^ (100 : ℝ)))⌉₊
          ⌊(P + winLen P) / t2_K P r⌋₊,
        t2_G P N M j (t2_beta P) (t2_gamma P) m k‖ ≤ C₃ * (P / D) * ℓ * E := by
    intro r hr
    have hr' := Finset.mem_range.1 hr
    refine hbl P N M (t2_K P r) j ⌈t2_K P r⌉₊ ⌈t2_K P (r + 1)⌉₊ (t2_beta P) (t2_gamma P)
      hP2 hj2 hj hN hM hF (t2_vY_le_K hP1 r) (hmin r hr').le (Nat.le_ceil _) ?_
      (t2_norm_beta_le P) (t2_norm_gamma_le hP3)
    have h2 := Nat.ceil_lt_add_one (t2_K_nonneg hP1 (r + 1))
    rw [← t2_K_succ]
    linarith
  calc ‖∑ r ∈ Finset.range R, ∑ m ∈ Finset.Ico ⌈t2_K P r⌉₊ ⌈t2_K P (r + 1)⌉₊,
        ∑ k ∈ Finset.Icc ⌈P / (t2_K P r * (1 + 1 / ℓ ^ (100 : ℝ)))⌉₊
          ⌊(P + winLen P) / t2_K P r⌋₊,
        t2_G P N M j (t2_beta P) (t2_gamma P) m k‖
      ≤ ∑ r ∈ Finset.range R, C₃ * (P / D) * ℓ * E :=
        le_trans (norm_sum_le _ _) (Finset.sum_le_sum hblock)
    _ = R * (C₃ * (P / D) * ℓ * E) := by simp
    _ ≤ R * (|C₃| * (P / D) * ℓ * E) := by
        have : 0 ≤ P / D * ℓ * E := by
          have : 0 ≤ ℓ := by linarith
          have : 0 < D := by linarith
          positivity
        have h2 : C₃ * (P / D) * ℓ * E ≤ |C₃| * (P / D) * ℓ * E := by
          have := mul_le_mul_of_nonneg_right (le_abs_self C₃) this
          linarith
        exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg R)
    _ ≤ (4 * ℓ * D) * (|C₃| * (P / D) * ℓ * E) := by
        refine mul_le_mul_of_nonneg_right hRb ?_
        have : 0 ≤ ℓ := by linarith
        have : 0 < D := by linarith
        positivity
    _ = 4 * |C₃| * P * ℓ ^ 2 * E := by
        have : D ≠ 0 := by linarith
        field_simp
    _ ≤ 4 * |C₃| * P * ℓ ^ 3 * E := by
        have h0 : 0 ≤ 4 * |C₃| * P * E := by positivity
        have h1 : 0 ≤ ℓ ^ 2 * (ℓ - 1) := mul_nonneg (by positivity) (by linarith)
        nlinarith [mul_nonneg h0 h1]

end Singmaster

end

section

namespace Singmaster

open ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta

theorem norm_eC_sub_le (x y : ℝ) : ‖eC x - eC y‖ ≤ 2 * Real.pi * |x - y| := by
  have h : eC x - eC y =
      eC y * (Complex.exp (Complex.I * ((2 * Real.pi * (x - y) : ℝ) : ℂ)) - 1) := by
    simp only [eC]
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [h, norm_mul, norm_eC, one_mul]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]

theorem winSum_vaughan {P : ℝ} (hP : 1 < P) (N M : ℝ) (j : ℕ) :
    winSum P N M j Λ = winSum P N M j (vT1 P) - winSum P N M j (vA P * (ζ : ArithmeticFunction ℝ)) +
      winSum P N M j (vB P * vC P) := by
  unfold winSum
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn' := ((mem_intWindow hP.le).1 hn).1
  have hy : vY P < n := by
    refine lt_of_lt_of_le ?_ hn'
    calc vY P = P ^ (1 / 3 : ℝ) := rfl
      _ < P ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hP (by norm_num)
      _ = P := Real.rpow_one P
  have hv := vonMangoldt_eq_vaughan (vY P) (vY P) hy
  have e1 : (vA P * (ζ : ArithmeticFunction ℝ)) n =
      (truncLE (μ : ArithmeticFunction ℝ) (vY P) * (ζ : ArithmeticFunction ℝ) *
        truncLE Λ (vY P)) n := by
    unfold vA
    rw [mul_right_comm]
  have e2 : (vB P * vC P) n = (((μ : ArithmeticFunction ℝ) - truncLE (μ : ArithmeticFunction ℝ)
      (vY P)) * (ζ : ArithmeticFunction ℝ) * (Λ - truncLE Λ (vY P))) n := by
    unfold vB vC
    rw [mul_assoc]
  rw [e1, e2, vT1]
  rw [hv]
  push_cast
  ring

theorem decay_aux {ℓ F T γ B A A₂ a : ℝ} (n : ℕ) (hℓ : 1 ≤ ℓ) (hγ : 0 < γ) (hF : ℓ ^ T ≤ F)
    (hn : (n : ℝ) + A₂ ≤ a) (hT : (n : ℝ) + B * A + A₂ ≤ γ * T) :
    ℓ ^ n * ((1 + F) ^ (-γ) * ℓ ^ (B * A) + 1 / ℓ ^ a) ≤ 2 / ℓ ^ A₂ := by
  have hℓ0 : 0 < ℓ := by linarith
  have h2 : ℓ ^ (n : ℕ) = ℓ ^ (n : ℝ) := (Real.rpow_natCast ℓ n).symm
  have hpos : 0 < ℓ ^ T := Real.rpow_pos_of_pos hℓ0 T
  have h1 : (1 + F) ^ (-γ) ≤ (ℓ ^ T) ^ (-γ) :=
    Real.rpow_le_rpow_of_nonpos hpos (by linarith) (by linarith)
  have e1 : ℓ ^ n * ((1 + F) ^ (-γ) * ℓ ^ (B * A)) ≤ 1 / ℓ ^ A₂ := by
    calc ℓ ^ n * ((1 + F) ^ (-γ) * ℓ ^ (B * A))
        ≤ ℓ ^ (n : ℝ) * ((ℓ ^ T) ^ (-γ) * ℓ ^ (B * A)) := by
          rw [h2]
          gcongr
      _ = ℓ ^ ((n : ℝ) + (T * (-γ) + B * A)) := by
          rw [← Real.rpow_mul hℓ0.le, ← Real.rpow_add hℓ0, ← Real.rpow_add hℓ0]
      _ ≤ ℓ ^ (-A₂) := Real.rpow_le_rpow_of_exponent_le hℓ (by nlinarith)
      _ = 1 / ℓ ^ A₂ := by rw [Real.rpow_neg hℓ0.le, one_div]
  have e2 : ℓ ^ n * (1 / ℓ ^ a) ≤ 1 / ℓ ^ A₂ := by
    calc ℓ ^ n * (1 / ℓ ^ a) = ℓ ^ ((n : ℝ) + (-a)) := by
          rw [h2, Real.rpow_add hℓ0, Real.rpow_neg hℓ0.le, one_div, mul_comm, mul_comm]
      _ ≤ ℓ ^ (-A₂) := Real.rpow_le_rpow_of_exponent_le hℓ (by linarith)
      _ = 1 / ℓ ^ A₂ := by rw [Real.rpow_neg hℓ0.le, one_div]
  calc ℓ ^ n * ((1 + F) ^ (-γ) * ℓ ^ (B * A) + 1 / ℓ ^ a)
      = ℓ ^ n * ((1 + F) ^ (-γ) * ℓ ^ (B * A)) + ℓ ^ n * (1 / ℓ ^ a) := by ring
    _ ≤ 1 / ℓ ^ A₂ + 1 / ℓ ^ A₂ := add_le_add e1 e2
    _ = 2 / ℓ ^ A₂ := by ring

theorem lambda_estimate (hX : ExpSumIntegersEstimate) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {A₂ : ℝ} (hA₂ : 1 ≤ A₂) :
    ∃ C P₁ : ℝ, ∀ (P N M : ℝ) (j : ℕ), P₁ ≤ P → 2 ≤ j →
      (j : ℝ) ≤ Real.log P ^ (1 / 2 : ℝ) →
      |N| ≤ Real.exp (Real.log P ^ (3 / 2 - ε)) → |M| ≤ Real.exp (Real.log P ^ (3 / 2 - ε)) →
      ‖winSum P N M j Λ - phaseInt P N M j‖ ≤ C * P / Real.log P ^ A₂ := by
  obtain ⟨c, hc, hc2, B, hB, H⟩ := intSumBound_of_expSum hX
  obtain ⟨C, P₁, hC1, hP₁, h⟩ := H ε hε0 hε1 (2 * A₂ + 8) (by linarith)
  have hA1 : (1 : ℝ) ≤ 2 * A₂ + 8 := by linarith
  obtain ⟨C₁, Q₁, hC₁, hT1⟩ := typeI_zeta h (by linarith) hB.le hA1
  obtain ⟨C₂, Q₂, hC₂, hT2⟩ := typeI_log h (by linarith) hB.le hA1
  obtain ⟨R₁, hpair⟩ := pairBound_of_intSum h (by linarith) hc.le
  obtain ⟨C₃, R₂, hbl⟩ := blockBound_of_pairBound hpair hc hc2 hB.le hA1 hC1
  obtain ⟨C₄, Q₃, hC₄, hT3⟩ := typeII_of_blockBound hc hB.le hA1 hbl
  obtain ⟨T₀, C₀, S₀, hT₀, hC₀, hosc⟩ := bigF_integral A₂
  set T : ℝ := max T₀ (2 * (B * (2 * A₂ + 8) + A₂ + 3) / c) with hT
  have hT0 : 0 ≤ T := le_trans hT₀ (le_max_left _ _)
  obtain ⟨Cs, S₁, hCs, hsm⟩ := smallF T A₂ hT0 (by linarith)
  refine ⟨max Cs (2 * (C₁ + C₂ + C₄) + C₀),
    max (max (max P₁ Q₁) (max Q₂ Q₃)) (max (max R₂ S₀) (max S₁ (Real.exp 1))), ?_⟩
  intro P N M j hP hj2 hj hN hM
  have hP1 : P₁ ≤ P := by
    refine le_trans ?_ hP
    exact (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hPQ₁ : max P₁ Q₁ ≤ P := le_trans (le_max_left _ _) ((le_max_left _ _).trans hP)
  have hPQ₂ : max P₁ Q₂ ≤ P := by
    refine max_le hP1 ?_
    exact (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hP))
  have hPQ₃ : max R₂ Q₃ ≤ P := by
    refine max_le ?_ ?_
    · exact (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hP))
    · exact (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hP))
  have hPQ₁' : max P₁ Q₁ ≤ P := hPQ₁
  have hPQ₂' : max P₁ Q₂ ≤ P := hPQ₂
  have hPQ₃' : max R₂ Q₃ ≤ P := hPQ₃
  have hPS₀ : S₀ ≤ P :=
    (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hP))
  have hPS₁ : S₁ ≤ P :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hP))
  have hPe : Real.exp 1 ≤ P :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hP))
  have he1 : (1 : ℝ) < Real.exp 1 := by
    have := Real.add_one_lt_exp (one_ne_zero (α := ℝ))
    linarith
  have hP0 : 1 < P := lt_of_lt_of_le he1 hPe
  have hℓ1 : 1 ≤ Real.log P := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    exact hPe
  have hℓ0 : 0 < Real.log P := by linarith
  have hnn : 0 ≤ P / Real.log P ^ A₂ := div_nonneg (by linarith) (Real.rpow_nonneg hℓ0.le _)
  by_cases hF : sizeF P N M j ≤ Real.log P ^ T
  · have := hsm P N M j hPS₁ (by omega) hj hF
    refine this.trans ?_
    rw [mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hnn
  · have hFT : Real.log P ^ T ≤ sizeF P N M j := (not_le.1 hF).le
    have hF1 : 1 ≤ sizeF P N M j :=
      le_trans (Real.one_le_rpow hℓ1 hT0) hFT
    have hI : ‖phaseInt P N M j‖ ≤ C₀ * P / Real.log P ^ A₂ := by
      refine hosc P N M j hPS₀ hj2 hj ?_
      exact le_trans (Real.rpow_le_rpow_of_exponent_le hℓ1 (le_max_left _ _)) hFT
    have h1 := hT1 P N M j hPQ₁' hj2 hj hN hM
    have h2 := hT2 P N M j hPQ₂' hj2 hj hN hM
    have h3 := hT3 P N M j hPQ₃' hj2 hj hN hM hF1
    have hTc1 : (2 : ℕ) + B * (2 * A₂ + 8) + A₂ ≤ c * T := by
      have : 2 * (B * (2 * A₂ + 8) + A₂ + 3) / c ≤ T := le_max_right _ _
      rw [div_le_iff₀ hc] at this
      push_cast
      nlinarith [mul_pos hB (by linarith : (0 : ℝ) < 2 * A₂ + 8)]
    have hTc2 : (3 : ℕ) + B * (2 * A₂ + 8) + A₂ ≤ c / 2 * T := by
      have : 2 * (B * (2 * A₂ + 8) + A₂ + 3) / c ≤ T := le_max_right _ _
      rw [div_le_iff₀ hc] at this
      push_cast
      nlinarith
    have d1 := decay_aux (B := B) (A := 2 * A₂ + 8) (A₂ := A₂) (a := 2 * A₂ + 8) 2 hℓ1 hc hFT
      (by push_cast; linarith) hTc1
    have d2 := decay_aux (B := B) (A := 2 * A₂ + 8) (A₂ := A₂) (a := (2 * A₂ + 8) / 2) 3 hℓ1
      (by linarith) hFT (by push_cast; linarith) hTc2
    have hpow2 : Real.log P ^ 2 = Real.log P ^ (2 : ℕ) := rfl
    have hdec := winSum_vaughan hP0 N M j
    have b1 : ‖winSum P N M j (vT1 P)‖ ≤ C₂ * P * (2 / Real.log P ^ A₂) :=
      h2.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left d1 (by positivity))
    have b2 : ‖winSum P N M j (vA P * (ζ : ArithmeticFunction ℝ))‖ ≤
        C₁ * P * (2 / Real.log P ^ A₂) :=
      h1.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left d1 (by positivity))
    have b3 : ‖winSum P N M j (vB P * vC P)‖ ≤ C₄ * P * (2 / Real.log P ^ A₂) :=
      h3.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left d2 (by positivity))
    calc ‖winSum P N M j Λ - phaseInt P N M j‖
        ≤ ‖winSum P N M j (vT1 P)‖ + ‖winSum P N M j (vA P * (ζ : ArithmeticFunction ℝ))‖ +
          ‖winSum P N M j (vB P * vC P)‖ + ‖phaseInt P N M j‖ := by
          rw [hdec]
          refine (norm_sub_le _ _).trans ?_
          gcongr
          exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ C₂ * P * (2 / Real.log P ^ A₂) + C₁ * P * (2 / Real.log P ^ A₂) +
          C₄ * P * (2 / Real.log P ^ A₂) + C₀ * P / Real.log P ^ A₂ := by gcongr
      _ = (2 * (C₁ + C₂ + C₄) + C₀) * P / Real.log P ^ A₂ := by ring
      _ ≤ max Cs (2 * (C₁ + C₂ + C₄) + C₀) * P / Real.log P ^ A₂ := by
          rw [mul_div_assoc, mul_div_assoc]
          exact mul_le_mul_of_nonneg_right (le_max_right _ _) hnn

theorem ev_aux {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → 4 ≤ x ∧
      2 * Real.exp (x ^ (3 / 2 - ε)) ≤ Real.exp (x ^ (3 / 2 - ε / 2)) ∧
      4 * Real.pi * Real.exp (x ^ (3 / 2 - ε) - x ^ (3 / 2 : ℝ)) ≤ 1 / (2 * x ^ (99 : ℝ)) := by
  have ht : Filter.Tendsto (fun x : ℝ => x ^ (99 : ℝ) * Real.exp (-(x ^ (3 / 2 : ℝ) / 2)))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun x : ℝ => x ^ (3 / 2 : ℝ) / 2) Filter.atTop Filter.atTop :=
      Filter.Tendsto.atTop_div_const (by norm_num) (tendsto_rpow_atTop (by norm_num))
    have h2 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 66).comp h1
    have h3 := h2.const_mul (2 ^ 66 : ℝ)
    rw [mul_zero] at h3
    refine h3.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
    simp only [Function.comp_apply]
    have h99 : (x ^ (3 / 2 : ℝ)) ^ (66 : ℕ) = x ^ (99 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
      norm_num
    rw [div_pow, h99]
    field_simp
  have hpos : (0 : ℝ) < 1 / (8 * Real.pi) := by positivity
  obtain ⟨x₁, hx₁⟩ := Filter.eventually_atTop.1 (ht.eventually (gt_mem_nhds hpos))
  refine ⟨max (max 4 (2 ^ (2 / ε))) x₁, fun x hx => ?_⟩
  have hx4 : 4 ≤ x := (le_max_left _ _).trans ((le_max_left _ _).trans hx)
  have hx2 : (2 : ℝ) ^ (2 / ε) ≤ x := (le_max_right _ _).trans ((le_max_left _ _).trans hx)
  have hx1 : x₁ ≤ x := (le_max_right _ _).trans hx
  have hx0 : 0 < x := by linarith
  have hxε : (2 : ℝ) ≤ x ^ (ε / 2) := by
    calc (2 : ℝ) = ((2 : ℝ) ^ (2 / ε)) ^ (ε / 2) := by
          rw [← Real.rpow_mul (by norm_num)]
          rw [show 2 / ε * (ε / 2) = 1 by field_simp, Real.rpow_one]
      _ ≤ x ^ (ε / 2) := Real.rpow_le_rpow (by positivity) hx2 (by positivity)
  have hxε' : (2 : ℝ) ≤ x ^ ε := by
    calc (2 : ℝ) ≤ x ^ (ε / 2) := hxε
      _ ≤ x ^ ε := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hs : x ^ (3 / 2 - ε / 2) = x ^ (3 / 2 - ε) * x ^ (ε / 2) := by
    rw [← Real.rpow_add hx0]; ring_nf
  have hhalf : (2 : ℝ) ≤ x ^ (1 / 2 : ℝ) := by
    calc (2 : ℝ) = (4 : ℝ) ^ (1 / 2 : ℝ) := by
          rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ x ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by norm_num) hx4 (by norm_num)
  have h32 : (2 : ℝ) ≤ x ^ (3 / 2 - ε) := by
    refine hhalf.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
  refine ⟨hx4, ?_, ?_⟩
  · calc 2 * Real.exp (x ^ (3 / 2 - ε)) ≤ Real.exp 2 * Real.exp (x ^ (3 / 2 - ε)) := by
          gcongr
          have := Real.add_one_le_exp (2 : ℝ)
          have h3 : (1 : ℝ) + 2 ≤ Real.exp 2 := by linarith
          have := Real.add_one_le_exp (1 : ℝ)
          nlinarith [Real.exp_pos 1, Real.exp_add 1 1]
      _ = Real.exp (2 + x ^ (3 / 2 - ε)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (x ^ (3 / 2 - ε / 2)) := by
          apply Real.exp_le_exp.2
          rw [hs]
          nlinarith
  · have h1 : x ^ (3 / 2 - ε) ≤ x ^ (3 / 2 : ℝ) / 2 := by
      have : x ^ (3 / 2 : ℝ) = x ^ (3 / 2 - ε) * x ^ ε := by
        rw [← Real.rpow_add hx0]; ring_nf
      rw [this]
      have : 0 ≤ x ^ (3 / 2 - ε) := Real.rpow_nonneg hx0.le _
      nlinarith
    have h2 := hx₁ x hx1
    have h99 : 0 < x ^ (99 : ℝ) := Real.rpow_pos_of_pos hx0 _
    calc 4 * Real.pi * Real.exp (x ^ (3 / 2 - ε) - x ^ (3 / 2 : ℝ))
        ≤ 4 * Real.pi * Real.exp (-(x ^ (3 / 2 : ℝ) / 2)) := by
          gcongr
          linarith
      _ ≤ 1 / (2 * x ^ (99 : ℝ)) := by
          rw [le_div_iff₀ (by positivity)]
          have h3 : x ^ (99 : ℝ) * Real.exp (-(x ^ (3 / 2 : ℝ) / 2)) < 1 / (8 * Real.pi) := h2
          rw [lt_div_iff₀ (by positivity)] at h3
          nlinarith

theorem phaseF_continuousOn (N M : ℝ) (j : ℕ) {P : ℝ} (hP : 0 < P) :
    ContinuousOn (phaseF N M j) (Set.Ici P) := by
  unfold phaseF
  refine ContinuousOn.add (continuousOn_const.div continuousOn_id fun t ht =>
    (lt_of_lt_of_le hP ht).ne') (continuousOn_const.div (continuousOn_id.pow j) fun t ht => ?_)
  exact pow_ne_zero _ (lt_of_lt_of_le hP ht).ne'

theorem avg_perturb {P : ℝ} (hP : 1 < P) {u v : ℝ → ℝ} (hu : ContinuousOn u (Set.Ici P))
    (hv : ContinuousOn v (Set.Ici P)) {η : ℝ}
    (hη : ∀ t, P ≤ t → t ≤ P + winLen P → |u t - v t| ≤ η) :
    ‖(((primeWindow P).card : ℂ)⁻¹ * ∑ p ∈ primeWindow P, eC (u p) -
        ((winLen P : ℝ) : ℂ)⁻¹ * ∫ t in P..(P + winLen P), eC (u t)) -
      (((primeWindow P).card : ℂ)⁻¹ * ∑ p ∈ primeWindow P, eC (v p) -
        ((winLen P : ℝ) : ℂ)⁻¹ * ∫ t in P..(P + winLen P), eC (v t))‖ ≤ 4 * Real.pi * η := by
  have hL0 : 0 ≤ winLen P := winLen_nonneg hP.le
  have hℓ : 0 < Real.log P := Real.log_pos hP
  have hLpos : 0 < winLen P := div_pos (by linarith) (Real.rpow_pos_of_pos hℓ _)
  have hη0 : 0 ≤ η := (abs_nonneg _).trans (hη P le_rfl (by linarith))
  have hpt : ∀ t, P ≤ t → t ≤ P + winLen P → ‖eC (u t) - eC (v t)‖ ≤ 2 * Real.pi * η :=
    fun t h1 h2 => (norm_eC_sub_le _ _).trans
      (mul_le_mul_of_nonneg_left (hη t h1 h2) (by positivity))
  have hsum : ‖((primeWindow P).card : ℂ)⁻¹ * ∑ p ∈ primeWindow P, eC (u p) -
      ((primeWindow P).card : ℂ)⁻¹ * ∑ p ∈ primeWindow P, eC (v p)‖ ≤ 2 * Real.pi * η := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
    have h1 : ‖∑ p ∈ primeWindow P, (eC (u p) - eC (v p))‖ ≤
        (primeWindow P).card * (2 * Real.pi * η) := by
      refine (norm_sum_le _ _).trans ?_
      have h2 : ∑ p ∈ primeWindow P, ‖eC (u p) - eC (v p)‖ ≤
          ∑ p ∈ primeWindow P, (2 * Real.pi * η) := by
        refine Finset.sum_le_sum fun p hp => hpt p ?_ ?_
        · exact ((mem_intWindow hP.le).1 (Finset.mem_filter.1 hp).1).1
        · exact ((mem_intWindow hP.le).1 (Finset.mem_filter.1 hp).1).2
      rw [Finset.sum_const, nsmul_eq_mul] at h2
      exact h2
    rcases Nat.eq_zero_or_pos (primeWindow P).card with h0 | h0
    · simp only [h0, CharP.cast_eq_zero, inv_zero, Finset.sum_sub_distrib, zero_mul, ge_iff_le]
      positivity
    · have : (0 : ℝ) < (primeWindow P).card := by exact_mod_cast h0
      calc ((primeWindow P).card : ℝ)⁻¹ * ‖∑ p ∈ primeWindow P, (eC (u p) - eC (v p))‖
          ≤ ((primeWindow P).card : ℝ)⁻¹ * ((primeWindow P).card * (2 * Real.pi * η)) := by
            gcongr
        _ = 2 * Real.pi * η := by field_simp
  have hcont : ∀ w : ℝ → ℝ, ContinuousOn w (Set.Ici P) →
      IntervalIntegrable (fun t => eC (w t)) MeasureTheory.volume P (P + winLen P) := by
    intro w hw
    refine ContinuousOn.intervalIntegrable ?_
    refine (continuous_eC.comp_continuousOn hw).mono ?_
    rw [Set.uIcc_of_le (by linarith)]
    intro t ht
    exact ht.1
  have hint : ‖(((winLen P : ℝ) : ℂ)⁻¹ * ∫ t in P..(P + winLen P), eC (u t)) -
      (((winLen P : ℝ) : ℂ)⁻¹ * ∫ t in P..(P + winLen P), eC (v t))‖ ≤ 2 * Real.pi * η := by
    rw [← mul_sub, ← intervalIntegral.integral_sub (hcont u hu) (hcont v hv), norm_mul,
      norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hLpos]
    have h1 : ‖∫ t in P..(P + winLen P), (eC (u t) - eC (v t))‖ ≤
        2 * Real.pi * η * |P + winLen P - P| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
      rw [Set.uIoc_of_le (by linarith)] at ht
      exact hpt t ht.1.le ht.2
    rw [show P + winLen P - P = winLen P by ring, abs_of_pos hLpos] at h1
    calc (winLen P)⁻¹ * ‖∫ t in P..(P + winLen P), (eC (u t) - eC (v t))‖
        ≤ (winLen P)⁻¹ * (2 * Real.pi * η * winLen P) := by gcongr
      _ = 2 * Real.pi * η := by field_simp
  calc _ = ‖(((primeWindow P).card : ℂ)⁻¹ * ∑ p ∈ primeWindow P, eC (u p) -
        ((primeWindow P).card : ℂ)⁻¹ * ∑ p ∈ primeWindow P, eC (v p)) -
      ((((winLen P : ℝ) : ℂ)⁻¹ * ∫ t in P..(P + winLen P), eC (u t)) -
        (((winLen P : ℝ) : ℂ)⁻¹ * ∫ t in P..(P + winLen P), eC (v t)))‖ := by
        congr 1; ring
    _ ≤ _ := (norm_sub_le _ _).trans (by linarith)

theorem primeEquidistribution_of_expSum (hX : ExpSumIntegersEstimate) :
    PrimeEquidistribution := by
  intro ε hε0 hε1
  obtain ⟨C, P₁, h⟩ := lambda_estimate hX (ε := ε / 2) (by linarith) (by linarith)
    (A₂ := 202) (by norm_num)
  obtain ⟨P₂, havg⟩ := avg_of_lambda C
  obtain ⟨x₀, hx₀⟩ := ev_aux hε0 hε1
  refine ⟨max (max P₁ P₂) (Real.exp x₀), fun P N M j hP hj1 hN hM => ?_⟩
  have hP1 : P₁ ≤ P := (le_max_left _ _).trans ((le_max_left _ _).trans hP)
  have hP2 : P₂ ≤ P := (le_max_right _ _).trans ((le_max_left _ _).trans hP)
  have hPx : Real.exp x₀ ≤ P := (le_max_right _ _).trans hP
  have hPpos : 0 < P := lt_of_lt_of_le (Real.exp_pos _) hPx
  have hx : x₀ ≤ Real.log P := (Real.le_log_iff_exp_le hPpos).2 hPx
  obtain ⟨hℓ4, hE1, hE2⟩ := hx₀ _ hx
  have hℓ1 : 1 ≤ Real.log P := by linarith
  have hP1' : 1 < P := (Real.log_pos_iff hPpos.le).1 (by linarith)
  have hℓ0 : 0 < Real.log P := by linarith
  have hsq : (2 : ℝ) ≤ Real.log P ^ (1 / 2 : ℝ) := by
    calc (2 : ℝ) = (4 : ℝ) ^ (1 / 2 : ℝ) := by
          rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ Real.log P ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by norm_num) hℓ4 (by norm_num)
  have hmono : Real.exp (Real.log P ^ (3 / 2 - ε)) ≤ Real.exp (Real.log P ^ (3 / 2 - ε / 2)) :=
    Real.exp_le_exp.2 (Real.rpow_le_rpow_of_exponent_le hℓ1 (by linarith))

  have hcount : ‖∑ n ∈ intWindow P, ((Λ n : ℝ) : ℂ) - ((winLen P : ℝ) : ℂ)‖ ≤
      C * P / Real.log P ^ (202 : ℝ) := by
    have h0 := h P 0 0 2 hP1 le_rfl (by simpa using hsq) (by simpa using (Real.exp_pos _).le)
      (by simpa using (Real.exp_pos _).le)
    have e1 : ∀ t : ℝ, eC (phaseF 0 0 2 t) = 1 := fun t => by simp [phaseF, eC]
    have e2 : winSum P 0 0 2 Λ = ∑ n ∈ intWindow P, ((Λ n : ℝ) : ℂ) := by
      simp only [winSum, e1, mul_one]
    have e3 : phaseInt P 0 0 2 = ((winLen P : ℝ) : ℂ) := by
      simp only [phaseInt, e1, intervalIntegral.integral_const]
      simp
    rwa [e2, e3] at h0

  have core : ∀ (N' M' : ℝ) (j' : ℕ), 2 ≤ j' → (j' : ℝ) ≤ Real.log P ^ (1 / 2 : ℝ) →
      |N'| ≤ Real.exp (Real.log P ^ (3 / 2 - ε / 2)) →
      |M'| ≤ Real.exp (Real.log P ^ (3 / 2 - ε / 2)) →
      ‖((primeWindow P).card : ℂ)⁻¹ * ∑ p ∈ primeWindow P, eC (phaseF N' M' j' p) -
        ((winLen P : ℝ) : ℂ)⁻¹ * ∫ t in P..(P + winLen P), eC (phaseF N' M' j' t)‖ ≤
        1 / (2 * Real.log P ^ (99 : ℝ)) := by
    intro N' M' j' hj' hjs hN' hM'
    exact havg P (phaseF N' M' j') hP2 (h P N' M' j' hP1 hj' hjs hN' hM') hcount
  have hP0 := hP1'
  change ‖((primeWindow P).card : ℂ)⁻¹ * ∑ p ∈ primeWindow P, eC (phaseF N M j p) -
      ((winLen P : ℝ) : ℂ)⁻¹ * ∫ t in P..(P + winLen P), eC (phaseF N M j t)‖ ≤
      1 / Real.log P ^ (99 : ℝ)
  have hhalf : 1 / (2 * Real.log P ^ (99 : ℝ)) + 1 / (2 * Real.log P ^ (99 : ℝ)) =
      1 / Real.log P ^ (99 : ℝ) := by
    have : 0 < Real.log P ^ (99 : ℝ) := Real.rpow_pos_of_pos hℓ0 _
    field_simp
    ring
  have hnn : 0 ≤ 1 / (2 * Real.log P ^ (99 : ℝ)) := by positivity
  by_cases hj2 : j = 1
  ·
    subst hj2
    have heq : phaseF N M 1 = phaseF (N + M) 0 2 := by
      funext t
      simp only [phaseF]
      ring
    rw [heq]
    refine (core (N + M) 0 2 le_rfl (by simpa using hsq) ?_
      (by simpa using (Real.exp_pos _).le)).trans ?_
    · calc |N + M| ≤ |N| + |M| := abs_add_le _ _
        _ ≤ 2 * Real.exp (Real.log P ^ (3 / 2 - ε)) := by linarith
        _ ≤ _ := hE1
    · linarith [hhalf, hnn]
  · have hj2' : 2 ≤ j := by omega
    by_cases hjs : (j : ℝ) ≤ Real.log P ^ (1 / 2 : ℝ)
    · exact (core N M j hj2' hjs (hN.trans hmono) (hM.trans hmono)).trans (by linarith [hhalf, hnn])
    · push Not at hjs

      set η : ℝ := Real.exp (Real.log P ^ (3 / 2 - ε) - Real.log P ^ (3 / 2 : ℝ)) with hη
      have hpt : ∀ t : ℝ, P ≤ t → t ≤ P + winLen P →
          |phaseF N M j t - phaseF N 0 2 t| ≤ η := by
        intro t ht _
        have ht0 : 0 < t := by linarith
        have e1 : phaseF N M j t - phaseF N 0 2 t = M / t ^ j := by
          simp only [phaseF]
          ring
        rw [e1, abs_div, abs_of_pos (pow_pos ht0 j)]
        have hPj : Real.exp ((j : ℝ) * Real.log P) = P ^ j := by
          rw [Real.exp_nat_mul, Real.exp_log hPpos]
        have h1 : Real.log P ^ (3 / 2 : ℝ) ≤ (j : ℝ) * Real.log P := by
          calc Real.log P ^ (3 / 2 : ℝ) = Real.log P ^ (1 / 2 : ℝ) * Real.log P := by
                rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add hℓ0, Real.rpow_one]
            _ ≤ (j : ℝ) * Real.log P := by gcongr
        calc |M| / t ^ j ≤ |M| / P ^ j :=
              div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos hPpos j)
                (pow_le_pow_left₀ hPpos.le ht j)
          _ ≤ Real.exp (Real.log P ^ (3 / 2 - ε)) / Real.exp ((j : ℝ) * Real.log P) := by
              rw [hPj]
              exact div_le_div_of_nonneg_right hM (pow_pos hPpos j).le
          _ = Real.exp (Real.log P ^ (3 / 2 - ε) - (j : ℝ) * Real.log P) := by
              rw [Real.exp_sub]
          _ ≤ η := Real.exp_le_exp.2 (by linarith)
      have hpert := avg_perturb (u := phaseF N M j) (v := phaseF N 0 2) hP1'
        (phaseF_continuousOn N M j hPpos) (phaseF_continuousOn N 0 2 hPpos) hpt
      have hc := core N 0 2 le_rfl (by simpa using hsq) (hN.trans hmono)
        (by simpa using (Real.exp_pos _).le)
      have hηle : 4 * Real.pi * η ≤ 1 / (2 * Real.log P ^ (99 : ℝ)) := hE2
      have key : ∀ Du Dv : ℂ, ‖Du - Dv‖ ≤ 4 * Real.pi * η →
          ‖Dv‖ ≤ 1 / (2 * Real.log P ^ (99 : ℝ)) → ‖Du‖ ≤ 1 / Real.log P ^ (99 : ℝ) := by
        intro Du Dv h1 h2
        have h3 := norm_sub_norm_le Du Dv
        linarith [hhalf, hηle]
      exact key _ _ hpert hc

end Singmaster

end
