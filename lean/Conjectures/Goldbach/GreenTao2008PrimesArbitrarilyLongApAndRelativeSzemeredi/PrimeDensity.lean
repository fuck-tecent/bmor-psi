import Conjectures.Goldbach.GreenTao2008PrimesArbitrarilyLongApAndRelativeSzemeredi.SelbergWeights

namespace GreenTao
noncomputable section
open Finset BigOperators

private lemma blk8_card_filter_prime_Icc (X : ℕ) :
    ((Finset.Icc 1 X).filter Nat.Prime).card = Nat.primeCounting X := by
  have hset : (Finset.Icc 1 X).filter Nat.Prime = (Finset.range (X + 1)).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
    constructor
    · rintro ⟨⟨_, hpX⟩, hp⟩
      exact ⟨by omega, hp⟩
    · rintro ⟨hpX, hp⟩
      exact ⟨⟨hp.one_le, by omega⟩, hp⟩
  rw [hset, ← Nat.count_eq_card_filter_range]
  rfl

private lemma blk8_log_le_rpow_div {y α : ℝ} (hy : 0 < y) (hα : 0 < α) :
    Real.log y ≤ y ^ α / α := by
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hy α)
  rw [Real.log_rpow hy] at h1
  rw [le_div_iff₀ hα]
  linarith

private lemma blk8_gtExpo_ge_four (k : ℕ) (hk : 3 ≤ k) : 4 ≤ gtExpo k := by
  unfold gtExpo
  have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
  nlinarith

private lemma blk8_one_le_gtR (k N : ℕ) (hN : 1 ≤ N) : 1 ≤ gtR k N := by
  unfold gtR
  refine Nat.le_floor ?_
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hE : (0 : ℝ) ≤ (1 : ℝ) / (gtExpo k : ℝ) := by positivity
  exact_mod_cast Real.one_le_rpow hN1 hE

private lemma blk8_gtR_le_self (k N : ℕ) (hk : 3 ≤ k) (hN : 1 ≤ N) : gtR k N ≤ N := by
  have hE4 : 4 ≤ gtExpo k := blk8_gtExpo_ge_four k hk
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hexp : (1 : ℝ) / (gtExpo k : ℝ) ≤ 1 := by
    rw [div_le_one (by exact_mod_cast (show 0 < gtExpo k by omega))]
    exact_mod_cast (show 1 ≤ gtExpo k by omega)
  have hrpow : (N : ℝ) ^ ((1 : ℝ) / (gtExpo k : ℝ)) ≤ (N : ℝ) := by
    calc (N : ℝ) ^ ((1 : ℝ) / (gtExpo k : ℝ))
        ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 hexp
      _ = (N : ℝ) := Real.rpow_one (N : ℝ)
  have hfl : ((gtR k N : ℕ) : ℝ) ≤ (N : ℝ) :=
    (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg N) _)).trans hrpow
  exact_mod_cast hfl

private lemma blk8_pigeonhole_residue {W : ℕ} (hW : 0 < W) (S : Finset ℕ)
    (hcop : ∀ p ∈ S, Nat.Coprime p W) :
    ∃ b : ℕ, b < W ∧ Nat.Coprime b W ∧
      (S.card : ℝ) / (W.totient : ℝ) ≤ ((S.filter (fun p => p % W = b)).card : ℝ) := by
  set U := (Finset.range W).filter (fun b => Nat.Coprime b W) with hU
  have hU_card : U.card = W.totient := by
    rw [hU, Nat.totient]
    congr 1
    ext b
    simp only [Finset.mem_filter, Nat.coprime_comm]
  have hφ_pos : 0 < W.totient := Nat.totient_pos.mpr hW
  have hU_ne : U.Nonempty := Finset.card_pos.mp (by omega)
  have hmaps : ∀ p ∈ S, p % W ∈ U := by
    intro p hp
    rw [hU, Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.mod_lt p hW, ?_⟩
    rw [Nat.coprime_iff_gcd_eq_one]
    have h1 : Nat.gcd W p = 1 := (hcop p hp).symm.gcd_eq_one
    rw [Nat.gcd_rec W p] at h1
    exact h1
  have hsum_nat : S.card = ∑ b ∈ U, (S.filter (fun p => p % W = b)).card :=
    Finset.card_eq_sum_card_fiberwise hmaps
  have hsum : (S.card : ℝ) = ∑ b ∈ U, ((S.filter (fun p => p % W = b)).card : ℝ) := by
    exact_mod_cast hsum_nat
  have hex : ∃ b ∈ U, (S.card : ℝ) / (W.totient : ℝ) ≤
      ((S.filter (fun p => p % W = b)).card : ℝ) := by
    by_contra hcon
    push Not at hcon
    have hlt : ∑ b ∈ U, ((S.filter (fun p => p % W = b)).card : ℝ) <
        ∑ _b ∈ U, (S.card : ℝ) / (W.totient : ℝ) :=
      Finset.sum_lt_sum_of_nonempty hU_ne hcon
    rw [Finset.sum_const, nsmul_eq_mul, hU_card, ← hsum] at hlt
    have hφR : (W.totient : ℝ) ≠ 0 := by exact_mod_cast hφ_pos.ne'
    rw [mul_div_cancel₀ _ hφR] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨b, hbU, hb_le⟩ := hex
  rw [hU, Finset.mem_filter, Finset.mem_range] at hbU
  exact ⟨b, hbU.1, hbU.2, hb_le⟩

private lemma blk8_fiber_le_window (k : ℕ) (A : ℕ → Prop) [DecidablePred A]
    (w N b X : ℕ) (hW : 0 < gtW w) (hN : 2 * X / gtW w < N)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p ≤ X ∧ A p ∧ gtR k N < p ∧ p % gtW w = b) :
    S.card ≤ (gtWindow k A w N b).card := by
  let f : ℕ → ℕ := fun p => p / gtW w
  have hinj : Set.InjOn f (S : Set ℕ) := by
    intro p hp q hq heq
    have hp' := (hS p (Finset.mem_coe.mp hp)).2.2.2
    have hq' := (hS q (Finset.mem_coe.mp hq)).2.2.2
    dsimp only [f] at heq
    calc p = gtW w * (p / gtW w) + p % gtW w := (Nat.div_add_mod p (gtW w)).symm
      _ = gtW w * (q / gtW w) + q % gtW w := by rw [heq, hp', hq']
      _ = q := Nat.div_add_mod q (gtW w)
  have hsub : S.image f ⊆ gtWindow k A w N b := by
    intro n hn
    obtain ⟨p, hpS, rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨hpX, hpA, hpR, hpmod⟩ := hS p hpS
    have hEq : gtW w * (p / gtW w) + b = p := by
      rw [← hpmod]
      exact Nat.div_add_mod p (gtW w)
    have hWn : gtW w * (p / gtW w) ≤ X := by omega
    have h2nW : 2 * (p / gtW w) * gtW w ≤ 2 * X := by linarith
    have h2n : 2 * (p / gtW w) < N :=
      lt_of_le_of_lt ((Nat.le_div_iff_mul_le hW).mpr h2nW) hN
    simp only [gtWindow, Finset.mem_filter, Finset.mem_range]
    dsimp only [f]
    exact ⟨by omega, h2n, hEq.symm ▸ hpA, hEq.symm ▸ hpR⟩
  calc S.card = (S.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (gtWindow k A w N b).card := Finset.card_le_card hsub

private lemma blk8_selbergG_pow_lt (k W N : ℕ) (hk : 3 ≤ k) (hNp : N.Prime)
    (C₀ c : ℝ) (hC₀ : 0 ≤ C₀) (hc : 0 < c)
    (hGle : selbergG W (gtR k N) ≤ Real.log ((gtR k N : ℕ) : ℝ) + C₀)
    (hN_big : ((2 * (k : ℝ) + C₀) ^ k / c) ^ 2 < (N : ℝ)) :
    selbergG W (gtR k N) ^ k < c * (N : ℝ) := by
  have hN1 : 1 ≤ N := hNp.one_le
  have hR1 : 1 ≤ gtR k N := blk8_one_le_gtR k N hN1
  have hRN : gtR k N ≤ N := blk8_gtR_le_self k N hk hN1
  have hlog_le : Real.log ((gtR k N : ℕ) : ℝ) ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by exact_mod_cast hR1) (by exact_mod_cast hRN)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNp.pos
  have hN1R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  set α : ℝ := (1 : ℝ) / (2 * (k : ℝ)) with hα
  have hαpos : 0 < α := by positivity
  have hlogN : Real.log (N : ℝ) ≤ (2 * (k : ℝ)) * (N : ℝ) ^ α := by
    have h := blk8_log_le_rpow_div hNpos hαpos
    have hrew : (N : ℝ) ^ α / α = (2 * (k : ℝ)) * (N : ℝ) ^ α := by
      rw [hα, div_div_eq_mul_div, div_one, mul_comm]
    linarith
  have hNrpow_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ α := Real.one_le_rpow hN1R hαpos.le
  have hC₀_le : C₀ ≤ C₀ * (N : ℝ) ^ α := by nlinarith
  have hG_le : selbergG W (gtR k N) ≤ (2 * (k : ℝ) + C₀) * (N : ℝ) ^ α := by
    linarith
  have hGpow : selbergG W (gtR k N) ^ k ≤
      (2 * (k : ℝ) + C₀) ^ k * ((N : ℝ) ^ α) ^ k := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (selbergG_nonneg W (gtR k N)) hG_le k
  have hNrpow_pow : ((N : ℝ) ^ α) ^ k = Real.sqrt (N : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N), hα]
    have hexp : (1 : ℝ) / (2 * (k : ℝ)) * (k : ℝ) = (1 : ℝ) / 2 := by
      field_simp [hkpos.ne']
    rw [hexp, ← Real.sqrt_eq_rpow]
  rw [hNrpow_pow] at hGpow
  set B : ℝ := (2 * (k : ℝ) + C₀) ^ k / c with hB
  have hBnn : 0 ≤ B := by positivity
  have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
  have hsq_eq : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt (Nat.cast_nonneg N)
  have hB_lt : B < Real.sqrt (N : ℝ) := by nlinarith
  have hcoeff_lt : (2 * (k : ℝ) + C₀) ^ k < c * Real.sqrt (N : ℝ) := by
    have hmul := mul_lt_mul_of_pos_left hB_lt hc
    rw [hB, mul_div_cancel₀ _ hc.ne'] at hmul
    exact hmul
  have hfinal : (2 * (k : ℝ) + C₀) ^ k * Real.sqrt (N : ℝ) < c * (N : ℝ) := by
    have hmul := mul_lt_mul_of_pos_right hcoeff_lt hsqrt_pos
    have hrew : c * Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = c * (N : ℝ) := by
      rw [mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg N)]
    linarith
  exact lt_of_le_of_lt hGpow hfinal

private lemma blk8_selbergG_lower (k w N X : ℕ) (hk : 3 ≤ k) (hNp : N.Prime) (hX4 : 4 ≤ X)
    (C_W : ℝ)
    (happrox : ∀ u : ℕ, 1 ≤ u →
      |selbergG (gtW w) u - (((gtW w).totient : ℝ) / (gtW w : ℝ)) * Real.log (u : ℝ)| ≤ C_W)
    (hNW : (X : ℝ) / (gtW w : ℝ) < (N : ℝ))
    (hlog1 : 2 * (Real.log (gtW w : ℝ) + (gtExpo k : ℝ) * Real.log 2) ≤ Real.log (X : ℝ))
    (hlog2 : 4 * (gtExpo k : ℝ) * C_W * ((gtW w : ℝ) / ((gtW w).totient : ℝ)) ≤ Real.log (X : ℝ)) :
    (((gtW w).totient : ℝ) / (gtW w : ℝ)) * (1 / (4 * (gtExpo k : ℝ))) * Real.log (X : ℝ) ≤
      selbergG (gtW w) (gtR k N) := by
  have hW_pos : 0 < gtW w := TZPS.primorial_pos w
  have hWR_pos : (0 : ℝ) < (gtW w : ℝ) := by exact_mod_cast hW_pos
  have hφ_pos : (0 : ℝ) < ((gtW w).totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hW_pos
  have hE4 : 4 ≤ gtExpo k := blk8_gtExpo_ge_four k hk
  have hE_pos : (0 : ℝ) < (gtExpo k : ℝ) := by exact_mod_cast (show 0 < gtExpo k by omega)
  have hR1 : 1 ≤ gtR k N := blk8_one_le_gtR k N hNp.one_le
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNp.pos
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hrpow_pos : (0 : ℝ) < (N : ℝ) ^ ((1 : ℝ) / (gtExpo k : ℝ)) :=
    Real.rpow_pos_of_pos hN_pos _
  have h2R : (N : ℝ) ^ ((1 : ℝ) / (gtExpo k : ℝ)) ≤ 2 * (gtR k N : ℝ) := by
    have hlt : (N : ℝ) ^ ((1 : ℝ) / (gtExpo k : ℝ)) < (gtR k N : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hR1R : (1 : ℝ) ≤ (gtR k N : ℝ) := by exact_mod_cast hR1
    linarith
  have hlogR1 : (1 / (gtExpo k : ℝ)) * Real.log (N : ℝ) - Real.log 2 ≤ Real.log (gtR k N : ℝ) := by
    have h1 := Real.log_le_log hrpow_pos h2R
    rw [Real.log_rpow hN_pos,
      Real.log_mul (by norm_num) (by exact_mod_cast (show gtR k N ≠ 0 by omega))] at h1
    linarith
  have hlogN_ge : Real.log (X : ℝ) - Real.log (gtW w : ℝ) ≤ Real.log (N : ℝ) := by
    have h1 := Real.log_le_log (div_pos hX_pos hWR_pos) hNW.le
    rw [Real.log_div hX_pos.ne' hWR_pos.ne'] at h1
    exact h1
  have hlogR2 : (1 / (2 * (gtExpo k : ℝ))) * Real.log (X : ℝ) ≤ Real.log (gtR k N : ℝ) := by
    have h1 : (1 / (gtExpo k : ℝ)) * (Real.log (X : ℝ) - Real.log (gtW w : ℝ)) ≤
        (1 / (gtExpo k : ℝ)) * Real.log (N : ℝ) :=
      mul_le_mul_of_nonneg_left hlogN_ge (by positivity)
    have h2 : (1 / (2 * (gtExpo k : ℝ))) * (2 * (Real.log (gtW w : ℝ) +
        (gtExpo k : ℝ) * Real.log 2)) ≤ (1 / (2 * (gtExpo k : ℝ))) * Real.log (X : ℝ) :=
      mul_le_mul_of_nonneg_left hlog1 (by positivity)
    have hrew : (1 / (2 * (gtExpo k : ℝ))) * (2 * (Real.log (gtW w : ℝ) +
        (gtExpo k : ℝ) * Real.log 2)) =
        (1 / (gtExpo k : ℝ)) * Real.log (gtW w : ℝ) + Real.log 2 := by
      field_simp [hE_pos.ne']
    have hrew2 : (1 / (gtExpo k : ℝ)) * (Real.log (X : ℝ) - Real.log (gtW w : ℝ)) - Real.log 2 =
        (1 / (2 * (gtExpo k : ℝ))) * Real.log (X : ℝ) +
        ((1 / (2 * (gtExpo k : ℝ))) * Real.log (X : ℝ) -
          ((1 / (gtExpo k : ℝ)) * Real.log (gtW w : ℝ) + Real.log 2)) := by
      field_simp [hE_pos.ne']
      ring
    linarith
  have hG_app := (abs_le.mp (happrox (gtR k N) hR1)).1
  have hphi_pos : (0 : ℝ) < ((gtW w).totient : ℝ) / (gtW w : ℝ) := div_pos hφ_pos hWR_pos
  have hG_main : (((gtW w).totient : ℝ) / (gtW w : ℝ)) *
      ((1 / (2 * (gtExpo k : ℝ))) * Real.log (X : ℝ)) - C_W ≤ selbergG (gtW w) (gtR k N) := by
    have hmul := mul_le_mul_of_nonneg_left hlogR2 hphi_pos.le
    linarith
  have hCW_le : C_W ≤ (((gtW w).totient : ℝ) / (gtW w : ℝ)) *
      (1 / (4 * (gtExpo k : ℝ))) * Real.log (X : ℝ) := by
    have hfac_pos : (0 : ℝ) < (((gtW w).totient : ℝ) / (gtW w : ℝ)) *
        (1 / (4 * (gtExpo k : ℝ))) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hlog2 hfac_pos.le
    have hrew : (((gtW w).totient : ℝ) / (gtW w : ℝ)) * (1 / (4 * (gtExpo k : ℝ))) *
        (4 * (gtExpo k : ℝ) * C_W * ((gtW w : ℝ) / ((gtW w).totient : ℝ))) = C_W := by
      field_simp [hE_pos.ne', hWR_pos.ne', hφ_pos.ne']
    linarith
  have hsplit : (((gtW w).totient : ℝ) / (gtW w : ℝ)) *
      ((1 / (2 * (gtExpo k : ℝ))) * Real.log (X : ℝ)) =
      2 * ((((gtW w).totient : ℝ) / (gtW w : ℝ)) *
        (1 / (4 * (gtExpo k : ℝ))) * Real.log (X : ℝ)) := by
    field_simp [hE_pos.ne', hWR_pos.ne']
    ring
  linarith

private lemma blk8_tail_le (k w N X : ℕ) (hk : 3 ≤ k) (hX4 : 4 ≤ X)
    (hN_le : (N : ℝ) ≤ 5 * (X : ℝ)) (δ : ℝ) (hδ : 0 < δ)
    (hX_big : (8 * ((w : ℝ) + 5) / (δ * Real.log 2)) ^ 2 ≤ (X : ℝ)) :
    (w : ℝ) + (gtR k N : ℝ) ≤ (δ / 2) * (X : ℝ) * Real.log 2 / Real.log (X : ℝ) := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hX1 : (1 : ℝ) < (X : ℝ) := by exact_mod_cast (show 1 < X by omega)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos hX1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hE4 : 4 ≤ gtExpo k := blk8_gtExpo_ge_four k hk
  have hexp_le : (1 : ℝ) / (gtExpo k : ℝ) ≤ (1 : ℝ) / 4 := by
    rw [div_le_div_iff₀ (by exact_mod_cast (show 0 < gtExpo k by omega)) (by norm_num)]
    have : (4 : ℝ) ≤ (gtExpo k : ℝ) := by exact_mod_cast hE4
    linarith
  have hR_le : (gtR k N : ℝ) ≤ 5 * (X : ℝ) ^ ((1 : ℝ) / 4) := by
    have h1 : (gtR k N : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / (gtExpo k : ℝ)) :=
      Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg N) _)
    have h2 : (N : ℝ) ^ ((1 : ℝ) / (gtExpo k : ℝ)) ≤ (5 * (X : ℝ)) ^ ((1 : ℝ) / (gtExpo k : ℝ)) :=
      Real.rpow_le_rpow (Nat.cast_nonneg N) hN_le (by positivity)
    have h3 : (5 * (X : ℝ)) ^ ((1 : ℝ) / (gtExpo k : ℝ)) ≤ (5 * (X : ℝ)) ^ ((1 : ℝ) / 4) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) hexp_le
    have h4 : (5 * (X : ℝ)) ^ ((1 : ℝ) / 4) = (5 : ℝ) ^ ((1 : ℝ) / 4) * (X : ℝ) ^ ((1 : ℝ) / 4) :=
      Real.mul_rpow (by norm_num) hX_pos.le
    have h5 : (5 : ℝ) ^ ((1 : ℝ) / 4) ≤ 5 := by
      calc (5 : ℝ) ^ ((1 : ℝ) / 4) ≤ (5 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 5 := Real.rpow_one 5
    have h6 : (5 : ℝ) ^ ((1 : ℝ) / 4) * (X : ℝ) ^ ((1 : ℝ) / 4) ≤ 5 * (X : ℝ) ^ ((1 : ℝ) / 4) :=
      mul_le_mul_of_nonneg_right h5 (Real.rpow_nonneg hX_pos.le _)
    linarith
  have hX14_ge1 : (1 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) := Real.one_le_rpow hX1.le (by norm_num)
  have hw_le : (w : ℝ) ≤ (w : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 4) := by
    have hw_nn : (0 : ℝ) ≤ (w : ℝ) := Nat.cast_nonneg w
    nlinarith
  have hsum_le : (w : ℝ) + (gtR k N : ℝ) ≤ ((w : ℝ) + 5) * (X : ℝ) ^ ((1 : ℝ) / 4) := by
    linarith
  have hlogX_le : Real.log (X : ℝ) ≤ 4 * (X : ℝ) ^ ((1 : ℝ) / 4) := by
    have h := blk8_log_le_rpow_div hX_pos (show (0 : ℝ) < (1 : ℝ) / 4 by norm_num)
    linarith
  have h14_sq : (X : ℝ) ^ ((1 : ℝ) / 4) * (X : ℝ) ^ ((1 : ℝ) / 4) = Real.sqrt (X : ℝ) := by
    rw [← Real.rpow_add hX_pos]
    norm_num
    exact (Real.sqrt_eq_rpow (X : ℝ)).symm
  have hprod_le : ((w : ℝ) + (gtR k N : ℝ)) * Real.log (X : ℝ) ≤
      4 * ((w : ℝ) + 5) * Real.sqrt (X : ℝ) := by
    have hmul := mul_le_mul hsum_le hlogX_le hlogX_pos.le (by positivity)
    have hrew : ((w : ℝ) + 5) * (X : ℝ) ^ ((1 : ℝ) / 4) * (4 * (X : ℝ) ^ ((1 : ℝ) / 4)) =
        4 * ((w : ℝ) + 5) * ((X : ℝ) ^ ((1 : ℝ) / 4) * (X : ℝ) ^ ((1 : ℝ) / 4)) := by ring
    rw [hrew, h14_sq] at hmul
    exact hmul
  set D : ℝ := 8 * ((w : ℝ) + 5) / (δ * Real.log 2) with hD
  have hD_nn : 0 ≤ D := by positivity
  have hsqrt_nn : 0 ≤ Real.sqrt (X : ℝ) := Real.sqrt_nonneg _
  have hsq_eq : Real.sqrt (X : ℝ) ^ 2 = (X : ℝ) := Real.sq_sqrt hX_pos.le
  have hD_le : D ≤ Real.sqrt (X : ℝ) := by nlinarith
  have hcoeff_le : 4 * ((w : ℝ) + 5) ≤ (δ * Real.log 2 / 2) * Real.sqrt (X : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hD_le (show 0 ≤ δ * Real.log 2 / 2 by positivity)
    have hrew : δ * Real.log 2 / 2 * D = 4 * ((w : ℝ) + 5) := by
      rw [hD]
      field_simp [hδ.ne', hlog2_pos.ne']
      ring
    linarith
  have hfin : 4 * ((w : ℝ) + 5) * Real.sqrt (X : ℝ) ≤ (δ / 2) * (X : ℝ) * Real.log 2 := by
    have hmul := mul_le_mul_of_nonneg_right hcoeff_le hsqrt_nn
    have hrew : δ * Real.log 2 / 2 * Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) =
        (δ / 2) * (X : ℝ) * Real.log 2 := by
      rw [mul_assoc, Real.mul_self_sqrt hX_pos.le]
      ring
    linarith
  rw [le_div_iff₀ hlogX_pos]
  linarith

/-- W-trick, pigeonhole over residue classes and prime counting: a positive proportion of the
majorant mass sits on the W-tricked set, uniformly in the W-trick parameter. -/
theorem density_transfer (k : ℕ) (hk : 3 ≤ k) (A : ℕ → Prop) [DecidablePred A]
    (hA : ∀ n, A n → n.Prime) (δ : ℝ) (hδ : 0 < δ)
    (hdens : ∀ X₀ : ℕ, ∃ X : ℕ, 2 ≤ X ∧ X₀ ≤ X ∧
      δ * (((Finset.Icc 1 X).filter Nat.Prime).card : ℝ) ≤
        (((Finset.Icc 1 X).filter A).card : ℝ)) :
    ∃ δ' : ℝ, 0 < δ' ∧ ∀ w : ℕ, k ≤ w → ∀ (M : ℕ) (c : ℝ), 0 < c →
      ∃ N b : ℕ, N.Prime ∧ M ≤ N ∧ b < gtW w ∧ Nat.Coprime b (gtW w) ∧
        selbergG (gtW w) (gtR k N) ^ k < c * (N : ℝ) ∧
        δ' * (N : ℝ) ≤ selbergG (gtW w) (gtR k N) * ((gtWindow k A w N b).card : ℝ) := by
  have hE4 : 4 ≤ gtExpo k := blk8_gtExpo_ge_four k hk
  have hE_pos : (0 : ℝ) < (gtExpo k : ℝ) := by exact_mod_cast (show 0 < gtExpo k by omega)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨δ * Real.log 2 / (40 * (gtExpo k : ℝ)), by positivity, ?_⟩
  intro w _hw M c hc
  set W := gtW w with hW_def
  have hW_pos : 0 < W := TZPS.primorial_pos w
  have hWR_pos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hW_pos
  have hφ_pos : 0 < W.totient := Nat.totient_pos.mpr hW_pos
  have hφR_pos : (0 : ℝ) < (W.totient : ℝ) := by exact_mod_cast hφ_pos
  obtain ⟨C₀, hC₀, hGle⟩ := selbergG_le
  obtain ⟨C_W, _, happrox⟩ := TZPS.sqfHarmonic_approx hW_pos
  set L : ℝ := max (2 * (Real.log (W : ℝ) + (gtExpo k : ℝ) * Real.log 2))
    (4 * (gtExpo k : ℝ) * C_W * ((W : ℝ) / (W.totient : ℝ))) with hL_def
  set X₁ : ℕ := 4
  set X₂ : ℕ := 2 * W
  set X₃ : ℕ := M * W
  set X₄ : ℕ := ⌈((2 * (k : ℝ) + C₀) ^ k / c) ^ 2 * (W : ℝ)⌉₊ + 1
  set X₅ : ℕ := ⌈(8 * ((w : ℝ) + 5) / (δ * Real.log 2)) ^ 2⌉₊
  set X₆ : ℕ := ⌈Real.exp L⌉₊
  set X₀ : ℕ := max (max (max X₁ X₂) (max X₃ X₄)) (max X₅ X₆)
  obtain ⟨X, _, hX₀X, hAdens⟩ := hdens X₀
  have hX4 : 4 ≤ X := le_trans (le_trans (le_trans (le_max_left X₁ X₂) (le_max_left _ _))
    (le_max_left _ _)) hX₀X
  have hX2W : 2 * W ≤ X := le_trans (le_trans (le_trans (le_max_right X₁ X₂) (le_max_left _ _))
    (le_max_left _ _)) hX₀X
  have hXMW : M * W ≤ X := le_trans (le_trans (le_trans (le_max_left X₃ X₄) (le_max_right _ _))
    (le_max_left _ _)) hX₀X
  have hXX₄ : X₄ ≤ X := le_trans (le_trans (le_trans (le_max_right X₃ X₄) (le_max_right _ _))
    (le_max_left _ _)) hX₀X
  have hXX₅ : X₅ ≤ X := le_trans (le_trans (le_max_left X₅ X₆) (le_max_right _ _)) hX₀X
  have hXX₆ : X₆ ≤ X := le_trans (le_trans (le_max_right X₅ X₆) (le_max_right _ _)) hX₀X
  set K : ℕ := 2 * X / W + 1 with hK_def
  obtain ⟨N, hNp, hKN, hN2K⟩ := Nat.exists_prime_lt_and_le_two_mul K (Nat.succ_ne_zero _)
  have hNM : M ≤ N := by
    have hMdiv : M ≤ 2 * X / W := (Nat.le_div_iff_mul_le hW_pos).mpr (by omega)
    omega
  have hNW : (X : ℝ) / (W : ℝ) < (N : ℝ) := by
    rw [div_lt_iff₀ hWR_pos]
    have hmod : 2 * X % W < W := Nat.mod_lt (2 * X) hW_pos
    have hdm : W * (2 * X / W) + 2 * X % W = 2 * X := Nat.div_add_mod (2 * X) W
    have hlt_nat : X < N * W := by nlinarith
    exact_mod_cast hlt_nat
  have hN_le_XW : (N : ℝ) ≤ 5 * ((X : ℝ) / (W : ℝ)) := by
    have hdiv_le : ((2 * X / W : ℕ) : ℝ) * (W : ℝ) ≤ 2 * (X : ℝ) := by
      have : (2 * X / W) * W ≤ 2 * X := Nat.div_mul_le_self (2 * X) W
      exact_mod_cast this
    have hdiv_le' : ((2 * X / W : ℕ) : ℝ) ≤ 2 * ((X : ℝ) / (W : ℝ)) := by
      have h1 : ((2 * X / W : ℕ) : ℝ) ≤ 2 * (X : ℝ) / (W : ℝ) :=
        (le_div_iff₀ hWR_pos).mpr hdiv_le
      rwa [mul_div_assoc] at h1
    have hN_le_nat : (N : ℝ) ≤ 2 * ((2 * X / W : ℕ) : ℝ) + 2 := by
      have : N ≤ 2 * (2 * X / W) + 2 := by omega
      exact_mod_cast this
    have h2_le : (2 : ℝ) ≤ (X : ℝ) / (W : ℝ) := by
      rw [le_div_iff₀ hWR_pos]
      exact_mod_cast hX2W
    linarith
  have hN_le_5X : (N : ℝ) ≤ 5 * (X : ℝ) := by
    have hW1 : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW_pos
    have hdiv : (X : ℝ) / (W : ℝ) ≤ (X : ℝ) := div_le_self (Nat.cast_nonneg X) hW1
    linarith
  have hN_big : ((2 * (k : ℝ) + C₀) ^ k / c) ^ 2 < (N : ℝ) := by
    have h1 : ((2 * (k : ℝ) + C₀) ^ k / c) ^ 2 * (W : ℝ) ≤ (X : ℝ) := by
      have hceil : ((2 * (k : ℝ) + C₀) ^ k / c) ^ 2 * (W : ℝ) ≤
          ((⌈((2 * (k : ℝ) + C₀) ^ k / c) ^ 2 * (W : ℝ)⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
      have hle_nat : ⌈((2 * (k : ℝ) + C₀) ^ k / c) ^ 2 * (W : ℝ)⌉₊ ≤ X := by
        dsimp only [X₄] at hXX₄
        omega
      have hX4R : ((⌈((2 * (k : ℝ) + C₀) ^ k / c) ^ 2 * (W : ℝ)⌉₊ : ℕ) : ℝ) ≤ (X : ℝ) := by
        exact_mod_cast hle_nat
      linarith
    have h2 : ((2 * (k : ℝ) + C₀) ^ k / c) ^ 2 ≤ (X : ℝ) / (W : ℝ) :=
      (le_div_iff₀ hWR_pos).mpr h1
    linarith
  have hR1 : 1 ≤ gtR k N := blk8_one_le_gtR k N hNp.one_le
  have hGk : selbergG W (gtR k N) ^ k < c * (N : ℝ) :=
    blk8_selbergG_pow_lt k W N hk hNp C₀ c hC₀ hc (hGle W (gtR k N) hR1) hN_big
  have hlogX_ge_L : L ≤ Real.log (X : ℝ) := by
    have h1 : Real.exp L ≤ (X : ℝ) :=
      (Nat.le_ceil (Real.exp L)).trans (by exact_mod_cast hXX₆)
    have h2 := Real.log_le_log (Real.exp_pos L) h1
    rwa [Real.log_exp] at h2
  have hG_lo : ((W.totient : ℝ) / (W : ℝ)) * (1 / (4 * (gtExpo k : ℝ))) * Real.log (X : ℝ) ≤
      selbergG W (gtR k N) :=
    blk8_selbergG_lower k w N X hk hNp hX4 C_W
      (fun u hu => happrox u hu) hNW
      (le_trans (le_max_left _ _) hlogX_ge_L)
      (le_trans (le_max_right _ _) hlogX_ge_L)
  set S_A := (Finset.Icc 1 X).filter A with hSA_def
  set R := gtR k N with hR_def
  set S_good := S_A.filter (fun p => max w R < p) with hSgood_def
  have hSgood_cop : ∀ p ∈ S_good, Nat.Coprime p W := by
    intro p hp
    have hpA : A p := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    have hpp : p.Prime := hA p hpA
    have hp_gt : w < p := lt_of_le_of_lt (le_max_left w R) (Finset.mem_filter.mp hp).2
    rw [hW_def, gtW, TZPS.coprime_primorial_iff]
    intro q hqp hqp_dvd
    have heq : q = p := (Nat.prime_dvd_prime_iff_eq hqp hpp).mp hqp_dvd
    omega
  obtain ⟨b, hbW, hbcop, hb_le⟩ := blk8_pigeonhole_residue hW_pos S_good hSgood_cop
  have hSbad_le : (S_A.filter (fun p => ¬ max w R < p)).card ≤ w + R := by
    have hsub : S_A.filter (fun p => ¬ max w R < p) ⊆ Finset.Icc 1 (max w R) := by
      intro p hp
      have hI := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
      have hle : p ≤ max w R := not_lt.mp (Finset.mem_filter.mp hp).2
      exact Finset.mem_Icc.mpr ⟨hI.1, hle⟩
    calc (S_A.filter (fun p => ¬ max w R < p)).card
        ≤ (Finset.Icc 1 (max w R)).card := Finset.card_le_card hsub
      _ = max w R := by rw [Nat.card_Icc]; omega
      _ ≤ w + R := by omega
  have hSA_split : S_good.card + (S_A.filter (fun p => ¬ max w R < p)).card = S_A.card :=
    Finset.card_filter_add_card_filter_not (fun p => max w R < p)
  have hSA_ge : δ * ((X : ℝ) * Real.log 2 / Real.log (X : ℝ)) ≤ (S_A.card : ℝ) := by
    rw [blk8_card_filter_prime_Icc] at hAdens
    have hpi : (X : ℝ) * Real.log 2 / Real.log (X : ℝ) ≤ (Nat.primeCounting X : ℝ) :=
      Chebyshev.pi_ge_of_four_le hX4
    exact le_trans (mul_le_mul_of_nonneg_left hpi hδ.le) hAdens
  have htail : (w : ℝ) + (R : ℝ) ≤ (δ / 2) * (X : ℝ) * Real.log 2 / Real.log (X : ℝ) := by
    have hX5R : ((X₅ : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast hXX₅
    exact blk8_tail_le k w N X hk hX4 hN_le_5X δ hδ ((Nat.le_ceil _).trans hX5R)
  have hSgood_ge : (δ / 2) * (X : ℝ) * Real.log 2 / Real.log (X : ℝ) ≤ (S_good.card : ℝ) := by
    have h1 : (S_A.card : ℝ) ≤ (S_good.card : ℝ) + ((w : ℝ) + (R : ℝ)) := by
      have : S_A.card ≤ S_good.card + (w + R) := by omega
      exact_mod_cast this
    have hrew : δ * ((X : ℝ) * Real.log 2 / Real.log (X : ℝ)) =
        2 * ((δ / 2) * (X : ℝ) * Real.log 2 / Real.log (X : ℝ)) := by ring
    linarith
  have hfiber_le : (S_good.filter (fun p => p % W = b)).card ≤ (gtWindow k A w N b).card := by
    refine blk8_fiber_le_window k A w N b X hW_pos (by rw [← hW_def]; omega)
      (S_good.filter (fun p => p % W = b)) ?_
    intro p hp
    have hp1 := Finset.mem_filter.mp hp
    have hp2 := Finset.mem_filter.mp hp1.1
    have hp3 := Finset.mem_filter.mp hp2.1
    exact ⟨(Finset.mem_Icc.mp hp3.1).2, hp3.2,
      lt_of_le_of_lt (le_max_right w R) hp2.2, hp1.2⟩
  have hwin_ge : (δ * Real.log 2 / 2) * (X : ℝ) / ((W.totient : ℝ) * Real.log (X : ℝ)) ≤
      ((gtWindow k A w N b).card : ℝ) := by
    have h1 : (S_good.card : ℝ) / (W.totient : ℝ) ≤ ((gtWindow k A w N b).card : ℝ) :=
      le_trans hb_le (by exact_mod_cast hfiber_le)
    have h2 : ((δ / 2) * (X : ℝ) * Real.log 2 / Real.log (X : ℝ)) / (W.totient : ℝ) ≤
        (S_good.card : ℝ) / (W.totient : ℝ) :=
      div_le_div_of_nonneg_right hSgood_ge hφR_pos.le
    have hrew : ((δ / 2) * (X : ℝ) * Real.log 2 / Real.log (X : ℝ)) / (W.totient : ℝ) =
        (δ * Real.log 2 / 2) * (X : ℝ) / ((W.totient : ℝ) * Real.log (X : ℝ)) := by
      rw [div_div]
      ring
    linarith
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hprod : (δ * Real.log 2 / (8 * (gtExpo k : ℝ))) * ((X : ℝ) / (W : ℝ)) ≤
      selbergG W R * ((gtWindow k A w N b).card : ℝ) := by
    have hmul := mul_le_mul hG_lo hwin_ge (by positivity) (selbergG_nonneg W R)
    have hrew : ((W.totient : ℝ) / (W : ℝ)) * (1 / (4 * (gtExpo k : ℝ))) * Real.log (X : ℝ) *
        ((δ * Real.log 2 / 2) * (X : ℝ) / ((W.totient : ℝ) * Real.log (X : ℝ))) =
        (δ * Real.log 2 / (8 * (gtExpo k : ℝ))) * ((X : ℝ) / (W : ℝ)) := by
      field_simp [hφR_pos.ne', hWR_pos.ne', hE_pos.ne', hlogX_pos.ne']
      ring
    linarith
  have hdens_final : δ * Real.log 2 / (40 * (gtExpo k : ℝ)) * (N : ℝ) ≤
      selbergG W R * ((gtWindow k A w N b).card : ℝ) := by
    have hXW_ge : (N : ℝ) / 5 ≤ (X : ℝ) / (W : ℝ) := by linarith
    have h1 := mul_le_mul_of_nonneg_left hXW_ge
      (show 0 ≤ δ * Real.log 2 / (8 * (gtExpo k : ℝ)) by positivity)
    have hrew : δ * Real.log 2 / (8 * (gtExpo k : ℝ)) * ((N : ℝ) / 5) =
        δ * Real.log 2 / (40 * (gtExpo k : ℝ)) * (N : ℝ) := by ring
    linarith
  exact ⟨N, b, hNp, hNM, hbW, hbcop, hGk, hdens_final⟩

end
end GreenTao
