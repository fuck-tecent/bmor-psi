import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIDispersionExpansionMidFI
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIDispersionRangesFI
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.ComplementPhasesFI

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators Classical

/-! Dyadic middle-divisor savings. B can be taken to be the fiftieth power
of the logarithm. Keep the explicit bounds to allow other log cutoffs. -/

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
private lemma mid_l2_core {D D₁ L T q : ℕ} {B U : ℝ}
    (hB : 1000000 ≤ B) (hL : 1 ≤ (L : ℝ)) (hD : 1 ≤ (D : ℝ))
    (hD₁ : (D₁ : ℝ) ≤ (L : ℝ) ^ 2)
    (hDB : (D : ℝ) * B ^ 83 ≤ (L : ℝ))
    (hT : (T : ℝ) ≤ B) (hq : B ^ 83 ≤ (q : ℝ))
    (hq6 : (q : ℝ) ^ 6 ≤ (L : ℝ)) (hU : U ≤ (D : ℝ) * (L : ℝ) / B ^ 83) :
    jacobiL2FI D D₁ L T q U ≤ (L : ℝ) ^ 2 / B ^ 40 := by
  let F := ((2 * L + 2 : ℕ) : ℝ)
  have hb : 1 ≤ B := by linarith
  have hb0 : 0 < B := by linarith
  have hq0 : 0 < (q : ℝ) := lt_of_lt_of_le (by positivity) hq
  have hd0 : 0 < (D : ℝ) := by linarith
  have hl0 : 0 < (L : ℝ) := by linarith
  have hdl : (D : ℝ) ≤ (L : ℝ) :=
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hb)).trans hDB
  have hf : (L : ℝ) ≤ F := by unfold F; push_cast; linarith
  have hf' : F ≤ 4 * (L : ℝ) := by unfold F; push_cast; linarith
  have hf0 : 0 < F := hl0.trans_le hf
  have h1 : 5 * (D : ℝ) + 10 * (D₁ : ℝ) ≤ 15 * (L : ℝ) ^ 2 := by nlinarith
  have h2 : F + 12 * (D : ℝ) ≤ 16 * (L : ℝ) := by linarith
  have h3 : F + (q : ℝ) ^ 6 / (4 * F) ≤ 5 * (L : ℝ) := by
    have h : (q : ℝ) ^ 6 / (4 * F) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    linarith
  have h4 : (D : ℝ) ≤ (L : ℝ) / B ^ 83 := (le_div_iff₀ (by positivity)).mpr hDB
  have hx : (2 / (q : ℝ)) * (F + 12 * (D : ℝ)) ^ 2 +
       48 * (D : ℝ) * (F + 12 * (D : ℝ)) ≤
       1280 * (L : ℝ) ^ 2 / B ^ 83 := by
    calc
      _ ≤ (2 / B ^ 83) * (16 * (L : ℝ)) ^ 2 +
          48 * ((L : ℝ) / B ^ 83) * (16 * (L : ℝ)) := by gcongr
      _ = _ := by ring
  have hy : 4 * (F + (q : ℝ) ^ 6 / (4 * F)) * ((T : ℝ) / (D : ℝ)) * U ≤
      20 * (L : ℝ) ^ 2 / B ^ 82 := by
    calc
      _ ≤ 4 * (F + (q : ℝ) ^ 6 / (4 * F)) * ((T : ℝ) / (D : ℝ)) *
          ((D : ℝ) * (L : ℝ) / B ^ 83) := mul_le_mul_of_nonneg_left hU (by positivity)
      _ ≤ 4 * (5 * (L : ℝ)) * (B / (D : ℝ)) *
          ((D : ℝ) * (L : ℝ) / B ^ 83) := by gcongr
      _ = _ := by field_simp; ring
  have hz := add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left hT (by norm_num : (0 : ℝ) ≤ 8))
    hx (by positivity) (by positivity)) hy
  unfold jacobiL2FI
  dsimp only
  rw [← Real.sqrt_mul (by positivity)]
  refine (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
  refine (mul_le_mul_of_nonneg_left hz (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans ?_
  field_simp
  nlinarith only [hB]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
private lemma mid_pv_core {D D₁ L T q : ℕ} {B Y : ℝ}
    (hB : 1000000 ≤ B) (hY : B ^ 504 ≤ Y) (hL : Y ^ 1000 = (L : ℝ))
    (hD : B ^ 169 ≤ (D : ℝ)) (hdu : (D : ℝ) ≤ Y ^ 250)
    (hD₁ : (D₁ : ℝ) ≤ (L : ℝ) ^ 2)
    (hT : (T : ℝ) ≤ B) (hq : B ^ 83 ≤ (q : ℝ)) (hqu : (q : ℝ) ≤ B ^ 84) :
    jacobiPvFI D D₁ L T q ≤ (L : ℝ) ^ 2 / B ^ 40 := by
  have hb : 1 ≤ B := by linarith
  have hb0 : 0 < B := by linarith
  have hy : 1 ≤ Y := (one_le_pow₀ hb).trans hY
  have hY0 : 0 < Y := by linarith
  have hl : 1 ≤ (L : ℝ) := hL ▸ one_le_pow₀ hy
  have hd : 1 ≤ (D : ℝ) := (one_le_pow₀ hb).trans hD
  have hdb : (D : ℝ) * B ^ 83 ≤ (L : ℝ) := by
    rw [← hL]
    calc
      _ ≤ Y ^ 250 * Y := mul_le_mul hdu
        ((pow_le_pow_right₀ hb (by decide : 83 ≤ 504)).trans hY) (by positivity) (by positivity)
      _ = Y ^ 251 := by ring
      _ ≤ _ := pow_le_pow_right₀ hy (by decide)
  have hq6 : (q : ℝ) ^ 6 ≤ (L : ℝ) := by
    rw [← hL]
    calc
      _ ≤ (B ^ 84) ^ 6 := by gcongr
      _ = B ^ 504 := by ring
      _ ≤ Y := hY
      _ ≤ Y ^ 1000 := le_self_pow₀ hy (by decide)
  unfold jacobiPvFI
  apply mid_l2_core hB hl hd hD₁ hdb hT hq hq6
  have hlog : Real.log ((2 * (D : ℝ)) ^ 2) + 2 ≤ 6 * (D : ℝ) := by
    rw [Real.log_pow]
    push_cast
    linarith only [hd, Real.log_le_sub_one_of_pos (show 0 < 2 * (D : ℝ) by positivity)]
  have hmain : (q : ℝ) * (2 * (L : ℝ) + 1) ≤
      (D : ℝ) * (L : ℝ) / B ^ 83 / 2 := by
    calc
      _ ≤ B ^ 84 * (3 * (L : ℝ)) := by gcongr; linarith
      _ ≤ B ^ 169 * (L : ℝ) / B ^ 83 / 2 := by field_simp; nlinarith
      _ ≤ _ := by gcongr
  have hsmall : 192 * B ^ 85 * (D : ℝ) ^ 2 ≤ (L : ℝ) := by
    rw [← hL]
    calc
      _ ≤ B * B ^ 85 * (D : ℝ) ^ 2 := by gcongr; linarith
      _ = B ^ 86 * (D : ℝ) ^ 2 := by ring
      _ ≤ Y * (Y ^ 250) ^ 2 := by
        have h86 := (pow_le_pow_right₀ hb (by decide : 86 ≤ 504)).trans hY
        gcongr
      _ = Y ^ 501 := by ring
      _ ≤ _ := pow_le_pow_right₀ hy (by decide)
  have htail : 16 * (T : ℝ) ^ 2 * (D : ℝ) ^ 2 *
      (Real.log ((2 * (D : ℝ)) ^ 2) + 2) ≤
      (D : ℝ) * (L : ℝ) / B ^ 83 / 2 := by
    calc
      _ ≤ 16 * (T : ℝ) ^ 2 * (D : ℝ) ^ 2 * (6 * (D : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
      _ ≤ 16 * B ^ 2 * (D : ℝ) ^ 2 * (6 * (D : ℝ)) := by gcongr
      _ ≤ _ := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), le_div_iff₀ (by positivity)]
        convert mul_le_mul_of_nonneg_left hsmall (by positivity : 0 ≤ (D : ℝ)) using 1
        ring
  exact (add_le_add hmain htail).trans (le_of_eq (add_halves _))

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
private lemma mid_hb_core {D D₁ L T q : ℕ} {B Y C : ℝ}
    (hB : 1000000 ≤ B) (hY : B ^ 504 ≤ Y) (hL : Y ^ 1000 = (L : ℝ))
    (hlog : ((Nat.log 2 L + 1 : ℕ) : ℝ) ≤ Y)
    (hC : 0 < C) (hcy : C ≤ Y)
    (hD : Y ^ 250 ≤ (D : ℝ)) (hdu : (D : ℝ) ≤ Y ^ 990)
    (hD₁ : (D₁ : ℝ) ≤ (L : ℝ) ^ 2)
    (hT : (T : ℝ) ≤ B) (hq : B ^ 83 ≤ (q : ℝ)) (hqu : (q : ℝ) ≤ B ^ 84) :
    jacobiHbFI D D₁ L T q C (1 / 100) ≤ (L : ℝ) ^ 2 / B ^ 40 := by
  have hb : 1 ≤ B := by linarith
  have hb0 : 0 < B := by linarith
  have hby : B ≤ Y := (le_self_pow₀ hb (by decide : 504 ≠ 0)).trans hY
  have hy : 1 ≤ Y := hb.trans hby
  have hY0 : 0 < Y := by linarith
  have hl : 1 ≤ (L : ℝ) := hL ▸ one_le_pow₀ hy
  have hd : 1 ≤ (D : ℝ) := (one_le_pow₀ hy).trans hD
  have h83 := (pow_le_pow_right₀ hb (by decide : 83 ≤ 504)).trans hY
  have hdb : (D : ℝ) * B ^ 83 ≤ (L : ℝ) := by
    rw [← hL]
    calc
      _ ≤ Y ^ 990 * Y := by gcongr
      _ = Y ^ 991 := by ring
      _ ≤ _ := pow_le_pow_right₀ hy (by decide)
  have hq6 : (q : ℝ) ^ 6 ≤ (L : ℝ) := by
    rw [← hL]
    calc
      _ ≤ (B ^ 84) ^ 6 := by gcongr
      _ = B ^ 504 := by ring
      _ ≤ Y := hY
      _ ≤ Y ^ 1000 := le_self_pow₀ hy (by decide)
  unfold jacobiHbFI
  apply mid_l2_core hB hl hd hD₁ hdb hT hq hq6
  have hqY := hqu.trans ((pow_le_pow_right₀ hb (by decide : 84 ≤ 504)).trans hY)
  have hsqrt : Real.sqrt (L : ℝ) ≤ Y ^ 500 := by
    rw [← hL]
    exact Real.sqrt_le_iff.mpr ⟨by positivity, le_of_eq (by ring)⟩
  have hpow : ((L : ℝ) * (2 * (D : ℝ))) ^ ((1 : ℝ) / 100) ≤ Y ^ 20 := by
    calc
      _ ≤ (Y ^ 1000 * (Y * Y ^ 990)) ^ ((1 : ℝ) / 100) := by
        rw [← hL]
        have h2 : 2 ≤ Y := by linarith
        gcongr
      _ ≤ (Y ^ 2000) ^ ((1 : ℝ) / 100) := by
        apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
        rw [show Y ^ 1000 * (Y * Y ^ 990) = Y ^ 1991 by ring]
        exact pow_le_pow_right₀ hy (by decide)
      _ = _ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hY0.le]
        norm_num
  have ha : 4 * (q : ℝ) * (L : ℝ) ≤ (D : ℝ) * Y ^ 800 := by
    calc
      _ ≤ Y * Y * Y ^ 1000 := by rw [← hL]; gcongr; linarith
      _ = Y ^ 1002 := by ring
      _ ≤ Y ^ 1050 := pow_le_pow_right₀ hy (by decide)
      _ = Y ^ 250 * Y ^ 800 := by ring
      _ ≤ _ := by gcongr
  have hb' : ((Nat.log 2 L + 1 : ℕ) : ℝ) * Real.sqrt (L : ℝ) * (2 * (D : ℝ)) ≤
      (D : ℝ) * Y ^ 800 := by
    calc
      _ ≤ Y * Y ^ 500 * (Y * (D : ℝ)) := by gcongr; linarith
      _ = (D : ℝ) * Y ^ 502 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hy (by decide)) (by positivity)
  have hqd : (q : ℝ) ≤ (D : ℝ) * Y ^ 822 :=
    hqY.trans ((le_self_pow₀ hy (by decide : 822 ≠ 0)).trans
      (le_mul_of_one_le_left (by positivity) hd))
  calc
    _ ≤ (D : ℝ) * Y ^ 822 + Y * Y * Y ^ 20 *
        ((D : ℝ) * Y ^ 800 + (D : ℝ) * Y ^ 800) := by
      exact add_le_add hqd (mul_le_mul (mul_le_mul
        (mul_le_mul (show (4 : ℝ) ≤ Y by linarith) hcy hC.le hY0.le)
        hpow (by positivity) (by positivity)) (add_le_add ha hb') (by positivity) (by positivity))
    _ = 3 * (D : ℝ) * Y ^ 822 := by ring
    _ ≤ _ := by
      rw [le_div_iff₀ (by positivity), ← hL]
      calc
        _ ≤ Y * (D : ℝ) * Y ^ 822 * Y := by gcongr; linarith
        _ = (D : ℝ) * Y ^ 824 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hy (by decide)) (by positivity)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
private lemma mid_seam_core {D D₁ L t : ℕ} {B Y : ℝ}
    (hB : 1000000 ≤ B) (hY : B ^ 504 ≤ Y) (hL : Y ^ 1000 = (L : ℝ))
    (hLy : (L : ℝ) ^ ((1 : ℝ) / 1000) = Y)
    (ht : ((t + 1 : ℕ) : ℝ) ≤ B) (ht' : (L : ℝ) ≤ 2 * ((2 ^ t : ℕ) : ℝ))
    (hdu : (D : ℝ) ≤ (L : ℝ) ^ 2) (hD₁ : (D₁ : ℝ) ≤ (L : ℝ) ^ 2) :
    jacobiSeamFI D D₁ L t ≤ (L : ℝ) ^ 3 / B ^ 200 := by
  have hb : 1 ≤ B := by linarith
  have hb0 : 0 < B := by linarith
  have hy : 1 ≤ Y := (one_le_pow₀ hb).trans hY
  have hY0 : 0 < Y := by linarith
  have hl : 1 ≤ (L : ℝ) := hL ▸ one_le_pow₀ hy
  have hl0 : 0 < (L : ℝ) := by linarith
  have htB : (t : ℝ) ≤ B := by push_cast at ht; linarith
  have htl : B ^ 504 ≤ (L : ℝ) := hY.trans (hL ▸ le_self_pow₀ hy (by decide))
  have h1 : 5 * (D : ℝ) + 10 * (D₁ : ℝ) ≤ 15 * (L : ℝ) ^ 2 := by linarith
  have h2 : 16 * (L : ℝ) ^ 2 / ((2 ^ t : ℕ) : ℝ) ≤
      32 * (L : ℝ) ^ 2 / B ^ 504 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ 16 * (L : ℝ) ^ 2 * (2 * ((2 ^ t : ℕ) : ℝ)) := by
        exact mul_le_mul_of_nonneg_left (htl.trans ht') (by positivity)
      _ = _ := by ring
  have h3 : (t : ℝ) * (L : ℝ) ^ 4 / Y ≤ B * (L : ℝ) ^ 4 / B ^ 504 := by gcongr
  have h4 := mul_le_mul h1 h2 (by positivity) (by positivity)
  unfold jacobiSeamFI
  rw [hLy, ← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  refine (mul_le_mul h1 (mul_le_mul ht (add_le_add h3 h4)
    (by positivity) (by positivity)) (by positivity) (by positivity)).trans ?_
  field_simp
  have hpow : B ^ 3 ≤ B ^ 103 := pow_le_pow_right₀ hb (by decide)
  nlinarith only [hB, hpow, mul_le_mul_of_nonneg_right (show 1000000 ≤ B by exact hB)
    (show 0 ≤ B ^ 2 by positivity)]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
private lemma mid_tau_weight {a : ℕ} (ha : 1 ≤ a) :
    (2 : ℝ) ^ a.primeFactors.card ≤ (a.divisors.card : ℝ) := by
  have h : a.primeFactors.powerset.card ≤ a.divisors.card := by
    refine Finset.card_le_card_of_injOn (fun U => ∏ p ∈ U, p) ?_ ?_
    · intro U hU
      exact Nat.mem_divisors.mpr ⟨dvd_trans
        (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.mem_powerset.mp hU))
        (Nat.prod_primeFactors_dvd a), by omega⟩
    · intro U hU V hV he
      have heq : ∀ W ∈ a.primeFactors.powerset, (∏ p ∈ W, p).primeFactors = W := by
        intro W hW
        apply Nat.primeFactors_prod
        exact fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hW hp)
      dsimp only at he
      rw [← heq U hU, ← heq V hV, he]
  rw [Finset.card_powerset] at h
  exact_mod_cast h

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
private lemma mid_weight_sum {M R : ℕ} {B : ℝ}
    (hB : 1 ≤ B) (hM : 1 ≤ M) (hR : 1 ≤ R) (hR' : (R : ℝ) ≤ B ^ 8)
    (hmlog : (Real.log M + 1) ^ 8 ≤ B) (hrlog : (Real.log R + 1) ^ 128 ≤ B ^ 3)
    (S : Finset ℕ) :
    localCostFI S M R (fun a b =>
      ((8 : ℝ) ^ a.primeFactors.card / (a : ℝ)) *
      ((54 : ℝ) ^ b.primeFactors.card * (b.divisors.card : ℝ))) ≤ B ^ 12 := by
  have hb0 : 0 < B := by linarith
  have ha : ∑ a ∈ sqfSupportSet S M, (8 : ℝ) ^ a.primeFactors.card / (a : ℝ) ≤ B := by
    calc
      _ ≤ ∑ a ∈ sqfSupportSet S M, (a.divisors.card : ℝ) ^ 3 / (a : ℝ) := by
        refine Finset.sum_le_sum fun a h => ?_
        have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).1
        have hp := pow_le_pow_left₀ (by positivity) (mid_tau_weight h1) 3
        rw [← pow_mul, Nat.mul_comm, pow_mul] at hp
        norm_num at hp
        exact div_le_div_of_nonneg_right hp (by positivity)
      _ ≤ ∑ a ∈ Finset.Icc 1 M, (a.divisors.card : ℝ) ^ 3 / (a : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by intros; positivity)
      _ ≤ B := (sum_divisors_pow_div_le 3 hM).trans hmlog
  have hb : ∀ a : ℕ, ∑ b ∈ (fullSupportSet S R).filter (fun b => Nat.Coprime a b),
      ((54 : ℝ) ^ b.primeFactors.card * (b.divisors.card : ℝ)) ≤ B ^ 11 := by
    intro a
    have hsub : (fullSupportSet S R).filter (fun b => Nat.Coprime a b) ⊆ Finset.Icc 1 R :=
      Finset.Subset.trans (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)).trans ?_
    calc
      _ ≤ ∑ b ∈ Finset.Icc 1 R, (b.divisors.card : ℝ) ^ 7 := by
        refine Finset.sum_le_sum fun b h => ?_
        have hp := pow_le_pow_left₀ (by positivity) (mid_tau_weight (Finset.mem_Icc.mp h).1) 6
        rw [← pow_mul, Nat.mul_comm, pow_mul] at hp
        rw [show 7 = 6 + 1 by rfl, pow_succ]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact le_trans (pow_le_pow_left₀ (by norm_num) (by norm_num : (54 : ℝ) ≤ 2 ^ 6) _) hp
      _ ≤ (R : ℝ) * (Real.log R + 1) ^ 128 := sum_divisors_pow_le 7 hR
      _ ≤ B ^ 8 * B ^ 3 := mul_le_mul hR' hrlog (by positivity) (by positivity)
      _ = B ^ 11 := by ring
  unfold localCostFI
  simp only [← Finset.mul_sum]
  calc
    _ ≤ ∑ a ∈ sqfSupportSet S M, (8 : ℝ) ^ a.primeFactors.card / (a : ℝ) * B ^ 11 :=
      Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hb a) (by positivity)
    _ ≤ B ^ 12 := by
      rw [← Finset.sum_mul, show B ^ 12 = B * B ^ 11 by ring]
      exact mul_le_mul_of_nonneg_right ha (by positivity)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
private lemma mid_linf_reduce {B J : ℝ} {D₁ L k m a b : ℕ}
    (hB : 1000000 ≤ B) (hL : 1 ≤ (L : ℝ))
    (hD₁ : (D₁ : ℝ) ≤ (L : ℝ) ^ 2)
    (ha : 1 ≤ a) (ha' : (a : ℝ) ≤ B ^ 16)
    (hb' : (b : ℝ) ≤ B ^ 8) (hk : (4 : ℝ) ^ k ≤ B ^ 2)
    (hm : (m : ℝ) ≤ B ^ 10) (hj : J ≤ (L : ℝ) ^ 3 / B ^ 200) :
    localLinfFI D₁ k m J a b ≤
      (((8 : ℝ) ^ a.primeFactors.card / (a : ℝ)) *
         ((54 : ℝ) ^ b.primeFactors.card * (b.divisors.card : ℝ))) *
      (16 * (L : ℝ) ^ 4 / B ^ 40) := by
  have hb : 1 ≤ B := by linarith
  have hb0 : 0 < B := by linarith
  have ha0 : 0 < (a : ℝ) := by exact_mod_cast ha
  have h₁ : Real.sqrt (8 * (4 ^ k : ℝ)) ≤ 4 * B := by
    exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have h₂ : Real.sqrt (16 * (D₁ : ℝ)) ≤ 4 * (L : ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  unfold localLinfFI
  rw [mul_right_comm _ J]
  calc
    _ ≤ ((8 : ℝ) ^ a.primeFactors.card * (a : ℝ)) *
        ((54 : ℝ) ^ b.primeFactors.card * (b : ℝ) ^ 4 * (b.divisors.card : ℝ)) *
        (m : ℝ) * Real.sqrt (8 * (4 ^ k : ℝ)) * Real.sqrt (16 * (D₁ : ℝ)) *
        ((L : ℝ) ^ 3 / B ^ 200) := mul_le_mul_of_nonneg_left hj (by positivity)
    _ = (((8 : ℝ) ^ a.primeFactors.card / (a : ℝ)) *
          ((54 : ℝ) ^ b.primeFactors.card * (b.divisors.card : ℝ))) *
        ((a : ℝ) ^ 2 * (b : ℝ) ^ 4 * (m : ℝ) * Real.sqrt (8 * (4 ^ k : ℝ)) *
           Real.sqrt (16 * (D₁ : ℝ)) * ((L : ℝ) ^ 3 / B ^ 200)) := by field_simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc
        _ ≤ (B ^ 16) ^ 2 * (B ^ 8) ^ 4 * B ^ 10 * (4 * B) *
            (4 * (L : ℝ)) * ((L : ℝ) ^ 3 / B ^ 200) := by gcongr
        _ = 16 * (L : ℝ) ^ 4 / B ^ 125 := by field_simp; norm_num
        _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_right₀ hb (by decide))

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
private lemma mid_l2_reduce {B J : ℝ} {D₁ L a b : ℕ}
    (hB : 1000000 ≤ B) (hD₁ : (D₁ : ℝ) ≤ (L : ℝ) ^ 2)
    (hj : J ≤ (L : ℝ) ^ 2 / B ^ 40) :
    localL2FI D₁ J a b ≤
      (((8 : ℝ) ^ a.primeFactors.card / (a : ℝ)) *
         ((54 : ℝ) ^ b.primeFactors.card * (b.divisors.card : ℝ))) *
      (16 * (L : ℝ) ^ 4 / B ^ 40) := by
  have hb0 : 0 < B := by linarith
  unfold localL2FI
  rw [mul_assoc _ J]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ (L : ℝ) ^ 2 / B ^ 40 * (16 * (L : ℝ) ^ 2) :=
      mul_le_mul hj (mul_le_mul_of_nonneg_left hD₁ (by norm_num)) (by positivity) (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
private lemma mid_weight_lift {M R L : ℕ} {B : ℝ}
    (hB : 1 ≤ B) (hM : 1 ≤ M) (hR : 1 ≤ R) (hR' : (R : ℝ) ≤ B ^ 8)
    (hmlog : (Real.log M + 1) ^ 8 ≤ B) (hrlog : (Real.log R + 1) ^ 128 ≤ B ^ 3)
    (S : Finset ℕ) {J : ℕ → ℕ → ℝ}
    (h : ∀ a b : ℕ, 1 ≤ a → a ≤ M → b ≤ R →
      J a b ≤ (((8 : ℝ) ^ a.primeFactors.card / (a : ℝ)) *
         ((54 : ℝ) ^ b.primeFactors.card * (b.divisors.card : ℝ))) *
      (16 * (L : ℝ) ^ 4 / B ^ 40)) :
    localCostFI S M R J ≤ 16 * (L : ℝ) ^ 4 / B ^ 28 := by
  have hb0 : 0 < B := by linarith
  have hw := mid_weight_sum hB hM hR hR' hmlog hrlog S
  have hmul := mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ 16 * (L : ℝ) ^ 4 / B ^ 40)
  unfold localCostFI at hmul ⊢
  simp only [Finset.sum_mul] at hmul
  refine le_trans ?_ (hmul.trans (le_of_eq (by field_simp)))
  refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => ?_
  have ha' := Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1
  exact h a b ha'.1 ha'.2 (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1).2

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
private lemma mid_real_pow {L : ℕ} {Y : ℝ} (h : Y = (L : ℝ) ^ ((1 : ℝ) / 1000))
    {a : ℝ} {b : ℕ} (hab : (1 : ℝ) / 1000 * b = a) : (L : ℝ) ^ a = Y ^ b := by
  rw [h, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), hab]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
theorem mid_slice_cost_fi {D D₁ L T q t k m M R : ℕ} {B C : ℝ}
    (hB : 1000000 ≤ B) (hY : B ^ 504 ≤ (L : ℝ) ^ ((1 : ℝ) / 1000))
    (hC : 0 < C) (hcy : C ≤ (L : ℝ) ^ ((1 : ℝ) / 1000))
    (hD : B ^ 169 ≤ (D : ℝ)) (hdu : (D : ℝ) ≤ (L : ℝ) ^ (101 / 100 : ℝ))
    (hD₁ : (D₁ : ℝ) ≤ (L : ℝ) ^ 2)
    (hT : (T : ℝ) ≤ B) (hq : B ^ 83 ≤ (q : ℝ)) (hqu : (q : ℝ) ≤ B ^ 84)
    (hlog : ((Nat.log 2 L + 1 : ℕ) : ℝ) ≤ B)
    (ht : ((t + 1 : ℕ) : ℝ) ≤ B) (ht' : (L : ℝ) ≤ 2 * ((2 ^ t : ℕ) : ℝ))
    (hk : (4 : ℝ) ^ k ≤ B ^ 2) (hm : (m : ℝ) ≤ B ^ 10)
    (hM : 1 ≤ M) (hR : 1 ≤ R) (hM' : (M : ℝ) ≤ B ^ 16) (hR' : (R : ℝ) ≤ B ^ 8)
    (hmlog : (Real.log M + 1) ^ 8 ≤ B) (hrlog : (Real.log R + 1) ^ 128 ≤ B ^ 3)
    (S : Finset ℕ) :
    sliceCostFI D D₁ L T q t k m S M R C (1 / 100) ≤ 16 * (L : ℝ) ^ 4 / B ^ 28 := by
  let Y := (L : ℝ) ^ ((1 : ℝ) / 1000)
  have hb : 1 ≤ B := by linarith
  have hby : B ≤ Y := (le_self_pow₀ hb (by decide : 504 ≠ 0)).trans hY
  have hy : 1 ≤ Y := hb.trans hby
  have hl : Y ^ 1000 = (L : ℝ) := by
    unfold Y
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hl' : 1 ≤ (L : ℝ) := hl ▸ one_le_pow₀ hy
  have h₁ : (L : ℝ) ^ ((1 : ℝ) / 4) = Y ^ 250 := mid_real_pow rfl (by norm_num)
  have h₂ : (L : ℝ) ^ ((99 : ℝ) / 100) = Y ^ 990 := mid_real_pow rfl (by norm_num)
  have hdu' : (D : ℝ) ≤ (L : ℝ) ^ 2 :=
    hdu.trans (by rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hl' (by norm_num))
  unfold sliceCostFI
  split_ifs with hp hh
  · rw [h₁] at hp
    apply mid_weight_lift hb hM hR hR' hmlog hrlog
    intro a b _ _ _
    exact mid_l2_reduce hB hD₁ (mid_pv_core hB hY hl hD hp hD₁ hT hq hqu)
  · rw [h₁] at hp
    rw [h₂] at hh
    apply mid_weight_lift hb hM hR hR' hmlog hrlog
    intro a b _ _ _
    exact mid_l2_reduce hB hD₁ (mid_hb_core hB hY hl (hlog.trans hby) hC hcy
      (le_of_not_ge hp) hh.le hD₁ hT hq hqu)
  · apply mid_weight_lift hb hM hR hR' hmlog hrlog
    intro a b ha ham hbr
    exact mid_linf_reduce hB hl' hD₁ ha ((Nat.cast_le.mpr ham).trans hM')
      ((Nat.cast_le.mpr hbr).trans hR') hk hm (mid_seam_core hB hY hl rfl ht ht' hdu' hD₁)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
theorem mid_squareFilters_card {A : Finset ℕ} {P : ℕ} :
    (squareFiltersFI A P).card ≤ P := by
  have hcard : (Finset.Icc 1 P).card = P := by simp
  refine le_trans ?_ hcard.le
  refine Finset.card_le_card_of_injOn (fun U => ∏ p ∈ U, p) ?_ ?_
  · intro U hU
    exact Finset.mem_Icc.mpr (squareFiltersFI_prod_bounds hU)
  · intro U hU V hV he
    have heq : ∀ W ∈ squareFiltersFI A P, (∏ p ∈ W, p).primeFactors = W := by
      intro W hW
      obtain ⟨d, _, hd⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hW).1
      apply Nat.primeFactors_prod
      exact fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hd hp)
    dsimp only at he
    rw [← heq U hU, ← heq V hV, he]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
private lemma mid_fejer_weight {D₀ L K : ℕ} {B δ : ℝ}
    (hB : 1000000 ≤ B) (hL : 0 < (L : ℝ)) (h0 : 2 ≤ D₀)
    (hscale : (L : ℝ) ^ 2 ≤ 8 * (D₀ : ℝ)) (hK : (K : ℝ) ≤ B ^ 12)
    (hd : 0 < δ) (hd' : 1 / δ ≤ B) :
    ((Finset.Icc (-(K : ℤ)) (K : ℤ)).card : ℝ) *
      ((2 * Real.pi * ((2 * δ ^ (-(1 : ℝ) / 2)) ^ 2) *
        ((D₀ : ℝ) ^ (-(1 : ℝ) / 4)) ^ 2) * (16 * (L : ℝ) ^ 4 / B ^ 28)) ≤
        (L : ℝ) ^ 3 / B ^ 12 := by
  have hb : 1 ≤ B := by linarith
  have hb0 : 0 < B := by linarith
  have hd0 : 0 < (D₀ : ℝ) := by exact_mod_cast (by omega : 0 < D₀)
  have hcount : ((Finset.Icc (-(K : ℤ)) (K : ℤ)).card : ℝ) ≤ 3 * B ^ 12 := by
    rw [Int.card_Icc, show ((K : ℤ) + 1 - -(K : ℤ)).toNat = 2 * K + 1 by omega]
    push_cast
    linarith only [hK, one_le_pow₀ hb (n := 12)]
  have hds : (δ ^ (-(1 : ℝ) / 2)) ^ 2 = 1 / δ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hd.le,
      show (-(1 : ℝ) / 2) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg hd.le,
      Real.rpow_one, one_div]
  have hds' : ((D₀ : ℝ) ^ (-(1 : ℝ) / 4)) ^ 2 = 1 / Real.sqrt (D₀ : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hd0.le]
    rw [show (-(1 : ℝ) / 4) * ((2 : ℕ) : ℝ) = -(1 / 2) by norm_num,
      Real.rpow_neg hd0.le, ← Real.sqrt_eq_rpow, one_div]
  have hds'' : 1 / Real.sqrt (D₀ : ℝ) ≤ 4 / (L : ℝ) := by
    have hpos := Real.sqrt_pos_of_pos hd0
    rw [div_le_div_iff₀ hpos hL]
    nlinarith only [hscale, Real.sq_sqrt hd0.le, hpos, hL, hd0]
  rw [mul_pow, hds, hds']
  calc
    _ ≤ 3 * B ^ 12 * ((2 * 4 * (2 ^ 2 * B) * (4 / (L : ℝ))) *
        (16 * (L : ℝ) ^ 4 / B ^ 28)) := by
      have hpi := Real.pi_lt_four.le
      gcongr
    _ ≤ _ := by
      field_simp
      nlinarith only [hB, le_self_pow₀ hb (by decide : 3 ≠ 0)]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
/-- Uniform logarithmic savings on a dyadic block after summing the square
filters, local correction weights and all Fejér modes. -/
theorem mid_fejer_clean_saving_fi :
    ∃ C > 0, ∃ L₀ : ℕ, ∀ {D D₀ D₁ L T k r M R K P : ℕ} {S A : Finset ℕ} {δ ε B : ℝ},
      1000000 ≤ B → B ^ 504 ≤ (L : ℝ) ^ ((1 : ℝ) / 1000) →
      C ≤ (L : ℝ) ^ ((1 : ℝ) / 1000) → L₀ ≤ L →
      B ^ 169 ≤ (D : ℝ) → (D : ℝ) ≤ (L : ℝ) ^ (101 / 100 : ℝ) →
      1 ≤ T → (T : ℝ) ≤ B → ((Nat.log 2 L + 1 : ℕ) : ℝ) ≤ B →
      2 ≤ D₀ → D₀ ≤ D₁ → D₁ ≤ 2 * D₀ → D₁ ≤ L ^ 2 →
      (L : ℝ) ^ 2 ≤ 8 * (D₀ : ℝ) →
      1 ≤ M → 1 ≤ R → (M : ℝ) ≤ B ^ 16 → (R : ℝ) ≤ B ^ 8 →
      (Real.log M + 1) ^ 8 ≤ B → (Real.log R + 1) ^ 128 ≤ B ^ 3 →
      1 ≤ r → (r : ℝ) ≤ B ^ 6 → (P : ℝ) ≤ B ^ 2 → (K : ℝ) ≤ B ^ 12 →
      (4 : ℝ) ^ k ≤ B ^ 2 → (∀ p ∈ S, Odd p) → A ⊆ oddSqfDyadicDiv D T →
      0 < δ → δ ≤ 1 / 16 → 1 / δ ≤ B → 0 < ε → ε ≤ δ / 4 →
      ∀ (w : ℕ → ℂ), (∀ d ∈ A, ‖w d‖ ≤ 1) →
      ∀ (β α : GaussianInt → ℂ), (∀ z, ‖β z‖ ≤ 1) → (∀ z, ‖α z‖ ≤ 1) →
      ‖localFormFI D₀ D₁ k r (prodTruncRatio S ∅ M R)
        (fun z y => (polarFejerKernel δ ε K z y : ℂ) * jacobiCleanSliceFI A w P z y) β α‖ ≤
      (L : ℝ) ^ 3 / B ^ 10 := by
  obtain ⟨C, hC, L₀, hbound⟩ := fejer_clean_jacobi_bound_fi (show (0 : ℝ) < 1 / 100 by norm_num)
  refine ⟨C, hC, max L₀ 2, ?_⟩
  intro D D₀ D₁ L T k r M R K P S A δ ε B hB hY hcy hL hD hdu hT htu hlog
    h0 h01 h12 h1L hscale hM hR hM' hR' hmlog hrlog hr hr' hP hK hk hS hA
    hd hd16 hd' he he' w hw β α hβ hα
  have hb : 1 ≤ B := by linarith
  have hb0 : 0 < B := by linarith
  have hby : B ≤ (L : ℝ) ^ ((1 : ℝ) / 1000) :=
    (le_self_pow₀ hb (by decide : 504 ≠ 0)).trans hY
  have hl : 2 ≤ L := (le_max_right _ _).trans hL
  have hl0 : 0 < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hD' : 1 ≤ D := by exact_mod_cast ((one_le_pow₀ hb).trans hD)
  let q := ⌈B ^ 83⌉₊
  let t := Nat.log 2 L
  have hq : B ^ 83 ≤ (q : ℝ) := Nat.le_ceil _
  have hqu : (q : ℝ) ≤ B ^ 84 := by
    have h1 : (q : ℝ) < B ^ 83 + 1 := Nat.ceil_lt_add_one (by positivity)
    rw [pow_succ]
    nlinarith only [h1, hB, one_le_pow₀ hb (n := 83)]
  have hq1 : 1 ≤ q := by exact_mod_cast ((one_le_pow₀ hb).trans hq)
  have hq2 : q ≤ 2 * D := by
    have h : (q : ℝ) ≤ (D : ℝ) :=
      hqu.trans ((pow_le_pow_right₀ hb (by decide : 84 ≤ 169)).trans hD)
    have h' : q ≤ D := by exact_mod_cast h
    omega
  have ht : 1 ≤ t := Nat.le_log_of_pow_le (by decide) (by simpa)
  have htL : 2 ^ t ≤ L := Nat.pow_log_le_self _ (by omega)
  have ht' : (L : ℝ) ≤ 2 * ((2 ^ t : ℕ) : ℝ) := by
    have h := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) L).le
    rw [pow_succ, mul_comm] at h
    exact_mod_cast h
  refine (hbound hr ((le_max_left _ _).trans hL) hD' hdu hq1 hq2 ht htL hT (htu.trans hby)
    h0 h01 h12 h1L hM hS hA hd hd16 he he' w hw β α hβ hα).trans ?_
  calc
    _ ≤ ∑ _U ∈ squareFiltersFI A P, (L : ℝ) ^ 3 / B ^ 12 := by
      refine Finset.sum_le_sum fun U hU => ?_
      have hu := (squareFiltersFI_prod_bounds hU).2
      have hmu : ((Nat.lcm r ((∏ p ∈ U, p) ^ 2) : ℕ) : ℝ) ≤ B ^ 10 := by
        have hn := Nat.le_of_dvd (Nat.mul_pos hr (pow_pos (squareFiltersFI_prod_bounds hU).1 2))
          (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
        have h₁ : ((∏ p ∈ U, p : ℕ) : ℝ) ≤ B ^ 2 := (Nat.cast_le.mpr hu).trans hP
        refine (Nat.cast_le.mpr hn).trans ?_
        rw [Nat.cast_mul, Nat.cast_pow]
        calc
          _ ≤ B ^ 6 * (B ^ 2) ^ 2 := by gcongr
          _ = _ := by ring
      have hcost := mid_slice_cost_fi hB hY hC hcy hD hdu (by exact_mod_cast h1L :
        (D₁ : ℝ) ≤ (L : ℝ) ^ 2) htu hq hqu hlog hlog ht' hk hmu hM hR hM' hR' hmlog hrlog S
      refine le_trans ?_ (mid_fejer_weight hB hl0 h0 hscale hK hd hd')
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcost (by positivity)) (by positivity)
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have hc : ((squareFiltersFI A P).card : ℝ) ≤ B ^ 2 :=
        (Nat.cast_le.mpr mid_squareFilters_card).trans hP
      exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans (le_of_eq (by field_simp))

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
private lemma mid_jacobi_split {A : Finset ℕ} {P : ℕ} {z y : GaussianInt}
    (w : ℕ → ℂ) :
    jacobiCleanSliceFI A w P z y =
      ∑ d ∈ A, jacobiCleanSliceFI {d} w P z y := by
  let f := fun (U : Finset ℕ) (d : ℕ) =>
    if U ⊆ d.primeFactors then
      (if (((∏ p ∈ U, p) ^ 2 : ℕ) : ℤ) ∣ gCross z y then
        (-1 : ℂ) ^ U.card * (if (d : ℤ) ∣ gCross z y
          then w d * (jacobiSym (z.re * y.re) d : ℂ) else 0)
        else 0)
    else 0
  have hex : ∀ H : Finset ℕ, jacobiCleanSliceFI H w P z y =
      ∑ U ∈ squareFiltersFI H P, ∑ d ∈ H, f U d := by
    intro H
    unfold jacobiCleanSliceFI
    refine Finset.sum_congr rfl fun U _ => ?_
    unfold jacobiSliceFI
    rw [Finset.sum_filter]
    by_cases hu : (((∏ p ∈ U, p) ^ 2 : ℕ) : ℤ) ∣ gCross z y
    · rw [ite_eq_left hu, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      simp only [f, hu, ↓reduceIte, mul_ite, mul_zero]
    · simp only [f, hu, ↓reduceIte, ite_self, Finset.sum_const_zero]
  rw [hex, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [hex]
  simp only [Finset.sum_singleton]
  symm
  apply Finset.sum_subset
  · intro U hU
    obtain ⟨hh, hp⟩ := Finset.mem_filter.mp hU
    simp only [Finset.singleton_biUnion] at hh
    exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨d, hd, hh⟩, hp⟩
  · intro U hU hnot
    have hn : ¬ U ⊆ d.primeFactors := by
      intro hs
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr
        ⟨d, Finset.mem_singleton_self _, Finset.mem_powerset.mpr hs⟩, (Finset.mem_filter.mp hU).2⟩)
    simp only [f, hn, ↓reduceIte]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
private lemma mid_local_split {D₀ D₁ k r M R K P : ℕ} {S A : Finset ℕ} {δ ε : ℝ}
    {w : ℕ → ℂ} {β α : GaussianInt → ℂ} :
    localFormFI D₀ D₁ k r (prodTruncRatio S ∅ M R)
      (fun z y => (polarFejerKernel δ ε K z y : ℂ) * jacobiCleanSliceFI A w P z y) β α =
      ∑ d ∈ A, localFormFI D₀ D₁ k r (prodTruncRatio S ∅ M R)
      (fun z y => (polarFejerKernel δ ε K z y : ℂ) * jacobiCleanSliceFI {d} w P z y) β α := by
  unfold localFormFI
  rw [Finset.sum_comm (s := A)]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_comm (s := A)]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hd : (r : ℤ) ∣ gCross z y
  · dsimp only
    rw [mid_jacobi_split (A := A)]
    simp only [hd, ↓reduceIte, Finset.mul_sum]
  · simp only [hd, ↓reduceIte, Finset.sum_const_zero]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
theorem mid_fejer_full_budget_fi :
    ∃ C > 0, ∃ L₀ : ℕ, ∀ {D₀ D₁ L T k r M R K P : ℕ} {S A : Finset ℕ} {δ ε B : ℝ},
      1000000 ≤ B → B ^ 504 ≤ (L : ℝ) ^ ((1 : ℝ) / 1000) →
      C ≤ (L : ℝ) ^ ((1 : ℝ) / 1000) → L₀ ≤ L →
      1 ≤ T → (T : ℝ) ≤ B → ((Nat.log 2 L + 1 : ℕ) : ℝ) ≤ B →
      2 ≤ D₀ → D₀ ≤ D₁ → D₁ ≤ 2 * D₀ → D₁ ≤ L ^ 2 →
      (L : ℝ) ^ 2 ≤ 8 * (D₀ : ℝ) →
      1 ≤ M → 1 ≤ R → (M : ℝ) ≤ B ^ 16 → (R : ℝ) ≤ B ^ 8 →
      (Real.log M + 1) ^ 8 ≤ B → (Real.log R + 1) ^ 128 ≤ B ^ 3 →
      1 ≤ r → (r : ℝ) ≤ B ^ 6 → (P : ℝ) ≤ B ^ 2 → (K : ℝ) ≤ B ^ 12 →
      (4 : ℝ) ^ k ≤ B ^ 2 → (∀ p ∈ S, Odd p) → (∀ d ∈ A, B ^ 170 ≤ (d : ℝ) ∧
        (d : ℝ) ≤ (L : ℝ) ^ (101 / 100 : ℝ) ∧ Odd d ∧ Squarefree d ∧ d.divisors.card ≤ T) →
      0 < δ → δ ≤ 1 / 16 → 1 / δ ≤ B → 0 < ε → ε ≤ δ / 4 →
      ∀ (w : ℕ → ℂ), (∀ d ∈ A, ‖w d‖ ≤ 1) →
      ∀ (β α : GaussianInt → ℂ), (∀ z, ‖β z‖ ≤ 1) → (∀ z, ‖α z‖ ≤ 1) →
      ‖localFormFI D₀ D₁ k r (prodTruncRatio S ∅ M R)
        (fun z y => (polarFejerKernel δ ε K z y : ℂ) * jacobiCleanSliceFI A w P z y) β α‖ ≤
      2 * (L : ℝ) ^ 3 / B ^ 9 := by
  obtain ⟨C, hC, L₀, hbound⟩ := mid_fejer_clean_saving_fi
  refine ⟨C, hC, max L₀ 2, ?_⟩
  intro D₀ D₁ L T k r M R K P S A δ ε B hB hY hcy hL hT htu hlog
    h0 h01 h12 h1L hscale hM hR hM' hR' hmlog hrlog hr hr' hP hK hk hS hA
    hd hd16 hd' he he' w hw β α hβ hα
  have hb : 1 ≤ B := by linarith
  have hb0 : 0 < B := by linarith
  have hl : 2 ≤ L := (le_max_right _ _).trans hL
  have hl' : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  let I := Finset.range (2 * (Nat.log 2 L + 1))
  have hmap : ∀ d ∈ A, Nat.log 2 d ∈ I := by
    intro d hd
    have h1 : (1 : ℝ) ≤ d := (one_le_pow₀ hb).trans (hA d hd).1
    have hn : 0 < d := by exact_mod_cast h1
    have hd' : d ≤ L ^ 2 := by
      have h : (d : ℝ) ≤ (L : ℝ) ^ 2 :=
        (hA d hd).2.1.trans (by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le hl' (by norm_num))
      exact_mod_cast h
    have hx : d < 2 ^ (2 * (Nat.log 2 L + 1)) := by
      rw [mul_comm, pow_mul]
      exact hd'.trans_lt (Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by decide) L) (by decide))
    exact Finset.mem_range.mpr (Nat.lt_of_not_ge (fun hbad =>
      (not_le_of_gt hx) ((Nat.pow_le_pow_right (by decide) hbad).trans
        (Nat.pow_log_le_self 2 hn.ne'))))
  rw [mid_local_split, ← Finset.sum_fiberwise_of_maps_to hmap]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ I, (L : ℝ) ^ 3 / B ^ 10 := by
      refine Finset.sum_le_sum fun i _ => ?_
      let A' := A.filter fun d => Nat.log 2 d = i
      change ‖∑ d ∈ A', _‖ ≤ _
      by_cases hne : A'.Nonempty
      · obtain ⟨d, hdmem⟩ := hne
        obtain ⟨hda, hi⟩ := Finset.mem_filter.mp hdmem
        obtain ⟨hlow, hhi, _⟩ := hA d hda
        have hn : 1 ≤ d := by exact_mod_cast (one_le_pow₀ hb).trans hlow
        have hdi : 2 ^ i ≤ d := hi ▸ Nat.pow_log_le_self _ (by omega : d ≠ 0)
        have hdi' : d < 2 * 2 ^ i := by
          rw [← hi, mul_comm, ← pow_succ]
          exact Nat.lt_pow_succ_log_self (by decide) _
        have hu : ((2 ^ i : ℕ) : ℝ) ≤ (L : ℝ) ^ (101 / 100 : ℝ) := (Nat.cast_le.mpr hdi).trans hhi
        have hlw : B ^ 169 ≤ ((2 ^ i : ℕ) : ℝ) := by
          have he : (d : ℝ) < 2 * ((2 ^ i : ℕ) : ℝ) := by exact_mod_cast hdi'
          rw [pow_succ] at hlow
          nlinarith only [hlow, he, mul_le_mul_of_nonneg_left
            (show (2 : ℝ) ≤ B by linarith) (by positivity : 0 ≤ B ^ 169)]
        have hs : A' ⊆ oddSqfDyadicDiv (2 ^ i) T := by
          intro n hn'
          obtain ⟨hna, hni⟩ := Finset.mem_filter.mp hn'
          obtain ⟨hlow', _, ho, hsf, ht⟩ := hA n hna
          have hn1 : 1 ≤ n := by exact_mod_cast (one_le_pow₀ hb).trans hlow'
          have hn2 : n < 2 * 2 ^ i := by
            rw [← hni, mul_comm, ← pow_succ]
            exact Nat.lt_pow_succ_log_self (by decide) _
          exact Finset.mem_filter.mpr ⟨mem_oddSqf_iff.mpr ⟨hn1, by omega, ho, hsf⟩,
            hni ▸ Nat.pow_log_le_self _ (by omega : n ≠ 0), ht⟩
        have hbb := hbound hB hY hcy ((le_max_left _ _).trans hL) hlw hu hT htu hlog
          h0 h01 h12 h1L hscale hM hR hM' hR' hmlog hrlog hr hr' hP hK hk hS hs
          hd hd16 hd' he he' w (fun j hj => hw j (Finset.mem_filter.mp hj).1) β α hβ hα
        rw [mid_local_split] at hbb
        exact hbb
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, norm_zero]
        positivity
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have hc : (I.card : ℝ) ≤ 2 * B := by
        unfold I
        rw [Finset.card_range, Nat.cast_mul, Nat.cast_ofNat]
        exact mul_le_mul_of_nonneg_left hlog (by norm_num)
      exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans (le_of_eq (by field_simp))

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
private lemma mid_four_pow_le {x : ℝ} (h : 4 ≤ Real.log x) {k : ℕ}
    (hk : k ≤ twoAdicCutoffK x) : (4 : ℝ) ^ k ≤ ((Real.log x) ^ 50) ^ 2 := by
  have hl : 0 < Real.log x := by linarith
  have hll := Real.log_nonneg (show 1 ≤ Real.log x by linarith)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hkc : (k : ℝ) ≤ 24 * Real.log (Real.log x) / Real.log 2 + 1 :=
    (Nat.cast_le.mpr hk).trans (Nat.ceil_lt_add_one (by positivity)).le
  have hmul := mul_le_mul_of_nonneg_right hkc hl2.le
  have hcancel : (24 * Real.log (Real.log x) / Real.log 2 + 1) * Real.log 2 =
      24 * Real.log (Real.log x) + Real.log 2 := by field_simp
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_pow, h4, Real.log_pow, Real.log_pow]
  have h2 := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith : 2 ≤ Real.log x)
  push_cast
  linarith only [hmul, hcancel, h2, hll]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
private lemma mid_log_two_le {L : ℕ} {x : ℝ} (hL : 1 ≤ L)
    (hx : (L : ℝ) ≤ x) (h : 10 ≤ Real.log x) :
    ((Nat.log 2 L + 1 : ℕ) : ℝ) ≤ (Real.log x) ^ 50 := by
  have he : (2 : ℝ) ^ Nat.log 2 L ≤ x := by
    refine le_trans ?_ hx
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : L ≠ 0)
  have ht := Real.log_le_log (by positivity) he
  rw [Real.log_pow] at ht
  push_cast
  have hl : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hmul := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) (Nat.log 2 L))
  refine le_trans ?_ (pow_le_pow_right₀ (by linarith : 1 ≤ Real.log x) (by decide : 2 ≤ 50))
  nlinarith only [ht, hmul, h]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
private lemma mid_log_cutoff_le {H : ℝ} {N n : ℕ} (hH : 10 ≤ H)
    (hll : 1000 * Real.log H ≤ H) (hN : 1 ≤ N) (hN' : (N : ℝ) ≤ H ^ n)
    (hn : n ≤ 800) :
    0 ≤ Real.log N + 1 ∧ Real.log N + 1 ≤ H := by
  have hp : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hq := Real.log_nonneg hp
  have ht := Real.log_le_log (by positivity) hN'
  rw [Real.log_pow] at ht
  have h8 := mul_le_mul_of_nonneg_right (by exact_mod_cast hn : (n : ℝ) ≤ 800)
    (Real.log_nonneg (by linarith : 1 ≤ H))
  constructor <;> linarith

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
private lemma mid_eventual_logs (n : ℕ) {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∀ᶠ x : ℝ in Filter.atTop, c * (Real.log x) ^ n ≤ x ^ a := by
  have hlim := isLittleO_log_rpow_rpow_atTop (n : ℝ) ha
  rw [Asymptotics.isLittleO_iff] at hlim
  filter_upwards [hlim (show (0 : ℝ) < 1 / c by positivity),
    Filter.eventually_ge_atTop (1 : ℝ)] with x hx hx1
  have hl := Real.log_nonneg hx1
  rw [Real.rpow_natCast, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)] at hx
  calc
    _ ≤ c * (1 / c * x ^ a) := mul_le_mul_of_nonneg_left hx hc.le
    _ = _ := by field_simp

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
private lemma mid_L_bounds {D₀ D₁ : ℕ} (h0 : 2 ≤ D₀) (h01 : D₀ ≤ D₁) (h12 : D₁ ≤ 2 * D₀) :
    let L := ⌈Real.sqrt (D₁ : ℝ)⌉₊
    1 ≤ L ∧ L ≤ D₁ ∧ D₁ ≤ L ^ 2 ∧ (L : ℝ) ^ 2 ≤ 8 * (D₀ : ℝ) := by
  intro L
  have hd : 1 ≤ (D₁ : ℝ) := by exact_mod_cast (by omega : 1 ≤ D₁)
  have hs : 1 ≤ Real.sqrt (D₁ : ℝ) := Real.one_le_sqrt.mpr hd
  have hl : Real.sqrt (D₁ : ℝ) ≤ L := Nat.le_ceil _
  have hu : (L : ℝ) ≤ Real.sqrt (D₁ : ℝ) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hs' := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) D₁)
  have h12' : (D₁ : ℝ) ≤ 2 * D₀ := by exact_mod_cast h12
  refine ⟨by exact_mod_cast hs.trans hl, Nat.ceil_le.mpr ?_, ?_, ?_⟩
  · nlinarith
  · have h : (D₁ : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith
    exact_mod_cast h
  · nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) L)
      (by linarith : (L : ℝ) ≤ 2 * Real.sqrt (D₁ : ℝ)) 2]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
private lemma mid_growth {x : ℝ} {D₀ D₁ : ℕ}
    (hx : 1 ≤ x) (hx' : 2 ≤ x ^ ((1 : ℝ) / 20))
    (hH : (Real.log x) ^ 25200 ≤ x ^ ((1 : ℝ) / 10000))
    (hd : ⌊x ^ ((1 : ℝ) / 4)⌋₊ ≤ D₀) (h01 : D₀ ≤ D₁) :
    ((Real.log x) ^ 50) ^ 504 ≤
      (⌈Real.sqrt (D₁ : ℝ)⌉₊ : ℝ) ^ ((1 : ℝ) / 1000) := by
  have hx0 : 0 < x := by linarith
  have hpow : x ^ ((1 : ℝ) / 5) + 1 ≤ x ^ ((1 : ℝ) / 4) := by
    have h1 := Real.one_le_rpow hx (by norm_num : (0 : ℝ) ≤ 1 / 5)
    calc
      _ ≤ x ^ ((1 : ℝ) / 5) * x ^ ((1 : ℝ) / 20) := by nlinarith only [h1,hx']
      _ = _ := by rw [← Real.rpow_add hx0]; norm_num
  have h5 : x ^ ((1 : ℝ) / 5) ≤ (D₁ : ℝ) := by
    have hle : (⌊x ^ ((1 : ℝ) / 4)⌋₊ : ℝ) ≤ D₁ := by exact_mod_cast hd.trans h01
    linarith only [hpow, hle, Nat.lt_floor_add_one (x ^ ((1 : ℝ) / 4))]
  have hs : x ^ ((1 : ℝ) / 10) ≤ (⌈Real.sqrt (D₁ : ℝ)⌉₊ : ℝ) := by
    refine le_trans ?_ (Nat.le_ceil _)
    rw [Real.le_sqrt (by positivity) (by positivity)]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le,
      show ((1 : ℝ) / 10) * ((2 : ℕ) : ℝ) = 1 / 5 by norm_num]
    exact h5
  have hr := Real.rpow_le_rpow (by positivity) hs (by norm_num : (0 : ℝ) ≤ 1 / 1000)
  rw [← Real.rpow_mul hx0.le, show (1 : ℝ) / 10 * (1 / 1000) = 1 / 10000 by norm_num] at hr
  rw [← pow_mul]
  exact hH.trans hr

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
/-- The full middle interval, with all logarithmic cutoffs expressed in x.
The bounded weights and modulus subset can be chosen independently for each x. -/
theorem mid_fejer_x_saving_fi :
    ∃ X₀ : ℝ, 16 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x →
    ∀ {D₀ D₁ k r M R K P : ℕ} {S A : Finset ℕ} {δ ε : ℝ},
      ⌊x ^ ((1 : ℝ) / 4)⌋₊ ≤ D₀ → 2 ≤ D₀ → D₀ ≤ D₁ → D₁ ≤ 2 * D₀ →
      (D₁ : ℝ) ≤ x → k ≤ twoAdicCutoffK x →
      1 ≤ M → 1 ≤ R → (M : ℝ) ≤ (Real.log x) ^ 800 → (R : ℝ) ≤ (Real.log x) ^ 400 →
      1 ≤ r → (r : ℝ) ≤ (Real.log x) ^ 300 → (P : ℝ) ≤ (Real.log x) ^ 100 →
      (K : ℝ) ≤ (Real.log x) ^ 600 → (∀ p ∈ S, Odd p) →
      (∀ d ∈ A, ⌊(Real.log x) ^ 8500⌋₊ < d ∧ d ≤ largeDThreshold D₁ ∧
        Odd d ∧ Squarefree d ∧ d.divisors.card ≤ ⌊(Real.log x) ^ 40⌋₊) →
      0 < δ → δ ≤ 1 / 16 → 1 / δ ≤ (Real.log x) ^ 50 → 0 < ε → ε ≤ δ / 4 →
      ∀ (w : ℕ → ℂ), (∀ d ∈ A, ‖w d‖ ≤ 1) →
      ∀ (β α : GaussianInt → ℂ), (∀ z, ‖β z‖ ≤ 1) → (∀ z, ‖α z‖ ≤ 1) →
      ‖localFormFI D₀ D₁ k r (prodTruncRatio S ∅ M R)
        (fun z y => (polarFejerKernel δ ε K z y : ℂ) * jacobiCleanSliceFI A w P z y) β α‖ ≤
      (D₁ : ℝ) * Real.sqrt (D₁ : ℝ) / (Real.log x) ^ 449 := by
  obtain ⟨C, hC, L₀, hbound⟩ := mid_fejer_full_budget_fi
  have ht := Real.tendsto_log_atTop
  have hg := mid_eventual_logs 25200 (by norm_num : (0 : ℝ) < 1 / 10000)
    (by norm_num : (0 : ℝ) < 1)
  have hg' := mid_eventual_logs 0 (by norm_num : (0 : ℝ) < 1 / 20)
    (by norm_num : (0 : ℝ) < 2)
  have hj := ht.eventually (mid_eventual_logs 1 (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 1000))
  have hlarge := ht.eventually (Filter.eventually_ge_atTop (max 1000000 (max C (L₀ : ℝ))))
  obtain ⟨X, hx⟩ := Filter.eventually_atTop.mp ((hg.and hg').and (hj.and hlarge))
  refine ⟨max 16 X, le_max_left _ _, ?_⟩
  intro x hx' D₀ D₁ k r M R K P S A δ ε hd h0 h01 h12 h1x hk hM hR hM' hR' hr hr'
    hP hK hS hA hd0 hd16 hd' he he' w hw β α hβ hα
  obtain ⟨h16, hX⟩ := max_le_iff.mp hx'
  obtain ⟨⟨hpow, hpow'⟩, hll, hlarge'⟩ := hx x hX
  simp only [one_mul, pow_zero, mul_one] at hpow hpow'
  simp only [pow_one, Real.rpow_one] at hll
  obtain ⟨hH, hc, hl⟩ := (max_le_iff.mp hlarge').imp_right max_le_iff.mp
  let H := Real.log x
  let B := H ^ 50
  let L := ⌈Real.sqrt (D₁ : ℝ)⌉₊
  have hh : 1 ≤ H := by unfold H; linarith
  have hh0 : 0 < H := by linarith
  have hhb : H ≤ B := le_self_pow₀ hh (by decide)
  have hb : 1 ≤ B := hh.trans hhb
  have hY : B ^ 504 ≤ (L : ℝ) ^ ((1 : ℝ) / 1000) :=
    mid_growth (by linarith) hpow' hpow hd h01
  have hbY : B ≤ (L : ℝ) ^ ((1 : ℝ) / 1000) :=
    (le_self_pow₀ hb (by decide : 504 ≠ 0)).trans hY
  obtain ⟨hl1, hld, hdL, hsc⟩ := mid_L_bounds h0 h01 h12
  have hl1' : (1 : ℝ) ≤ L := by exact_mod_cast hl1
  have hL : L₀ ≤ L := by
    have ht' := hl.trans (hhb.trans hbY)
    exact_mod_cast ht'.trans (Real.rpow_le_self_of_one_le hl1' (by norm_num))
  have hlog := mid_log_two_le hl1 ((Nat.cast_le.mpr hld).trans h1x)
    (by linarith : 10 ≤ Real.log x)
  let T := ⌊H ^ 40⌋₊
  have hT : 1 ≤ T := Nat.le_floor (by rw [Nat.cast_one]; exact one_le_pow₀ hh)
  have ht' : (T : ℝ) ≤ B := (Nat.floor_le (by positivity : 0 ≤ H ^ 40)).trans
    (pow_le_pow_right₀ hh (by decide))
  have hab : ∀ d ∈ A, B ^ 170 ≤ (d : ℝ) ∧
        (d : ℝ) ≤ (L : ℝ) ^ (101 / 100 : ℝ) ∧ Odd d ∧ Squarefree d ∧ d.divisors.card ≤ T := by
    intro d hdm
    obtain ⟨hlo, hhi, hrest⟩ := hA d hdm
    refine ⟨?_, (Nat.cast_le.mpr hhi).trans (Nat.floor_le (by positivity)), hrest⟩
    unfold B H
    rw [← pow_mul]
    have hhh : ((⌊(Real.log x) ^ 8500⌋₊ + 1 : ℕ) : ℝ) ≤ (d : ℝ) :=
      Nat.cast_le.mpr hlo
    rw [Nat.cast_add, Nat.cast_one] at hhh
    exact (Nat.lt_floor_add_one ((Real.log x) ^ 8500)).le.trans hhh
  have hmlog : (Real.log M + 1) ^ 8 ≤ B := by
    have ht'' := mid_log_cutoff_le (by linarith : 10 ≤ Real.log x) hll hM hM' le_rfl
    exact (pow_le_pow_left₀ ht''.1 ht''.2 8).trans (pow_le_pow_right₀ hh (by decide))
  have hrlog : (Real.log R + 1) ^ 128 ≤ B ^ 3 := by
    have ht'' := mid_log_cutoff_le (by linarith : 10 ≤ Real.log x) hll hR hR' (by decide)
    unfold B
    rw [← pow_mul]
    exact (pow_le_pow_left₀ ht''.1 ht''.2 128).trans (pow_le_pow_right₀ hh (by decide))
  have hmB : (M : ℝ) ≤ B ^ 16 := by unfold B; rw [← pow_mul]; exact hM'
  have hrB : (R : ℝ) ≤ B ^ 8 := by unfold B; rw [← pow_mul]; exact hR'
  have hrB' : (r : ℝ) ≤ B ^ 6 := by unfold B; rw [← pow_mul]; exact hr'
  have hpB : (P : ℝ) ≤ B ^ 2 := by unfold B; rw [← pow_mul]; exact hP
  have hkB : (K : ℝ) ≤ B ^ 12 := by unfold B; rw [← pow_mul]; exact hK
  have hhB : 1000000 ≤ B := hH.trans hhb
  have hs := hbound hhB hY (hc.trans (hhb.trans hbY)) hL hT ht' hlog h0 h01 h12 hdL hsc
    hM hR hmB hrB hmlog hrlog hr hrB' hpB hkB (mid_four_pow_le (by linarith) hk)
    hS hab hd0 hd16 hd' he he' w hw β α hβ hα
  refine hs.trans ?_
  have hroot := Real.one_le_sqrt.mpr (show (1 : ℝ) ≤ D₁ by exact_mod_cast (by omega : 1 ≤ D₁))
  have hL2 : (L : ℝ) ≤ 2 * Real.sqrt (D₁ : ℝ) := by
    have hlt : (L : ℝ) < Real.sqrt (D₁ : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  calc
    _ ≤ 2 * (2 * Real.sqrt (D₁ : ℝ)) ^ 3 / B ^ 9 := by gcongr
    _ = 16 * (D₁ : ℝ) * Real.sqrt (D₁ : ℝ) / B ^ 9 := by
      rw [mul_pow, pow_succ (Real.sqrt _), Real.sq_sqrt (by positivity)]
      ring
    _ ≤ H * (D₁ : ℝ) * Real.sqrt (D₁ : ℝ) / B ^ 9 := by
      have h16' : 16 ≤ H := by unfold H; linarith
      gcongr
    _ = _ := by
      change _ = (D₁ : ℝ) * Real.sqrt (D₁ : ℝ) / H ^ 449
      unfold B
      rw [← pow_mul, show 50 * 9 = 449 + 1 by decide, pow_succ]
      field_simp

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators Classical


noncomputable def midModuliFI (x : ℝ) (N : ℕ) : Finset ℕ :=
  (Finset.Icc 2 (largeDThreshold N)).filter fun d =>
    ⌊(Real.log x) ^ 8500⌋₊ < d ∧ Odd d ∧ Squarefree d ∧ d.divisors.card ≤ ⌊(Real.log x) ^ 40⌋₊

noncomputable def midCharFI (x : ℝ) (N : ℕ) :=
  jacobiCleanSliceFI (midModuliFI x N) (fun d => (jacWeightBig (P0Clean x) d : ℂ)) (P0Clean x)

private lemma mid_mod_spec {x : ℝ} {N d : ℕ} (hd : d ∈ midModuliFI x N) :
    1 ≤ d ∧ Odd d ∧ Squarefree d := by
  obtain ⟨hi, _, ho, hs, _⟩ := Finset.mem_filter.mp hd
  exact ⟨le_trans (by decide : 1 ≤ 2) (Finset.mem_Icc.mp hi).1, ho, hs⟩

private lemma mid_weight_bound (P d : ℕ) : ‖(jacWeightBig P d : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (jacWeightBig_bounds P d).1]
  exact (jacWeightBig_bounds P d).2

/-- The combined index d times the product of the square-filter primes
determines d by taking its radical and then recovers the filter by division. -/
theorem norm_jacobiCleanSliceFI_le_card {A B : Finset ℕ} {P : ℕ}
    (hA : ∀ d ∈ A, 1 ≤ d ∧ Odd d ∧ Squarefree d)
    {w : ℕ → ℂ} (hw : ∀ d ∈ A, ‖w d‖ ≤ 1) (z y : GaussianInt)
    (hB : ∀ d ∈ A, ∀ b : ℕ, 1 ≤ b → b ≤ P → d * b ∣ (gCross z y).natAbs → d * b ∈ B) :
    ‖jacobiCleanSliceFI A w P z y‖ ≤ (B.card : ℝ) := by
  let f (i : Finset ℕ × ℕ) := i.2 * ∏ p ∈ i.1, p
  let V := (squareFiltersFI A P ×ˢ A).filter fun i =>
    i.1 ⊆ i.2.primeFactors ∧ f i ∣ (gCross z y).natAbs
  let g (i : Finset ℕ × ℕ) := (-1 : ℂ) ^ i.1.card *
    (w i.2 * (jacobiSym (z.re * y.re) i.2 : ℂ))
  have he : jacobiCleanSliceFI A w P z y = ∑ i ∈ V, g i := by
    unfold V jacobiCleanSliceFI
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun U _ => ?_
    unfold jacobiSliceFI
    rw [Finset.sum_filter]
    split_ifs with h
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      by_cases hs : U ⊆ d.primeFactors
      · have hb : (∏ p ∈ U, p) ∣ d := by
          conv_rhs => rw [← Nat.prod_primeFactors_of_squarefree (hA d hd).2.2]
          exact Finset.prod_dvd_prod_of_subset _ _ id hs
        have h' := Int.natCast_dvd.mp h
        simp only [f, g, hs, true_and, cross_sq_dvd_iff_fi (hA d hd).2.2 hb,
          Int.natCast_dvd, h', and_true, ↓reduceIte, mul_ite, mul_zero]
      · simp [hs]
    · symm
      refine Finset.sum_eq_zero fun d hd => ite_eq_right fun hmem => ?_
      have hb : (∏ p ∈ U, p) ∣ d := by
        conv_rhs => rw [← Nat.prod_primeFactors_of_squarefree (hA d hd).2.2]
        exact Finset.prod_dvd_prod_of_subset _ _ id hmem.1
      exact h (Int.natCast_dvd.mpr ((cross_sq_dvd_iff_fi (hA d hd).2.2 hb).mp hmem.2).2)
  have hs : ∀ i ∈ V, natRad (f i) = i.2 ∧ (∏ p ∈ i.1, p).primeFactors = i.1 := by
    rintro ⟨U,d⟩ hi
    obtain ⟨hp, hU, _⟩ := Finset.mem_filter.mp hi
    obtain ⟨hup, hd⟩ := Finset.mem_product.mp hp
    obtain ⟨hd1, _, hsq⟩ := hA d hd
    have hu := Nat.primeFactors_prod (s := U) fun p h => Nat.prime_of_mem_primeFactors (hU h)
    refine ⟨?_, hu⟩
    have hu1 := (squareFiltersFI_prod_bounds hup).1
    change (∏ p ∈ (d * ∏ q ∈ U, q).primeFactors, p) = d
    rw [Nat.primeFactors_mul (Nat.ne_of_gt hd1) (Nat.ne_of_gt hu1), hu,
      Finset.union_eq_left.mpr hU, Nat.prod_primeFactors_of_squarefree hsq]
  have hc : V.card ≤ B.card := by
    apply Finset.card_le_card_of_injOn f
    · intro i hi
      obtain ⟨hp, _, hdv⟩ := Finset.mem_filter.mp hi
      obtain ⟨hu, hd⟩ := Finset.mem_product.mp hp
      obtain ⟨h1, h2⟩ := squareFiltersFI_prod_bounds hu
      exact hB i.2 hd _ h1 h2 hdv
    · rintro ⟨U,d⟩ hi ⟨U',d'⟩ hj hij
      have hd : d = d' := (hs _ hi).1.symm.trans ((congrArg natRad hij).trans (hs _ hj).1)
      subst d'
      have hpos := (hA d (Finset.mem_product.mp (Finset.mem_filter.mp hi).1).2).1
      have hprod : (∏ p ∈ U, p) = ∏ p ∈ U', p := Nat.eq_of_mul_eq_mul_left hpos hij
      have hu : U = U' := (hs _ hi).2.symm.trans ((congrArg Nat.primeFactors hprod).trans (hs _ hj).2)
      rw [hu]
  rw [he]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => (1 : ℝ)) ?_).trans ?_)
  · intro i hi
    have hd := (Finset.mem_product.mp (Finset.mem_filter.mp hi).1).2
    simp only [g, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    rcases jacobiSym.trichotomy (z.re * y.re) i.2 with h | h | h <;> simp [h, hw i.2 hd]
  · simpa using (Nat.cast_le.mpr hc : (V.card : ℝ) ≤ B.card)

lemma midCharFI_nonzero {z y : GaussianInt} (x : ℝ) (N : ℕ) (h : gCross z y ≠ 0) :
    ‖midCharFI x N z y‖ ≤ ((gCross z y).natAbs.divisors.card : ℝ) :=
  norm_jacobiCleanSliceFI_le_card (fun _ hd => mid_mod_spec hd) (fun _ _ => mid_weight_bound _ _) z y
    fun _ _ _ _ _ hd => Nat.mem_divisors.mpr ⟨hd, Int.natAbs_ne_zero.mpr h⟩

lemma midCharFI_uniform (x : ℝ) (N : ℕ) (z y : GaussianInt) :
    ‖midCharFI x N z y‖ ≤ (largeDThreshold N : ℝ) * (P0Clean x : ℝ) := by
  let B := Finset.Icc 1 (largeDThreshold N * P0Clean x)
  refine (norm_jacobiCleanSliceFI_le_card (B := B) (A := midModuliFI x N)
    (fun _ hd => mid_mod_spec hd) (fun _ _ => mid_weight_bound _ _) z y ?_).trans ?_
  · intro d hd b hb1 hb _
    exact Finset.mem_Icc.mpr ⟨Nat.mul_pos (mid_mod_spec hd).1 hb1,
      Nat.mul_le_mul (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).2 hb⟩
  · simp [B]

set_option maxHeartbeats 900000 in
/-- A refinement of abs_prodTruncRatio_le. Pay for the bad divisor's
multiplicity using its truncation, leaving one divisor count for the character. -/
theorem abs_prodTruncRatio_one_tau_fi :
    ∃ C_bad : ℝ, 0 < C_bad ∧ ∀ {P₀ M₁ M₂ : ℕ}, 1 ≤ M₁ → 1 ≤ M₂ →
      ∀ {S₂ S₀ : Finset ℕ}, S₂ ⊆ oddPrimesLe P₀ → S₀ ⊆ oddPrimesLe P₀ →
      ∀ {z₁ z₂ : GaussianInt}, IsPrimitive z₁ → IsPrimitive z₂ → gCross z₁ z₂ ≠ 0 →
      |prodTruncRatio S₂ S₀ M₁ M₂ z₁ z₂| ≤
        (Real.log (M₁ : ℝ) + 1) ^ 4 * (C_bad * (M₂ : ℝ) ^ ((1 : ℝ) / 1000)) *
          ((gCross z₁ z₂).natAbs.divisors.card : ℝ) := by
  obtain ⟨C, hC, hC_le⟩ := divisor_card_le_rpow (by norm_num : (0 : ℝ) < 1 / 5000)
  let C_bad := C ^ 5
  have hCbad_pos : 0 < C_bad := by unfold C_bad; positivity
  refine ⟨C_bad, hCbad_pos, ?_⟩
  intro P₀ M₁ M₂ hM₁ hM₂ S₂ S₀ hS2 hS0 z₁ z₂ hz₁ hz₂ hcross
  set Δ := (gCross z₁ z₂).natAbs
  have hΔ_pos : 0 < Δ := Int.natAbs_pos.mpr hcross
  have hterm_le : ∀ a₀ ∈ sqfSupportSet S₀ M₁, ∀ a₁ ∈ sqfSupportSet S₂ M₁,
      ∀ a₂ ∈ (fullSupportSet S₂ M₂).filter (fun a₂ => Nat.Coprime a₁ a₂),
      |tripleLocalWeight a₀ a₁ a₂ z₁ z₂| ≤
        ((a₀.divisors.card : ℝ) / (a₀ : ℝ)) * ((a₁.divisors.card : ℝ) / (a₁ : ℝ)) *
          (if a₂ ∣ Δ then C_bad * (M₂ : ℝ) ^ ((1 : ℝ) / 1000) else 0) := by
    intro a₀ ha₀ a₁ ha₁ a₂ ha₂
    rcases Finset.mem_filter.mp ha₀ with ⟨ha0I, ha0_sqf, ha0_pf⟩
    rcases Finset.mem_filter.mp ha₁ with ⟨ha1I, ha1_sqf, ha1_pf⟩
    rcases Finset.mem_filter.mp ha₂ with ⟨ha2F, _⟩
    rcases Finset.mem_filter.mp ha2F with ⟨ha2I, ha2_pf⟩
    have ha0_ge1 : 1 ≤ a₀ := (Finset.mem_Icc.mp ha0I).1
    have ha1_ge1 : 1 ≤ a₁ := (Finset.mem_Icc.mp ha1I).1
    have ha2_ge1 : 1 ≤ a₂ := (Finset.mem_Icc.mp ha2I).1
    have ha2_leM2 : a₂ ≤ M₂ := (Finset.mem_Icc.mp ha2I).2
    unfold tripleLocalWeight
    by_cases hcond : (a₀ : ℤ) ∣ gCross z₁ z₂ ∧
        (∀ p ∈ a₁.primeFactors, (p : ℤ) ∣ gCross z₁ z₂ ∧ ¬ ((p ^ 2 : ℕ) : ℤ) ∣ gCross z₁ z₂ ∧ ¬ (p : ℤ) ∣ z₁.re) ∧
        (∀ p ∈ a₂.primeFactors,
          ((p ^ a₂.factorization p : ℕ) : ℤ) ∣ gCross z₁ z₂ ∧
          ¬ ((p ^ (a₂.factorization p + 1) : ℕ) : ℤ) ∣ gCross z₁ z₂ ∧
          (2 ≤ a₂.factorization p ∨ (p : ℤ) ∣ z₁.re))
    · rw [ite_eq_left hcond]
      have ha2_dvd : a₂ ∣ Δ := by
        rw [Nat.prod_primeFactors_pow_factorization (by omega : a₂ ≠ 0)]
        have haux : ∀ S ⊆ a₂.primeFactors, (∏ p ∈ S, p ^ a₂.factorization p) ∣ Δ := by
          intro S hS
          induction S using Finset.induction_on with
          | empty => simp
          | insert p s hp ih =>
            have hpp := Nat.prime_of_mem_primeFactors (hS (Finset.mem_insert_self p s))
            have hs_sub := Finset.Subset.trans (Finset.subset_insert p s) hS
            have hcop : Nat.Coprime (p ^ a₂.factorization p) (∏ q ∈ s, q ^ a₂.factorization q) :=
              Nat.Coprime.prod_right fun q hq =>
                ((Nat.coprime_primes hpp (Nat.prime_of_mem_primeFactors (hs_sub hq))).mpr (fun h => hp (h ▸ hq))).pow _ _
            rw [Finset.prod_insert hp]
            exact hcop.mul_dvd_of_dvd_of_dvd (Int.natCast_dvd.mp (hcond.2.2 p (hS (Finset.mem_insert_self p s))).1) (ih hs_sub)
        exact haux a₂.primeFactors subset_rfl
      rw [ite_eq_left ha2_dvd, abs_mul, abs_mul, Finset.abs_prod, Finset.abs_prod, Finset.abs_prod]
      have h2_le_tau : ∀ n : ℕ, 1 ≤ n → (2 : ℝ) ^ n.primeFactors.card ≤ (n.divisors.card : ℝ) := fun n hn => by
        have hN : 2 ^ n.primeFactors.card ≤ n.divisors.card := by
          rw [Nat.card_divisors (by omega : n ≠ 0), ← Finset.prod_const]
          exact Finset.prod_le_prod fun p hp => by
            have hpp := Nat.prime_of_mem_primeFactors hp
            have h1 : 1 ≤ n.factorization p := (hpp.pow_dvd_iff_le_factorization (by omega : n ≠ 0)).mp (by simpa using Nat.dvd_of_mem_primeFactors hp)
            omega
        exact_mod_cast hN
      have h0 : ∏ p ∈ a₀.primeFactors, |δF0Local p z₁ z₂| ≤ (a₀.divisors.card : ℝ) / (a₀ : ℝ) := by
        have hpr : (a₀ : ℝ) = ∏ p ∈ a₀.primeFactors, (p : ℝ) := by rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree ha0_sqf]
        calc ∏ p ∈ a₀.primeFactors, |δF0Local p z₁ z₂|
            ≤ ∏ p ∈ a₀.primeFactors, (2 / (p : ℝ)) := Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun p hp =>
              abs_δF0Local_le (mem_oddPrimesLe_iff.mp (hS0 (ha0_pf hp))).1 (mem_oddPrimesLe_iff.mp (hS0 (ha0_pf hp))).2.1 z₁ z₂
          _ = (2 : ℝ) ^ a₀.primeFactors.card / (a₀ : ℝ) := by rw [Finset.prod_div_distrib, Finset.prod_const, hpr]
          _ ≤ (a₀.divisors.card : ℝ) / (a₀ : ℝ) := div_le_div_of_nonneg_right (h2_le_tau a₀ ha0_ge1) (Nat.cast_nonneg _)
      have h1 : ∏ p ∈ a₁.primeFactors, |δCleanLocal p z₁ z₂| ≤ (a₁.divisors.card : ℝ) / (a₁ : ℝ) := by
        have hpr : (a₁ : ℝ) = ∏ p ∈ a₁.primeFactors, (p : ℝ) := by rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree ha1_sqf]
        calc ∏ p ∈ a₁.primeFactors, |δCleanLocal p z₁ z₂|
            ≤ ∏ p ∈ a₁.primeFactors, (2 / (p : ℝ)) := Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun p hp =>
              abs_δCleanLocal_le (mem_oddPrimesLe_iff.mp (hS2 (ha1_pf hp))).1 (mem_oddPrimesLe_iff.mp (hS2 (ha1_pf hp))).2.1 z₁ z₂
          _ = (2 : ℝ) ^ a₁.primeFactors.card / (a₁ : ℝ) := by rw [Finset.prod_div_distrib, Finset.prod_const, hpr]
          _ ≤ (a₁.divisors.card : ℝ) / (a₁ : ℝ) := div_le_div_of_nonneg_right (h2_le_tau a₁ ha1_ge1) (Nat.cast_nonneg _)
      have h2 : ∏ p ∈ a₂.primeFactors, |δBadLocal p (a₂.factorization p) z₁ z₂| ≤
          C_bad * (M₂ : ℝ) ^ ((1 : ℝ) / 1000) := by
        have htau_a2 : (a₂.divisors.card : ℝ) = ∏ p ∈ a₂.primeFactors, ((a₂.factorization p : ℝ) + 1) := by
          rw [Nat.card_divisors (by omega : a₂ ≠ 0), Nat.cast_prod]
          exact Finset.prod_congr rfl fun _ _ => by push_cast; rfl
        have h9 : (9 : ℝ) ^ a₂.primeFactors.card ≤ (a₂.divisors.card : ℝ) ^ 4 := by
          refine (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 9) (by norm_num : (9 : ℝ) ≤ 2 ^ 4) _).trans ?_
          rw [← pow_mul, mul_comm, pow_mul]
          exact pow_le_pow_left₀ (by positivity) (h2_le_tau _ ha2_ge1) _
        have hdiv := (hC_le a₂ ha2_ge1).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr ha2_leM2) (by norm_num)) hC.le)
        calc ∏ p ∈ a₂.primeFactors, |δBadLocal p (a₂.factorization p) z₁ z₂|
            ≤ ∏ p ∈ a₂.primeFactors, (9 * ((a₂.factorization p : ℝ) + 1)) :=
              Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun p hp =>
                abs_δBadLocal_le (mem_oddPrimesLe_iff.mp (hS2 (ha2_pf hp))).1 (mem_oddPrimesLe_iff.mp (hS2 (ha2_pf hp))).2.1 z₁ z₂ hz₁ hz₂
          _ = (9 : ℝ) ^ a₂.primeFactors.card * (a₂.divisors.card : ℝ) := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, htau_a2]
          _ ≤ (a₂.divisors.card : ℝ) ^ 4 * (a₂.divisors.card : ℝ) :=
            mul_le_mul_of_nonneg_right h9 (by positivity)
          _ = (a₂.divisors.card : ℝ) ^ 5 := by ring
          _ ≤ (C * (M₂ : ℝ) ^ ((1 : ℝ) / 5000)) ^ 5 := pow_le_pow_left₀ (by positivity) hdiv _
          _ = _ := by
            rw [mul_pow, ← Real.rpow_mul_natCast (by positivity)]
            norm_num [C_bad]
      exact mul_le_mul (mul_le_mul h0 h1 (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by positivity))
        h2 (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by positivity)
    · rw [ite_eq_right hcond, abs_zero]; split_ifs <;> positivity
  unfold prodTruncRatio
  have hsum_a2 : ∀ a₁ : ℕ,
      ∑ a₂ ∈ (fullSupportSet S₂ M₂).filter (fun a₂ => Nat.Coprime a₁ a₂),
        (if a₂ ∣ Δ then C_bad * (M₂ : ℝ) ^ ((1 : ℝ) / 1000) else 0) ≤
      (C_bad * (M₂ : ℝ) ^ ((1 : ℝ) / 1000)) * (Δ.divisors.card : ℝ) := by
    intro a₁
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hsub : ((fullSupportSet S₂ M₂).filter (fun a₂ => Nat.Coprime a₁ a₂)).filter (fun a₂ => a₂ ∣ Δ) ⊆ Δ.divisors :=
      fun a₂ ha₂ => Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp ha₂).2, hΔ_pos.ne'⟩
    have hc : ((((fullSupportSet S₂ M₂).filter (fun a₂ => Nat.Coprime a₁ a₂)).filter (fun a₂ => a₂ ∣ Δ)).card : ℝ) ≤
        (Δ.divisors.card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    calc _ ≤ (Δ.divisors.card : ℝ) * (C_bad * (M₂ : ℝ) ^ ((1 : ℝ) / 1000)) :=
          mul_le_mul_of_nonneg_right hc (by positivity)
      _ = (C_bad * (M₂ : ℝ) ^ ((1 : ℝ) / 1000)) * (Δ.divisors.card : ℝ) := by ring
  have hsum_sqf : ∀ S : Finset ℕ, ∑ a ∈ sqfSupportSet S M₁, ((a.divisors.card : ℝ) / (a : ℝ)) ≤
      (Real.log (M₁ : ℝ) + 1) ^ 2 := fun S =>
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)).trans
      (sum_divisors_div_le_sq hM₁)
  calc |∑ a₀ ∈ sqfSupportSet S₀ M₁, ∑ a₁ ∈ sqfSupportSet S₂ M₁,
        ∑ a₂ ∈ (fullSupportSet S₂ M₂).filter (fun a₂ => Nat.Coprime a₁ a₂), tripleLocalWeight a₀ a₁ a₂ z₁ z₂|
      ≤ ∑ a₀ ∈ sqfSupportSet S₀ M₁, ∑ a₁ ∈ sqfSupportSet S₂ M₁,
          ∑ a₂ ∈ (fullSupportSet S₂ M₂).filter (fun a₂ => Nat.Coprime a₁ a₂), |tripleLocalWeight a₀ a₁ a₂ z₁ z₂| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _))
    _ ≤ ∑ a₀ ∈ sqfSupportSet S₀ M₁, ∑ a₁ ∈ sqfSupportSet S₂ M₁,
          ∑ a₂ ∈ (fullSupportSet S₂ M₂).filter (fun a₂ => Nat.Coprime a₁ a₂),
            ((a₀.divisors.card : ℝ) / (a₀ : ℝ)) * ((a₁.divisors.card : ℝ) / (a₁ : ℝ)) *
              (if a₂ ∣ Δ then C_bad * (M₂ : ℝ) ^ ((1 : ℝ) / 1000) else 0) :=
        Finset.sum_le_sum fun a₀ ha₀ => Finset.sum_le_sum fun a₁ ha₁ =>
          Finset.sum_le_sum fun a₂ ha₂ => hterm_le a₀ ha₀ a₁ ha₁ a₂ ha₂
    _ ≤ ∑ a₀ ∈ sqfSupportSet S₀ M₁, ∑ a₁ ∈ sqfSupportSet S₂ M₁,
          ((a₀.divisors.card : ℝ) / (a₀ : ℝ)) * ((a₁.divisors.card : ℝ) / (a₁ : ℝ)) *
            ((C_bad * (M₂ : ℝ) ^ ((1 : ℝ) / 1000)) * (Δ.divisors.card : ℝ)) := by
        refine Finset.sum_le_sum fun a₀ _ => Finset.sum_le_sum fun a₁ _ => ?_
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hsum_a2 a₁) (by positivity)
    _ = (∑ a₀ ∈ sqfSupportSet S₀ M₁, ((a₀.divisors.card : ℝ) / (a₀ : ℝ))) *
        (∑ a₁ ∈ sqfSupportSet S₂ M₁, ((a₁.divisors.card : ℝ) / (a₁ : ℝ))) *
        ((C_bad * (M₂ : ℝ) ^ ((1 : ℝ) / 1000)) * (Δ.divisors.card : ℝ)) := by
        have h1 : ∀ a₀ : ℕ,
            ∑ a₁ ∈ sqfSupportSet S₂ M₁,
              ((a₀.divisors.card : ℝ) / (a₀ : ℝ)) * ((a₁.divisors.card : ℝ) / (a₁ : ℝ)) *
                ((C_bad * (M₂ : ℝ) ^ ((1 : ℝ) / 1000)) * (Δ.divisors.card : ℝ)) =
            ((a₀.divisors.card : ℝ) / (a₀ : ℝ)) *
              ((∑ a₁ ∈ sqfSupportSet S₂ M₁, ((a₁.divisors.card : ℝ) / (a₁ : ℝ))) *
                ((C_bad * (M₂ : ℝ) ^ ((1 : ℝ) / 1000)) * (Δ.divisors.card : ℝ))) := fun a₀ => by
          rw [Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
        simp_rw [h1, ← Finset.sum_mul]; ring
    _ ≤ (Real.log (M₁ : ℝ) + 1) ^ 2 * (Real.log (M₁ : ℝ) + 1) ^ 2 *
        ((C_bad * (M₂ : ℝ) ^ ((1 : ℝ) / 1000)) * (Δ.divisors.card : ℝ)) := by
        have hnn : 0 ≤ ∑ a ∈ sqfSupportSet S₂ M₁, ((a.divisors.card : ℝ) / (a : ℝ)) :=
          Finset.sum_nonneg fun _ _ => by positivity
        exact mul_le_mul_of_nonneg_right (mul_le_mul (hsum_sqf S₀) (hsum_sqf S₂) hnn (sq_nonneg _)) (by positivity)
    _ = (Real.log (M₁ : ℝ) + 1) ^ 4 * (C_bad * (M₂ : ℝ) ^ ((1 : ℝ) / 1000)) *
        (Δ.divisors.card : ℝ) := by ring

private lemma mid_support_zero {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    {z y : GaussianInt} (h : gCross z y = 0) :
    tripleLocalWeight 1 a b z y = if a = 1 ∧ b = 1 then 1 else 0 := by
  by_cases he : a = 1 ∧ b = 1
  · obtain ⟨rfl, rfl⟩ := he
    simp [tripleLocalWeight]
  rw [ite_eq_right he]
  unfold tripleLocalWeight
  refine ite_eq_right fun hc => he ⟨?_, ?_⟩
  · by_contra hne
    have hp := Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hne, Nat.minFac_dvd a, by omega⟩
    exact (hc.2.1 _ hp).2.1 (by rw [h]; exact dvd_zero _)
  · by_contra hne
    have hp := Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hne, Nat.minFac_dvd b, by omega⟩
    exact (hc.2.2 _ hp).2.1 (by rw [h]; exact dvd_zero _)

lemma prodTruncRatio_zero_cross_fi {M R : ℕ} (hM : 1 ≤ M) (hR : 1 ≤ R)
    (S : Finset ℕ) {z y : GaussianInt} (h : gCross z y = 0) :
    prodTruncRatio S ∅ M R z y = 1 := by
  have h0 : sqfSupportSet ∅ M = {1} := by
    ext n
    simp only [sqfSupportSet, Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hn,_⟩, _, hs⟩
      by_contra hne
      exact Finset.notMem_empty _ (hs (Nat.mem_primeFactors.mpr
        ⟨Nat.minFac_prime hne, Nat.minFac_dvd n, by omega⟩))
    · rintro rfl
      exact ⟨⟨le_rfl,hM⟩,squarefree_one,by simp⟩
  unfold prodTruncRatio
  rw [h0, Finset.sum_singleton, Finset.sum_eq_single_of_mem 1
    (by simp [sqfSupportSet,hM])]
  · rw [Finset.sum_eq_single_of_mem 1 (by simp [fullSupportSet,hR])]
    · simp [mid_support_zero (a := 1) (b := 1) le_rfl le_rfl h]
    · intro b hb hn
      rw [mid_support_zero le_rfl (Finset.mem_Icc.mp (Finset.mem_filter.mp
        (Finset.mem_filter.mp hb).1).1).1 h, ite_eq_right (fun hc => hn hc.2)]
  · intro a ha hn
    refine Finset.sum_eq_zero fun b hb => ?_
    rw [mid_support_zero (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
      (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1).1 h,
      ite_eq_right (fun hc => hn hc.1)]

/-- Inserting the common Euler base is a contraction for any uniform
bilinear bound. The two new coefficients have total mass 1 - p⁻⁴. -/
theorem mid_base_contraction_fi {ι : Type*} (s : Finset ι) (z y : ι → GaussianInt)
    (F : ι → ℂ) {B : ℝ}
    (h : ∀ u v : GaussianInt → ℂ, (∀ a, ‖u a‖ ≤ 1) → (∀ a, ‖v a‖ ≤ 1) →
      ‖∑ i ∈ s, u (z i) * v (y i) * F i‖ ≤ B)
    (S : Finset ℕ) (hs : ∀ p ∈ S, Nat.Prime p)
    (u v : GaussianInt → ℂ) (hu : ∀ a, ‖u a‖ ≤ 1) (hv : ∀ a, ‖v a‖ ≤ 1) :
    ‖∑ i ∈ s, u (z i) * v (y i) * F i * ((∏ p ∈ S, baseFactor p (z i) (y i) : ℝ) : ℂ)‖ ≤ B := by
  induction S using Finset.induction_on generalizing u v with
  | empty => simpa using h u v hu hv
  | insert p S hp ih =>
    let r : ℝ := 1 / (p : ℝ) ^ 2
    have hr : 0 ≤ r := by unfold r; positivity
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hs p (Finset.mem_insert_self _ _)).one_le
    have hr1 : 0 ≤ 1 - r := sub_nonneg.mpr ((div_le_one (by positivity)).mpr (one_le_pow₀ hp1))
    let t (w : GaussianInt → ℂ) (a : GaussianInt) := w a * (baseU p a : ℂ)
    let t' (w : GaussianInt → ℂ) (a : GaussianInt) := if (p : ℤ) ∣ a.norm then t w a else 0
    let G (a b : GaussianInt → ℂ) := ∑ i ∈ s, a (z i) * b (y i) * F i *
      ((∏ q ∈ S, baseFactor q (z i) (y i) : ℝ) : ℂ)
    have ht (w : GaussianInt → ℂ) (hw : ∀ a, ‖w a‖ ≤ 1) (a : GaussianInt) : ‖t w a‖ ≤ 1 := by
      simp only [t, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (baseU_nonneg _ _)]
      simpa only [one_mul] using mul_le_mul (hw a) (baseU_le_one p a) (baseU_nonneg p a) zero_le_one
    have ht' (w : GaussianInt → ℂ) (hw : ∀ a, ‖w a‖ ≤ 1) (a : GaussianInt) : ‖t' w a‖ ≤ 1 := by
      unfold t'
      split_ifs
      · exact ht w hw a
      · simp
    have hs' := fun q hq => hs q (Finset.mem_insert_of_mem hq)
    have h1 : ‖G (t u) (t v)‖ ≤ B := ih hs' _ _ (ht u hu) (ht v hv)
    have h2 : ‖G (t' u) (t' v)‖ ≤ B := ih hs' _ _ (ht' u hu) (ht' v hv)
    have hB := (norm_nonneg _).trans h1
    have he : (∑ i ∈ s, u (z i) * v (y i) * F i *
        ((∏ q ∈ insert p S, baseFactor q (z i) (y i) : ℝ) : ℂ)) =
        ((1-r : ℝ) : ℂ) * (G (t u) (t v) - (r : ℂ) * G (t' u) (t' v)) := by
      unfold G
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.prod_insert hp]
      by_cases hz : (p : ℤ) ∣ (z i).norm <;> by_cases hy : (p : ℤ) ∣ (y i).norm <;>
        simp [t', t, baseFactor, baseGN, hz, hy, r] <;> ring
    rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr1]
    refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hr1).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
    refine (mul_le_mul_of_nonneg_left (add_le_add h1 (mul_le_mul_of_nonneg_left h2 hr)) hr1).trans ?_
    nlinarith only [mul_nonneg (sq_nonneg r) hB]


noncomputable def midRawFI (x : ℝ) (N : ℕ) (z y : GaussianInt) : ℝ :=
  ∑ d ∈ (qClean z y).divisors.filter (fun d =>
      (1 < d ∧ ⌊(Real.log x) ^ 8500⌋₊ < d) ∧ d ≤ largeDThreshold N),
    (∏ p ∈ oddPrimesLe (P0Clean x) \ d.primeFactors, localF2NonJac (P0Clean x) z y p) *
      jacWeight d * (jacobiSym (z.re * y.re) d : ℝ)

noncomputable def midRatioFI (x : ℝ) :=
  prodTruncRatio (oddPrimesLe (P0Clean x)) ∅ ⌊(Real.log x) ^ 800⌋₊ (P0Clean x ^ 4)

noncomputable def midWeightFI (x : ℝ) (N : ℕ) (z y : GaussianInt) : ℂ :=
  (((∏ p ∈ oddPrimesLe (P0Clean x), baseFactor p z y) * midRatioFI x z y : ℝ) : ℂ) *
    midCharFI x N z y

lemma midRawFI_factor {x δ : ℝ} {D N : ℕ} {z y : GaussianInt}
    (h : (z,y) ∈ superGoodOffPos x δ D N) :
    (midRawFI x N z y : ℂ) =
      ((∏ p ∈ oddPrimesLe (P0Clean x), localF2NonJac (P0Clean x) z y p : ℝ) : ℂ) *
        midCharFI x N z y := by
  obtain ⟨hf, ht, hs, _⟩ := Finset.mem_filter.mp h
  have hc : gCross z y ≠ 0 := abs_pos.mp
    (lt_of_le_of_lt (Int.natCast_nonneg _) (Finset.mem_filter.mp hf).2.1)
  have hrad : qClean z y ∣ ∏ p ∈ (gCross z y).natAbs.primeFactors, p :=
    Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _)
  have hodd : Odd (qClean z y) := by
    unfold qClean
    exact Finset.prod_induction _ Odd (fun _ _ ha hb => ha.mul hb) odd_one
      (fun _ hp => (Finset.mem_filter.mp hp).2.1)
  have he : (qClean z y).divisors.filter (fun d =>
      (1 < d ∧ ⌊(Real.log x) ^ 8500⌋₊ < d) ∧ d ≤ largeDThreshold N) =
      (midModuliFI x N).filter (fun d => d ∈ (qClean z y).divisors) := by
    ext d
    simp only [midModuliFI, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hd, ⟨hd2, hl⟩, hu⟩
      have hdv := Nat.dvd_of_mem_divisors hd
      have hd' := dvd_trans hdv hrad
      have hdiv := dvd_trans hd' (Nat.prod_primeFactors_dvd _)
      exact ⟨⟨⟨hd2, hu⟩,hl,Odd.of_dvd_nat hodd hdv,
        Squarefree.squarefree_of_dvd hd' (Nat.squarefree_prod_primeFactors _),
        le_trans (Finset.card_le_card (Nat.divisors_subset_of_dvd (Int.natAbs_ne_zero.mpr hc) hdiv)) ht⟩,hd⟩
    · rintro ⟨⟨⟨hd2,hu⟩,hl,_⟩,hd⟩
      exact ⟨hd,⟨hd2,hl⟩,hu⟩
  unfold midRawFI midCharFI
  rw [he, jacobiCleanSliceFI_eq (fun _ hd => mid_mod_spec hd) hc hs, Complex.ofReal_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [prod_localF2NonJac_sdiff_mul_jacWeight hc (Finset.mem_filter.mp hd).2]
  push_cast
  ring

lemma midRawFI_truncation {x δ : ℝ} {D N : ℕ} {z y : GaussianInt}
    (h : (z,y) ∈ superGoodOffPos x δ D N)
    (hM : 1 ≤ ⌊(Real.log x) ^ 800⌋₊) (hP : 1 ≤ P0Clean x) :
    ‖(midRawFI x N z y : ℂ) - midWeightFI x N z y‖ ≤
      2 * (Real.log x) ^ 360 / (⌊(Real.log x) ^ 800⌋₊ : ℝ) := by
  obtain ⟨hf, ht, hs, hr, _⟩ := Finset.mem_filter.mp h
  obtain ⟨hb, hg, _⟩ := Finset.mem_filter.mp hf
  obtain ⟨hz,hy⟩ := Finset.mem_product.mp hb
  have hc : gCross z y ≠ 0 := abs_pos.mp (lt_of_le_of_lt (Int.natCast_nonneg _) hg)
  have hp := (mem_gBoxAll_iff.mp hz).1
  have htr := abs_prod_local_sub_prodTruncRatio_le hM
    (Finset.Subset.refl (oddPrimesLe (P0Clean x))) (Finset.empty_subset _)
    (Finset.disjoint_empty_right _) hp (mem_gBoxAll_iff.mp hy).1 hc
    (bBad_le_pow_four hP hp hc hs hr)
  simp only [Finset.prod_empty, mul_one, Finset.union_empty] at htr
  have ht' : ((gCross z y).natAbs.divisors.card : ℝ) ≤ (Real.log x) ^ 40 :=
    (Nat.cast_le.mpr ht).trans (Nat.floor_le (by positivity))
  rw [midRawFI_factor h, midWeightFI, ← sub_mul, norm_mul, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]
  refine (mul_le_mul htr (midCharFI_nonzero x N hc) (norm_nonneg _) (by positivity)).trans ?_
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  calc _ = 2 * ((gCross z y).natAbs.divisors.card : ℝ) ^ 9 := by ring
    _ ≤ 2 * ((Real.log x) ^ 40) ^ 9 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) ht' _) (by norm_num)
    _ = _ := by ring

lemma midWeightFI_le (x : ℝ) (N : ℕ) (z y : GaussianInt) :
    ‖midWeightFI x N z y‖ ≤ |midRatioFI x z y| * ‖midCharFI x N z y‖ := by
  have hb (p : ℕ) (hp : p ∈ oddPrimesLe (P0Clean x)) : |baseFactor p z y| ≤ 1 := by
    obtain ⟨hp', ho, _⟩ := mem_oddPrimesLe_iff.mp hp
    obtain ⟨_, h1, h2⟩ := baseFactor_bounds hp' ho z y
    rwa [abs_of_nonneg (le_trans (by norm_num) h1)]
  rw [midWeightFI, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, Finset.abs_prod]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (abs_nonneg _)
    ((Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) hb).trans_eq Finset.prod_const_one)) (norm_nonneg _)

noncomputable def midBlocksFI (x : ℝ) (N : ℕ) :=
  (midModuliFI x N).image (Nat.log 2)

noncomputable def midBlockFI (x : ℝ) (N j : ℕ) :=
  (midModuliFI x N).filter fun d => Nat.log 2 d = j

lemma midBlockFI_subset (x : ℝ) (N j : ℕ) :
    midBlockFI x N j ⊆ oddSqfDyadicDiv (2 ^ j) ⌊(Real.log x) ^ 40⌋₊ := by
  intro d hd
  obtain ⟨hm, hj⟩ := Finset.mem_filter.mp hd
  subst j
  obtain ⟨hi, _, ho, hsf, ht⟩ := Finset.mem_filter.mp hm
  have hd1 := (Finset.mem_Icc.mp hi).1
  have hl := Nat.lt_pow_succ_log_self (by decide : 1 < 2) d
  rw [pow_succ'] at hl
  exact Finset.mem_filter.mpr ⟨mem_oddSqf_iff.mpr ⟨by omega, by omega, ho, hsf⟩,
    Nat.pow_log_le_self _ (by omega), ht⟩

noncomputable def midBlockCharFI (x : ℝ) (N j : ℕ) :=
  jacobiCleanSliceFI (midBlockFI x N j) (fun d => (jacWeightBig (P0Clean x) d : ℂ)) (P0Clean x)

theorem midCharFI_eq_blocks (x : ℝ) (N : ℕ) (z y : GaussianInt) :
    midCharFI x N z y = ∑ j ∈ midBlocksFI x N, midBlockCharFI x N j z y := by
  let S := squareFiltersFI (midModuliFI x N) (P0Clean x)
  let w := fun d => (jacWeightBig (P0Clean x) d : ℂ)
  let f (A : Finset ℕ) (U : Finset ℕ) := if (((∏ p ∈ U, p) ^ 2 : ℕ) : ℤ) ∣ gCross z y then
    (-1 : ℂ) ^ U.card * jacobiSliceFI (A.filter (fun d => U ⊆ d.primeFactors)) w z y else 0
  have he (j : ℕ) : midBlockCharFI x N j z y = ∑ U ∈ S, f (midBlockFI x N j) U := by
    have hs : squareFiltersFI (midBlockFI x N j) (P0Clean x) ⊆ S := by
      intro U hu
      obtain ⟨hs, hl⟩ := Finset.mem_filter.mp hu
      obtain ⟨d,hd,hU⟩ := Finset.mem_biUnion.mp hs
      exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨d,(Finset.mem_filter.mp hd).1,hU⟩,hl⟩
    refine Finset.sum_subset (f := f (midBlockFI x N j)) hs fun U hU hn => ?_
    have he' : (midBlockFI x N j).filter (fun d => U ⊆ d.primeFactors) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro d hd
      obtain ⟨hm,hsu⟩ := Finset.mem_filter.mp hd
      exact hn (Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr
        ⟨d,hm,Finset.mem_powerset.mpr hsu⟩,(Finset.mem_filter.mp hU).2⟩)
    simp [f, he', jacobiSliceFI]
  simp_rw [he]
  rw [Finset.sum_comm]
  change (∑ U ∈ S, f (midModuliFI x N) U) = _
  refine Finset.sum_congr rfl fun U _ => ?_
  unfold f
  split_ifs
  · rw [← Finset.mul_sum]
    congr 1
    let T := (midModuliFI x N).filter (fun d => U ⊆ d.primeFactors)
    have ht : ∀ d ∈ T, Nat.log 2 d ∈ midBlocksFI x N :=
      fun _ hd => Finset.mem_image_of_mem _ (Finset.mem_filter.mp hd).1
    unfold jacobiSliceFI
    rw [← Finset.sum_fiberwise_of_maps_to ht]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    ext d
    simp [T, midBlockFI, and_comm, and_left_comm]
  · simp

noncomputable def midArchFI (k M₀ M₁ : ℕ) (z y : GaussianInt) : ℝ :=
  radIntegral M₀ M₁ / 2 * (((validWMod2 k 3 z y).card : ℝ) / (8 * (4 ^ k : ℝ)))

lemma archMain_mid_eq (k : ℕ) (θ : ℝ) (M₀ M₁ : ℕ) (z y : GaussianInt) :
    archMain k θ M₀ M₁ z y = midArchFI k M₀ M₁ z y * polarDispKernel θ z y := by
  unfold archMain midArchFI
  field_simp
  ring

noncomputable def midFormFI (x ε : ℝ) (K D N k j : ℕ) :=
  localFormFI D N k 1 (midRatioFI x)
    (fun z y => (polarFejerKernel (1 / (Real.log x) ^ 44) ε K z y : ℂ) *
      midBlockCharFI x N j z y)

theorem mid_fejer_sum_le {x ε : ℝ} {K D N k M₀ M₁ : ℕ} {α : ℕ → ℝ}
    (ha : ∀ d, |α d| ≤ 1) (B : ℕ → ℝ)
    (hb : ∀ j ∈ midBlocksFI x N, ∀ u v : GaussianInt → ℂ,
      (∀ z, ‖u z‖ ≤ 1) → (∀ z, ‖v z‖ ≤ 1) → ‖midFormFI x ε K D N k j u v‖ ≤ B j) :
    ‖∑ i ∈ gBoxAll D N ×ˢ gBoxAll D N, ((α i.1.norm.toNat * α i.2.norm.toNat *
      (midArchFI k M₀ M₁ i.1 i.2 * polarFejerKernel (1 / (Real.log x) ^ 44) ε K i.1 i.2) : ℝ) : ℂ) *
        midWeightFI x N i.1 i.2‖ ≤ radIntegral M₀ M₁ / 2 * ∑ j ∈ midBlocksFI x N, B j := by
  let F (i : GaussianInt × GaussianInt) := ((midArchFI k M₀ M₁ i.1 i.2 *
      polarFejerKernel (1 / (Real.log x) ^ 44) ε K i.1 i.2 * midRatioFI x i.1 i.2 : ℝ) : ℂ) *
      midCharFI x N i.1 i.2
  let a := fun z : GaussianInt => (α z.norm.toNat : ℂ)
  have ha' (z : GaussianInt) : ‖a z‖ ≤ 1 := by simpa [a] using ha z.norm.toNat
  have hbound (u v : GaussianInt → ℂ) (hu : ∀ z, ‖u z‖ ≤ 1) (hv : ∀ z, ‖v z‖ ≤ 1) :
      ‖∑ i ∈ gBoxAll D N ×ˢ gBoxAll D N, u i.1 * v i.2 * F i‖ ≤
        radIntegral M₀ M₁ / 2 * ∑ j ∈ midBlocksFI x N, B j := by
    have he : (∑ i ∈ gBoxAll D N ×ˢ gBoxAll D N, u i.1 * v i.2 * F i) =
        ((radIntegral M₀ M₁ / 2 : ℝ) : ℂ) * ∑ j ∈ midBlocksFI x N, midFormFI x ε K D N k j u v := by
      rw [Finset.sum_product]
      unfold midFormFI localFormFI
      rw [Finset.sum_comm (s := midBlocksFI x N), Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.sum_comm (s := midBlocksFI x N), Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [F, midCharFI_eq_blocks, midArchFI, Nat.cast_one, one_dvd, ↓reduceIte,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast
      ring
    rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (radIntegral_nonneg _ _) (by norm_num : (0 : ℝ) ≤ 2))]
    exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
      (Finset.sum_le_sum fun j hj => hb j hj u v hu hv)) (div_nonneg (radIntegral_nonneg _ _) (by norm_num))
  have h := mid_base_contraction_fi (gBoxAll D N ×ˢ gBoxAll D N) Prod.fst Prod.snd F hbound
    (oddPrimesLe (P0Clean x)) (fun _ hp => (mem_oddPrimesLe_iff.mp hp).1) a a ha' ha'
  refine le_trans (le_of_eq (congrArg (fun t : ℂ => ‖t‖) (Finset.sum_congr rfl ?_))) h
  intro i _
  unfold a F midWeightFI
  push_cast
  ring

noncomputable def midEpsFI (x : ℝ) := 1 / (Real.log x) ^ 120

noncomputable def midKFI (x : ℝ) := ⌈(Real.log x) ^ 360⌉₊

noncomputable def midScaleFI (x : ℝ) (N : ℕ) := Real.sqrt x / (N : ℝ)

lemma mid_smoothing_params {x : ℝ} (hL : 16 ≤ Real.log x) :
    0 < 1 / (Real.log x) ^ 44 ∧ 1 / (Real.log x) ^ 44 ≤ (1 : ℝ) / 16 ∧
    0 < midEpsFI x ∧ midEpsFI x ≤ (1 / (Real.log x) ^ 44) / 4 := by
  set L := Real.log x
  have h1 : 1 ≤ L := by linarith
  have h44 := hL.trans (le_self_pow₀ h1 (by decide : (44 : ℕ) ≠ 0))
  refine ⟨by positivity, one_div_le_one_div_of_le (by norm_num) h44,
    by unfold midEpsFI; positivity, ?_⟩
  rw [midEpsFI, div_div]
  change 1 / L ^ 120 ≤ _
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h76 := hL.trans (le_self_pow₀ h1 (by decide : (76 : ℕ) ≠ 0))
  nlinarith only [mul_le_mul_of_nonneg_left (show (4 : ℝ) ≤ L ^ 76 by linarith) (show 0 ≤ L ^ 44 by positivity)]

set_option maxRecDepth 4096 in
private lemma mid_polar_error {x : ℝ} (hL : 16 ≤ Real.log x)
    {z y : GaussianInt} (hz : 0 < z.norm) (hy : 0 < y.norm) :
    |polarDispKernel (1 / (Real.log x) ^ 44) z y -
      polarFejerKernel (1 / (Real.log x) ^ 44) (midEpsFI x) (midKFI x) z y| ≤
      (600 / (Real.log x) ^ 76) / Real.sqrt (Real.sqrt (z.norm : ℝ) * Real.sqrt (y.norm : ℝ)) := by
  obtain ⟨hd,hd',he,he'⟩ := mid_smoothing_params hL
  set L := Real.log x
  have h1 : 1 ≤ L := by linarith
  have hη : 1 / L ^ 240 ≤ Real.pi / 4 := by
    have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 16)
      (hL.trans (le_self_pow₀ h1 (by decide : (240 : ℕ) ≠ 0)))
    linarith only [h,Real.pi_gt_three]
  refine (abs_polarDispKernel_sub_fejer_le hd hd' he he' (by positivity) hη (midKFI x) hz hy).trans
    (div_le_div_of_nonneg_right ?_ (by positivity))
  have hk : L ^ 360 ≤ ((midKFI x + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one]
    exact le_trans (Nat.le_ceil _) (le_add_of_nonneg_right zero_le_one)
  have htail : 1 / (((midKFI x + 1 : ℕ) : ℝ) * (1 / L ^ 240)) ≤ 1 / L ^ 120 := by
    apply one_div_le_one_div_of_le (by positivity)
    rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity), ← pow_add]
    exact hk
  refine (mul_le_mul_of_nonneg_left (add_le_add (le_refl _) htail) (by positivity)).trans ?_
  unfold midEpsFI
  change 200 / (1 / L ^ 44) * (1 / L ^ 120 + 1 / L ^ 240 / (1 / L ^ 120) + 1 / L ^ 120) ≤ _
  exact le_of_eq (by field_simp; ring)

lemma mid_rad_scale {x : ℝ} {N M : ℕ} (hx : 0 < x) (hn : 1 ≤ N)
    (hm : N * M ≤ ⌊x⌋₊) :
    Real.sqrt (2 * (M : ℝ)) / Real.sqrt (N : ℝ) ≤ 2 * midScaleFI x N := by
  have hnm : (N : ℝ) * M ≤ x := by
    simpa only [Nat.cast_mul] using (Nat.cast_le.mpr hm).trans (Nat.floor_le hx.le)
  have hn' : 0 < (N : ℝ) := by positivity
  have hh : Real.sqrt (2 * (M : ℝ)) * Real.sqrt (N : ℝ) ≤ 2 * Real.sqrt x := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2),
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    calc _ ≤ Real.sqrt (4 * x) := Real.sqrt_le_sqrt (by nlinarith)
      _ = _ := by rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]
  rw [midScaleFI, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  simpa only [mul_assoc, Real.mul_self_sqrt hn'.le] using
    mul_le_mul_of_nonneg_right hh (Real.sqrt_nonneg (N : ℝ))

lemma mid_arch_error {x : ℝ} {D N k M₀ M₁ : ℕ}
    (hx : 0 < x) (hL : 16 ≤ Real.log x) (hd : 1 ≤ D) (hdn : D ≤ N) (hn : N ≤ 2 * D)
    (hm : N * M₁ ≤ ⌊x⌋₊) {z y : GaussianInt} (hz : z ∈ gBoxAll D N) (hy : y ∈ gBoxAll D N) :
    |archMain k (1 / (Real.log x) ^ 44) M₀ M₁ z y -
      midArchFI k M₀ M₁ z y * polarFejerKernel (1 / (Real.log x) ^ 44) (midEpsFI x) (midKFI x) z y| ≤
      midScaleFI x N * (2400 / (Real.log x) ^ 76) := by
  obtain ⟨_, ho, hz1, _⟩ := mem_gBoxAll_iff.mp hz
  have hy1 := (mem_gBoxAll_iff.mp hy).2.2.1
  have hz' : (D : ℝ) ≤ z.norm := by exact_mod_cast hz1
  have hy' : (D : ℝ) ≤ y.norm := by exact_mod_cast hy1
  have hD : 0 < (D : ℝ) := by positivity
  have hl : 0 < Real.log x := by linarith
  have hs : Real.sqrt (N : ℝ) ≤
      2 * Real.sqrt (Real.sqrt (z.norm : ℝ) * Real.sqrt (y.norm : ℝ)) := by
    calc _ ≤ Real.sqrt (4 * (D : ℝ)) := Real.sqrt_le_sqrt (by exact_mod_cast (by omega : N ≤ 4 * D))
      _ = 2 * Real.sqrt (D : ℝ) := by rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply Real.sqrt_le_sqrt
        exact (Real.mul_self_sqrt hD.le).symm.le.trans
          (mul_le_mul (Real.sqrt_le_sqrt hz') (Real.sqrt_le_sqrt hy') (by positivity) (by positivity))
  have hc : ((validWMod2 k 3 z y).card : ℝ) / (8 * (4 ^ k : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast card_validWMod2_le k ho
  have hr := radIntegral_nonneg M₀ M₁
  have hu : |midArchFI k M₀ M₁ z y| ≤ Real.sqrt (2 * (M₁ : ℝ)) := by
    unfold midArchFI
    rw [abs_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_right (by positivity) hc).trans
      ((half_le_self hr).trans (radIntegral_le _ _))
  rw [archMain_mid_eq, ← mul_sub, abs_mul]
  refine (mul_le_mul hu (mid_polar_error hL (by omega : 0 < z.norm) (by omega : 0 < y.norm))
    (abs_nonneg _) (by positivity)).trans ?_
  have hn' : 1 ≤ N := le_trans hd hdn
  have hz0 := hD.trans_le hz'
  have hy0 := hD.trans_le hy'
  have hdiv := (div_le_iff₀ (by positivity : (0 : ℝ) < Real.sqrt (N : ℝ))).mp (mid_rad_scale hx hn' hm)
  have hsc : 0 ≤ midScaleFI x N := by unfold midScaleFI; positivity
  refine (mul_le_mul_of_nonneg_right
    (hdiv.trans (mul_le_mul_of_nonneg_left hs (by positivity))) (by positivity)).trans ?_
  exact le_of_eq (by field_simp; ring)

private lemma mid_threshold_small {x : ℝ} {N : ℕ} (hL : 16 ≤ Real.log x)
    (hn : 1 ≤ N) (hbig : (Real.log x) ^ 800 ≤ (N : ℝ)) :
    (largeDThreshold N : ℝ) * (P0Clean x : ℝ) ≤ (N : ℝ) / (Real.log x) ^ 60 := by
  set L := Real.log x
  have h1 : 1 ≤ L := by linarith
  have hn' : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hn
  have hs := Real.one_le_sqrt.mpr hn'
  have hsc : (⌈Real.sqrt (N : ℝ)⌉₊ : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
    linarith only [hs, Nat.ceil_lt_add_one (Real.sqrt_nonneg (N : ℝ))]
  have hu : (largeDThreshold N : ℝ) ≤ 4 * (N : ℝ) ^ (3 / 4 : ℝ) := by
    unfold largeDThreshold
    refine (Nat.floor_le (by positivity)).trans ?_
    refine (Real.rpow_le_rpow (by positivity) hsc (by norm_num : (0 : ℝ) ≤ 101 / 100)).trans ?_
    refine (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ 2 * Real.sqrt (N : ℝ))
      (by norm_num : (101 : ℝ) / 100 ≤ 3 / 2)).trans ?_
    rw [Real.mul_rpow (by norm_num) (by positivity), Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
      show (1 / 2 : ℝ) * (3 / 2) = 3 / 4 by norm_num]
    exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (3 : ℝ) / 2 ≤ 2)).trans_eq
        (by norm_num : (2 : ℝ) ^ (2 : ℝ) = 4)) (by positivity)
  have hp : (P0Clean x : ℝ) ≤ L ^ 100 := by
    unfold P0Clean
    rw [← pow_mul]
    exact Nat.floor_le (by positivity)
  have h200 : L ^ 200 ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
    have h := Real.rpow_le_rpow (by positivity) hbig (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      show ((800 : ℕ) : ℝ) * (1 / 4) = ((200 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
  rw [le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul hu hp (Nat.cast_nonneg _) (by positivity))
    (by positivity)).trans ?_
  have h40 := hL.trans (le_self_pow₀ h1 (by decide : (40 : ℕ) ≠ 0))
  calc _ = (N : ℝ) ^ (3 / 4 : ℝ) * (4 * L ^ 160) := by ring
    _ ≤ (N : ℝ) ^ (3 / 4 : ℝ) * (L ^ 40 * L ^ 160) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity)
    _ ≤ (N : ℝ) ^ (3 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) := by
      rw [← pow_add]
      exact mul_le_mul_of_nonneg_left h200 (by positivity)
    _ = _ := by rw [← Real.rpow_add (by positivity), show (3 / 4 : ℝ) + 1 / 4 = 1 by norm_num, Real.rpow_one]

def MidTauFI (x : ℝ) : Prop :=
  ∀ z y : GaussianInt, IsPrimitive z → IsPrimitive y → gCross z y ≠ 0 →
    |midRatioFI x z y| ≤ (Real.log x) ^ 2 * ((gCross z y).natAbs.divisors.card : ℝ)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 650000 in
theorem eventually_midTauFI : ∀ᶠ x : ℝ in Filter.atTop, MidTauFI x := by
  obtain ⟨C,hC,h⟩ := abs_prodTruncRatio_one_tau_fi
  have hl := Real.tendsto_log_atTop
  have ho := isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)
  filter_upwards [hl.eventually (Filter.eventually_ge_atTop 16),
    hl.eventually (Filter.eventually_ge_atTop ((801 ^ 4 * C) ^ 2)),
    hl.eventually (ho.bound zero_lt_one)] with x hL hc hlog
  set L := Real.log x
  have hl1 : 1 ≤ L := by linarith
  have hl0 : 0 < L := by linarith
  have hu : Real.log L ≤ L ^ (1 / 4 : ℝ) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hl1),
      abs_of_nonneg (Real.rpow_nonneg hl0.le _), one_mul] using hlog
  let M := ⌊L ^ 800⌋₊
  let R := P0Clean x ^ 4
  have hm : 1 ≤ M := Nat.le_floor (one_le_pow₀ hl1)
  have hp : 1 ≤ P0Clean x := Nat.le_floor (one_le_pow₀ (one_le_pow₀ hl1))
  have hr : 1 ≤ R := Nat.one_le_pow _ _ hp
  have hm' : 1 ≤ (M : ℝ) := by exact_mod_cast hm
  have hm1 : Real.log (M : ℝ) + 1 ≤ 801 * L ^ (1 / 4 : ℝ) := by
    have hb := Real.log_le_log (by positivity : 0 < (M : ℝ))
      (show (M : ℝ) ≤ L ^ 800 from Nat.floor_le (by positivity))
    rw [Real.log_pow] at hb
    norm_num at hb
    linarith only [hb, hu, Real.one_le_rpow hl1 (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  have hm4 : (Real.log (M : ℝ) + 1) ^ 4 ≤ 801 ^ 4 * L := by
    refine (pow_le_pow_left₀ (by linarith [Real.log_nonneg hm']) hm1 4).trans_eq ?_
    rw [mul_pow, ← Real.rpow_mul_natCast hl0.le]
    norm_num
  have hr1 : (R : ℝ) ^ ((1 : ℝ) / 1000) ≤ Real.sqrt L := by
    have hr' : (R : ℝ) ≤ L ^ 400 := by
      unfold R P0Clean
      rw [Nat.cast_pow, ← pow_mul, show (400 : ℕ) = 10 * 10 * 4 by decide, pow_mul L (10 * 10)]
      exact pow_le_pow_left₀ (by positivity) (Nat.floor_le (by positivity)) _
    refine (Real.rpow_le_rpow (by positivity) hr' (by norm_num : (0 : ℝ) ≤ 1 / 1000)).trans ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul hl0.le, Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hl1 (by norm_num)
  have hcoef : (Real.log (M : ℝ) + 1) ^ 4 * (C * (R : ℝ) ^ ((1 : ℝ) / 1000)) ≤ L ^ 2 := by
    refine (mul_le_mul hm4 (mul_le_mul_of_nonneg_left hr1 hC.le) (by positivity) (by positivity)).trans ?_
    have hc' := Real.le_sqrt_of_sq_le hc
    calc _ = (801 ^ 4 * C) * (L * Real.sqrt L) := by ring
      _ ≤ Real.sqrt L * (L * Real.sqrt L) := mul_le_mul_of_nonneg_right hc' (by positivity)
      _ = _ := by rw [mul_left_comm, Real.mul_self_sqrt hl0.le, sq]
  intro z y hz hy hcr
  exact (h hm hr (Finset.Subset.refl (oddPrimesLe (P0Clean x))) (Finset.empty_subset _)
    hz hy hcr).trans (mul_le_mul_of_nonneg_right hcoef (by positivity))

noncomputable abbrev midBoxFI (D N : ℕ) := gBoxAll D N ×ˢ gBoxAll D N

lemma mid_nonzero_le {x : ℝ} {D N : ℕ} (ht : MidTauFI x)
    {i : GaussianInt × GaussianInt} (hi : i ∈ midBoxFI D N) (hc : gCross i.1 i.2 ≠ 0) :
    ‖midWeightFI x N i.1 i.2‖ ≤
      (Real.log x) ^ 2 * ((gCross i.1 i.2).natAbs.divisors.card : ℝ) ^ 2 := by
  obtain ⟨hz, hy⟩ := Finset.mem_product.mp hi
  refine (midWeightFI_le x N i.1 i.2).trans ?_
  rw [sq ((gCross i.1 i.2).natAbs.divisors.card : ℝ), ← mul_assoc]
  exact mul_le_mul (ht _ _ (mem_gBoxAll_iff.mp hz).1 (mem_gBoxAll_iff.mp hy).1 hc)
    (midCharFI_nonzero x N hc) (norm_nonneg _) (by positivity)

lemma mid_diagonal_le {x : ℝ} {D N : ℕ} (hL : 16 ≤ Real.log x)
    (hn : 1 ≤ N) (hbig : (Real.log x) ^ 800 ≤ (N : ℝ)) :
    ∑ i ∈ (midBoxFI D N).filter (fun i => gCross i.1 i.2 = 0),
      ‖midWeightFI x N i.1 i.2‖ ≤ 32 * (N : ℝ) ^ 2 / (Real.log x) ^ 60 := by
  have h1 : 1 ≤ Real.log x := by linarith
  have hm : 1 ≤ ⌊(Real.log x) ^ 800⌋₊ := Nat.le_floor (one_le_pow₀ h1)
  have hr : 1 ≤ P0Clean x ^ 4 := Nat.one_le_pow _ _ (Nat.le_floor (one_le_pow₀ (one_le_pow₀ h1)))
  refine (Finset.sum_le_sum (g := fun _ => (N : ℝ) / (Real.log x) ^ 60) ?_).trans ?_
  · intro i hi
    refine (midWeightFI_le _ _ _ _).trans ?_
    rw [midRatioFI, prodTruncRatio_zero_cross_fi hm hr _ (Finset.mem_filter.mp hi).2, abs_one, one_mul]
    exact (midCharFI_uniform _ _ _ _).trans (mid_threshold_small hL hn hbig)
  · rw [Finset.sum_const, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (card_gBoxAll_gCross_zero_le hn)
      (by positivity : 0 ≤ (N : ℝ) / (Real.log x) ^ 60)).trans_eq (by ring)

lemma mid_mass_le {x : ℝ} {D N : ℕ} (hL : 16 ≤ Real.log x) (hd : 1 ≤ D) (hdn : D ≤ N)
    (hn : N ≤ 2 * D) (hbig : (Real.log x) ^ 800 ≤ (N : ℝ)) (hnx : (N : ℝ) ≤ x) (ht : MidTauFI x) :
    ∑ i ∈ midBoxFI D N, ‖midWeightFI x N i.1 i.2‖ ≤ 5000 * (N : ℝ) ^ 2 * (Real.log x) ^ 6 := by
  set L := Real.log x
  have h1 : 1 ≤ L := by linarith
  have hn1 := le_trans hd hdn
  have hn1' : (1 : ℝ) ≤ N := by exact_mod_cast hn1
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < N) hnx
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun i => gCross i.1 i.2 = 0)]
  refine (add_le_add (mid_diagonal_le hL hn1 hbig)
    (Finset.sum_le_sum fun i hi => mid_nonzero_le ht (Finset.mem_filter.mp hi).1
      (Finset.mem_filter.mp hi).2)).trans ?_
  rw [← Finset.mul_sum]
  have hh := sum_nonzero_gCross_divisors_pow_le 2 hd hdn hn
  have h4 : (Real.log (N : ℝ) + 1) ^ (2 ^ (2 : ℕ)) ≤ (2 * L) ^ 4 :=
    pow_le_pow_left₀ (by linarith [Real.log_nonneg hn1']) (by linarith) 4
  refine (add_le_add (div_le_self (by positivity) (one_le_pow₀ h1))
    (mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_left h4 (by positivity)))
      (sq_nonneg _))).trans ?_
  nlinarith only [mul_le_mul_of_nonneg_left (one_le_pow₀ h1 (n := 6)) (sq_nonneg (N : ℝ)),
    sq_nonneg (N : ℝ)]

noncomputable def midBudgetFI (x : ℝ) (N : ℕ) :=
  (N : ℝ) * Real.sqrt x / (576 * (Real.log x) ^ 42)

private lemma mid_budget_absorb {x : ℝ} {N : ℕ} (hL : 10 ^ 16 ≤ Real.log x)
    (hn : 1 ≤ N) :
    midScaleFI x N * (N : ℝ) ^ 2 * (10 ^ 8 / (Real.log x) ^ 50) ≤
      1 / 128 * midBudgetFI x N := by
  have h1 : 1 ≤ Real.log x := by linarith
  have h8 := hL.trans (le_self_pow₀ h1 (by decide : (8 : ℕ) ≠ 0))
  have hn' : (0 : ℝ) < N := by positivity
  calc _ = ((N : ℝ) * Real.sqrt x) * (10 ^ 8 / (Real.log x) ^ 50) := by
        unfold midScaleFI
        field_simp
    _ ≤ ((N : ℝ) * Real.sqrt x) * (1 / (128 * 576 * (Real.log x) ^ 42)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_right
        (show (10 : ℝ) ^ 8 * (128 * 576) ≤ (Real.log x) ^ 8 by linarith) (show 0 ≤ (Real.log x) ^ 42 by positivity)]
    _ = _ := by unfold midBudgetFI; ring

private lemma mid_arch_le {x : ℝ} {D N k M₀ M₁ : ℕ}
    (hx : 0 < x) (hL : 16 ≤ Real.log x) (hd : 1 ≤ D) (hdn : D ≤ N) (hn : N ≤ 2 * D)
    (hm : N * M₁ ≤ ⌊x⌋₊) {i : GaussianInt × GaussianInt} (hi : i ∈ midBoxFI D N) :
    |archMain k (1 / (Real.log x) ^ 44) M₀ M₁ i.1 i.2| ≤
      midScaleFI x N * (200 * Real.log x) := by
  obtain ⟨hz,hy⟩ := Finset.mem_product.mp hi
  obtain ⟨hd', h16,_⟩ := mid_smoothing_params hL
  have hl : 0 < Real.log x := by linarith
  have hs := mid_rad_scale hx (hd.trans hdn) hm
  have hlog : Real.log (2 / (1 / (Real.log x) ^ 44)) ≤ 50 * Real.log x := by
    rw [div_div_eq_mul_div, div_one, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9, Real.log_le_sub_one_of_pos hl]
  refine (abs_archMain_le_of_mem_gBoxAll hd' (h16.trans (by norm_num)) hd hn hz hy).trans ?_
  calc _ = Real.sqrt (2 * (M₁ : ℝ)) / Real.sqrt N *
            (2 * Real.log (2 / (1 / (Real.log x) ^ 44))) := by ring
    _ ≤ Real.sqrt (2 * (M₁ : ℝ)) / Real.sqrt N * (2 * (50 * Real.log x)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog (by norm_num)) (by positivity)
    _ ≤ _ := (mul_le_mul_of_nonneg_right hs (by positivity)).trans_eq (by ring)

noncomputable def midCoefFI (x : ℝ) (k M₀ M₁ : ℕ) (α : ℕ → ℝ)
    (i : GaussianInt × GaussianInt) :=
  α i.1.norm.toNat * α i.2.norm.toNat * archMain k (1 / (Real.log x) ^ 44) M₀ M₁ i.1 i.2

noncomputable def midSmoothCoefFI (x : ℝ) (k M₀ M₁ : ℕ) (α : ℕ → ℝ)
    (i : GaussianInt × GaussianInt) :=
  α i.1.norm.toNat * α i.2.norm.toNat *
    (midArchFI k M₀ M₁ i.1 i.2 * polarFejerKernel (1 / (Real.log x) ^ 44)
      (midEpsFI x) (midKFI x) i.1 i.2)

private lemma mid_alpha_bound {α : ℕ → ℝ} (ha : ∀ n, |α n| ≤ 1)
    (i : GaussianInt × GaussianInt) :
    |α i.1.norm.toNat * α i.2.norm.toNat| ≤ 1 := by
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (ha _)).trans (ha _)

private lemma mid_coef_bound {x : ℝ} {D N k M₀ M₁ : ℕ}
    (hx : 0 < x) (hL : 16 ≤ Real.log x) (hd : 1 ≤ D) (hdn : D ≤ N) (hn : N ≤ 2 * D)
    (hm : N * M₁ ≤ ⌊x⌋₊) {α : ℕ → ℝ} (ha : ∀ n, |α n| ≤ 1)
    {i : GaussianInt × GaussianInt} (hi : i ∈ midBoxFI D N) :
    ‖(midCoefFI x k M₀ M₁ α i : ℂ)‖ ≤ midScaleFI x N * (200 * Real.log x) := by
  rw [Complex.norm_real, Real.norm_eq_abs, midCoefFI, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (mid_alpha_bound ha i)).trans (mid_arch_le hx hL hd hdn hn hm hi)

lemma mid_smooth_error_sum {x : ℝ} {D N k M₀ M₁ : ℕ}
    (hx : 0 < x) (hL : 10 ^ 16 ≤ Real.log x) (hd : 1 ≤ D) (hdn : D ≤ N) (hn : N ≤ 2 * D)
    (hm : N * M₁ ≤ ⌊x⌋₊) (hbig : (Real.log x) ^ 800 ≤ (N : ℝ)) (hnx : (N : ℝ) ≤ x)
    (ht : MidTauFI x) {α : ℕ → ℝ} (ha : ∀ n, |α n| ≤ 1) :
    ‖(∑ i ∈ midBoxFI D N, (midCoefFI x k M₀ M₁ α i : ℂ) * midWeightFI x N i.1 i.2) -
      ∑ i ∈ midBoxFI D N, (midSmoothCoefFI x k M₀ M₁ α i : ℂ) * midWeightFI x N i.1 i.2‖ ≤
      1 / 128 * midBudgetFI x N := by
  have hl : 16 ≤ Real.log x := by linarith
  have h1 : 1 ≤ Real.log x := by linarith
  have hs : 0 ≤ midScaleFI x N := by unfold midScaleFI; positivity
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun i =>
    midScaleFI x N * (2400 / (Real.log x) ^ 76) * ‖midWeightFI x N i.1 i.2‖) ?_).trans ?_)
  · intro i hi
    obtain ⟨hz, hy⟩ := Finset.mem_product.mp hi
    rw [← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      midCoefFI, midSmoothCoefFI, ← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left (abs_nonneg _) (mid_alpha_bound ha i)).trans
      (mid_arch_error hx hl hd hdn hn hm hz hy)) (norm_nonneg _)
  · rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (mid_mass_le hl hd hdn hn hbig hnx ht)
      (by positivity)).trans (le_trans ?_ (mid_budget_absorb hL (hd.trans hdn)))
    calc _ = midScaleFI x N * (N : ℝ) ^ 2 * (12000000 / (Real.log x) ^ 70) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div₀ (by norm_num) (by norm_num)
        (by positivity) (pow_le_pow_right₀ h1 (by decide))) (by positivity)

set_option maxRecDepth 4096 in
lemma mid_trunc_error_sum {x δ : ℝ} {D N k M₀ M₁ : ℕ} (hx : 0 < x)
    (hL : 10 ^ 16 ≤ Real.log x) (hd : 1 ≤ D) (hdn : D ≤ N) (hn : N ≤ 2 * D)
    (hm : N * M₁ ≤ ⌊x⌋₊) {α : ℕ → ℝ} (ha : ∀ n, |α n| ≤ 1) :
    ‖(∑ i ∈ superGoodOffPos x δ D N, (midCoefFI x k M₀ M₁ α i : ℂ) * (midRawFI x N i.1 i.2 : ℂ)) -
      ∑ i ∈ superGoodOffPos x δ D N, (midCoefFI x k M₀ M₁ α i : ℂ) * midWeightFI x N i.1 i.2‖ ≤
      1 / 128 * midBudgetFI x N := by
  have hl : 16 ≤ Real.log x := by linarith
  have h1 : 1 ≤ Real.log x := by linarith
  have hM : 1 ≤ ⌊(Real.log x) ^ 800⌋₊ := Nat.le_floor (one_le_pow₀ h1)
  have hP : 1 ≤ P0Clean x := Nat.le_floor (one_le_pow₀ (one_le_pow₀ h1))
  have hM' : (Real.log x) ^ 800 / 2 ≤ (⌊(Real.log x) ^ 800⌋₊ : ℝ) := by
    have h800 := hl.trans (le_self_pow₀ h1 (by decide : (800 : ℕ) ≠ 0))
    linarith only [h800, Nat.lt_floor_add_one ((Real.log x) ^ 800)]
  have hs : 0 ≤ midScaleFI x N := by unfold midScaleFI; positivity
  have hsub : superGoodOffPos x δ D N ⊆ midBoxFI D N :=
    fun _ hi => (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1
  have hcard : ((superGoodOffPos x δ D N).card : ℝ) ≤ 256 * (N : ℝ) ^ 2 := by
    have h := Finset.card_le_card hsub
    rw [midBoxFI, Finset.card_product] at h
    have hbox := card_gBoxAll_le (D₀ := D) (hd.trans hdn)
    have h' := h.trans (Nat.mul_le_mul hbox hbox)
    exact (Nat.cast_le.mpr h').trans_eq (by push_cast; ring)
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ =>
    midScaleFI x N * (200 * Real.log x) * (2 * (Real.log x) ^ 360 / ((Real.log x) ^ 800 / 2))) ?_).trans ?_)
  · intro i hi
    rw [← mul_sub, norm_mul]
    exact mul_le_mul (mid_coef_bound hx hl hd hdn hn hm ha (hsub hi))
      ((midRawFI_truncation hi hM hP).trans (div_le_div_of_nonneg_left (by positivity)
        (by positivity) hM')) (norm_nonneg _) (by positivity)
  · rw [Finset.sum_const, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans
      (le_trans ?_ (mid_budget_absorb hL (hd.trans hdn)))
    calc _ = midScaleFI x N * (N : ℝ) ^ 2 * (204800 / (Real.log x) ^ 439) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div₀ (by norm_num) (by norm_num)
        (by positivity) (pow_le_pow_right₀ h1 (by decide))) (by positivity)

noncomputable def midOffWeightFI (x : ℝ) (D N : ℕ) (i : GaussianInt × GaussianInt) :=
  if i ∈ midBoxFI D N ∧ gCross i.1 i.2 ≠ 0 then ‖midWeightFI x N i.1 i.2‖ else 0

lemma midOffWeightFI_bound {x : ℝ} {D N : ℕ} (ht : MidTauFI x)
    (i : GaussianInt × GaussianInt) (hc : gCross i.1 i.2 ≠ 0) :
    |midOffWeightFI x D N i| ≤ 2 * (Real.log x) ^ 2 * ((gCross i.1 i.2).natAbs.divisors.card : ℝ) ^ 2 := by
  unfold midOffWeightFI
  split_ifs with h
  · rw [abs_of_nonneg (norm_nonneg _)]
    exact (mid_nonzero_le ht h.1 hc).trans
      (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (Real.log x)]) (by positivity))
  · rw [abs_zero]; positivity

lemma mid_off_error_sum {x δ : ℝ} {D N k M₀ M₁ : ℕ} (hx : 0 < x)
    (hL : 10 ^ 16 ≤ Real.log x) (hd : 1 ≤ D) (hdn : D ≤ N) (hn : N ≤ 2 * D)
    (hm : N * M₁ ≤ ⌊x⌋₊) (hbig : (Real.log x) ^ 800 ≤ (N : ℝ))
    {α : ℕ → ℝ} (ha : ∀ n, |α n| ≤ 1)
    (hoff : ∑ i ∈ midBoxFI D N \ superGoodOffPos x δ D N,
      |midCoefFI x k M₀ M₁ α i * midOffWeightFI x D N i| ≤ 1 / 128 * midBudgetFI x N) :
    ‖(∑ i ∈ superGoodOffPos x δ D N, (midCoefFI x k M₀ M₁ α i : ℂ) * midWeightFI x N i.1 i.2) -
      ∑ i ∈ midBoxFI D N, (midCoefFI x k M₀ M₁ α i : ℂ) * midWeightFI x N i.1 i.2‖ ≤
      2 / 128 * midBudgetFI x N := by
  let S := midBoxFI D N \ superGoodOffPos x δ D N
  let E := fun i : GaussianInt × GaussianInt => gCross i.1 i.2 = 0
  let F := fun i : GaussianInt × GaussianInt =>
    (midCoefFI x k M₀ M₁ α i : ℂ) * midWeightFI x N i.1 i.2
  have hs : 0 ≤ midScaleFI x N := by unfold midScaleFI; positivity
  have hl : 16 ≤ Real.log x := by linarith
  have h1 : 1 ≤ Real.log x := by linarith
  have hdg : ∑ i ∈ S.filter E, ‖F i‖ ≤ 1 / 128 * midBudgetFI x N := by
    have hsub : S.filter E ⊆ (midBoxFI D N).filter E :=
      Finset.filter_subset_filter _ Finset.sdiff_subset
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => norm_nonneg _)).trans ?_
    refine (Finset.sum_le_sum (g := fun i => midScaleFI x N * (200 * Real.log x) *
      ‖midWeightFI x N i.1 i.2‖) ?_).trans ?_
    · intro i hi
      unfold F
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (mid_coef_bound hx hl hd hdn hn hm ha
        (Finset.mem_filter.mp hi).1) (norm_nonneg _)
    · rw [← Finset.mul_sum]
      refine (mul_le_mul_of_nonneg_left (mid_diagonal_le hl (hd.trans hdn) hbig)
        (by positivity)).trans (le_trans ?_ (mid_budget_absorb hL (hd.trans hdn)))
      calc _ = midScaleFI x N * (N : ℝ) ^ 2 * (6400 / (Real.log x) ^ 59) := by field_simp; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div₀ (by norm_num) (by norm_num)
          (by positivity) (pow_le_pow_right₀ h1 (by decide))) (by positivity)
  have hnd : ∑ i ∈ S.filter (fun i => ¬ E i), ‖F i‖ ≤ 1 / 128 * midBudgetFI x N := by
    refine le_trans (le_of_eq ?_) hoff
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i hi => ?_
    by_cases hc : gCross i.1 i.2 = 0 <;>
      simp [F, E, midOffWeightFI, (Finset.mem_sdiff.mp hi).1, hc, abs_mul]
  have hsub : superGoodOffPos x δ D N ⊆ midBoxFI D N :=
    fun _ hi => (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1
  rw [norm_sub_rev, ← Finset.sum_sdiff_eq_sub hsub]
  refine (norm_sum_le _ _).trans ?_
  rw [← Finset.sum_filter_add_sum_filter_not _ E]
  exact (add_le_add hdg hnd).trans_eq (by ring)

private lemma mid_triangle {a b c d : ℂ} {B R : ℝ}
    (h₁ : ‖a-b‖ ≤ 1 / 128 * B) (h₂ : ‖b-c‖ ≤ 2 / 128 * B)
    (h₃ : ‖c-d‖ ≤ 1 / 128 * B) (h₄ : ‖d‖ ≤ R) :
    ‖a‖ ≤ 1 / 32 * B + R := by
  linarith only [h₁,h₂,h₃,h₄,norm_le_norm_sub_add a b,norm_le_norm_sub_add b c,norm_le_norm_sub_add c d]

/-- Reduction to the finite family of unit-weight local forms. The allowance
for truncation, completion and smoothing together is one thirty-second. -/
theorem mid_raw_to_forms_fi {x δ : ℝ} {D N k M₀ M₁ : ℕ} (hx : 0 < x)
    (hL : 10 ^ 16 ≤ Real.log x) (hd : 1 ≤ D) (hdn : D ≤ N) (hn : N ≤ 2 * D)
    (hm : N * M₁ ≤ ⌊x⌋₊) (hbig : (Real.log x) ^ 800 ≤ (N : ℝ)) (hnx : (N : ℝ) ≤ x)
    (ht : MidTauFI x) {α : ℕ → ℝ} (ha : ∀ n, |α n| ≤ 1)
    (hoff : ∑ i ∈ midBoxFI D N \ superGoodOffPos x δ D N,
      |midCoefFI x k M₀ M₁ α i * midOffWeightFI x D N i| ≤ 1 / 128 * midBudgetFI x N)
    (B : ℕ → ℝ)
    (hb : ∀ j ∈ midBlocksFI x N, ∀ u v : GaussianInt → ℂ,
      (∀ z, ‖u z‖ ≤ 1) → (∀ z, ‖v z‖ ≤ 1) →
      ‖midFormFI x (midEpsFI x) (midKFI x) D N k j u v‖ ≤ B j) :
    |∑ i ∈ superGoodOffPos x δ D N, midCoefFI x k M₀ M₁ α i * midRawFI x N i.1 i.2| ≤
      1 / 32 * midBudgetFI x N + radIntegral M₀ M₁ / 2 * ∑ j ∈ midBlocksFI x N, B j := by
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sum]
  simp only [Complex.ofReal_mul]
  exact mid_triangle (mid_trunc_error_sum hx hL hd hdn hn hm ha)
    (mid_off_error_sum hx hL hd hdn hn hm hbig ha hoff)
    (mid_smooth_error_sum hx hL hd hdn hn hm hbig hnx ht ha)
    (mid_fejer_sum_le ha B hb)

noncomputable def midLengthFI (N : ℕ) := ⌈Real.sqrt (N : ℝ)⌉₊

lemma midBlockFI_range {x : ℝ} {N j : ℕ} (hj : j ∈ midBlocksFI x N) :
    ⌊(Real.log x) ^ 8500⌋₊ < 2 * 2 ^ j ∧
    ((2 ^ j : ℕ) : ℝ) ≤ (midLengthFI N : ℝ) ^ (101 / 100 : ℝ) := by
  obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hj
  obtain ⟨hi,hlo,_⟩ := Finset.mem_filter.mp hd
  obtain ⟨hd1,hdu⟩ := Finset.mem_Icc.mp hi
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) d
  rw [pow_succ'] at h
  exact ⟨hlo.trans h, (Nat.cast_le.mpr ((Nat.pow_log_le_self 2 (by omega : d ≠ 0)).trans hdu)).trans
    (Nat.floor_le (by positivity))⟩

private lemma mid_eventual_floor {a : ℝ} (ha : 0 < a) (n : ℕ) :
    ∀ᶠ x : ℝ in Filter.atTop, (Real.log x) ^ n ≤ (⌊x ^ a⌋₊ : ℝ) := by
  have ho := isLittleO_log_rpow_rpow_atTop (n : ℝ) ha
  filter_upwards [Filter.eventually_ge_atTop 16,
    (tendsto_rpow_atTop ha).eventually (Filter.eventually_ge_atTop 2),
    ho.bound (show (0 : ℝ) < 1 / 2 by norm_num)] with x hx hx2 hb
  have hl : 0 < Real.log x := Real.log_pos (by linarith)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hl.le _),
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), Real.rpow_natCast] at hb
  linarith only [hb,hx2,Nat.lt_floor_add_one (x ^ a)]

private lemma mid_eventual_length {a : ℝ} (ha : 0 < a) (L₀ : ℕ) :
    ∀ᶠ x : ℝ in Filter.atTop, 2 ≤ ⌊x ^ a⌋₊ ∧ L₀ ^ 2 ≤ ⌊x ^ a⌋₊ := by
  filter_upwards [(tendsto_rpow_atTop ha).eventually
    (Filter.eventually_ge_atTop (((max 2 (L₀ ^ 2)) : ℕ) : ℝ))] with x h
  exact max_le_iff.mp (Nat.le_floor h)

private lemma midBlockCountFI {x : ℝ} {N : ℕ} (hL : 1 ≤ Real.log x) (hn : 1 ≤ N)
    (hnx : (N : ℝ) ≤ x) : ((midBlocksFI x N).card : ℝ) ≤ 5 * Real.log x := by
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast hn
  have hlen : (midLengthFI N : ℝ) ≤ (N : ℝ) := by
    apply Nat.cast_le.mpr
    apply Nat.ceil_le.mpr
    apply le_of_sq_le_sq _ (Nat.cast_nonneg _)
    rw [Real.sq_sqrt (Nat.cast_nonneg _)]
    exact le_self_pow₀ hn1 (by decide)
  have hsub : midBlocksFI x N ⊆ Finset.range (⌊4 * Real.log x⌋₊ + 1) := by
    intro j hj
    have hj' := (midBlockFI_range hj).2
    have hpow : (2 : ℝ) ^ j ≤ x ^ (2 : ℕ) := by
      push_cast at hj'
      refine hj'.trans ((Real.rpow_le_rpow (Nat.cast_nonneg _) (hlen.trans hnx) (by norm_num)).trans ?_)
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (hn1.trans hnx) (by norm_num)
    have hlog := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog
    apply Finset.mem_range.mpr
    apply Nat.lt_succ_of_le
    apply Nat.le_floor
    have h2 : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    linarith only [hlog, mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg j)]
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_range] at hcard
  refine (Nat.cast_le.mpr hcard).trans ?_
  rw [Nat.cast_add, Nat.cast_one]
  linarith [Nat.floor_le (by linarith : 0 ≤ 4 * Real.log x)]

private lemma midTotalCostFI {x : ℝ} {N M : ℕ} (hx : 0 < x) (hl : 10 ^ 16 ≤ Real.log x)
    (hn : 1 ≤ N) (hnx : (N : ℝ) ≤ x) (hm : N * M ≤ ⌊x⌋₊) :
    Real.sqrt (2 * (M : ℝ)) / 2 *
      (∑ _j ∈ midBlocksFI x N, (N : ℝ) * Real.sqrt (N : ℝ) / (Real.log x) ^ 449) ≤
        3 / 16 * midBudgetFI x N := by
  let L := Real.log x
  have hL : 1 ≤ L := by unfold L; linarith
  have hp : 0 < L := by linarith
  have hs : Real.sqrt (2 * (M : ℝ)) / 2 * Real.sqrt (N : ℝ) ≤ Real.sqrt x := by
    rw [div_mul_eq_mul_div, ← Real.sqrt_mul (by positivity), div_le_iff₀ (by norm_num : (0:ℝ)<2)]
    have hnm : (N : ℝ) * (M : ℝ) ≤ x := by
      rw [← Nat.cast_mul]
      exact (Nat.cast_le.mpr hm).trans (Nat.floor_le hx.le)
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt hx.le]
    nlinarith
  have hcost : 5 * L / L ^ 449 ≤ (3 / 16 : ℝ) / (576 * L ^ 42) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hh : (10 : ℝ) ^ 16 ≤ L ^ 406 := hl.trans (le_self_pow₀ hL (by decide))
    rw [show L ^ 449 = L ^ 406 * L ^ 43 by rw [← pow_add]]
    linarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ L ^ 43 by positivity), show 0 ≤ L ^ 43 by positivity]
  rw [Finset.sum_const, nsmul_eq_mul]
  calc
    _ ≤ Real.sqrt (2 * (M : ℝ)) / 2 *
        (5 * L * ((N : ℝ) * Real.sqrt (N : ℝ) / L ^ 449)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (midBlockCountFI hL hn hnx)
        (by positivity)) (by positivity)
    _ = (N : ℝ) * (Real.sqrt (2 * (M : ℝ)) / 2 * Real.sqrt (N : ℝ)) *
        (5 * L / L ^ 449) := by ring
    _ ≤ (N : ℝ) * Real.sqrt x * ((3 / 16 : ℝ) / (576 * L ^ 42)) := by gcongr
    _ = _ := by unfold midBudgetFI L; ring

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem middleD_dispersion_bound_fi : MiddleDDispersionBoundFI := by
  obtain ⟨Xs, _, hsave⟩ := mid_fejer_x_saving_fi
  intro δ hδ hδ'
  obtain ⟨X,_,hoff⟩ := sum_off_superGood_tau_sq_le δ hδ hδ'
  have hp : 0 < 1 / 4 + δ := by linarith
  have hev := (Filter.eventually_ge_atTop (16 : ℝ)).and
    ((Filter.eventually_ge_atTop X).and
    ((Real.tendsto_log_atTop.eventually (Filter.eventually_ge_atTop (10 ^ 16))).and
    (eventually_midTauFI.and ((mid_eventual_floor hp 80000).and
    ((mid_eventual_length hp 1).and (Filter.eventually_ge_atTop Xs))))))
  obtain ⟨X₀,hX⟩ := hev.exists_forall_of_atTop
  refine ⟨X₀,(hX X₀ le_rfl).1,?_⟩
  intro x hx D N M₀ M₁ k α hD hdn hn hN hM₀ hM hM₂ hm hlo hk ha
  obtain ⟨hx16,hxoff,hlog,ht,hbig,⟨hd2,_⟩,hxs⟩ := hX x hx
  have hx0 : 0 < x := by linarith
  have h1 : 1 ≤ Real.log x := by linarith
  have hd : 2 ≤ D := hd2.trans hD
  have hdn' : 1 ≤ D := by omega
  have hn1 := hdn'.trans hdn
  have hbig' := hbig.trans (Nat.cast_le.mpr (hD.trans hdn))
  have h800 := (pow_le_pow_right₀ h1 (by decide : (800 : ℕ) ≤ 80000)).trans hbig'
  have hnx : (N : ℝ) ≤ x := by
    have hle : N ≤ N * M₁ := Nat.le_mul_of_pos_right _ (hM₀.trans hM)
    exact (Nat.cast_le.mpr (hle.trans hm)).trans (Nat.floor_le hx0.le)
  let B := fun _ : ℕ => (N : ℝ) * Real.sqrt (N : ℝ) / (Real.log x) ^ 449
  have hB := midTotalCostFI hx0 hlog hn1 hnx hm
  have hb (j : ℕ) (_hj : j ∈ midBlocksFI x N) :
      ∀ u v : GaussianInt → ℂ, (∀ z, ‖u z‖ ≤ 1) → (∀ z, ‖v z‖ ≤ 1) →
        ‖midFormFI x (midEpsFI x) (midKFI x) D N k j u v‖ ≤ B j := by
    have hl : 16 ≤ Real.log x := by linarith
    obtain ⟨hd0,hd16,he,hed⟩ := mid_smoothing_params hl
    have hD4 : ⌊x ^ ((1 : ℝ) / 4)⌋₊ ≤ D := (Nat.floor_mono
      (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ x)
        (show 1 / 4 ≤ (1 : ℝ) / 4 + δ by linarith))).trans hD
    have hP : 1 ≤ P0Clean x := Nat.le_floor (one_le_pow₀ (one_le_pow₀ h1))
    have hP' : (P0Clean x : ℝ) ≤ Real.log x ^ 100 := by
      unfold P0Clean
      rw [← pow_mul]
      exact Nat.floor_le (by positivity)
    have hR : ((P0Clean x ^ 4 : ℕ) : ℝ) ≤ Real.log x ^ 400 := by
      rw [Nat.cast_pow]
      simpa only [← pow_mul] using pow_le_pow_left₀ (Nat.cast_nonneg _) hP' 4
    have hK : (midKFI x : ℝ) ≤ Real.log x ^ 600 := by
      refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ (Real.log x) ^ 360)).le.trans ?_
      have hpow := one_le_pow₀ h1 (n := 360)
      calc
        _ ≤ (Real.log x) ^ 360 * 2 := by rw [mul_two]; exact add_le_add le_rfl hpow
        _ ≤ (Real.log x) ^ 360 * Real.log x := mul_le_mul_of_nonneg_left
          (by linarith only [hl]) (zero_le_one.trans hpow)
        _ ≤ _ := by rw [← pow_succ]; exact pow_le_pow_right₀ h1 (by decide)
    have hd50 : 1 / (1 / Real.log x ^ 44) ≤ Real.log x ^ 50 := by
      rw [one_div_one_div]; exact pow_le_pow_right₀ h1 (by decide)
    refine hsave x hxs (k := k) (r := 1) (M := ⌊(Real.log x) ^ 800⌋₊)
      (R := P0Clean x ^ 4) (K := midKFI x) (P := P0Clean x)
      (S := oddPrimesLe (P0Clean x)) (A := midBlockFI x N j) hD4 hd hdn hn hnx hk
      (Nat.le_floor (one_le_pow₀ h1)) (Nat.one_le_pow _ _ hP) (Nat.floor_le (by positivity))
      hR le_rfl (by simpa only [Nat.cast_one] using (one_le_pow₀ h1 (n := 300)))
      hP' hK (fun _ hp => (mem_oddPrimesLe_iff.mp hp).2.1) ?_ hd0 hd16 hd50 he hed
      (fun d => (jacWeightBig (P0Clean x) d : ℂ)) (fun _ _ => mid_weight_bound _ _)
    intro d hd'
    obtain ⟨hi,hlo,ho,hs,htau⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hd').1
    exact ⟨hlo,(Finset.mem_Icc.mp hi).2,ho,hs,htau⟩
  have hb0 : 0 ≤ ∑ j ∈ midBlocksFI x N, B j := by
    refine Finset.sum_nonneg fun j hj => ?_
    exact (norm_nonneg _).trans (hb j hj (fun _ => 0) (fun _ => 0)
      (fun _ => by simp) (fun _ => by simp))
  have hrad : radIntegral M₀ M₁ / 2 * (∑ j ∈ midBlocksFI x N, B j) ≤
      3 / 16 * midBudgetFI x N :=
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (radIntegral_le M₀ M₁)
      (by norm_num : (0 : ℝ) ≤ 2)) hb0).trans hB
  have he := hoff x hxoff D N M₀ M₁ k α (midOffWeightFI x D N) hD hdn hn hN
    hM₀ hM hM₂ hm hlo hk ha.bound (fun i hi => by simp [midOffWeightFI,hi])
    (midOffWeightFI_bound ht)
  exact (mid_raw_to_forms_fi hx0 hlog hdn' hdn hn hm h800 hnx ht ha.bound he B hb).trans
    ((add_le_add (le_refl _) hrad).trans_eq (by unfold midBudgetFI; ring))

theorem frozen_main_of_spin_dispersion (hs : SpinDispersionBoundFI) : FrozenMainStatementFI :=
  frozen_main_of_middle_spin middleD_dispersion_bound_fi hs

theorem frozen_main_of_low_spin (h : LowSpinDispersionBoundFI) : FrozenMainStatementFI :=
  frozen_main_of_spin_dispersion (spin_dispersion_of_low h)

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4
