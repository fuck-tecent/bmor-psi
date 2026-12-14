import Mathlib
import Conjectures.Goldbach.BettinChandee2018TrilinearKloostermanFractions.Common
import Conjectures.Goldbach.BettinChandee2018TrilinearKloostermanFractions.IncompleteKloosterman
import Conjectures.Goldbach.FouvryRadziwill2022PrimeModuliUnbalancedConvolutions.Defs
import Conjectures.Goldbach.FouvryRadziwill2022PrimeModuliUnbalancedConvolutions.DivisorMoments
import Conjectures.Goldbach.FouvryRadziwill2022PrimeModuliUnbalancedConvolutions.PhaseTransform

open Finset BigOperators

namespace FouvryRadziwill

section ElementaryHelpers

lemma invVal_modEq_of_dvd {x m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hmn : m ∣ n) (hcop : Nat.Coprime x n) :
    BettinChandee.invVal x n ≡ BettinChandee.invVal x m [MOD m] := by
  have hcop_m : Nat.Coprime x m := hcop.coprime_dvd_right hmn
  have h1 : x * BettinChandee.invVal x n ≡ 1 [MOD m] :=
    (BettinChandee.invVal_mul_modEq hn hcop).of_dvd hmn
  have h2 : x * BettinChandee.invVal x m ≡ 1 [MOD m] :=
    BettinChandee.invVal_mul_modEq hm hcop_m
  exact Nat.ModEq.cancel_left_of_coprime hcop_m.symm (h1.trans h2.symm)

lemma eC_invVal_mul_split {A : ℤ} {u x m : ℕ} (hm : 1 ≤ m)
    (hu : Nat.Coprime u m) (hx : Nat.Coprime x m) :
    BettinChandee.eC (((A * (BettinChandee.invVal (u * x) m : ℤ) : ℤ) : ℝ) / (m : ℝ)) =
      BettinChandee.eC
        ((((A * (BettinChandee.invVal u m : ℤ)) *
          (BettinChandee.invVal x m : ℤ) : ℤ) : ℝ) / (m : ℝ)) := by
  have hmod := BettinChandee.invVal_mul_mod hm hu hx
  obtain ⟨z, hz⟩ := Nat.modEq_iff_dvd.mp hmod.symm
  apply BettinChandee.eC_eq_of_int_sub (k := A * z)
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have hzR : (BettinChandee.invVal (u * x) m : ℝ) -
      (BettinChandee.invVal u m : ℝ) * (BettinChandee.invVal x m : ℝ) =
      (m : ℝ) * (z : ℝ) := by exact_mod_cast hz
  push_cast
  field_simp [hm0]
  have hmul := congrArg (fun t : ℝ => (A : ℝ) * t) hzR
  linarith only [hmul]

lemma eC_invVal_lift {A : ℤ} {x m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hmn : m ∣ n) (hcop : Nat.Coprime x n) :
    BettinChandee.eC (((A * (BettinChandee.invVal x m : ℤ) : ℤ) : ℝ) / (m : ℝ)) =
      BettinChandee.eC
        ((((A * ((n / m : ℕ) : ℤ)) * (BettinChandee.invVal x n : ℤ) : ℤ) : ℝ) / (n : ℝ)) := by
  have hmod := (invVal_modEq_of_dvd hm hn hmn hcop).symm
  obtain ⟨z, hz⟩ := Nat.modEq_iff_dvd.mp hmod.symm
  set q : ℕ := n / m
  have hmul_eq : m * q = n := Nat.mul_div_cancel' hmn
  have hq_pos : 1 ≤ q := Nat.div_pos (Nat.le_of_dvd (by omega) hmn) (by omega)
  apply BettinChandee.eC_eq_of_int_sub (k := A * z)
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  have hnR : (n : ℝ) = (m : ℝ) * (q : ℝ) := by exact_mod_cast hmul_eq.symm
  have hzR : (BettinChandee.invVal x m : ℝ) - (BettinChandee.invVal x n : ℝ) =
      (m : ℝ) * (z : ℝ) := by exact_mod_cast hz
  push_cast
  rw [hnR]
  field_simp [hm0, hq0]
  have hmul := congrArg (fun t : ℝ => (A : ℝ) * t) hzR
  linarith only [hmul]

lemma coprime_lcm_mul_iff (x a b c : ℕ) :
    Nat.Coprime x (Nat.lcm a b * c) ↔
      Nat.Coprime x c ∧ Nat.Coprime x a ∧ Nat.Coprime x b := by
  constructor
  · intro h
    have hxc : Nat.Coprime x c := h.coprime_dvd_right (dvd_mul_left c (Nat.lcm a b))
    have hxl : Nat.Coprime x (Nat.lcm a b) := h.coprime_dvd_right (dvd_mul_right (Nat.lcm a b) c)
    exact ⟨hxc, hxl.coprime_dvd_right (Nat.dvd_lcm_left a b),
      hxl.coprime_dvd_right (Nat.dvd_lcm_right a b)⟩
  · rintro ⟨hxc, hxa, hxb⟩
    have hxl : Nat.Coprime x (Nat.lcm a b) :=
      (hxa.mul_right hxb).coprime_dvd_right (Nat.lcm_dvd (dvd_mul_right a b) (dvd_mul_left b a))
    exact hxl.mul_right hxc

lemma eC_invVal_comb {A₁ A₂ : ℤ} {x ν₁ ν₂ q₂ : ℕ}
    (hν₁ : 1 ≤ ν₁) (hν₂ : 1 ≤ ν₂) (hq₂ : 1 ≤ q₂)
    (hcop : Nat.Coprime x (Nat.lcm ν₁ ν₂ * q₂)) :
    BettinChandee.eC (((A₁ * (BettinChandee.invVal x (ν₁ * q₂) : ℤ) : ℤ) : ℝ) /
        ((ν₁ * q₂ : ℕ) : ℝ)) *
      starRingEnd ℂ (BettinChandee.eC (((A₂ * (BettinChandee.invVal x (ν₂ * q₂) : ℤ) : ℤ) : ℝ) /
        ((ν₂ * q₂ : ℕ) : ℝ))) =
      BettinChandee.eC
        ((((A₁ * ((Nat.lcm ν₁ ν₂ / ν₁ : ℕ) : ℤ) - A₂ * ((Nat.lcm ν₁ ν₂ / ν₂ : ℕ) : ℤ)) *
          (BettinChandee.invVal x (Nat.lcm ν₁ ν₂ * q₂) : ℤ) : ℤ) : ℝ) /
          ((Nat.lcm ν₁ ν₂ * q₂ : ℕ) : ℝ)) := by
  have hlcm_pos : 1 ≤ Nat.lcm ν₁ ν₂ :=
    Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
  have hR_pos : 1 ≤ Nat.lcm ν₁ ν₂ * q₂ := Nat.mul_pos hlcm_pos hq₂
  have hdvd1 : ν₁ * q₂ ∣ Nat.lcm ν₁ ν₂ * q₂ := Nat.mul_dvd_mul_right (Nat.dvd_lcm_left ν₁ ν₂) q₂
  have hdvd2 : ν₂ * q₂ ∣ Nat.lcm ν₁ ν₂ * q₂ := Nat.mul_dvd_mul_right (Nat.dvd_lcm_right ν₁ ν₂) q₂
  have hdiv1 : (Nat.lcm ν₁ ν₂ * q₂) / (ν₁ * q₂) = Nat.lcm ν₁ ν₂ / ν₁ :=
    Nat.mul_div_mul_right _ _ (by omega : 0 < q₂)
  have hdiv2 : (Nat.lcm ν₁ ν₂ * q₂) / (ν₂ * q₂) = Nat.lcm ν₁ ν₂ / ν₂ :=
    Nat.mul_div_mul_right _ _ (by omega : 0 < q₂)
  rw [eC_invVal_lift (Nat.mul_pos hν₁ hq₂) hR_pos hdvd1 hcop,
    eC_invVal_lift (Nat.mul_pos hν₂ hq₂) hR_pos hdvd2 hcop,
    hdiv1, hdiv2, BettinChandee.star_eC, ← BettinChandee.eC_add]
  congr 1
  push_cast
  ring

lemma total_variation_div_nat_le {L R : ℕ} (hL : 1 ≤ L) (hLR : L ≤ R) (C : ℝ) :
    ∑ x ∈ Finset.Ico L R, |C / (x : ℝ) - C / ((x + 1 : ℕ) : ℝ)| ≤ |C| / (L : ℝ) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  by_cases hC : 0 ≤ C
  · have hanti : ∀ x ∈ Finset.Ico L R, C / ((x + 1 : ℕ) : ℝ) ≤ C / (x : ℝ) := by
      intro x hx
      have hx1 : 1 ≤ x := hL.trans (Finset.mem_Ico.mp hx).1
      have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
      exact div_le_div_of_nonneg_left hC hx_pos (by exact_mod_cast Nat.le_succ x)
    have htv := BettinChandee.total_variation_antitone_le hLR (fun x : ℕ => C / (x : ℝ)) hanti
    have hCR_nn : 0 ≤ C / (R : ℝ) := div_nonneg hC hR_pos.le
    rw [htv, abs_of_nonneg hC]
    linarith only [hCR_nn]
  · push Not at hC
    have hmono : ∀ x ∈ Finset.Ico L R, C / (x : ℝ) ≤ C / ((x + 1 : ℕ) : ℝ) := by
      intro x hx
      have hx1 : 1 ≤ x := hL.trans (Finset.mem_Ico.mp hx).1
      have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
      have hneg := div_le_div_of_nonneg_left (by linarith only [hC] : 0 ≤ -C) hx_pos
        (by exact_mod_cast Nat.le_succ x : (x : ℝ) ≤ ((x + 1 : ℕ) : ℝ))
      have h1 : -C / ((x + 1 : ℕ) : ℝ) = -(C / ((x + 1 : ℕ) : ℝ)) := by ring
      have h2 : -C / (x : ℝ) = -(C / (x : ℝ)) := by ring
      linarith only [hneg, h1, h2]
    have htv := BettinChandee.total_variation_monotone_le hLR (fun x : ℕ => C / (x : ℝ)) hmono
    have hCR_le : C / (R : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hC.le hR_pos.le
    rw [htv, abs_of_neg hC]
    have hneg_div : -C / (L : ℝ) = -(C / (L : ℝ)) := by ring
    linarith only [hCR_le, hneg_div]

lemma card_Icc_dvd_le (B t : ℕ) (ht : 1 ≤ t) :
    (((Finset.Icc 1 B).filter (fun m => t ∣ m)).card : ℝ) ≤ (B : ℝ) / (t : ℝ) := by
  have hsub : (Finset.Icc 1 B).filter (fun m => t ∣ m) ⊆
      (Finset.Icc 1 (B / t)).image (fun j => t * j) := by
    intro m hm
    obtain ⟨hmI, ⟨j, rfl⟩⟩ := Finset.mem_filter.mp hm
    obtain ⟨hm1, hmB⟩ := Finset.mem_Icc.mp hmI
    refine Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
    · by_contra hj0
      push Not at hj0
      interval_cases j
      simp at hm1
    · exact (Nat.le_div_iff_mul_le (by omega : 0 < t)).mpr (by rw [mul_comm]; exact hmB)
  have hcard : ((Finset.Icc 1 B).filter (fun m => t ∣ m)).card ≤ B / t := by
    calc
      ((Finset.Icc 1 B).filter (fun m => t ∣ m)).card
        ≤ ((Finset.Icc 1 (B / t)).image (fun j => t * j)).card := Finset.card_le_card hsub
      _ ≤ (Finset.Icc 1 (B / t)).card := Finset.card_image_le
      _ = B / t := by simp
  have hmul : t * ((Finset.Icc 1 B).filter (fun m => t ∣ m)).card ≤ B :=
    (Nat.mul_le_mul_left t hcard).trans (Nat.mul_div_le B t)
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  rw [le_div_iff₀ ht_pos, mul_comm]
  exact_mod_cast hmul

lemma card_signed_dvd_le (H t : ℕ) (ht : 1 ≤ t) :
    (((Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h => h ≠ 0 ∧ t ∣ h.natAbs)).card : ℝ) ≤
      2 * (H : ℝ) / (t : ℝ) := by
  have hsub : (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h => h ≠ 0 ∧ t ∣ h.natAbs) ⊆
      ((Finset.Icc 1 H).filter (fun m => t ∣ m)).image (fun m : ℕ => (m : ℤ)) ∪
      ((Finset.Icc 1 H).filter (fun m => t ∣ m)).image (fun m : ℕ => -(m : ℤ)) := by
    intro h hh
    obtain ⟨hhI, hne, hdvd⟩ := Finset.mem_filter.mp hh
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hhI
    have hm : h.natAbs ∈ (Finset.Icc 1 H).filter (fun m => t ∣ m) :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hdvd⟩
    by_cases hpos : 0 ≤ h
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨h.natAbs, hm, by omega⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨h.natAbs, hm, by omega⟩)
  have hcard :
      ((Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h => h ≠ 0 ∧ t ∣ h.natAbs)).card ≤
        2 * ((Finset.Icc 1 H).filter (fun m => t ∣ m)).card := by
    calc
      _ ≤ (((Finset.Icc 1 H).filter (fun m => t ∣ m)).image (fun m : ℕ => (m : ℤ)) ∪
            ((Finset.Icc 1 H).filter (fun m => t ∣ m)).image (fun m : ℕ => -(m : ℤ))).card :=
          Finset.card_le_card hsub
      _ ≤ (((Finset.Icc 1 H).filter (fun m => t ∣ m)).image (fun m : ℕ => (m : ℤ))).card +
            (((Finset.Icc 1 H).filter (fun m => t ∣ m)).image (fun m : ℕ => -(m : ℤ))).card :=
          Finset.card_union_le _ _
      _ ≤ ((Finset.Icc 1 H).filter (fun m => t ∣ m)).card +
            ((Finset.Icc 1 H).filter (fun m => t ∣ m)).card :=
          Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = 2 * ((Finset.Icc 1 H).filter (fun m => t ∣ m)).card := by ring
  have hcardR :
      (((Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h => h ≠ 0 ∧ t ∣ h.natAbs)).card : ℝ) ≤
        2 * (((Finset.Icc 1 H).filter (fun m => t ∣ m)).card : ℝ) := by exact_mod_cast hcard
  have hpos_le := card_Icc_dvd_le H t ht
  linarith only [hcardR, hpos_le, show 2 * ((H : ℝ) / (t : ℝ)) = 2 * (H : ℝ) / (t : ℝ) by ring]

lemma sum_Icc_inv_le_local (H : ℕ) :
    ∑ t ∈ Finset.Icc 1 H, (t : ℝ)⁻¹ ≤ Real.log (H : ℝ) + 1 := by
  have hh := harmonic_le_one_add_log H
  have heq : (harmonic H : ℝ) = ∑ t ∈ Finset.Icc 1 H, (t : ℝ)⁻¹ := by
    rw [harmonic_eq_sum_Icc, Rat.cast_sum]
    simp only [Rat.cast_inv, Rat.cast_natCast]
  linarith only [hh, heq]

lemma log_add_one_le_rpow {x ε : ℝ} (hx : 1 ≤ x) (hε : 0 < ε) :
    Real.log x + 1 ≤ (1 / ε + 1) * x ^ ε := by
  have hx_pos : 0 < x := by linarith only [hx]
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos ε)
  rw [Real.log_rpow hx_pos] at h1
  have hlog : Real.log x ≤ (1 / ε) * x ^ ε := by
    rw [one_div_mul_eq_div, le_div_iff₀ hε]
    linarith only [h1]
  have h1le : 1 ≤ x ^ ε := Real.one_le_rpow hx hε.le
  linarith only [hlog, h1le]

lemma sqrt_add_le_sqrt_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have hsq : (Real.sqrt a + Real.sqrt b) ^ 2 = a + b + 2 * Real.sqrt a * Real.sqrt b := by
    have h1 : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha
    have h2 : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb
    nlinarith only [h1, h2]
  have hnn : 0 ≤ 2 * Real.sqrt a * Real.sqrt b := by positivity
  linarith only [hsq, hnn]

lemma primeSet_bounds {Q : ℝ} {a : ℤ} {q : ℕ} (hQ : 2 < Q) (hq : q ∈ primeSet Q a) :
    Q / 2 < (q : ℝ) ∧ (q : ℝ) ≤ 2 * Q ∧ q.Prime ∧ Nat.Coprime q a.natAbs := by
  obtain ⟨hqI, hqp, hqcop⟩ := Finset.mem_filter.mp hq
  obtain ⟨hqlo, hqhi⟩ := Finset.mem_Icc.mp hqI
  have hlo1 : Q - 1 < (⌊Q⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one Q]
  have hlo2 : (⌊Q⌋₊ : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqlo
  have hhi1 : (q : ℝ) ≤ (⌊2 * Q⌋₊ : ℝ) := by exact_mod_cast hqhi
  have hhi2 : (⌊2 * Q⌋₊ : ℝ) ≤ 2 * Q := Nat.floor_le (by linarith only [hQ])
  exact ⟨by linarith only [hQ, hlo1, hlo2], by linarith only [hhi1, hhi2], hqp, hqcop⟩

lemma regime_Q_bounds {N Q : ℝ} {H : ℕ}
    (hN : 2 ≤ N) (hH : 1 ≤ H) (hHQ : 16 * (H : ℝ) * (2 * N) ^ 3 < Q) :
    1024 < Q ∧ 2 * N + 2 < Q ∧ 16 * N ^ 2 < Q ∧ (H : ℝ) < Q := by
  have hHR : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  have h2N : 4 ≤ 2 * N := by linarith only [hN]
  have hsq : 16 ≤ (2 * N) ^ 2 := by nlinarith only [h2N]
  have hcube_eq : (2 * N) ^ 3 = (2 * N) ^ 2 * (2 * N) := by ring
  have hcube : 64 ≤ (2 * N) ^ 3 := by nlinarith only [h2N, hsq, hcube_eq]
  have hH_mul : (2 * N) ^ 3 ≤ (H : ℝ) * (2 * N) ^ 3 :=
    le_mul_of_one_le_left (by linarith only [hcube]) hHR
  have h1024 : 1024 < Q := by nlinarith only [hcube, hH_mul, hHQ]
  have h2N2 : 2 * N + 2 < Q := by nlinarith only [h2N, hsq, hcube_eq, hH_mul, hHQ]
  have h16N2 : 16 * N ^ 2 < Q := by
    have : 16 * N ^ 2 = 4 * (2 * N) ^ 2 := by ring
    nlinarith only [this, h2N, hsq, hcube_eq, hH_mul, hHQ]
  have hHQ' : (H : ℝ) < Q := by nlinarith only [hHR, hcube, hHQ]
  exact ⟨h1024, h2N2, h16N2, hHQ'⟩

lemma primeSet_gt_two_N {N Q : ℝ} {H : ℕ} {a : ℤ} {q : ℕ}
    (hN : 2 ≤ N) (hH : 1 ≤ H) (hHQ : 16 * (H : ℝ) * (2 * N) ^ 3 < Q)
    (hq : q ∈ primeSet Q a) :
    ⌊2 * N⌋₊ < q ∧ 8 * (H : ℝ) * (2 * N) ^ 3 < (q : ℝ) := by
  obtain ⟨h1024, h2N2, _, _⟩ := regime_Q_bounds hN hH hHQ
  obtain ⟨hqlo, _, _, _⟩ := primeSet_bounds (by linarith only [h1024]) hq
  have hq_gt : 8 * (H : ℝ) * (2 * N) ^ 3 < (q : ℝ) := by linarith only [hHQ, hqlo]
  have hfl : (⌊2 * N⌋₊ : ℝ) ≤ 2 * N := Nat.floor_le (by linarith only [hN])
  have hqI := (Finset.mem_filter.mp hq).1
  have hq_ge : (⌊Q⌋₊ : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hqI).1
  have hQ_sub : Q - 1 < (⌊Q⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one Q]
  have hltR : (⌊2 * N⌋₊ : ℝ) < (q : ℝ) := by linarith only [h2N2, hfl, hq_ge, hQ_sub]
  exact ⟨by exact_mod_cast hltR, hq_gt⟩

lemma coprime_of_le_two_N_primeSet {N Q : ℝ} {H : ℕ} {a : ℤ} {q m : ℕ}
    (hN : 2 ≤ N) (hH : 1 ≤ H) (hHQ : 16 * (H : ℝ) * (2 * N) ^ 3 < Q)
    (hq : q ∈ primeSet Q a) (hm1 : 1 ≤ m) (hm2 : m ≤ ⌊2 * N⌋₊) :
    Nat.Coprime m q ∧ Nat.Coprime q m := by
  have hlt := (primeSet_gt_two_N hN hH hHQ hq).1
  have hqp := (Finset.mem_filter.mp hq).2.1
  have hndvd : ¬ q ∣ m := fun hdvd => by
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  have hqm : Nat.Coprime q m := hqp.coprime_iff_not_dvd.mpr hndvd
  exact ⟨hqm.symm, hqm⟩

end ElementaryHelpers

section CoreDecomposition

noncomputable def validTriples (N : ℝ) (H d d₁ r₃ : ℕ) : Finset (ℤ × ℕ × ℕ) :=
  (((Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h => h ≠ 0)) ×ˢ
    ((Finset.Icc 1 ⌊2 * N⌋₊) ×ˢ (Finset.Icc 1 ⌊2 * N⌋₊))).filter
    (fun p =>
      d * d₁ * p.2.1 ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊ ∧
      d * p.2.2 ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊ ∧
      Nat.Coprime p.2.1 (d * d₁) ∧
      Nat.Coprime (d₁ * p.2.1) p.2.2 ∧
      p.2.1 % (d * d₁) = r₃)

noncomputable def phaseSlope (M : ℝ) (a : ℤ) (t : ℝ) (d d₁ ν₁' : ℕ) : ℝ :=
  (a : ℝ) / ((d * d₁ * ν₁' : ℕ) : ℝ) - t * M

noncomputable def tripleWeight (a : ℤ) (β : ℕ → ℂ) (d d₁ r₁ r₃ q₂ : ℕ)
    (p : ℤ × ℕ × ℕ) : ℂ :=
  β (d * d₁ * p.2.1) * starRingEnd ℂ (β (d * p.2.2)) *
  BettinChandee.eC
    (-(((a * p.1 : ℤ) * (BettinChandee.invVal (r₃ * r₁ * q₂) (d * d₁) : ℤ) : ℤ) : ℝ) /
      ((d * d₁ : ℕ) : ℝ))

noncomputable def tripleCoeff (a : ℤ) (d d₁ q₂ : ℕ) (p : ℤ × ℕ × ℕ) : ℤ :=
  a * (((d₁ * p.2.1 : ℕ) : ℤ) - (p.2.2 : ℤ)) * p.1 *
    (BettinChandee.invVal (d * d₁ * p.2.2) (p.2.1 * q₂) : ℤ)

noncomputable def innerSum (M : ℝ) (a : ℤ) (t : ℝ) (β : ℕ → ℂ)
    (N : ℝ) (H d d₁ r₁ r₃ q₂ q₁ : ℕ) : ℂ :=
  ∑ p ∈ validTriples N H d d₁ r₃,
    if Nat.Coprime q₁ p.2.1 then
      tripleWeight a β d d₁ r₁ r₃ q₂ p *
      BettinChandee.eC (phaseSlope M a t d d₁ p.2.1 * (p.1 : ℝ) / ((q₁ : ℝ) * (q₂ : ℝ))) *
      BettinChandee.eC
        (((tripleCoeff a d d₁ q₂ p * (BettinChandee.invVal q₁ (p.2.1 * q₂) : ℤ) : ℤ) : ℝ) /
          ((p.2.1 * q₂ : ℕ) : ℝ))
    else 0

lemma validTriples_mem_props {N : ℝ} {H d d₁ r₃ : ℕ} {p : ℤ × ℕ × ℕ}
    (hp : p ∈ validTriples N H d d₁ r₃) :
    p.1 ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h => h ≠ 0) ∧
    1 ≤ p.2.1 ∧ p.2.1 ≤ ⌊2 * N⌋₊ ∧
    1 ≤ p.2.2 ∧ p.2.2 ≤ ⌊2 * N⌋₊ ∧
    d * d₁ * p.2.1 ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊ ∧
    d * p.2.2 ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊ ∧
    Nat.Coprime p.2.1 (d * d₁) ∧
    Nat.Coprime (d₁ * p.2.1) p.2.2 ∧
    p.2.1 % (d * d₁) = r₃ := by
  obtain ⟨hp_prod, h1, h2, h3, h4, h5⟩ := Finset.mem_filter.mp hp
  obtain ⟨hh, hnu⟩ := Finset.mem_product.mp hp_prod
  obtain ⟨hnu1, hnu2⟩ := Finset.mem_product.mp hnu
  obtain ⟨hnu1_lo, hnu1_hi⟩ := Finset.mem_Icc.mp hnu1
  obtain ⟨hnu2_lo, hnu2_hi⟩ := Finset.mem_Icc.mp hnu2
  exact ⟨hh, hnu1_lo, hnu1_hi, hnu2_lo, hnu2_hi, h1, h2, h3, h4, h5⟩

lemma validTriples_diff_ne_zero {N D : ℝ} {H d d₁ r₃ : ℕ} {p : ℤ × ℕ × ℕ}
    (hN : 2 ≤ N) (hDN : D < N) (hd : 1 ≤ d) (hdD : d ≤ ⌊D⌋₊) (hd₁ : 1 ≤ d₁)
    (hsm : IsSmoothOver d d₁) (hp : p ∈ validTriples N H d d₁ r₃) :
    ((d₁ * p.2.1 : ℕ) : ℤ) - (p.2.2 : ℤ) ≠ 0 := by
  obtain ⟨_, hnu1_lo, _, hnu2_lo, _, hn1, hn2, hcop1, hcop2, _⟩ := validTriples_mem_props hp
  have huniq := decomp_unique (n₁ := d * d₁ * p.2.1) (n₂ := d * p.2.2) rfl rfl
    hd hd₁ hnu1_lo hnu2_lo hsm (hcop1.coprime_dvd_right (dvd_mul_right d d₁)) hcop2
  have hn1_pos : 1 ≤ d * d₁ * p.2.1 := dyadic2_pos (by linarith only [hN]) hn1
  have hn2_pos : 1 ≤ d * p.2.2 := dyadic2_pos (by linarith only [hN]) hn2
  have hn1_gt : N < ((d * d₁ * p.2.1 : ℕ) : ℝ) := dyadic2_gt (by linarith only [hN]) hn1
  have hD_nn : 0 ≤ D := by
    by_contra h
    push Not at h
    rw [Nat.floor_of_nonpos h.le] at hdD
    omega
  have hd_leD : (d : ℝ) ≤ D := (Nat.le_floor_iff hD_nn).mp hdD
  have hd_lt : nGcd (d * d₁ * p.2.1) (d * p.2.2) < d * d₁ * p.2.1 := by
    rw [huniq.1]
    have : (d : ℝ) < ((d * d₁ * p.2.1 : ℕ) : ℝ) := by linarith only [hd_leD, hDN, hn1_gt]
    exact_mod_cast this
  have hne := decomp_diff_ne_zero hn1_pos hn2_pos hd_lt
  rw [huniq.2.1, huniq.2.2.1, huniq.2.2.2] at hne
  exact hne

lemma validTriples_card_le {N : ℝ} (hN : 0 ≤ N) (H d d₁ r₃ : ℕ) :
    ((validTriples N H d d₁ r₃).card : ℝ) ≤ 8 * (H : ℝ) * N ^ 2 := by
  have hle : (validTriples N H d d₁ r₃).card ≤
      ((Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h => h ≠ 0)).card *
      ((Finset.Icc 1 ⌊2 * N⌋₊).card * (Finset.Icc 1 ⌊2 * N⌋₊).card) := by
    calc
      (validTriples N H d d₁ r₃).card
        ≤ (((Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h => h ≠ 0)) ×ˢ
            ((Finset.Icc 1 ⌊2 * N⌋₊) ×ˢ (Finset.Icc 1 ⌊2 * N⌋₊))).card :=
          Finset.card_filter_le _ _
      _ = _ := by rw [Finset.card_product, Finset.card_product]
  have hh_card : (((Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h => h ≠ 0)).card : ℝ) ≤
      2 * (H : ℝ) := by
    have h1 := card_signed_dvd_le H 1 le_rfl
    have heq : (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h => h ≠ 0 ∧ 1 ∣ h.natAbs) =
        (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h => h ≠ 0) := by
      ext h; simp
    rw [heq] at h1
    simpa using h1
  have hn_card : ((Finset.Icc 1 ⌊2 * N⌋₊).card : ℝ) ≤ 2 * N := by
    simp only [Nat.card_Icc, Nat.add_sub_cancel]
    exact Nat.floor_le (by linarith only [hN])
  have hleR : ((validTriples N H d d₁ r₃).card : ℝ) ≤
      (((Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h => h ≠ 0)).card : ℝ) *
      (((Finset.Icc 1 ⌊2 * N⌋₊).card : ℝ) * ((Finset.Icc 1 ⌊2 * N⌋₊).card : ℝ)) := by
    exact_mod_cast hle
  have hnn_n : 0 ≤ ((Finset.Icc 1 ⌊2 * N⌋₊).card : ℝ) := Nat.cast_nonneg _
  have hmul_n : ((Finset.Icc 1 ⌊2 * N⌋₊).card : ℝ) * ((Finset.Icc 1 ⌊2 * N⌋₊).card : ℝ) ≤
      (2 * N) * (2 * N) := mul_le_mul hn_card hn_card hnn_n (by linarith only [hN])
  calc
    ((validTriples N H d d₁ r₃).card : ℝ)
      ≤ (2 * (H : ℝ)) * ((2 * N) * (2 * N)) :=
        hleR.trans (mul_le_mul hh_card hmul_n (by positivity) (by positivity))
    _ = 8 * (H : ℝ) * N ^ 2 := by ring

private lemma wErr1Phase_eq_factored {M N Q : ℝ} {H d d₁ r₁ r₃ q₁ q₂ : ℕ}
    {a : ℤ} {t : ℝ} {p : ℤ × ℕ × ℕ}
    (hN : 2 ≤ N) (hH : 1 ≤ H) (hHQ : 16 * (H : ℝ) * (2 * N) ^ 3 < Q)
    (hd : 1 ≤ d) (hd₁ : 1 ≤ d₁) (hsm : IsSmoothOver d d₁)
    (hq₁ : q₁ ∈ primeSet Q a) (hq₂ : q₂ ∈ primeSet Q a) (hq12 : q₁ ≠ q₂)
    (hr₁ : q₁ % (d * d₁) = r₁) (hp : p ∈ validTriples N H d d₁ r₃) :
    wErr1Phase M a p.1 t q₁ q₂ (d * d₁ * p.2.1) (d * p.2.2) =
      BettinChandee.eC
        (-(((a * p.1 : ℤ) * (BettinChandee.invVal (r₃ * r₁ * q₂) (d * d₁) : ℤ) : ℤ) : ℝ) /
          ((d * d₁ : ℕ) : ℝ)) *
      BettinChandee.eC (phaseSlope M a t d d₁ p.2.1 * (p.1 : ℝ) / ((q₁ : ℝ) * (q₂ : ℝ))) *
      BettinChandee.eC
        (((tripleCoeff a d d₁ q₂ p * (BettinChandee.invVal q₁ (p.2.1 * q₂) : ℤ) : ℤ) : ℝ) /
          ((p.2.1 * q₂ : ℕ) : ℝ)) := by
  obtain ⟨_, hnu1_lo, hnu1_hi, hnu2_lo, hnu2_hi, hn1, hn2, hcop_nu1_dd1, hcop_d1nu1_nu2, hmod_nu1⟩ :=
    validTriples_mem_props hp
  have huniq := decomp_unique (n₁ := d * d₁ * p.2.1) (n₂ := d * p.2.2) rfl rfl
    hd hd₁ hnu1_lo hnu2_lo hsm (hcop_nu1_dd1.coprime_dvd_right (dvd_mul_right d d₁)) hcop_d1nu1_nu2
  have hq1_p := (Finset.mem_filter.mp hq₁).2.1
  have hq2_p := (Finset.mem_filter.mp hq₂).2.1
  have hq1_pos : 1 ≤ q₁ := hq1_p.one_le
  have hq2_pos : 1 ≤ q₂ := hq2_p.one_le
  have hd_le : d ≤ ⌊2 * N⌋₊ := by
    have h1 := (Finset.mem_Ioc.mp hn2).2
    have h2 : d ≤ d * p.2.2 := Nat.le_mul_of_pos_right d (by omega)
    omega
  have hd1_le : d₁ ≤ ⌊2 * N⌋₊ := by
    have h1 := (Finset.mem_Ioc.mp hn1).2
    have h2 : d₁ ≤ d * d₁ * p.2.1 := by
      have ha : d₁ ≤ d * d₁ := Nat.le_mul_of_pos_left d₁ (by omega)
      have hb : d * d₁ ≤ d * d₁ * p.2.1 := Nat.le_mul_of_pos_right _ (by omega)
      omega
    omega
  have hcop_q1_q2 : Nat.Coprime q₁ q₂ := (Nat.coprime_primes hq1_p hq2_p).mpr hq12
  have hcop_q1_nu1 : Nat.Coprime q₁ p.2.1 :=
    (coprime_of_le_two_N_primeSet hN hH hHQ hq₁ hnu1_lo hnu1_hi).2
  have hcop_d_q2 : Nat.Coprime d q₂ := (coprime_of_le_two_N_primeSet hN hH hHQ hq₂ hd hd_le).1
  have hcop_d1_q2 : Nat.Coprime d₁ q₂ := (coprime_of_le_two_N_primeSet hN hH hHQ hq₂ hd₁ hd1_le).1
  have hcop_nu2_q2 : Nat.Coprime p.2.2 q₂ :=
    (coprime_of_le_two_N_primeSet hN hH hHQ hq₂ hnu2_lo hnu2_hi).1
  have hcop_nu2_nu1 : Nat.Coprime p.2.2 p.2.1 :=
    (hcop_d1nu1_nu2.coprime_dvd_left (dvd_mul_left p.2.1 d₁)).symm
  have hcop_u : Nat.Coprime (d * d₁ * p.2.2) (p.2.1 * q₂) := by
    refine Nat.Coprime.mul_right ?_ ?_
    · exact hcop_nu1_dd1.symm.mul_left hcop_nu2_nu1
    · exact (hcop_d_q2.mul_left hcop_d1_q2).mul_left hcop_nu2_q2
  have hcop_q1_m : Nat.Coprime q₁ (p.2.1 * q₂) := hcop_q1_nu1.mul_right hcop_q1_q2
  have hmod_inv1 : p.2.1 * q₁ * q₂ ≡ r₃ * r₁ * q₂ [MOD d * d₁] := by
    have h1 : p.2.1 ≡ r₃ [MOD d * d₁] := by rw [← hmod_nu1]; exact (Nat.mod_modEq p.2.1 (d * d₁)).symm
    have h2 : q₁ ≡ r₁ [MOD d * d₁] := by rw [← hr₁]; exact (Nat.mod_modEq q₁ (d * d₁)).symm
    exact (h1.mul h2).mul_right q₂
  have hinv1_eq : BettinChandee.invVal (p.2.1 * q₁ * q₂) (d * d₁) =
      BettinChandee.invVal (r₃ * r₁ * q₂) (d * d₁) :=
    BettinChandee.invVal_eq_of_modEq hmod_inv1
  have hf12 :
      BettinChandee.eC (((a * p.1 : ℤ) : ℝ) / ((d * d₁ * p.2.1 * q₁ * q₂ : ℕ) : ℝ)) *
        BettinChandee.eC (-(t * (p.1 : ℝ) * M / ((q₁ * q₂ : ℕ) : ℝ))) =
      BettinChandee.eC (phaseSlope M a t d d₁ p.2.1 * (p.1 : ℝ) / ((q₁ : ℝ) * (q₂ : ℝ))) := by
    rw [← BettinChandee.eC_add]
    congr 1
    unfold phaseSlope
    have hd0 : (d : ℝ) ≠ 0 := by positivity
    have hd10 : (d₁ : ℝ) ≠ 0 := by positivity
    have hnu10 : (p.2.1 : ℝ) ≠ 0 := by positivity
    have hq10 : (q₁ : ℝ) ≠ 0 := by positivity
    have hq20 : (q₂ : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [hd0, hd10, hnu10, hq10, hq20]
    ring
  have hf4 :
      BettinChandee.eC ((((a * (((d₁ * p.2.1 : ℕ) : ℤ) - (p.2.2 : ℤ)) * p.1 *
        (BettinChandee.invVal (d * d₁ * p.2.2 * q₁) (p.2.1 * q₂) : ℤ) : ℤ) : ℝ)) /
        ((p.2.1 * q₂ : ℕ) : ℝ)) =
      BettinChandee.eC
        (((tripleCoeff a d d₁ q₂ p * (BettinChandee.invVal q₁ (p.2.1 * q₂) : ℤ) : ℤ) : ℝ) /
          ((p.2.1 * q₂ : ℕ) : ℝ)) := by
    unfold tripleCoeff
    exact eC_invVal_mul_split (Nat.mul_pos hnu1_lo hq2_pos) hcop_u hcop_q1_m
  unfold wErr1Phase
  dsimp only
  change BettinChandee.eC (((a * p.1 : ℤ) : ℝ) /
        ((nGcd (d * d₁ * p.2.1) (d * p.2.2) * nSmooth (d * d₁ * p.2.1) (d * p.2.2) *
          nPrime1 (d * d₁ * p.2.1) (d * p.2.2) * q₁ * q₂ : ℕ) : ℝ)) *
      BettinChandee.eC (-(t * (p.1 : ℝ) * M / ((q₁ * q₂ : ℕ) : ℝ))) *
      BettinChandee.eC (-(((a * p.1 : ℤ) *
          (BettinChandee.invVal (nPrime1 (d * d₁ * p.2.1) (d * p.2.2) * q₁ * q₂)
            (nGcd (d * d₁ * p.2.1) (d * p.2.2) * nSmooth (d * d₁ * p.2.1) (d * p.2.2)) : ℤ) : ℤ) : ℝ) /
        ((nGcd (d * d₁ * p.2.1) (d * p.2.2) * nSmooth (d * d₁ * p.2.1) (d * p.2.2) : ℕ) : ℝ)) *
      BettinChandee.eC ((((a * (((nSmooth (d * d₁ * p.2.1) (d * p.2.2) *
            nPrime1 (d * d₁ * p.2.1) (d * p.2.2) : ℕ) : ℤ) -
          (nRed2 (d * d₁ * p.2.1) (d * p.2.2) : ℤ)) * p.1 *
          (BettinChandee.invVal (nGcd (d * d₁ * p.2.1) (d * p.2.2) *
            nSmooth (d * d₁ * p.2.1) (d * p.2.2) * nRed2 (d * d₁ * p.2.1) (d * p.2.2) * q₁)
            (nPrime1 (d * d₁ * p.2.1) (d * p.2.2) * q₂) : ℤ) : ℤ) : ℝ)) /
        ((nPrime1 (d * d₁ * p.2.1) (d * p.2.2) * q₂ : ℕ) : ℝ)) = _
  rw [huniq.1, huniq.2.1, huniq.2.2.1, huniq.2.2.2, hf12, hinv1_eq, hf4]
  ring

private lemma inner_n1_n2_sum_eq {M N Q D : ℝ} {H q₁ q₂ : ℕ} {a : ℤ} {t : ℝ} {β : ℕ → ℂ}
    (hN : 2 ≤ N) (hD : 1 ≤ D) (hH : 1 ≤ H) (hHQ : 16 * (H : ℝ) * (2 * N) ^ 3 < Q)
    (hq₁ : q₁ ∈ primeSet Q a) (hq₂ : q₂ ∈ primeSet Q a) (hq12 : q₁ ≠ q₂) :
    (∑ n₁ ∈ (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁ ∧ Nat.Coprime n₁ q₂),
      ∑ n₂ ∈ (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter (fun n₂ : ℕ =>
          Nat.Coprime n₂ q₁ ∧ Nat.Coprime n₂ q₂ ∧
          (Nat.gcd n₁ n₂ : ℝ) ≤ D ∧
          (BettinChandee.gcdInfty (Nat.gcd n₁ n₂) (n₁ / Nat.gcd n₁ n₂) : ℝ) ≤ D),
        β n₁ * starRingEnd ℂ (β n₂) *
        ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0),
          wErr1Phase M a h t q₁ q₂ n₁ n₂) =
    ∑ d ∈ Finset.Icc 1 ⌊D⌋₊,
      ∑ d₁ ∈ (Finset.Icc 1 ⌊D⌋₊).filter (fun d₁ => IsSmoothOver d d₁),
        ∑ r₃ ∈ Finset.range (d * d₁),
          innerSum M a t β N H d d₁ (q₁ % (d * d₁)) r₃ q₂ q₁ := by
  have hdrop1 : (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter
      (fun n₁ : ℕ => Nat.Coprime n₁ q₁ ∧ Nat.Coprime n₁ q₂) = Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊ := by
    ext n₁
    simp only [Finset.mem_filter, and_iff_left_iff_imp]
    intro hn₁
    have hn1_pos : 1 ≤ n₁ := dyadic2_pos (by linarith only [hN]) hn₁
    have hn1_hi : n₁ ≤ ⌊2 * N⌋₊ := (Finset.mem_Ioc.mp hn₁).2
    exact ⟨(coprime_of_le_two_N_primeSet hN hH hHQ hq₁ hn1_pos hn1_hi).1,
      (coprime_of_le_two_N_primeSet hN hH hHQ hq₂ hn1_pos hn1_hi).1⟩
  rw [hdrop1]
  have hdrop2 : ∀ n₁ ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
      (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter (fun n₂ : ℕ =>
          Nat.Coprime n₂ q₁ ∧ Nat.Coprime n₂ q₂ ∧
          (Nat.gcd n₁ n₂ : ℝ) ≤ D ∧
          (BettinChandee.gcdInfty (Nat.gcd n₁ n₂) (n₁ / Nat.gcd n₁ n₂) : ℝ) ≤ D) =
      (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter (fun n₂ : ℕ =>
          (Nat.gcd n₁ n₂ : ℝ) ≤ D ∧
          (BettinChandee.gcdInfty (Nat.gcd n₁ n₂) (n₁ / Nat.gcd n₁ n₂) : ℝ) ≤ D) := by
    intro n₁ _
    ext n₂
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hn2, _, _, h3, h4⟩; exact ⟨hn2, h3, h4⟩
    · rintro ⟨hn2, h3, h4⟩
      have hn2_pos : 1 ≤ n₂ := dyadic2_pos (by linarith only [hN]) hn2
      have hn2_hi : n₂ ≤ ⌊2 * N⌋₊ := (Finset.mem_Ioc.mp hn2).2
      exact ⟨hn2, (coprime_of_le_two_N_primeSet hN hH hHQ hq₁ hn2_pos hn2_hi).1,
        (coprime_of_le_two_N_primeSet hN hH hHQ hq₂ hn2_pos hn2_hi).1, h3, h4⟩
  rw [Finset.sum_congr rfl fun n₁ hn₁ => by rw [hdrop2 n₁ hn₁]]
  let S_pair : Finset (ℕ × ℕ) :=
    ((Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊) ×ˢ (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊)).filter (fun pair =>
      (nGcd pair.1 pair.2 : ℝ) ≤ D ∧ (nSmooth pair.1 pair.2 : ℝ) ≤ D)
  let F_pair : ℕ × ℕ → ℂ := fun pair =>
    ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0),
      β pair.1 * starRingEnd ℂ (β pair.2) * wErr1Phase M a h t q₁ q₂ pair.1 pair.2
  have hlhs :
      (∑ n₁ ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
        ∑ n₂ ∈ (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter (fun n₂ : ℕ =>
            (Nat.gcd n₁ n₂ : ℝ) ≤ D ∧
            (BettinChandee.gcdInfty (Nat.gcd n₁ n₂) (n₁ / Nat.gcd n₁ n₂) : ℝ) ≤ D),
          β n₁ * starRingEnd ℂ (β n₂) *
          ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0),
            wErr1Phase M a h t q₁ q₂ n₁ n₂) =
      ∑ pair ∈ S_pair, F_pair pair := by
    dsimp only [S_pair]
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun n₁ _ => ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n₂ _ => ?_
    by_cases hcond : (Nat.gcd n₁ n₂ : ℝ) ≤ D ∧
        (BettinChandee.gcdInfty (Nat.gcd n₁ n₂) (n₁ / Nat.gcd n₁ n₂) : ℝ) ≤ D
    · have hcond' : (nGcd n₁ n₂ : ℝ) ≤ D ∧ (nSmooth n₁ n₂ : ℝ) ≤ D := hcond
      rw [ite_eq_left hcond, ite_eq_left hcond', Finset.mul_sum]
    · have hcond' : ¬ ((nGcd n₁ n₂ : ℝ) ≤ D ∧ (nSmooth n₁ n₂ : ℝ) ≤ D) := hcond
      rw [ite_eq_right hcond, ite_eq_right hcond']
  rw [hlhs]
  let idx : ℕ × ℕ → ℕ × ℕ × ℕ := fun pair =>
    (nGcd pair.1 pair.2, nSmooth pair.1 pair.2,
      nPrime1 pair.1 pair.2 % (nGcd pair.1 pair.2 * nSmooth pair.1 pair.2))
  let D_idx : Finset (ℕ × ℕ × ℕ) :=
    (Finset.Icc 1 ⌊D⌋₊).biUnion fun d =>
      ((Finset.Icc 1 ⌊D⌋₊).filter (fun d₁ => IsSmoothOver d d₁)).biUnion fun d₁ =>
        (Finset.range (d * d₁)).image fun r₃ => (d, d₁, r₃)
  have hmaps : ∀ pair ∈ S_pair, idx pair ∈ D_idx := by
    intro pair hpair
    obtain ⟨hprod, hd_le, hd1_le⟩ := Finset.mem_filter.mp hpair
    obtain ⟨hn1, _⟩ := Finset.mem_product.mp hprod
    have hn1_pos : 1 ≤ pair.1 := dyadic2_pos (by linarith only [hN]) hn1
    have hd_pos : 1 ≤ nGcd pair.1 pair.2 := nGcd_pos hn1_pos
    have hd1_pos : 1 ≤ nSmooth pair.1 pair.2 := nSmooth_pos hn1_pos
    have hd_fl : nGcd pair.1 pair.2 ≤ ⌊D⌋₊ := (Nat.le_floor_iff (by linarith only [hD])).mpr hd_le
    have hd1_fl : nSmooth pair.1 pair.2 ≤ ⌊D⌋₊ := (Nat.le_floor_iff (by linarith only [hD])).mpr hd1_le
    have hsm : IsSmoothOver (nGcd pair.1 pair.2) (nSmooth pair.1 pair.2) :=
      fun p hp hpd => nSmooth_prime_dvd hn1_pos hp hpd
    refine Finset.mem_biUnion.mpr ⟨nGcd pair.1 pair.2, Finset.mem_Icc.mpr ⟨hd_pos, hd_fl⟩, ?_⟩
    refine Finset.mem_biUnion.mpr ⟨nSmooth pair.1 pair.2,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd1_pos, hd1_fl⟩, hsm⟩, ?_⟩
    refine Finset.mem_image.mpr ⟨nPrime1 pair.1 pair.2 % (nGcd pair.1 pair.2 * nSmooth pair.1 pair.2),
      Finset.mem_range.mpr (Nat.mod_lt _ (Nat.mul_pos hd_pos hd1_pos)), rfl⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hbiu :
      ∑ key ∈ D_idx, ∑ pair ∈ S_pair.filter (fun pair => idx pair = key), F_pair pair =
      ∑ d ∈ Finset.Icc 1 ⌊D⌋₊,
        ∑ d₁ ∈ (Finset.Icc 1 ⌊D⌋₊).filter (fun d₁ => IsSmoothOver d d₁),
          ∑ r₃ ∈ Finset.range (d * d₁),
            ∑ pair ∈ S_pair.filter (fun pair => idx pair = (d, d₁, r₃)), F_pair pair := by
    dsimp only [D_idx]
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun d₁ _ => ?_
        rw [Finset.sum_image]
        intro a _ b _ h; simpa using h
      · intro d₁ _ d₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        obtain ⟨r1, _, rfl⟩ := Finset.mem_image.mp hx1
        obtain ⟨r2, _, heq⟩ := Finset.mem_image.mp hx2
        have hsub : d₂ = d₁ := by simpa using congrArg (fun z : ℕ × ℕ × ℕ => z.2.1) heq
        exact hne hsub.symm
    · intro d₁ _ d₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨_, _, h1⟩ := Finset.mem_biUnion.mp hx1
      obtain ⟨_, _, h2⟩ := Finset.mem_biUnion.mp hx2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h2
      have hsub : d₂ = d₁ := by simpa using congrArg Prod.fst heq
      exact hne hsub.symm
  rw [hbiu]
  refine Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun d₁ hd₁ =>
    Finset.sum_congr rfl fun r₃ _ => ?_
  have hd_lo : 1 ≤ d := (Finset.mem_Icc.mp hd).1
  have hd_hi : d ≤ ⌊D⌋₊ := (Finset.mem_Icc.mp hd).2
  have hd1_lo : 1 ≤ d₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd₁).1).1
  have hd1_hi : d₁ ≤ ⌊D⌋₊ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd₁).1).2
  have hsm : IsSmoothOver d d₁ := (Finset.mem_filter.mp hd₁).2
  let V_nu : Finset (ℕ × ℕ) :=
    ((Finset.Icc 1 ⌊2 * N⌋₊) ×ˢ (Finset.Icc 1 ⌊2 * N⌋₊)).filter (fun nu =>
      d * d₁ * nu.1 ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊ ∧
      d * nu.2 ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊ ∧
      Nat.Coprime nu.1 (d * d₁) ∧
      Nat.Coprime (d₁ * nu.1) nu.2 ∧
      nu.1 % (d * d₁) = r₃)
  have hbij :
      ∑ pair ∈ S_pair.filter (fun pair => idx pair = (d, d₁, r₃)), F_pair pair =
      ∑ nu ∈ V_nu, F_pair (d * d₁ * nu.1, d * nu.2) := by
    refine (Finset.sum_bij (fun (nu : ℕ × ℕ) _ => (d * d₁ * nu.1, d * nu.2)) ?_ ?_ ?_ ?_).symm
    · intro nu hnu
      obtain ⟨hprod, hn1, hn2, hcop1, hcop2, hmod⟩ := Finset.mem_filter.mp hnu
      obtain ⟨hnu1, hnu2⟩ := Finset.mem_product.mp hprod
      have huniq := decomp_unique (n₁ := d * d₁ * nu.1) (n₂ := d * nu.2) rfl rfl
        hd_lo hd1_lo (Finset.mem_Icc.mp hnu1).1 (Finset.mem_Icc.mp hnu2).1 hsm
        (hcop1.coprime_dvd_right (dvd_mul_right d d₁)) hcop2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hn1, hn2⟩, ?_, ?_⟩, ?_⟩
      · rw [huniq.1]; exact (Nat.le_floor_iff (by linarith only [hD])).mp hd_hi
      · rw [huniq.2.1]; exact (Nat.le_floor_iff (by linarith only [hD])).mp hd1_hi
      · dsimp only [idx]; rw [huniq.1, huniq.2.1, huniq.2.2.1, hmod]
    · intro nu1 _ nu2 _ heq
      have h1 : d * d₁ * nu1.1 = d * d₁ * nu2.1 := congrArg Prod.fst heq
      have h2 : d * nu1.2 = d * nu2.2 := congrArg Prod.snd heq
      exact Prod.ext (Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hd_lo hd1_lo) h1)
        (Nat.eq_of_mul_eq_mul_left hd_lo h2)
    · intro pair hpair
      obtain ⟨hS, hidx⟩ := Finset.mem_filter.mp hpair
      obtain ⟨hprod, _, _⟩ := Finset.mem_filter.mp hS
      obtain ⟨hn1, hn2⟩ := Finset.mem_product.mp hprod
      have hn1_pos : 1 ≤ pair.1 := dyadic2_pos (by linarith only [hN]) hn1
      have hn2_pos : 1 ≤ pair.2 := dyadic2_pos (by linarith only [hN]) hn2
      have hgd : nGcd pair.1 pair.2 = d := congrArg Prod.fst hidx
      have hsm_eq : nSmooth pair.1 pair.2 = d₁ := congrArg (fun z => z.2.1) hidx
      have hmod_eq : nPrime1 pair.1 pair.2 % (d * d₁) = r₃ := by
        have h := congrArg (fun z => z.2.2) hidx
        dsimp only [idx] at h
        rwa [hgd, hsm_eq] at h
      have hn1_eq : pair.1 = d * d₁ * nPrime1 pair.1 pair.2 := by
        have h := n1_eq_decomp (n₂ := pair.2) hn1_pos
        rwa [hgd, hsm_eq] at h
      have hn2_eq : pair.2 = d * nRed2 pair.1 pair.2 := by
        have h := n2_eq_decomp (n₁ := pair.1) (n₂ := pair.2)
        rwa [hgd] at h
      have hnu1_pos : 1 ≤ nPrime1 pair.1 pair.2 := nPrime1_pos hn1_pos
      have hnu2_pos : 1 ≤ nRed2 pair.1 pair.2 := nRed2_pos hn2_pos
      have hnu1_hi : nPrime1 pair.1 pair.2 ≤ ⌊2 * N⌋₊ := by
        have h1 := (Finset.mem_Ioc.mp hn1).2
        have h2 : nPrime1 pair.1 pair.2 ≤ d * d₁ * nPrime1 pair.1 pair.2 :=
          Nat.le_mul_of_pos_left _ (Nat.mul_pos hd_lo hd1_lo)
        omega
      have hnu2_hi : nRed2 pair.1 pair.2 ≤ ⌊2 * N⌋₊ := by
        have h1 := (Finset.mem_Ioc.mp hn2).2
        have h2 : nRed2 pair.1 pair.2 ≤ d * nRed2 pair.1 pair.2 := Nat.le_mul_of_pos_left _ hd_lo
        omega
      have hcop1 : Nat.Coprime (nPrime1 pair.1 pair.2) (d * d₁) := by
        rw [← hgd, ← hsm_eq]
        exact (nPrime1_coprime_nGcd hn1_pos).mul_right (nPrime1_coprime_nSmooth hn1_pos)
      have hcop2 : Nat.Coprime (d₁ * nPrime1 pair.1 pair.2) (nRed2 pair.1 pair.2) := by
        rw [← hsm_eq]
        exact nSmooth_mul_nPrime1_coprime_nRed2 hn1_pos
      refine ⟨(nPrime1 pair.1 pair.2, nRed2 pair.1 pair.2), ?_, Prod.ext hn1_eq.symm hn2_eq.symm⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨hnu1_pos, hnu1_hi⟩, Finset.mem_Icc.mpr ⟨hnu2_pos, hnu2_hi⟩⟩,
        hn1_eq ▸ hn1, hn2_eq ▸ hn2, hcop1, hcop2, hmod_eq⟩
    · intro _ _; rfl
  rw [hbij]
  have hprod_eq : validTriples N H d d₁ r₃ =
      ((Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h => h ≠ 0)) ×ˢ V_nu := by
    ext p
    simp only [validTriples, V_nu, Finset.mem_filter, Finset.mem_product]
    tauto
  unfold innerSum
  rw [hprod_eq, Finset.sum_product]
  dsimp only [F_pair]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h hh => Finset.sum_congr rfl fun nu hnu => ?_
  have hp_mem : (h, nu) ∈ validTriples N H d d₁ r₃ := by
    rw [hprod_eq]; exact Finset.mem_product.mpr ⟨hh, hnu⟩
  have hnu1_I := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hnu).1).1)
  have hcop_q1 : Nat.Coprime q₁ nu.1 :=
    (coprime_of_le_two_N_primeSet hN hH hHQ hq₁ hnu1_I.1 hnu1_I.2).2
  rw [ite_eq_left hcop_q1]
  have hph := wErr1Phase_eq_factored (M := M) (t := t) hN hH hHQ hd_lo hd1_lo hsm hq₁ hq₂ hq12 rfl hp_mem
  dsimp only at hph
  dsimp only [tripleWeight]
  rw [hph]
  ring

lemma wErr1Core_eq_sum_innerSum {M N Q D : ℝ} {H : ℕ} {a : ℤ} {t : ℝ} {c β : ℕ → ℂ}
    (hN : 2 ≤ N) (hD : 1 ≤ D) (hH : 1 ≤ H) (hHQ : 16 * (H : ℝ) * (2 * N) ^ 3 < Q) :
    wErr1Core M N Q D H a t c β =
      ∑ q₂ ∈ primeSet Q a, (starRingEnd ℂ (c q₂) / (q₂ : ℂ)) *
        ∑ d ∈ Finset.Icc 1 ⌊D⌋₊,
          ∑ d₁ ∈ (Finset.Icc 1 ⌊D⌋₊).filter (fun d₁ => IsSmoothOver d d₁),
            ∑ r₃ ∈ Finset.range (d * d₁),
              ∑ r₁ ∈ Finset.range (d * d₁),
                ∑ q₁ ∈ (primeSet Q a).filter (fun q₁ => q₁ ≠ q₂ ∧ q₁ % (d * d₁) = r₁),
                  (c q₁ / (q₁ : ℂ)) * innerSum M a t β N H d d₁ r₁ r₃ q₂ q₁ := by
  unfold wErr1Core
  have hswap_q :
      (∑ q₁ ∈ primeSet Q a, ∑ q₂ ∈ (primeSet Q a).filter (fun q₂ => q₁ ≠ q₂),
        (c q₁ * starRingEnd ℂ (c q₂)) / (((q₁ * q₂ : ℕ) : ℝ) : ℂ) *
        (∑ n₁ ∈ (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter (fun n₁ => Nat.Coprime n₁ q₁ ∧ Nat.Coprime n₁ q₂),
          ∑ n₂ ∈ (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter (fun n₂ =>
              Nat.Coprime n₂ q₁ ∧ Nat.Coprime n₂ q₂ ∧
              (Nat.gcd n₁ n₂ : ℝ) ≤ D ∧
              (BettinChandee.gcdInfty (Nat.gcd n₁ n₂) (n₁ / Nat.gcd n₁ n₂) : ℝ) ≤ D),
            β n₁ * starRingEnd ℂ (β n₂) *
            ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h => h ≠ 0),
              wErr1Phase M a h t q₁ q₂ n₁ n₂)) =
      ∑ q₂ ∈ primeSet Q a, (starRingEnd ℂ (c q₂) / (q₂ : ℂ)) *
        ∑ q₁ ∈ (primeSet Q a).filter (fun q₁ => q₁ ≠ q₂), (c q₁ / (q₁ : ℂ)) *
          (∑ d ∈ Finset.Icc 1 ⌊D⌋₊,
            ∑ d₁ ∈ (Finset.Icc 1 ⌊D⌋₊).filter (fun d₁ => IsSmoothOver d d₁),
              ∑ r₃ ∈ Finset.range (d * d₁),
                innerSum M a t β N H d d₁ (q₁ % (d * d₁)) r₃ q₂ q₁) := by
    have h1 : ∀ q₁ ∈ primeSet Q a,
        ∑ q₂ ∈ (primeSet Q a).filter (fun q₂ => q₁ ≠ q₂),
          (c q₁ * starRingEnd ℂ (c q₂)) / (((q₁ * q₂ : ℕ) : ℝ) : ℂ) *
          (∑ n₁ ∈ (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter (fun n₁ => Nat.Coprime n₁ q₁ ∧ Nat.Coprime n₁ q₂),
            ∑ n₂ ∈ (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter (fun n₂ =>
                Nat.Coprime n₂ q₁ ∧ Nat.Coprime n₂ q₂ ∧
                (Nat.gcd n₁ n₂ : ℝ) ≤ D ∧
                (BettinChandee.gcdInfty (Nat.gcd n₁ n₂) (n₁ / Nat.gcd n₁ n₂) : ℝ) ≤ D),
              β n₁ * starRingEnd ℂ (β n₂) *
              ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h => h ≠ 0),
                wErr1Phase M a h t q₁ q₂ n₁ n₂) =
        ∑ q₂ ∈ primeSet Q a, if q₁ ≠ q₂ then
          (starRingEnd ℂ (c q₂) / (q₂ : ℂ)) * ((c q₁ / (q₁ : ℂ)) *
            ∑ d ∈ Finset.Icc 1 ⌊D⌋₊,
              ∑ d₁ ∈ (Finset.Icc 1 ⌊D⌋₊).filter (fun d₁ => IsSmoothOver d d₁),
                ∑ r₃ ∈ Finset.range (d * d₁),
                  innerSum M a t β N H d d₁ (q₁ % (d * d₁)) r₃ q₂ q₁)
        else 0 := by
      intro q₁ hq₁
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun q₂ hq₂ => ?_
      split_ifs with hne
      · rw [inner_n1_n2_sum_eq hN hD hH hHQ hq₁ hq₂ hne]
        have hcast : (((q₁ * q₂ : ℕ) : ℝ) : ℂ) = (q₁ : ℂ) * (q₂ : ℂ) := by push_cast; ring
        rw [hcast]
        ring
      · rfl
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun q₂ _ => ?_
    rw [Finset.mul_sum, Finset.sum_filter]
  rw [hswap_q]
  refine Finset.sum_congr rfl fun q₂ _ => ?_
  apply congrArg ((starRingEnd ℂ (c q₂) / (q₂ : ℂ)) * ·)
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d₁ hd₁ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r₃ _ => ?_
  have hd_pos : 1 ≤ d := (Finset.mem_Icc.mp hd).1
  have hd1_pos : 1 ≤ d₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd₁).1).1
  have hmaps : ∀ q₁ ∈ (primeSet Q a).filter (fun q₁ => q₁ ≠ q₂),
      q₁ % (d * d₁) ∈ Finset.range (d * d₁) :=
    fun q₁ _ => Finset.mem_range.mpr (Nat.mod_lt q₁ (Nat.mul_pos hd_pos hd1_pos))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun r₁ _ => ?_
  have hfilt : ((primeSet Q a).filter (fun q₁ => q₁ ≠ q₂)).filter (fun q₁ => q₁ % (d * d₁) = r₁) =
      (primeSet Q a).filter (fun q₁ => q₁ ≠ q₂ ∧ q₁ % (d * d₁) = r₁) := by
    ext q₁; simp only [Finset.mem_filter]; tauto
  rw [hfilt]
  refine Finset.sum_congr rfl fun q₁ hq₁ => ?_
  rw [(Finset.mem_filter.mp hq₁).2.2]

end CoreDecomposition

section DiagonalCounting

noncomputable def combAlpha (a : ℤ) (d d₁ q₂ : ℕ) (p₁ p₂ : ℤ × ℕ × ℕ) : ℤ :=
  tripleCoeff a d d₁ q₂ p₁ * ((Nat.lcm p₁.2.1 p₂.2.1 / p₁.2.1 : ℕ) : ℤ) -
  tripleCoeff a d d₁ q₂ p₂ * ((Nat.lcm p₁.2.1 p₂.2.1 / p₂.2.1 : ℕ) : ℤ)

lemma diag_eq_of_dvd_combAlpha {N Q : ℝ} {H d d₁ r₃ q₂ : ℕ} {a : ℤ}
    {p₁ p₂ : ℤ × ℕ × ℕ}
    (hN : 2 ≤ N) (hH : 1 ≤ H) (hHQ : 16 * (H : ℝ) * (2 * N) ^ 3 < Q)
    (hd : 1 ≤ d) (hd₁ : 1 ≤ d₁) (hq₂ : q₂ ∈ primeSet Q a)
    (hp₁ : p₁ ∈ validTriples N H d d₁ r₃) (hp₂ : p₂ ∈ validTriples N H d d₁ r₃)
    (hdvd : (q₂ : ℤ) ∣ combAlpha a d d₁ q₂ p₁ p₂) :
    p₁.1 * (((d₁ * p₁.2.1 : ℕ) : ℤ) - (p₁.2.2 : ℤ)) * (p₂.2.1 : ℤ) * (p₂.2.2 : ℤ) =
      p₂.1 * (((d₁ * p₂.2.1 : ℕ) : ℤ) - (p₂.2.2 : ℤ)) * (p₁.2.1 : ℤ) * (p₁.2.2 : ℤ) := by
  obtain ⟨hh1, hnu1_lo, hnu1_hi, hnu2_lo, hnu2_hi, hn1, hn2, hcop1a, hcop1b, _⟩ :=
    validTriples_mem_props hp₁
  obtain ⟨hh2, hnu1'_lo, hnu1'_hi, hnu2'_lo, hnu2'_hi, _, _, hcop2a, hcop2b, _⟩ :=
    validTriples_mem_props hp₂
  have hq2_p := (Finset.mem_filter.mp hq₂).2.1
  have hq2_cop_a := (Finset.mem_filter.mp hq₂).2.2
  have hq2_pos : 1 ≤ q₂ := hq2_p.one_le
  have hd_le : d ≤ ⌊2 * N⌋₊ := by
    have h1 := (Finset.mem_Ioc.mp hn2).2
    have h2 : d ≤ d * p₁.2.2 := Nat.le_mul_of_pos_right d (by omega)
    omega
  have hd1_le : d₁ ≤ ⌊2 * N⌋₊ := by
    have h1 := (Finset.mem_Ioc.mp hn1).2
    have h2 : d₁ ≤ d * d₁ * p₁.2.1 := by
      have ha : d₁ ≤ d * d₁ := Nat.le_mul_of_pos_left d₁ (by omega)
      have hb : d * d₁ ≤ d * d₁ * p₁.2.1 := Nat.le_mul_of_pos_right _ (by omega)
      omega
    omega
  have hcop_d_q2 : Nat.Coprime d q₂ := (coprime_of_le_two_N_primeSet hN hH hHQ hq₂ hd hd_le).1
  have hcop_d1_q2 : Nat.Coprime d₁ q₂ := (coprime_of_le_two_N_primeSet hN hH hHQ hq₂ hd₁ hd1_le).1
  have hcop_nu2_q2 : Nat.Coprime p₁.2.2 q₂ :=
    (coprime_of_le_two_N_primeSet hN hH hHQ hq₂ hnu2_lo hnu2_hi).1
  have hcop_nu2'_q2 : Nat.Coprime p₂.2.2 q₂ :=
    (coprime_of_le_two_N_primeSet hN hH hHQ hq₂ hnu2'_lo hnu2'_hi).1
  have hcop_nu1_q2 : Nat.Coprime q₂ p₁.2.1 :=
    (coprime_of_le_two_N_primeSet hN hH hHQ hq₂ hnu1_lo hnu1_hi).2
  have hcop_nu1'_q2 : Nat.Coprime q₂ p₂.2.1 :=
    (coprime_of_le_two_N_primeSet hN hH hHQ hq₂ hnu1'_lo hnu1'_hi).2
  have hcop_u1 : Nat.Coprime (d * d₁ * p₁.2.2) (p₁.2.1 * q₂) :=
    Nat.Coprime.mul_right (hcop1a.symm.mul_left (hcop1b.coprime_dvd_left (dvd_mul_left p₁.2.1 d₁)).symm)
      ((hcop_d_q2.mul_left hcop_d1_q2).mul_left hcop_nu2_q2)
  have hcop_u2 : Nat.Coprime (d * d₁ * p₂.2.2) (p₂.2.1 * q₂) :=
    Nat.Coprime.mul_right (hcop2a.symm.mul_left (hcop2b.coprime_dvd_left (dvd_mul_left p₂.2.1 d₁)).symm)
      ((hcop_d_q2.mul_left hcop_d1_q2).mul_left hcop_nu2'_q2)
  have hinv1 : ((d * d₁ * p₁.2.2 : ℕ) : ℤ) *
      (BettinChandee.invVal (d * d₁ * p₁.2.2) (p₁.2.1 * q₂) : ℤ) ≡ 1 [ZMOD (q₂ : ℤ)] := by
    have h := (BettinChandee.invVal_mul_modEq (Nat.mul_pos hnu1_lo hq2_pos) hcop_u1).of_dvd
      (dvd_mul_left q₂ p₁.2.1)
    exact_mod_cast h
  have hinv2 : ((d * d₁ * p₂.2.2 : ℕ) : ℤ) *
      (BettinChandee.invVal (d * d₁ * p₂.2.2) (p₂.2.1 * q₂) : ℤ) ≡ 1 [ZMOD (q₂ : ℤ)] := by
    have h := (BettinChandee.invVal_mul_modEq (Nat.mul_pos hnu1'_lo hq2_pos) hcop_u2).of_dvd
      (dvd_mul_left q₂ p₂.2.1)
    exact_mod_cast h
  let L_int : ℤ := p₁.1 * (((d₁ * p₁.2.1 : ℕ) : ℤ) - (p₁.2.2 : ℤ)) * (p₂.2.1 : ℤ) * (p₂.2.2 : ℤ)
  let R_int : ℤ := p₂.1 * (((d₁ * p₂.2.1 : ℕ) : ℤ) - (p₂.2.2 : ℤ)) * (p₁.2.1 : ℤ) * (p₁.2.2 : ℤ)
  set m₁ : ℕ := Nat.lcm p₁.2.1 p₂.2.1 / p₁.2.1
  set m₂ : ℕ := Nat.lcm p₁.2.1 p₂.2.1 / p₂.2.1
  have hm1_eq : m₁ * p₁.2.1 = Nat.lcm p₁.2.1 p₂.2.1 :=
    Nat.div_mul_cancel (Nat.dvd_lcm_left p₁.2.1 p₂.2.1)
  have hm2_eq : m₂ * p₂.2.1 = Nat.lcm p₁.2.1 p₂.2.1 :=
    Nat.div_mul_cancel (Nat.dvd_lcm_right p₁.2.1 p₂.2.1)
  have hcomb_mod :
      tripleCoeff a d d₁ q₂ p₁ * (m₁ : ℤ) ≡
      tripleCoeff a d d₁ q₂ p₂ * (m₂ : ℤ) [ZMOD (q₂ : ℤ)] :=
    (Int.modEq_iff_dvd.mpr hdvd).symm
  have hmul_mod := Int.ModEq.mul_right ((d * d₁ * p₁.2.2 * p₂.2.2 * p₁.2.1 * p₂.2.1 : ℕ) : ℤ) hcomb_mod
  have hlhs_eq :
      tripleCoeff a d d₁ q₂ p₁ * (m₁ : ℤ) *
        ((d * d₁ * p₁.2.2 * p₂.2.2 * p₁.2.1 * p₂.2.1 : ℕ) : ℤ) =
      (a * (Nat.lcm p₁.2.1 p₂.2.1 : ℤ) * L_int) *
        (((d * d₁ * p₁.2.2 : ℕ) : ℤ) *
          (BettinChandee.invVal (d * d₁ * p₁.2.2) (p₁.2.1 * q₂) : ℤ)) := by
    have hm1Z : (m₁ : ℤ) * (p₁.2.1 : ℤ) = (Nat.lcm p₁.2.1 p₂.2.1 : ℤ) := by exact_mod_cast hm1_eq
    unfold tripleCoeff
    dsimp only [L_int]
    rw [← hm1Z]
    push_cast
    ring
  have hrhs_eq :
      tripleCoeff a d d₁ q₂ p₂ * (m₂ : ℤ) *
        ((d * d₁ * p₁.2.2 * p₂.2.2 * p₁.2.1 * p₂.2.1 : ℕ) : ℤ) =
      (a * (Nat.lcm p₁.2.1 p₂.2.1 : ℤ) * R_int) *
        (((d * d₁ * p₂.2.2 : ℕ) : ℤ) *
          (BettinChandee.invVal (d * d₁ * p₂.2.2) (p₂.2.1 * q₂) : ℤ)) := by
    have hm2Z : (m₂ : ℤ) * (p₂.2.1 : ℤ) = (Nat.lcm p₁.2.1 p₂.2.1 : ℤ) := by exact_mod_cast hm2_eq
    unfold tripleCoeff
    dsimp only [R_int]
    rw [← hm2Z]
    push_cast
    ring
  have h1mod : a * (Nat.lcm p₁.2.1 p₂.2.1 : ℤ) * L_int ≡
      a * (Nat.lcm p₁.2.1 p₂.2.1 : ℤ) * R_int [ZMOD (q₂ : ℤ)] := by
    have ha := Int.ModEq.mul_left (a * (Nat.lcm p₁.2.1 p₂.2.1 : ℤ) * L_int) hinv1
    have hb := Int.ModEq.mul_left (a * (Nat.lcm p₁.2.1 p₂.2.1 : ℤ) * R_int) hinv2
    rw [mul_one] at ha hb
    rw [hlhs_eq, hrhs_eq] at hmul_mod
    exact (ha.symm.trans hmul_mod).trans hb
  have hdvd_prod : (q₂ : ℤ) ∣ (a * (Nat.lcm p₁.2.1 p₂.2.1 : ℤ)) * (R_int - L_int) := by
    have h := Int.modEq_iff_dvd.mp h1mod
    have : a * (Nat.lcm p₁.2.1 p₂.2.1 : ℤ) * R_int - a * (Nat.lcm p₁.2.1 p₂.2.1 : ℤ) * L_int =
        (a * (Nat.lcm p₁.2.1 p₂.2.1 : ℤ)) * (R_int - L_int) := by ring
    rwa [this] at h
  have hdvd_nat : q₂ ∣ (a.natAbs * Nat.lcm p₁.2.1 p₂.2.1) * (R_int - L_int).natAbs := by
    have h := Int.natCast_dvd.mp hdvd_prod
    rwa [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast] at h
  have hcop_lcm : Nat.Coprime q₂ (Nat.lcm p₁.2.1 p₂.2.1) :=
    (hcop_nu1_q2.mul_right hcop_nu1'_q2).coprime_dvd_right
      (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
  have hdvd_diff : q₂ ∣ (R_int - L_int).natAbs :=
    (hq2_cop_a.mul_right hcop_lcm).dvd_of_dvd_mul_left hdvd_nat
  have hbd_side : ∀ (p q : ℤ × ℕ × ℕ),
      p ∈ validTriples N H d d₁ r₃ → q ∈ validTriples N H d d₁ r₃ →
      ((p.1 * (((d₁ * p.2.1 : ℕ) : ℤ) - (p.2.2 : ℤ)) * (q.2.1 : ℤ) * (q.2.2 : ℤ)).natAbs : ℝ) ≤
        (H : ℝ) * (2 * N) ^ 3 := by
    intro p q hp hq
    obtain ⟨hhp, _, _, _, hnu2p_hi, hn1p, _, _, _, _⟩ := validTriples_mem_props hp
    obtain ⟨_, _, hnu1q_hi, _, hnu2q_hi, _, _, _, _, _⟩ := validTriples_mem_props hq
    have hhp_le : p.1.natAbs ≤ H := by
      have := Finset.mem_Icc.mp (Finset.mem_filter.mp hhp).1
      omega
    have hd1nu1_le : d₁ * p.2.1 ≤ ⌊2 * N⌋₊ := by
      have h1 := (Finset.mem_Ioc.mp hn1p).2
      have h2 : d₁ * p.2.1 ≤ d * (d₁ * p.2.1) := Nat.le_mul_of_pos_left _ hd
      linarith only [h1, h2, show d * (d₁ * p.2.1) = d * d₁ * p.2.1 by ring]
    have hdiff_le : (((d₁ * p.2.1 : ℕ) : ℤ) - (p.2.2 : ℤ)).natAbs ≤ ⌊2 * N⌋₊ := by omega
    have hfl_le : (⌊2 * N⌋₊ : ℝ) ≤ 2 * N := Nat.floor_le (by linarith only [hN])
    have hnat_le :
        (p.1 * (((d₁ * p.2.1 : ℕ) : ℤ) - (p.2.2 : ℤ)) * (q.2.1 : ℤ) * (q.2.2 : ℤ)).natAbs ≤
          H * ⌊2 * N⌋₊ * ⌊2 * N⌋₊ * ⌊2 * N⌋₊ := by
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hhp_le hdiff_le) hnu1q_hi) hnu2q_hi
    have hR1 :
        ((p.1 * (((d₁ * p.2.1 : ℕ) : ℤ) - (p.2.2 : ℤ)) * (q.2.1 : ℤ) * (q.2.2 : ℤ)).natAbs : ℝ) ≤
          (H : ℝ) * (⌊2 * N⌋₊ : ℝ) ^ 3 := by
      have : ((H * ⌊2 * N⌋₊ * ⌊2 * N⌋₊ * ⌊2 * N⌋₊ : ℕ) : ℝ) = (H : ℝ) * (⌊2 * N⌋₊ : ℝ) ^ 3 := by
        push_cast; ring
      rw [← this]
      exact_mod_cast hnat_le
    have hpow : (⌊2 * N⌋₊ : ℝ) ^ 3 ≤ (2 * N) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hfl_le 3
    exact hR1.trans (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg H))
  have hL_bd := hbd_side p₁ p₂ hp₁ hp₂
  have hR_bd := hbd_side p₂ p₁ hp₂ hp₁
  have hdiff_tri : (R_int - L_int).natAbs ≤ R_int.natAbs + L_int.natAbs :=
    Int.natAbs_sub_le R_int L_int
  have hdiff_R : ((R_int - L_int).natAbs : ℝ) ≤ 2 * (H : ℝ) * (2 * N) ^ 3 := by
    have h1 : ((R_int - L_int).natAbs : ℝ) ≤ (R_int.natAbs : ℝ) + (L_int.natAbs : ℝ) := by
      exact_mod_cast hdiff_tri
    linarith only [h1, hL_bd, hR_bd]
  have hq2_gt := (primeSet_gt_two_N hN hH hHQ hq₂).2
  have hlt_q2 : (R_int - L_int).natAbs < q₂ := by
    have h1 : ((R_int - L_int).natAbs : ℝ) < (q₂ : ℝ) := by
      have hnn : 0 ≤ (H : ℝ) * (2 * N) ^ 3 := by positivity
      linarith only [hdiff_R, hq2_gt, hnn]
    exact_mod_cast h1
  have hzero : (R_int - L_int).natAbs = 0 := by
    by_contra hne
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd_diff
    omega
  have heq : R_int - L_int = 0 := Int.natAbs_eq_zero.mp hzero
  exact (sub_eq_zero.mp heq).symm

private lemma coprime_prod_diff_of_coprime {d₁ ν₁' ν₂ : ℕ} (hcop : Nat.Coprime (d₁ * ν₁') ν₂) :
    Nat.Coprime (ν₁' * ν₂) (((d₁ * ν₁' : ℕ) : ℤ) - (ν₂ : ℤ)).natAbs := by
  have hcop1 : Nat.Coprime ν₁' (((d₁ * ν₁' : ℕ) : ℤ) - (ν₂ : ℤ)).natAbs := by
    refine Nat.coprime_of_dvd fun p hp hp1 hp2 => ?_
    have hp1Z : (p : ℤ) ∣ (ν₁' : ℤ) := Int.natCast_dvd_natCast.mpr hp1
    have hp2Z : (p : ℤ) ∣ ((d₁ * ν₁' : ℕ) : ℤ) - (ν₂ : ℤ) := Int.natCast_dvd.mpr hp2
    have hpd1 : (p : ℤ) ∣ ((d₁ * ν₁' : ℕ) : ℤ) := by
      rw [Nat.cast_mul]; exact dvd_mul_of_dvd_right hp1Z _
    have hpnu2 : (p : ℤ) ∣ (ν₂ : ℤ) := by
      have : (ν₂ : ℤ) = ((d₁ * ν₁' : ℕ) : ℤ) - (((d₁ * ν₁' : ℕ) : ℤ) - (ν₂ : ℤ)) := by ring
      rw [this]; exact dvd_sub hpd1 hp2Z
    have hcop_12 : Nat.Coprime ν₁' ν₂ := hcop.coprime_dvd_left (dvd_mul_left ν₁' d₁)
    exact hp.not_dvd_one (hcop_12 ▸ Nat.dvd_gcd hp1 (Int.natCast_dvd_natCast.mp hpnu2))
  have hcop2 : Nat.Coprime ν₂ (((d₁ * ν₁' : ℕ) : ℤ) - (ν₂ : ℤ)).natAbs := by
    refine Nat.coprime_of_dvd fun p hp hp1 hp2 => ?_
    have hp1Z : (p : ℤ) ∣ (ν₂ : ℤ) := Int.natCast_dvd_natCast.mpr hp1
    have hp2Z : (p : ℤ) ∣ ((d₁ * ν₁' : ℕ) : ℤ) - (ν₂ : ℤ) := Int.natCast_dvd.mpr hp2
    have hpd1 : (p : ℤ) ∣ ((d₁ * ν₁' : ℕ) : ℤ) := by
      have : ((d₁ * ν₁' : ℕ) : ℤ) = (((d₁ * ν₁' : ℕ) : ℤ) - (ν₂ : ℤ)) + (ν₂ : ℤ) := by ring
      rw [this]; exact dvd_add hp2Z hp1Z
    exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd (Int.natCast_dvd_natCast.mp hpd1) hp1)
  exact hcop1.mul_left hcop2

lemma diag_card_bound {N x D C_div ε : ℝ} {H d d₁ r₃ : ℕ}
    (hN : 2 ≤ N) (hDN : D < N) (hH : 1 ≤ H) (h16N2 : 16 * N ^ 2 ≤ x)
    (hd : 1 ≤ d) (hdD : d ≤ ⌊D⌋₊) (hd₁ : 1 ≤ d₁) (hsm : IsSmoothOver d d₁)
    (hC_div : 0 < C_div) (hε : 0 < ε)
    (hdiv : ∀ n : ℕ, 1 ≤ n → tau n ≤ C_div * (n : ℝ) ^ ε) :
    ((((validTriples N H d d₁ r₃ ×ˢ validTriples N H d d₁ r₃).filter (fun pair =>
        pair.1.1 * (((d₁ * pair.1.2.1 : ℕ) : ℤ) - (pair.1.2.2 : ℤ)) *
          (pair.2.2.1 : ℤ) * (pair.2.2.2 : ℤ) =
        pair.2.1 * (((d₁ * pair.2.2.1 : ℕ) : ℤ) - (pair.2.2.2 : ℤ)) *
          (pair.1.2.1 : ℤ) * (pair.1.2.2 : ℤ))).card : ℝ)) ≤
      32 * C_div ^ 2 * x ^ (2 * ε) * (H : ℝ) * N ^ 2 * (Real.log (H : ℝ) + 1) := by
  let Diag := (validTriples N H d d₁ r₃ ×ˢ validTriples N H d d₁ r₃).filter (fun pair =>
    pair.1.1 * (((d₁ * pair.1.2.1 : ℕ) : ℤ) - (pair.1.2.2 : ℤ)) *
      (pair.2.2.1 : ℤ) * (pair.2.2.2 : ℤ) =
    pair.2.1 * (((d₁ * pair.2.2.1 : ℕ) : ℤ) - (pair.2.2.2 : ℤ)) *
      (pair.1.2.1 : ℤ) * (pair.1.2.2 : ℤ))
  change (Diag.card : ℝ) ≤ _
  let M_prod : ℕ := ⌊2 * N⌋₊ * ⌊2 * N⌋₊
  have hMprod_le : (M_prod : ℝ) ≤ 4 * N ^ 2 := by
    have hfl : (⌊2 * N⌋₊ : ℝ) ≤ 2 * N := Nat.floor_le (by linarith only [hN])
    calc
      (M_prod : ℝ) = (⌊2 * N⌋₊ : ℝ) * (⌊2 * N⌋₊ : ℝ) := by dsimp [M_prod]; push_cast; ring
      _ ≤ (2 * N) * (2 * N) := mul_le_mul hfl hfl (Nat.cast_nonneg _) (by linarith only [hN])
      _ = 4 * N ^ 2 := by ring
  have hx_pos : 0 < x := by nlinarith only [hN, h16N2]
  have hmaps_t : ∀ pair ∈ Diag,
      Nat.gcd (pair.1.2.1 * pair.1.2.2) pair.1.1.natAbs ∈ Finset.Icc 1 H := by
    intro pair hpair
    have hp1 := (Finset.mem_product.mp (Finset.mem_filter.mp hpair).1).1
    obtain ⟨hh1, hnu1_lo, _, hnu2_lo, _, _, _, _, _, _⟩ := validTriples_mem_props hp1
    obtain ⟨hh1I, hh1_ne⟩ := Finset.mem_filter.mp hh1
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hh1I
    have habs_pos : 0 < pair.1.1.natAbs := Int.natAbs_pos.mpr hh1_ne
    have habs_le : pair.1.1.natAbs ≤ H := by omega
    exact Finset.mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_right _ habs_pos,
      (Nat.le_of_dvd habs_pos (Nat.gcd_dvd_right _ _)).trans habs_le⟩
  have hcard_t : Diag.card = ∑ t ∈ Finset.Icc 1 H,
      (Diag.filter (fun pair => Nat.gcd (pair.1.2.1 * pair.1.2.2) pair.1.1.natAbs = t)).card :=
    Finset.card_eq_sum_card_fiberwise hmaps_t
  have hfiber_bound : ∀ t ∈ Finset.Icc 1 H,
      ((Diag.filter (fun pair => Nat.gcd (pair.1.2.1 * pair.1.2.2) pair.1.1.natAbs = t)).card : ℝ) ≤
        32 * C_div ^ 2 * x ^ (2 * ε) * (H : ℝ) * N ^ 2 * (t : ℝ)⁻¹ := by
    intro t ht
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    let Fib := Diag.filter (fun pair => Nat.gcd (pair.1.2.1 * pair.1.2.2) pair.1.1.natAbs = t)
    let H_t := (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h => h ≠ 0 ∧ t ∣ h.natAbs)
    let M_t := (Finset.Icc 1 M_prod).filter (fun m => t ∣ m)
    let T'_t := Finset.Icc 1 (4 * t)
    let proj : (ℤ × ℕ × ℕ) × (ℤ × ℕ × ℕ) → ℤ × ℕ × ℕ := fun pair =>
      (pair.1.1, pair.1.2.1 * pair.1.2.2,
        (pair.2.2.1 * pair.2.2.2) / ((pair.1.2.1 * pair.1.2.2) / t))
    have hvdvd : ∀ pair ∈ Fib,
        ((pair.1.2.1 * pair.1.2.2) / t) ∣ (pair.2.2.1 * pair.2.2.2) ∧
        1 ≤ (pair.2.2.1 * pair.2.2.2) / ((pair.1.2.1 * pair.1.2.2) / t) ∧
        (pair.2.2.1 * pair.2.2.2) / ((pair.1.2.1 * pair.1.2.2) / t) ≤ 4 * t := by
      intro pair hpair
      obtain ⟨hDmem, hteq⟩ := Finset.mem_filter.mp hpair
      obtain ⟨hprod, heq⟩ := Finset.mem_filter.mp hDmem
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hprod
      obtain ⟨hh1, hnu1_lo, _, hnu2_lo, _, hn1, hn2, _, hcop1, _⟩ := validTriples_mem_props hp1
      obtain ⟨_, hnu1'_lo, _, hnu2'_lo, _, hn1', hn2', _, _, _⟩ := validTriples_mem_props hp2
      set X : ℕ := pair.1.2.1 * pair.1.2.2
      set X' : ℕ := pair.2.2.1 * pair.2.2.2
      set A : ℕ := (pair.1.1 * (((d₁ * pair.1.2.1 : ℕ) : ℤ) - (pair.1.2.2 : ℤ))).natAbs
      set A' : ℕ := (pair.2.1 * (((d₁ * pair.2.2.1 : ℕ) : ℤ) - (pair.2.2.2 : ℤ))).natAbs
      have hX_pos : 1 ≤ X := Nat.mul_pos hnu1_lo hnu2_lo
      have hX'_pos : 1 ≤ X' := Nat.mul_pos hnu1'_lo hnu2'_lo
      have hAX : A * X' = A' * X := by
        have h := congrArg Int.natAbs heq
        simp only [Int.natAbs_mul, Int.natAbs_natCast] at h
        dsimp only [A, A', X, X']
        rw [Int.natAbs_mul, Int.natAbs_mul]
        linarith only [h]
      have hcop_diff : Nat.Coprime X (((d₁ * pair.1.2.1 : ℕ) : ℤ) - (pair.1.2.2 : ℤ)).natAbs :=
        coprime_prod_diff_of_coprime hcop1
      have hgcd_XA : Nat.gcd X A = t := by
        dsimp only [A]
        rw [Int.natAbs_mul, Nat.gcd_comm, hcop_diff.symm.gcd_mul_right_cancel pair.1.1.natAbs,
          Nat.gcd_comm]
        exact hteq
      set v : ℕ := X / t
      set u : ℕ := A / t
      have ht_dvd_X : t ∣ X := hgcd_XA ▸ Nat.gcd_dvd_left X A
      have ht_dvd_A : t ∣ A := hgcd_XA ▸ Nat.gcd_dvd_right X A
      have hv_pos : 1 ≤ v := Nat.div_pos (Nat.le_of_dvd hX_pos ht_dvd_X) ht1
      have hcop_vu : Nat.Coprime v u := by
        dsimp only [v, u]
        rw [← hgcd_XA]
        exact Nat.coprime_div_gcd_div_gcd (by rw [hgcd_XA]; omega)
      have huX' : u * X' = A' * v := by
        apply Nat.eq_of_mul_eq_mul_left ht1
        calc
          t * (u * X') = (t * u) * X' := by ring
          _ = A * X' := by rw [Nat.mul_div_cancel' ht_dvd_A]
          _ = A' * X := hAX
          _ = A' * (t * v) := by rw [Nat.mul_div_cancel' ht_dvd_X]
          _ = t * (A' * v) := by ring
      have hv_dvd_X' : v ∣ X' := hcop_vu.dvd_of_dvd_mul_left ⟨A', by linarith only [huX']⟩
      have hX'_lt : X' < 4 * X := by
        have h1_gt : N < ((d * d₁ * pair.1.2.1 : ℕ) : ℝ) := dyadic2_gt (by linarith only [hN]) hn1
        have h2_gt : N < ((d * pair.1.2.2 : ℕ) : ℝ) := dyadic2_gt (by linarith only [hN]) hn2
        have h1'_le : ((d * d₁ * pair.2.2.1 : ℕ) : ℝ) ≤ 2 * N := dyadic2_le (by linarith only [hN]) hn1'
        have h2'_le : ((d * pair.2.2.2 : ℕ) : ℝ) ≤ 2 * N := dyadic2_le (by linarith only [hN]) hn2'
        have hd_posR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
        have hd1_posR : (0 : ℝ) < (d₁ : ℝ) := by exact_mod_cast hd₁
        have hprod_gt : N ^ 2 < (d : ℝ) ^ 2 * (d₁ : ℝ) * (X : ℝ) := by
          have hm : N * N < ((d * d₁ * pair.1.2.1 : ℕ) : ℝ) * ((d * pair.1.2.2 : ℕ) : ℝ) :=
            mul_lt_mul'' h1_gt h2_gt (by linarith only [hN]) (by linarith only [hN])
          have he : ((d * d₁ * pair.1.2.1 : ℕ) : ℝ) * ((d * pair.1.2.2 : ℕ) : ℝ) =
              (d : ℝ) ^ 2 * (d₁ : ℝ) * (X : ℝ) := by dsimp [X]; push_cast; ring
          nlinarith only [hm, he]
        have hprod_le : (d : ℝ) ^ 2 * (d₁ : ℝ) * (X' : ℝ) ≤ 4 * N ^ 2 := by
          have hm : ((d * d₁ * pair.2.2.1 : ℕ) : ℝ) * ((d * pair.2.2.2 : ℕ) : ℝ) ≤
              (2 * N) * (2 * N) := mul_le_mul h1'_le h2'_le (by positivity) (by linarith only [hN])
          have he : ((d * d₁ * pair.2.2.1 : ℕ) : ℝ) * ((d * pair.2.2.2 : ℕ) : ℝ) =
              (d : ℝ) ^ 2 * (d₁ : ℝ) * (X' : ℝ) := by dsimp [X']; push_cast; ring
          nlinarith only [hm, he]
        have hltR : (X' : ℝ) < 4 * (X : ℝ) := by
          nlinarith only [hprod_gt, hprod_le, mul_pos (sq_pos_of_pos hd_posR) hd1_posR]
        exact_mod_cast hltR
      have ht'_pos : 1 ≤ X' / v := Nat.div_pos (Nat.le_of_dvd hX'_pos hv_dvd_X') hv_pos
      have ht'_le : X' / v ≤ 4 * t := by
        have h1 : (X' / v) * v = X' := Nat.div_mul_cancel hv_dvd_X'
        have h2 : t * v = X := Nat.mul_div_cancel' ht_dvd_X
        have h3 : (X' / v) * v < (4 * t) * v := by nlinarith only [h1, h2, hX'_lt]
        have h4 : X' / v < 4 * t := Nat.lt_of_mul_lt_mul_right h3
        omega
      exact ⟨hv_dvd_X', ht'_pos, ht'_le⟩
    have hmaps_p : ∀ pair ∈ Fib, proj pair ∈ H_t ×ˢ (M_t ×ˢ T'_t) := by
      intro pair hpair
      obtain ⟨hDmem, hteq⟩ := Finset.mem_filter.mp hpair
      have hp1 := (Finset.mem_product.mp (Finset.mem_filter.mp hDmem).1).1
      obtain ⟨hh1, hnu1_lo, hnu1_hi, hnu2_lo, hnu2_hi, _, _, _, _, _⟩ := validTriples_mem_props hp1
      obtain ⟨hh1I, hh1_ne⟩ := Finset.mem_filter.mp hh1
      have ht_dvd_h : t ∣ pair.1.1.natAbs := hteq ▸ Nat.gcd_dvd_right _ _
      have ht_dvd_m : t ∣ pair.1.2.1 * pair.1.2.2 := hteq ▸ Nat.gcd_dvd_left _ _
      have hm_le : pair.1.2.1 * pair.1.2.2 ≤ M_prod := Nat.mul_le_mul hnu1_hi hnu2_hi
      obtain ⟨_, ht'_lo, ht'_hi⟩ := hvdvd pair hpair
      refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hh1I, hh1_ne, ht_dvd_h⟩,
        Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hnu1_lo hnu2_lo, hm_le⟩, ht_dvd_m⟩,
          Finset.mem_Icc.mpr ⟨ht'_lo, ht'_hi⟩⟩⟩
    have hcard_p : Fib.card = ∑ y ∈ H_t ×ˢ (M_t ×ˢ T'_t),
        (Fib.filter (fun pair => proj pair = y)).card :=
      Finset.card_eq_sum_card_fiberwise hmaps_p
    have hsub_card : ∀ y ∈ H_t ×ˢ (M_t ×ˢ T'_t),
        ((Fib.filter (fun pair => proj pair = y)).card : ℝ) ≤
          (C_div * x ^ ε) ^ 2 := by
      intro y hy
      obtain ⟨_, hMT⟩ := Finset.mem_product.mp hy
      obtain ⟨hM, hT'⟩ := Finset.mem_product.mp hMT
      obtain ⟨hmI, htdvd⟩ := Finset.mem_filter.mp hM
      obtain ⟨hm1, hm_le⟩ := Finset.mem_Icc.mp hmI
      obtain ⟨ht'1, ht'_le⟩ := Finset.mem_Icc.mp hT'
      set m' : ℕ := y.2.2 * (y.2.1 / t)
      have hv_pos : 1 ≤ y.2.1 / t := Nat.div_pos (Nat.le_of_dvd hm1 htdvd) ht1
      have hm'_pos : 1 ≤ m' := Nat.mul_pos ht'1 hv_pos
      have hinj_card : (Fib.filter (fun pair => proj pair = y)).card ≤
          (y.2.1.divisors ×ˢ m'.divisors).card := by
        refine Finset.card_le_card_of_injOn (fun pair => (pair.1.2.1, pair.2.2.1)) ?_ ?_
        · intro pair hpair
          obtain ⟨hF, hpy⟩ := Finset.mem_filter.mp hpair
          have hm_eq : pair.1.2.1 * pair.1.2.2 = y.2.1 := congrArg (fun z => z.2.1) hpy
          have ht'_eq : (pair.2.2.1 * pair.2.2.2) / (y.2.1 / t) = y.2.2 := by
            have h := congrArg (fun z => z.2.2) hpy
            dsimp only [proj] at h
            rwa [hm_eq] at h
          have hv_dvd := (hvdvd pair hF).1
          rw [hm_eq] at hv_dvd
          have hm'_eq : pair.2.2.1 * pair.2.2.2 = m' := by
            dsimp only [m']
            rw [← ht'_eq, Nat.div_mul_cancel hv_dvd]
          exact Finset.mem_product.mpr
            ⟨Nat.mem_divisors.mpr ⟨⟨pair.1.2.2, hm_eq.symm⟩, by omega⟩,
             Nat.mem_divisors.mpr ⟨⟨pair.2.2.2, hm'_eq.symm⟩, by omega⟩⟩
        · intro p hp q hq hmap
          dsimp only at hmap
          obtain ⟨hFp, hpy⟩ := Finset.mem_filter.mp hp
          obtain ⟨hFq, hqy⟩ := Finset.mem_filter.mp hq
          have hp_eq := (Finset.mem_filter.mp (Finset.mem_filter.mp hFp).1).2
          have hq_eq := (Finset.mem_filter.mp (Finset.mem_filter.mp hFq).1).2
          have hp1_mem := (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hFp).1).1).1
          have hp2_mem := (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hFp).1).1).2
          have hh_eq : p.1.1 = q.1.1 := (congrArg Prod.fst hpy).trans (congrArg Prod.fst hqy).symm
          have hm_p : p.1.2.1 * p.1.2.2 = y.2.1 := congrArg (fun z => z.2.1) hpy
          have hm_q : q.1.2.1 * q.1.2.2 = y.2.1 := congrArg (fun z => z.2.1) hqy
          have hnu1_eq : p.1.2.1 = q.1.2.1 := (Prod.mk.inj hmap).1
          have hnu1'_eq : p.2.2.1 = q.2.2.1 := (Prod.mk.inj hmap).2
          have hnu1_pos : 1 ≤ p.1.2.1 := (validTriples_mem_props hp1_mem).2.1
          have hnu2_pos : 1 ≤ p.1.2.2 := (validTriples_mem_props hp1_mem).2.2.2.1
          have hnu1'_pos : 1 ≤ p.2.2.1 := (validTriples_mem_props hp2_mem).2.1
          have hnu2_eq : p.1.2.2 = q.1.2.2 :=
            Nat.eq_of_mul_eq_mul_left hnu1_pos (hm_p.trans (hnu1_eq ▸ hm_q).symm)
          have hm'_p : p.2.2.1 * p.2.2.2 = m' := by
            have hv_dvd := (hvdvd p hFp).1
            rw [hm_p] at hv_dvd
            have h := congrArg (fun z => z.2.2) hpy
            dsimp only [proj] at h
            rw [hm_p] at h
            dsimp only [m']; rw [← h, Nat.div_mul_cancel hv_dvd]
          have hm'_q : q.2.2.1 * q.2.2.2 = m' := by
            have hv_dvd := (hvdvd q hFq).1
            rw [hm_q] at hv_dvd
            have h := congrArg (fun z => z.2.2) hqy
            dsimp only [proj] at h
            rw [hm_q] at h
            dsimp only [m']; rw [← h, Nat.div_mul_cancel hv_dvd]
          have hnu2'_eq : p.2.2.2 = q.2.2.2 :=
            Nat.eq_of_mul_eq_mul_left hnu1'_pos (hm'_p.trans (hnu1'_eq ▸ hm'_q).symm)
          have hcoeff_ne :
              (((d₁ * p.2.2.1 : ℕ) : ℤ) - (p.2.2.2 : ℤ)) * (p.1.2.1 : ℤ) * (p.1.2.2 : ℤ) ≠ 0 :=
            mul_ne_zero (mul_ne_zero (validTriples_diff_ne_zero hN hDN hd hdD hd₁ hsm hp2_mem)
              (by exact_mod_cast (by omega : p.1.2.1 ≠ 0)))
              (by exact_mod_cast (by omega : p.1.2.2 ≠ 0))
          have hmul_h' :
              p.2.1 * ((((d₁ * p.2.2.1 : ℕ) : ℤ) - (p.2.2.2 : ℤ)) * (p.1.2.1 : ℤ) * (p.1.2.2 : ℤ)) =
              q.2.1 * ((((d₁ * p.2.2.1 : ℕ) : ℤ) - (p.2.2.2 : ℤ)) * (p.1.2.1 : ℤ) * (p.1.2.2 : ℤ)) := by
            rw [← hh_eq, ← hnu1_eq, ← hnu2_eq, ← hnu1'_eq, ← hnu2'_eq] at hq_eq
            linarith only [hp_eq, hq_eq]
          have hh'_eq : p.2.1 = q.2.1 := mul_right_cancel₀ hcoeff_ne hmul_h'
          exact Prod.ext (Prod.ext hh_eq (Prod.ext hnu1_eq hnu2_eq))
            (Prod.ext hh'_eq (Prod.ext hnu1'_eq hnu2'_eq))
      have hm_le_x : (y.2.1 : ℝ) ≤ x := by
        have h1 : (y.2.1 : ℝ) ≤ (M_prod : ℝ) := by exact_mod_cast hm_le
        nlinarith only [h1, hMprod_le, h16N2, hN]
      have hm'_le_x : (m' : ℝ) ≤ x := by
        have h1 : m' ≤ 4 * y.2.1 := by
          dsimp only [m']
          calc
            y.2.2 * (y.2.1 / t) ≤ (4 * t) * (y.2.1 / t) := Nat.mul_le_mul_right _ ht'_le
            _ = 4 * (t * (y.2.1 / t)) := by ring
            _ = 4 * y.2.1 := by rw [Nat.mul_div_cancel' htdvd]
        have h2 : (m' : ℝ) ≤ 4 * (M_prod : ℝ) := by exact_mod_cast (h1.trans (Nat.mul_le_mul_left 4 hm_le))
        nlinarith only [h2, hMprod_le, h16N2]
      have htau1 : tau y.2.1 ≤ C_div * x ^ ε :=
        (hdiv y.2.1 hm1).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg _) hm_le_x hε.le) hC_div.le)
      have htau2 : tau m' ≤ C_div * x ^ ε :=
        (hdiv m' hm'_pos).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg _) hm'_le_x hε.le) hC_div.le)
      have hcardR : ((Fib.filter (fun pair => proj pair = y)).card : ℝ) ≤ tau y.2.1 * tau m' := by
        unfold tau
        rw [Finset.card_product] at hinj_card
        exact_mod_cast hinj_card
      calc
        ((Fib.filter (fun pair => proj pair = y)).card : ℝ) ≤ tau y.2.1 * tau m' := hcardR
        _ ≤ (C_div * x ^ ε) * (C_div * x ^ ε) :=
            mul_le_mul htau1 htau2 (tau_nonneg _) (by positivity)
        _ = (C_div * x ^ ε) ^ 2 := by ring
    have hHt_le : (H_t.card : ℝ) ≤ 2 * (H : ℝ) / (t : ℝ) := card_signed_dvd_le H t ht1
    have hMt_le : (M_t.card : ℝ) ≤ 4 * N ^ 2 / (t : ℝ) :=
      (card_Icc_dvd_le M_prod t ht1).trans (div_le_div_of_nonneg_right hMprod_le (Nat.cast_nonneg t))
    have hT't_eq : (T'_t.card : ℝ) = 4 * (t : ℝ) := by
      dsimp only [T'_t]
      simp only [Nat.card_Icc, Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_ofNat]
    have ht_ne : (t : ℝ) ≠ 0 := by positivity
    have hprod_card : ((H_t ×ˢ (M_t ×ˢ T'_t)).card : ℝ) ≤ 32 * (H : ℝ) * N ^ 2 * (t : ℝ)⁻¹ := by
      rw [Finset.card_product, Finset.card_product]
      push_cast
      rw [hT't_eq]
      have h1 : (H_t.card : ℝ) * ((M_t.card : ℝ) * (4 * (t : ℝ))) ≤
          (2 * (H : ℝ) / (t : ℝ)) * ((4 * N ^ 2 / (t : ℝ)) * (4 * (t : ℝ))) :=
        mul_le_mul hHt_le (mul_le_mul_of_nonneg_right hMt_le (by positivity))
          (by positivity) (by positivity)
      calc
        (H_t.card : ℝ) * ((M_t.card : ℝ) * (4 * (t : ℝ)))
          ≤ (2 * (H : ℝ) / (t : ℝ)) * ((4 * N ^ 2 / (t : ℝ)) * (4 * (t : ℝ))) := h1
        _ = 32 * (H : ℝ) * N ^ 2 * (t : ℝ)⁻¹ := by field_simp [ht_ne]; ring
    have hpow_x : (C_div * x ^ ε) ^ 2 = C_div ^ 2 * x ^ (2 * ε) := by
      rw [mul_pow, ← Real.rpow_natCast (x ^ ε) 2, ← Real.rpow_mul hx_pos.le]
      congr 2; push_cast; ring
    have hcard_pR : (Fib.card : ℝ) = ∑ y ∈ H_t ×ˢ (M_t ×ˢ T'_t),
        ((Fib.filter (fun pair => proj pair = y)).card : ℝ) := by exact_mod_cast hcard_p
    calc
      (Fib.card : ℝ)
        ≤ ∑ _y ∈ H_t ×ˢ (M_t ×ˢ T'_t), (C_div * x ^ ε) ^ 2 := by
            rw [hcard_pR]; exact Finset.sum_le_sum hsub_card
      _ = ((H_t ×ˢ (M_t ×ˢ T'_t)).card : ℝ) * (C_div ^ 2 * x ^ (2 * ε)) := by
            rw [Finset.sum_const, nsmul_eq_mul, hpow_x]
      _ ≤ (32 * (H : ℝ) * N ^ 2 * (t : ℝ)⁻¹) * (C_div ^ 2 * x ^ (2 * ε)) :=
            mul_le_mul_of_nonneg_right hprod_card (by positivity)
      _ = 32 * C_div ^ 2 * x ^ (2 * ε) * (H : ℝ) * N ^ 2 * (t : ℝ)⁻¹ := by ring
  have hcard_tR : (Diag.card : ℝ) = ∑ t ∈ Finset.Icc 1 H,
      ((Diag.filter (fun pair => Nat.gcd (pair.1.2.1 * pair.1.2.2) pair.1.1.natAbs = t)).card : ℝ) := by
    exact_mod_cast hcard_t
  calc
    (Diag.card : ℝ)
      ≤ ∑ t ∈ Finset.Icc 1 H, 32 * C_div ^ 2 * x ^ (2 * ε) * (H : ℝ) * N ^ 2 * (t : ℝ)⁻¹ := by
          rw [hcard_tR]; exact Finset.sum_le_sum hfiber_bound
    _ = 32 * C_div ^ 2 * x ^ (2 * ε) * (H : ℝ) * N ^ 2 * ∑ t ∈ Finset.Icc 1 H, (t : ℝ)⁻¹ := by
          rw [← Finset.mul_sum]
    _ ≤ 32 * C_div ^ 2 * x ^ (2 * ε) * (H : ℝ) * N ^ 2 * (Real.log (H : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left (sum_Icc_inv_le_local H) (by positivity)

end DiagonalCounting

end FouvryRadziwill
