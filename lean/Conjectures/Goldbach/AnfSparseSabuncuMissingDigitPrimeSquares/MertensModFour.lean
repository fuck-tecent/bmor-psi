import Mathlib
import Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares.Basic
import Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares.GRHPrimeAP

namespace Conjectures.Goldbach.AnfSparseSabuncuMissingDigitPrimeSquares

open Finset MeasureTheory Filter
open scoped BigOperators Classical
open Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares

noncomputable section

/-! ## Part 3: GRH Mertens Bounds for Primes ≡ 1 (mod 4) -/

private lemma abel_sum_real (N : ℕ) (hN : 1 ≤ N) (a b : ℕ → ℝ) :
    (∑ m ∈ Finset.Icc 1 N, a m * b m) =
      (∑ m ∈ Finset.Icc 1 N, a m) * b N +
        ∑ M ∈ Finset.Icc 1 (N - 1), (∑ m ∈ Finset.Icc 1 M, a m) * (b M - b (M + 1)) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hsplit1 : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot1 : k + 1 ∉ Finset.Icc 1 k := by simp only [Finset.mem_Icc]; omega
    have hsplit2 : Finset.Icc 1 (k + 1 - 1) = insert k (Finset.Icc 1 (k - 1)) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot2 : k ∉ Finset.Icc 1 (k - 1) := by simp only [Finset.mem_Icc]; omega
    rw [hsplit1, Finset.sum_insert hnot1, Finset.sum_insert hnot1, ih, hsplit2, Finset.sum_insert hnot2]
    ring

lemma sum_vonMangoldt_div_le (hGRH : GRH) :
    ∃ C_ψ : ℝ, 0 < C_ψ ∧ ∀ Y : ℕ, 1 ≤ Y →
      (∑ n ∈ Finset.Icc 1 Y, ArithmeticFunction.vonMangoldt n / (n : ℝ)) ≤
        C_ψ * (1 + Real.log (Y : ℝ)) := by
  obtain ⟨C_ap, hCap_pos, hCap⟩ := psiAP_grh_bound hGRH
  let C_ψ : ℝ := 2 * (1 + C_ap)
  refine ⟨C_ψ, by positivity, fun Y hY => ?_⟩
  have hpsi_le : ∀ m : ℕ, 1 ≤ m →
      (∑ n ∈ Finset.Icc 1 m, ArithmeticFunction.vonMangoldt n) ≤ (1 + C_ap) * (m : ℝ) := by
    intro m hm
    have h := hCap 1 0 le_rfl ((Nat.coprime_zero_left 1).mpr rfl) (m : ℝ) (by exact_mod_cast hm)
    have hpsi_eq : psiAP 1 0 (m : ℝ) = ∑ n ∈ Finset.Icc 1 m, ArithmeticFunction.vonMangoldt n := by
      unfold psiAP
      rw [Nat.floor_natCast]
      have hfilt : (Finset.Icc 1 m).filter (fun n => n % 1 = 0 % 1) = Finset.Icc 1 m := by
        ext n; simp [Nat.mod_one]
      rw [hfilt]
    rw [hpsi_eq, Nat.totient_one, Nat.cast_one, div_one, Real.log_one, zero_add,
      mul_one] at h
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hrpow : (m : ℝ) ^ ((25 : ℝ) / 32) ≤ (m : ℝ) := by
      calc (m : ℝ) ^ ((25 : ℝ) / 32) ≤ (m : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)
        _ = (m : ℝ) := Real.rpow_one _
    have habs := (abs_le.mp h).2
    nlinarith
  have hrew : (∑ n ∈ Finset.Icc 1 Y, ArithmeticFunction.vonMangoldt n / (n : ℝ)) =
      ∑ n ∈ Finset.Icc 1 Y, ArithmeticFunction.vonMangoldt n * (1 / (n : ℝ)) := by
    refine Finset.sum_congr rfl (fun n _ => by ring)
  rw [hrew, abel_sum_real Y hY (fun n => ArithmeticFunction.vonMangoldt n) (fun n => 1 / (n : ℝ))]
  have hterm1 : (∑ n ∈ Finset.Icc 1 Y, ArithmeticFunction.vonMangoldt n) * (1 / (Y : ℝ)) ≤
      1 + C_ap := by
    have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY
    calc (∑ n ∈ Finset.Icc 1 Y, ArithmeticFunction.vonMangoldt n) * (1 / (Y : ℝ))
        ≤ ((1 + C_ap) * (Y : ℝ)) * (1 / (Y : ℝ)) :=
          mul_le_mul_of_nonneg_right (hpsi_le Y hY) (by positivity)
      _ = 1 + C_ap := by field_simp [hYpos.ne']
  have hterm2 : (∑ M ∈ Finset.Icc 1 (Y - 1),
      (∑ n ∈ Finset.Icc 1 M, ArithmeticFunction.vonMangoldt n) *
        (1 / (M : ℝ) - 1 / ((M + 1 : ℕ) : ℝ))) ≤ (1 + C_ap) * (1 + Real.log (Y : ℝ)) := by
    have hle : ∀ M ∈ Finset.Icc 1 (Y - 1),
        (∑ n ∈ Finset.Icc 1 M, ArithmeticFunction.vonMangoldt n) *
          (1 / (M : ℝ) - 1 / ((M + 1 : ℕ) : ℝ)) ≤ (1 + C_ap) * (1 / (M : ℝ)) := by
      intro M hM
      have hM1 : 1 ≤ M := (Finset.mem_Icc.mp hM).1
      have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
      have hdiff_nn : 0 ≤ 1 / (M : ℝ) - 1 / ((M + 1 : ℕ) : ℝ) := by
        have : 1 / ((M + 1 : ℕ) : ℝ) ≤ 1 / (M : ℝ) :=
          one_div_le_one_div_of_le hMpos (by exact_mod_cast Nat.le_succ M)
        linarith
      have hdiff_le : 1 / (M : ℝ) - 1 / ((M + 1 : ℕ) : ℝ) ≤ 1 / ((M : ℝ) * (M : ℝ)) := by
        have h1 : 1 / (M : ℝ) - 1 / ((M + 1 : ℕ) : ℝ) = 1 / ((M : ℝ) * ((M + 1 : ℕ) : ℝ)) := by
          push_cast; field_simp [hMpos.ne', show (M : ℝ) + 1 ≠ 0 by positivity]; ring
        rw [h1]
        exact one_div_le_one_div_of_le (by positivity)
          (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_succ M) hMpos.le)
      calc (∑ n ∈ Finset.Icc 1 M, ArithmeticFunction.vonMangoldt n) *
            (1 / (M : ℝ) - 1 / ((M + 1 : ℕ) : ℝ))
          ≤ ((1 + C_ap) * (M : ℝ)) * (1 / ((M : ℝ) * (M : ℝ))) :=
            mul_le_mul (hpsi_le M hM1) hdiff_le hdiff_nn (by positivity)
        _ = (1 + C_ap) * (1 / (M : ℝ)) := by field_simp [hMpos.ne']
    calc (∑ M ∈ Finset.Icc 1 (Y - 1),
            (∑ n ∈ Finset.Icc 1 M, ArithmeticFunction.vonMangoldt n) *
              (1 / (M : ℝ) - 1 / ((M + 1 : ℕ) : ℝ)))
        ≤ ∑ M ∈ Finset.Icc 1 (Y - 1), (1 + C_ap) * (1 / (M : ℝ)) := Finset.sum_le_sum hle
      _ = (1 + C_ap) * ∑ M ∈ Finset.Icc 1 (Y - 1), (1 : ℝ) / (M : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ (1 + C_ap) * ∑ M ∈ Finset.Icc 1 Y, (1 : ℝ) / (M : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.Icc_subset_Icc_right (Nat.sub_le Y 1)) (fun _ _ _ => by positivity)
      _ ≤ (1 + C_ap) * (1 + Real.log (Y : ℝ)) := by
          have hh := harmonic_Icc_le Y
          have hmax : max (1 : ℝ) (Y : ℝ) = (Y : ℝ) := max_eq_right (by exact_mod_cast hY)
          rw [hmax] at hh
          exact mul_le_mul_of_nonneg_left hh (by positivity)
  have hlog_nn : 0 ≤ Real.log (Y : ℝ) := Real.log_nonneg (by exact_mod_cast hY)
  dsimp only [C_ψ]
  nlinarith

set_option maxHeartbeats 600000 in
lemma sum_inv_prime_mod4_one_asymptotic (hGRH : GRH) :
    ∃ C_m : ℝ, 0 < C_m ∧ ∀ x : ℝ, 4 ≤ x →
      |∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun p => p.Prime ∧ p % 4 = 1), (1 : ℝ) / (p : ℝ) -
        (1 / 2) * Real.log (Real.log x)| ≤ C_m := by
  obtain ⟨C_ap, hCap_pos, hCap⟩ := psiAP_grh_bound hGRH
  -- Convergence bound for ∑_{m ≥ 2} m^(-39/32)
  have hpser : Summable (fun m : ℕ => ((m : ℝ) ^ ((39 : ℝ) / 32))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by norm_num)
  set S_pser : ℝ := ∑' m : ℕ, ((m : ℝ) ^ ((39 : ℝ) / 32))⁻¹
  have hS_pser_nn : 0 ≤ S_pser := tsum_nonneg (fun _ => by positivity)
  let C_4 : ℝ := C_ap * (Real.log 4 + 1)
  have hC4_pos : 0 < C_4 := by
    have : 0 < Real.log 4 := Real.log_pos (by norm_num)
    positivity
  let C_m : ℝ := 10 + 4 * C_4 * (1 + S_pser)
  refine ⟨C_m, by positivity, fun x hx => ?_⟩
  set Y : ℕ := ⌊x⌋₊
  have hY4 : 4 ≤ Y := (Nat.le_floor_iff (by linarith)).mpr (by exact_mod_cast hx)
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
  have hY_le_x : (Y : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hx_lt_Y1 : x < (Y : ℝ) + 1 := Nat.lt_floor_add_one x
  -- Step 1: Compare prime sum to von Mangoldt sum ∑_{n ∈ [2, Y], n % 4 = 1} Λ(n) / (n log n)
  let P4 := (Finset.Icc 1 Y).filter (fun p => p.Prime ∧ p % 4 = 1)
  let A4 := (Finset.Icc 2 Y).filter (fun n => n % 4 = 1)
  have hdiff_pp : |∑ n ∈ A4, ArithmeticFunction.vonMangoldt n / ((n : ℝ) * Real.log (n : ℝ)) -
      ∑ p ∈ P4, (1 : ℝ) / (p : ℝ)| ≤ 2 := by
    have hP4_sub : P4 ⊆ A4 := by
      intro p hp
      obtain ⟨hI, hpr, hmod⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.two_le, (Finset.mem_Icc.mp hI).2⟩, hmod⟩
    have hsum_P4 : (∑ p ∈ P4, ArithmeticFunction.vonMangoldt p / ((p : ℝ) * Real.log (p : ℝ))) =
        ∑ p ∈ P4, (1 : ℝ) / (p : ℝ) := by
      refine Finset.sum_congr rfl (fun p hp => ?_)
      have hpr : p.Prime := (Finset.mem_filter.mp hp).2.1
      rw [ArithmeticFunction.vonMangoldt_apply_prime hpr]
      have hlog_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hpr.one_lt)
      field_simp [hlog_pos.ne']
    have hsplit := (Finset.sum_sdiff hP4_sub
      (f := fun n => ArithmeticFunction.vonMangoldt n / ((n : ℝ) * Real.log (n : ℝ)))).symm
    rw [hsum_P4] at hsplit
    have hsub_eq : (∑ n ∈ A4, ArithmeticFunction.vonMangoldt n / ((n : ℝ) * Real.log (n : ℝ))) -
        (∑ p ∈ P4, (1 : ℝ) / (p : ℝ)) =
        ∑ n ∈ A4 \ P4, ArithmeticFunction.vonMangoldt n / ((n : ℝ) * Real.log (n : ℝ)) := by
      linarith
    rw [hsub_eq, abs_of_nonneg (Finset.sum_nonneg (fun n hn => by
      have hn2 : 2 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hn).1).1).1
      have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
      exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)))]
    -- Every nonzero term in A4 \ P4 is a proper prime power p^k (k ≥ 2), p ≤ √Y, k ≤ Nat.log 2 Y
    let Spp := (A4 \ P4).filter (fun n => ArithmeticFunction.vonMangoldt n ≠ 0)
    have hfilt : (∑ n ∈ A4 \ P4, ArithmeticFunction.vonMangoldt n / ((n : ℝ) * Real.log (n : ℝ))) =
        ∑ n ∈ Spp, ArithmeticFunction.vonMangoldt n / ((n : ℝ) * Real.log (n : ℝ)) := by
      symm; rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun n _ => ?_)
      by_cases h : ArithmeticFunction.vonMangoldt n = 0 <;> simp [h]
    rw [hfilt]
    let M : ℕ := Nat.log 2 Y + 1
    let pairs := Finset.Icc 2 Y ×ˢ Finset.Icc 2 M
    have hsub_pp : Spp ⊆ pairs.image (fun pk => pk.1 ^ pk.2) := by
      intro n hn
      obtain ⟨hsd, hne⟩ := Finset.mem_filter.mp hn
      obtain ⟨hnA, hnP⟩ := Finset.mem_sdiff.mp hsd
      obtain ⟨hnI, hnmod⟩ := Finset.mem_filter.mp hnA
      have hpp : IsPrimePow n := by
        by_contra hnp; exact hne (by simp [ArithmeticFunction.vonMangoldt_apply, hnp])
      obtain ⟨p, k, hp_nat, hk_pos, rfl⟩ := hpp
      have hp : p.Prime := Nat.prime_iff.mpr hp_nat
      have hk2 : 2 ≤ k := by
        by_contra hlt
        have hk1 : k = 1 := by omega
        subst hk1; simp only [pow_one] at hnP hnI hnmod
        exact hnP (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hnI).2⟩, hp, hnmod⟩)
      have hpk_le : p ^ k ≤ Y := (Finset.mem_Icc.mp hnI).2
      have hp_le : p ≤ Y := (Nat.le_self_pow (by omega) p).trans hpk_le
      have hk_le : k ≤ M := by
        have hlog : k ≤ Nat.log 2 Y :=
          Nat.le_log_of_pow_le (by norm_num) ((Nat.pow_le_pow_left hp.two_le k).trans hpk_le)
        omega
      exact Finset.mem_image.mpr ⟨(p, k),
        Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hp.two_le, hp_le⟩, Finset.mem_Icc.mpr ⟨hk2, hk_le⟩⟩, rfl⟩
    have hterm_le : ∀ n ∈ Spp, ArithmeticFunction.vonMangoldt n / ((n : ℝ) * Real.log (n : ℝ)) ≤ 1 / (n : ℝ) := by
      intro n hn
      have hn2 : 2 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp
        (Finset.mem_filter.mp hn).1).1).1).1
      have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
      have hv : ArithmeticFunction.vonMangoldt n ≤ Real.log (n : ℝ) :=
        ArithmeticFunction.vonMangoldt_le_log
      rw [div_le_div_iff₀ (by positivity) (by exact_mod_cast (show 0 < n by omega))]
      nlinarith
    have hgeom : ∀ p : ℕ, 2 ≤ p →
        (∑ k ∈ Finset.Icc 2 M, (1 : ℝ) / ((p ^ k : ℕ) : ℝ)) ≤ 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
      intro p hp
      have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
      have hinv : (0 : ℝ) < (p : ℝ)⁻¹ := by positivity
      have hrew : (∑ k ∈ Finset.Icc 2 M, (1 : ℝ) / ((p ^ k : ℕ) : ℝ)) =
          ((p : ℝ)⁻¹) ^ 2 * ∑ j ∈ Finset.range (M - 1), ((p : ℝ)⁻¹) ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_nbij' (fun k => k - 2) (fun j => j + 2)
          (fun k hk => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega))
          (fun j hj => Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hj; omega))
          (fun k hk => by have := Finset.mem_Icc.mp hk; omega)
          (fun j _ => by omega)
          (fun k hk => by
            have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
            rw [one_div, Nat.cast_pow, ← inv_pow, ← pow_add, Nat.add_sub_of_le hk2])
      rw [hrew, geom_sum_eq (ne_of_lt (inv_lt_one_of_one_lt₀ (by linarith)))]
      have hnum : 1 - (p : ℝ)⁻¹ ^ (M - 1) ≤ 1 := by
        have : 0 ≤ (p : ℝ)⁻¹ ^ (M - 1) := by positivity
        linarith
      have hden_pos : 0 < 1 - (p : ℝ)⁻¹ := by
        have : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
        linarith
      have hle : ((p : ℝ)⁻¹ ^ (M - 1) - 1) / ((p : ℝ)⁻¹ - 1) ≤ 1 / (1 - (p : ℝ)⁻¹) := by
        rw [← neg_div_neg_eq, neg_sub, neg_sub]
        exact div_le_div_of_nonneg_right hnum hden_pos.le
      calc ((p : ℝ)⁻¹) ^ 2 * (((p : ℝ)⁻¹ ^ (M - 1) - 1) / ((p : ℝ)⁻¹ - 1))
          ≤ ((p : ℝ)⁻¹) ^ 2 * (1 / (1 - (p : ℝ)⁻¹)) := mul_le_mul_of_nonneg_left hle (by positivity)
        _ = 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
            field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]
    have htel : (∑ p ∈ Finset.Icc 2 Y, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) ≤ 1 := by
      have hrew : ∀ p ∈ Finset.Icc 2 Y,
          (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) = 1 / ((p - 1 : ℕ) : ℝ) - 1 / (p : ℝ) := by
        intro p hp
        have hp2 : 2 ≤ p := (Finset.mem_Icc.mp hp).1
        have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
        rw [Nat.cast_sub (by omega), Nat.cast_one]
        field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]; ring
      rw [Finset.sum_congr rfl hrew]
      have hsum_tel : ∀ K : ℕ, 2 ≤ K →
          (∑ p ∈ Finset.Icc 2 K, (1 / ((p - 1 : ℕ) : ℝ) - 1 / (p : ℝ))) = 1 - 1 / (K : ℝ) := by
        intro K hK
        induction K, hK using Nat.le_induction with
        | base => norm_num
        | succ k hk ih =>
          have hsp : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
            ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnt : k + 1 ∉ Finset.Icc 2 k := by simp only [Finset.mem_Icc]; omega
          rw [hsp, Finset.sum_insert hnt, ih]
          simp only [Nat.add_sub_cancel]
          ring
      rw [hsum_tel Y (by omega)]
      have : 0 ≤ 1 / (Y : ℝ) := by positivity
      linarith
    calc (∑ n ∈ Spp, ArithmeticFunction.vonMangoldt n / ((n : ℝ) * Real.log (n : ℝ)))
        ≤ ∑ n ∈ Spp, (1 : ℝ) / (n : ℝ) := Finset.sum_le_sum hterm_le
      _ ≤ ∑ n ∈ pairs.image (fun pk : ℕ × ℕ => pk.1 ^ pk.2), (1 : ℝ) / (n : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_pp (fun _ _ _ => by positivity)
      _ ≤ ∑ pk ∈ pairs, (1 : ℝ) / ((pk.1 ^ pk.2 : ℕ) : ℝ) :=
          Finset.sum_image_le_of_nonneg (f := fun n : ℕ => (1 : ℝ) / (n : ℝ))
            (g := fun pk : ℕ × ℕ => pk.1 ^ pk.2) (fun _ _ => by positivity)
      _ = ∑ p ∈ Finset.Icc 2 Y, ∑ k ∈ Finset.Icc 2 M, (1 : ℝ) / ((p ^ k : ℕ) : ℝ) := by
          dsimp only [pairs]
          rw [Finset.sum_product]
      _ ≤ ∑ p ∈ Finset.Icc 2 Y, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) :=
          Finset.sum_le_sum (fun p hp => hgeom p (Finset.mem_Icc.mp hp).1)
      _ ≤ 1 := htel
      _ ≤ 2 := by norm_num
  -- Step 2: Abel summation on ∑_{n ∈ [2, Y], n % 4 = 1} Λ(n) / (n log n)
  let a : ℕ → ℝ := fun n => if n % 4 = 1 then ArithmeticFunction.vonMangoldt n else 0
  let f : ℕ → ℝ := fun n => if 2 ≤ n then 1 / ((n : ℝ) * Real.log (n : ℝ)) else 0
  have hA_eq : ∀ m : ℕ, 1 ≤ m → (∑ n ∈ Finset.Icc 1 m, a n) = psiAP 4 1 (m : ℝ) := by
    intro m _
    unfold psiAP a
    rw [Nat.floor_natCast, Finset.sum_filter]
  have hA_err : ∀ m : ℕ, 1 ≤ m →
      |(∑ n ∈ Finset.Icc 1 m, a n) - (m : ℝ) / 2| ≤ C_4 * (m : ℝ) ^ ((25 : ℝ) / 32) := by
    intro m hm
    rw [hA_eq m hm]
    have h := hCap 4 1 (by norm_num) (by decide) (m : ℝ) (by exact_mod_cast hm)
    have htot4 : (Nat.totient 4 : ℝ) = 2 := by exact_mod_cast (show Nat.totient 4 = 2 by decide)
    rw [htot4] at h
    simpa [C_4, Nat.cast_ofNat] using h
  have hsum_af : (∑ n ∈ A4, ArithmeticFunction.vonMangoldt n / ((n : ℝ) * Real.log (n : ℝ))) =
      ∑ n ∈ Finset.Icc 1 Y, a n * f n := by
    have h1 : (∑ n ∈ Finset.Icc 1 Y, a n * f n) = ∑ n ∈ Finset.Icc 2 Y, a n * f n := by
      have hsp : Finset.Icc 1 Y = insert 1 (Finset.Icc 2 Y) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnt : 1 ∉ Finset.Icc 2 Y := by simp only [Finset.mem_Icc]; omega
      rw [hsp, Finset.sum_insert hnt]
      simp [f]
    rw [h1]
    dsimp only [A4]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun n hn => ?_)
    have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
    dsimp only [a, f]
    rw [if_pos hn2]
    split_ifs <;> ring
  rw [abel_sum_real Y (by omega) a f] at hsum_af
  -- Separate m = 1 term in the Abel sum (where A(1) = Λ(1) = 0!)
  have hA1 : (∑ n ∈ Finset.Icc 1 1, a n) = 0 := by simp [a, ArithmeticFunction.vonMangoldt_apply_one]
  have habel_split : (∑ M ∈ Finset.Icc 1 (Y - 1), (∑ n ∈ Finset.Icc 1 M, a n) * (f M - f (M + 1))) =
      ∑ M ∈ Finset.Icc 2 (Y - 1), (∑ n ∈ Finset.Icc 1 M, a n) * (f M - f (M + 1)) := by
    have hsp : Finset.Icc 1 (Y - 1) = insert 1 (Finset.Icc 2 (Y - 1)) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnt : 1 ∉ Finset.Icc 2 (Y - 1) := by simp only [Finset.mem_Icc]; omega
    rw [hsp, Finset.sum_insert hnt, hA1, zero_mul, zero_add]
  rw [habel_split] at hsum_af
  -- Bound f(M) - f(M+1) for M ≥ 2
  have hf_diff : ∀ M : ℕ, 2 ≤ M →
      0 ≤ f M - f (M + 1) ∧ f M - f (M + 1) ≤ 4 / ((M : ℝ) ^ 2) := by
    intro M hM
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
    have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by linarith)
    have hlogM_ge : (1 / 2 : ℝ) ≤ Real.log (M : ℝ) := by
      have h2 := Real.log_two_gt_d9
      have hle : Real.log 2 ≤ Real.log (M : ℝ) := Real.log_le_log (by norm_num) hM2
      linarith
    have hlogM1_pos : 0 < Real.log ((M + 1 : ℕ) : ℝ) := Real.log_pos (by push_cast; linarith)
    have hlog_le : Real.log (M : ℝ) ≤ Real.log ((M + 1 : ℕ) : ℝ) :=
      Real.log_le_log hMpos (by exact_mod_cast Nat.le_succ M)
    dsimp only [f]
    rw [if_pos hM, if_pos (by omega)]
    constructor
    · have h1 : (M : ℝ) * Real.log (M : ℝ) ≤ ((M + 1 : ℕ) : ℝ) * Real.log ((M + 1 : ℕ) : ℝ) :=
        mul_le_mul (by exact_mod_cast Nat.le_succ M) hlog_le hlogM_pos.le (by positivity)
      have h2 := one_div_le_one_div_of_le (by positivity) h1
      linarith
    · -- 1/(M log M) - 1/((M+1) log(M+1)) = (1/(M log M) - 1/((M+1) log M)) + (1/(M+1))*(1/log M - 1/log(M+1))
      have hlog_diff : Real.log ((M + 1 : ℕ) : ℝ) - Real.log (M : ℝ) ≤ 1 / (M : ℝ) := by
        rw [← Real.log_div (by positivity) hMpos.ne']
        have h1 : ((M + 1 : ℕ) : ℝ) / (M : ℝ) = 1 + 1 / (M : ℝ) := by
          push_cast; field_simp [hMpos.ne']
        rw [h1]
        have := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / (M : ℝ))
        linarith
      have hsplit : 1 / ((M : ℝ) * Real.log (M : ℝ)) - 1 / (((M + 1 : ℕ) : ℝ) * Real.log ((M + 1 : ℕ) : ℝ)) =
          1 / ((M : ℝ) * ((M + 1 : ℕ) : ℝ) * Real.log (M : ℝ)) +
            (Real.log ((M + 1 : ℕ) : ℝ) - Real.log (M : ℝ)) /
              (((M + 1 : ℕ) : ℝ) * Real.log (M : ℝ) * Real.log ((M + 1 : ℕ) : ℝ)) := by
        have hM1_ne : ((M + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hMpos.ne', hM1_ne, hlogM_pos.ne', hlogM1_pos.ne']
        push_cast
        ring
      rw [hsplit]
      have hlog2 : (2 / 3 : ℝ) ≤ Real.log (M : ℝ) := by
        have h2 := Real.log_two_gt_d9
        have hle : Real.log 2 ≤ Real.log (M : ℝ) := Real.log_le_log (by norm_num) hM2
        linarith
      have hMle : (M : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ M
      have hp1_tight : 1 / ((M : ℝ) * ((M + 1 : ℕ) : ℝ) * Real.log (M : ℝ)) ≤
          (3 / 2 : ℝ) / ((M : ℝ) ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hMsq : (M : ℝ) ^ 2 ≤ (M : ℝ) * ((M + 1 : ℕ) : ℝ) := by
          rw [sq]; exact mul_le_mul_of_nonneg_left hMle hMpos.le
        nlinarith [sq_nonneg (M : ℝ)]
      have hden_ge2 : (4 / 9 : ℝ) * (M : ℝ) ≤
          ((M + 1 : ℕ) : ℝ) * Real.log (M : ℝ) * Real.log ((M + 1 : ℕ) : ℝ) := by
        have hll : (4 / 9 : ℝ) ≤ Real.log (M : ℝ) * Real.log ((M + 1 : ℕ) : ℝ) := by nlinarith
        nlinarith
      have hp2_tight : (Real.log ((M + 1 : ℕ) : ℝ) - Real.log (M : ℝ)) /
          (((M + 1 : ℕ) : ℝ) * Real.log (M : ℝ) * Real.log ((M + 1 : ℕ) : ℝ)) ≤
          (9 / 4 : ℝ) / ((M : ℝ) ^ 2) := by
        have hpart2 := div_le_div₀ (by positivity) hlog_diff (by positivity) hden_ge2
        have hpart2_eq : (1 / (M : ℝ)) / ((4 / 9 : ℝ) * (M : ℝ)) = (9 / 4 : ℝ) / ((M : ℝ) ^ 2) := by
          field_simp [hMpos.ne']
        linarith
      have hsum_c : (3 / 2 : ℝ) / ((M : ℝ) ^ 2) + (9 / 4 : ℝ) / ((M : ℝ) ^ 2) ≤ 4 / ((M : ℝ) ^ 2) := by
        have : (0 : ℝ) ≤ 1 / ((M : ℝ) ^ 2) := by positivity
        linarith [show (3 / 2 : ℝ) / ((M : ℝ) ^ 2) + (9 / 4 : ℝ) / ((M : ℝ) ^ 2) =
          (15 / 4 : ℝ) * (1 / ((M : ℝ) ^ 2)) by ring,
          show 4 / ((M : ℝ) ^ 2) = 4 * (1 / ((M : ℝ) ^ 2)) by ring]
      linarith
  -- Step 3: Separate main term (1/2) ∑ M (f M - f(M+1)) from error
  have hmain_tel : (∑ M ∈ Finset.Icc 2 (Y - 1), ((M : ℝ) / 2) * (f M - f (M + 1))) =
      (1 / 2) * (2 * f 2 - (Y : ℝ) * f Y + ∑ m ∈ Finset.Icc 3 Y, f m) := by
    have htel : ∀ K : ℕ, 3 ≤ K →
        (∑ M ∈ Finset.Icc 2 (K - 1), (M : ℝ) * (f M - f (M + 1))) =
          2 * f 2 - (K : ℝ) * f K + ∑ m ∈ Finset.Icc 3 K, f m := by
      intro K hK
      induction K, hK using Nat.le_induction with
      | base =>
        norm_num
        ring
      | succ k hk ih =>
        have hsp1 : Finset.Icc 2 (k + 1 - 1) = insert k (Finset.Icc 2 (k - 1)) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnt1 : k ∉ Finset.Icc 2 (k - 1) := by simp only [Finset.mem_Icc]; omega
        have hsp2 : Finset.Icc 3 (k + 1) = insert (k + 1) (Finset.Icc 3 k) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnt2 : k + 1 ∉ Finset.Icc 3 k := by simp only [Finset.mem_Icc]; omega
        rw [hsp1, Finset.sum_insert hnt1, ih, hsp2, Finset.sum_insert hnt2]
        push_cast; ring
    have hpull : (∑ M ∈ Finset.Icc 2 (Y - 1), ((M : ℝ) / 2) * (f M - f (M + 1))) =
        (1 / 2) * ∑ M ∈ Finset.Icc 2 (Y - 1), (M : ℝ) * (f M - f (M + 1)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun M _ => by ring)
    rw [hpull, htel Y (by omega)]
  -- Error term bound:
  have herr_sum : |∑ M ∈ Finset.Icc 2 (Y - 1),
      ((∑ n ∈ Finset.Icc 1 M, a n) - (M : ℝ) / 2) * (f M - f (M + 1))| ≤ 4 * C_4 * S_pser := by
    calc |∑ M ∈ Finset.Icc 2 (Y - 1),
            ((∑ n ∈ Finset.Icc 1 M, a n) - (M : ℝ) / 2) * (f M - f (M + 1))|
        ≤ ∑ M ∈ Finset.Icc 2 (Y - 1),
            |((∑ n ∈ Finset.Icc 1 M, a n) - (M : ℝ) / 2) * (f M - f (M + 1))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ M ∈ Finset.Icc 2 (Y - 1), 4 * C_4 * ((M : ℝ) ^ ((39 : ℝ) / 32))⁻¹ := by
          refine Finset.sum_le_sum (fun M hM => ?_)
          have hM2 : 2 ≤ M := (Finset.mem_Icc.mp hM).1
          have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
          have hfd := hf_diff M hM2
          rw [abs_mul, abs_of_nonneg hfd.1]
          have h1 := mul_le_mul (hA_err M (by omega)) hfd.2 hfd.1 (by positivity)
          have hrpow_eq : (M : ℝ) ^ ((25 : ℝ) / 32) * (4 / (M : ℝ) ^ 2) =
              4 * ((M : ℝ) ^ ((39 : ℝ) / 32))⁻¹ := by
            have h4div : (4 : ℝ) / (M : ℝ) ^ 2 = 4 * (M : ℝ) ^ (-(2 : ℝ)) := by
              rw [div_eq_mul_inv, show (M : ℝ) ^ 2 = (M : ℝ) ^ (2 : ℝ) by norm_num,
                ← Real.rpow_neg hMpos.le]
            rw [h4div, ← Real.rpow_neg hMpos.le]
            have h1 : (M : ℝ) ^ ((25 : ℝ) / 32) * (M : ℝ) ^ (-(2 : ℝ)) = (M : ℝ) ^ (-((39 : ℝ) / 32)) := by
              rw [← Real.rpow_add hMpos]; congr 1; norm_num
            linarith
          nlinarith
      _ = 4 * C_4 * ∑ M ∈ Finset.Icc 2 (Y - 1), ((M : ℝ) ^ ((39 : ℝ) / 32))⁻¹ :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ 4 * C_4 * S_pser := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact hpser.sum_le_tsum (Finset.Icc 2 (Y - 1)) (fun _ _ => by positivity)
  -- Boundary term A(Y) * f(Y)
  have hbdry : |(∑ n ∈ Finset.Icc 1 Y, a n) * f Y - (Y : ℝ) / 2 * f Y| ≤ 2 * C_4 := by
    have hY2 : 2 ≤ Y := by omega
    have hfY_nn : 0 ≤ f Y := by
      dsimp only [f]; rw [if_pos hY2]
      have : 0 < Real.log (Y : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < Y by omega))
      positivity
    have hfY_le : f Y ≤ 2 / (Y : ℝ) := by
      dsimp only [f]; rw [if_pos hY2]
      have hlogY : (1 / 2 : ℝ) ≤ Real.log (Y : ℝ) := by
        have h2 := Real.log_two_gt_d9
        have hle : Real.log 2 ≤ Real.log (Y : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hY2)
        linarith
      rw [div_le_div_iff₀ (by positivity) hY_pos]
      nlinarith
    have hsub : (∑ n ∈ Finset.Icc 1 Y, a n) * f Y - (Y : ℝ) / 2 * f Y =
        ((∑ n ∈ Finset.Icc 1 Y, a n) - (Y : ℝ) / 2) * f Y := by ring
    rw [hsub, abs_mul, abs_of_nonneg hfY_nn]
    have h1 := mul_le_mul (hA_err Y (by omega)) hfY_le hfY_nn (by positivity)
    have hrpow : (Y : ℝ) ^ ((25 : ℝ) / 32) ≤ (Y : ℝ) := by
      calc (Y : ℝ) ^ ((25 : ℝ) / 32) ≤ (Y : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ Y by omega)) (by norm_num)
        _ = (Y : ℝ) := Real.rpow_one _
    have h2 : C_4 * (Y : ℝ) ^ ((25 : ℝ) / 32) * (2 / (Y : ℝ)) ≤ 2 * C_4 := by
      have : C_4 * (Y : ℝ) * (2 / (Y : ℝ)) = 2 * C_4 := by field_simp [hY_pos.ne']
      nlinarith [show (0 : ℝ) ≤ 2 / (Y : ℝ) by positivity]
    linarith
  -- Step 4: Compare ∑_{m=3}^Y 1/(m log m) to log(log x) via integral comparison
  have hint_step : ∀ m : ℕ, 3 ≤ m →
      Real.log (Real.log ((m + 1 : ℕ) : ℝ)) - Real.log (Real.log (m : ℝ)) ≤ f m ∧
      f (m + 1) ≤ Real.log (Real.log ((m + 1 : ℕ) : ℝ)) - Real.log (Real.log (m : ℝ)) := by
    intro m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hm1_gt : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (show 1 < m by omega)
    have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos hm1_gt
    have hlogm1_pos : 0 < Real.log ((m + 1 : ℕ) : ℝ) := Real.log_pos (by push_cast; linarith)
    have hderiv : ∀ t ∈ Set.Icc (m : ℝ) ((m + 1 : ℕ) : ℝ),
        HasDerivAt (fun u => Real.log (Real.log u)) (1 / (t * Real.log t)) t := by
      intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le hm_pos ht.1
      have hlogt_pos : 0 < Real.log t := Real.log_pos (lt_of_lt_of_le hm1_gt ht.1)
      have h1 := (Real.hasDerivAt_log ht_pos.ne')
      have h2 : HasDerivAt (fun u => Real.log (Real.log u)) ((Real.log t)⁻¹ * t⁻¹) t :=
        (Real.hasDerivAt_log hlogt_pos.ne').comp t h1
      convert h2 using 1
      rw [one_div, mul_inv_rev]
    have hftc : (∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), 1 / (t * Real.log t)) =
        Real.log (Real.log ((m + 1 : ℕ) : ℝ)) - Real.log (Real.log (m : ℝ)) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun u => Real.log (Real.log u)) ?_ ?_
      · intro t ht
        rw [Set.uIcc_of_le (by exact_mod_cast Nat.le_succ m)] at ht
        exact hderiv t ht
      · refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le (by exact_mod_cast Nat.le_succ m)]
        intro t ht
        have ht_pos : 0 < t := lt_of_lt_of_le hm_pos ht.1
        have hlogt_pos : 0 < Real.log t := Real.log_pos (lt_of_lt_of_le hm1_gt ht.1)
        exact ((continuousAt_const.div
          (continuousAt_id.mul (Real.continuousAt_log ht_pos.ne'))
          (mul_pos ht_pos hlogt_pos).ne')).continuousWithinAt
    have hle_m : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
    have hcont_inv : IntervalIntegrable (fun t : ℝ => 1 / (t * Real.log t)) volume (m : ℝ) ((m + 1 : ℕ) : ℝ) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hle_m]
      intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le hm_pos ht.1
      have hlogt_pos : 0 < Real.log t := Real.log_pos (lt_of_lt_of_le hm1_gt ht.1)
      exact ((continuousAt_const.div
        (continuousAt_id.mul (Real.continuousAt_log ht_pos.ne'))
        (mul_pos ht_pos hlogt_pos).ne')).continuousWithinAt
    have hlen : ((m + 1 : ℕ) : ℝ) - (m : ℝ) = 1 := by push_cast; ring
    dsimp only [f]
    rw [if_pos (by omega), if_pos (by omega), ← hftc]
    constructor
    · calc (∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), 1 / (t * Real.log t))
          ≤ ∫ _t in (m : ℝ)..((m + 1 : ℕ) : ℝ), 1 / ((m : ℝ) * Real.log (m : ℝ)) := by
            refine intervalIntegral.integral_mono_on hle_m hcont_inv intervalIntegrable_const (fun t ht => ?_)
            have hlog_le : Real.log (m : ℝ) ≤ Real.log t := Real.log_le_log hm_pos ht.1
            exact one_div_le_one_div_of_le (by positivity)
              (mul_le_mul ht.1 hlog_le hlogm_pos.le (lt_of_lt_of_le hm_pos ht.1).le)
        _ = 1 / ((m : ℝ) * Real.log (m : ℝ)) := by
            rw [intervalIntegral.integral_const, smul_eq_mul, hlen, one_mul]
    · calc 1 / (((m + 1 : ℕ) : ℝ) * Real.log ((m + 1 : ℕ) : ℝ))
          = ∫ _t in (m : ℝ)..((m + 1 : ℕ) : ℝ), 1 / (((m + 1 : ℕ) : ℝ) * Real.log ((m + 1 : ℕ) : ℝ)) := by
            rw [intervalIntegral.integral_const, smul_eq_mul, hlen, one_mul]
        _ ≤ ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), 1 / (t * Real.log t) := by
            refine intervalIntegral.integral_mono_on hle_m intervalIntegrable_const hcont_inv (fun t ht => ?_)
            have ht_pos : 0 < t := lt_of_lt_of_le hm_pos ht.1
            have hlogt_pos : 0 < Real.log t := Real.log_pos (lt_of_lt_of_le hm1_gt ht.1)
            have hlog_le : Real.log t ≤ Real.log ((m + 1 : ℕ) : ℝ) := Real.log_le_log ht_pos ht.2
            exact one_div_le_one_div_of_le (by positivity)
              (mul_le_mul ht.2 hlog_le hlogt_pos.le (by positivity))
  -- Telescope the integral inequalities from 3 to Y
  have hsum_ll_lo : Real.log (Real.log ((Y + 1 : ℕ) : ℝ)) - Real.log (Real.log 3) ≤
      ∑ m ∈ Finset.Icc 3 Y, f m := by
    have htel : ∀ K : ℕ, 3 ≤ K →
        Real.log (Real.log ((K + 1 : ℕ) : ℝ)) - Real.log (Real.log 3) ≤
          ∑ m ∈ Finset.Icc 3 K, f m := by
      intro K hK
      induction K, hK using Nat.le_induction with
      | base =>
        have := (hint_step 3 le_rfl).1
        simpa using this
      | succ k hk ih =>
        have hsp : Finset.Icc 3 (k + 1) = insert (k + 1) (Finset.Icc 3 k) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnt : k + 1 ∉ Finset.Icc 3 k := by simp only [Finset.mem_Icc]; omega
        rw [hsp, Finset.sum_insert hnt]
        have := (hint_step (k + 1) (by omega)).1
        linarith
    exact htel Y (by omega)
  have hsum_ll_hi : (∑ m ∈ Finset.Icc 3 Y, f m) ≤
      f 3 + Real.log (Real.log (Y : ℝ)) - Real.log (Real.log 3) := by
    have htel : ∀ K : ℕ, 3 ≤ K →
        (∑ m ∈ Finset.Icc 3 K, f m) ≤ f 3 + Real.log (Real.log (K : ℝ)) - Real.log (Real.log 3) := by
      intro K hK
      induction K, hK using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
        have hsp : Finset.Icc 3 (k + 1) = insert (k + 1) (Finset.Icc 3 k) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnt : k + 1 ∉ Finset.Icc 3 k := by simp only [Finset.mem_Icc]; omega
        rw [hsp, Finset.sum_insert hnt]
        have := (hint_step k hk).2
        linarith
    exact htel Y (by omega)
  -- Compare log(log Y), log(log x), log(log(Y+1))
  have hlogY_pos : 0 < Real.log (Y : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < Y by omega))
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hll_Y_le_x : Real.log (Real.log (Y : ℝ)) ≤ Real.log (Real.log x) :=
    Real.log_le_log hlogY_pos (Real.log_le_log hY_pos hY_le_x)
  have hll_x_le_Y1 : Real.log (Real.log x) ≤ Real.log (Real.log ((Y + 1 : ℕ) : ℝ)) := by
    refine Real.log_le_log hlogx_pos (Real.log_le_log (by linarith) ?_)
    push_cast; linarith
  -- Bound small constants: 2 * f 2, f 3, |log(log 3)|
  have hf2_le : 0 ≤ 2 * f 2 ∧ 2 * f 2 ≤ 2 := by
    dsimp only [f]; rw [if_pos le_rfl]; push_cast
    have h2 := Real.log_two_gt_d9
    constructor
    · positivity
    · have : 2 * (1 / (2 * Real.log 2)) = 1 / Real.log 2 := by ring
      rw [this, div_le_iff₀ (by linarith)]; linarith
  have hf3_le : f 3 ≤ 1 := by
    dsimp only [f]; rw [if_pos (by norm_num)]; push_cast
    have hlog3 : (1 / 2 : ℝ) ≤ Real.log 3 := by
      have h2 := Real.log_two_gt_d9
      have hle : Real.log 2 ≤ Real.log 3 := Real.log_le_log (by norm_num) (by norm_num)
      linarith
    rw [div_le_one (by positivity)]; linarith
  have hll3_abs : |Real.log (Real.log 3)| ≤ 1 := by
    have hlog3_lo : (1 : ℝ) ≤ Real.log 3 := by
      have h3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have := Real.log_le_log (Real.exp_pos 1) h3
      rwa [Real.log_exp] at this
    have hlog3_hi : Real.log 3 ≤ Real.exp 1 := by
      have h1 : Real.log 3 ≤ 3 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
      have h2 := Real.exp_one_gt_d9
      linarith
    rw [abs_le]
    constructor
    · have : 0 ≤ Real.log (Real.log 3) := Real.log_nonneg hlog3_lo
      linarith
    · have := Real.log_le_log (by linarith) hlog3_hi
      rwa [Real.log_exp] at this
  -- Combine all bounds!
  have hA_split : (∑ n ∈ A4, ArithmeticFunction.vonMangoldt n / ((n : ℝ) * Real.log (n : ℝ))) =
      ((∑ n ∈ Finset.Icc 1 Y, a n) * f Y - (Y : ℝ) / 2 * f Y) +
      (∑ M ∈ Finset.Icc 2 (Y - 1),
        ((∑ n ∈ Finset.Icc 1 M, a n) - (M : ℝ) / 2) * (f M - f (M + 1))) +
      (1 / 2) * (2 * f 2 + ∑ m ∈ Finset.Icc 3 Y, f m) := by
    rw [hsum_af]
    have hsum_add : (∑ M ∈ Finset.Icc 2 (Y - 1), (∑ n ∈ Finset.Icc 1 M, a n) * (f M - f (M + 1))) =
        (∑ M ∈ Finset.Icc 2 (Y - 1),
          ((∑ n ∈ Finset.Icc 1 M, a n) - (M : ℝ) / 2) * (f M - f (M + 1))) +
        (∑ M ∈ Finset.Icc 2 (Y - 1), ((M : ℝ) / 2) * (f M - f (M + 1))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun M _ => by ring)
    rw [hsum_add, hmain_tel]
    ring
  have hll_diff : |(1 / 2) * (2 * f 2 + ∑ m ∈ Finset.Icc 3 Y, f m) -
      (1 / 2) * Real.log (Real.log x)| ≤ 4 := by
    rw [abs_le]
    have hll3_lo := (abs_le.mp hll3_abs).1
    have hll3_hi := (abs_le.mp hll3_abs).2
    constructor <;> linarith
  have htot_diff : |∑ p ∈ P4, (1 : ℝ) / (p : ℝ) - (1 / 2) * Real.log (Real.log x)| ≤
      |∑ n ∈ A4, ArithmeticFunction.vonMangoldt n / ((n : ℝ) * Real.log (n : ℝ)) -
        ∑ p ∈ P4, (1 : ℝ) / (p : ℝ)| +
      |(∑ n ∈ Finset.Icc 1 Y, a n) * f Y - (Y : ℝ) / 2 * f Y| +
      |∑ M ∈ Finset.Icc 2 (Y - 1),
        ((∑ n ∈ Finset.Icc 1 M, a n) - (M : ℝ) / 2) * (f M - f (M + 1))| +
      |(1 / 2) * (2 * f 2 + ∑ m ∈ Finset.Icc 3 Y, f m) - (1 / 2) * Real.log (Real.log x)| := by
    have heq : (∑ p ∈ P4, (1 : ℝ) / (p : ℝ)) - (1 / 2) * Real.log (Real.log x) =
        -(∑ n ∈ A4, ArithmeticFunction.vonMangoldt n / ((n : ℝ) * Real.log (n : ℝ)) -
          ∑ p ∈ P4, (1 : ℝ) / (p : ℝ)) +
        ((∑ n ∈ Finset.Icc 1 Y, a n) * f Y - (Y : ℝ) / 2 * f Y) +
        (∑ M ∈ Finset.Icc 2 (Y - 1),
          ((∑ n ∈ Finset.Icc 1 M, a n) - (M : ℝ) / 2) * (f M - f (M + 1))) +
        ((1 / 2) * (2 * f 2 + ∑ m ∈ Finset.Icc 3 Y, f m) - (1 / 2) * Real.log (Real.log x)) := by
      linarith [hA_split]
    rw [heq]
    have t1 := abs_add_le
      (-(∑ n ∈ A4, ArithmeticFunction.vonMangoldt n / ((n : ℝ) * Real.log (n : ℝ)) -
          ∑ p ∈ P4, (1 : ℝ) / (p : ℝ)) +
        ((∑ n ∈ Finset.Icc 1 Y, a n) * f Y - (Y : ℝ) / 2 * f Y) +
        (∑ M ∈ Finset.Icc 2 (Y - 1),
          ((∑ n ∈ Finset.Icc 1 M, a n) - (M : ℝ) / 2) * (f M - f (M + 1))))
      ((1 / 2) * (2 * f 2 + ∑ m ∈ Finset.Icc 3 Y, f m) - (1 / 2) * Real.log (Real.log x))
    have t2 := abs_add_le
      (-(∑ n ∈ A4, ArithmeticFunction.vonMangoldt n / ((n : ℝ) * Real.log (n : ℝ)) -
          ∑ p ∈ P4, (1 : ℝ) / (p : ℝ)) +
        ((∑ n ∈ Finset.Icc 1 Y, a n) * f Y - (Y : ℝ) / 2 * f Y))
      (∑ M ∈ Finset.Icc 2 (Y - 1),
        ((∑ n ∈ Finset.Icc 1 M, a n) - (M : ℝ) / 2) * (f M - f (M + 1)))
    have t3 := abs_add_le
      (-(∑ n ∈ A4, ArithmeticFunction.vonMangoldt n / ((n : ℝ) * Real.log (n : ℝ)) -
          ∑ p ∈ P4, (1 : ℝ) / (p : ℝ)))
      ((∑ n ∈ Finset.Icc 1 Y, a n) * f Y - (Y : ℝ) / 2 * f Y)
    rw [abs_neg] at t3
    linarith
  dsimp only [C_m]
  linarith

end

end Conjectures.Goldbach.AnfSparseSabuncuMissingDigitPrimeSquares
