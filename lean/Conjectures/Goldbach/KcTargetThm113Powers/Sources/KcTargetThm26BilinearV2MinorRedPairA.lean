import Mathlib
import Conjectures.Goldbach.KcTargetThm113Powers.Sources.KcTargetThm26BilinearV2Defs
import Conjectures.Goldbach.KcTargetThm113Powers.Sources.KcTargetThm26BilinearV2MinorRedExcision
import Conjectures.Goldbach.KcTargetThm113Powers.Sources.KcTargetThm26BilinearV2MinorRedProd

-- Adapted from lean/Conjectures/Goldbach/KcTargetThm26BilinearV2/Minor/Red/PairA.lean
-- in the Goldbach Proofs project, Apache-2.0, revision ab23f51302aa74b43b4d5486768e6b49b2c6d06f.
-- The module paths have been adjusted for this proof package.

/-! The spectral bound for `pairA` in terms of the trace `T_R` (owner MN2).
Forked from `unique_c_in_fiber_of_rough`, `sum_normSqF_le` and `pairA_D_le_of_TR` of
Conjectures.Goldbach.ChowlaMinorArcDeterminantForm (origin/main 94ecfa98c), with the marks of an
admissible family and the coefficient `star (α m) * β n` in place of `μ(m) β n`. -/

noncomputable section

open scoped BigOperators
open Finset

namespace KcThm26.MinRed

open KcThm26

open Classical in
lemma unique_c_in_fiber_of_rough
    {H k J x c₀ c : ℕ} {ζ : ℝ} {lam : ℕ → ℝ}
    (hk : 1 ≤ k)
    (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (markSet H k lam i) (markSet H k lam j))
    (hlam : 0 < lam 1) (hle : ∀ i : Fin k, lam 1 ≤ lam ((i : ℕ) + 1))
    (hz : ∀ i : Fin k, ∀ p ∈ markSet H k lam i,
      (p : ℝ) < Real.exp ((Real.log (H : ℝ)) ^ ζ)) :
    let L := Real.log (H : ℝ)
    let z := Real.exp (L ^ ζ)
    let P := markSet H k lam
    let isProdCard := fun (m c : ℕ) =>
      ∃ S : Fin k → Finset ℕ, (∀ i, S i ∈ (P i).powersetCard m) ∧
        c = ∏ i, ∏ p ∈ S i, p
    c₀ ∣ x → c ∣ x → isProdCard (J + 1) c₀ → isProdCard (J + 1) c →
      (x / c₀ = 1 ∨ z < ((x / c₀).minFac : ℝ)) → c = c₀ := by
  intro L z P isProdCard hc₀_dvd hc_dvd hc₀_pc hc_pc hm₀
  obtain ⟨hsq0, _, hcard0, _, _⟩ := prodCard_props hdisj hk hlam hle hc₀_pc
  obtain ⟨hsq, _, hcard, hpf_c, _⟩ := prodCard_props hdisj hk hlam hle hc_pc
  have hc_lt_z : ∀ p : ℕ, p.Prime → p ∣ c → (p : ℝ) < z := by
    intro p hp hpc
    rcases hpf_c p hp hpc with ⟨i, hpP⟩
    exact hz i p hpP
  have hcop : Nat.Coprime c (x / c₀) := coprime_of_lt_z_rough hc_lt_z hm₀
  have hc_dvd_c₀ : c ∣ c₀ := by
    have hmul : c ∣ c₀ * (x / c₀) := by rwa [Nat.mul_div_cancel' hc₀_dvd]
    exact hcop.dvd_of_dvd_mul_right hmul
  have hsub_pf : c.primeFactors ⊆ c₀.primeFactors := by
    intro p hp
    rcases Nat.mem_primeFactors.mp hp with ⟨hp_pr, hp_c, _⟩
    exact Nat.mem_primeFactors.mpr ⟨hp_pr, dvd_trans hp_c hc_dvd_c₀, hsq0.ne_zero⟩
  have hpf_eq : c.primeFactors = c₀.primeFactors :=
    Finset.eq_of_subset_of_card_le hsub_pf (by rw [hcard, hcard0])
  rcases hc_dvd_c₀ with ⟨q, hq⟩
  have hq1 : q = 1 := by
    by_contra hq_ne
    have hq0 : q ≠ 0 := by intro h0; rw [h0, mul_zero] at hq; exact hsq0.ne_zero hq
    set p := q.minFac
    have hp_pr : p.Prime := Nat.minFac_prime hq_ne
    have hp_q : p ∣ q := Nat.minFac_dvd q
    have hp_c₀ : p ∈ c₀.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp_pr, hq ▸ dvd_mul_of_dvd_right hp_q c, hsq0.ne_zero⟩
    rw [← hpf_eq] at hp_c₀
    have hp_c : p ∣ c := (Nat.mem_primeFactors.mp hp_c₀).2.1
    have hpsq : p * p ∣ c₀ := by rw [hq]; exact mul_dvd_mul hp_c hp_q
    exact hp_pr.ne_one (Nat.isUnit_iff.mp (hsq0 p hpsq))
  rw [hq, hq1, mul_one]

open Classical in

open Classical in
lemma sum_normSqF_le
    {H k J M N₀ M₁ M₂ N₁ N₂ Y D : ℕ} {ζ C_β : ℝ} {lam : ℕ → ℝ}
    (hH : 4 ≤ H) (hk : 1 ≤ k) (_hCβ : 0 < C_β)
    (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (markSet H k lam i) (markSet H k lam j))
    (hlam : 0 < lam 1) (hle : ∀ i : Fin k, lam 1 ≤ lam ((i : ℕ) + 1))
    (hM1 : M ≤ M₁) (hM2 : M₂ ≤ 2 * M)
    (hN01 : N₀ ≤ N₁) (hN2 : N₂ ≤ 2 * N₀)
    (_hY1 : 1 ≤ Y) (_hD1 : 1 ≤ D)
    (hV_pos : 0 < Vmass H k lam)
    {α β : ℕ → ℂ} (hα : ∀ m, ‖α m‖ ≤ (Real.log (H : ℝ)) ^ (C_β / 2))
    (hβ : ∀ n, ‖β n‖ ≤ (Real.log (H : ℝ)) ^ (C_β / 2)) :
    let L := Real.log (H : ℝ)
    let z := Real.exp (L ^ ζ)
    let P := markSet H k lam
    let V := Vmass H k lam
    let isProdCard := fun (m c : ℕ) =>
      ∃ S : Fin k → Finset ℕ, (∀ i, S i ∈ (P i).powersetCard m) ∧
        c = ∏ i, ∏ p ∈ S i, p
    let I_M := (Finset.Ioc M₁ M₂).filter
      (fun m => (m = 1 ∨ z < (m.minFac : ℝ)) ∧ Nat.Coprime m H)
    let I_N := Finset.Ioc N₁ N₂
    let κ_J : ℝ := ((Nat.factorial (J + 1) : ℝ) ^ k) / (V ^ (J + 1))
    let B_D := Finset.Icc (D * Y * M) (16 * D * Y * M) ×ˢ Finset.Icc N₀ (2 * N₀)
    let inFiber := fun (g : ℕ) (v : ℕ × ℕ) =>
      (H : ℤ) ∣ (v.2 : ℤ) - (g : ℤ) * (v.1 : ℤ) ∧
        Int.gcd (v.1 : ℤ) (((v.2 : ℤ) - (g : ℤ) * (v.1 : ℤ)) / (H : ℤ)) = 1
    let S_fiber := fun (g : ℕ) =>
      (B_D.filter (inFiber g)).biUnion (fun v =>
        (v.1.divisors.filter (fun c => c ≤ 8 * D * Y ∧ isProdCard (J + 1) c)).image
          (fun c => (v, c)))
    let f_D := fun (u : (ℕ × ℕ) × ℕ) =>
      if (u.1.1 / u.2) ∈ I_M ∧ u.1.2 ∈ I_N then
        star (α (u.1.1 / u.2)) * β u.1.2
      else 0
    ∑ g ∈ Finset.range H, (κ_J * ∑ u ∈ S_fiber g, ‖f_D u‖ ^ 2) ≤
      8 * (D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ) * L ^ (2 * C_β) := by
  intro L z P V isProdCard I_M I_N κ_J B_D inFiber S_fiber f_D
  have hL : (1 : ℝ) < L := one_lt_log_of_four_le hH
  have hLpos : (0 : ℝ) < L := by linarith
  have hL2β : (L ^ C_β) ^ 2 = L ^ (2 * C_β) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; push_cast; ring_nf
  have hκ_nn : 0 ≤ κ_J := div_nonneg (pow_nonneg (Nat.cast_nonneg _) k) (pow_nonneg hV_pos.le _)
  let C_set := (Finset.Icc 1 (8 * D * Y)).filter (isProdCard (J + 1))
  let Active := (Finset.range H).sigma fun g =>
    (S_fiber g).filter (fun u => (u.1.1 / u.2) ∈ I_M ∧ u.1.2 ∈ I_N)
  have hsum_le_card :
      ∑ g ∈ Finset.range H, ∑ u ∈ S_fiber g, ‖f_D u‖ ^ 2 ≤
        (Active.card : ℝ) * L ^ (2 * C_β) := by
    have hsplit : ∀ g ∈ Finset.range H,
        ∑ u ∈ S_fiber g, ‖f_D u‖ ^ 2 ≤
          (((S_fiber g).filter (fun u => (u.1.1 / u.2) ∈ I_M ∧ u.1.2 ∈ I_N)).card : ℝ) * L ^ (2 * C_β) := by
      intro g _
      rw [← Finset.sum_filter_add_sum_filter_not (S_fiber g) (fun u => (u.1.1 / u.2) ∈ I_M ∧ u.1.2 ∈ I_N)]
      have hzero : ∑ u ∈ (S_fiber g).filter (fun u => ¬ ((u.1.1 / u.2) ∈ I_M ∧ u.1.2 ∈ I_N)),
          ‖f_D u‖ ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun u hu => ?_
        have hnot := (Finset.mem_filter.mp hu).2
        dsimp only [f_D]
        simp only [hnot, ↓reduceIte, norm_zero, sq, mul_zero]
      rw [hzero, add_zero]
      calc ∑ u ∈ (S_fiber g).filter (fun u => (u.1.1 / u.2) ∈ I_M ∧ u.1.2 ∈ I_N), ‖f_D u‖ ^ 2
          ≤ ∑ _u ∈ (S_fiber g).filter (fun u => (u.1.1 / u.2) ∈ I_M ∧ u.1.2 ∈ I_N), L ^ (2 * C_β) := by
            refine Finset.sum_le_sum fun u hu => ?_
            have hcond := (Finset.mem_filter.mp hu).2
            dsimp only [f_D]
            simp only [hcond.1, hcond.2, and_self, ↓reduceIte, norm_mul, norm_star]
            have h1 : ‖α (u.1.1 / u.2)‖ * ‖β u.1.2‖ ≤ L ^ C_β := by
              have h0 := mul_le_mul (hα (u.1.1 / u.2)) (hβ u.1.2) (norm_nonneg _)
                (Real.rpow_nonneg hLpos.le _)
              refine h0.trans (le_of_eq ?_)
              rw [← Real.rpow_add hLpos]; congr 1; ring
            calc (‖α (u.1.1 / u.2)‖ * ‖β u.1.2‖) ^ 2
                ≤ (L ^ C_β) ^ 2 := pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) h1 2
              _ = L ^ (2 * C_β) := hL2β
        _ = (((S_fiber g).filter (fun u => (u.1.1 / u.2) ∈ I_M ∧ u.1.2 ∈ I_N)).card : ℝ) * L ^ (2 * C_β) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    calc ∑ g ∈ Finset.range H, ∑ u ∈ S_fiber g, ‖f_D u‖ ^ 2
        ≤ ∑ g ∈ Finset.range H,
            (((S_fiber g).filter (fun u => (u.1.1 / u.2) ∈ I_M ∧ u.1.2 ∈ I_N)).card : ℝ) * L ^ (2 * C_β) :=
          Finset.sum_le_sum hsplit
      _ = (∑ g ∈ Finset.range H,
            (((S_fiber g).filter (fun u => (u.1.1 / u.2) ∈ I_M ∧ u.1.2 ∈ I_N)).card : ℝ)) * L ^ (2 * C_β) :=
          (Finset.sum_mul _ _ _).symm
      _ = (Active.card : ℝ) * L ^ (2 * C_β) := by
          dsimp only [Active]; rw [Finset.card_sigma, Nat.cast_sum]
  -- Inject Active into C_set ×ˢ (I_M ×ˢ I_N)
  have hActive_card : Active.card ≤ C_set.card * (I_M.card * I_N.card) := by
    rw [← Finset.card_product, ← Finset.card_product]
    refine Finset.card_le_card_of_injOn (fun x => (x.2.2, (x.2.1.1 / x.2.2, x.2.1.2))) ?_ ?_
    · intro x hx
      rcases Finset.mem_sigma.mp hx with ⟨_, hu_filt⟩
      rcases Finset.mem_filter.mp hu_filt with ⟨hu_S, hm_in, hn_in⟩
      rcases Finset.mem_biUnion.mp hu_S with ⟨v, _, hu_img⟩
      rcases Finset.mem_image.mp hu_img with ⟨c, hc_filt, hvc⟩
      rcases Finset.mem_filter.mp hc_filt with ⟨hc_div, hc_le, hc_pc⟩
      have hc_pos : 1 ≤ c := Nat.pos_of_mem_divisors hc_div
      have hxu : x.2 = (v, c) := hvc.symm
      dsimp only
      rw [hxu]
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hc_pos, hc_le⟩, hc_pc⟩,
        Finset.mem_product.mpr ⟨by simpa [hxu] using hm_in, by simpa [hxu] using hn_in⟩⟩
    · intro x hx y hy hxy
      have hc_eq : x.2.2 = y.2.2 := congrArg Prod.fst hxy
      have hm_eq : x.2.1.1 / x.2.2 = y.2.1.1 / y.2.2 := congrArg (fun p => p.2.1) hxy
      have hv2_eq : x.2.1.2 = y.2.1.2 := congrArg (fun p => p.2.2) hxy
      rcases Finset.mem_sigma.mp hx with ⟨hxα, hxu_filt⟩
      rcases Finset.mem_sigma.mp hy with ⟨hyα, hyu_filt⟩
      rcases Finset.mem_filter.mp hxu_filt with ⟨hxu_S, hxm_in, _⟩
      rcases Finset.mem_filter.mp hyu_filt with ⟨hyu_S, _, _⟩
      rcases Finset.mem_biUnion.mp hxu_S with ⟨vx, hvx_fib, hvx_img⟩
      rcases Finset.mem_biUnion.mp hyu_S with ⟨vy, hvy_fib, hvy_img⟩
      rcases Finset.mem_image.mp hvx_img with ⟨cx, hcx_filt, hvx_eq⟩
      rcases Finset.mem_image.mp hvy_img with ⟨cy, hcy_filt, hvy_eq⟩
      have hcx_dvd : x.2.2 ∣ x.2.1.1 := by
        rw [← hvx_eq]; exact Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hcx_filt).1
      have hcy_dvd : y.2.2 ∣ y.2.1.1 := by
        rw [← hvy_eq]; exact Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hcy_filt).1
      have hv1_eq : x.2.1.1 = y.2.1.1 := by
        calc x.2.1.1 = x.2.2 * (x.2.1.1 / x.2.2) := (Nat.mul_div_cancel' hcx_dvd).symm
          _ = y.2.2 * (y.2.1.1 / y.2.2) := by rw [hm_eq, hc_eq]
          _ = y.2.1.1 := Nat.mul_div_cancel' hcy_dvd
      have hu_eq : x.2 = y.2 := Prod.ext (Prod.ext hv1_eq hv2_eq) hc_eq
      -- Unique g ∈ range H because Nat.Coprime x.2.1.1 H
      have hcop_cxH : Nat.Coprime x.2.2 H := by
        have hpc := (Finset.mem_filter.mp hcx_filt).2.2
        rw [← hvx_eq]
        exact (prodCard_props hdisj hk hlam hle hpc).2.1
      have hcop_mH : Nat.Coprime (x.2.1.1 / x.2.2) H := (Finset.mem_filter.mp hxm_in).2.2
      have hcop_v1H : Nat.Coprime x.2.1.1 H := by
        rw [← Nat.mul_div_cancel' hcx_dvd]
        exact hcop_cxH.mul_left hcop_mH
      have hdvd_x : (H : ℤ) ∣ (x.2.1.2 : ℤ) - (x.1 : ℤ) * (x.2.1.1 : ℤ) := by
        have h := (Finset.mem_filter.mp hvx_fib).2.1
        have h1 : x.2.1 = vx := by rw [← hvx_eq]
        rwa [h1]
      have hdvd_y : (H : ℤ) ∣ (x.2.1.2 : ℤ) - (y.1 : ℤ) * (x.2.1.1 : ℤ) := by
        have h := (Finset.mem_filter.mp hvy_fib).2.1
        have h1 : y.2.1 = vy := by rw [← hvy_eq]
        rw [hv1_eq, hv2_eq, h1]; exact h
      have hdvd_diff : (H : ℤ) ∣ ((y.1 : ℤ) - (x.1 : ℤ)) * (x.2.1.1 : ℤ) := by
        have hsub := dvd_sub hdvd_x hdvd_y
        convert hsub using 1; ring
      have hcop_z : IsCoprime (H : ℤ) (x.2.1.1 : ℤ) :=
        Nat.isCoprime_iff_coprime.mpr hcop_v1H.symm
      have hdvd_α : (H : ℤ) ∣ (y.1 : ℤ) - (x.1 : ℤ) := hcop_z.dvd_of_dvd_mul_right hdvd_diff
      have hxlt : x.1 < H := Finset.mem_range.mp hxα
      have hylt : y.1 < H := Finset.mem_range.mp hyα
      have hα_eq : x.1 = y.1 := by
        rcases hdvd_α with ⟨k', hk'⟩
        have hk0 : k' = 0 := by nlinarith only [hk', hxlt, hylt]
        rw [hk0, mul_zero] at hk'
        omega
      cases x; cases y; simp only at hα_eq hu_eq; subst hα_eq; subst hu_eq; rfl
  have hIM_card : I_M.card ≤ M := by
    calc I_M.card ≤ (Finset.Ioc M₁ M₂).card := Finset.card_filter_le _ _
      _ = M₂ - M₁ := Nat.card_Ioc M₁ M₂
      _ ≤ M := by omega
  have hIN_card : I_N.card ≤ N₀ := by
    rw [Nat.card_Ioc]; omega
  have hCset_card : (C_set.card : ℝ) ≤ 8 * (D : ℝ) * (Y : ℝ) * ∑ c ∈ C_set, (1 : ℝ) / (c : ℝ) := by
    rw [Finset.mul_sum]
    calc (C_set.card : ℝ) = ∑ _c ∈ C_set, (1 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ ∑ c ∈ C_set, 8 * (D : ℝ) * (Y : ℝ) * ((1 : ℝ) / (c : ℝ)) := by
          refine Finset.sum_le_sum fun c hc => ?_
          rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hc).1 with ⟨hc1, hcle⟩
          have hcpos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
          have hcle_r : (c : ℝ) ≤ 8 * (D : ℝ) * (Y : ℝ) := by exact_mod_cast hcle
          rw [mul_one_div, one_le_div hcpos]
          exact hcle_r
  have hκ_sum : κ_J * ∑ c ∈ C_set, (1 : ℝ) / (c : ℝ) ≤ 1 := by
    have hinv := prodCard_sum_inv_le (m := J + 1) (M := 8 * D * Y) hdisj
    have hVpow_pos : 0 < V ^ (J + 1) := pow_pos hV_pos _
    dsimp only [κ_J, C_set]
    rw [div_mul_eq_mul_div, div_le_one hVpow_pos]
    exact hinv
  have hActive_r : (Active.card : ℝ) ≤ (C_set.card : ℝ) * ((M : ℝ) * (N₀ : ℝ)) := by
    have h1 : Active.card ≤ C_set.card * (M * N₀) :=
      hActive_card.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul hIM_card hIN_card))
    exact_mod_cast h1
  have hL2β_nn : 0 ≤ L ^ (2 * C_β) := Real.rpow_nonneg hLpos.le _
  have hMN_nn : 0 ≤ (M : ℝ) * (N₀ : ℝ) := mul_nonneg (Nat.cast_nonneg M) (Nat.cast_nonneg N₀)
  have hDY_nn : 0 ≤ 8 * (D : ℝ) * (Y : ℝ) := mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg D)) (Nat.cast_nonneg Y)
  rw [← Finset.mul_sum]
  calc κ_J * ∑ g ∈ Finset.range H, ∑ u ∈ S_fiber g, ‖f_D u‖ ^ 2
      ≤ κ_J * ((Active.card : ℝ) * L ^ (2 * C_β)) := mul_le_mul_of_nonneg_left hsum_le_card hκ_nn
    _ ≤ κ_J * (((C_set.card : ℝ) * ((M : ℝ) * (N₀ : ℝ))) * L ^ (2 * C_β)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hActive_r hL2β_nn) hκ_nn
    _ ≤ κ_J * (((8 * (D : ℝ) * (Y : ℝ) * ∑ c ∈ C_set, (1 : ℝ) / (c : ℝ)) * ((M : ℝ) * (N₀ : ℝ))) * L ^ (2 * C_β)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCset_card hMN_nn) hL2β_nn) hκ_nn
    _ = (κ_J * ∑ c ∈ C_set, (1 : ℝ) / (c : ℝ)) * (8 * (D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ) * L ^ (2 * C_β)) := by ring
    _ ≤ 1 * (8 * (D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ) * L ^ (2 * C_β)) :=
        mul_le_mul_of_nonneg_right hκ_sum
          (mul_nonneg (mul_nonneg (mul_nonneg hDY_nn (Nat.cast_nonneg M)) (Nat.cast_nonneg N₀)) hL2β_nn)
    _ = 8 * (D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ) * L ^ (2 * C_β) := one_mul _

open Classical in
lemma pairA_D_le_of_TR
    {H k J m_exp M N₀ M₁ M₂ N₁ N₂ Y D : ℕ} {ζ C_β : ℝ} {lam : ℕ → ℝ}
    (hH : 4 ≤ H) (hk : 1 ≤ k) (hCβ : 0 < C_β)
    {η : ℝ → ℝ}
    (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (markSet H k lam i) (markSet H k lam j))
    (hlam : 0 < lam 1) (hle : ∀ i : Fin k, lam 1 ≤ lam ((i : ℕ) + 1))
    (hM : 1 ≤ M) (hN₀ : 1 ≤ N₀)
    (hM1 : M ≤ M₁) (hM2 : M₂ ≤ 2 * M) (hN01 : N₀ ≤ N₁) (hN2 : N₂ ≤ 2 * N₀)
    (hMN : M * N₀ < H) (hY1 : 1 ≤ Y) (hD1 : 1 ≤ D)
    (hz : ∀ i : Fin k, ∀ p ∈ markSet H k lam i,
      (p : ℝ) < Real.exp ((Real.log (H : ℝ)) ^ ζ))
    (hV_pos : 0 < Vmass H k lam)
    {α β : ℕ → ℂ} (hα : ∀ m, ‖α m‖ ≤ (Real.log (H : ℝ)) ^ (C_β / 2))
    (hβ : ∀ n, ‖β n‖ ≤ (Real.log (H : ℝ)) ^ (C_β / 2))
    {H_min : ℤ → ℕ → ℕ → ℂ} (hHmin_symm : ∀ t a b, H_min (-t) b a = star (H_min t a b))
    (goodState : ℕ → ℝ → Prop) [∀ c r, Decidable (goodState c r)] (r_fib : ℕ → (ℕ × ℕ) → ℝ) :
    let L := Real.log (H : ℝ)
    let z := Real.exp (L ^ ζ)
    let R := 2 ^ m_exp
    let P := markSet H k lam
    let V := Vmass H k lam
    let isProdCard := fun (m c : ℕ) =>
      ∃ S : Fin k → Finset ℕ, (∀ i, S i ∈ (P i).powersetCard m) ∧
        c = ∏ i, ∏ p ∈ S i, p
    let A_Y := AY H k lam Y
    let I_M := (Finset.Ioc M₁ M₂).filter
      (fun m => (m = 1 ∨ z < (m.minFac : ℝ)) ∧ Nat.Coprime m H)
    let I_N := Finset.Ioc N₁ N₂
    let κ_J : ℝ := ((Nat.factorial (J + 1) : ℝ) ^ k) / (V ^ (J + 1))
    let B_D := Finset.Icc (D * Y * M) (16 * D * Y * M) ×ˢ Finset.Icc N₀ (2 * N₀)
    let inFiber := fun (g : ℕ) (v : ℕ × ℕ) =>
      (H : ℤ) ∣ (v.2 : ℤ) - (g : ℤ) * (v.1 : ℤ) ∧
        Int.gcd (v.1 : ℤ) (((v.2 : ℤ) - (g : ℤ) * (v.1 : ℤ)) / (H : ℤ)) = 1
    let S_fiber := fun (g : ℕ) =>
      (B_D.filter (inFiber g)).biUnion (fun v =>
        (v.1.divisors.filter (fun c => c ≤ 8 * D * Y ∧ isProdCard (J + 1) c)).image
          (fun c => (v, c)))
    let K_T := fun (u u' : (ℕ × ℕ) × ℕ) =>
      let d := Nat.gcd u.2 u'.2
      let b := u.2 / d
      let a := u'.2 / d
      let detv : ℤ := (u.1.1 : ℤ) * (u'.1.2 : ℤ) - (u.1.2 : ℤ) * (u'.1.1 : ℤ)
      if b ∈ A_Y ∧ a ∈ A_Y ∧ D ≤ d ∧ d < 2 * D ∧ (d : ℤ) ∣ detv then
        (((1 : ℝ) / (((J + 1 : ℝ) ^ k) * V) * ((D : ℝ) / (d : ℝ)) *
          η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ))) : ℂ) *
          H_min (detv / (d : ℤ)) a b
      else 0
    let K_A := fun (g : ℕ) (u u' : (ℕ × ℕ) × ℕ) =>
      if goodState u.2 (r_fib g u.1) ∧ goodState u'.2 (r_fib g u'.1) then K_T u u' else 0
    let f_D := fun (u : (ℕ × ℕ) × ℕ) =>
      if (u.1.1 / u.2) ∈ I_M ∧ u.1.2 ∈ I_N then
        star (α (u.1.1 / u.2)) * β u.1.2
      else 0
    let pairA : ℂ :=
      ∑ g ∈ Finset.range H, (κ_J : ℂ) *
        ∑ u ∈ S_fiber g, ∑ u' ∈ S_fiber g, star (f_D u) * K_A g u u' * f_D u'
    let A_pow : ℕ → ℕ → ((ℕ × ℕ) × ℕ) → ((ℕ × ℕ) × ℕ) → ℂ := fun g m =>
      Nat.rec
        (fun u u' => if u = u' then (1 : ℂ) else 0)
        (fun _ prev u u' => ∑ w ∈ S_fiber g, K_A g u w * prev w u')
        m
    let T_R : ℂ :=
      ∑ g ∈ Finset.range H, ∑ v ∈ B_D.filter (inFiber g), (κ_J : ℂ) *
        ∑ c ∈ v.1.divisors.filter (fun c => c ≤ 8 * D * Y ∧ isProdCard (J + 1) c),
          ∑ c' ∈ v.1.divisors.filter (fun c => c ≤ 8 * D * Y ∧ isProdCard (J + 1) c),
            A_pow g (2 * R) (v, c) (v, c')
    ‖pairA‖ ≤
      1040 * ((D : ℝ) * (Y : ℝ)) ^ (1 / (2 * (R : ℝ))) * L ^ (2 * C_β) *
        ((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)) *
        (‖T_R‖ / ((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ))) ^ (1 / (2 * (R : ℝ))) := by
  intro L z R P V isProdCard A_Y I_M I_N κ_J B_D inFiber S_fiber
    K_T K_A f_D pairA A_pow T_R
  have hL : (1 : ℝ) < L := one_lt_log_of_four_le hH
  have hLpos : (0 : ℝ) < L := by linarith
  have hL2β_eq : (L ^ C_β) ^ 2 = L ^ (2 * C_β) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; push_cast; ring_nf
  have hL2β_nn : 0 ≤ L ^ (2 * C_β) := Real.rpow_nonneg hLpos.le _
  have hκ_nn : 0 ≤ κ_J := div_nonneg (pow_nonneg (Nat.cast_nonneg _) k) (pow_nonneg hV_pos.le _)
  have hR_ge1 : 1 ≤ R := Nat.one_le_pow m_exp 2 (by norm_num)
  have h2R_pos : (0 : ℝ) < 2 * (R : ℝ) := by positivity
  set θ : ℝ := 1 / (2 * (R : ℝ))
  have hθ_pos : 0 < θ := div_pos zero_lt_one h2R_pos
  have hθ_le1 : θ ≤ 1 := by
    dsimp only [θ]
    rw [div_le_one h2R_pos]
    have : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge1
    linarith
  have h1mθ_nn : 0 ≤ 1 - θ := by linarith only [hθ_le1]
  have hDY_pos : (0 : ℝ) < (D : ℝ) * (Y : ℝ) := by positivity
  set X : ℝ := (D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)
  have hX_pos : 0 < X := by dsimp only [X]; positivity
  -- Helper: sum over S_fiber g = ∑ v ∈ B_D.filter (inFiber g), ∑ c ∈ C_v v
  let C_v := fun (v : ℕ × ℕ) => v.1.divisors.filter (fun c => c ≤ 8 * D * Y ∧ isProdCard (J + 1) c)
  have hsum_Sfiber : ∀ (g : ℕ) (Fg : ((ℕ × ℕ) × ℕ) → ℂ),
      ∑ u ∈ S_fiber g, Fg u = ∑ v ∈ B_D.filter (inFiber g), ∑ c ∈ C_v v, Fg (v, c) := by
    intro g Fg
    dsimp only [S_fiber]
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun v _ => Finset.sum_image fun c₁ _ c₂ _ h => congrArg Prod.snd h
    · intro v₁ _ v₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      rcases Finset.mem_image.mp hu1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hu2 with ⟨_, _, heq⟩
      exact hne (congrArg Prod.fst heq).symm
  -- Unique-c fiber collapsing: f_D (v, c) = f_vec v for all c ∈ C_v v
  let f_vec : ℕ × ℕ → ℂ := fun v =>
    if h : ∃ c ∈ C_v v, (v.1 / c) ∈ I_M ∧ v.2 ∈ I_N then
      star (α (v.1 / h.choose)) * β v.2
    else 0
  have hfD_eq_fvec : ∀ (v : ℕ × ℕ) (c : ℕ), c ∈ C_v v → f_D (v, c) = f_vec v := by
    intro v c hc
    dsimp only [f_D, f_vec]
    split_ifs with h1 h2 h3
    · have hch_mem : h2.choose ∈ C_v v := h2.choose_spec.1
      have hch_IM : v.1 / h2.choose ∈ I_M := h2.choose_spec.2.1
      have hc_eq : c = h2.choose :=
        unique_c_in_fiber_of_rough hk hdisj hlam hle hz
          (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hch_mem).1)
          (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hc).1)
          (Finset.mem_filter.mp hch_mem).2.2
          (Finset.mem_filter.mp hc).2.2
          (Finset.mem_filter.mp hch_IM).2.1
      rw [hc_eq]
    · exact absurd ⟨c, hc, h1⟩ h2
    · have hch_mem : h3.choose ∈ C_v v := h3.choose_spec.1
      have hch_IM : v.1 / h3.choose ∈ I_M := h3.choose_spec.2.1
      have hch_IN : v.2 ∈ I_N := h3.choose_spec.2.2
      have hc_eq : c = h3.choose :=
        unique_c_in_fiber_of_rough hk hdisj hlam hle hz
          (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hch_mem).1)
          (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hc).1)
          (Finset.mem_filter.mp hch_mem).2.2
          (Finset.mem_filter.mp hc).2.2
          (Finset.mem_filter.mp hch_IM).2.1
      exact absurd ⟨hc_eq.symm ▸ hch_IM, hch_IN⟩ h1
    · rfl
  have hfvec_bd : ∀ v, ‖f_vec v‖ ≤ L ^ C_β := by
    intro v
    dsimp only [f_vec]
    split_ifs with h
    · rw [norm_mul, norm_star]
      have h0 := mul_le_mul (hα (v.1 / h.choose)) (hβ v.2) (norm_nonneg _)
        (Real.rpow_nonneg hLpos.le _)
      refine h0.trans (le_of_eq ?_)
      rw [← Real.rpow_add hLpos]; congr 1; ring
    · rw [norm_zero]; exact Real.rpow_nonneg hLpos.le _
  -- Per-fiber Hermitian spectral quantities
  let pair1 : ℕ → ℂ := fun g =>
    (κ_J : ℂ) * ∑ u ∈ S_fiber g, ∑ u' ∈ S_fiber g, star (f_D u) * K_A g u u' * f_D u'
  let normSqF : ℕ → ℝ := fun g => κ_J * ∑ u ∈ S_fiber g, ‖f_D u‖ ^ 2
  let normSqKR : ℕ → ℝ := fun g =>
    κ_J * ∑ w ∈ S_fiber g, ‖∑ u' ∈ S_fiber g, matPow (S_fiber g) (K_A g) R w u' * f_D u'‖ ^ 2
  let T_R_α : ℕ → ℝ := fun g =>
    ∑ v ∈ B_D.filter (inFiber g),
      κ_J * ∑ w ∈ S_fiber g, ‖∑ c ∈ C_v v, matPow (S_fiber g) (K_A g) R w (v, c)‖ ^ 2
  have hKA_herm : ∀ g u u', K_A g u' u = star (K_A g u u') :=
    fun g u u' => KA_herm hD1 hHmin_symm u u'
  -- Step 1: normSqKR g ≤ (1040 * D * Y * L^(2*C_β)) * T_R_α g
  have hnormSqKR_le : ∀ g, normSqKR g ≤ (1040 * (D : ℝ) * (Y : ℝ) * L ^ (2 * C_β)) * T_R_α g := by
    intro g
    have hF_card : ((B_D.filter (inFiber g)).card : ℝ) ≤ 1040 * (D : ℝ) * (Y : ℝ) := by
      exact_mod_cast fiber_box_card_le (α := g) (by omega : 1 ≤ H) hD1 hY1 hM hN₀ hMN
    have hper_w : ∀ w ∈ S_fiber g,
        ‖∑ u' ∈ S_fiber g, matPow (S_fiber g) (K_A g) R w u' * f_D u'‖ ^ 2 ≤
          (1040 * (D : ℝ) * (Y : ℝ) * L ^ (2 * C_β)) *
            ∑ v ∈ B_D.filter (inFiber g), ‖∑ c ∈ C_v v, matPow (S_fiber g) (K_A g) R w (v, c)‖ ^ 2 := by
      intro w _
      have hrew : ∑ u' ∈ S_fiber g, matPow (S_fiber g) (K_A g) R w u' * f_D u' =
          ∑ v ∈ B_D.filter (inFiber g), f_vec v * ∑ c ∈ C_v v, matPow (S_fiber g) (K_A g) R w (v, c) := by
        rw [hsum_Sfiber g]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c hc => ?_
        rw [hfD_eq_fvec v c hc, mul_comm]
      rw [hrew]
      have htri : ‖∑ v ∈ B_D.filter (inFiber g),
            f_vec v * ∑ c ∈ C_v v, matPow (S_fiber g) (K_A g) R w (v, c)‖ ≤
          ∑ v ∈ B_D.filter (inFiber g),
            ‖f_vec v‖ * ‖∑ c ∈ C_v v, matPow (S_fiber g) (K_A g) R w (v, c)‖ := by
        calc ‖∑ v ∈ B_D.filter (inFiber g), f_vec v * ∑ c ∈ C_v v, matPow (S_fiber g) (K_A g) R w (v, c)‖
            ≤ ∑ v ∈ B_D.filter (inFiber g), ‖f_vec v * ∑ c ∈ C_v v, matPow (S_fiber g) (K_A g) R w (v, c)‖ :=
              norm_sum_le _ _
          _ = _ := Finset.sum_congr rfl fun v _ => norm_mul _ _
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (B_D.filter (inFiber g))
        (fun v => ‖f_vec v‖) (fun v => ‖∑ c ∈ C_v v, matPow (S_fiber g) (K_A g) R w (v, c)‖)
      have hfsum : ∑ v ∈ B_D.filter (inFiber g), ‖f_vec v‖ ^ 2 ≤ 1040 * (D : ℝ) * (Y : ℝ) * L ^ (2 * C_β) := by
        calc ∑ v ∈ B_D.filter (inFiber g), ‖f_vec v‖ ^ 2
            ≤ ∑ _v ∈ B_D.filter (inFiber g), L ^ (2 * C_β) := Finset.sum_le_sum fun v _ => by
              rw [← hL2β_eq]; exact pow_le_pow_left₀ (norm_nonneg _) (hfvec_bd v) 2
          _ = ((B_D.filter (inFiber g)).card : ℝ) * L ^ (2 * C_β) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (1040 * (D : ℝ) * (Y : ℝ)) * L ^ (2 * C_β) := mul_le_mul_of_nonneg_right hF_card hL2β_nn
      calc ‖∑ v ∈ B_D.filter (inFiber g), f_vec v * ∑ c ∈ C_v v, matPow (S_fiber g) (K_A g) R w (v, c)‖ ^ 2
          ≤ (∑ v ∈ B_D.filter (inFiber g), ‖f_vec v‖ * ‖∑ c ∈ C_v v, matPow (S_fiber g) (K_A g) R w (v, c)‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) htri 2
        _ ≤ (∑ v ∈ B_D.filter (inFiber g), ‖f_vec v‖ ^ 2) *
              (∑ v ∈ B_D.filter (inFiber g), ‖∑ c ∈ C_v v, matPow (S_fiber g) (K_A g) R w (v, c)‖ ^ 2) := hcs
        _ ≤ (1040 * (D : ℝ) * (Y : ℝ) * L ^ (2 * C_β)) *
              ∑ v ∈ B_D.filter (inFiber g), ‖∑ c ∈ C_v v, matPow (S_fiber g) (K_A g) R w (v, c)‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hfsum (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    dsimp only [normSqKR, T_R_α]
    calc κ_J * ∑ w ∈ S_fiber g, ‖∑ u' ∈ S_fiber g, matPow (S_fiber g) (K_A g) R w u' * f_D u'‖ ^ 2
        ≤ κ_J * ∑ w ∈ S_fiber g, (1040 * (D : ℝ) * (Y : ℝ) * L ^ (2 * C_β)) *
            ∑ v ∈ B_D.filter (inFiber g), ‖∑ c ∈ C_v v, matPow (S_fiber g) (K_A g) R w (v, c)‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hper_w) hκ_nn
      _ = (1040 * (D : ℝ) * (Y : ℝ) * L ^ (2 * C_β)) *
            (κ_J * ∑ w ∈ S_fiber g, ∑ v ∈ B_D.filter (inFiber g),
              ‖∑ c ∈ C_v v, matPow (S_fiber g) (K_A g) R w (v, c)‖ ^ 2) := by
          rw [← Finset.mul_sum]; ring
      _ = (1040 * (D : ℝ) * (Y : ℝ) * L ^ (2 * C_β)) *
            ∑ v ∈ B_D.filter (inFiber g),
              κ_J * ∑ w ∈ S_fiber g, ‖∑ c ∈ C_v v, matPow (S_fiber g) (K_A g) R w (v, c)‖ ^ 2 := by
          congr 1; rw [Finset.sum_comm, Finset.mul_sum]
  -- Step 2: ((∑ g ∈ range H, T_R_α g : ℝ) : ℂ) = T_R, hence ∑ g, T_R_α g = ‖T_R‖
  have hTR_cast : ((∑ g ∈ Finset.range H, T_R_α g : ℝ) : ℂ) = T_R := by
    dsimp only [T_R_α, T_R]
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    let u_v : ((ℕ × ℕ) × ℕ) → ℂ := fun u => if u.1 = v then 1 else 0
    have happly_eq : ∀ w ∈ S_fiber g,
        ∑ u' ∈ S_fiber g, matPow (S_fiber g) (K_A g) R w u' * u_v u' =
          ∑ c ∈ C_v v, matPow (S_fiber g) (K_A g) R w (v, c) := by
      intro w _
      rw [hsum_Sfiber g]
      have hterm : ∀ v' ∈ B_D.filter (inFiber g),
          (∑ c ∈ C_v v', matPow (S_fiber g) (K_A g) R w (v', c) * u_v (v', c)) =
          if v' = v then ∑ c ∈ C_v v', matPow (S_fiber g) (K_A g) R w (v', c) else 0 := by
        intro v' _
        dsimp only [u_v]
        by_cases h : v' = v
        · simp only [h, ↓reduceIte, mul_one]
        · simp only [h, ↓reduceIte, mul_zero, Finset.sum_const_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (B_D.filter (inFiber g)) v _]
      simp only [hv, ↓reduceIte]
    have hnormSq_eq :
        ((κ_J * ∑ w ∈ S_fiber g, ‖∑ c ∈ C_v v, matPow (S_fiber g) (K_A g) R w (v, c)‖ ^ 2 : ℝ) : ℂ) =
        ((κ_J * ∑ w ∈ S_fiber g, ‖∑ u' ∈ S_fiber g, matPow (S_fiber g) (K_A g) R w u' * u_v u'‖ ^ 2 : ℝ) : ℂ) := by
      congr 2; refine Finset.sum_congr rfl fun w hw => by rw [happly_eq w hw]
    rw [hnormSq_eq, hermitian_normSq_applyK_eq (S_fiber g) (K_A g) (fun u _ u' _ => hKA_herm g u u') κ_J R u_v]
    congr 1
    rw [hsum_Sfiber g]
    have houter : ∀ v₁ ∈ B_D.filter (inFiber g),
        (∑ c ∈ C_v v₁, ∑ u' ∈ S_fiber g, star (u_v (v₁, c)) * matPow (S_fiber g) (K_A g) (2 * R) (v₁, c) u' * u_v u') =
        if v₁ = v then ∑ c ∈ C_v v₁, ∑ c' ∈ C_v v, matPow (S_fiber g) (K_A g) (2 * R) (v₁, c) (v, c') else 0 := by
      intro v₁ _
      by_cases h1 : v₁ = v
      · simp only [h1, ↓reduceIte]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [hsum_Sfiber g]
        have hinner : ∀ v₂ ∈ B_D.filter (inFiber g),
            (∑ c' ∈ C_v v₂, star (u_v (v, c)) * matPow (S_fiber g) (K_A g) (2 * R) (v, c) (v₂, c') * u_v (v₂, c')) =
            if v₂ = v then ∑ c' ∈ C_v v₂, matPow (S_fiber g) (K_A g) (2 * R) (v, c) (v₂, c') else 0 := by
          intro v₂ _
          dsimp only [u_v]
          by_cases h2 : v₂ = v
          · simp only [h2, ↓reduceIte, star_one, one_mul, mul_one]
          · simp only [h2, ↓reduceIte, mul_zero, Finset.sum_const_zero]
        rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' (B_D.filter (inFiber g)) v _]
        simp only [hv, ↓reduceIte]
      · simp only [h1, ↓reduceIte]
        refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun u' _ => ?_
        dsimp only [u_v]; simp only [h1, ↓reduceIte, star_zero, zero_mul]
    rw [Finset.sum_congr rfl houter, Finset.sum_ite_eq' (B_D.filter (inFiber g)) v _]
    simp only [hv, ↓reduceIte]
    have hpow_eq : matPow (S_fiber g) (K_A g) (2 * R) = A_pow g (2 * R) :=
      matPow_eq_natRec (S_fiber g) (K_A g) (2 * R)
    rw [hpow_eq]
  have hTR_nn : ∀ g, 0 ≤ T_R_α g := fun g =>
    Finset.sum_nonneg fun _ _ => mul_nonneg hκ_nn (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hTR_sum_eq : ∑ g ∈ Finset.range H, T_R_α g = ‖T_R‖ := by
    have hnn : 0 ≤ ∑ g ∈ Finset.range H, T_R_α g := Finset.sum_nonneg fun g _ => hTR_nn g
    rw [← hTR_cast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
  -- Step 3: Per-fiber spectral Hölder + cross-fiber Hölder over g ∈ range H
  have hper_α : ∀ g ∈ Finset.range H,
      ‖pair1 g‖ ≤ (1040 * (D : ℝ) * (Y : ℝ) * L ^ (2 * C_β)) ^ θ *
        ((normSqF g) ^ (1 - θ) * (T_R_α g) ^ θ) := by
    intro g _
    have hsp := hermitian_spectral_holder_pow2 (S_fiber g) (K_A g)
      (fun u _ u' _ => hKA_herm g u u') κ_J hκ_nn f_D m_exp
    have hnormF_nn : 0 ≤ normSqF g := mul_nonneg hκ_nn (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hnormKR_nn : 0 ≤ normSqKR g := mul_nonneg hκ_nn (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have h1 : (‖pair1 g‖ ^ (2 * R)) ^ θ ≤ (normSqF g ^ (2 * R - 1) * normSqKR g) ^ θ :=
      Real.rpow_le_rpow (pow_nonneg (norm_nonneg _) _) hsp hθ_pos.le
    have hlhs : (‖pair1 g‖ ^ (2 * R)) ^ θ = ‖pair1 g‖ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
      have hexp : ((2 * R : ℕ) : ℝ) * θ = 1 := by
        dsimp only [θ]; push_cast; field_simp [h2R_pos.ne']
      rw [hexp, Real.rpow_one]
    have hfac1 : (normSqF g ^ (2 * R - 1)) ^ θ = (normSqF g) ^ (1 - θ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnormF_nn]
      have hexp : ((2 * R - 1 : ℕ) : ℝ) * θ = 1 - θ := by
        have h2R1 : 1 ≤ 2 * R := by omega
        rw [Nat.cast_sub h2R1]
        dsimp only [θ]; push_cast; field_simp [h2R_pos.ne']
      rw [hexp]
    have hfac2 : (normSqKR g) ^ θ ≤ (1040 * (D : ℝ) * (Y : ℝ) * L ^ (2 * C_β)) ^ θ * (T_R_α g) ^ θ := by
      rw [← Real.mul_rpow (by positivity) (hTR_nn g)]
      exact Real.rpow_le_rpow hnormKR_nn (hnormSqKR_le g) hθ_pos.le
    rw [hlhs, Real.mul_rpow (pow_nonneg hnormF_nn _) hnormKR_nn, hfac1] at h1
    calc ‖pair1 g‖ ≤ (normSqF g) ^ (1 - θ) * (normSqKR g) ^ θ := h1
      _ ≤ (normSqF g) ^ (1 - θ) * ((1040 * (D : ℝ) * (Y : ℝ) * L ^ (2 * C_β)) ^ θ * (T_R_α g) ^ θ) :=
          mul_le_mul_of_nonneg_left hfac2 (Real.rpow_nonneg hnormF_nn _)
      _ = (1040 * (D : ℝ) * (Y : ℝ) * L ^ (2 * C_β)) ^ θ * ((normSqF g) ^ (1 - θ) * (T_R_α g) ^ θ) := by ring
  have hsumF_bd : ∑ g ∈ Finset.range H, normSqF g ≤ 1040 * X * L ^ (2 * C_β) := by
    have h8 := sum_normSqF_le (J := J) (ζ := ζ) (lam := lam) (C_β := C_β) (M₁ := M₁) (M₂ := M₂) (N₁ := N₁) (N₂ := N₂)
      hH hk hCβ hdisj hlam hle hM1 hM2 hN01 hN2 hY1 hD1 hV_pos hα hβ
    have hXL_nn : 0 ≤ X * L ^ (2 * C_β) := mul_nonneg hX_pos.le hL2β_nn
    refine h8.trans ?_
    dsimp only [X]; nlinarith only [hXL_nn]
  have hhold := holder_sum_rpow (Finset.range H) normSqF T_R_α
    (fun g _ => mul_nonneg hκ_nn (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    (fun g _ => hTR_nn g) hR_ge1
  have hsum_normF_nn : 0 ≤ ∑ g ∈ Finset.range H, normSqF g :=
    Finset.sum_nonneg fun _ _ => mul_nonneg hκ_nn (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hC1_nn : 0 ≤ (1040 * (D : ℝ) * (Y : ℝ) * L ^ (2 * C_β)) ^ θ :=
    Real.rpow_nonneg (by positivity) _
  -- Combine everything with exact exponent algebra
  calc ‖pairA‖ ≤ ∑ g ∈ Finset.range H, ‖pair1 g‖ := norm_sum_le _ _
    _ ≤ ∑ g ∈ Finset.range H, (1040 * (D : ℝ) * (Y : ℝ) * L ^ (2 * C_β)) ^ θ *
          ((normSqF g) ^ (1 - θ) * (T_R_α g) ^ θ) := Finset.sum_le_sum hper_α
    _ = (1040 * (D : ℝ) * (Y : ℝ) * L ^ (2 * C_β)) ^ θ *
          ∑ g ∈ Finset.range H, (normSqF g) ^ (1 - θ) * (T_R_α g) ^ θ := (Finset.mul_sum _ _ _).symm
    _ ≤ (1040 * (D : ℝ) * (Y : ℝ) * L ^ (2 * C_β)) ^ θ *
          ((∑ g ∈ Finset.range H, normSqF g) ^ (1 - θ) * (∑ g ∈ Finset.range H, T_R_α g) ^ θ) :=
        mul_le_mul_of_nonneg_left hhold hC1_nn
    _ ≤ (1040 * (D : ℝ) * (Y : ℝ) * L ^ (2 * C_β)) ^ θ *
          ((1040 * X * L ^ (2 * C_β)) ^ (1 - θ) * ‖T_R‖ ^ θ) := by
        rw [hTR_sum_eq]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hsum_normF_nn hsumF_bd h1mθ_nn)
            (Real.rpow_nonneg (norm_nonneg _) _)) hC1_nn
    _ = 1040 * ((D : ℝ) * (Y : ℝ)) ^ θ * L ^ (2 * C_β) * X * (‖T_R‖ / X) ^ θ := by
        have h1 : (1040 * (D : ℝ) * (Y : ℝ) * L ^ (2 * C_β)) ^ θ =
            (1040 : ℝ) ^ θ * ((D : ℝ) * (Y : ℝ)) ^ θ * (L ^ (2 * C_β)) ^ θ := by
          rw [show 1040 * (D : ℝ) * (Y : ℝ) * L ^ (2 * C_β) = (1040 * ((D : ℝ) * (Y : ℝ))) * L ^ (2 * C_β) by ring,
            Real.mul_rpow (by positivity) hL2β_nn, Real.mul_rpow (by norm_num) hDY_pos.le]
        have h2 : (1040 * X * L ^ (2 * C_β)) ^ (1 - θ) =
            (1040 : ℝ) ^ (1 - θ) * X ^ (1 - θ) * (L ^ (2 * C_β)) ^ (1 - θ) := by
          rw [Real.mul_rpow (by positivity) hL2β_nn, Real.mul_rpow (by norm_num) hX_pos.le]
        have h3 : (1040 : ℝ) ^ θ * (1040 : ℝ) ^ (1 - θ) = 1040 := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 1040), add_sub_cancel, Real.rpow_one]
        have h4 : (L ^ (2 * C_β)) ^ θ * (L ^ (2 * C_β)) ^ (1 - θ) = L ^ (2 * C_β) := by
          rw [← Real.rpow_add (Real.rpow_pos_of_pos hLpos _), add_sub_cancel, Real.rpow_one]
        have h5 : X ^ (1 - θ) * ‖T_R‖ ^ θ = X * (‖T_R‖ / X) ^ θ := by
          rw [Real.div_rpow (norm_nonneg _) hX_pos.le,
            Real.rpow_sub hX_pos, Real.rpow_one]
          field_simp [(Real.rpow_pos_of_pos hX_pos θ).ne']
        rw [h1, h2]
        calc (1040 : ℝ) ^ θ * ((D : ℝ) * (Y : ℝ)) ^ θ * (L ^ (2 * C_β)) ^ θ *
              ((1040 : ℝ) ^ (1 - θ) * X ^ (1 - θ) * (L ^ (2 * C_β)) ^ (1 - θ) * ‖T_R‖ ^ θ)
            = ((1040 : ℝ) ^ θ * (1040 : ℝ) ^ (1 - θ)) * ((D : ℝ) * (Y : ℝ)) ^ θ *
              ((L ^ (2 * C_β)) ^ θ * (L ^ (2 * C_β)) ^ (1 - θ)) * (X ^ (1 - θ) * ‖T_R‖ ^ θ) := by ring
          _ = 1040 * ((D : ℝ) * (Y : ℝ)) ^ θ * L ^ (2 * C_β) * (X * (‖T_R‖ / X) ^ θ) := by rw [h3, h4, h5]
          _ = _ := by ring


/-! ## 6. Main Stage-3 Conditional Reduction Theorem (`minor_arc_determinant_of_split`) -/


end KcThm26.MinRed
