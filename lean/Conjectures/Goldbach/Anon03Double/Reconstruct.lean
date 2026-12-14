import Conjectures.Goldbach.Anon03Double.Operator

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, ChowlaTypicalLiouvilleCancellation.
The determinant here is b(mn+h) minus a(rs+h). We identify the positive
energy with the plus-sign operator in MoebiusShiftedPrimesLargeShift.
-/

open Finset Complex
open scoped BigOperators Classical
noncomputable section
namespace ADouble.Min

set_option maxHeartbeats 800000 in
/-- Dyadic padding reconstruction `qf2_chowla`: connects `minorSum` to `∑ D_idx < D_cnt, ⟨fD, TD fD⟩ / D`
for ANY pool `P`, ANY `L ≥ 2`, and non-rough `β`! -/
lemma qf2_chowla {h k M N J_aux R_pow D_cnt Z : ℕ}
    (hh : 1 ≤ h) (hk : 1 ≤ k) (hM : 1 ≤ M) (hN : 1 ≤ N)
    (P : GoldbachQuasiRh.PrimePoolData k)
    (hV_eq : ∀ i : Fin k, P.V i = ∑ p ∈ P.pool i, (1 : ℝ) / (p : ℝ))
    (hPoolCopH : ∀ i : Fin k, ∀ p ∈ P.pool i, p.Coprime h)
    (α β : ℕ → ℂ) (j : ℤ) {A0 L Cα Cβ pMin Vmin : ℝ}
    (hL : 2 ≤ L) (hLA0 : 1 ≤ L ^ A0) (hCα : 0 ≤ Cα) (hCβ : 0 ≤ Cβ)
    (hpMin : 0 < pMin) (hVmin : 0 < Vmin)
    (hpool_le : ∀ i : Fin k, ∀ p ∈ P.pool i, p ≤ Z)
    (h5Y : 5 * (2 : ℝ) ^ j < (Z : ℝ))
    (hpMax_D : ∀ (S : (i : Fin k) → Finset ℕ),
      (∀ i : Fin k, S i ⊆ P.pool i ∧ (S i).card = J_aux) →
      ((∏ i : Fin k, ∏ p ∈ S i, p : ℕ) : ℝ) < (2 : ℝ) ^ D_cnt)
    (hlog2N : (Nat.log 2 (2 * N) : ℝ) ≤ 8 * L)
    (hp_ge : ∀ i : Fin k, ∀ p ∈ P.pool i, pMin ≤ (p : ℝ))
    (hV_ge : ∀ i : Fin k, Vmin ≤ P.V i)
    (hα_bd : ∀ m ∈ Ioc M (2 * M), ‖α m‖ ≤ Cα)
    (hβ_bd : ∀ n ∈ Ioc N (2 * N), ‖β n‖ ≤ Cβ)
    (hα : ∀ m ∈ Ioc M (2 * M), α m ≠ 0 → m.Coprime h ∧ ∀ p ∈ m.primeFactors, Z < p)
    (hβ : ∀ n ∈ Ioc N (2 * N), β n ≠ 0 → n.Coprime h) :
    let cfgOf : ℕ → GoldbachMod8b.Mod8bDynCfg := fun D_idx =>
      { x := 16, h := h, k := k, M := M, N := N, J_aux := J_aux, R_pow := R_pow, D_idx := D_idx,
        hx := le_rfl, hh := hh, hk := hk, hM := hM, hN := hN, P := P,
        hV_eq := hV_eq, hPoolCopH := hPoolCopH,
        j := j, A0 := A0, L := L, hL := hL,
        b := GoldbachMod8b.q4y, α := α, β := β }
    let Y : ℝ := (2 : ℝ) ^ j
    let Bdiv : ℝ := 4 * ((4 * ((M * N : ℕ) : ℝ) / Y) * (1 + Real.log ((4 * (M * N) : ℕ) : ℝ)) ^ 3 +
      ((4 * (M * N) : ℕ) : ℝ) ^ (3 / 4 : ℝ) * (1 + Real.log ((4 * (M * N) : ℕ) : ℝ)) ^ 2)
    let Bpair : ℝ := Cα ^ 2 * Cβ ^ 2 *
      (Bdiv + (8 * (L ^ A0) ^ 2 * L ^ A0 / Y) * (88 * ((M * N : ℕ) : ℝ) * (1 + Real.log ((4 * (M * N) : ℕ) : ℝ)) ^ 3))
    ‖minorSum P h M N α β j A0 L -
      ∑ D_idx ∈ range D_cnt,
        GoldbachQuasiRh.q2c (fun _ : (cfgOf D_idx).PhysState => (cfgOf D_idx).κ_J) (cfgOf D_idx).fD
          (GoldbachQuasiRh.q0k (fun _ : (cfgOf D_idx).PhysState => (cfgOf D_idx).κ_J) (cfgOf D_idx).TD (cfgOf D_idx).fD) /
          ((cfgOf D_idx).D : ℂ)‖ ≤
      16 * Y ^ 2 * ((((k * J_aux ^ 2 : ℕ) : ℝ) + ((k * J_aux : ℕ) : ℝ) * (2 * (k : ℝ) + 16 * L)) * (1 / (pMin * Vmin))) * Bpair +
      16 * Y ^ 2 * ((k : ℝ) / (pMin * Vmin)) * (Cα ^ 2 * Cβ ^ 2 * Bdiv) +
      11264 * ((k : ℝ) / (pMin * Vmin)) * ((M * N : ℕ) : ℝ) * Y * Cα ^ 2 * Cβ ^ 2 *
        ((L ^ A0) ^ 2 * L ^ A0) * (1 + Real.log ((4 * (M * N) : ℕ) : ℝ)) ^ 3 +
      45056 * (k : ℝ) * Cα ^ 2 * Cβ ^ 2 * ((M * N : ℕ) : ℝ) * Y *
        ((L ^ A0) ^ 2 * L ^ A0) * (1 + Real.log ((4 * (M * N) : ℕ) : ℝ)) ^ 3 / Real.sqrt pMin := by
  intro cfgOf Y Bdiv Bpair
  set V : ℝ := ∏ i : Fin k, P.V i
  have hY : 0 < Y := by dsimp [Y]; positivity
  have hV : 0 < V := Finset.prod_pos fun i _ => P.V_pos i
  have hBdiv_nn : 0 ≤ Bdiv := by
    have h1 : (1 : ℝ) ≤ ((4 * (M * N) : ℕ) : ℝ) := by exact_mod_cast (by nlinarith : 1 ≤ 4 * (M * N))
    have := Real.log_nonneg h1; dsimp [Bdiv]; positivity
  have hBpair_nn : 0 ≤ Bpair := by
    have h1 : (1 : ℝ) ≤ ((4 * (M * N) : ℕ) : ℝ) := by exact_mod_cast (by nlinarith : 1 ≤ 4 * (M * N))
    have := Real.log_nonneg h1; dsimp [Bpair]; positivity
  -- Step 1: Collapse ∑ D_idx ∈ range D_cnt using qk8_chowla + qdn P (a*b*n*s)
  have hsumD :
      (∑ D_idx ∈ range D_cnt,
        GoldbachQuasiRh.q2c (fun _ : (cfgOf D_idx).PhysState => (cfgOf D_idx).κ_J) (cfgOf D_idx).fD
          (GoldbachQuasiRh.q0k (fun _ : (cfgOf D_idx).PhysState => (cfgOf D_idx).κ_J) (cfgOf D_idx).TD (cfgOf D_idx).fD) /
          ((cfgOf D_idx).D : ℂ)) =
      (((V ^ (-2 : ℝ) : ℝ) : ℂ)) *
        ∑ ta : (i : Fin k) → GoldbachQuasiRh.q01 P i, ∑ tb : (i : Fin k) → GoldbachQuasiRh.q01 P i,
          let a := ∏ i : Fin k, (ta i).1; let b := ∏ i : Fin k, (tb i).1
          if a.Coprime b then
            ∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N), ∑ r ∈ Ioc M (2 * M), ∑ s ∈ Ioc N (2 * N),
              if b.Coprime s ∧ a.Coprime n then
                (GoldbachVaughan.jv j a : ℂ) * (GoldbachVaughan.jv j b : ℂ) *
                α m * star (α r) * β n * star (β s) *
                GoldbachMod8a.q4z h A0 L Y ((b * m * n : ℤ) - (a * r * s : ℤ)) (a : ℤ) (b : ℤ) *
                ((∑ tup : (i : Fin k) → Fin J_aux → GoldbachQuasiRh.q01 P i,
                  if (∀ i : Fin k, Function.Injective (fun l : Fin J_aux => (tup i l).1)) ∧
                      (∀ i : Fin k, ∀ l : Fin J_aux, ¬ ((tup i l).1 ∣ a * b * n * s)) then
                    ∏ i : Fin k, ∏ l : Fin J_aux, (1 : ℝ) / (((tup i l).1 : ℝ) * P.V i)
                  else 0 : ℝ) : ℂ)
              else 0
          else 0 := by
    have hper : ∀ D_idx ∈ range D_cnt,
        GoldbachQuasiRh.q2c (fun _ : (cfgOf D_idx).PhysState => (cfgOf D_idx).κ_J) (cfgOf D_idx).fD
          (GoldbachQuasiRh.q0k (fun _ : (cfgOf D_idx).PhysState => (cfgOf D_idx).κ_J) (cfgOf D_idx).TD (cfgOf D_idx).fD) /
          ((cfgOf D_idx).D : ℂ) =
        (((V ^ (-2 : ℝ) : ℝ) : ℂ)) *
          ∑ ta : (i : Fin k) → GoldbachQuasiRh.q01 P i, ∑ tb : (i : Fin k) → GoldbachQuasiRh.q01 P i,
            let a := ∏ i : Fin k, (ta i).1; let b := ∏ i : Fin k, (tb i).1
            if a.Coprime b then
              ∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N), ∑ r ∈ Ioc M (2 * M), ∑ s ∈ Ioc N (2 * N),
                if b.Coprime s ∧ a.Coprime n then
                  (GoldbachVaughan.jv j a : ℂ) * (GoldbachVaughan.jv j b : ℂ) *
                  α m * star (α r) * β n * star (β s) *
                  GoldbachMod8a.q4z h A0 L Y ((b * m * n : ℤ) - (a * r * s : ℤ)) (a : ℤ) (b : ℤ) *
                  ((((J_aux.factorial : ℝ) ^ k * V ^ (-(J_aux : ℝ))) *
                    ∑ S : (i : Fin k) → { S : Finset ℕ // S ∈ ((P.pool i).filter (fun p => ¬ (p ∣ a * b * n * s))).powersetCard J_aux },
                      if (2 : ℝ) ^ D_idx ≤ ((∏ i : Fin k, ∏ p ∈ (S i).1, p : ℕ) : ℝ) ∧
                          ((∏ i : Fin k, ∏ p ∈ (S i).1, p : ℕ) : ℝ) < 2 * (2 : ℝ) ^ D_idx then
                        (1 : ℝ) / ((∏ i : Fin k, ∏ p ∈ (S i).1, p : ℕ) : ℝ)
                      else 0 : ℝ) : ℂ)
                else 0
            else 0 := fun D_idx _ => by
      have h1 := qk8_chowla (cfgOf D_idx) hpool_le h5Y hα hβ
      simpa only [cfgOf, GoldbachMod8b.Mod8bDynCfg.V_tot, GoldbachMod8b.Mod8bDynCfg.D,
        GoldbachMod8b.Mod8bDynCfg.Y, GoldbachMod8b.qn7] using h1
    rw [sum_congr rfl hper, ← Finset.mul_sum]; congr 1
    rw [Finset.sum_comm]; refine sum_congr rfl fun ta _ => ?_
    rw [Finset.sum_comm]; refine sum_congr rfl fun tb _ => ?_
    set a := ∏ i : Fin k, (ta i).1; set b := ∏ i : Fin k, (tb i).1
    by_cases hab : a.Coprime b
    · simp_rw [if_pos hab]
      rw [Finset.sum_comm (s := range D_cnt)]; refine sum_congr rfl fun m _ => ?_
      rw [Finset.sum_comm (s := range D_cnt)]; refine sum_congr rfl fun n _ => ?_
      rw [Finset.sum_comm (s := range D_cnt)]; refine sum_congr rfl fun r _ => ?_
      rw [Finset.sum_comm (s := range D_cnt)]; refine sum_congr rfl fun s _ => ?_
      by_cases hsn : b.Coprime s ∧ a.Coprime n
      · simp_rw [if_pos hsn]
        rw [← Finset.mul_sum, ← Complex.ofReal_sum, ← Finset.mul_sum]; congr 2
        rw [Finset.sum_comm]
        have hpart :
            (∑ S : (i : Fin k) → { S : Finset ℕ // S ∈ ((P.pool i).filter (fun p => ¬ (p ∣ a * b * n * s))).powersetCard J_aux },
              ∑ D_idx ∈ range D_cnt,
                if (2 : ℝ) ^ D_idx ≤ ((∏ i : Fin k, ∏ p ∈ (S i).1, p : ℕ) : ℝ) ∧
                    ((∏ i : Fin k, ∏ p ∈ (S i).1, p : ℕ) : ℝ) < 2 * (2 : ℝ) ^ D_idx then
                  (1 : ℝ) / ((∏ i : Fin k, ∏ p ∈ (S i).1, p : ℕ) : ℝ) else 0) =
            ∑ S : (i : Fin k) → { S : Finset ℕ // S ∈ ((P.pool i).filter (fun p => ¬ (p ∣ a * b * n * s))).powersetCard J_aux },
              (1 : ℝ) / ((∏ i : Fin k, ∏ p ∈ (S i).1, p : ℕ) : ℝ) := by
          refine sum_congr rfl fun S _ => ?_
          set d := ∏ i : Fin k, ∏ p ∈ (S i).1, p
          have hd1 : 1 ≤ d := Finset.prod_pos fun i _ => Finset.prod_pos fun p hp =>
            (P.prime_mem i p (mem_filter.mp ((mem_powersetCard.mp (S i).2).1 hp)).1).pos
          have hd_lt : (d : ℝ) < (2 : ℝ) ^ D_cnt :=
            hpMax_D (fun i => (S i).1) fun i => ⟨(mem_powersetCard.mp (S i).2).1.trans (filter_subset _ _), (mem_powersetCard.mp (S i).2).2⟩
          let r0 : ℕ := Nat.log 2 d
          have hlo : (2 : ℝ) ^ r0 ≤ (d : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
          have hhi : (d : ℝ) < 2 * (2 : ℝ) ^ r0 := by
            have h1 : d < 2 ^ (r0 + 1) := Nat.lt_pow_succ_log_self (by norm_num) d
            have h2 : (d : ℝ) < (2 : ℝ) ^ (r0 + 1) := by exact_mod_cast h1
            rwa [pow_succ'] at h2
          have hr0_mem : r0 ∈ range D_cnt := by
            rw [mem_range]; by_contra hge; push Not at hge
            have : (2 : ℝ) ^ D_cnt ≤ (2 : ℝ) ^ r0 := pow_le_pow_right₀ (by norm_num) hge
            linarith
          rw [Finset.sum_eq_single r0]
          · rw [if_pos ⟨hlo, hhi⟩]
          · intro b0 _ hne; rw [if_neg]; rintro ⟨hlo', hhi'⟩
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have : 2 * (2 : ℝ) ^ b0 ≤ (2 : ℝ) ^ r0 := by rw [← pow_succ']; exact pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hlt)
              linarith
            · have : 2 * (2 : ℝ) ^ r0 ≤ (2 : ℝ) ^ b0 := by rw [← pow_succ']; exact pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hgt)
              linarith
          · intro hnm; exact absurd hr0_mem hnm
        rw [hpart]; exact GoldbachMod8b.qdn P (a * b * n * s)
      · simp [hsn]
    · simp [hab]
  -- Step 2: Bound ‖copMinorGood - ∑ D_idx, ...‖ via qnn + pair_q4z_bound
  have hpad :
      ‖copMinorGood P h M N α β j A0 L -
        ∑ D_idx ∈ range D_cnt,
          GoldbachQuasiRh.q2c (fun _ : (cfgOf D_idx).PhysState => (cfgOf D_idx).κ_J) (cfgOf D_idx).fD
            (GoldbachQuasiRh.q0k (fun _ : (cfgOf D_idx).PhysState => (cfgOf D_idx).κ_J) (cfgOf D_idx).TD (cfgOf D_idx).fD) /
            ((cfgOf D_idx).D : ℂ)‖ ≤
      16 * Y ^ 2 * ((((k * J_aux ^ 2 : ℕ) : ℝ) + ((k * J_aux : ℕ) : ℝ) * (2 * (k : ℝ) + 16 * L)) * (1 / (pMin * Vmin))) * Bpair := by
    rw [hsumD]; unfold copMinorGood; dsimp only
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hV.le _)]
    have hinj := GoldbachMod8b.q8a P
    have hrew :
        (∑ a ∈ prodSet P, ∑ b ∈ prodSet P, if a.Coprime b then
            ∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N), ∑ r ∈ Ioc M (2 * M), ∑ s ∈ Ioc N (2 * N),
              if b.Coprime s ∧ a.Coprime n then
                (GoldbachVaughan.jv j a : ℂ) * (GoldbachVaughan.jv j b : ℂ) * α m * star (α r) * β n * star (β s) *
                GoldbachMod8a.q4z h A0 L Y ((b * m * n : ℤ) - (a * r * s : ℤ)) (a : ℤ) (b : ℤ) else 0 else 0) -
        (∑ ta : (i : Fin k) → GoldbachQuasiRh.q01 P i, ∑ tb : (i : Fin k) → GoldbachQuasiRh.q01 P i,
            let a := ∏ i : Fin k, (ta i).1; let b := ∏ i : Fin k, (tb i).1
            if a.Coprime b then
              ∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N), ∑ r ∈ Ioc M (2 * M), ∑ s ∈ Ioc N (2 * N),
                if b.Coprime s ∧ a.Coprime n then
                  (GoldbachVaughan.jv j a : ℂ) * (GoldbachVaughan.jv j b : ℂ) * α m * star (α r) * β n * star (β s) *
                  GoldbachMod8a.q4z h A0 L Y ((b * m * n : ℤ) - (a * r * s : ℤ)) (a : ℤ) (b : ℤ) *
                  ((∑ tup : (i : Fin k) → Fin J_aux → GoldbachQuasiRh.q01 P i,
                    if (∀ i : Fin k, Function.Injective (fun l : Fin J_aux => (tup i l).1)) ∧
                        (∀ i : Fin k, ∀ l : Fin J_aux, ¬ ((tup i l).1 ∣ a * b * n * s)) then
                      ∏ i : Fin k, ∏ l : Fin J_aux, (1 : ℝ) / (((tup i l).1 : ℝ) * P.V i) else 0 : ℝ) : ℂ)
                else 0 else 0) =
        ∑ ta : (i : Fin k) → GoldbachQuasiRh.q01 P i, ∑ tb : (i : Fin k) → GoldbachQuasiRh.q01 P i,
          let a := ∏ i : Fin k, (ta i).1; let b := ∏ i : Fin k, (tb i).1
          if a.Coprime b then
            ∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N), ∑ r ∈ Ioc M (2 * M), ∑ s ∈ Ioc N (2 * N),
              if b.Coprime s ∧ a.Coprime n then
                ((1 - ∑ tup : (i : Fin k) → Fin J_aux → GoldbachQuasiRh.q01 P i,
                  if (∀ i : Fin k, Function.Injective (fun l : Fin J_aux => (tup i l).1)) ∧
                      (∀ i : Fin k, ∀ l : Fin J_aux, ¬ ((tup i l).1 ∣ a * b * n * s)) then
                    ∏ i : Fin k, ∏ l : Fin J_aux, (1 : ℝ) / (((tup i l).1 : ℝ) * P.V i) else 0 : ℝ) : ℂ) *
                ((GoldbachVaughan.jv j a : ℂ) * (GoldbachVaughan.jv j b : ℂ) * α m * star (α r) * β n * star (β s) *
                  GoldbachMod8a.q4z h A0 L Y ((b * m * n : ℤ) - (a * r * s : ℤ)) (a : ℤ) (b : ℤ))
              else 0
          else 0 := by
      rw [prodSet_eq_image_q01, Finset.sum_image (fun x _ y _ h => hinj h)]
      simp_rw [Finset.sum_image (fun x _ y _ h => hinj h), ← Finset.sum_sub_distrib]
      refine sum_congr rfl fun ta _ => sum_congr rfl fun tb _ => ?_
      set a := ∏ i : Fin k, (ta i).1; set b := ∏ i : Fin k, (tb i).1
      by_cases hab : a.Coprime b
      · rw [if_pos hab, if_pos hab, if_pos hab]
        simp_rw [← Finset.sum_sub_distrib]
        refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
        by_cases hsn : b.Coprime s ∧ a.Coprime n
        · rw [if_pos hsn, if_pos hsn, if_pos hsn]; push_cast; ring
        · simp [hsn]
      · simp [hab]
    rw [hrew]
    have hsum1 : ∀ i : Fin k, (∑ p ∈ P.pool i, (1 : ℝ) / ((p : ℝ) * P.V i)) = 1 := fun i => by
      have hVi := P.V_pos i
      calc ∑ p ∈ P.pool i, (1 : ℝ) / ((p : ℝ) * P.V i)
          = (1 / P.V i) * ∑ p ∈ P.pool i, (1 / (p : ℝ)) := by rw [Finset.mul_sum]; refine sum_congr rfl fun p _ => by ring
        _ = (1 / P.V i) * P.V i := by rw [hV_eq i]
        _ = 1 := by field_simp [hVi.ne']
    have hatom : ∀ i : Fin k, ∀ p ∈ P.pool i, (1 : ℝ) / ((p : ℝ) * P.V i) ≤ 1 / (pMin * Vmin) := fun i p hp =>
      one_div_le_one_div_of_le (mul_pos hpMin hVmin) (mul_le_mul (hp_ge i p hp) (hV_ge i) hVmin.le (hpMin.le.trans (hp_ge i p hp)))
    have hinner :
        ‖∑ ta : (i : Fin k) → GoldbachQuasiRh.q01 P i, ∑ tb : (i : Fin k) → GoldbachQuasiRh.q01 P i,
          let a := ∏ i : Fin k, (ta i).1; let b := ∏ i : Fin k, (tb i).1
          if a.Coprime b then
            ∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N), ∑ r ∈ Ioc M (2 * M), ∑ s ∈ Ioc N (2 * N),
              if b.Coprime s ∧ a.Coprime n then
                ((1 - ∑ tup : (i : Fin k) → Fin J_aux → GoldbachQuasiRh.q01 P i,
                  if (∀ i : Fin k, Function.Injective (fun l : Fin J_aux => (tup i l).1)) ∧
                      (∀ i : Fin k, ∀ l : Fin J_aux, ¬ ((tup i l).1 ∣ a * b * n * s)) then
                    ∏ i : Fin k, ∏ l : Fin J_aux, (1 : ℝ) / (((tup i l).1 : ℝ) * P.V i) else 0 : ℝ) : ℂ) *
                ((GoldbachVaughan.jv j a : ℂ) * (GoldbachVaughan.jv j b : ℂ) * α m * star (α r) * β n * star (β s) *
                  GoldbachMod8a.q4z h A0 L Y ((b * m * n : ℤ) - (a * r * s : ℤ)) (a : ℤ) (b : ℤ))
              else 0
          else 0‖ ≤
        (∑ a ∈ prodSet P, if GoldbachVaughan.jv j a ≠ 0 then (1 : ℝ) else 0) *
        (∑ b ∈ prodSet P, if GoldbachVaughan.jv j b ≠ 0 then (1 : ℝ) else 0) *
        ((((k * J_aux ^ 2 : ℕ) : ℝ) + ((k * J_aux : ℕ) : ℝ) * (2 * (k : ℝ) + 16 * L)) * (1 / (pMin * Vmin)) * Bpair) := by
      have hprod_ind :
          (∑ a ∈ prodSet P, if GoldbachVaughan.jv j a ≠ 0 then (1 : ℝ) else 0) *
          (∑ b ∈ prodSet P, if GoldbachVaughan.jv j b ≠ 0 then (1 : ℝ) else 0) =
          ∑ ta : (i : Fin k) → GoldbachQuasiRh.q01 P i, ∑ tb : (i : Fin k) → GoldbachQuasiRh.q01 P i,
            if GoldbachVaughan.jv j (∏ i : Fin k, (ta i).1) ≠ 0 ∧ GoldbachVaughan.jv j (∏ i : Fin k, (tb i).1) ≠ 0 then (1 : ℝ) else 0 := by
        rw [prodSet_eq_image_q01, Finset.sum_image (fun x _ y _ h => hinj h), Finset.sum_mul]
        refine sum_congr rfl fun ta _ => ?_; rw [Finset.mul_sum]; refine sum_congr rfl fun tb _ => ?_
        by_cases h1 : GoldbachVaughan.jv j (∏ i : Fin k, (ta i).1) ≠ 0 <;>
          by_cases h2 : GoldbachVaughan.jv j (∏ i : Fin k, (tb i).1) ≠ 0 <;> simp [h1, h2]
      rw [hprod_ind, Finset.sum_mul]
      refine (norm_sum_le _ _).trans (sum_le_sum fun ta _ => ?_)
      rw [Finset.sum_mul]
      refine (norm_sum_le _ _).trans (sum_le_sum fun tb _ => ?_)
      set a := ∏ i : Fin k, (ta i).1; set b := ∏ i : Fin k, (tb i).1
      by_cases hab : a.Coprime b
      · rw [if_pos hab]
        by_cases hjv : GoldbachVaughan.jv j a ≠ 0 ∧ GoldbachVaughan.jv j b ≠ 0
        · rw [if_pos hjv, one_mul]
          have ha1 : 1 ≤ a := Finset.one_le_prod fun i _ => (P.prime_mem i _ (ta i).2).one_le
          have hb1 : 1 ≤ b := Finset.one_le_prod fun i _ => (P.prime_mem i _ (tb i).2).one_le
          have ha_cop : a.Coprime h := Nat.Coprime.prod_left fun i _ => hPoolCopH i _ (ta i).2
          have hb_cop : b.Coprime h := Nat.Coprime.prod_left fun i _ => hPoolCopH i _ (tb i).2
          have hpair := pair_q4z_bound hh hM hN α β j hLA0 hCα hCβ ha_cop hb_cop hab hjv.1 hjv.2 hα_bd hβ_bd
            (fun m hm hnz => (hα m hm hnz).1) hβ
          have hsum_bd :
              ‖∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N), ∑ r ∈ Ioc M (2 * M), ∑ s ∈ Ioc N (2 * N),
                if b.Coprime s ∧ a.Coprime n then
                  ((1 - ∑ tup : (i : Fin k) → Fin J_aux → GoldbachQuasiRh.q01 P i,
                    if (∀ i : Fin k, Function.Injective (fun l : Fin J_aux => (tup i l).1)) ∧
                        (∀ i : Fin k, ∀ l : Fin J_aux, ¬ ((tup i l).1 ∣ a * b * n * s)) then
                      ∏ i : Fin k, ∏ l : Fin J_aux, (1 : ℝ) / (((tup i l).1 : ℝ) * P.V i) else 0 : ℝ) : ℂ) *
                  ((GoldbachVaughan.jv j a : ℂ) * (GoldbachVaughan.jv j b : ℂ) * α m * star (α r) * β n * star (β s) *
                    GoldbachMod8a.q4z h A0 L Y ((b * m * n : ℤ) - (a * r * s : ℤ)) (a : ℤ) (b : ℤ))
                else 0‖ ≤
              ((((k * J_aux ^ 2 : ℕ) : ℝ) + ((k * J_aux : ℕ) : ℝ) * (2 * (k : ℝ) + 16 * L)) * (1 / (pMin * Vmin))) *
              ∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N), ∑ r ∈ Ioc M (2 * M), ∑ s ∈ Ioc N (2 * N),
                ‖(GoldbachVaughan.jv j a : ℂ) * (GoldbachVaughan.jv j b : ℂ) * α m * star (α r) * β n * star (β s) *
                  GoldbachMod8a.q4z h A0 L Y ((b * m * n : ℤ) - (a * r * s : ℤ)) (a : ℤ) (b : ℤ)‖ := by
            simp_rw [Finset.mul_sum]
            refine (norm_sum_le _ _).trans (sum_le_sum fun m _ =>
              (norm_sum_le _ _).trans (sum_le_sum fun n hn =>
                (norm_sum_le _ _).trans (sum_le_sum fun r _ =>
                  (norm_sum_le _ _).trans (sum_le_sum fun s hs => ?_))))
            by_cases hsn : b.Coprime s ∧ a.Coprime n
            · rw [if_pos hsn, norm_mul, Complex.norm_real, Real.norm_eq_abs]
              have hn1 : 1 ≤ n := by have := (mem_Ioc.mp hn).1; omega
              have hs1 : 1 ≤ s := by have := (mem_Ioc.mp hs).1; omega
              have hW1 : 1 ≤ a * b * n * s := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ha1 hb1) hn1) hs1
              have hqnn := GoldbachQuasiRh.qnn (J := J_aux) P.pool P.V (fun i p hp => P.prime_mem i p hp)
                P.V_pos hsum1 hatom hW1
              have hpf_abns : ((a * b * n * s).primeFactors.card : ℝ) ≤ 2 * (k : ℝ) + 16 * L := by
                have hpf_ab : (a * b).primeFactors.card ≤ 2 * k := by
                  have hsub : (a * b).primeFactors ⊆ (univ.image fun i : Fin k => (ta i).1) ∪ (univ.image fun i : Fin k => (tb i).1) := by
                    intro p hp; rcases Nat.mem_primeFactors.mp hp with ⟨hpr, hdvd, _⟩
                    rw [mem_union, mem_image, mem_image]
                    rcases hpr.dvd_mul.mp hdvd with hpa | hpb
                    · obtain ⟨i, _, hi⟩ := nat_prime_dvd_finset_prod_minor hpr hpa
                      exact Or.inl ⟨i, mem_univ _, ((Nat.prime_dvd_prime_iff_eq hpr (P.prime_mem i _ (ta i).2)).mp hi).symm⟩
                    · obtain ⟨i, _, hi⟩ := nat_prime_dvd_finset_prod_minor hpr hpb
                      exact Or.inr ⟨i, mem_univ _, ((Nat.prime_dvd_prime_iff_eq hpr (P.prime_mem i _ (tb i).2)).mp hi).symm⟩
                  calc (a * b).primeFactors.card
                      ≤ ((univ.image fun i : Fin k => (ta i).1) ∪ (univ.image fun i : Fin k => (tb i).1)).card := card_le_card hsub
                    _ ≤ (univ.image fun i : Fin k => (ta i).1).card + (univ.image fun i : Fin k => (tb i).1).card := card_union_le _ _
                    _ ≤ k + k := add_le_add (card_image_le.trans (by simp)) (card_image_le.trans (by simp))
                    _ = 2 * k := by omega
                have hpf_n : (n.primeFactors.card : ℝ) ≤ 8 * L :=
                  (Nat.cast_le.mpr ((primeFactors_card_le_log2 hn1).trans (Nat.log_mono_right (mem_Ioc.mp hn).2))).trans hlog2N
                have hpf_s : (s.primeFactors.card : ℝ) ≤ 8 * L :=
                  (Nat.cast_le.mpr ((primeFactors_card_le_log2 hs1).trans (Nat.log_mono_right (mem_Ioc.mp hs).2))).trans hlog2N
                have hsub3 : (a * b * n * s).primeFactors ⊆ (a * b).primeFactors ∪ n.primeFactors ∪ s.primeFactors := by
                  intro p hp; rcases Nat.mem_primeFactors.mp hp with ⟨hpr, hdvd, _⟩
                  rw [mem_union, mem_union]
                  rcases hpr.dvd_mul.mp hdvd with habn | hps
                  · rcases hpr.dvd_mul.mp habn with hab' | hpn
                    · exact Or.inl (Or.inl (Nat.mem_primeFactors.mpr ⟨hpr, hab', (Nat.mul_pos ha1 hb1).ne'⟩))
                    · exact Or.inl (Or.inr (Nat.mem_primeFactors.mpr ⟨hpr, hpn, by omega⟩))
                  · exact Or.inr (Nat.mem_primeFactors.mpr ⟨hpr, hps, by omega⟩)
                have hcard3 : (a * b * n * s).primeFactors.card ≤ (a * b).primeFactors.card + n.primeFactors.card + s.primeFactors.card := by
                  have h1 := card_le_card hsub3
                  have h2 := card_union_le ((a * b).primeFactors ∪ n.primeFactors) s.primeFactors
                  have h3 := card_union_le (a * b).primeFactors n.primeFactors
                  omega
                have hcard3R : ((a * b * n * s).primeFactors.card : ℝ) ≤ ((a * b).primeFactors.card : ℝ) + (n.primeFactors.card : ℝ) + (s.primeFactors.card : ℝ) := by
                  exact_mod_cast hcard3
                have hpf_abR : ((a * b).primeFactors.card : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast hpf_ab
                linarith
              have hcoeff : |1 - ∑ tup : (i : Fin k) → Fin J_aux → GoldbachQuasiRh.q01 P i,
                    if (∀ i : Fin k, Function.Injective (fun l : Fin J_aux => (tup i l).1)) ∧
                        (∀ i : Fin k, ∀ l : Fin J_aux, ¬ ((tup i l).1 ∣ a * b * n * s)) then
                      ∏ i : Fin k, ∏ l : Fin J_aux, (1 : ℝ) / (((tup i l).1 : ℝ) * P.V i) else 0| ≤
                  (((k * J_aux ^ 2 : ℕ) : ℝ) + ((k * J_aux : ℕ) : ℝ) * (2 * (k : ℝ) + 16 * L)) * (1 / (pMin * Vmin)) := by
                rw [abs_of_nonneg hqnn.1]
                refine hqnn.2.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
                push_cast
                have hle : (k : ℝ) * (J_aux : ℝ) * ((a * b * n * s).primeFactors.card : ℝ) ≤
                    (k : ℝ) * (J_aux : ℝ) * (2 * (k : ℝ) + 16 * L) :=
                  mul_le_mul_of_nonneg_left hpf_abns (by positivity)
                linarith
              exact mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)
            · rw [if_neg hsn, norm_zero]; positivity
          exact hsum_bd.trans (mul_le_mul_of_nonneg_left hpair (by positivity))
        · rw [if_neg hjv, zero_mul]
          have h0 : GoldbachVaughan.jv j a = 0 ∨ GoldbachVaughan.jv j b = 0 := by tauto
          have hz : (∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N), ∑ r ∈ Ioc M (2 * M), ∑ s ∈ Ioc N (2 * N),
              if b.Coprime s ∧ a.Coprime n then
                ((1 - ∑ tup : (i : Fin k) → Fin J_aux → GoldbachQuasiRh.q01 P i,
                  if (∀ i : Fin k, Function.Injective (fun l : Fin J_aux => (tup i l).1)) ∧
                      (∀ i : Fin k, ∀ l : Fin J_aux, ¬ ((tup i l).1 ∣ a * b * n * s)) then
                    ∏ i : Fin k, ∏ l : Fin J_aux, (1 : ℝ) / (((tup i l).1 : ℝ) * P.V i) else 0 : ℝ) : ℂ) *
                ((GoldbachVaughan.jv j a : ℂ) * (GoldbachVaughan.jv j b : ℂ) * α m * star (α r) * β n * star (β s) *
                  GoldbachMod8a.q4z h A0 L Y ((b * m * n : ℤ) - (a * r * s : ℤ)) (a : ℤ) (b : ℤ))
              else 0) = 0 :=
            sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => by
              split_ifs <;> rcases h0 with h0 | h0 <;> simp [h0]
          rw [hz, norm_zero]
      · rw [if_neg hab, norm_zero]; split_ifs <;> positivity
    have hjv_bd := sum_prodSet_jv_ne_zero P hV_eq j
    have hjv_nn : 0 ≤ ∑ a ∈ prodSet P, if GoldbachVaughan.jv j a ≠ 0 then (1 : ℝ) else 0 :=
      sum_nonneg fun _ _ => by split_ifs <;> norm_num
    calc V ^ (-2 : ℝ) * ‖_‖
        ≤ V ^ (-2 : ℝ) * (((4 * Y * V) * (4 * Y * V)) *
            ((((k * J_aux ^ 2 : ℕ) : ℝ) + ((k * J_aux : ℕ) : ℝ) * (2 * (k : ℝ) + 16 * L)) * (1 / (pMin * Vmin)) * Bpair)) :=
          mul_le_mul_of_nonneg_left
            (hinner.trans (mul_le_mul_of_nonneg_right (mul_le_mul hjv_bd hjv_bd hjv_nn (by positivity)) (by positivity)))
            (by positivity)
      _ = 16 * Y ^ 2 * ((((k * J_aux ^ 2 : ℕ) : ℝ) + ((k * J_aux : ℕ) : ℝ) * (2 * (k : ℝ) + 16 * L)) * (1 / (pMin * Vmin))) * Bpair := by
          rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hV.le, Real.rpow_natCast]
          field_simp [hV.ne']; ring
  -- Step 3: Combine minorSum_split_cop + excise_noncoprime_bs_an + shared_energy_bound + shared_maj_bound + hpad
  have hsplit := minorSum_split_cop (M := M) (N := N) P hh α β j A0 L
  have hexc := excise_noncoprime_bs_an P hh hM hN hV_eq hPoolCopH α β j hLA0 hCα hCβ hpMin hp_ge hα_bd hβ_bd
  have hshE := shared_energy_bound P hh hM hN hV_eq hPoolCopH α β j hCα hCβ hpMin hVmin hp_ge hV_ge hα_bd hβ_bd
    (fun m hm hnz => (hα m hm hnz).1) hβ
  have hshM := shared_maj_bound P hh hM hN hV_eq hPoolCopH α β j hLA0 hCα hCβ hpMin hVmin hp_ge hV_ge hα_bd hβ_bd
  rw [hsplit]
  have halg : ∀ a b c d e : ℂ, (a + b - c) - e = (d - e) + b - c + (a - d) := fun _ _ _ _ _ => by ring
  rw [halg _ _ _ (copMinorGood P h M N α β j A0 L)]
  calc ‖_‖ ≤ ‖(copMinorGood P h M N α β j A0 L - _) + noncopEnergy P h M N α β j - noncopMaj P h M N α β j A0 L‖ +
            ‖copMinor P h M N α β j A0 L - copMinorGood P h M N α β j A0 L‖ := norm_add_le _ _
    _ ≤ (‖(copMinorGood P h M N α β j A0 L - _) + noncopEnergy P h M N α β j‖ + ‖noncopMaj P h M N α β j A0 L‖) +
          ‖copMinor P h M N α β j A0 L - copMinorGood P h M N α β j A0 L‖ := add_le_add (norm_sub_le _ _) le_rfl
    _ ≤ ((‖copMinorGood P h M N α β j A0 L - _‖ + ‖noncopEnergy P h M N α β j‖) + ‖noncopMaj P h M N α β j A0 L‖) +
          ‖copMinor P h M N α β j A0 L - copMinorGood P h M N α β j A0 L‖ := add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
    _ ≤ _ := by
      dsimp only [Y, Bdiv, Bpair] at hpad hshE hshM hexc ⊢
      linarith only [hpad, hshE, hshM, hexc]

end ADouble.Min
end
