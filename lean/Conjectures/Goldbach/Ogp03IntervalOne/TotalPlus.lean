import Conjectures.Goldbach.Anon03Double.Defs
import Conjectures.Goldbach.Anon03Double.Single
import Conjectures.Goldbach.Anon03Single.AsBottom
import Conjectures.Goldbach.Ogp03IntervalOne.SinglePlus
/-!
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, Anon03Double.Total.
Use an enlarged roughness threshold. Keep a general bounded real coefficient.
-/

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, Anon03Single.AsTotal.
In the positive translate the quotient contributes at +q. The dyadic range
can reach 2X, and the resulting interpolation factor remains bounded by 3.
-/

open ASingle
open Finset ArithmeticFunction ChowlaLiouvilleTop
open scoped ArithmeticFunction.Moebius BigOperators Classical
noncomputable section
open ADouble
namespace Ogp.Fwd

/-!
SPDX-License-Identifier: Apache-2.0

Adapted from Goldbach-Proofs contributors,
Conjectures.Goldbach.ChowlaLiouvilleUniformShifts.CuTotal
(revision 3647c62ac3f93a95abdf1976c68fb7d0e451b339) and
Conjectures.Goldbach.ChowlaTypicalLiouvilleCancellation,
revision 7753c16cdc34464a4a1f5045e19d1ca793d57175,
ChowlaLiouvilleTop.typeII_total_bound (Part 6C). The cutoff X and shift h
are independent here. The translated test is evaluated at m * n + h.
-/

private lemma trunc_shift {X T : ℕ} (h : ℕ) (hX : 1 ≤ X) (hT : 1 ≤ T)
    (S : Finset (ℕ × ℕ)) (hS : ∀ mn ∈ S, 1 ≤ mn.1 ∧ 1 ≤ mn.2 ∧ mn.1 * mn.2 < X)
    (α β F : ℕ → ℝ)
    (hα : ∀ m, |α m| ≤ 1) (hβ : ∀ n, |β n| ≤ (n.divisors.card : ℝ)) (hF : ∀ v, |F v| ≤ 1) :
    |∑ mn ∈ S, if T < mn.2.divisors.card then α mn.1 * β mn.2 * F (mn.1 * mn.2 + h) else 0| ≤
      (X : ℝ) * (1 + Real.log (X : ℝ)) ^ 7 / (T : ℝ) := by
  refine le_trans (le_of_eq ?_) (divisor_truncation_bound hX hT S hS α β
    (fun u => F (X - u + h)) hα hβ (fun _ => hF _))
  refine congrArg (fun y : ℝ => |y|) (sum_congr rfl ?_)
  intro mn hmn
  rw [Nat.sub_sub_self (hS mn hmn).2.2.le]

set_option maxHeartbeats 1200000 in
lemma typeII_total_bound [ADouble.TI.Weight] {ε A0 A_pos A_box C_beta : ℝ} {H X h z S₀ W W₀ k : ℕ}
    (hε0 : 0 < ε) (hH : 100 ≤ H) (hX : 4 ≤ X) (hh : 1 ≤ h) (hhX : h ≤ X) (hX_le_H : X ≤ H)
    (hS₀ : 1 ≤ S₀) (hW4 : 4 ≤ W) (hWW : W₀ ≤ W)
    (hW_ge : (X : ℝ) ^ (1 / 50 : ℝ) ≤ (W₀ : ℝ))
    (hW0W : (W₀ : ℝ) / W ≤ (Real.log (H : ℝ)) ^ (-A_pos))
    (hprod_le : (((2 * W) * S₀ * W : ℕ) : ℝ) ≤ (X : ℝ) ^ (3 / 50 : ℝ))
    (hApos : 0 < A_pos) (hCb : 0 ≤ C_beta) (hAbox : 1 ≤ A_box)
    (hL4 : 4 ≤ Real.log (H : ℝ))
    (hTdiv_ge : 2 ≤ ⌊(Real.log (H : ℝ)) ^ C_beta⌋₊)
    (hκW : 2 / (W : ℝ) ≤ 1 / (Real.log (H : ℝ)) ^ A_box)
    (hz_eq : z = ⌊Real.exp ((Real.log (H : ℝ)) ^ (1-ε/8))⌋₊)
    (hP : GoldbachQuasiRh.PrimePoolData k)
    (hV_eq : ∀ i, hP.V i = ∑ p ∈ hP.pool i, (1 : ℝ) / p)
    (hV_bd : ∀ i : Fin k, (1 / 4 : ℝ) ≤ hP.V i ∧ hP.V i ≤ 3)
    (hpool_hi : ∀ i : Fin k, ∀ p ∈ hP.pool i,
      p.Coprime h ∧ Real.exp ((Real.log (H : ℝ)) ^ (ε / 8)) < (p : ℝ) ∧ p ^ 2 ≤ W₀)
    (hpMin4 : 4 ≤ Real.exp ((Real.log (H : ℝ)) ^ (ε / 8)))
    (ha_lt : ∀ a ∈ ChowlaMinor.prodSet hP, a < 2 ^ (⌊2 * Real.log (H : ℝ)⌋₊ + 1))
    (F_J σ F_q : ℕ → ℂ) (hF : Extract hP F_J σ F_q)
    (hMaj : ∀ Q, SubPool Q hP →
      let L : ℝ := Real.log (H : ℝ)
      ∀ (M N : ℕ) (β : ℕ → ℂ) (j : ℤ),
        W₀ ≤ M → W₀ ≤ N → M * N ≤ X →
        (X : ℝ) / L ^ (A_pos + 5) ≤ ((M * N : ℕ) : ℝ) →
        (∀ n ∈ Ioc N (2 * N), ‖β n‖ ≤ L ^ C_beta) →
        (∀ n ∈ Ioc N (2 * N), β n ≠ 0 → n.Coprime h) →
        j ∈ Icc (-1 : ℤ) ((⌊2 * L⌋₊ + 1 : ℕ) : ℤ) →
        ‖ADouble.MA.majSum Q h M N z j A0 L β‖ ≤ (X : ℝ) * (2 : ℝ) ^ j * L ^ (-A_pos))
    (hMin : ∀ Q, SubPool Q hP →
      let L : ℝ := Real.log (H : ℝ)
      let α : ℕ → ℂ := fun m =>
        (if m.Coprime h then (1 : ℂ) else 0) * ((moebius m : ℤ) : ℂ) * GoldbachQuasiRh.q25 z m
      ∀ (M N : ℕ) (β : ℕ → ℂ) (j : ℤ),
        W₀ ≤ M → W₀ ≤ N → M * N ≤ X →
        (X : ℝ) / L ^ (A_pos + 5) ≤ ((M * N : ℕ) : ℝ) →
        (∀ n ∈ Ioc N (2 * N), ‖β n‖ ≤ L ^ C_beta) →
        (∀ n ∈ Ioc N (2 * N), β n ≠ 0 → n.Coprime h) →
        j ∈ Icc (-1 : ℤ) ((⌊2 * L⌋₊ + 1 : ℕ) : ℤ) →
        ‖ADouble.Min.minorSum Q h M N α β j A0 L‖ ≤ ((M * N : ℕ) : ℝ) * (2 : ℝ) ^ j * L ^ (-A_pos)) :
    let L : ℝ := Real.log (H : ℝ)
    let κ : ℝ := 1 / L ^ A_box
    let K : ℕ := ⌈Real.log (X : ℝ) / Real.log (1 + κ)⌉₊ + 1
    let isGoodS : ℕ → Prop := fun s =>
      ChowlaCore.isSmooth z s ∧ s ≤ S₀ ∧ s.Coprime h
    let α₀ : ℕ → ℝ := fun m => if m.Coprime h ∧ ChowlaCore.isRough z m then (moebius m : ℝ) else 0
    let β_raw : ℕ → ℝ := fun n =>
      if n.Coprime h ∧ isGoodS (ChowlaCore.smoothPart z n) ∧ W < ChowlaCore.roughPart z n then
        (ADouble.TI.Weight.val (ChowlaCore.smoothPart z n)) *
          (-(∑ d ∈ (ChowlaCore.roughPart z n).divisors, if d ≤ W then (moebius d : ℝ) else 0))
      else 0
    let F_J_R : ℕ → ℝ := fun v => (F_J v).re
    |∑ m ∈ Ioc W X, ∑ n ∈ Ioc W X, if m * n < X then α₀ m * β_raw n * F_J_R (m * n + h) else 0| ≤
      2 * (X : ℝ) * (1 + L) ^ 7 / L ^ C_beta +
      L ^ C_beta * (X : ℝ) * Real.sqrt ((12 * κ + 3 / (X : ℝ)) * (1 + L) ^ 3) +
      (K : ℝ) * (4 * L) *
        (6 * ((⌊2 * L⌋₊ + 3 : ℕ) : ℝ) * (24 : ℝ) ^ k * (X : ℝ) * L ^ (-A_pos / 2) +
         8 * (k : ℝ) * L ^ C_beta * (X : ℝ) / Real.exp (L ^ (ε / 8)) +
         (X : ℝ) * L ^ (C_beta - A_pos - 5)) +
      (8 * L) * (X : ℝ) * L ^ (C_beta - A_pos) := by
  intro L κ K isGoodS α₀ β_raw F_J_R
  have hLpos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hLCb_nn : 0 ≤ L ^ C_beta := Real.rpow_nonneg hLpos.le C_beta
  have hX1 : 1 ≤ X := by omega
  have hXpos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  have hW₀ : 1 ≤ W₀ := by
    have hge : (1 : ℝ) ≤ (X : ℝ) ^ (1 / 50 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast hX1) (by norm_num)
    exact_mod_cast hge.trans hW_ge
  have hW1 : 1 ≤ W := hW₀.trans hWW
  have hW_le_X : W ≤ X := by
    have h1 : W ≤ (2 * W) * S₀ * W := by
      calc W = 1 * 1 * W := by ring
        _ ≤ (2 * W) * S₀ * W := Nat.mul_le_mul_right W (Nat.mul_le_mul (by omega) hS₀)
    have h2 : (W : ℝ) ≤ (X : ℝ) := by
      calc (W : ℝ) ≤ (((2 * W) * S₀ * W : ℕ) : ℝ) := by exact_mod_cast h1
        _ ≤ (X : ℝ) ^ (3 / 50 : ℝ) := hprod_le
        _ ≤ (X : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX1) (by norm_num)
        _ = (X : ℝ) := Real.rpow_one _
    exact_mod_cast h2
  have hlogX_le_L : Real.log (X : ℝ) ≤ L :=
    Real.log_le_log hXpos (by exact_mod_cast hX_le_H)
  have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast hX1)
  have hκ0 : 0 < κ := by dsimp [κ]; positivity
  have hκ1 : κ ≤ 1 / 4 := by
    dsimp [κ]
    have h4 : (4 : ℝ) ≤ L ^ A_box := by
      calc (4 : ℝ) = 4 ^ (1 : ℝ) := (Real.rpow_one 4).symm
        _ ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow (by norm_num) hL4 zero_le_one
        _ ≤ L ^ A_box := Real.rpow_le_rpow_of_exponent_le hL1 hAbox
    exact (one_div_le_one_div_of_le (by norm_num) h4)
  -- Basic pointwise bounds on α₀, β_raw, F_J_R
  have hα₀_bd : ∀ m, |α₀ m| ≤ 1 := fun m => by
    dsimp only [α₀]; split_ifs
    · exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := m)
    · rw [abs_zero]; norm_num
  have hF_bdR : ∀ v, |F_J_R v| ≤ 1 :=
    fun v => (Complex.abs_re_le_norm _).trans (hF.bd v)
  have hβraw_bd : ∀ n, |β_raw n| ≤ (n.divisors.card : ℝ) := fun n => by
    dsimp only [β_raw]
    split_ifs with hc
    · rw [abs_mul, abs_neg]
      have hμs : |(ADouble.TI.Weight.val (ChowlaCore.smoothPart z n))| ≤ 1 :=
        ADouble.TI.Weight.bd (ChowlaCore.smoothPart z n)
      have hsum : |∑ d ∈ (ChowlaCore.roughPart z n).divisors, if d ≤ W then (moebius d : ℝ) else 0| ≤
          (n.divisors.card : ℝ) := by
        have hn1 : 1 ≤ n := by
          have hr1 : 1 ≤ ChowlaCore.roughPart z n := (ChowlaCore.roughPart_isRough z n).1
          by_contra hn0; have : n = 0 := by omega
          subst this
          have : ChowlaCore.roughPart z 0 = 1 := by simp [ChowlaCore.roughPart]
          have := hc.2.2; omega
        have hdvd : ChowlaCore.roughPart z n ∣ n :=
          ⟨ChowlaCore.smoothPart z n, by rw [mul_comm, ChowlaCore.smoothPart_mul_roughPart z n hn1]⟩
        have hsub : (ChowlaCore.roughPart z n).divisors ⊆ n.divisors :=
          Nat.divisors_subset_of_dvd (by omega) hdvd
        calc _ ≤ ∑ d ∈ (ChowlaCore.roughPart z n).divisors, |if d ≤ W then (moebius d : ℝ) else 0| :=
              abs_sum_le_sum_abs _ _
          _ ≤ ∑ _d ∈ (ChowlaCore.roughPart z n).divisors, (1 : ℝ) := sum_le_sum fun d _ => by
              split_ifs
              · exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
              · rw [abs_zero]; norm_num
          _ = ((ChowlaCore.roughPart z n).divisors.card : ℝ) := by simp
          _ ≤ (n.divisors.card : ℝ) := by exact_mod_cast card_le_card hsub
      calc _ ≤ 1 * (n.divisors.card : ℝ) := mul_le_mul hμs hsum (abs_nonneg _) zero_le_one
        _ = (n.divisors.card : ℝ) := one_mul _
    · rw [abs_zero]; exact Nat.cast_nonneg _
  -- Step 1: Global divisor truncation β_raw → β_good
  set T_div : ℕ := ⌊L ^ C_beta⌋₊
  have hTdiv_pos : (0 : ℝ) < (T_div : ℝ) := Nat.cast_pos.mpr (by omega)
  have hTdiv_ge_half : L ^ C_beta / 2 ≤ (T_div : ℝ) := by
    have hfl : L ^ C_beta - 1 < (T_div : ℝ) := by linarith [Nat.lt_floor_add_one (L ^ C_beta)]
    have h2 : (2 : ℝ) ≤ (T_div : ℝ) := by exact_mod_cast hTdiv_ge
    linarith
  have hdiv_T_le : (X : ℝ) * (1 + L) ^ 7 / (T_div : ℝ) ≤ 2 * (X : ℝ) * (1 + L) ^ 7 / L ^ C_beta := by
    have h1 : (X : ℝ) * (1 + L) ^ 7 / (T_div : ℝ) ≤ (X : ℝ) * (1 + L) ^ 7 / (L ^ C_beta / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hTdiv_ge_half
    linarith [show (X : ℝ) * (1 + L) ^ 7 / (L ^ C_beta / 2) = 2 * (X : ℝ) * (1 + L) ^ 7 / L ^ C_beta by ring]
  let β_good : ℕ → ℝ := fun n => if n.divisors.card ≤ T_div then β_raw n else 0
  have hβgood_bd : ∀ n, |β_good n| ≤ L ^ C_beta := fun n => by
    dsimp only [β_good]
    split_ifs with hc
    · exact (hβraw_bd n).trans ((Nat.cast_le.mpr hc).trans (Nat.floor_le (by positivity)))
    · rw [abs_zero]; positivity
  have htrunc_global :
      |(∑ m ∈ Ioc W X, ∑ n ∈ Ioc W X, if m * n < X then α₀ m * β_raw n * F_J_R (m * n + h) else 0) -
       (∑ m ∈ Ioc W X, ∑ n ∈ Ioc W X, if m * n < X then α₀ m * β_good n * F_J_R (m * n + h) else 0)| ≤
      2 * (X : ℝ) * (1 + L) ^ 7 / L ^ C_beta := by
    let S_all : Finset (ℕ × ℕ) := (Ioc W X ×ˢ Ioc W X).filter (fun mn => mn.1 * mn.2 < X)
    have heq :
        (∑ m ∈ Ioc W X, ∑ n ∈ Ioc W X, if m * n < X then α₀ m * β_raw n * F_J_R (m * n + h) else 0) -
        (∑ m ∈ Ioc W X, ∑ n ∈ Ioc W X, if m * n < X then α₀ m * β_good n * F_J_R (m * n + h) else 0) =
        ∑ mn ∈ S_all, if T_div < mn.2.divisors.card then α₀ mn.1 * β_raw mn.2 * F_J_R (mn.1 * mn.2 + h) else 0 := by
      dsimp only [S_all]
      rw [← Finset.sum_sub_distrib, Finset.sum_filter, Finset.sum_product]
      refine sum_congr rfl fun m _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine sum_congr rfl fun n _ => ?_
      dsimp only [β_good]
      by_cases hmn : m * n < X
      · rw [ite_eq_left hmn, ite_eq_left hmn, ite_eq_left hmn]
        by_cases hc : n.divisors.card ≤ T_div
        · rw [ite_eq_left hc, ite_eq_right (by omega), sub_self]
        · rw [ite_eq_right hc, ite_eq_left (by omega)]; ring
      · rw [ite_eq_right hmn, ite_eq_right hmn, ite_eq_right hmn, sub_self]
    rw [heq]
    have hbd := trunc_shift h hX1 (by omega : 1 ≤ T_div) S_all
      (fun mn hmn => by
        rcases mem_filter.mp hmn with ⟨hP, hlt⟩
        rcases mem_product.mp hP with ⟨hm, hn⟩
        exact ⟨by have := (mem_Ioc.mp hm).1; omega, by have := (mem_Ioc.mp hn).1; omega, hlt⟩)
      α₀ β_raw F_J_R hα₀_bd hβraw_bd hF_bdR
    have hlog_mono : (X : ℝ) * (1 + Real.log (X : ℝ)) ^ 7 / (T_div : ℝ) ≤
        (X : ℝ) * (1 + L) ^ 7 / (T_div : ℝ) := by gcongr
    exact hbd.trans (hlog_mono.trans hdiv_T_le)
  -- Step 2: (1 + κ)-box split on the β_good sum
  set pt := ChowlaBoxRamare.geomPt W κ
  have hW_le_pt : ∀ j : ℕ, W ≤ pt j := fun j => by
    dsimp [pt]
    calc W = ChowlaBoxRamare.geomPt W κ 0 := (ChowlaBoxRamare.geomPt_zero W κ).symm
      _ ≤ ChowlaBoxRamare.geomPt W κ j := ChowlaBoxRamare.geomPt_mono hκ0.le (Nat.zero_le j)
  let Ibox : ℕ → Finset ℕ := fun b => (Ioc (pt b) (pt (b + 1))).filter (fun n => n ≤ X)
  have hHK : X ≤ pt K := by
    dsimp [pt, ChowlaBoxRamare.geomPt]
    refine Nat.le_floor ?_
    have hlog1κ : 0 < Real.log (1 + κ) := Real.log_pos (by linarith)
    have hK_ge : Real.log (X : ℝ) / Real.log (1 + κ) ≤ (K : ℝ) :=
      (Nat.le_ceil _).trans (by dsimp [K]; push_cast; linarith)
    have hmul : Real.log (X : ℝ) ≤ (K : ℝ) * Real.log (1 + κ) := (div_le_iff₀ hlog1κ).mp hK_ge
    have hexp := Real.exp_le_exp.mpr hmul
    rw [Real.exp_log hXpos, ← Real.log_pow (1 + κ) K, Real.exp_log (by positivity)] at hexp
    have hW1R : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW1
    calc (X : ℝ) ≤ 1 * (1 + κ) ^ K := by linarith
      _ ≤ (W : ℝ) * (1 + κ) ^ K := mul_le_mul_of_nonneg_right hW1R (by positivity)
  let αC : ℕ → ℂ := fun m => (α₀ m : ℂ)
  let βC : ℕ → ℂ := fun n => (β_good n : ℂ)
  have hbox := ChowlaBoxRamare.box_decomp_interior_boundary (W := W) (H' := X) (K := K) (u₁ := 0) (u₂ := X - 1)
    hW4 hκ0 hκ1 hκW hHK (Nat.zero_le _) (Nat.sub_le X 1) αC βC (fun n => F_J (n + h))
    (fun _ => hF.bd _)
    (fun m => by dsimp [αC]; rw [Complex.norm_real, Real.norm_eq_abs]; exact hα₀_bd m)
    (by positivity : 0 ≤ L ^ C_beta)
    (fun n => by dsimp [βC]; rw [Complex.norm_real, Real.norm_eq_abs]; exact hβgood_bd n)
  dsimp only at hbox
  -- Take the real part only after applying the complex box estimate.
  have hlhs_box_eq :
      |∑ m ∈ Ioc W X, ∑ n ∈ Ioc W X, if m * n < X then α₀ m * β_good n * F_J_R (m * n + h) else 0| ≤
      ‖∑ m ∈ Ioc W X, ∑ n ∈ Ioc W X, if 0 < m * n ∧ m * n ≤ X - 1 then αC m * βC n * F_J (m * n + h) else 0‖ := by
    refine le_trans (le_of_eq (congrArg (fun x : ℝ => |x|) ?_)) (Complex.abs_re_le_norm _)
    rw [Complex.re_sum]
    refine sum_congr rfl fun m hm => ?_
    rw [Complex.re_sum]
    refine sum_congr rfl fun n hn => ?_
    have hm1 : 1 ≤ m := by have := (mem_Ioc.mp hm).1; omega
    have hn1 : 1 ≤ n := by have := (mem_Ioc.mp hn).1; omega
    have hiff : (0 < m * n ∧ m * n ≤ X - 1) ↔ m * n < X := by
      have : 0 < m * n := Nat.mul_pos hm1 hn1; omega
    by_cases hmn : m * n < X
    · rw [ite_eq_left (hiff.mpr hmn), ite_eq_left hmn]
      simp [αC, βC, F_J_R, Complex.mul_re]
    · rw [ite_eq_right (mt hiff.mp hmn), ite_eq_right hmn, Complex.zero_re]
  -- Bound boundary sum L^C_beta * ∑ n ∈ BndN, τ(n) via CS
  set BndN : Finset ℕ :=
    (Icc 1 X).filter (fun n =>
      ((0 : ℝ) < (1 + 3 * κ) ^ 2 * (n : ℝ) ∧ (n : ℝ) ≤ (1 + 3 * κ) ^ 2 * (0 : ℝ)) ∨
      (((X - 1 : ℕ) : ℝ) < (1 + 3 * κ) ^ 2 * (n : ℝ) ∧ (n : ℝ) ≤ (1 + 3 * κ) ^ 2 * ((X - 1 : ℕ) : ℝ)))
  have hBnd_bound : L ^ C_beta * ∑ n ∈ BndN, (n.divisors.card : ℝ) ≤
      L ^ C_beta * (X : ℝ) * Real.sqrt ((12 * κ + 3 / (X : ℝ)) * (1 + L) ^ 3) := by
    have hBnd_card : (BndN.card : ℝ) ≤ (12 * κ + 3 / (X : ℝ)) * (X : ℝ) := by
      let lo : ℕ := X - (⌊12 * κ * (X : ℝ)⌋₊ + 2)
      have hsub : BndN ⊆ Icc lo X := by
        intro n hn
        rcases mem_filter.mp hn with ⟨hnI, hdisj⟩
        rcases mem_Icc.mp hnI with ⟨hn1, hnh⟩
        refine mem_Icc.mpr ⟨?_, hnh⟩
        rcases hdisj with ⟨_, hle0⟩ | ⟨hlt, _⟩
        · have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
          linarith
        · have hsq_le : (1 + 3 * κ) ^ 2 ≤ 1 + 9 * κ := by nlinarith
          have h1 : ((X - 1 : ℕ) : ℝ) < (1 + 9 * κ) * (n : ℝ) :=
            hlt.trans_le (mul_le_mul_of_nonneg_right hsq_le (Nat.cast_nonneg n))
          have h2 : (X : ℝ) - 1 < (n : ℝ) + 9 * κ * (X : ℝ) := by
            have hnhR : (n : ℝ) ≤ (X : ℝ) := by exact_mod_cast hnh
            have hX_sub : ((X - 1 : ℕ) : ℝ) = (X : ℝ) - 1 := Nat.cast_sub hX1
            rw [hX_sub] at h1
            nlinarith
          have hfl : 12 * κ * (X : ℝ) < (⌊12 * κ * (X : ℝ)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
          have hdiff : (X : ℝ) - ((⌊12 * κ * (X : ℝ)⌋₊ : ℝ) + 2) ≤ (n : ℝ) := by nlinarith
          have hnat : X - (⌊12 * κ * (X : ℝ)⌋₊ + 2) ≤ n := by
            by_cases hbig : ⌊12 * κ * (X : ℝ)⌋₊ + 2 ≤ X
            · have : ((X - (⌊12 * κ * (X : ℝ)⌋₊ + 2) : ℕ) : ℝ) ≤ (n : ℝ) := by
                rw [Nat.cast_sub hbig]; push_cast; linarith
              exact_mod_cast this
            · omega
          exact hnat
      have hcard_nat : BndN.card ≤ ⌊12 * κ * (X : ℝ)⌋₊ + 3 := by
        calc BndN.card ≤ (Icc lo X).card := card_le_card hsub
          _ = X + 1 - lo := Nat.card_Icc lo X
          _ ≤ ⌊12 * κ * (X : ℝ)⌋₊ + 3 := by dsimp [lo]; omega
      calc (BndN.card : ℝ) ≤ (⌊12 * κ * (X : ℝ)⌋₊ : ℝ) + 3 := by exact_mod_cast hcard_nat
        _ ≤ 12 * κ * (X : ℝ) + 3 := by linarith [Nat.floor_le (show 0 ≤ 12 * κ * (X : ℝ) by positivity)]
        _ = (12 * κ + 3 / (X : ℝ)) * (X : ℝ) := by field_simp [hXpos.ne']
    have hcs : (∑ n ∈ BndN, (n.divisors.card : ℝ)) ^ 2 ≤
        (BndN.card : ℝ) * ∑ n ∈ BndN, (n.divisors.card : ℝ) ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    have hsum_sq : ∑ n ∈ BndN, (n.divisors.card : ℝ) ^ 2 ≤ (X : ℝ) * (1 + L) ^ 3 := by
      calc ∑ n ∈ BndN, (n.divisors.card : ℝ) ^ 2
          ≤ ∑ n ∈ Icc 1 X, (n.divisors.card : ℝ) ^ 2 :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _
        _ ≤ (X : ℝ) * (1 + Real.log (X : ℝ)) ^ 3 := ChowlaCore.sum_divisors_card_sq_le X hX1
        _ ≤ (X : ℝ) * (1 + L) ^ 3 := by gcongr
    have hsq_le : (∑ n ∈ BndN, (n.divisors.card : ℝ)) ^ 2 ≤
        ((X : ℝ) * Real.sqrt ((12 * κ + 3 / (X : ℝ)) * (1 + L) ^ 3)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      calc (∑ n ∈ BndN, (n.divisors.card : ℝ)) ^ 2
          ≤ (BndN.card : ℝ) * ∑ n ∈ BndN, (n.divisors.card : ℝ) ^ 2 := hcs
        _ ≤ ((12 * κ + 3 / (X : ℝ)) * (X : ℝ)) * ((X : ℝ) * (1 + L) ^ 3) :=
            mul_le_mul hBnd_card hsum_sq (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
        _ = (X : ℝ) ^ 2 * ((12 * κ + 3 / (X : ℝ)) * (1 + L) ^ 3) := by ring
    have hsum_le : ∑ n ∈ BndN, (n.divisors.card : ℝ) ≤
        (X : ℝ) * Real.sqrt ((12 * κ + 3 / (X : ℝ)) * (1 + L) ^ 3) :=
      (sq_le_sq₀ (sum_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity)).mp hsq_le
    calc L ^ C_beta * ∑ n ∈ BndN, (n.divisors.card : ℝ)
        ≤ L ^ C_beta * ((X : ℝ) * Real.sqrt ((12 * κ + 3 / (X : ℝ)) * (1 + L) ^ 3)) :=
          mul_le_mul_of_nonneg_left hsum_le hLCb_nn
      _ = L ^ C_beta * (X : ℝ) * Real.sqrt ((12 * κ + 3 / (X : ℝ)) * (1 + L) ^ 3) := by ring
  -- Step 3: Collapse interior boxes per b < K into ONE interval Ioc W (M_max b)
  let isInt : ℕ × ℕ → Prop := fun ab =>
    0 < (pt ab.1 + 1) * (pt ab.2 + 1) ∧ pt (ab.1 + 1) * pt (ab.2 + 1) ≤ X - 1
  let A_of : ℕ → Finset ℕ := fun b => (range K).filter (fun a => pt (a + 1) * pt (b + 1) ≤ X - 1)
  let M_max : ℕ → ℕ := fun b =>
    if hne : (A_of b).Nonempty then pt ((A_of b).max' hne + 1) else W
  have hMmax_prod : ∀ b < K, W < M_max b → M_max b * pt (b + 1) < X := by
    intro b _ hgt
    dsimp only [M_max] at hgt ⊢
    split_ifs at hgt ⊢ with hne
    · have hmem := (mem_filter.mp (Finset.max'_mem (A_of b) hne)).2
      omega
    · omega
  have hMmax_le_X : ∀ b < K, M_max b ≤ X := by
    intro b hb
    by_cases hgt : W < M_max b
    · have hp := hMmax_prod b hb hgt
      have hpt1 : 1 ≤ pt (b + 1) := by have := hW_le_pt (b + 1); omega
      have h1 : M_max b * 1 ≤ M_max b * pt (b + 1) := Nat.mul_le_mul_left _ hpt1
      omega
    · dsimp only [M_max] at hgt ⊢
      split_ifs with hne
      · have hmem := (mem_filter.mp (Finset.max'_mem (A_of b) hne)).2
        have hpt1 : 1 ≤ pt (b + 1) := by have := hW_le_pt (b + 1); omega
        have h1 : pt ((A_of b).max' hne + 1) * 1 ≤ pt ((A_of b).max' hne + 1) * pt (b + 1) := Nat.mul_le_mul_left _ hpt1
        omega
      · exact hW_le_X
  have hcollapse :
      (∑ ab ∈ (range K ×ˢ range K).filter isInt,
        ∑ m ∈ Ibox ab.1, ∑ n ∈ Ibox ab.2, αC m * βC n * F_J (m * n + h)) =
      ∑ b ∈ range K, ∑ m ∈ Ioc W (M_max b), ∑ n ∈ Ibox b, αC m * βC n * F_J (m * n + h) := by
    have hsw :
        (∑ ab ∈ (range K ×ˢ range K).filter isInt,
          ∑ m ∈ Ibox ab.1, ∑ n ∈ Ibox ab.2, αC m * βC n * F_J (m * n + h)) =
        ∑ b ∈ range K, ∑ a ∈ A_of b,
          ∑ m ∈ Ibox a, ∑ n ∈ Ibox b, αC m * βC n * F_J (m * n + h) := by
      rw [Finset.sum_filter, Finset.sum_product_right]
      refine sum_congr rfl fun b _ => ?_
      dsimp only [A_of]; rw [Finset.sum_filter]
      refine sum_congr rfl fun a _ => ?_
      have hpos_int : 0 < (pt a + 1) * (pt b + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
      by_cases hle : pt (a + 1) * pt (b + 1) ≤ X - 1
      · rw [ite_eq_left ⟨hpos_int, hle⟩, ite_eq_left hle]
      · rw [ite_eq_right (fun hc => hle hc.2), ite_eq_right hle]
    rw [hsw]
    refine sum_congr rfl fun b _ => ?_
    dsimp only [M_max]
    split_ifs with hne
    · set a_max := (A_of b).max' hne
      have hAb_eq : A_of b = range (a_max + 1) := by
        ext a; simp only [A_of, mem_filter, mem_range]
        constructor
        · intro ha
          have hle : a ≤ a_max := Finset.le_max' (A_of b) a (mem_filter.mpr ⟨mem_range.mpr ha.1, ha.2⟩)
          omega
        · intro ha
          have hmax_mem := mem_filter.mp (Finset.max'_mem (A_of b) hne)
          have haK : a < K := by have := mem_range.mp hmax_mem.1; omega
          have hmono : pt (a + 1) ≤ pt (a_max + 1) := ChowlaBoxRamare.geomPt_mono hκ0.le (by omega)
          exact ⟨haK, (Nat.mul_le_mul_right _ hmono).trans hmax_mem.2⟩
      rw [hAb_eq]
      have hmax_mem := (mem_filter.mp (Finset.max'_mem (A_of b) hne)).2
      have hpt_le_X : pt (a_max + 1) ≤ X := by
        have hpt1 : 1 ≤ pt (b + 1) := by have := hW_le_pt (b + 1); omega
        have hmax_mem' : pt (a_max + 1) * pt (b + 1) ≤ X - 1 := hmax_mem
        have h1 : pt (a_max + 1) * 1 ≤ pt (a_max + 1) * pt (b + 1) := Nat.mul_le_mul_left _ hpt1
        omega
      -- Ioc_partition_geomPt on H' = pt (a_max + 1) with K = a_max + 1
      have hpart := ChowlaBoxRamare.Ioc_partition_geomPt (W := W) (H' := pt (a_max + 1)) (K := a_max + 1)
        hκ0.le le_rfl (fun m => ∑ n ∈ Ibox b, αC m * βC n * F_J (m * n + h))
      rw [hpart]
      refine sum_congr rfl fun a ha => ?_
      have hIeq : Ibox a = (Ioc (pt a) (pt (a + 1))).filter (fun m => m ≤ pt (a_max + 1)) := by
        ext m; simp only [Ibox, mem_filter, mem_Ioc]
        have hmono : pt (a + 1) ≤ pt (a_max + 1) :=
          ChowlaBoxRamare.geomPt_mono hκ0.le (Nat.succ_le_of_lt (mem_range.mp ha))
        constructor
        · rintro ⟨⟨h1, h2⟩, _⟩; exact ⟨⟨h1, h2⟩, h2.trans hmono⟩
        · rintro ⟨⟨h1, h2⟩, _⟩; exact ⟨⟨h1, h2⟩, (h2.trans hmono).trans hpt_le_X⟩
      rw [hIeq]
    · have hempty : A_of b = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      rw [hempty, sum_empty]
      have hIempty : Ioc W W = ∅ := by ext x; simp only [mem_Ioc, notMem_empty, iff_false]; omega
      rw [hIempty, sum_empty]
  -- Decompose at W₀ on both sides of the interval, with the same dyadic bound.
  set Bbox : ℝ :=
    6 * ((⌊2 * L⌋₊ + 3 : ℕ) : ℝ) * (24 : ℝ) ^ k * (X : ℝ) * L ^ (-A_pos / 2) +
    8 * (k : ℝ) * L ^ C_beta * (X : ℝ) / Real.exp (L ^ (ε / 8)) +
    (X : ℝ) * L ^ (C_beta - A_pos - 5)
  have hBbox_nn : 0 ≤ Bbox := by dsimp [Bbox]; positivity
  have hper_b : ∀ b ∈ range K,
      ‖∑ m ∈ Ioc W (M_max b), ∑ n ∈ Ibox b, αC m * βC n * F_J (m * n + h)‖ ≤
      4 * L * Bbox + (4 * L + 4 * (W₀ : ℝ)) * L ^ C_beta *
          (if W < M_max b then ((Ibox b).card : ℝ) else 0) := by
    intro b hb
    have hbK := mem_range.mp hb
    by_cases hMgt : W < M_max b
    · rw [ite_eq_left hMgt, mul_assoc (4 * L + _)]
      refine interval_dyadic (fun m => ∑ n ∈ Ibox b, αC m * βC n * F_J (m * n + h))
        hW₀ hWW (hMmax_le_X b hbK) hlogX_le_L hL1 hBbox_nn (by positivity) ?_ ?_
      · intro m _
        calc _ ≤ ∑ n ∈ Ibox b, ‖αC m * βC n * F_J (m * n + h)‖ := norm_sum_le _ _
          _ ≤ ∑ _n ∈ Ibox b, L ^ C_beta := sum_le_sum fun n _ => by
            rw [norm_mul, norm_mul]
            have h1 : ‖αC m‖ ≤ 1 := by dsimp [αC]; rw [Complex.norm_real, Real.norm_eq_abs]; exact hα₀_bd _
            have h2 : ‖βC n‖ ≤ L ^ C_beta := by dsimp [βC]; rw [Complex.norm_real, Real.norm_eq_abs]; exact hβgood_bd n
            have h12 : ‖αC m‖ * ‖βC n‖ ≤ L ^ C_beta :=
              (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
            exact (mul_le_mul h12 (hF.bd _) (norm_nonneg _) hLCb_nn).trans_eq (mul_one _)
          _ = L ^ C_beta * ((Ibox b).card : ℝ) := by simp [mul_comm]
      intro M hWM h2M_le
      set N := pt b
      have hWN : W₀ ≤ N := hWW.trans (hW_le_pt b)
      have hprod_lt : M_max b * pt (b + 1) < X := hMmax_prod b hbK hMgt
      have hMN_le : M * N ≤ X := by
        have h1 : M ≤ M_max b := by omega
        have h2 : N ≤ pt (b + 1) := ChowlaBoxRamare.geomPt_mono hκ0.le (Nat.le_succ b)
        exact (Nat.mul_le_mul h1 h2).trans hprod_lt.le
      let β_b : ℕ → ℂ := fun n => if n ∈ Ibox b then βC n else 0
      let α_std : ℕ → ℂ := fun m =>
        (if m.Coprime h then (1 : ℂ) else 0) * ((moebius m : ℤ) : ℂ) * GoldbachQuasiRh.q25 z m
      have hIbox_sub : Ibox b ⊆ Ioc N (2 * N) := fun n hn => by
        have h1 := mem_Ioc.mp (mem_filter.mp hn).1
        exact mem_Ioc.mpr ⟨h1.1, h1.2.trans (ChowlaBoxRamare.geomPt_succ_le_two_mul hW4 hκ0.le (by linarith) b)⟩
      have hα_eq : ∀ m ∈ Ioc M (2 * M), αC m = α_std m := fun m hm => by
        have hm1 : 1 ≤ m := by have := (mem_Ioc.mp hm).1; omega
        dsimp only [αC, α₀, α_std, GoldbachQuasiRh.q25]
        by_cases hc : m.Coprime h
        · rw [ite_eq_left hc, one_mul]
          by_cases hr : ∀ p ∈ m.primeFactors, z < p
          · rw [ite_eq_left (show m.Coprime h ∧ ChowlaCore.isRough z m from ⟨hc, hm1, hr⟩), ite_eq_left hr, mul_one, Complex.ofReal_intCast]
          · rw [ite_eq_right (fun hbad : m.Coprime h ∧ ChowlaCore.isRough z m => hr hbad.2.2), ite_eq_right hr, mul_zero, Complex.ofReal_zero]
        · rw [ite_eq_right (fun hbad : m.Coprime h ∧ ChowlaCore.isRough z m => hc hbad.1), ite_eq_right hc, zero_mul, zero_mul, Complex.ofReal_zero]
      have hsum_eq :
          (∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ibox b, αC m * βC n * F_J (m * n + h)) =
          ∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N), α_std m * β_b n * F_J (m * n + h) := by
        refine sum_congr rfl fun m hm => ?_
        rw [← Finset.sum_subset hIbox_sub]
        · refine sum_congr rfl fun n hn => by dsimp [β_b]; rw [ite_eq_left hn, hα_eq m hm]
        · intro n _ hnot; dsimp [β_b]; rw [ite_eq_right hnot]; ring
      rw [hsum_eq]
      have hβb_bd : ∀ n ∈ Ioc N (2 * N), ‖β_b n‖ ≤ L ^ C_beta := fun n _ => by
        dsimp only [β_b]; split_ifs
        · dsimp [βC]; rw [Complex.norm_real, Real.norm_eq_abs]; exact hβgood_bd n
        · rw [norm_zero]; positivity
      have hβb_cop : ∀ n ∈ Ioc N (2 * N), β_b n ≠ 0 → n.Coprime h := fun n _ hnz => by
        dsimp only [β_b, βC, β_good, β_raw] at hnz
        split_ifs at hnz with h1 h2 h3
        · exact h3.1
        all_goals simp at hnz
      have hmn_lt : ∀ m ∈ Ioc M (2 * M), ∀ n ∈ Ioc N (2 * N), β_b n ≠ 0 → m * n < X := fun m hm n _ hnz => by
        have hnBox : n ∈ Ibox b := by
          dsimp only [β_b] at hnz; by_contra hnot; rw [ite_eq_right hnot] at hnz; exact hnz rfl
        have hm2 := (mem_Ioc.mp hm).2
        have hn2 := (mem_Ioc.mp (mem_filter.mp hnBox).1).2
        exact (Nat.mul_le_mul (hm2.trans h2M_le) hn2).trans_lt hprod_lt
      have hbox_bd := Ogp.Fwd.typeII_single_dyadic_box_bound (ε := ε) (A0 := A0) (A_pos := A_pos) (C_beta := C_beta)
        (H := H) (X := X) (h := h) (M := M) (N := N) (k := k)
        hε0 hH hX1 hh hhX (by omega) (by omega) hMN_le hApos hCb hP hV_eq hV_bd
        (fun i p hp => ⟨(hpool_hi i p hp).1, (hpool_hi i p hp).2.1, (hpool_hi i p hp).2.2.trans hWM⟩)
        hpMin4 ha_lt β_b F_J σ F_q hβb_bd hmn_lt hF
        (fun Q hQ hMN_big j hj => by rw [← hz_eq]; exact hMaj Q hQ M N β_b j hWM hWN hMN_le hMN_big hβb_bd hβb_cop hj)
        (fun Q hQ hMN_big j hj => by rw [← hz_eq]; exact hMin Q hQ M N β_b j hWM hWN hMN_le hMN_big hβb_bd hβb_cop hj)
      dsimp only at hbox_bd
      simpa only [← hz_eq] using hbox_bd
    · rw [ite_eq_right hMgt, Ioc_eq_empty hMgt, sum_empty, norm_zero, mul_zero]
      positivity
  have hint_bd :
      ‖∑ ab ∈ (range K ×ˢ range K).filter isInt, ∑ m ∈ Ibox ab.1, ∑ n ∈ Ibox ab.2,
        αC m * βC n * F_J (m * n + h)‖ ≤
      (K : ℝ) * (4 * L) * Bbox + (8 * L) * (X : ℝ) * L ^ (C_beta - A_pos) := by
    -- Disjoint union of Ibox b for b with W < M_max b lies inside Icc 1 (X / W)
    have hsum_Ibox :
        (∑ b ∈ range K, if W < M_max b then ((Ibox b).card : ℝ) else 0) ≤ (X : ℝ) / (W : ℝ) := by
      rw [← Finset.sum_filter, ← Nat.cast_sum]
      have hdisj : Set.PairwiseDisjoint (((range K).filter (fun b => W < M_max b)) : Set ℕ) Ibox := by
        intro b1 _ b2 _ hne
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro n h1 h2
        have hI1 := mem_Ioc.mp (mem_filter.mp h1).1
        have hI2 := mem_Ioc.mp (mem_filter.mp h2).1
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := ChowlaBoxRamare.geomPt_mono hκ0.le (show b1 + 1 ≤ b2 by omega) (W := W)
          dsimp [pt] at hI1 hI2; omega
        · have := ChowlaBoxRamare.geomPt_mono hκ0.le (show b2 + 1 ≤ b1 by omega) (W := W)
          dsimp [pt] at hI1 hI2; omega
      have hsub_XW : ((range K).filter (fun b => W < M_max b)).biUnion Ibox ⊆ Icc 1 (X / W) := by
        intro n hn
        rcases mem_biUnion.mp hn with ⟨b, hb, hnB⟩
        rcases mem_filter.mp hb with ⟨hbK, hgt⟩
        have hI := mem_Ioc.mp (mem_filter.mp hnB).1
        have hp := hMmax_prod b (mem_range.mp hbK) hgt
        have hWn : W * n < X := (Nat.mul_le_mul hgt.le hI.2).trans_lt hp
        have hn1 : 1 ≤ n := by have := hW_le_pt b; omega
        exact mem_Icc.mpr ⟨hn1, (Nat.le_div_iff_mul_le hW1).mpr (by rw [mul_comm]; exact hWn.le)⟩
      have hcard_nat : ∑ b ∈ (range K).filter (fun b => W < M_max b), (Ibox b).card ≤ X / W := by
        rw [← Finset.card_biUnion hdisj]
        exact (card_le_card hsub_XW).trans (by simp [Nat.card_Icc])
      calc ((∑ b ∈ (range K).filter (fun b => W < M_max b), (Ibox b).card : ℕ) : ℝ)
          ≤ ((X / W : ℕ) : ℝ) := by exact_mod_cast hcard_nat
        _ ≤ (X : ℝ) / (W : ℝ) := (le_div_iff₀ (Nat.cast_pos.mpr hW1)).mpr (by exact_mod_cast Nat.div_mul_le_self X W)
    have hW₀' : (1 : ℝ) ≤ W₀ := by exact_mod_cast hW₀
    have hcost : (4 * L + 4 * (W₀ : ℝ)) * L ^ C_beta * ((X : ℝ) / W) ≤
        8 * L * (X : ℝ) * L ^ (C_beta - A_pos) := by
      calc
        _ ≤ (8 * L * (W₀ : ℝ)) * L ^ C_beta * ((X : ℝ) / W) := by
          have h1 : 4 * L + 4 * (W₀ : ℝ) ≤ 8 * L * W₀ := by nlinarith
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hLCb_nn) (by positivity)
        _ = 8 * L * (X : ℝ) * (L ^ C_beta * ((W₀ : ℝ) / W)) := by ring
        _ ≤ 8 * L * (X : ℝ) * (L ^ C_beta * L ^ (-A_pos)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hW0W hLCb_nn) (by positivity)
        _ = _ := by rw [← Real.rpow_add hLpos, sub_eq_add_neg]
    rw [hcollapse]
    refine ((norm_sum_le _ _).trans (sum_le_sum hper_b)).trans ?_
    rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum, ← mul_assoc]
    exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left hsum_Ibox (by positivity)).trans hcost)
  -- Combine the truncation, geometric boundary and interior estimates.
  have hgood_bound :
      |∑ m ∈ Ioc W X, ∑ n ∈ Ioc W X, if m * n < X then α₀ m * β_good n * F_J_R (m * n + h) else 0| ≤
      L ^ C_beta * (X : ℝ) * Real.sqrt ((12 * κ + 3 / (X : ℝ)) * (1 + L) ^ 3) +
      (K : ℝ) * (4 * L) * Bbox +
      (8 * L) * (X : ℝ) * L ^ (C_beta - A_pos) := by
    have htri1 :
        ‖∑ m ∈ Ioc W X, ∑ n ∈ Ioc W X, if 0 < m * n ∧ m * n ≤ X - 1 then αC m * βC n * F_J (m * n + h) else 0‖ ≤
        ‖(∑ m ∈ Ioc W X, ∑ n ∈ Ioc W X, if 0 < m * n ∧ m * n ≤ X - 1 then αC m * βC n * F_J (m * n + h) else 0) -
          ∑ ab ∈ (range K ×ˢ range K).filter isInt, ∑ m ∈ Ibox ab.1, ∑ n ∈ Ibox ab.2, αC m * βC n * F_J (m * n + h)‖ +
        ‖∑ ab ∈ (range K ×ˢ range K).filter isInt, ∑ m ∈ Ibox ab.1, ∑ n ∈ Ibox ab.2, αC m * βC n * F_J (m * n + h)‖ := by
      have := norm_add_le
        ((∑ m ∈ Ioc W X, ∑ n ∈ Ioc W X, if 0 < m * n ∧ m * n ≤ X - 1 then αC m * βC n * F_J (m * n + h) else 0) -
          ∑ ab ∈ (range K ×ˢ range K).filter isInt, ∑ m ∈ Ibox ab.1, ∑ n ∈ Ibox ab.2, αC m * βC n * F_J (m * n + h))
        (∑ ab ∈ (range K ×ˢ range K).filter isInt, ∑ m ∈ Ibox ab.1, ∑ n ∈ Ibox ab.2, αC m * βC n * F_J (m * n + h))
      rwa [sub_add_cancel] at this
    have hbox' :
        ‖(∑ m ∈ Ioc W X, ∑ n ∈ Ioc W X, if 0 < m * n ∧ m * n ≤ X - 1 then αC m * βC n * F_J (m * n + h) else 0) -
          ∑ ab ∈ (range K ×ˢ range K).filter isInt, ∑ m ∈ Ibox ab.1, ∑ n ∈ Ibox ab.2, αC m * βC n * F_J (m * n + h)‖ ≤
        L ^ C_beta * (X : ℝ) * Real.sqrt ((12 * κ + 3 / (X : ℝ)) * (1 + L) ^ 3) :=
      hbox.trans hBnd_bound
    exact hlhs_box_eq.trans (htri1.trans ((add_le_add hbox' hint_bd).trans_eq (add_assoc _ _ _).symm))
  have htri_all :
      |∑ m ∈ Ioc W X, ∑ n ∈ Ioc W X, if m * n < X then α₀ m * β_raw n * F_J_R (m * n + h) else 0| ≤
      |∑ m ∈ Ioc W X, ∑ n ∈ Ioc W X, if m * n < X then α₀ m * β_good n * F_J_R (m * n + h) else 0| +
      |(∑ m ∈ Ioc W X, ∑ n ∈ Ioc W X, if m * n < X then α₀ m * β_raw n * F_J_R (m * n + h) else 0) -
       (∑ m ∈ Ioc W X, ∑ n ∈ Ioc W X, if m * n < X then α₀ m * β_good n * F_J_R (m * n + h) else 0)| := by
    have := abs_add_le
      (∑ m ∈ Ioc W X, ∑ n ∈ Ioc W X, if m * n < X then α₀ m * β_good n * F_J_R (m * n + h) else 0)
      ((∑ m ∈ Ioc W X, ∑ n ∈ Ioc W X, if m * n < X then α₀ m * β_raw n * F_J_R (m * n + h) else 0) -
       (∑ m ∈ Ioc W X, ∑ n ∈ Ioc W X, if m * n < X then α₀ m * β_good n * F_J_R (m * n + h) else 0))
    rwa [add_sub_cancel] at this
  exact htri_all.trans ((add_le_add hgood_bound htrunc_global).trans_eq (by dsimp only [Bbox]; ring))

end Ogp.Fwd
