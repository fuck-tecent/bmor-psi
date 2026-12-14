import Conjectures.Cuts.Taskd7633dd858178f9bdbc49612
import Conjectures.EmberEdisonNumberTheory.FrontierWeakGoldbachSemiprimeWindow.Goldbach.Defs

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.MajorArcGRHAux (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach

open Finset

lemma norm_e_sub_e_le (x y : ℝ) : ‖e x - e y‖ ≤ 2 * Real.pi * |x - y| := by
  have hx : e x = e y * Complex.exp (Complex.I * ((2 * Real.pi * (x - y) : ℝ) : ℂ)) := by
    unfold e
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have h1 : e x - e y =
      e y * (Complex.exp (Complex.I * ((2 * Real.pi * (x - y) : ℝ) : ℂ)) - 1) := by
    rw [hx]
    ring
  rw [h1, norm_mul, norm_e, one_mul]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]

theorem abel_identity (c : ℕ → ℂ) (β : ℝ) (N : ℕ) :
    ∑ m ∈ Icc 1 N, c m * e ((m : ℝ) * β) =
      (∑ m ∈ Icc 1 N, c m) * e ((N : ℝ) * β) -
        ∑ k ∈ range N, (∑ m ∈ Icc 1 k, c m) *
          (e (((k + 1 : ℕ) : ℝ) * β) - e ((k : ℝ) * β)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 N),
      Finset.sum_Icc_succ_top (Nat.le_add_left 1 N), Finset.sum_range_succ, ih]
    ring

theorem abel_bound (c : ℕ → ℂ) (N : ℕ) (β B : ℝ)
    (hB : ∀ M ≤ N, ‖∑ m ∈ Icc 1 M, c m‖ ≤ B) :
    ‖∑ m ∈ Icc 1 N, c m * e ((m : ℝ) * β)‖ ≤ (1 + 2 * Real.pi * N * |β|) * B := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Nat.zero_le _))
  rw [abel_identity]
  have h1 : ‖(∑ m ∈ Icc 1 N, c m) * e ((N : ℝ) * β)‖ ≤ B := by
    rw [norm_mul, norm_e, mul_one]
    exact hB N le_rfl
  have h2 : ‖∑ k ∈ range N, (∑ m ∈ Icc 1 k, c m) *
      (e (((k + 1 : ℕ) : ℝ) * β) - e ((k : ℝ) * β))‖ ≤ N * (B * (2 * Real.pi * |β|)) := by
    have hterm : ∀ k ∈ range N, ‖(∑ m ∈ Icc 1 k, c m) *
        (e (((k + 1 : ℕ) : ℝ) * β) - e ((k : ℝ) * β))‖ ≤ B * (2 * Real.pi * |β|) := by
      intro k hk
      rw [norm_mul]
      have hk' : k ≤ N := (Finset.mem_range.mp hk).le
      have hd : ‖e (((k + 1 : ℕ) : ℝ) * β) - e ((k : ℝ) * β)‖ ≤ 2 * Real.pi * |β| := by
        have hsub : ((k + 1 : ℕ) : ℝ) * β - (k : ℝ) * β = β := by
          push_cast
          ring
        have := norm_e_sub_e_le (((k + 1 : ℕ) : ℝ) * β) ((k : ℝ) * β)
        rwa [hsub] at this
      exact mul_le_mul (hB k hk') hd (norm_nonneg _) hB0
    calc ‖∑ k ∈ range N, (∑ m ∈ Icc 1 k, c m) *
          (e (((k + 1 : ℕ) : ℝ) * β) - e ((k : ℝ) * β))‖
        ≤ ∑ k ∈ range N, ‖(∑ m ∈ Icc 1 k, c m) *
          (e (((k + 1 : ℕ) : ℝ) * β) - e ((k : ℝ) * β))‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ range N, B * (2 * Real.pi * |β|) := Finset.sum_le_sum hterm
      _ = N * (B * (2 * Real.pi * |β|)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  calc ‖(∑ m ∈ Icc 1 N, c m) * e ((N : ℝ) * β) -
        ∑ k ∈ range N, (∑ m ∈ Icc 1 k, c m) *
          (e (((k + 1 : ℕ) : ℝ) * β) - e ((k : ℝ) * β))‖
      ≤ ‖(∑ m ∈ Icc 1 N, c m) * e ((N : ℝ) * β)‖ +
        ‖∑ k ∈ range N, (∑ m ∈ Icc 1 k, c m) *
          (e (((k + 1 : ℕ) : ℝ) * β) - e ((k : ℝ) * β))‖ := norm_sub_le _ _
    _ ≤ B + N * (B * (2 * Real.pi * |β|)) := add_le_add h1 h2
    _ = (1 + 2 * Real.pi * N * |β|) * B := by ring

section Characters

variable {q : ℕ} [NeZero q]

end Characters

lemma norm_muOverPhi_le_one (q : ℕ) (hq : 0 < q) : ‖muOverPhi q‖ ≤ 1 := by
  unfold muOverPhi
  rw [norm_div, Complex.norm_intCast, Complex.norm_natCast]
  have h1 : |((ArithmeticFunction.moebius q : ℤ) : ℝ)| ≤ 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := q)
  have h2 : (1 : ℝ) ≤ (q.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hq
  rw [div_le_one (by linarith)]
  linarith

def CharSumBound (K : ℝ) : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (M : ℕ), 2 ≤ M →
    ‖(∑ n ∈ Icc 1 M, vM n * χ (n : ZMod q)) - (if χ = 1 then (((M : ℝ)) : ℂ) else 0)‖ ≤
      K * Real.sqrt M * Real.log (2 * q * M) ^ 2

theorem coprime_sum_identity {q : ℕ} [NeZero q] (F : ZMod q → ℂ) (M : ℕ) :
    ∑ χ : DirichletCharacter ℂ q, gcoef F χ *
        ((∑ n ∈ Icc 1 M, vM n * χ (n : ZMod q)) -
          (if χ = 1 then (((M : ℝ)) : ℂ) else 0)) =
      (q.totient : ℂ) *
          (∑ n ∈ (Icc 1 M).filter (fun n => n.Coprime q), vM n * F (n : ZMod q)) -
        (∑ y : (ZMod q)ˣ, F (y : ZMod q)) * (M : ℂ) := by
  have hA : ∑ χ : DirichletCharacter ℂ q,
      gcoef F χ * (∑ n ∈ Icc 1 M, vM n * χ (n : ZMod q)) =
      (q.totient : ℂ) *
        ∑ n ∈ (Icc 1 M).filter (fun n => n.Coprime q), vM n * F (n : ZMod q) := by
    calc ∑ χ : DirichletCharacter ℂ q, gcoef F χ * (∑ n ∈ Icc 1 M, vM n * χ (n : ZMod q))
        = ∑ χ : DirichletCharacter ℂ q, ∑ n ∈ Icc 1 M,
            vM n * (χ (n : ZMod q) * gcoef F χ) := by
          refine Finset.sum_congr rfl fun χ _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun n _ => by ring
      _ = ∑ n ∈ Icc 1 M, vM n *
            ∑ χ : DirichletCharacter ℂ q, χ (n : ZMod q) * gcoef F χ := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun n _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ n ∈ Icc 1 M,
            if n.Coprime q then (q.totient : ℂ) * (vM n * F (n : ZMod q)) else 0 := by
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [sum_char_natCast_mul_gcoef]
          split_ifs
          · ring
          · rw [mul_zero]
      _ = (q.totient : ℂ) *
            ∑ n ∈ (Icc 1 M).filter (fun n => n.Coprime q), vM n * F (n : ZMod q) := by
          rw [← Finset.sum_filter, Finset.mul_sum]
  have hB : ∑ χ : DirichletCharacter ℂ q,
      gcoef F χ * (if χ = 1 then (((M : ℝ)) : ℂ) else 0) =
      (∑ y : (ZMod q)ˣ, F (y : ZMod q)) * (M : ℂ) := by
    refine (Finset.sum_eq_single (1 : DirichletCharacter ℂ q) ?_ ?_).trans ?_
    · intro χ _ hχ
      rw [if_neg hχ, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
    · rw [if_pos rfl, Complex.ofReal_natCast]
      congr 1
      unfold gcoef
      exact Finset.sum_congr rfl fun y _ => by rw [MulChar.one_apply_coe, one_mul]
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, hA, hB]

theorem coprime_part_bound {q : ℕ} [NeZero q] {a : ℕ} (ha : a.Coprime q) (M : ℕ) (E : ℝ)
    (hE : ∀ χ : DirichletCharacter ℂ q,
      ‖(∑ n ∈ Icc 1 M, vM n * χ (n : ZMod q)) -
        (if χ = 1 then (((M : ℝ)) : ℂ) else 0)‖ ≤ E) :
    ‖(∑ n ∈ (Icc 1 M).filter (fun n => n.Coprime q), vM n * e ((n : ℝ) * ((a : ℝ) / q))) -
        muOverPhi q * (M : ℂ)‖ ≤ Real.sqrt q.totient * E := by
  have hφ : 0 < (q.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hφC : (q.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime a q).mpr ha
  have hram : ∑ y : (ZMod q)ˣ, ZMod.stdAddChar ((a : ZMod q) * (y : ZMod q)) =
      ((ArithmeticFunction.moebius q : ℤ) : ℂ) := by
    rw [← hu]
    exact sum_units_stdAddChar_mul q u
  have hid := coprime_sum_identity (fun x : ZMod q => ZMod.stdAddChar ((a : ZMod q) * x)) M
  have hbound := norm_sum_gcoef_mul_le (fun x : ZMod q => ZMod.stdAddChar ((a : ZMod q) * x))
    (fun z => (norm_stdAddChar q _).le) _ E hE
  rw [hid] at hbound
  simp only [hram, stdAddChar_mul_natCast] at hbound
  have hkey : ∀ S : ℂ, S - muOverPhi q * (M : ℂ) =
      ((q.totient : ℂ))⁻¹ * ((q.totient : ℂ) * S -
        ((ArithmeticFunction.moebius q : ℤ) : ℂ) * (M : ℂ)) := by
    intro S
    rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hφC, one_mul]
    unfold muOverPhi
    ring
  rw [hkey, norm_mul, norm_inv, Complex.norm_natCast]
  calc (q.totient : ℝ)⁻¹ * ‖(q.totient : ℂ) *
        (∑ n ∈ (Icc 1 M).filter (fun n => n.Coprime q),
          vM n * e ((n : ℝ) * ((a : ℝ) / q))) -
        ((ArithmeticFunction.moebius q : ℤ) : ℂ) * (M : ℂ)‖
      ≤ (q.totient : ℝ)⁻¹ * ((q.totient : ℝ) * Real.sqrt q.totient * E) :=
        mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hφ.le)
    _ = Real.sqrt q.totient * E := by
        field_simp

theorem partial_sum_bound {K : ℝ} (hK : 0 < K) (hχ : CharSumBound K) (q a : ℕ) (hq : 0 < q)
    (ha : a.Coprime q) (N : ℕ) (hN : 2 ≤ N) (M : ℕ) (hM : M ≤ N) :
    ‖∑ m ∈ Icc 1 M, (vM m * e ((m : ℝ) * ((a : ℝ) / q)) - muOverPhi q)‖ ≤
      (K + 2) * Real.sqrt ((q : ℝ) * N) * Real.log (2 * q * N) ^ 2 := by
  have : NeZero q := ⟨hq.ne'⟩
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    norm_num at this ⊢
    linarith
  have hqN4 : (4 : ℝ) ≤ 2 * q * N := by nlinarith
  have hL1 : 1 ≤ Real.log (2 * q * N) := by
    have h4 : Real.log 4 ≤ Real.log (2 * q * N) := Real.log_le_log (by norm_num) hqN4
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    linarith
  have hL0 : 0 ≤ Real.log (2 * q * N) := by linarith
  have hsqrt1 : 1 ≤ Real.sqrt ((q : ℝ) * N) := by
    rw [Real.one_le_sqrt]
    nlinarith
  have hLsq1 : 1 ≤ Real.log (2 * q * N) ^ 2 := one_le_pow₀ hL1
  have hB1 : 1 ≤ (K + 2) * Real.sqrt ((q : ℝ) * N) * Real.log (2 * q * N) ^ 2 := by
    have h1 : (1 : ℝ) ≤ (K + 2) * Real.sqrt ((q : ℝ) * N) := by nlinarith
    nlinarith
  rcases lt_or_ge M 2 with hM2 | hM2
  · interval_cases M
    · simp only [Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.sum_empty, norm_zero]
      linarith
    · rw [Finset.Icc_self, Finset.sum_singleton]
      have hv : vM 1 = 0 := by
        unfold vM
        rw [ArithmeticFunction.vonMangoldt_apply_one, Complex.ofReal_zero]
      rw [hv, zero_mul, zero_sub, norm_neg]
      exact (norm_muOverPhi_le_one q hq).trans hB1
  · have hsplit : ∑ m ∈ Icc 1 M, (vM m * e ((m : ℝ) * ((a : ℝ) / q)) - muOverPhi q) =
        ((∑ n ∈ (Icc 1 M).filter (fun n => n.Coprime q),
            vM n * e ((n : ℝ) * ((a : ℝ) / q))) - muOverPhi q * (M : ℂ)) +
          ∑ n ∈ (Icc 1 M).filter (fun n => ¬ n.Coprime q),
            vM n * e ((n : ℝ) * ((a : ℝ) / q)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
        ← Finset.sum_filter_add_sum_filter_not (Icc 1 M) (fun n => n.Coprime q),
        Nat.add_sub_cancel]
      ring
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    have h1 := coprime_part_bound ha M (K * Real.sqrt M * Real.log (2 * q * M) ^ 2)
      (fun χ => hχ q χ M hM2)
    have h2 := norm_noncoprime_part_le q hq M ((a : ℝ) / q)
    have hMN : (M : ℝ) ≤ N := by exact_mod_cast hM
    have hM2' : (2 : ℝ) ≤ M := by exact_mod_cast hM2
    have hφq : Real.sqrt (q.totient : ℝ) ≤ Real.sqrt q :=
      Real.sqrt_le_sqrt (by exact_mod_cast Nat.totient_le q)
    have hsM : Real.sqrt (M : ℝ) ≤ Real.sqrt N := Real.sqrt_le_sqrt hMN
    have hqM : (2 : ℝ) * q * M ≤ 2 * q * N := by nlinarith
    have hlogM : Real.log (2 * q * M) ≤ Real.log (2 * q * N) :=
      Real.log_le_log (by positivity) hqM
    have hlogM0 : 0 ≤ Real.log (2 * q * M) := Real.log_nonneg (by nlinarith)
    have hlogsq : Real.log (2 * q * M) ^ 2 ≤ Real.log (2 * q * N) ^ 2 :=
      pow_le_pow_left₀ hlogM0 hlogM 2
    have hA : Real.sqrt q.totient * (K * Real.sqrt M * Real.log (2 * q * M) ^ 2) ≤
        K * Real.sqrt ((q : ℝ) * N) * Real.log (2 * q * N) ^ 2 := by
      rw [Real.sqrt_mul (by positivity) (N : ℝ)]
      calc Real.sqrt q.totient * (K * Real.sqrt M * Real.log (2 * q * M) ^ 2)
          ≤ Real.sqrt q * (K * Real.sqrt N * Real.log (2 * q * N) ^ 2) := by
            gcongr
        _ = K * (Real.sqrt q * Real.sqrt N) * Real.log (2 * q * N) ^ 2 := by ring
    have hBnc : (Nat.log 2 M : ℝ) * Real.log q ≤ 2 * Real.log (2 * q * N) ^ 2 := by
      have h3 := natLog_two_mul_log_two_le M (by omega)
      have hlogMN : Real.log M ≤ Real.log (2 * q * N) :=
        Real.log_le_log (by positivity) (by nlinarith)
      have hlogq : Real.log q ≤ Real.log (2 * q * N) :=
        Real.log_le_log (by positivity) (by nlinarith)
      have hlogq0 : 0 ≤ Real.log q := Real.log_nonneg hq1
      have hn0 : (0 : ℝ) ≤ Nat.log 2 M := Nat.cast_nonneg _
      have hnl : (Nat.log 2 M : ℝ) ≤ 2 * Real.log (2 * q * N) := by nlinarith
      calc (Nat.log 2 M : ℝ) * Real.log q
          ≤ (2 * Real.log (2 * q * N)) * Real.log (2 * q * N) :=
            mul_le_mul hnl hlogq hlogq0 (by linarith)
        _ = 2 * Real.log (2 * q * N) ^ 2 := by ring
    have hfin : 2 * Real.log (2 * q * N) ^ 2 ≤
        2 * Real.sqrt ((q : ℝ) * N) * Real.log (2 * q * N) ^ 2 := by
      have := mul_le_mul_of_nonneg_right hsqrt1
        (by positivity : (0 : ℝ) ≤ 2 * Real.log (2 * q * N) ^ 2)
      linarith
    calc ‖(∑ n ∈ (Icc 1 M).filter (fun n => n.Coprime q),
            vM n * e ((n : ℝ) * ((a : ℝ) / q))) - muOverPhi q * (M : ℂ)‖ +
          ‖∑ n ∈ (Icc 1 M).filter (fun n => ¬ n.Coprime q),
            vM n * e ((n : ℝ) * ((a : ℝ) / q))‖
        ≤ Real.sqrt q.totient * (K * Real.sqrt M * Real.log (2 * q * M) ^ 2) +
          (Nat.log 2 M : ℝ) * Real.log q := add_le_add h1 h2
      _ ≤ K * Real.sqrt ((q : ℝ) * N) * Real.log (2 * q * N) ^ 2 +
          2 * Real.sqrt ((q : ℝ) * N) * Real.log (2 * q * N) ^ 2 :=
          (add_le_add) hA (hBnc.trans hfin)
      _ = (K + 2) * Real.sqrt ((q : ℝ) * N) * Real.log (2 * q * N) ^ 2 := by ring

theorem majorArcBound_of_charSumBound {K : ℝ} (hK : 0 < K) (hχ : CharSumBound K) :
    MajorArcBound := by
  refine ⟨2 * Real.pi * (K + 2), by positivity, ?_⟩
  intro q a N β hq ha hN
  have hrew : expSum vM N ((a : ℝ) / q + β) - muOverPhi q * expSum (fun _ => 1) N β =
      ∑ m ∈ Icc 1 N, (vM m * e ((m : ℝ) * ((a : ℝ) / q)) - muOverPhi q) *
        e ((m : ℝ) * β) := by
    unfold expSum
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hadd : (m : ℝ) * ((a : ℝ) / q + β) = (m : ℝ) * ((a : ℝ) / q) + (m : ℝ) * β := by
      ring
    rw [hadd, e_add]
    ring
  rw [hrew]
  have hBnn : 0 ≤ (K + 2) * Real.sqrt ((q : ℝ) * N) * Real.log (2 * q * N) ^ 2 := by
    positivity
  have habel := abel_bound (fun m => vM m * e ((m : ℝ) * ((a : ℝ) / q)) - muOverPhi q) N β
    ((K + 2) * Real.sqrt ((q : ℝ) * N) * Real.log (2 * q * N) ^ 2)
    (fun M hM => partial_sum_bound hK hχ q a hq ha N hN M hM)
  have hpi : (1 : ℝ) + 2 * Real.pi * N * |β| ≤ 2 * Real.pi * (1 + N * |β|) := by
    have := Real.pi_gt_three
    nlinarith [abs_nonneg β, Nat.cast_nonneg (α := ℝ) N]
  calc ‖∑ m ∈ Icc 1 N, (vM m * e ((m : ℝ) * ((a : ℝ) / q)) - muOverPhi q) *
        e ((m : ℝ) * β)‖
      ≤ (1 + 2 * Real.pi * N * |β|) *
          ((K + 2) * Real.sqrt ((q : ℝ) * N) * Real.log (2 * q * N) ^ 2) := habel
    _ ≤ (2 * Real.pi * (1 + N * |β|)) *
          ((K + 2) * Real.sqrt ((q : ℝ) * N) * Real.log (2 * q * N) ^ 2) :=
        mul_le_mul_of_nonneg_right hpi hBnn
    _ = 2 * Real.pi * (K + 2) * (1 + (N : ℝ) * |β|) * Real.sqrt ((q : ℝ) * N) *
          Real.log (2 * q * N) ^ 2 := by ring

end Goldbach
