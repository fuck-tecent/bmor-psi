import Conjectures.Cuts.Taskd7633dd858178f9bdbc49612
import Conjectures.EmberEdisonNumberTheory.FrontierWeakGoldbachSemiprimeWindow.Goldbach.Defs3
import Conjectures.EmberEdisonNumberTheory.FrontierWeakGoldbachSemiprimeWindow.Goldbach.ExceptionalAuxReal

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.ExceptionalAuxArith (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.Exc

open Finset
open scoped Classical

theorem norm_sub_le_three (S Sm M : ℂ) : ‖S - Sm‖ ≤ ‖S - M‖ + ‖Sm‖ + ‖M‖ := by
  have e : S - Sm = (S - M) - Sm + M := by ring
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)

theorem sup_bound_of_pieces {N Q0 Q : ℕ} {B₁ B₂ B₃ : ℝ} (hQ : 0 < Q)
    (h1 : ∀ (q a : ℕ) (β : ℝ), 0 < q → q ≤ Q → a.Coprime q →
      |β| ≤ 1 / (((Q : ℝ) + 1) * q) →
      ‖expSum vM N ((a : ℝ) / q + β) - muOverPhi q * expSum (fun _ => 1) N β‖ ≤ B₁)
    (h2 : ∀ (q a : ℕ) (β : ℝ), 0 < q → q ≤ Q → a.Coprime q →
      |β| ≤ 1 / (((Q : ℝ) + 1) * q) →
      ‖expSum (model Q0) N ((a : ℝ) / q + β) -
          (if q ≤ Q0 then muOverPhi q else 0) * expSum (fun _ => 1) N β‖ ≤ B₂)
    (h3 : ∀ (q : ℕ) (β : ℝ), Q0 < q → q ≤ Q →
      ‖muOverPhi q * expSum (fun _ => 1) N β‖ ≤ B₃)
    (hB₃ : 0 ≤ B₃) (α : ℝ) :
    ‖expSum vM N α - expSum (model Q0) N α‖ ≤ B₁ + B₂ + B₃ := by
  obtain ⟨q, a, β, k, hq, hqQ, hcop, hβ, hα⟩ := exists_approx α hQ
  rw [hα, expSum_add_int, expSum_add_int]
  have e1 := h1 q a β hq hqQ hcop hβ
  have e2 := h2 q a β hq hqQ hcop hβ
  by_cases hqQ0 : q ≤ Q0
  · rw [if_pos hqQ0] at e2
    have htri := norm_sub_le_two (expSum vM N ((a : ℝ) / q + β))
      (expSum (model Q0) N ((a : ℝ) / q + β)) (muOverPhi q * expSum (fun _ => 1) N β)
    linarith
  · rw [if_neg hqQ0, zero_mul, sub_zero] at e2
    have e3 := h3 q β (by omega) hqQ
    have htri := norm_sub_le_three (expSum vM N ((a : ℝ) / q + β))
      (expSum (model Q0) N ((a : ℝ) / q + β)) (muOverPhi q * expSum (fun _ => 1) N β)
    linarith

theorem norm_vM (m : ℕ) : ‖vM m‖ = ArithmeticFunction.vonMangoldt m := by
  unfold vM
  exact Complex.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg

theorem sum_vM_sq_le (N : ℕ) :
    ∑ m ∈ Icc 1 N, ‖vM m‖ ^ 2 ≤ (Real.log 4 + 4) * N * Real.log N := by
  have hIcc : Icc 1 N = Ioc 0 N := by
    ext m
    simp only [mem_Icc, mem_Ioc]
    omega
  have hpsi : ∑ m ∈ Icc 1 N, ArithmeticFunction.vonMangoldt m = Chebyshev.psi N := by
    rw [Chebyshev.psi, Nat.floor_natCast, hIcc]
  have hpsile : Chebyshev.psi N ≤ (Real.log 4 + 4) * N :=
    Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg N)
  have hlogN : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  calc ∑ m ∈ Icc 1 N, ‖vM m‖ ^ 2
      ≤ ∑ m ∈ Icc 1 N, ArithmeticFunction.vonMangoldt m * Real.log N := by
        refine Finset.sum_le_sum (fun m hm => ?_)
        rw [mem_Icc] at hm
        rw [norm_vM, sq]
        have h1 : ArithmeticFunction.vonMangoldt m ≤ Real.log N :=
          ArithmeticFunction.vonMangoldt_le_log.trans
            (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hm.2))
        exact mul_le_mul_of_nonneg_left h1 ArithmeticFunction.vonMangoldt_nonneg
    _ = Chebyshev.psi N * Real.log N := by rw [← Finset.sum_mul, hpsi]
    _ ≤ (Real.log 4 + 4) * N * Real.log N := mul_le_mul_of_nonneg_right hpsile hlogN

theorem addCount_vM_re_le {N n : ℕ} (hN : 1 ≤ N)
    (hnp : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n) :
    (addCount vM vM N n).re ≤ 4 * Real.sqrt N * (Real.log N) ^ 2 := by
  unfold addCount
  refine (re_sum_vM_mul _ (fun m => n - m)).trans_le ?_
  refine pair_sum_le hN _ (fun m => n - m) ?_ ?_ ?_ ?_
  · intro m hm
    rw [Finset.mem_filter, Finset.mem_Icc] at hm
    omega
  · intro m hm
    rw [Finset.mem_filter, Finset.mem_Icc] at hm
    show 0 < n - m ∧ n - m ≤ N
    omega
  · intro m₁ h₁ m₂ h₂ h
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at h₁ h₂
    have h' : n - m₁ = n - m₂ := h
    omega
  · intro m hm hpq
    rw [Finset.mem_filter, Finset.mem_Icc] at hm
    exact hnp ⟨m, n - m, hpq.1, hpq.2, by omega⟩

theorem subCount_vM_re_le {N h : ℕ} (hN : 1 ≤ N)
    (hnp : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q ≤ N ∧ p + h = q) :
    (subCount vM vM N h).re ≤ 4 * Real.sqrt N * (Real.log N) ^ 2 := by
  unfold subCount
  refine (re_sum_vM_conj _ (fun m => m + h)).trans_le ?_
  refine pair_sum_le hN _ (fun m => m + h) ?_ ?_ ?_ ?_
  · intro m hm
    rw [Finset.mem_Icc] at hm
    omega
  · intro m hm
    rw [Finset.mem_Icc] at hm
    show 0 < m + h ∧ m + h ≤ N
    omega
  · intro m₁ _ m₂ _ hh
    have h' : m₁ + h = m₂ + h := hh
    omega
  · intro m hm hpq
    rw [Finset.mem_Icc] at hm
    exact hnp ⟨m, m + h, hpq.1, hpq.2, by omega, rfl⟩

theorem sum_dev_lower (hS : ModelSumLower) {Q0 N n : ℕ} {Wm : ℝ} (hQ0 : 2 ≤ Q0)
    (hW : ∀ d, |modelWeight Q0 d| ≤ Wm) (hn1 : 1 ≤ n) (hnN : n ≤ N) (hev : Even n)
    (hnp : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n) :
    (n : ℝ) - 2 * ((Q0 : ℝ) * Wm) ^ 2 - 4 * Real.sqrt N * (Real.log N) ^ 2 ≤
      ‖addCount vM vM N n - addCount (model Q0) (model Q0) N n‖ := by
  have h1 := hS Q0 N n Wm hQ0 hW hn1 hnN hev
  have h2 := addCount_vM_re_le (N := N) (n := n) (by omega : 1 ≤ N) hnp
  have h3 := Complex.abs_re_le_norm
    (addCount vM vM N n - addCount (model Q0) (model Q0) N n)
  rw [Complex.sub_re] at h3
  have h4 := neg_abs_le ((addCount vM vM N n).re - (addCount (model Q0) (model Q0) N n).re)
  linarith

theorem diff_dev_lower (hD : ModelDiffLower) {Q0 N h : ℕ} {Wm : ℝ} (hQ0 : 2 ≤ Q0)
    (hW : ∀ d, |modelWeight Q0 d| ≤ Wm) (hh1 : 1 ≤ h) (hhN : h ≤ N) (hev : Even h)
    (hnp : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q ≤ N ∧ p + h = q) :
    ((N : ℝ) - h) - 2 * ((Q0 : ℝ) * Wm) ^ 2 - 4 * Real.sqrt N * (Real.log N) ^ 2 ≤
      ‖subCount vM vM N h - subCount (model Q0) (model Q0) N h‖ := by
  have h1 := hD Q0 N h Wm hQ0 hW hh1 hhN hev
  have h2 := subCount_vM_re_le (N := N) (h := h) (by omega : 1 ≤ N) hnp
  have h3 := Complex.abs_re_le_norm
    (subCount vM vM N h - subCount (model Q0) (model Q0) N h)
  rw [Complex.sub_re] at h3
  have h4 := neg_abs_le ((subCount vM vM N h).re - (subCount (model Q0) (model Q0) N h).re)
  linarith

theorem mem_diffFailures {X Y h : ℕ} : h ∈ diffFailures X Y ↔
    (1 ≤ h ∧ h ≤ X) ∧ Even h ∧ ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q ≤ Y ∧ p + h = q := by
  unfold diffFailures
  rw [Finset.mem_filter, Finset.mem_Icc]

theorem mem_signedFailures {X Y n : ℕ} : n ∈ signedFailures X Y ↔
    (X ≤ n ∧ n ≤ 2 * X) ∧ Even n ∧
      (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n) ∧
      ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q ≤ Y ∧ p + n = q := by
  unfold signedFailures
  rw [Finset.mem_filter, Finset.mem_Icc]

theorem mem_diffFailuresAt {X n : ℕ} : n ∈ diffFailuresAt X ↔
    (X ≤ n ∧ n ≤ 2 * X) ∧ Even n ∧
      ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q ≤ 4 * X ∧ p + n = q := by
  unfold diffFailuresAt
  rw [Finset.mem_filter, Finset.mem_Icc]

theorem card_diffFailuresAt_le (X : ℕ) : ((diffFailuresAt X).card : ℝ) ≤ (X : ℝ) + 1 := by
  have hsub : diffFailuresAt X ⊆ Icc X (2 * X) := fun n hn => by
    rw [mem_diffFailuresAt] at hn
    exact Finset.mem_Icc.mpr hn.1
  have h := Finset.card_le_card hsub
  rw [Nat.card_Icc] at h
  have h' : (diffFailuresAt X).card ≤ X + 1 := by omega
  exact_mod_cast h'

theorem card_sumFailures_le (X : ℕ) : ((sumFailures X).card : ℝ) ≤ (X : ℝ) + 1 := by
  have hsub : sumFailures X ⊆ Icc X (2 * X) := fun n hn => by
    rw [mem_sumFailures] at hn
    exact Finset.mem_Icc.mpr hn.1
  have h := Finset.card_le_card hsub
  rw [Nat.card_Icc] at h
  have h' : (sumFailures X).card ≤ X + 1 := by omega
  exact_mod_cast h'

theorem card_diffFailures_le (X Y : ℕ) : ((diffFailures X Y).card : ℝ) ≤ (X : ℝ) := by
  have hsub : diffFailures X Y ⊆ Icc 1 X := fun n hn => by
    rw [mem_diffFailures] at hn
    exact Finset.mem_Icc.mpr hn.1
  have h := Finset.card_le_card hsub
  rw [Nat.card_Icc] at h
  have h' : (diffFailures X Y).card ≤ X := by omega
  exact_mod_cast h'

theorem signedFailures_subset_sumFailures (X Y : ℕ) : signedFailures X Y ⊆ sumFailures X := by
  intro n hn
  rw [mem_signedFailures] at hn
  rw [mem_sumFailures]
  exact ⟨hn.1, hn.2.1, hn.2.2.1⟩

theorem signedFailures_subset_diffFailures {X : ℕ} (hX : 1 ≤ X) (Y : ℕ) :
    signedFailures X Y ⊆ diffFailures (2 * X) Y := by
  intro n hn
  rw [mem_signedFailures] at hn
  rw [mem_diffFailures]
  exact ⟨⟨by omega, hn.1.2⟩, hn.2.1, hn.2.2.2⟩

theorem diffFailures_subset_biUnion {X Y : ℕ} (hXY : 4 * X ≤ Y) :
    diffFailures X Y ⊆
      (Finset.Icc 1 (Nat.log 2 X)).biUnion (fun j => diffFailuresAt (2 ^ j)) := by
  intro h hh
  rw [mem_diffFailures] at hh
  obtain ⟨⟨hh1, hhX⟩, hev, hnp⟩ := hh
  have hh2 : 2 ≤ h := by
    obtain ⟨k, hk⟩ := hev
    omega
  rw [Finset.mem_biUnion]
  refine ⟨Nat.log 2 h, ?_, ?_⟩
  · rw [Finset.mem_Icc]
    exact ⟨Nat.log_pos (by norm_num) hh2, Nat.log_mono_right hhX⟩
  · rw [mem_diffFailuresAt]
    have h1 : 2 ^ Nat.log 2 h ≤ h := Nat.pow_log_le_self 2 (by omega)
    have h2 : h < 2 ^ (Nat.log 2 h + 1) := Nat.lt_pow_succ_log_self (by norm_num) h
    rw [pow_succ] at h2
    refine ⟨⟨h1, by omega⟩, hev, ?_⟩
    rintro ⟨p, q, hp, hq, hqle, hpq⟩
    exact hnp ⟨p, q, hp, hq, by omega, hpq⟩

theorem add_card_mul_le (hF : FourierSumBound) {N : ℕ} {g : ℕ → ℂ} {B c : ℝ} (s : Finset ℕ)
    (hc : 0 ≤ c) (hs : s ⊆ Icc 1 (2 * N))
    (hsup : ∀ α : ℝ, ‖expSum vM N α - expSum g N α‖ ≤ B)
    (hgap : ∀ n ∈ s, c ≤ ‖addCount vM vM N n - addCount g g N n‖) :
    (s.card : ℝ) * c ^ 2 ≤
      2 * B ^ 2 * (∑ m ∈ Icc 1 N, ‖vM m‖ ^ 2 + ∑ m ∈ Icc 1 N, ‖g m‖ ^ 2) := by
  refine le_trans ?_ (hF vM g N B hsup)
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hs (fun n _ _ => sq_nonneg _))
  have hlow : ∀ n ∈ s, c ^ 2 ≤ ‖addCount vM vM N n - addCount g g N n‖ ^ 2 :=
    fun n hn => pow_le_pow_left₀ hc (hgap n hn) 2
  have hcard := Finset.card_nsmul_le_sum s _ _ hlow
  rwa [nsmul_eq_mul] at hcard

theorem sub_card_mul_le (hF : FourierDiffBound) {N : ℕ} {g : ℕ → ℂ} {B c : ℝ} (s : Finset ℕ)
    (hc : 0 ≤ c) (hs : s ⊆ Icc 1 N)
    (hsup : ∀ α : ℝ, ‖expSum vM N α - expSum g N α‖ ≤ B)
    (hgap : ∀ h ∈ s, c ≤ ‖subCount vM vM N h - subCount g g N h‖) :
    (s.card : ℝ) * c ^ 2 ≤
      2 * B ^ 2 * (∑ m ∈ Icc 1 N, ‖vM m‖ ^ 2 + ∑ m ∈ Icc 1 N, ‖g m‖ ^ 2) := by
  refine le_trans ?_ (hF vM g N B hsup)
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hs (fun n _ _ => sq_nonneg _))
  have hlow : ∀ h ∈ s, c ^ 2 ≤ ‖subCount vM vM N h - subCount g g N h‖ ^ 2 :=
    fun h hh => pow_le_pow_left₀ hc (hgap h hh) 2
  have hcard := Finset.card_nsmul_le_sum s _ _ hlow
  rwa [nsmul_eq_mul] at hcard

theorem sum_card_mul_le (hF : FourierSumBound) (hS : ModelSumLower) {X Q0 : ℕ} {Wm B : ℝ}
    (hX : 1 ≤ X) (hQ0 : 2 ≤ Q0) (hW : ∀ d, |modelWeight Q0 d| ≤ Wm)
    (hsup : ∀ α : ℝ, ‖expSum vM (2 * X) α - expSum (model Q0) (2 * X) α‖ ≤ B)
    (hmargin : 2 * ((Q0 : ℝ) * Wm) ^ 2 +
        4 * Real.sqrt ((2 * X : ℕ) : ℝ) * (Real.log ((2 * X : ℕ) : ℝ)) ^ 2 ≤
      ((2 * X : ℕ) : ℝ) / 4) :
    ((sumFailures X).card : ℝ) * (((2 * X : ℕ) : ℝ) / 4) ^ 2 ≤
      2 * B ^ 2 * (∑ m ∈ Icc 1 (2 * X), ‖vM m‖ ^ 2 +
        ∑ m ∈ Icc 1 (2 * X), ‖model Q0 m‖ ^ 2) := by
  refine add_card_mul_le hF (sumFailures X) (by positivity) ?_ hsup ?_
  · intro n hn
    rw [mem_sumFailures] at hn
    rw [mem_Icc]
    omega
  · intro n hn
    rw [mem_sumFailures] at hn
    obtain ⟨⟨hXn, hn2X⟩, hev, hnp⟩ := hn
    have hdev := sum_dev_lower hS hQ0 hW (by omega : 1 ≤ n) hn2X hev hnp
    have h2n : ((2 * X : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
      exact_mod_cast (by omega : 2 * X ≤ 2 * n)
    linarith

theorem diff_card_mul_le (hF : FourierDiffBound) (hD : ModelDiffLower) {X Y Q0 : ℕ}
    {Wm B : ℝ} (hXY : 4 * X ≤ Y) (hQ0 : 2 ≤ Q0) (hW : ∀ d, |modelWeight Q0 d| ≤ Wm)
    (hsup : ∀ α : ℝ, ‖expSum vM Y α - expSum (model Q0) Y α‖ ≤ B)
    (hmargin : 2 * ((Q0 : ℝ) * Wm) ^ 2 + 4 * Real.sqrt (Y : ℝ) * (Real.log (Y : ℝ)) ^ 2 ≤
      (Y : ℝ) / 4) :
    ((diffFailures X Y).card : ℝ) * ((Y : ℝ) / 4) ^ 2 ≤
      2 * B ^ 2 * (∑ m ∈ Icc 1 Y, ‖vM m‖ ^ 2 + ∑ m ∈ Icc 1 Y, ‖model Q0 m‖ ^ 2) := by
  refine sub_card_mul_le hF (diffFailures X Y) (by positivity) ?_ hsup ?_
  · intro n hn
    rw [mem_diffFailures] at hn
    rw [mem_Icc]
    omega
  · intro h hh
    rw [mem_diffFailures] at hh
    obtain ⟨⟨hh1, hhX⟩, hev, hnp⟩ := hh
    have hdev := diff_dev_lower hD hQ0 hW hh1 (by omega : h ≤ Y) hev hnp
    have h4h : 4 * (h : ℝ) ≤ (Y : ℝ) := by
      exact_mod_cast (by omega : 4 * h ≤ Y)
    have hY0 : (0 : ℝ) ≤ (Y : ℝ) := Nat.cast_nonneg _
    linarith

theorem selbergG_le_of_totient (hφ : TotientLowerBound) (Q0 : ℕ) :
    selbergG Q0 ≤ 8 * (Q0 : ℝ) ^ (1 / 4 : ℝ) := by
  unfold selbergG
  have hterm : ∀ q ∈ Icc 1 Q0,
      ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / (Nat.totient q : ℝ) ≤
        2 / (q : ℝ) ^ (3 / 4 : ℝ) := by
    intro q hq
    rw [mem_Icc] at hq
    have h1 := hφ q hq.1
    have hqpos : (0 : ℝ) < (q : ℝ) ^ (3 / 4 : ℝ) :=
      Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _
    have hφpos : (0 : ℝ) < (Nat.totient q : ℝ) := by linarith
    have hμ : ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 ≤ 1 := by
      rw [sq_le_one_iff_abs_le_one]
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := q)
    calc ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / (Nat.totient q : ℝ)
        ≤ 1 / (Nat.totient q : ℝ) := div_le_div_of_nonneg_right hμ hφpos.le
      _ ≤ 2 / (q : ℝ) ^ (3 / 4 : ℝ) := by
          rw [div_le_div_iff₀ hφpos hqpos]
          linarith
  exact (Finset.sum_le_sum hterm).trans (sum_rpow_le Q0)

end Goldbach.Exc
