import Mathlib
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.BfiMultSieve

/-!
Layer 2B1 (`BfiDispDelta2`):
Unconditional pure-log-power clearance of `Δ_2` for Part 1 (BFI 1986, level `4/7 - ε`,
signed `a : ℤ`, ZERO `X^η` loss):
1. Elementary totient, divisor, dyadic-cover, and Möbius helpers (`totient_mul_ge_mul_totient`,
   `sum_Icc_le_dyadic_cover`, `natLog2_add_one_le_two_one_add_log`, `coprime_eq_sum_moebius_dvd`),
2. Master unconditional log-SW coprime character-sum bound `sw_coprime_char_sum_le_log`
   (ZERO `X^η` loss, shared by `Δ_2` and `M_1 - M_3`),
3. Exact signed decomposition `boxCenteredErrZ = delta1TermZ + delta2TermZ`,
4. Complete clearance `delta2_box_bound_bfi`:
   for `B_L ≥ A_box + 25`, `‖∑_{d, r} γd d γr r * Δ_2(a, d, r)‖ ≤ (1 / 4) * X / (log X)^A_box`.
-/

namespace Bfi47

open Finset ArithmeticFunction Filter
open scoped BigOperators Classical

noncomputable section

/-! ### 1. Elementary totient, dyadic-cover, and Möbius helpers -/

/-- Supermultiplicativity of Euler's totient: `φ(m) * φ(n) ≤ φ(m * n)`. -/
theorem totient_mul_ge_mul_totient (m n : ℕ) :
    Nat.totient m * Nat.totient n ≤ Nat.totient (m * n) := by
  induction n using Nat.recOnPosPrimePosCoprime generalizing m with
  | zero => simp
  | one => simp
  | prime_pow p k hp hk =>
    by_cases hdvd : p ∣ m
    · have hpow : ∀ j : ℕ, 1 ≤ j → Nat.totient (m * p ^ j) = Nat.totient m * p ^ j := by
        intro j hj
        induction j, hj using Nat.le_induction with
        | base =>
          rw [pow_one, mul_comm m p, Nat.totient_mul_of_dvd hdvd, mul_comm]
        | succ r hr ih =>
          have hdvd_r : p ∣ m * p ^ r := dvd_mul_of_dvd_left hdvd _
          rw [pow_succ, ← mul_assoc, mul_comm (m * p ^ r) p, Nat.totient_mul_of_dvd hdvd_r, ih]
          ring
      rw [hpow k hk]
      exact Nat.mul_le_mul_left _ (Nat.totient_le (p ^ k))
    · have hcop : Nat.Coprime m (p ^ k) := (hp.coprime_iff_not_dvd.mpr hdvd).symm.pow_right k
      rw [Nat.totient_mul hcop]
  | coprime a b ha hb hcop iha ihb =>
    rw [Nat.totient_mul hcop, ← mul_assoc]
    calc Nat.totient m * Nat.totient a * Nat.totient b
        ≤ Nat.totient (m * a) * Nat.totient b := Nat.mul_le_mul_right _ (iha m)
      _ ≤ Nat.totient ((m * a) * b) := ihb (m * a)
      _ = Nat.totient (m * (a * b)) := by rw [mul_assoc]

theorem inv_totient_le_divisors_div {n : ℕ} (hn : 1 ≤ n) :
    1 / (Nat.totient n : ℝ) ≤ (n.divisors.card : ℝ) / (n : ℝ) := by
  have hphi_pos : (0 : ℝ) < (Nat.totient n : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  rw [div_le_div_iff₀ hphi_pos hn_pos, one_mul]
  exact_mod_cast OAI.LargePrimeGaps.nat_le_card_divisors_mul_totient n

/-- Dyadic cover bound on `Finset.Icc A B` (`1 ≤ A ≤ B`). -/
theorem sum_Icc_le_dyadic_cover {A B : ℕ} (hA : 1 ≤ A) (hAB : A ≤ B) {f : ℕ → ℝ}
    (hf : ∀ n, 0 ≤ f n) {M : ℝ}
    (hblock : ∀ (U₁ U₂ : ℕ), A ≤ U₁ → U₁ ≤ U₂ → U₂ ≤ 2 * U₁ → U₂ ≤ B →
      ∑ n ∈ Finset.Icc U₁ U₂, f n ≤ M) :
    ∑ n ∈ Finset.Icc A B, f n ≤ ((Nat.log 2 (B / A) + 1 : ℕ) : ℝ) * M := by
  let L := Nat.log 2 (B / A)
  have hcover : Finset.Icc A B ⊆
      (Finset.range (L + 1)).biUnion (fun j => Finset.Icc (2 ^ j * A) (min B (2 ^ (j + 1) * A - 1))) := by
    intro n hn
    obtain ⟨hnA, hnB⟩ := Finset.mem_Icc.mp hn
    let j := Nat.log 2 (n / A)
    have hj_le : j ≤ L := Nat.log_mono_right (Nat.div_le_div_right hnB)
    have hq_pos : 1 ≤ n / A := Nat.div_pos hnA (by omega)
    have hpow_lo : 2 ^ j ≤ n / A := Nat.pow_log_le_self 2 (by omega)
    have hpow_hi : n / A < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by decide) (n / A)
    have hn_lo : 2 ^ j * A ≤ n := (Nat.mul_le_mul_right A hpow_lo).trans (Nat.div_mul_le_self n A)
    have hn_hi : n ≤ 2 ^ (j + 1) * A - 1 := by
      have hdm := Nat.div_add_mod n A
      have hml := Nat.mod_lt n (by omega : 0 < A)
      have hmul : A * (n / A) + A ≤ A * 2 ^ (j + 1) := by
        simpa [mul_add] using Nat.mul_le_mul_left A (show n / A + 1 ≤ 2 ^ (j + 1) from hpow_hi)
      have hcomm : A * 2 ^ (j + 1) = 2 ^ (j + 1) * A := mul_comm _ _
      have hpos2 : 1 ≤ 2 ^ (j + 1) * A := Nat.mul_pos (Nat.one_le_pow _ 2 (by decide)) (by omega)
      omega
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr (by omega),
      Finset.mem_Icc.mpr ⟨hn_lo, le_min hnB hn_hi⟩⟩
  calc ∑ n ∈ Finset.Icc A B, f n
      ≤ ∑ n ∈ (Finset.range (L + 1)).biUnion
          (fun j => Finset.Icc (2 ^ j * A) (min B (2 ^ (j + 1) * A - 1))), f n :=
        Finset.sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _ => hf _)
    _ ≤ ∑ j ∈ Finset.range (L + 1),
          ∑ n ∈ Finset.Icc (2 ^ j * A) (min B (2 ^ (j + 1) * A - 1)), f n := by
        have hbi : ∀ (S : Finset ℕ) (t : ℕ → Finset ℕ),
            ∑ n ∈ S.biUnion t, f n ≤ ∑ j ∈ S, ∑ n ∈ t j, f n := by
          intro S t
          induction S using Finset.induction_on with
          | empty => simp
          | insert x s hx ih =>
            rw [Finset.biUnion_insert, Finset.sum_insert hx]
            have hu := Finset.sum_union_inter (s₁ := t x) (s₂ := s.biUnion t) (f := f)
            have hi_nn : 0 ≤ ∑ n ∈ t x ∩ s.biUnion t, f n := Finset.sum_nonneg fun n _ => hf n
            linarith only [hu, hi_nn, ih]
        exact hbi _ _
    _ ≤ ∑ _j ∈ Finset.range (L + 1), M := by
        refine Finset.sum_le_sum fun j _ => ?_
        by_cases hle : 2 ^ j * A ≤ min B (2 ^ (j + 1) * A - 1)
        · refine hblock (2 ^ j * A) (min B (2 ^ (j + 1) * A - 1))
            (Nat.le_mul_of_pos_left A (Nat.one_le_pow j 2 (by decide))) hle ?_ (min_le_left _ _)
          have h2p : 2 ^ (j + 1) * A = 2 * (2 ^ j * A) := by rw [pow_succ]; ring
          have := min_le_right B (2 ^ (j + 1) * A - 1); omega
        · rw [Finset.Icc_eq_empty hle, Finset.sum_empty]
          exact (Finset.sum_nonneg fun n _ => hf n).trans (hblock A A le_rfl le_rfl (by omega) hAB)
    _ = ((L + 1 : ℕ) : ℝ) * M := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem natLog2_add_one_le_two_one_add_log {N : ℕ} (hN : 1 ≤ N) :
    ((Nat.log 2 N + 1 : ℕ) : ℝ) ≤ 2 * (1 + Real.log (N : ℝ)) := by
  have hpow : ((2 ^ Nat.log 2 N : ℕ) : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog_pow : (Nat.log 2 N : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
    have h := Real.log_le_log (by positivity : (0 : ℝ) < ((2 ^ Nat.log 2 N : ℕ) : ℝ)) hpow
    simpa [Nat.cast_pow, Real.log_pow] using h
  have hlog_le : (Nat.log 2 N : ℝ) ≤ 2 * Real.log (N : ℝ) := by
    nlinarith only [hlog2, hlog_pow, Nat.cast_nonneg (α := ℝ) (Nat.log 2 N)]
  push_cast; linarith only [hlog_le]

/-- Exact Möbius expansion of `Nat.Coprime k U` for `1 ≤ U`. -/
theorem coprime_eq_sum_moebius_dvd (k U : ℕ) (hU : 1 ≤ U) :
    (if Nat.Coprime k U then (1 : ℂ) else 0) =
      ∑ g ∈ U.divisors, if g ∣ k then ((ArithmeticFunction.moebius g : ℤ) : ℂ) else 0 := by
  rw [← Finset.sum_filter]
  have hfilt : U.divisors.filter (fun g => g ∣ k) = (Nat.gcd k U).divisors := by
    ext g; simp only [Finset.mem_filter, Nat.mem_divisors]
    have hgcd_ne : Nat.gcd k U ≠ 0 := by intro h0; have := (Nat.gcd_eq_zero_iff.mp h0).2; omega
    constructor
    · rintro ⟨⟨hgU, _⟩, hgk⟩; exact ⟨Nat.dvd_gcd hgk hgU, hgcd_ne⟩
    · rintro ⟨hgd, _⟩
      exact ⟨⟨hgd.trans (Nat.gcd_dvd_right k U), by omega⟩, hgd.trans (Nat.gcd_dvd_left k U)⟩
  rw [hfilt]
  have hzeta := congrArg (fun f : ArithmeticFunction ℤ => f (Nat.gcd k U))
    ArithmeticFunction.moebius_mul_coe_zeta
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at hzeta
  have hsumZ : ∑ g ∈ (Nat.gcd k U).divisors, (ArithmeticFunction.moebius g : ℤ) =
      if Nat.gcd k U = 1 then 1 else 0 := by
    rw [← hzeta]
    symm
    refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
    · intro p hp; obtain ⟨hm, hne⟩ := Nat.mem_divisorsAntidiagonal.mp hp
      exact Nat.mem_divisors.mpr ⟨⟨p.2, hm.symm⟩, hne⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      obtain ⟨hm1, hne⟩ := Nat.mem_divisorsAntidiagonal.mp hp₁
      obtain ⟨hm2, _⟩ := Nat.mem_divisorsAntidiagonal.mp hp₂
      have hp1_ne : p₁.1 ≠ 0 := fun h0 => by rw [h0, zero_mul] at hm1; exact hne hm1.symm
      exact Prod.ext heq (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hp1_ne) (by rw [hm1, ← hm2, heq]))
    · intro g hg; obtain ⟨⟨m, hm⟩, hne⟩ := Nat.mem_divisors.mp hg
      exact ⟨(g, m), Nat.mem_divisorsAntidiagonal.mpr ⟨hm.symm, hne⟩, rfl⟩
    · intro p hp; obtain ⟨hm, hne⟩ := Nat.mem_divisorsAntidiagonal.mp hp
      have hp2_ne : p.2 ≠ 0 := fun h0 => by rw [h0, mul_zero] at hm; exact hne hm.symm
      simp [ArithmeticFunction.zeta_apply, hp2_ne]
  have hsumC : ∑ g ∈ (Nat.gcd k U).divisors, ((ArithmeticFunction.moebius g : ℤ) : ℂ) =
      if Nat.gcd k U = 1 then (1 : ℂ) else 0 := by
    have := congrArg (Int.cast (R := ℂ)) hsumZ
    push_cast at this
    simpa [apply_ite (Int.cast (R := ℂ))] using this
  rw [hsumC]

theorem exists_const_tau_le_rpow_quarter :
    ∃ C_q : ℝ, 1 ≤ C_q ∧ ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C_q * (n : ℝ) ^ ((1 : ℝ) / 4) := by
  obtain ⟨C, _, hC⟩ := exists_divisors_card_le_rpow (η := (1 : ℝ) / 4) (by norm_num)
  exact ⟨max 1 C, le_max_left _ _, fun n hn => (hC n hn).trans
    (mul_le_mul_of_nonneg_right (le_max_right 1 C) (by positivity))⟩

/-! ### 2. Master unconditional log-SW coprime character-sum bound (ZERO `X^η` loss) -/

/-- Unconditional log-SW coprime character-sum bound for `‖β k‖ ≤ τ(k)^2` and `HasLogSW K₁ L β`,
shared by BOTH `Δ_2` and `M_1 - M_3`: saves `L^2 / (1 + log X)^4` with ZERO `X^η` loss! -/
theorem sw_coprime_char_sum_le_log {X K₁ K₂ U q : ℕ} {L C_q : ℝ}
    (hX : 2 ≤ X) (hK₁ : 1 ≤ K₁) (hK : K₁ ≤ K₂) (hK₂ : K₂ ≤ 2 * K₁) (hK₂X : K₂ ≤ X)
    (hU : 1 ≤ U) (hL1 : 1 ≤ L) (hCq1 : 1 ≤ C_q)
    (hTauQ : ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C_q * (n : ℝ) ^ ((1 : ℝ) / 4))
    (hq1 : 1 < q) (hq_odd : Odd q) (hq_le : (q : ℝ) ≤ L)
    {β : ℕ → ℂ} (hβ_tau : ∀ k ∈ Finset.Icc K₁ K₂, ‖β k‖ ≤ (k.divisors.card : ℝ) ^ 2)
    (hβ_sw : HasLogSW K₁ L β)
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) :
    ‖∑ k ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k U), β k * χ (k : ZMod q)‖ ≤
      (U.divisors.card : ℝ) * (3 * C_q ^ 2 * (K₁ : ℝ) * (1 + Real.log (X : ℝ)) ^ 4 / L ^ 2) := by
  have hLpos : 0 < L := by linarith
  have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
  have h1logX : 1 ≤ 1 + Real.log (X : ℝ) := by linarith
  have hexp :
      ∑ k ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k U), β k * χ (k : ZMod q) =
      ∑ g ∈ U.divisors, ((ArithmeticFunction.moebius g : ℤ) : ℂ) *
        ∑ k ∈ (Finset.Icc K₁ K₂).filter (fun k => g ∣ k), β k * χ (k : ZMod q) := by
    rw [Finset.sum_filter]
    have hstep : ∑ k ∈ Finset.Icc K₁ K₂, (if Nat.Coprime k U then β k * χ (k : ZMod q) else 0) =
        ∑ k ∈ Finset.Icc K₁ K₂,
          ∑ g ∈ U.divisors,
            if g ∣ k then ((ArithmeticFunction.moebius g : ℤ) : ℂ) * (β k * χ (k : ZMod q)) else 0 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have h1 : (if Nat.Coprime k U then β k * χ (k : ZMod q) else 0) =
          (if Nat.Coprime k U then (1 : ℂ) else 0) * (β k * χ (k : ZMod q)) := by split_ifs <;> ring
      rw [h1, coprime_eq_sum_moebius_dvd k U hU, Finset.sum_mul]
      refine Finset.sum_congr rfl fun g _ => by split_ifs <;> ring
    rw [hstep, Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => by rw [Finset.mul_sum, Finset.sum_filter]
  rw [hexp]
  calc ‖∑ g ∈ U.divisors, ((ArithmeticFunction.moebius g : ℤ) : ℂ) *
          ∑ k ∈ (Finset.Icc K₁ K₂).filter (fun k => g ∣ k), β k * χ (k : ZMod q)‖
      ≤ ∑ g ∈ U.divisors, ‖((ArithmeticFunction.moebius g : ℤ) : ℂ) *
          ∑ k ∈ (Finset.Icc K₁ K₂).filter (fun k => g ∣ k), β k * χ (k : ZMod q)‖ := norm_sum_le _ _
    _ ≤ ∑ _g ∈ U.divisors, (3 * C_q ^ 2 * (K₁ : ℝ) * (1 + Real.log (X : ℝ)) ^ 4 / L ^ 2) := by
        refine Finset.sum_le_sum fun g hg => ?_
        have hg1 : 1 ≤ g := Nat.pos_of_mem_divisors hg
        have hg_ge1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg1
        rw [norm_mul]
        have hμ1 : ‖((ArithmeticFunction.moebius g : ℤ) : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := g)
        refine (mul_le_mul_of_nonneg_right hμ1 (norm_nonneg _)).trans ?_
        rw [one_mul]
        by_cases hgle : (g : ℝ) ≤ L ^ 4
        · have hsw := hβ_sw K₁ K₂ g q hK hg1 hgle hq1 hq_odd hq_le χ hχ
          have hL24 : L ^ 2 ≤ L ^ 4 := pow_le_pow_right₀ hL1 (by decide)
          have h1 : ((K₁ : ℝ) / (g : ℝ)) / L ^ 4 ≤ (K₁ : ℝ) / L ^ 2 := by
            calc ((K₁ : ℝ) / (g : ℝ)) / L ^ 4 ≤ (K₁ : ℝ) / L ^ 4 :=
                  div_le_div_of_nonneg_right (div_le_self (Nat.cast_nonneg K₁) hg_ge1) (by positivity)
              _ ≤ (K₁ : ℝ) / L ^ 2 := div_le_div_of_nonneg_left (Nat.cast_nonneg K₁) (by positivity) hL24
          have hcoef : (1 : ℝ) ≤ 3 * C_q ^ 2 * (1 + Real.log (X : ℝ)) ^ 4 := by
            have hC2 : (1 : ℝ) ≤ C_q ^ 2 := one_le_pow₀ hCq1
            have hL4 : (1 : ℝ) ≤ (1 + Real.log (X : ℝ)) ^ 4 := one_le_pow₀ h1logX
            nlinarith only [hC2, hL4]
          calc _ ≤ (K₁ : ℝ) / L ^ 2 := hsw.trans h1
            _ = 1 * ((K₁ : ℝ) / L ^ 2) := (one_mul _).symm
            _ ≤ (3 * C_q ^ 2 * (1 + Real.log (X : ℝ)) ^ 4) * ((K₁ : ℝ) / L ^ 2) :=
                mul_le_mul_of_nonneg_right hcoef (by positivity)
            _ = 3 * C_q ^ 2 * (K₁ : ℝ) * (1 + Real.log (X : ℝ)) ^ 4 / L ^ 2 := by ring
        · push Not at hgle
          have hsum_div : ‖∑ k ∈ (Finset.Icc K₁ K₂).filter (fun k => g ∣ k), β k * χ (k : ZMod q)‖ ≤
              (g.divisors.card : ℝ) ^ 2 * ∑ m ∈ Finset.Icc 1 (K₂ / g), (m.divisors.card : ℝ) ^ 2 := by
            have hsub : (Finset.Icc K₁ K₂).filter (fun k => g ∣ k) ⊆
                (Finset.Icc 1 (K₂ / g)).image (fun m => g * m) := by
              intro k hk
              obtain ⟨hI, ⟨m, rfl⟩⟩ := Finset.mem_filter.mp hk
              refine Finset.mem_image.mpr ⟨m, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
              · rcases Nat.eq_zero_or_pos m with rfl | hm
                · simp only [mul_zero, Finset.mem_Icc] at hI; omega
                · exact hm
              · exact (Nat.le_div_iff_mul_le (by omega : 0 < g)).mpr
                  (by rw [mul_comm]; exact (Finset.mem_Icc.mp hI).2)
            have hinj : Set.InjOn (fun m : ℕ => g * m) ↑(Finset.Icc 1 (K₂ / g)) := fun _ _ _ _ h =>
              Nat.eq_of_mul_eq_mul_left (by omega) h
            calc ‖∑ k ∈ (Finset.Icc K₁ K₂).filter (fun k => g ∣ k), β k * χ (k : ZMod q)‖
                ≤ ∑ k ∈ (Finset.Icc K₁ K₂).filter (fun k => g ∣ k), ‖β k * χ (k : ZMod q)‖ := norm_sum_le _ _
              _ ≤ ∑ k ∈ (Finset.Icc K₁ K₂).filter (fun k => g ∣ k), (k.divisors.card : ℝ) ^ 2 := by
                  refine Finset.sum_le_sum fun k hk => ?_
                  rw [norm_mul]
                  exact (mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)).trans
                    (hβ_tau k (Finset.mem_filter.mp hk).1)
              _ ≤ ∑ k ∈ (Finset.Icc 1 (K₂ / g)).image (fun m => g * m), (k.divisors.card : ℝ) ^ 2 :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
              _ = ∑ m ∈ Finset.Icc 1 (K₂ / g), ((g * m).divisors.card : ℝ) ^ 2 := Finset.sum_image hinj
              _ ≤ ∑ m ∈ Finset.Icc 1 (K₂ / g), (g.divisors.card : ℝ) ^ 2 * (m.divisors.card : ℝ) ^ 2 := by
                  refine Finset.sum_le_sum fun m _ => ?_
                  rw [← mul_pow]
                  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast card_divisors_mul_le g m) 2
              _ = (g.divisors.card : ℝ) ^ 2 * ∑ m ∈ Finset.Icc 1 (K₂ / g), (m.divisors.card : ℝ) ^ 2 :=
                  (Finset.mul_sum _ _ _).symm
          by_cases hKg0 : K₂ / g = 0
          · have hemp : Finset.Icc 1 (K₂ / g) = ∅ := Finset.Icc_eq_empty (by omega)
            rw [hemp, Finset.sum_empty, mul_zero] at hsum_div
            exact hsum_div.trans (by positivity)
          · have hKg1 : 1 ≤ K₂ / g := Nat.one_le_iff_ne_zero.mpr hKg0
            have hKgX : K₂ / g ≤ X := (Nat.div_le_self K₂ g).trans hK₂X
            have hmom : ∑ m ∈ Finset.Icc 1 (K₂ / g), (m.divisors.card : ℝ) ^ 2 ≤
                ((2 * (K₁ : ℝ)) / (g : ℝ)) * (1 + Real.log (X : ℝ)) ^ 4 := by
              have h1 : ∑ m ∈ Finset.Icc 1 (K₂ / g), (m.divisors.card : ℝ) ^ 2 ≤
                  ((K₂ / g : ℕ) : ℝ) * (1 + Real.log ((K₂ / g : ℕ) : ℝ)) ^ 4 := by
                simpa [show (2 : ℕ) ^ 2 = 4 by decide] using sum_divisors_card_pow_le 2 (K₂ / g) hKg1
              have hdiv_le : ((K₂ / g : ℕ) : ℝ) ≤ (2 * (K₁ : ℝ)) / (g : ℝ) :=
                (Nat.cast_div_le : ((K₂ / g : ℕ) : ℝ) ≤ (K₂ : ℝ) / (g : ℝ)).trans
                  (div_le_div_of_nonneg_right (by exact_mod_cast hK₂) (by positivity))
              have hlog_le : Real.log ((K₂ / g : ℕ) : ℝ) ≤ Real.log (X : ℝ) :=
                Real.log_le_log (by exact_mod_cast hKg1) (by exact_mod_cast hKgX)
              have hlog_nn : 0 ≤ Real.log ((K₂ / g : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast hKg1)
              exact h1.trans (mul_le_mul hdiv_le (pow_le_pow_left₀ (by linarith) (by linarith) 4)
                (by positivity) (by positivity))
            have htau_div : (g.divisors.card : ℝ) ^ 2 / (g : ℝ) ≤ C_q ^ 2 / L ^ 2 := by
              have h1 : (g.divisors.card : ℝ) ^ 2 ≤ C_q ^ 2 * (g : ℝ) ^ ((1 : ℝ) / 2) := by
                calc (g.divisors.card : ℝ) ^ 2 ≤ (C_q * (g : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 :=
                      pow_le_pow_left₀ (Nat.cast_nonneg _) (hTauQ g hg1) 2
                  _ = C_q ^ 2 * ((g : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 := mul_pow _ _ 2
                  _ = C_q ^ 2 * (g : ℝ) ^ ((1 : ℝ) / 2) := by
                      rw [← Real.rpow_natCast ((g : ℝ) ^ ((1 : ℝ) / 4)) 2, ← Real.rpow_mul (Nat.cast_nonneg g)]; norm_num
              have hL2_le : L ^ 2 ≤ (g : ℝ) ^ ((1 : ℝ) / 2) := by
                have h := Real.rpow_le_rpow (by positivity) hgle.le (by norm_num : (0 : ℝ) ≤ 1 / 2)
                rw [← Real.rpow_natCast L 4, ← Real.rpow_mul hLpos.le,
                  show ((4 : ℕ) : ℝ) * (1 / 2) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
                exact h
              have hg_split : (g : ℝ) ^ ((1 : ℝ) / 2) / (g : ℝ) = 1 / (g : ℝ) ^ ((1 : ℝ) / 2) := by
                have hgpos : (0 : ℝ) < (g : ℝ) := by positivity
                have hmul : (g : ℝ) ^ ((1 : ℝ) / 2) * (g : ℝ) ^ ((1 : ℝ) / 2) = (g : ℝ) := by
                  rw [← Real.rpow_add hgpos]; norm_num
                field_simp [hgpos.ne', (Real.rpow_pos_of_pos hgpos _).ne']; linarith only [hmul]
              calc (g.divisors.card : ℝ) ^ 2 / (g : ℝ)
                  ≤ (C_q ^ 2 * (g : ℝ) ^ ((1 : ℝ) / 2)) / (g : ℝ) :=
                    div_le_div_of_nonneg_right h1 (Nat.cast_nonneg g)
                _ = C_q ^ 2 * ((g : ℝ) ^ ((1 : ℝ) / 2) / (g : ℝ)) := by ring
                _ = C_q ^ 2 / (g : ℝ) ^ ((1 : ℝ) / 2) := by rw [hg_split]; ring
                _ ≤ C_q ^ 2 / L ^ 2 := div_le_div_of_nonneg_left (by positivity) (by positivity) hL2_le
            calc ‖∑ k ∈ (Finset.Icc K₁ K₂).filter (fun k => g ∣ k), β k * χ (k : ZMod q)‖
                ≤ (g.divisors.card : ℝ) ^ 2 * (((2 * (K₁ : ℝ)) / (g : ℝ)) * (1 + Real.log (X : ℝ)) ^ 4) :=
                  hsum_div.trans (mul_le_mul_of_nonneg_left hmom (by positivity))
              _ = ((g.divisors.card : ℝ) ^ 2 / (g : ℝ)) * (2 * (K₁ : ℝ) * (1 + Real.log (X : ℝ)) ^ 4) := by ring
              _ ≤ (C_q ^ 2 / L ^ 2) * (2 * (K₁ : ℝ) * (1 + Real.log (X : ℝ)) ^ 4) :=
                  mul_le_mul_of_nonneg_right htau_div (by positivity)
              _ ≤ 3 * C_q ^ 2 * (K₁ : ℝ) * (1 + Real.log (X : ℝ)) ^ 4 / L ^ 2 := by
                  have hnn : 0 ≤ C_q ^ 2 * (K₁ : ℝ) * (1 + Real.log (X : ℝ)) ^ 4 / L ^ 2 := by positivity
                  linarith only [hnn, show (C_q ^ 2 / L ^ 2) * (2 * (K₁ : ℝ) * (1 + Real.log (X : ℝ)) ^ 4) =
                    2 * (C_q ^ 2 * (K₁ : ℝ) * (1 + Real.log (X : ℝ)) ^ 4 / L ^ 2) by ring,
                    show 3 * C_q ^ 2 * (K₁ : ℝ) * (1 + Real.log (X : ℝ)) ^ 4 / L ^ 2 =
                    3 * (C_q ^ 2 * (K₁ : ℝ) * (1 + Real.log (X : ℝ)) ^ 4 / L ^ 2) by ring]
    _ = (U.divisors.card : ℝ) * (3 * C_q ^ 2 * (K₁ : ℝ) * (1 + Real.log (X : ℝ)) ^ 4 / L ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-! ### 3. Signed `Δ = Δ_1 + Δ_2` decomposition and complete unconditional `Δ_2` clearance -/

/-- Stage-1 dispersion main residual `Δ_1(a, d, r)` for signed `a : ℤ`. -/
def delta1TermZ (a : ℤ) (d r M₁ M₂ K₁ K₂ : ℕ) (α β : ℕ → ℂ) : ℂ :=
  (∑ m ∈ Finset.Icc M₁ M₂, ∑ k ∈ Finset.Icc K₁ K₂,
    if (((d * r : ℕ) : ℤ) ∣ (((m * k : ℕ) : ℤ) - a)) then α m * β k else 0) -
  ((Nat.totient d : ℂ) / (Nat.totient (d * r) : ℂ)) *
    (∑ m ∈ Finset.Icc M₁ M₂, ∑ k ∈ Finset.Icc K₁ K₂,
      if ((d : ℤ) ∣ (((m * k : ℕ) : ℤ) - a)) ∧ Nat.Coprime (m * k) r then α m * β k else 0)

/-- Residual `Δ_2(a, d, r)` for signed `a : ℤ` (pure unconditional Bombieri–Vinogradov error
at level `d ≤ K₁ / X^(ε/10)`). -/
def delta2TermZ (a : ℤ) (d r M₁ M₂ K₁ K₂ : ℕ) (α β : ℕ → ℂ) : ℂ :=
  ((Nat.totient d : ℂ) / (Nat.totient (d * r) : ℂ)) *
    ((∑ m ∈ Finset.Icc M₁ M₂, ∑ k ∈ Finset.Icc K₁ K₂,
      if ((d : ℤ) ∣ (((m * k : ℕ) : ℤ) - a)) ∧ Nat.Coprime (m * k) r then α m * β k else 0) -
     (∑ m ∈ Finset.Icc M₁ M₂, ∑ k ∈ Finset.Icc K₁ K₂,
      if Nat.Coprime (m * k) (d * r) then α m * β k else 0) / (Nat.totient d : ℂ))

theorem boxCenteredErrZ_eq_delta1_add_delta2 {a : ℤ} {d r M₁ M₂ K₁ K₂ : ℕ}
    (hd : 1 ≤ d) (hr : 1 ≤ r) (α β : ℕ → ℂ) :
    boxCenteredErrZ a (d * r) M₁ M₂ K₁ K₂ α β =
      delta1TermZ a d r M₁ M₂ K₁ K₂ α β + delta2TermZ a d r M₁ M₂ K₁ K₂ α β := by
  unfold boxCenteredErrZ delta1TermZ delta2TermZ
  have hphid : (Nat.totient d : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hd).ne'
  have hphidr : (Nat.totient (d * r) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (Nat.mul_pos hd hr)).ne'
  field_simp [hphid, hphidr]; ring

set_option maxHeartbeats 1200000 in
/-- Single-`r` unconditional Bombieri–Vinogradov bound for `Δ_2` (ZERO `X^η` loss):
for fixed `r ≥ 1`, sums over `d ∈ Dset` using `sw_coprime_char_sum_le_log` for `1 < q ≤ L`
and dyadic `mult_large_sieve_bilinear_Icc` for `L < q ≤ D₂`. -/
private lemma delta2_single_r_bound_bfi {a : ℤ} {X M₁ M₂ K₁ K₂ D₁ D₂ r : ℕ}
    {ε L C_q : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 1 / 100)
    (hX_exp : Real.exp 2000 ≤ (X : ℝ))
    (hL1 : 1 ≤ L) (hL_small : L ≤ (X : ℝ) ^ (ε / 20))
    (hCq1 : 1 ≤ C_q)
    (hTauQ : ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C_q * (n : ℝ) ^ ((1 : ℝ) / 4))
    (hM₁ : 1 ≤ M₁) (hM : M₁ ≤ M₂) (hM₂ : M₂ ≤ 2 * M₁)
    (hK₁ : 1 ≤ K₁) (hK : K₁ ≤ K₂) (hK₂ : K₂ ≤ 2 * K₁)
    (hK_lo : (X : ℝ) ^ ((1 : ℝ) / 3 - ε / 40) ≤ (K₁ : ℝ))
    (hK_hi : (K₂ : ℝ) ≤ 16 * (X : ℝ) ^ ((1 : ℝ) / 2))
    (hMK_lo : (X : ℝ) ^ (1 - ε / 40) ≤ ((M₁ * K₁ : ℕ) : ℝ))
    (hMK_hi : M₂ * K₂ ≤ X)
    (hD₁ : 1 ≤ D₁) (hD : D₁ ≤ D₂) (hD₂ : D₂ ≤ 2 * D₁)
    (hD_hi : (D₂ : ℝ) ≤ (K₁ : ℝ) / (X : ℝ) ^ (ε / 10))
    (hr1 : 1 ≤ r)
    {α β : ℕ → ℂ} {γd : ℕ → ℝ}
    (hα_tau : ∀ m ∈ Finset.Icc M₁ M₂, ‖α m‖ ≤ (m.divisors.card : ℝ) ^ 2)
    (hβ_tau : ∀ k ∈ Finset.Icc K₁ K₂, ‖β k‖ ≤ (k.divisors.card : ℝ) ^ 2)
    (hβ_sw : HasLogSW K₁ L β)
    (hγd : ∀ d, |γd d| ≤ 1) :
    ‖∑ d ∈ (Finset.Icc D₁ D₂).filter (fun d => Odd d ∧ Nat.Coprime d a.natAbs),
        (γd d : ℂ) * delta2TermZ a d r M₁ M₂ K₁ K₂ α β‖ ≤
      ((r.divisors.card : ℝ) / (Nat.totient r : ℝ)) *
        ((6 * C_q ^ 2 + 1200) * (X : ℝ) * (1 + Real.log (X : ℝ)) ^ 19 / L) := by
  have hXpos : (0 : ℝ) < (X : ℝ) := lt_of_lt_of_le (Real.exp_pos 2000) hX_exp
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by linarith [Real.add_one_le_exp (2000 : ℝ)]
  have hX2 : 2 ≤ X := by
    have : (2 : ℝ) ≤ (X : ℝ) := by linarith [Real.add_one_le_exp (2000 : ℝ)]
    exact_mod_cast this
  have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hX1
  have h1logX : 1 ≤ 1 + Real.log (X : ℝ) := by linarith
  have hLpos : 0 < L := by linarith
  have hphir_pos : (0 : ℝ) < (Nat.totient r : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hr1)
  have htaur1 : (1 : ℝ) ≤ (r.divisors.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
  have hM₂X : M₂ ≤ X := (Nat.le_mul_of_pos_right M₂ (by omega : 0 < K₂)).trans hMK_hi
  have hK₂X : K₂ ≤ X := (Nat.le_mul_of_pos_left K₂ (by omega : 0 < M₂)).trans hMK_hi
  have hD₂X : D₂ ≤ X := by
    have h1 : (D₂ : ℝ) ≤ (K₁ : ℝ) := hD_hi.trans (div_le_self (Nat.cast_nonneg _) (Real.one_le_rpow hX1 (by positivity)))
    have h2 : (K₁ : ℝ) ≤ (X : ℝ) := by exact_mod_cast hK.trans hK₂X
    exact_mod_cast h1.trans h2
  have hMK_leX : (M₁ : ℝ) * (K₁ : ℝ) ≤ (X : ℝ) := by exact_mod_cast ((Nat.mul_le_mul hM hK).trans hMK_hi)
  let Dset := (Finset.Icc D₁ D₂).filter (fun d => Odd d ∧ Nat.Coprime d a.natAbs)
  -- Step 1: Bound each `d ∈ Dset` by nonprincipal characters grouped by primitive conductor `1 < q ∣ d`.
  have hstep_d : ∀ d ∈ Dset,
      ‖(γd d : ℂ) * delta2TermZ a d r M₁ M₂ K₁ K₂ α β‖ ≤
      (1 / (Nat.totient r : ℝ)) *
        ∑ q ∈ d.divisors.filter (fun q => 1 < q ∧ Odd q),
          (1 / (Nat.totient (d / q) : ℝ)) * (1 / (Nat.totient q : ℝ)) *
          ∑ χ₀ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (·.IsPrimitive),
            ‖∑ m ∈ (Finset.Icc M₁ M₂).filter (fun m => Nat.Coprime m (r * (d / q))), α m * χ₀ (m : ZMod q)‖ *
            ‖∑ k ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (r * (d / q))), β k * χ₀ (k : ZMod q)‖ := by
    intro d hd
    have hdI := (Finset.mem_filter.mp hd).1
    have hd_odd := (Finset.mem_filter.mp hd).2.1
    have hd_cop := (Finset.mem_filter.mp hd).2.2
    have hd1 : 1 ≤ d := hD₁.trans (Finset.mem_Icc.mp hdI).1
    have : NeZero d := ⟨by omega⟩
    unfold delta2TermZ
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_div, Complex.norm_natCast, Complex.norm_natCast]
    have hcoef_le : |γd d| * ((Nat.totient d : ℝ) / (Nat.totient (d * r) : ℝ)) ≤ 1 / (Nat.totient r : ℝ) := by
      have hdiv_le : (Nat.totient d : ℝ) / (Nat.totient (d * r) : ℝ) ≤ 1 / (Nat.totient r : ℝ) := by
        have hphidr_pos : (0 : ℝ) < (Nat.totient (d * r) : ℝ) :=
          Nat.cast_pos.mpr (Nat.totient_pos.mpr (Nat.mul_pos hd1 hr1))
        rw [div_le_div_iff₀ hphidr_pos hphir_pos, one_mul]
        exact_mod_cast totient_mul_ge_mul_totient d r
      exact (mul_le_mul (hγd d) hdiv_le (by positivity) zero_le_one).trans_eq (one_mul _)
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_right hcoef_le (norm_nonneg _)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity : (0 : ℝ) ≤ 1 / (Nat.totient r : ℝ))
    let a_d : ℕ := intModNat a d
    have ha_cop : Nat.Coprime a_d d := (intModNat_coprime_iff (a := a) hd1).mpr hd_cop
    have hinner :
        (∑ m ∈ Finset.Icc M₁ M₂, ∑ k ∈ Finset.Icc K₁ K₂,
          if ((d : ℤ) ∣ (((m * k : ℕ) : ℤ) - a)) ∧ Nat.Coprime (m * k) r then α m * β k else 0) -
        (∑ m ∈ Finset.Icc M₁ M₂, ∑ k ∈ Finset.Icc K₁ K₂,
          if Nat.Coprime (m * k) (d * r) then α m * β k else 0) / (Nat.totient d : ℂ) =
        (1 / (Nat.totient d : ℂ)) *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter (· ≠ 1),
            χ⁻¹ (a_d : ZMod d) *
              (∑ m ∈ (Finset.Icc M₁ M₂).filter (fun m => Nat.Coprime m r), α m * χ (m : ZMod d)) *
              (∑ k ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k r), β k * χ (k : ZMod d)) := by
      have hterm : ∀ m k : ℕ,
          (if ((d : ℤ) ∣ (((m * k : ℕ) : ℤ) - a)) ∧ Nat.Coprime (m * k) r then α m * β k else 0) -
          (if Nat.Coprime (m * k) (d * r) then α m * β k else 0) / (Nat.totient d : ℂ) =
          (1 / (Nat.totient d : ℂ)) *
            ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter (· ≠ 1),
              χ⁻¹ (a_d : ZMod d) *
                ((if Nat.Coprime m r then α m * χ (m : ZMod d) else 0) *
                 (if Nat.Coprime k r then β k * χ (k : ZMod d) else 0)) := by
        intro m k
        have hmod_iff : ((d : ℤ) ∣ (((m * k : ℕ) : ℤ) - a)) ↔ (m * k) % d = a_d % d := by
          have h1 := int_dvd_sub_iff_mod_eq (a := a) (n := m * k) hd1
          have hlt : a_d < d := by
            dsimp only [a_d, intModNat]
            have hpos : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd1
            have := Int.emod_lt_of_pos a hpos
            have := Int.emod_nonneg a hpos.ne'
            omega
          rw [Nat.mod_eq_of_lt hlt]; exact h1
        have hiff_and : (((d : ℤ) ∣ (((m * k : ℕ) : ℤ) - a)) ∧ Nat.Coprime (m * k) r) ↔
            ((m * k) % d = a_d % d ∧ Nat.Coprime (m * k) r) := and_congr_left' hmod_iff
        simp only [hiff_and]
        have hcop_iff : Nat.Coprime (m * k) r ↔ Nat.Coprime m r ∧ Nat.Coprime k r := Nat.coprime_mul_iff_left
        have hcop_dr : Nat.Coprime (m * k) (d * r) ↔ Nat.Coprime (m * k) d ∧ Nat.Coprime (m * k) r :=
          Nat.coprime_mul_iff_right
        by_cases hmr : Nat.Coprime m r ∧ Nat.Coprime k r
        · have hmkr : Nat.Coprime (m * k) r := hcop_iff.mpr hmr
          have hcond1 : ((m * k) % d = a_d % d ∧ Nat.Coprime (m * k) r) ↔ (m * k) % d = a_d % d :=
            ⟨fun h => h.1, fun h => ⟨h, hmkr⟩⟩
          have hcond2 : Nat.Coprime (m * k) (d * r) ↔ Nat.Coprime (m * k) d := by
            rw [hcop_dr]; exact ⟨fun h => h.1, fun h => ⟨h, hmkr⟩⟩
          simp_rw [hcond1, hcond2, ite_eq_left hmr.1, ite_eq_left hmr.2]
          have hch := modEq_sub_totient_eq_sum_nonprincipal (d := d) (a := a_d) (m := m) (k := k) ha_cop
          have h1 : (if (m * k) % d = a_d % d then α m * β k else 0) -
              (if Nat.Coprime (m * k) d then α m * β k else 0) / (Nat.totient d : ℂ) =
              (α m * β k) * ((if (m * k) % d = a_d % d then (1 : ℂ) else 0) -
                (if Nat.Coprime (m * k) d then (1 : ℂ) else 0) / (Nat.totient d : ℂ)) := by split_ifs <;> ring
          rw [h1, hch, mul_left_comm, Finset.mul_sum]
          congr 1; exact Finset.sum_congr rfl fun χ _ => by ring
        · have hnot : ¬ Nat.Coprime (m * k) r := fun h => hmr (hcop_iff.mp h)
          have hnot_dr : ¬ Nat.Coprime (m * k) (d * r) := fun h => hnot (hcop_dr.mp h).2
          have hzero_prod : ∀ χ : DirichletCharacter ℂ d,
              (if Nat.Coprime m r then α m * χ (m : ZMod d) else 0) *
              (if Nat.Coprime k r then β k * χ (k : ZMod d) else 0) = 0 := by
            intro χ; by_cases hm : Nat.Coprime m r
            · simp [show ¬ Nat.Coprime k r from fun hk => hmr ⟨hm, hk⟩]
            · simp [hm]
          simp [hnot, hnot_dr, hzero_prod]
      calc (∑ m ∈ Finset.Icc M₁ M₂, ∑ k ∈ Finset.Icc K₁ K₂, _) -
            (∑ m ∈ Finset.Icc M₁ M₂, ∑ k ∈ Finset.Icc K₁ K₂, _) / (Nat.totient d : ℂ)
          = ∑ m ∈ Finset.Icc M₁ M₂, ∑ k ∈ Finset.Icc K₁ K₂,
              ((if ((d : ℤ) ∣ (((m * k : ℕ) : ℤ) - a)) ∧ Nat.Coprime (m * k) r then α m * β k else 0) -
               (if Nat.Coprime (m * k) (d * r) then α m * β k else 0) / (Nat.totient d : ℂ)) := by
            rw [Finset.sum_div, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun m _ => by rw [Finset.sum_div, ← Finset.sum_sub_distrib]
        _ = ∑ m ∈ Finset.Icc M₁ M₂, ∑ k ∈ Finset.Icc K₁ K₂,
              (1 / (Nat.totient d : ℂ)) *
                ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter (· ≠ 1),
                  χ⁻¹ (a_d : ZMod d) *
                    ((if Nat.Coprime m r then α m * χ (m : ZMod d) else 0) *
                     (if Nat.Coprime k r then β k * χ (k : ZMod d) else 0)) :=
            Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ => hterm m k
        _ = (1 / (Nat.totient d : ℂ)) *
              ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter (· ≠ 1),
                χ⁻¹ (a_d : ZMod d) *
                  (∑ m ∈ Finset.Icc M₁ M₂, if Nat.Coprime m r then α m * χ (m : ZMod d) else 0) *
                  (∑ k ∈ Finset.Icc K₁ K₂, if Nat.Coprime k r then β k * χ (k : ZMod d) else 0) := by
            simp_rw [← Finset.mul_sum]; congr 1
            rw [Finset.sum_comm]; simp_rw [Finset.sum_comm (s := Finset.Icc K₁ K₂)]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun χ _ => ?_
            rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
        _ = _ := by
            congr 1; refine Finset.sum_congr rfl fun χ _ => by rw [← Finset.sum_filter, ← Finset.sum_filter]
    rw [hinner, norm_mul, norm_div, norm_one, Complex.norm_natCast]
    have hprim := norm_sum_nonprincipal_le_sum_prim (d := d)
      (f := fun χ => χ⁻¹ (a_d : ZMod d) *
        (∑ m ∈ (Finset.Icc M₁ M₂).filter (fun m => Nat.Coprime m r), α m * χ (m : ZMod d)) *
        (∑ k ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k r), β k * χ (k : ZMod d)))
      (g := fun q χ₀ =>
        ‖∑ m ∈ (Finset.Icc M₁ M₂).filter (fun m => Nat.Coprime m (r * (d / q))), α m * χ₀ (m : ZMod q)‖ *
        ‖∑ k ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (r * (d / q))), β k * χ₀ (k : ZMod q)‖)
      (fun _ _ => by positivity)
      (fun χ _ => by
        rw [norm_mul, norm_mul]
        have ha1 : ‖χ⁻¹ (a_d : ZMod d)‖ ≤ 1 := (χ⁻¹).norm_le_one _
        have hrew_sum : ∀ (A B : ℕ) (f : ℕ → ℂ),
            ∑ n ∈ (Finset.Icc A B).filter (fun n => Nat.Coprime n r), f n * χ (n : ZMod d) =
            ∑ n ∈ (Finset.Icc A B).filter (fun n => Nat.Coprime n (r * (d / χ.conductor))),
              f n * χ.primitiveCharacter (n : ZMod χ.conductor) := by
          intro A B f
          have hdvd : χ.conductor ∣ d := DirichletCharacter.conductor_dvd_level χ
          have hmul_d : χ.conductor * (d / χ.conductor) = d := Nat.mul_div_cancel' hdvd
          have hcop_split : ∀ n, Nat.Coprime n d ↔ Nat.Coprime n χ.conductor ∧ Nat.Coprime n (d / χ.conductor) :=
            fun n => by rw [← Nat.coprime_mul_iff_right, hmul_d]
          rw [Finset.sum_filter, Finset.sum_filter]
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [dirichletChar_apply_eq_primitive χ n]
          by_cases hnr : Nat.Coprime n r
          · by_cases hnd' : Nat.Coprime n (d / χ.conductor)
            · have hcop_rd' : Nat.Coprime n (r * (d / χ.conductor)) := Nat.coprime_mul_iff_right.mpr ⟨hnr, hnd'⟩
              rw [ite_eq_left hnr, ite_eq_left hcop_rd']
              by_cases hnq : Nat.Coprime n χ.conductor
              · rw [ite_eq_left ((hcop_split n).mpr ⟨hnq, hnd'⟩)]
              · have hnd_not : ¬ Nat.Coprime n d := fun h => hnq ((hcop_split n).mp h).1
                rw [ite_eq_right hnd_not, mul_zero,
                  MulChar.map_nonunit χ.primitiveCharacter (mt (ZMod.isUnit_iff_coprime n χ.conductor).mp hnq), mul_zero]
            · have hnd_not : ¬ Nat.Coprime n d := fun h => hnd' ((hcop_split n).mp h).2
              have hcop_not : ¬ Nat.Coprime n (r * (d / χ.conductor)) := fun h => hnd' (Nat.coprime_mul_iff_right.mp h).2
              rw [ite_eq_left hnr, ite_eq_right hnd_not, ite_eq_right hcop_not, mul_zero]
          · have hcop_not : ¬ Nat.Coprime n (r * (d / χ.conductor)) := fun h => hnr (Nat.coprime_mul_iff_right.mp h).1
            rw [ite_eq_right hnr, ite_eq_right hcop_not]
        rw [hrew_sum M₁ M₂ α, hrew_sum K₁ K₂ β]
        exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) ha1) (norm_nonneg _)))
    have hfilt_odd : d.divisors.filter (fun q => 1 < q) = d.divisors.filter (fun q => 1 < q ∧ Odd q) := by
      ext q; simp only [Finset.mem_filter]; constructor
      · rintro ⟨hq, h1⟩; exact ⟨hq, h1, hd_odd.of_dvd_nat (Nat.dvd_of_mem_divisors hq)⟩
      · rintro ⟨hq, h1, _⟩; exact ⟨hq, h1⟩
    rw [hfilt_odd] at hprim
    calc (1 / (Nat.totient d : ℝ)) * ‖_‖
        ≤ (1 / (Nat.totient d : ℝ)) * ∑ q ∈ d.divisors.filter (fun q => 1 < q ∧ Odd q), _ :=
          mul_le_mul_of_nonneg_left hprim (by positivity)
      _ = ∑ q ∈ d.divisors.filter (fun q => 1 < q ∧ Odd q),
            (1 / (Nat.totient d : ℝ)) * ∑ χ₀ ∈ _, _ := Finset.mul_sum _ _ _
      _ ≤ ∑ q ∈ d.divisors.filter (fun q => 1 < q ∧ Odd q),
            (1 / (Nat.totient (d / q) : ℝ)) * (1 / (Nat.totient q : ℝ)) * ∑ χ₀ ∈ _, _ := by
          refine Finset.sum_le_sum fun q hq => ?_
          have hqdvd : q ∣ d := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hq).1
          have hqpos : 0 < q := by have := (Finset.mem_filter.mp hq).2.1; omega
          have hdqpos : 0 < d / q := Nat.div_pos (Nat.le_of_dvd (by omega) hqdvd) hqpos
          have htot : (Nat.totient (d / q) : ℝ) * (Nat.totient q : ℝ) ≤ (Nat.totient d : ℝ) := by
            have h1 := totient_mul_ge_mul_totient (d / q) q
            rw [Nat.div_mul_cancel hqdvd] at h1; exact_mod_cast h1
          have hinv : 1 / (Nat.totient d : ℝ) ≤ (1 / (Nat.totient (d / q) : ℝ)) * (1 / (Nat.totient q : ℝ)) := by
            rw [one_div_mul_one_div]
            exact one_div_le_one_div_of_le
              (mul_pos (Nat.cast_pos.mpr (Nat.totient_pos.mpr hdqpos)) (Nat.cast_pos.mpr (Nat.totient_pos.mpr hqpos))) htot
          exact mul_le_mul_of_nonneg_right hinv (Finset.sum_nonneg fun _ _ => by positivity)
  -- Step 2: Sum over `d ∈ Dset` and swap `(d, q) ↦ (d' = d / q, q)`.
  let innerG : ℕ → ℕ → ℝ := fun d' q =>
    (1 / (Nat.totient q : ℝ)) *
      ∑ χ₀ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (·.IsPrimitive),
        ‖∑ m ∈ (Finset.Icc M₁ M₂).filter (fun m => Nat.Coprime m (r * d')), α m * χ₀ (m : ZMod q)‖ *
        ‖∑ k ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (r * d')), β k * χ₀ (k : ZMod q)‖
  have hswap :
      ‖∑ d ∈ Dset, (γd d : ℂ) * delta2TermZ a d r M₁ M₂ K₁ K₂ α β‖ ≤
      (1 / (Nat.totient r : ℝ)) *
        ∑ d' ∈ Finset.Icc 1 D₂, (1 / (Nat.totient d' : ℝ)) *
          ∑ q ∈ (Finset.Icc 2 D₂).filter (fun q => Odd q), innerG d' q := by
    have h1 : ‖∑ d ∈ Dset, (γd d : ℂ) * delta2TermZ a d r M₁ M₂ K₁ K₂ α β‖ ≤
        (1 / (Nat.totient r : ℝ)) *
          ∑ d ∈ Dset, ∑ q ∈ d.divisors.filter (fun q => 1 < q ∧ Odd q),
            (1 / (Nat.totient (d / q) : ℝ)) * innerG (d / q) q := by
      rw [Finset.mul_sum]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => by
        simpa only [innerG, mul_assoc] using hstep_d d hd)
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    let S_src := Dset.sigma fun d => d.divisors.filter (fun q => 1 < q ∧ Odd q)
    let S_tgt := Finset.Icc 1 D₂ ×ˢ (Finset.Icc 2 D₂).filter (fun q => Odd q)
    have hinj : Set.InjOn (fun x : Σ _ : ℕ, ℕ => (x.1 / x.2, x.2)) ↑S_src := by
      rintro ⟨d₁, q₁⟩ hx₁ ⟨d₂, q₂⟩ hx₂ heq
      rcases Prod.mk.inj heq with ⟨hdq, hqeq⟩
      dsimp only at hdq hqeq; subst hqeq
      have h1' : d₁ / q₁ * q₁ = d₁ :=
        Nat.div_mul_cancel (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp (Finset.mem_sigma.mp hx₁).2).1)
      have h2' : d₂ / q₁ * q₁ = d₂ :=
        Nat.div_mul_cancel (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp (Finset.mem_sigma.mp hx₂).2).1)
      have hd_eq : d₁ = d₂ := by rw [← h1', ← h2', hdq]
      subst hd_eq; rfl
    have hsub : S_src.image (fun x : Σ _ : ℕ, ℕ => (x.1 / x.2, x.2)) ⊆ S_tgt := by
      intro p hp
      obtain ⟨⟨d, q⟩, hx, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨hdS, hqF⟩ := Finset.mem_sigma.mp hx
      have hdI := Finset.mem_Icc.mp (Finset.mem_filter.mp hdS).1
      have hqdvd := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hqF).1
      have hqgt1 := (Finset.mem_filter.mp hqF).2.1
      have hqodd := (Finset.mem_filter.mp hqF).2.2
      have hd1 : 1 ≤ d := hD₁.trans hdI.1
      exact Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hqdvd) (by omega), (Nat.div_le_self d q).trans hdI.2⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hqgt1, (Nat.le_of_dvd (by omega) hqdvd).trans hdI.2⟩, hqodd⟩⟩
    calc ∑ d ∈ Dset, ∑ q ∈ d.divisors.filter (fun q => 1 < q ∧ Odd q),
            (1 / (Nat.totient (d / q) : ℝ)) * innerG (d / q) q
        = ∑ x ∈ S_src, (1 / (Nat.totient (x.1 / x.2) : ℝ)) * innerG (x.1 / x.2) x.2 := by
          dsimp only [S_src]; rw [Finset.sum_sigma]
      _ = ∑ p ∈ S_src.image (fun x : Σ _ : ℕ, ℕ => (x.1 / x.2, x.2)),
            (1 / (Nat.totient p.1 : ℝ)) * innerG p.1 p.2 := by
          symm
          exact Finset.sum_image (f := fun p : ℕ × ℕ => (1 / (Nat.totient p.1 : ℝ)) * innerG p.1 p.2) hinj
      _ ≤ ∑ p ∈ S_tgt, (1 / (Nat.totient p.1 : ℝ)) * innerG p.1 p.2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
            mul_nonneg (by positivity) (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity))
      _ = ∑ d' ∈ Finset.Icc 1 D₂, (1 / (Nat.totient d' : ℝ)) *
            ∑ q ∈ (Finset.Icc 2 D₂).filter (fun q => Odd q), innerG d' q := by
          dsimp only [S_tgt]; rw [Finset.sum_product]
          refine Finset.sum_congr rfl fun d' _ => ?_
          dsimp only; rw [Finset.mul_sum]
  -- Step 3: Split `q ∈ (Icc 2 D₂).filter Odd` into Zone 1 (`q ≤ ⌊L⌋₊`) and Zone 2 (`⌊L⌋₊ + 1 ≤ q ≤ D₂`).
  set Q_sw : ℕ := ⌊L⌋₊
  have hQsw1 : 1 ≤ Q_sw := Nat.le_floor hL1
  have hQsw_le : (Q_sw : ℝ) ≤ L := Nat.floor_le hLpos.le
  have hQsw_gt : L < ((Q_sw + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one L
  have hZone1 : ∀ d' ∈ Finset.Icc 1 D₂,
      ∑ q ∈ ((Finset.Icc 2 D₂).filter (fun q => Odd q)).filter (fun q => q ≤ Q_sw), innerG d' q ≤
        (r.divisors.card : ℝ) * (d'.divisors.card : ℝ) *
          (6 * C_q ^ 2 * (X : ℝ) * (1 + Real.log (X : ℝ)) ^ 8 / L) := by
    intro d' hd'
    have hd'1 : 1 ≤ d' := (Finset.mem_Icc.mp hd').1
    have hsum_m : ∀ (q : ℕ) (χ₀ : DirichletCharacter ℂ q),
        ‖∑ m ∈ (Finset.Icc M₁ M₂).filter (fun m => Nat.Coprime m (r * d')), α m * χ₀ (m : ZMod q)‖ ≤
          2 * (M₁ : ℝ) * (1 + Real.log (X : ℝ)) ^ 4 := by
      intro q χ₀
      have hsub : (Finset.Icc M₁ M₂).filter (fun m => Nat.Coprime m (r * d')) ⊆ Finset.Icc 1 M₂ :=
        fun m hm => Finset.mem_Icc.mpr ⟨hM₁.trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1,
          (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2⟩
      have hM₂1 : 1 ≤ M₂ := hM₁.trans hM
      have hlogM : Real.log (M₂ : ℝ) ≤ Real.log (X : ℝ) :=
        Real.log_le_log (by exact_mod_cast hM₂1) (by exact_mod_cast hM₂X)
      have hlogM_nn : 0 ≤ Real.log (M₂ : ℝ) := Real.log_nonneg (by exact_mod_cast hM₂1)
      calc _ ≤ ∑ m ∈ (Finset.Icc M₁ M₂).filter (fun m => Nat.Coprime m (r * d')), ‖α m * χ₀ (m : ZMod q)‖ := norm_sum_le _ _
        _ ≤ ∑ m ∈ (Finset.Icc M₁ M₂).filter (fun m => Nat.Coprime m (r * d')), (m.divisors.card : ℝ) ^ 2 := by
            refine Finset.sum_le_sum fun m hm => ?_
            rw [norm_mul]
            exact (mul_le_of_le_one_right (norm_nonneg _) (χ₀.norm_le_one _)).trans
              (hα_tau m (Finset.mem_filter.mp hm).1)
        _ ≤ ∑ m ∈ Finset.Icc 1 M₂, (m.divisors.card : ℝ) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ ≤ (M₂ : ℝ) * (1 + Real.log (M₂ : ℝ)) ^ 4 := by
            simpa [show (2 : ℕ) ^ 2 = 4 by decide] using sum_divisors_card_pow_le 2 M₂ hM₂1
        _ ≤ (2 * (M₁ : ℝ)) * (1 + Real.log (X : ℝ)) ^ 4 :=
            mul_le_mul (by exact_mod_cast hM₂) (pow_le_pow_left₀ (by linarith) (by linarith) 4) (by positivity) (by positivity)
    have hq_pt : ∀ q ∈ ((Finset.Icc 2 D₂).filter (fun q => Odd q)).filter (fun q => q ≤ Q_sw),
        innerG d' q ≤ (r.divisors.card : ℝ) * (d'.divisors.card : ℝ) *
          (6 * C_q ^ 2 * (X : ℝ) * (1 + Real.log (X : ℝ)) ^ 8 / L ^ 2) := by
      intro q hq
      obtain ⟨hqF, hq_le_sw⟩ := Finset.mem_filter.mp hq
      obtain ⟨hqI, hq_odd⟩ := Finset.mem_filter.mp hqF
      have hqgt1 : 1 < q := by have := (Finset.mem_Icc.mp hqI).1; omega
      have hq_le_L : (q : ℝ) ≤ L := (by exact_mod_cast hq_le_sw : (q : ℝ) ≤ (Q_sw : ℝ)).trans hQsw_le
      have : NeZero q := ⟨by omega⟩
      have hcard_prim : (((Finset.univ : Finset (DirichletCharacter ℂ q)).filter (·.IsPrimitive)).card : ℝ) ≤
          (Nat.totient q : ℝ) := by
        have h1 := Finset.card_filter_le (Finset.univ : Finset (DirichletCharacter ℂ q)) (·.IsPrimitive)
        rw [Finset.card_univ, card_dirichletCharacter_eq_totient_ms] at h1
        exact_mod_cast h1
      have htau_rd' : ((r * d').divisors.card : ℝ) ≤ (r.divisors.card : ℝ) * (d'.divisors.card : ℝ) := by
        exact_mod_cast card_divisors_mul_le r d'
      dsimp only [innerG]
      calc (1 / (Nat.totient q : ℝ)) * ∑ χ₀ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (·.IsPrimitive), _
          ≤ (1 / (Nat.totient q : ℝ)) * ∑ _χ₀ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (·.IsPrimitive),
              ((2 * (M₁ : ℝ) * (1 + Real.log (X : ℝ)) ^ 4) *
               (((r * d').divisors.card : ℝ) * (3 * C_q ^ 2 * (K₁ : ℝ) * (1 + Real.log (X : ℝ)) ^ 4 / L ^ 2))) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun χ₀ hχ₀ => ?_) (by positivity)
            have hχ_ne : χ₀ ≠ 1 := by
              intro h1; have hprim := (Finset.mem_filter.mp hχ₀).2
              have hc : χ₀.conductor = q := hprim
              rw [h1, DirichletCharacter.conductor_one] at hc; omega
            exact mul_le_mul (hsum_m q χ₀)
              (sw_coprime_char_sum_le_log hX2 hK₁ hK hK₂ hK₂X (Nat.mul_pos hr1 hd'1) hL1 hCq1 hTauQ
                hqgt1 hq_odd hq_le_L hβ_tau hβ_sw hχ_ne) (norm_nonneg _) (by positivity)
        _ = ((((Finset.univ : Finset (DirichletCharacter ℂ q)).filter (·.IsPrimitive)).card : ℝ) / (Nat.totient q : ℝ)) *
              (((r * d').divisors.card : ℝ) * (6 * C_q ^ 2 * ((M₁ : ℝ) * (K₁ : ℝ)) * (1 + Real.log (X : ℝ)) ^ 8 / L ^ 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ 1 * (((r.divisors.card : ℝ) * (d'.divisors.card : ℝ)) *
              (6 * C_q ^ 2 * (X : ℝ) * (1 + Real.log (X : ℝ)) ^ 8 / L ^ 2)) := by
            refine mul_le_mul ((div_le_one (Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega)))).mpr hcard_prim) ?_
              (by positivity) zero_le_one
            gcongr
        _ = (r.divisors.card : ℝ) * (d'.divisors.card : ℝ) *
              (6 * C_q ^ 2 * (X : ℝ) * (1 + Real.log (X : ℝ)) ^ 8 / L ^ 2) := by ring
    have hcard_q : ((((Finset.Icc 2 D₂).filter (fun q => Odd q)).filter (fun q => q ≤ Q_sw)).card : ℝ) ≤ L := by
      have hsub : ((Finset.Icc 2 D₂).filter (fun q => Odd q)).filter (fun q => q ≤ Q_sw) ⊆ Finset.Icc 1 Q_sw := by
        intro q hq
        exact Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1; omega,
          (Finset.mem_filter.mp hq).2⟩
      have hc : (((Finset.Icc 2 D₂).filter (fun q => Odd q)).filter (fun q => q ≤ Q_sw)).card ≤ Q_sw :=
        (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc, Nat.add_sub_cancel])
      exact (by exact_mod_cast hc : _ ≤ (Q_sw : ℝ)).trans hQsw_le
    calc ∑ q ∈ ((Finset.Icc 2 D₂).filter (fun q => Odd q)).filter (fun q => q ≤ Q_sw), innerG d' q
        ≤ ∑ _q ∈ ((Finset.Icc 2 D₂).filter (fun q => Odd q)).filter (fun q => q ≤ Q_sw),
            ((r.divisors.card : ℝ) * (d'.divisors.card : ℝ) *
              (6 * C_q ^ 2 * (X : ℝ) * (1 + Real.log (X : ℝ)) ^ 8 / L ^ 2)) := Finset.sum_le_sum hq_pt
      _ = ((((Finset.Icc 2 D₂).filter (fun q => Odd q)).filter (fun q => q ≤ Q_sw)).card : ℝ) *
            ((r.divisors.card : ℝ) * (d'.divisors.card : ℝ) *
              (6 * C_q ^ 2 * (X : ℝ) * (1 + Real.log (X : ℝ)) ^ 8 / L ^ 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ L * ((r.divisors.card : ℝ) * (d'.divisors.card : ℝ) *
            (6 * C_q ^ 2 * (X : ℝ) * (1 + Real.log (X : ℝ)) ^ 8 / L ^ 2)) :=
          mul_le_mul_of_nonneg_right hcard_q (by positivity)
      _ = (r.divisors.card : ℝ) * (d'.divisors.card : ℝ) *
            (6 * C_q ^ 2 * (X : ℝ) * (1 + Real.log (X : ℝ)) ^ 8 / L) := by field_simp [hLpos.ne']
  -- Zone 2 (`Q_sw + 1 ≤ q ≤ D₂`): dyadic `mult_large_sieve_bilinear_Icc` (ZERO `X^η` loss!).
  have hZone2 : ∀ d' ∈ Finset.Icc 1 D₂,
      ∑ q ∈ ((Finset.Icc 2 D₂).filter (fun q => Odd q)).filter (fun q => ¬ q ≤ Q_sw), innerG d' q ≤
        1200 * (X : ℝ) * (1 + Real.log (X : ℝ)) ^ 17 / L := by
    intro d' _
    by_cases hnonempty : Q_sw + 1 ≤ D₂
    · have hsub_q : ((Finset.Icc 2 D₂).filter (fun q => Odd q)).filter (fun q => ¬ q ≤ Q_sw) ⊆
          Finset.Icc (Q_sw + 1) D₂ := by
        intro q hq
        exact Finset.mem_Icc.mpr ⟨by have := (Finset.mem_filter.mp hq).2; omega,
          (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2⟩
      have hdyad := sum_Icc_le_dyadic_cover (A := Q_sw + 1) (B := D₂) (by omega) hnonempty
        (f := innerG d') (fun q => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity))
        (M := 600 * (X : ℝ) * (1 + Real.log (X : ℝ)) ^ 16 / L)
        (fun U₁ U₂ hU₁_ge hU_ord hU₂_le hU₂_D₂ => by
          let α' : ℕ → ℂ := fun m => if Nat.Coprime m (r * d') then α m else 0
          let β' : ℕ → ℂ := fun k => if Nat.Coprime k (r * d') then β k else 0
          have hrew_q : ∀ q ∈ Finset.Icc U₁ U₂,
              innerG d' q = (1 / (Nat.totient q : ℝ)) *
                ∑ χ₀ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (·.IsPrimitive),
                  ‖∑ m ∈ Finset.Icc M₁ M₂, α' m * χ₀ (m : ZMod q)‖ *
                  ‖∑ k ∈ Finset.Icc K₁ K₂, β' k * χ₀ (k : ZMod q)‖ := by
            intro q _
            dsimp only [innerG]; congr 1; refine Finset.sum_congr rfl fun χ₀ _ => ?_
            congr 1
            · rw [Finset.sum_filter]; congr 1
              refine Finset.sum_congr rfl fun m _ => by
                dsimp only [α']; split_ifs
                · rfl
                · simp
            · rw [Finset.sum_filter]; congr 1
              refine Finset.sum_congr rfl fun k _ => by
                dsimp only [β']; split_ifs
                · rfl
                · simp
          rw [Finset.sum_congr rfl hrew_q]
          have hLS := mult_large_sieve_bilinear_Icc hM hK (by omega : 1 ≤ U₁) hU_ord α' β'
          have hL2_α : ∑ m ∈ Finset.Icc M₁ M₂, ‖α' m‖ ^ 2 ≤ 2 * (M₁ : ℝ) * (1 + Real.log (X : ℝ)) ^ 16 := by
            have hM₂1 : 1 ≤ M₂ := hM₁.trans hM
            have hlogM : Real.log (M₂ : ℝ) ≤ Real.log (X : ℝ) :=
              Real.log_le_log (by exact_mod_cast hM₂1) (by exact_mod_cast hM₂X)
            have hlogM_nn : 0 ≤ Real.log (M₂ : ℝ) := Real.log_nonneg (by exact_mod_cast hM₂1)
            have hsubM : Finset.Icc M₁ M₂ ⊆ Finset.Icc 1 M₂ := fun m hm =>
              Finset.mem_Icc.mpr ⟨hM₁.trans (Finset.mem_Icc.mp hm).1, (Finset.mem_Icc.mp hm).2⟩
            calc ∑ m ∈ Finset.Icc M₁ M₂, ‖α' m‖ ^ 2
                ≤ ∑ m ∈ Finset.Icc M₁ M₂, (m.divisors.card : ℝ) ^ 4 := by
                  refine Finset.sum_le_sum fun m hm => ?_
                  dsimp only [α']; split_ifs
                  · calc ‖α m‖ ^ 2 ≤ ((m.divisors.card : ℝ) ^ 2) ^ 2 :=
                          pow_le_pow_left₀ (norm_nonneg _) (hα_tau m hm) 2
                      _ = (m.divisors.card : ℝ) ^ 4 := by ring
                  · simp
              _ ≤ ∑ m ∈ Finset.Icc 1 M₂, (m.divisors.card : ℝ) ^ 4 :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsubM fun _ _ _ => by positivity
              _ ≤ (M₂ : ℝ) * (1 + Real.log (M₂ : ℝ)) ^ 16 := by
                  simpa [show (2 : ℕ) ^ 4 = 16 by decide] using sum_divisors_card_pow_le 4 M₂ hM₂1
              _ ≤ (2 * (M₁ : ℝ)) * (1 + Real.log (X : ℝ)) ^ 16 :=
                  mul_le_mul (by exact_mod_cast hM₂) (pow_le_pow_left₀ (by linarith) (by linarith) 16)
                    (by positivity) (by positivity)
          have hL2_β : ∑ k ∈ Finset.Icc K₁ K₂, ‖β' k‖ ^ 2 ≤ 2 * (K₁ : ℝ) * (1 + Real.log (X : ℝ)) ^ 16 := by
            have hK₂1 : 1 ≤ K₂ := hK₁.trans hK
            have hlogK : Real.log (K₂ : ℝ) ≤ Real.log (X : ℝ) :=
              Real.log_le_log (by exact_mod_cast hK₂1) (by exact_mod_cast hK₂X)
            have hlogK_nn : 0 ≤ Real.log (K₂ : ℝ) := Real.log_nonneg (by exact_mod_cast hK₂1)
            have hsubK : Finset.Icc K₁ K₂ ⊆ Finset.Icc 1 K₂ := fun k hk =>
              Finset.mem_Icc.mpr ⟨hK₁.trans (Finset.mem_Icc.mp hk).1, (Finset.mem_Icc.mp hk).2⟩
            calc ∑ k ∈ Finset.Icc K₁ K₂, ‖β' k‖ ^ 2
                ≤ ∑ k ∈ Finset.Icc K₁ K₂, (k.divisors.card : ℝ) ^ 4 := by
                  refine Finset.sum_le_sum fun k hk => ?_
                  dsimp only [β']; split_ifs
                  · calc ‖β k‖ ^ 2 ≤ ((k.divisors.card : ℝ) ^ 2) ^ 2 :=
                          pow_le_pow_left₀ (norm_nonneg _) (hβ_tau k hk) 2
                      _ = (k.divisors.card : ℝ) ^ 4 := by ring
                  · simp
              _ ≤ ∑ k ∈ Finset.Icc 1 K₂, (k.divisors.card : ℝ) ^ 4 :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsubK fun _ _ _ => by positivity
              _ ≤ (K₂ : ℝ) * (1 + Real.log (K₂ : ℝ)) ^ 16 := by
                  simpa [show (2 : ℕ) ^ 4 = 16 by decide] using sum_divisors_card_pow_le 4 K₂ hK₂1
              _ ≤ (2 * (K₁ : ℝ)) * (1 + Real.log (X : ℝ)) ^ 16 :=
                  mul_le_mul (by exact_mod_cast hK₂) (pow_le_pow_left₀ (by linarith) (by linarith) 16)
                    (by positivity) (by positivity)
          have hMdiff : ((M₂ - M₁ : ℕ) : ℝ) + 2 * (U₂ : ℝ) ^ 2 ≤ (M₁ : ℝ) + 8 * (U₁ : ℝ) ^ 2 := by
            have h1 : ((M₂ - M₁ : ℕ) : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast (by omega : M₂ - M₁ ≤ M₁)
            have h2 : (U₂ : ℝ) ^ 2 ≤ 4 * (U₁ : ℝ) ^ 2 := by
              have := pow_le_pow_left₀ (Nat.cast_nonneg U₂) (by exact_mod_cast hU₂_le : (U₂ : ℝ) ≤ 2 * (U₁ : ℝ)) 2
              linarith [show (2 * (U₁ : ℝ)) ^ 2 = 4 * (U₁ : ℝ) ^ 2 by ring]
            linarith only [h1, h2]
          have hKdiff : ((K₂ - K₁ : ℕ) : ℝ) + 2 * (U₂ : ℝ) ^ 2 ≤ (K₁ : ℝ) + 8 * (U₁ : ℝ) ^ 2 := by
            have h1 : ((K₂ - K₁ : ℕ) : ℝ) ≤ (K₁ : ℝ) := by exact_mod_cast (by omega : K₂ - K₁ ≤ K₁)
            have h2 : (U₂ : ℝ) ^ 2 ≤ 4 * (U₁ : ℝ) ^ 2 := by
              have := pow_le_pow_left₀ (Nat.cast_nonneg U₂) (by exact_mod_cast hU₂_le : (U₂ : ℝ) ≤ 2 * (U₁ : ℝ)) 2
              linarith [show (2 * (U₁ : ℝ)) ^ 2 = 4 * (U₁ : ℝ) ^ 2 by ring]
            linarith only [h1, h2]
          have hsqM : Real.sqrt ((M₁ : ℝ) + 8 * (U₁ : ℝ) ^ 2) ≤ Real.sqrt (M₁ : ℝ) + 3 * (U₁ : ℝ) := by
            rw [Real.sqrt_le_left (by positivity)]
            have h1 : (Real.sqrt (M₁ : ℝ) + 3 * (U₁ : ℝ)) ^ 2 =
                (M₁ : ℝ) + 6 * Real.sqrt (M₁ : ℝ) * (U₁ : ℝ) + 9 * (U₁ : ℝ) ^ 2 := by
              ring_nf; rw [Real.sq_sqrt (Nat.cast_nonneg M₁)]; ring
            nlinarith [h1, Real.sqrt_nonneg (M₁ : ℝ), Nat.cast_nonneg (α := ℝ) U₁]
          have hsqK : Real.sqrt ((K₁ : ℝ) + 8 * (U₁ : ℝ) ^ 2) ≤ Real.sqrt (K₁ : ℝ) + 3 * (U₁ : ℝ) := by
            rw [Real.sqrt_le_left (by positivity)]
            have h1 : (Real.sqrt (K₁ : ℝ) + 3 * (U₁ : ℝ)) ^ 2 =
                (K₁ : ℝ) + 6 * Real.sqrt (K₁ : ℝ) * (U₁ : ℝ) + 9 * (U₁ : ℝ) ^ 2 := by
              ring_nf; rw [Real.sq_sqrt (Nat.cast_nonneg K₁)]; ring
            nlinarith [h1, Real.sqrt_nonneg (K₁ : ℝ), Nat.cast_nonneg (α := ℝ) U₁]
          have hU₁_gt_L : L < (U₁ : ℝ) := hQsw_gt.trans_le (by exact_mod_cast hU₁_ge)
          have hU₁_pos : (0 : ℝ) < (U₁ : ℝ) := lt_trans hLpos hU₁_gt_L
          -- Now bound `(1 / U₁) * (√M₁ + 3 U₁) * (√K₁ + 3 U₁) * (2 √(M₁ K₁)) ≤ 600 * X / L`!
          have hT1 : (M₁ : ℝ) * (K₁ : ℝ) / (U₁ : ℝ) ≤ (X : ℝ) / L :=
            div_le_div₀ hXpos.le hMK_leX hLpos hU₁_gt_L.le
          have hT2 : (M₁ : ℝ) * Real.sqrt (K₁ : ℝ) ≤ (X : ℝ) / L := by
            have hKsqrt_ge : L ≤ Real.sqrt (K₁ : ℝ) := by
              rw [Real.le_sqrt hLpos.le (Nat.cast_nonneg K₁)]
              calc L ^ 2 ≤ ((X : ℝ) ^ (ε / 20)) ^ 2 := pow_le_pow_left₀ hLpos.le hL_small 2
                _ = (X : ℝ) ^ (ε / 10) := by rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hXpos.le]; congr 1; ring
                _ ≤ (X : ℝ) ^ ((1 : ℝ) / 3 - ε / 40) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hε_le])
                _ ≤ (K₁ : ℝ) := hK_lo
            have hmul : (M₁ : ℝ) * Real.sqrt (K₁ : ℝ) * Real.sqrt (K₁ : ℝ) = (M₁ : ℝ) * (K₁ : ℝ) := by
              rw [mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg K₁)]
            rw [le_div_iff₀ hLpos]
            calc (M₁ : ℝ) * Real.sqrt (K₁ : ℝ) * L ≤ (M₁ : ℝ) * Real.sqrt (K₁ : ℝ) * Real.sqrt (K₁ : ℝ) :=
                  mul_le_mul_of_nonneg_left hKsqrt_ge (by positivity)
              _ = (M₁ : ℝ) * (K₁ : ℝ) := hmul
              _ ≤ (X : ℝ) := hMK_leX
          have hT3 : (K₁ : ℝ) * Real.sqrt (M₁ : ℝ) ≤ (X : ℝ) / L := by
            have hM1_lo : (X : ℝ) ^ ((1 : ℝ) / 3) ≤ (M₁ : ℝ) := by
              have hK1_hi : (K₁ : ℝ) ≤ 16 * (X : ℝ) ^ ((1 : ℝ) / 2) := (by exact_mod_cast hK : (K₁ : ℝ) ≤ (K₂ : ℝ)).trans hK_hi
              have h16_le : (16 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 10) := by
                have hX2000 : (2000 : ℝ) ≤ Real.log (X : ℝ) := by
                  rw [← Real.log_exp 2000]; exact Real.log_le_log (Real.exp_pos 2000) hX_exp
                have h1 : Real.log 16 ≤ ((1 : ℝ) / 10) * Real.log (X : ℝ) := by
                  have : Real.log 16 = 4 * Real.log 2 := by
                    rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
                  linarith only [this, Real.log_two_lt_d9, hX2000]
                rw [Real.rpow_def_of_pos hXpos, mul_comm, ← Real.exp_log (by norm_num : (0 : ℝ) < 16)]
                exact Real.exp_le_exp.mpr h1
              have hprod : (M₁ : ℝ) * (16 * (X : ℝ) ^ ((1 : ℝ) / 2)) ≥ (X : ℝ) ^ (1 - ε / 40) :=
                (by exact_mod_cast hMK_lo : (X : ℝ) ^ (1 - ε / 40) ≤ (M₁ : ℝ) * (K₁ : ℝ)).trans
                  (mul_le_mul_of_nonneg_left hK1_hi (Nat.cast_nonneg M₁))
              have hden : 16 * (X : ℝ) ^ ((1 : ℝ) / 2) ≤ (X : ℝ) ^ ((3 : ℝ) / 5) := by
                have hmul := mul_le_mul_of_nonneg_right h16_le (Real.rpow_nonneg hXpos.le ((1 : ℝ) / 2))
                rw [← Real.rpow_add hXpos] at hmul; norm_num at hmul; exact hmul
              have h2 : (X : ℝ) ^ (1 - ε / 40) ≤ (M₁ : ℝ) * (X : ℝ) ^ ((3 : ℝ) / 5) :=
                hprod.trans (mul_le_mul_of_nonneg_left hden (Nat.cast_nonneg M₁))
              have h3 : (X : ℝ) ^ ((1 : ℝ) / 3) * (X : ℝ) ^ ((3 : ℝ) / 5) ≤ (X : ℝ) ^ (1 - ε / 40) := by
                rw [← Real.rpow_add hXpos]; exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hε_le])
              exact le_of_mul_le_mul_right (h3.trans h2) (Real.rpow_pos_of_pos hXpos _)
            have hMsqrt_ge : L ≤ Real.sqrt (M₁ : ℝ) := by
              rw [Real.le_sqrt hLpos.le (Nat.cast_nonneg M₁)]
              calc L ^ 2 ≤ ((X : ℝ) ^ (ε / 20)) ^ 2 := pow_le_pow_left₀ hLpos.le hL_small 2
                _ = (X : ℝ) ^ (ε / 10) := by rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hXpos.le]; congr 1; ring
                _ ≤ (X : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hε_le])
                _ ≤ (M₁ : ℝ) := hM1_lo
            have hmul : (K₁ : ℝ) * Real.sqrt (M₁ : ℝ) * Real.sqrt (M₁ : ℝ) = (M₁ : ℝ) * (K₁ : ℝ) := by
              rw [mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg M₁), mul_comm]
            rw [le_div_iff₀ hLpos]
            calc (K₁ : ℝ) * Real.sqrt (M₁ : ℝ) * L ≤ (K₁ : ℝ) * Real.sqrt (M₁ : ℝ) * Real.sqrt (M₁ : ℝ) :=
                  mul_le_mul_of_nonneg_left hMsqrt_ge (by positivity)
              _ = (M₁ : ℝ) * (K₁ : ℝ) := hmul
              _ ≤ (X : ℝ) := hMK_leX
          have hT4 : (U₁ : ℝ) * Real.sqrt ((M₁ : ℝ) * (K₁ : ℝ)) ≤ 16 * ((X : ℝ) / L) := by
            have hU_le_D₂ : (U₁ : ℝ) ≤ (K₁ : ℝ) / (X : ℝ) ^ (ε / 10) :=
              (by exact_mod_cast hU_ord.trans hU₂_D₂ : (U₁ : ℝ) ≤ (D₂ : ℝ)).trans hD_hi
            have hK1_hi : (K₁ : ℝ) ≤ 16 * (X : ℝ) ^ ((1 : ℝ) / 2) := (by exact_mod_cast hK : (K₁ : ℝ) ≤ (K₂ : ℝ)).trans hK_hi
            have hsqMK_le : Real.sqrt ((M₁ : ℝ) * (K₁ : ℝ)) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) := by
              rw [← Real.sqrt_eq_rpow]; exact Real.sqrt_le_sqrt hMK_leX
            have hL_le_eps : L ≤ (X : ℝ) ^ (ε / 10) :=
              hL_small.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hε]))
            calc (U₁ : ℝ) * Real.sqrt ((M₁ : ℝ) * (K₁ : ℝ))
                ≤ ((K₁ : ℝ) / (X : ℝ) ^ (ε / 10)) * (X : ℝ) ^ ((1 : ℝ) / 2) :=
                  mul_le_mul hU_le_D₂ hsqMK_le (Real.sqrt_nonneg _) (by positivity)
              _ ≤ ((16 * (X : ℝ) ^ ((1 : ℝ) / 2)) / L) * (X : ℝ) ^ ((1 : ℝ) / 2) := by
                  have h1 := div_le_div₀ (by positivity) hK1_hi hLpos hL_le_eps
                  exact mul_le_mul_of_nonneg_right h1 (by positivity)
              _ = 16 * (((X : ℝ) ^ ((1 : ℝ) / 2) * (X : ℝ) ^ ((1 : ℝ) / 2)) / L) := by ring
              _ = 16 * ((X : ℝ) / L) := by rw [← Real.rpow_add hXpos]; norm_num
          have hcore : (1 / (U₁ : ℝ)) *
                Real.sqrt ((((M₂ - M₁ : ℕ) : ℝ) + 2 * (U₂ : ℝ) ^ 2) * ∑ m ∈ Finset.Icc M₁ M₂, ‖α' m‖ ^ 2) *
                Real.sqrt ((((K₂ - K₁ : ℕ) : ℝ) + 2 * (U₂ : ℝ) ^ 2) * ∑ k ∈ Finset.Icc K₁ K₂, ‖β' k‖ ^ 2) ≤
              600 * (X : ℝ) * (1 + Real.log (X : ℝ)) ^ 16 / L := by
            have hsq1 : Real.sqrt ((((M₂ - M₁ : ℕ) : ℝ) + 2 * (U₂ : ℝ) ^ 2) * ∑ m ∈ Finset.Icc M₁ M₂, ‖α' m‖ ^ 2) ≤
                (Real.sqrt (M₁ : ℝ) + 3 * (U₁ : ℝ)) * (Real.sqrt 2 * Real.sqrt (M₁ : ℝ) * (1 + Real.log (X : ℝ)) ^ 8) := by
              rw [Real.sqrt_mul (by positivity)]
              refine mul_le_mul ((Real.sqrt_le_sqrt hMdiff).trans hsqM) ?_ (Real.sqrt_nonneg _) (by positivity)
              calc Real.sqrt (∑ m ∈ Finset.Icc M₁ M₂, ‖α' m‖ ^ 2)
                  ≤ Real.sqrt (2 * (M₁ : ℝ) * (1 + Real.log (X : ℝ)) ^ 16) := Real.sqrt_le_sqrt hL2_α
                _ = Real.sqrt 2 * Real.sqrt (M₁ : ℝ) * (1 + Real.log (X : ℝ)) ^ 8 := by
                    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
                      show (16 : ℕ) = 8 * 2 by decide, pow_mul, Real.sqrt_sq (by positivity)]
            have hsq2 : Real.sqrt ((((K₂ - K₁ : ℕ) : ℝ) + 2 * (U₂ : ℝ) ^ 2) * ∑ k ∈ Finset.Icc K₁ K₂, ‖β' k‖ ^ 2) ≤
                (Real.sqrt (K₁ : ℝ) + 3 * (U₁ : ℝ)) * (Real.sqrt 2 * Real.sqrt (K₁ : ℝ) * (1 + Real.log (X : ℝ)) ^ 8) := by
              rw [Real.sqrt_mul (by positivity)]
              refine mul_le_mul ((Real.sqrt_le_sqrt hKdiff).trans hsqK) ?_ (Real.sqrt_nonneg _) (by positivity)
              calc Real.sqrt (∑ k ∈ Finset.Icc K₁ K₂, ‖β' k‖ ^ 2)
                  ≤ Real.sqrt (2 * (K₁ : ℝ) * (1 + Real.log (X : ℝ)) ^ 16) := Real.sqrt_le_sqrt hL2_β
                _ = Real.sqrt 2 * Real.sqrt (K₁ : ℝ) * (1 + Real.log (X : ℝ)) ^ 8 := by
                    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
                      show (16 : ℕ) = 8 * 2 by decide, pow_mul, Real.sqrt_sq (by positivity)]
            have hprod_alg :
                (1 / (U₁ : ℝ)) *
                  ((Real.sqrt (M₁ : ℝ) + 3 * (U₁ : ℝ)) * (Real.sqrt 2 * Real.sqrt (M₁ : ℝ) * (1 + Real.log (X : ℝ)) ^ 8)) *
                  ((Real.sqrt (K₁ : ℝ) + 3 * (U₁ : ℝ)) * (Real.sqrt 2 * Real.sqrt (K₁ : ℝ) * (1 + Real.log (X : ℝ)) ^ 8)) =
                2 * ((M₁ : ℝ) * (K₁ : ℝ) / (U₁ : ℝ) + 3 * ((M₁ : ℝ) * Real.sqrt (K₁ : ℝ)) +
                  3 * ((K₁ : ℝ) * Real.sqrt (M₁ : ℝ)) + 9 * ((U₁ : ℝ) * Real.sqrt ((M₁ : ℝ) * (K₁ : ℝ)))) *
                  (1 + Real.log (X : ℝ)) ^ 16 := by
              rw [Real.sqrt_mul (Nat.cast_nonneg M₁)]
              have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
              have hM_sq : Real.sqrt (M₁ : ℝ) ^ 2 = (M₁ : ℝ) := Real.sq_sqrt (Nat.cast_nonneg M₁)
              have hK_sq : Real.sqrt (K₁ : ℝ) ^ 2 = (K₁ : ℝ) := Real.sq_sqrt (Nat.cast_nonneg K₁)
              field_simp [hU₁_pos.ne']
              ring_nf
              rw [h2, hM_sq, hK_sq]
              ring
            calc _ ≤ (1 / (U₁ : ℝ)) *
                    ((Real.sqrt (M₁ : ℝ) + 3 * (U₁ : ℝ)) * (Real.sqrt 2 * Real.sqrt (M₁ : ℝ) * (1 + Real.log (X : ℝ)) ^ 8)) *
                    ((Real.sqrt (K₁ : ℝ) + 3 * (U₁ : ℝ)) * (Real.sqrt 2 * Real.sqrt (K₁ : ℝ) * (1 + Real.log (X : ℝ)) ^ 8)) := by
                  gcongr
              _ = 2 * ((M₁ : ℝ) * (K₁ : ℝ) / (U₁ : ℝ) + 3 * ((M₁ : ℝ) * Real.sqrt (K₁ : ℝ)) +
                    3 * ((K₁ : ℝ) * Real.sqrt (M₁ : ℝ)) + 9 * ((U₁ : ℝ) * Real.sqrt ((M₁ : ℝ) * (K₁ : ℝ)))) *
                    (1 + Real.log (X : ℝ)) ^ 16 := hprod_alg
              _ ≤ 2 * ((X : ℝ) / L + 3 * ((X : ℝ) / L) + 3 * ((X : ℝ) / L) + 9 * (16 * ((X : ℝ) / L))) *
                    (1 + Real.log (X : ℝ)) ^ 16 := by gcongr
              _ ≤ 600 * (X : ℝ) * (1 + Real.log (X : ℝ)) ^ 16 / L := by
                  have hnn : 0 ≤ (X : ℝ) * (1 + Real.log (X : ℝ)) ^ 16 / L := by positivity
                  linarith only [hnn, show 2 * ((X : ℝ) / L + 3 * ((X : ℝ) / L) + 3 * ((X : ℝ) / L) +
                    9 * (16 * ((X : ℝ) / L))) * (1 + Real.log (X : ℝ)) ^ 16 =
                    302 * ((X : ℝ) * (1 + Real.log (X : ℝ)) ^ 16 / L) by ring,
                    show 600 * (X : ℝ) * (1 + Real.log (X : ℝ)) ^ 16 / L =
                    600 * ((X : ℝ) * (1 + Real.log (X : ℝ)) ^ 16 / L) by ring]
          exact hLS.trans hcore)
      have hlog_dyad : ((Nat.log 2 (D₂ / (Q_sw + 1)) + 1 : ℕ) : ℝ) ≤ 2 * (1 + Real.log (X : ℝ)) := by
        have h1 : 1 ≤ D₂ / (Q_sw + 1) := Nat.div_pos hnonempty (by omega)
        have h2 : D₂ / (Q_sw + 1) ≤ X := (Nat.div_le_self D₂ _).trans hD₂X
        refine (natLog2_add_one_le_two_one_add_log h1).trans ?_
        have h1R : (0 : ℝ) < ((D₂ / (Q_sw + 1) : ℕ) : ℝ) := by exact_mod_cast h1
        have h2R : ((D₂ / (Q_sw + 1) : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast h2
        have h3 := Real.log_le_log h1R h2R
        linarith only [h3]
      calc ∑ q ∈ ((Finset.Icc 2 D₂).filter (fun q => Odd q)).filter (fun q => ¬ q ≤ Q_sw), innerG d' q
          ≤ ∑ q ∈ Finset.Icc (Q_sw + 1) D₂, innerG d' q :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_q fun _ _ _ =>
              mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
        _ ≤ ((Nat.log 2 (D₂ / (Q_sw + 1)) + 1 : ℕ) : ℝ) * (600 * (X : ℝ) * (1 + Real.log (X : ℝ)) ^ 16 / L) := hdyad
        _ ≤ (2 * (1 + Real.log (X : ℝ))) * (600 * (X : ℝ) * (1 + Real.log (X : ℝ)) ^ 16 / L) :=
            mul_le_mul_of_nonneg_right hlog_dyad (by positivity)
        _ = 1200 * (X : ℝ) * (1 + Real.log (X : ℝ)) ^ 17 / L := by ring
    · have hemp : ((Finset.Icc 2 D₂).filter (fun q => Odd q)).filter (fun q => ¬ q ≤ Q_sw) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro q hq
        have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2
        have h2 := (Finset.mem_filter.mp hq).2; omega
      rw [hemp, Finset.sum_empty]; positivity
  -- Step 4: Combine Zone 1 and Zone 2 and sum over `d' ∈ Icc 1 D₂`!
  have hD₂1 : 1 ≤ D₂ := hD₁.trans hD
  have hlogD_le : Real.log (D₂ : ℝ) ≤ Real.log (X : ℝ) :=
    Real.log_le_log (by exact_mod_cast hD₂1) (by exact_mod_cast hD₂X)
  have hlogD_nn : 0 ≤ Real.log (D₂ : ℝ) := Real.log_nonneg (by exact_mod_cast hD₂1)
  have hsum_tau_d' : ∑ d' ∈ Finset.Icc 1 D₂, (d'.divisors.card : ℝ) / (Nat.totient d' : ℝ) ≤
      (1 + Real.log (X : ℝ)) ^ 4 := by
    refine (sum_divisors_div_totient_le hD₂1).trans ?_
    exact pow_le_pow_left₀ (by linarith) (by linarith) 4
  have hsum_inv_d' : ∑ d' ∈ Finset.Icc 1 D₂, (1 : ℝ) / (Nat.totient d' : ℝ) ≤ (1 + Real.log (X : ℝ)) ^ 2 := by
    refine (sum_inv_totient_le hD₂1).trans ?_
    exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hcomb :
      ∑ d' ∈ Finset.Icc 1 D₂, (1 / (Nat.totient d' : ℝ)) *
        ∑ q ∈ (Finset.Icc 2 D₂).filter (fun q => Odd q), innerG d' q ≤
      (r.divisors.card : ℝ) * ((6 * C_q ^ 2 + 1200) * (X : ℝ) * (1 + Real.log (X : ℝ)) ^ 19 / L) := by
    have hsplit_q : ∀ d' ∈ Finset.Icc 1 D₂,
        ∑ q ∈ (Finset.Icc 2 D₂).filter (fun q => Odd q), innerG d' q ≤
          (r.divisors.card : ℝ) * (d'.divisors.card : ℝ) *
            (6 * C_q ^ 2 * (X : ℝ) * (1 + Real.log (X : ℝ)) ^ 8 / L) +
          1200 * (X : ℝ) * (1 + Real.log (X : ℝ)) ^ 17 / L := by
      intro d' hd'
      rw [← Finset.sum_filter_add_sum_filter_not ((Finset.Icc 2 D₂).filter (fun q => Odd q)) (fun q => q ≤ Q_sw)]
      exact add_le_add (hZone1 d' hd') (hZone2 d' hd')
    calc ∑ d' ∈ Finset.Icc 1 D₂, (1 / (Nat.totient d' : ℝ)) *
            ∑ q ∈ (Finset.Icc 2 D₂).filter (fun q => Odd q), innerG d' q
        ≤ ∑ d' ∈ Finset.Icc 1 D₂,
            ((d'.divisors.card : ℝ) / (Nat.totient d' : ℝ) *
              ((r.divisors.card : ℝ) * (6 * C_q ^ 2 * (X : ℝ) * (1 + Real.log (X : ℝ)) ^ 8 / L)) +
             (1 / (Nat.totient d' : ℝ)) * (1200 * (X : ℝ) * (1 + Real.log (X : ℝ)) ^ 17 / L)) := by
          refine Finset.sum_le_sum fun d' hd' => ?_
          have h1 := mul_le_mul_of_nonneg_left (hsplit_q d' hd') (by positivity : (0 : ℝ) ≤ 1 / (Nat.totient d' : ℝ))
          linarith only [h1, show (1 / (Nat.totient d' : ℝ)) *
            ((r.divisors.card : ℝ) * (d'.divisors.card : ℝ) *
              (6 * C_q ^ 2 * (X : ℝ) * (1 + Real.log (X : ℝ)) ^ 8 / L) +
              1200 * (X : ℝ) * (1 + Real.log (X : ℝ)) ^ 17 / L) =
            (d'.divisors.card : ℝ) / (Nat.totient d' : ℝ) *
              ((r.divisors.card : ℝ) * (6 * C_q ^ 2 * (X : ℝ) * (1 + Real.log (X : ℝ)) ^ 8 / L)) +
            (1 / (Nat.totient d' : ℝ)) * (1200 * (X : ℝ) * (1 + Real.log (X : ℝ)) ^ 17 / L) by ring]
      _ = (∑ d' ∈ Finset.Icc 1 D₂, (d'.divisors.card : ℝ) / (Nat.totient d' : ℝ)) *
            ((r.divisors.card : ℝ) * (6 * C_q ^ 2 * (X : ℝ) * (1 + Real.log (X : ℝ)) ^ 8 / L)) +
          (∑ d' ∈ Finset.Icc 1 D₂, (1 : ℝ) / (Nat.totient d' : ℝ)) *
            (1200 * (X : ℝ) * (1 + Real.log (X : ℝ)) ^ 17 / L) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
      _ ≤ (1 + Real.log (X : ℝ)) ^ 4 *
            ((r.divisors.card : ℝ) * (6 * C_q ^ 2 * (X : ℝ) * (1 + Real.log (X : ℝ)) ^ 8 / L)) +
          (1 + Real.log (X : ℝ)) ^ 2 * (1200 * (X : ℝ) * (1 + Real.log (X : ℝ)) ^ 17 / L) := by
          exact add_le_add (mul_le_mul_of_nonneg_right hsum_tau_d' (by positivity))
            (mul_le_mul_of_nonneg_right hsum_inv_d' (by positivity))
      _ ≤ (r.divisors.card : ℝ) * ((6 * C_q ^ 2 + 1200) * (X : ℝ) * (1 + Real.log (X : ℝ)) ^ 19 / L) := by
          have hp12 : (1 + Real.log (X : ℝ)) ^ 12 ≤ (1 + Real.log (X : ℝ)) ^ 19 := pow_le_pow_right₀ h1logX (by decide)
          have hA : (1 + Real.log (X : ℝ)) ^ 4 *
              ((r.divisors.card : ℝ) * (6 * C_q ^ 2 * (X : ℝ) * (1 + Real.log (X : ℝ)) ^ 8 / L)) ≤
              (r.divisors.card : ℝ) * (6 * C_q ^ 2 * (X : ℝ) * (1 + Real.log (X : ℝ)) ^ 19 / L) := by
            have heq : (1 + Real.log (X : ℝ)) ^ 4 *
                ((r.divisors.card : ℝ) * (6 * C_q ^ 2 * (X : ℝ) * (1 + Real.log (X : ℝ)) ^ 8 / L)) =
                (r.divisors.card : ℝ) * (6 * C_q ^ 2 * (X : ℝ) * (1 + Real.log (X : ℝ)) ^ 12 / L) := by ring
            rw [heq]; gcongr
          have hB : (1 + Real.log (X : ℝ)) ^ 2 * (1200 * (X : ℝ) * (1 + Real.log (X : ℝ)) ^ 17 / L) ≤
              (r.divisors.card : ℝ) * (1200 * (X : ℝ) * (1 + Real.log (X : ℝ)) ^ 19 / L) := by
            have heq : (1 + Real.log (X : ℝ)) ^ 2 * (1200 * (X : ℝ) * (1 + Real.log (X : ℝ)) ^ 17 / L) =
                1 * (1200 * (X : ℝ) * (1 + Real.log (X : ℝ)) ^ 19 / L) := by ring
            rw [heq]; exact mul_le_mul_of_nonneg_right htaur1 (by positivity)
          linarith only [hA, hB, show (r.divisors.card : ℝ) * (6 * C_q ^ 2 * (X : ℝ) * (1 + Real.log (X : ℝ)) ^ 19 / L) +
            (r.divisors.card : ℝ) * (1200 * (X : ℝ) * (1 + Real.log (X : ℝ)) ^ 19 / L) =
            (r.divisors.card : ℝ) * ((6 * C_q ^ 2 + 1200) * (X : ℝ) * (1 + Real.log (X : ℝ)) ^ 19 / L) by ring]
  calc ‖∑ d ∈ Dset, (γd d : ℂ) * delta2TermZ a d r M₁ M₂ K₁ K₂ α β‖
      ≤ (1 / (Nat.totient r : ℝ)) *
          ((r.divisors.card : ℝ) * ((6 * C_q ^ 2 + 1200) * (X : ℝ) * (1 + Real.log (X : ℝ)) ^ 19 / L)) :=
        hswap.trans (mul_le_mul_of_nonneg_left hcomb (by positivity))
    _ = ((r.divisors.card : ℝ) / (Nat.totient r : ℝ)) *
          ((6 * C_q ^ 2 + 1200) * (X : ℝ) * (1 + Real.log (X : ℝ)) ^ 19 / L) := by ring

/-- Complete unconditional clearance of `Δ_2` over a separated 2-fold box `(D, R)` (ZERO `X^η` loss!):
for ANY `A_box ≥ 1` and `B_L ≥ A_box + 25`,
`‖∑_{d, r} γd d γr r * delta2TermZ a d r M₁ M₂ K₁ K₂ α β‖ ≤ (1 / 4) * X / (log X)^A_box`. -/
theorem delta2_box_bound_bfi (a : ℤ) (ε A_box B_L : ℝ)
    (hε : 0 < ε) (hε_le : ε ≤ 1 / 100) (hA : 1 ≤ A_box) (hBL : A_box + 25 ≤ B_L) :
    ∃ X₀ : ℝ, Real.exp 2000 ≤ X₀ ∧
      ∀ (X M₁ M₂ K₁ K₂ D₁ D₂ R₁ R₂ : ℕ),
        X₀ ≤ (X : ℝ) →
        1 ≤ M₁ → M₁ ≤ M₂ → M₂ ≤ 2 * M₁ →
        1 ≤ K₁ → K₁ ≤ K₂ → K₂ ≤ 2 * K₁ →
        (X : ℝ) ^ ((1 : ℝ) / 3 - ε / 40) ≤ (K₁ : ℝ) →
        (K₂ : ℝ) ≤ 16 * (X : ℝ) ^ ((1 : ℝ) / 2) →
        (X : ℝ) ^ (1 - ε / 40) ≤ ((M₁ * K₁ : ℕ) : ℝ) →
        M₂ * K₂ ≤ X →
        1 ≤ D₁ → D₁ ≤ D₂ → D₂ ≤ 2 * D₁ →
        1 ≤ R₁ → R₁ ≤ R₂ → R₂ ≤ 2 * R₁ →
        (D₂ : ℝ) ≤ (K₁ : ℝ) / (X : ℝ) ^ (ε / 10) →
        ((D₂ * R₂ : ℕ) : ℝ) ≤ 2 * (X : ℝ) ^ ((4 : ℝ) / 7 - ε) →
        ∀ (α β : ℕ → ℂ) (γd γr : ℕ → ℝ),
          (∀ m ∈ Finset.Icc M₁ M₂, ‖α m‖ ≤ (m.divisors.card : ℝ) ^ 2) →
          (∀ k ∈ Finset.Icc K₁ K₂, ‖β k‖ ≤ (k.divisors.card : ℝ) ^ 2) →
          HasLogSW K₁ ((Real.log (X : ℝ)) ^ B_L) β →
          (∀ d, |γd d| ≤ 1) → (∀ r, |γr r| ≤ 1) →
          ‖∑ d ∈ (Finset.Icc D₁ D₂).filter (fun d => Odd d ∧ Nat.Coprime d a.natAbs),
            ∑ r ∈ (Finset.Icc R₁ R₂).filter (fun r => Odd r ∧ Nat.Coprime r a.natAbs),
              (γd d * γr r : ℂ) * delta2TermZ a d r M₁ M₂ K₁ K₂ α β‖ ≤
            (1 / 4 : ℝ) * ((X : ℝ) / (Real.log (X : ℝ)) ^ A_box) := by
  obtain ⟨C_q, hCq1, hTauQ⟩ := exists_const_tau_le_rpow_quarter
  let K_c : ℝ := 4 * (6 * C_q ^ 2 + 1200) * (2 : ℝ) ^ (23 : ℕ)
  have hKc_pos : 0 < K_c := by dsimp only [K_c]; positivity
  have hBL_pos : 0 < B_L := by linarith
  have hev : ∀ᶠ x : ℝ in atTop,
      Real.exp (max 2000 K_c) ≤ x ∧ (Real.log x) ^ B_L ≤ x ^ (ε / 20) ∧ 2 * x ^ ((4 : ℝ) / 7 - ε) ≤ x := by
    have h1 : ∀ᶠ x : ℝ in atTop, (Real.log x) ^ B_L ≤ x ^ (ε / 20) := by
      have ho := (isLittleO_log_rpow_rpow_atTop B_L (show (0 : ℝ) < ε / 20 by positivity)).bound zero_lt_one
      filter_upwards [ho, eventually_ge_atTop (Real.exp 2)] with x hx hxe
      have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 2) hxe
      have hlog : 0 ≤ Real.log x := Real.log_nonneg (by linarith [Real.add_one_lt_exp (show (2 : ℝ) ≠ 0 by norm_num)])
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog B_L),
        Real.norm_of_nonneg (Real.rpow_nonneg hxpos.le (ε / 20)), one_mul] at hx
      exact hx
    have h2 : ∀ᶠ x : ℝ in atTop, 2 * x ^ ((4 : ℝ) / 7 - ε) ≤ x := by
      filter_upwards [eventually_ge_atTop (Real.exp 20)] with x hx
      have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 20) hx
      have hx1 : 1 ≤ x := by linarith [Real.add_one_le_exp (20 : ℝ)]
      have h2x : 2 ≤ x ^ ((3 : ℝ) / 7) := by
        have h16 : (16 : ℝ) ≤ x := by linarith [Real.add_one_le_exp (20 : ℝ)]
        have h2' : (2 : ℝ) ≤ (16 : ℝ) ^ ((3 : ℝ) / 7) := by
          have : (2 : ℝ) ^ (7 : ℕ) ≤ ((16 : ℝ) ^ ((3 : ℝ) / 7)) ^ (7 : ℕ) := by
            rw [← Real.rpow_natCast ((16 : ℝ) ^ ((3 : ℝ) / 7)) 7, ← Real.rpow_mul (by norm_num)]; norm_num
          exact le_of_pow_le_pow_left₀ (by decide) (by positivity) this
        exact h2'.trans (Real.rpow_le_rpow (by norm_num) h16 (by norm_num))
      calc 2 * x ^ ((4 : ℝ) / 7 - ε) ≤ x ^ ((3 : ℝ) / 7) * x ^ ((4 : ℝ) / 7 - ε) := by gcongr
        _ = x ^ ((3 : ℝ) / 7 + ((4 : ℝ) / 7 - ε)) := (Real.rpow_add hxpos _ _).symm
        _ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε])
        _ = x := Real.rpow_one x
    filter_upwards [eventually_ge_atTop (Real.exp (max 2000 K_c)), h1, h2] with x h0 h1 h2
    exact ⟨h0, h1, h2⟩
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hev
  refine ⟨max X₀ (Real.exp 2000), le_max_right _ _, ?_⟩
  intro X M₁ M₂ K₁ K₂ D₁ D₂ R₁ R₂ hX hM₁ hM hM₂ hK₁ hK hK₂ hK_lo hK_hi hMK_lo hMK_hi
    hD₁ hD hD₂ hR₁ hR hR₂ hD_hi hDR_hi α β γd γr hα_tau hβ_tau hβ_sw hγd hγr
  obtain ⟨hX_expKc, hL_small, h2X47⟩ := hX₀ (X : ℝ) ((le_max_left _ _).trans hX)
  have hX_exp : Real.exp 2000 ≤ (X : ℝ) := (Real.exp_le_exp.mpr (le_max_left _ _)).trans hX_expKc
  have hlogX_ge : max 2000 K_c ≤ Real.log (X : ℝ) := by
    rw [← Real.log_exp (max 2000 K_c)]; exact Real.log_le_log (Real.exp_pos _) hX_expKc
  have hlogX_2000 : 2000 ≤ Real.log (X : ℝ) := (le_max_left _ _).trans hlogX_ge
  have hlogX_Kc : K_c ≤ Real.log (X : ℝ) := (le_max_right _ _).trans hlogX_ge
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith only [hlogX_2000]
  have hL1 : 1 ≤ (Real.log (X : ℝ)) ^ B_L := Real.one_le_rpow (by linarith only [hlogX_2000]) hBL_pos.le
  have hR₂X : R₂ ≤ X := by
    have h1 : (R₂ : ℝ) ≤ ((D₂ * R₂ : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left R₂ (by omega : 0 < D₂)
    exact_mod_cast (h1.trans (hDR_hi.trans h2X47))
  have hR₂1 : 1 ≤ R₂ := hR₁.trans hR
  -- Swap `d` and `r`, apply `delta2_single_r_bound_bfi` for each `r`, and sum `τ(r) / φ(r) ≤ (1 + log X)^4`!
  rw [Finset.sum_comm]
  have hsum_r :
      ‖∑ r ∈ (Finset.Icc R₁ R₂).filter (fun r => Odd r ∧ Nat.Coprime r a.natAbs),
        ∑ d ∈ (Finset.Icc D₁ D₂).filter (fun d => Odd d ∧ Nat.Coprime d a.natAbs),
          (γd d * γr r : ℂ) * delta2TermZ a d r M₁ M₂ K₁ K₂ α β‖ ≤
      (∑ r ∈ Finset.Icc 1 R₂, (r.divisors.card : ℝ) / (Nat.totient r : ℝ)) *
        ((6 * C_q ^ 2 + 1200) * (X : ℝ) * (1 + Real.log (X : ℝ)) ^ 19 / (Real.log (X : ℝ)) ^ B_L) := by
    have hsub_r : (Finset.Icc R₁ R₂).filter (fun r => Odd r ∧ Nat.Coprime r a.natAbs) ⊆ Finset.Icc 1 R₂ :=
      fun r hr => Finset.mem_Icc.mpr ⟨hR₁.trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1,
        (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).2⟩
    calc _ ≤ ∑ r ∈ (Finset.Icc R₁ R₂).filter (fun r => Odd r ∧ Nat.Coprime r a.natAbs),
              ‖∑ d ∈ (Finset.Icc D₁ D₂).filter (fun d => Odd d ∧ Nat.Coprime d a.natAbs),
                (γd d * γr r : ℂ) * delta2TermZ a d r M₁ M₂ K₁ K₂ α β‖ := norm_sum_le _ _
      _ ≤ ∑ r ∈ (Finset.Icc R₁ R₂).filter (fun r => Odd r ∧ Nat.Coprime r a.natAbs),
            ((r.divisors.card : ℝ) / (Nat.totient r : ℝ)) *
              ((6 * C_q ^ 2 + 1200) * (X : ℝ) * (1 + Real.log (X : ℝ)) ^ 19 / (Real.log (X : ℝ)) ^ B_L) := by
          refine Finset.sum_le_sum fun r hr => ?_
          have hr1 : 1 ≤ r := hR₁.trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
          have hpull : ∑ d ∈ (Finset.Icc D₁ D₂).filter (fun d => Odd d ∧ Nat.Coprime d a.natAbs),
                (γd d * γr r : ℂ) * delta2TermZ a d r M₁ M₂ K₁ K₂ α β =
              (γr r : ℂ) * ∑ d ∈ (Finset.Icc D₁ D₂).filter (fun d => Odd d ∧ Nat.Coprime d a.natAbs),
                (γd d : ℂ) * delta2TermZ a d r M₁ M₂ K₁ K₂ α β := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by push_cast; ring
          rw [hpull, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact (mul_le_of_le_one_left (norm_nonneg _) (hγr r)).trans
            (delta2_single_r_bound_bfi hε hε_le hX_exp hL1 hL_small hCq1 hTauQ hM₁ hM hM₂ hK₁ hK hK₂
              hK_lo hK_hi hMK_lo hMK_hi hD₁ hD hD₂ hD_hi hr1 hα_tau hβ_tau hβ_sw hγd)
      _ ≤ ∑ r ∈ Finset.Icc 1 R₂,
            ((r.divisors.card : ℝ) / (Nat.totient r : ℝ)) *
              ((6 * C_q ^ 2 + 1200) * (X : ℝ) * (1 + Real.log (X : ℝ)) ^ 19 / (Real.log (X : ℝ)) ^ B_L) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_r fun _ _ _ => by positivity
      _ = _ := (Finset.sum_mul _ _ _).symm
  have hsum_tau_r : ∑ r ∈ Finset.Icc 1 R₂, (r.divisors.card : ℝ) / (Nat.totient r : ℝ) ≤
      (1 + Real.log (X : ℝ)) ^ 4 := by
    have hlogR : Real.log (R₂ : ℝ) ≤ Real.log (X : ℝ) :=
      Real.log_le_log (by exact_mod_cast hR₂1) (by exact_mod_cast hR₂X)
    have hlogR_nn : 0 ≤ Real.log (R₂ : ℝ) := Real.log_nonneg (by exact_mod_cast hR₂1)
    exact (sum_divisors_div_totient_le hR₂1).trans (pow_le_pow_left₀ (by linarith) (by linarith) 4)
  have h1l23 : (1 + Real.log (X : ℝ)) ^ 23 ≤ (2 : ℝ) ^ (23 : ℕ) * (Real.log (X : ℝ)) ^ (23 : ℕ) := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith only [hlogX_2000]) (by linarith only [hlogX_2000]) 23
  have hpow_dom : K_c * (Real.log (X : ℝ)) ^ (23 : ℕ) * (Real.log (X : ℝ)) ^ A_box ≤ (Real.log (X : ℝ)) ^ B_L := by
    calc K_c * (Real.log (X : ℝ)) ^ (23 : ℕ) * (Real.log (X : ℝ)) ^ A_box
        ≤ Real.log (X : ℝ) * (Real.log (X : ℝ)) ^ (23 : ℕ) * (Real.log (X : ℝ)) ^ A_box := by gcongr
      _ = (Real.log (X : ℝ)) ^ (A_box + 24) := by
          rw [show A_box + 24 = 1 + ((23 : ℕ) : ℝ) + A_box by push_cast; ring,
            Real.rpow_add hlogX_pos, Real.rpow_add hlogX_pos, Real.rpow_one, Real.rpow_natCast]
      _ ≤ (Real.log (X : ℝ)) ^ B_L :=
          Real.rpow_le_rpow_of_exponent_le (by linarith only [hlogX_2000]) (by linarith only [hBL])
  refine hsum_r.trans ?_
  calc _ ≤ (1 + Real.log (X : ℝ)) ^ 4 *
            ((6 * C_q ^ 2 + 1200) * (X : ℝ) * (1 + Real.log (X : ℝ)) ^ 19 / (Real.log (X : ℝ)) ^ B_L) :=
          mul_le_mul_of_nonneg_right hsum_tau_r (by positivity)
    _ = (6 * C_q ^ 2 + 1200) * (1 + Real.log (X : ℝ)) ^ 23 * (X : ℝ) / (Real.log (X : ℝ)) ^ B_L := by ring
    _ ≤ (6 * C_q ^ 2 + 1200) * ((2 : ℝ) ^ (23 : ℕ) * (Real.log (X : ℝ)) ^ (23 : ℕ)) * (X : ℝ) /
          (Real.log (X : ℝ)) ^ B_L := by gcongr
    _ = (1 / 4 : ℝ) * (K_c * (Real.log (X : ℝ)) ^ (23 : ℕ) * (X : ℝ) / (Real.log (X : ℝ)) ^ B_L) := by
          dsimp only [K_c]; ring
    _ ≤ (1 / 4 : ℝ) * ((X : ℝ) / (Real.log (X : ℝ)) ^ A_box) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hlogX_pos B_L) (Real.rpow_pos_of_pos hlogX_pos A_box)]
          have h1 := mul_le_mul_of_nonneg_right hpow_dom (Nat.cast_nonneg X)
          linarith only [h1, show K_c * (Real.log (X : ℝ)) ^ (23 : ℕ) * (X : ℝ) * (Real.log (X : ℝ)) ^ A_box =
            K_c * (Real.log (X : ℝ)) ^ (23 : ℕ) * (Real.log (X : ℝ)) ^ A_box * (X : ℝ) by ring,
            show (X : ℝ) * (Real.log (X : ℝ)) ^ B_L = (Real.log (X : ℝ)) ^ B_L * (X : ℝ) by ring]

end
end Bfi47
