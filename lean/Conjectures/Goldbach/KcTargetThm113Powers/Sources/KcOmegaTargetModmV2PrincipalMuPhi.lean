import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Conjectures.Goldbach.MoebiusShiftedPrimesLargeShift

-- Adapted from lean/Conjectures/Goldbach/KcOmegaTargetModmV2/PrincipalMuPhi.lean
-- in the Goldbach Proofs project, Apache-2.0, revision ab23f51302aa74b43b4d5486768e6b49b2c6d06f.
-- The module paths have been adjusted for this proof package.

/-!
# Principal-Character Möbius–Totient Sums (`PrincipalMuPhi`)

Using `GoldbachQuasiRh.q9r`, `GoldbachQuasiRh.qkl`, `GoldbachQuasiRh.qiz`, and
`DirichletCharacter.LFunctionTrivChar₁`, proves the exact principal-character estimates
needed for the Type I reduction in `KcOmegaTargetModmV2`:

1. `abs_sum_moebius_div_le`: `|∑_{b ≤ X, b ⊥ H} μ(b) / b| ≤ C * H^(1/100) * X^(-1/5)`
2. `abs_sum_neg_moebius_log_div_sub_le`:
   `|(-∑_{b ≤ X, b ⊥ H} μ(b) log b / b) - H / φ(H)| ≤ C * H^(1/100) * X^(-1/5) * (1 + log X)`
3. `abs_sum_moebius_div_totient_le`:
   `|∑_{k ≤ X, k ⊥ K} μ(k) / φ(k)| ≤ C * K^(1/100) * X^(-1/12)`
4. `abs_sum_neg_moebius_log_div_totient_sub_le` (for even `K ≥ 2`):
   `|(-∑_{k ≤ X, k ⊥ K} μ(k) log k / φ(k)) - S0 K| ≤ C * K^(1/100) * X^(-1/12) * (1 + log X)`
5. `z_rough_moebius_totient_bounds`: `z_r`-rough versions over `d ≤ W, d ⊥ M` (for even `M`)
   with exact cancellation against `∏_{p ∈ P1(z_r, M)} (1 - 1 / (p - 1))`.
-/

namespace KcOmegaTargetModmV2.PrincipalMuPhi

open Real Filter Finset Topology ArithmeticFunction
open scoped BigOperators Classical ArithmeticFunction.Moebius

noncomputable section

/-! ### 1. Twin-prime constant `C₂`, singular series `S0`, and elementary totient bounds -/

/-- Twin-prime constant `C₂ = ∏_{p > 2 prime} (1 - 1 / (p - 1)^2)`. -/
def C2 : ℝ :=
  ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1

/-- Singular series factor `S0(K) = 2 * C₂ * ∏_{p | K, p > 2} (p - 1) / (p - 2)`. -/
def S0 (K : ℕ) : ℝ :=
  2 * C2 * ∏ p ∈ K.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)

/-- For every squarefree `a ≥ 1`, `a = ∏ p ∈ a.primeFactors, p` and `φ(a) = ∏ p ∈ a.primeFactors, (p - 1)`. -/
lemma squarefree_eq_prod_primeFactors {a : ℕ} (ha : Squarefree a) :
    a = ∏ p ∈ a.primeFactors, p := by
  induction n : a.primeFactors.card generalizing a with
  | zero =>
    have ha0 : a ≠ 0 := ha.ne_zero
    have ha1 : a = 1 := by
      by_contra hne
      obtain ⟨p, hpr, hdvd⟩ := Nat.exists_prime_and_dvd hne
      have hmem : p ∈ a.primeFactors := Nat.mem_primeFactors.mpr ⟨hpr, hdvd, ha0⟩
      have hpos := Finset.card_pos.mpr ⟨p, hmem⟩
      omega
    subst ha1; simp
  | succ m ih =>
    have hne : a.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨p, hp⟩ := hne
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
    obtain ⟨b, rfl⟩ := Nat.dvd_of_mem_primeFactors hp
    have hb_sq : Squarefree b := ha.of_mul_right
    have hnot : ¬ p ∣ b := fun h => hpr.ne_one (Nat.isUnit_iff.mp (ha p (mul_dvd_mul_left p h)))
    have hpf : (p * b).primeFactors = insert p b.primeFactors := by
      rw [Nat.primeFactors_mul hpr.ne_zero hb_sq.ne_zero, hpr.primeFactors]; simp
    have hp_not : p ∉ b.primeFactors := fun h => hnot (Nat.dvd_of_mem_primeFactors h)
    have hcard : b.primeFactors.card = m := by
      rw [hpf, Finset.card_insert_of_notMem hp_not] at n; omega
    rw [hpf, Finset.prod_insert hp_not, ← ih hb_sq hcard]

lemma totient_eq_prod_primeFactors_sub_one {a : ℕ} (ha : Squarefree a) :
    Nat.totient a = ∏ p ∈ a.primeFactors, (p - 1) := by
  induction n : a.primeFactors.card generalizing a with
  | zero =>
    have ha0 : a ≠ 0 := ha.ne_zero
    have ha1 : a = 1 := by
      have hprod := squarefree_eq_prod_primeFactors ha
      have hemp : a.primeFactors = ∅ := Finset.card_eq_zero.mp n
      rw [hemp, Finset.prod_empty] at hprod
      exact hprod
    subst ha1; simp
  | succ m ih =>
    have hne : a.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨p, hp⟩ := hne
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
    obtain ⟨b, rfl⟩ := Nat.dvd_of_mem_primeFactors hp
    have hb_sq : Squarefree b := ha.of_mul_right
    have hnot : ¬ p ∣ b := fun h => hpr.ne_one (Nat.isUnit_iff.mp (ha p (mul_dvd_mul_left p h)))
    have hcop : p.Coprime b := hpr.coprime_iff_not_dvd.mpr hnot
    have hpf : (p * b).primeFactors = insert p b.primeFactors := by
      rw [Nat.primeFactors_mul hpr.ne_zero hb_sq.ne_zero, hpr.primeFactors]; simp
    have hp_not : p ∉ b.primeFactors := fun h => hnot (Nat.dvd_of_mem_primeFactors h)
    have hcard : b.primeFactors.card = m := by
      rw [hpf, Finset.card_insert_of_notMem hp_not] at n; omega
    rw [Nat.totient_mul hcop, Nat.totient_prime hpr, ih hb_sq hcard, hpf,
      Finset.prod_insert hp_not]

lemma rpow_three_quarters_le_four_totient {a : ℕ} (ha : Squarefree a) :
    (a : ℝ) ^ (3 / 4 : ℝ) ≤ 4 * (Nat.totient a : ℝ) := by
  have ha_eq := squarefree_eq_prod_primeFactors ha
  have hphi_eq := totient_eq_prod_primeFactors_sub_one ha
  have hprime_bd : ∀ p : ℕ, p.Prime →
      (p : ℝ) ^ (3 / 4 : ℝ) ≤ (if p ≤ 3 then (2 : ℝ) else 1) * ((p - 1 : ℕ) : ℝ) := by
    intro p hpr
    have hp2 : 2 ≤ p := hpr.two_le
    have hsub : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
    rw [hsub]
    split_ifs with hle3
    · have hp_cases : p = 2 ∨ p = 3 := by omega
      rcases hp_cases with rfl | rfl
      · have h1 : (2 : ℝ) ^ (3 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        rw [Real.rpow_one] at h1; linarith
      · have h1 : (3 : ℝ) ^ (3 / 4 : ℝ) ≤ (3 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        rw [Real.rpow_one] at h1; linarith
    · rw [one_mul]
      have hp5 : 5 ≤ p := by
        by_contra hlt
        have : p = 4 := by omega
        subst this; exact (by decide : ¬ Nat.Prime 4) hpr
      have hpR : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
      have h4 : (p : ℝ) ^ (3 : ℕ) ≤ ((p : ℝ) - 1) ^ (4 : ℕ) := by
        have hdiff : ((p : ℝ) - 1) ^ 4 - (p : ℝ) ^ 3 =
            (p : ℝ) ^ 3 * ((p : ℝ) - 5) + 6 * (p : ℝ) ^ 2 - 4 * (p : ℝ) + 1 := by ring
        nlinarith [pow_nonneg (show (0 : ℝ) ≤ (p : ℝ) by linarith) 3, sq_nonneg (p : ℝ)]
      have h1 := Real.rpow_le_rpow (by positivity) h4 (show (0 : ℝ) ≤ 1 / 4 by norm_num)
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        ← Real.rpow_mul (by linarith)] at h1
      norm_num at h1
      exact h1
  have hprod_rpow : (a : ℝ) ^ (3 / 4 : ℝ) = ∏ p ∈ a.primeFactors, (p : ℝ) ^ (3 / 4 : ℝ) := by
    conv_lhs => rw [ha_eq]
    rw [Nat.cast_prod]
    induction a.primeFactors using Finset.induction_on with
    | empty => simp
    | @insert q s hq ih =>
      rw [Finset.prod_insert hq, Finset.prod_insert hq,
        Real.mul_rpow (Nat.cast_nonneg q) (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _), ih]
  have hprod_le : ∏ p ∈ a.primeFactors, (p : ℝ) ^ (3 / 4 : ℝ) ≤
      (∏ p ∈ a.primeFactors, if p ≤ 3 then (2 : ℝ) else 1) *
        ∏ p ∈ a.primeFactors, ((p - 1 : ℕ) : ℝ) := by
    rw [← Finset.prod_mul_distrib]
    have hstep : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
        ∏ p ∈ S, (p : ℝ) ^ (3 / 4 : ℝ) ≤
          ∏ p ∈ S, (if p ≤ 3 then (2 : ℝ) else 1) * ((p - 1 : ℕ) : ℝ) := by
      intro S hS
      induction S using Finset.induction_on with
      | empty => simp
      | @insert q s hq ih =>
        rw [Finset.prod_insert hq, Finset.prod_insert hq]
        have h1 := hprime_bd q (hS q (Finset.mem_insert_self q s))
        have h2 := ih (fun p hp => hS p (Finset.mem_insert_of_mem hp))
        have hnn1 : 0 ≤ (q : ℝ) ^ (3 / 4 : ℝ) := by positivity
        have hnn2 : 0 ≤ ∏ p ∈ s, (p : ℝ) ^ (3 / 4 : ℝ) := Finset.prod_nonneg fun _ _ => by positivity
        exact mul_le_mul h1 h2 hnn2 (le_trans hnn1 h1)
    exact hstep a.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)
  have hfac_le4 : (∏ p ∈ a.primeFactors, if p ≤ 3 then (2 : ℝ) else 1) ≤ 4 := by
    have hfilt : (∏ p ∈ a.primeFactors, if p ≤ 3 then (2 : ℝ) else 1) =
        ∏ _p ∈ a.primeFactors.filter (fun p => p ≤ 3), (2 : ℝ) := by
      rw [Finset.prod_filter]
    rw [hfilt, Finset.prod_const]
    have hsub : a.primeFactors.filter (fun p => p ≤ 3) ⊆ ({2, 3} : Finset ℕ) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpf, hle⟩
      have h2 := (Nat.prime_of_mem_primeFactors hpf).two_le
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    have hcard : (a.primeFactors.filter (fun p => p ≤ 3)).card ≤ 2 := by
      calc (a.primeFactors.filter (fun p => p ≤ 3)).card ≤ ({2, 3} : Finset ℕ).card :=
            Finset.card_le_card hsub
        _ ≤ 2 := by decide
    calc (2 : ℝ) ^ (a.primeFactors.filter (fun p => p ≤ 3)).card ≤ (2 : ℝ) ^ 2 :=
          pow_le_pow_right₀ (by norm_num) hcard
      _ = 4 := by norm_num
  have hphi_cast : ∏ p ∈ a.primeFactors, ((p - 1 : ℕ) : ℝ) = (Nat.totient a : ℝ) := by
    rw [hphi_eq, Nat.cast_prod]
  rw [hphi_cast] at hprod_le
  rw [hprod_rpow]
  calc ∏ p ∈ a.primeFactors, (p : ℝ) ^ (3 / 4 : ℝ)
      ≤ (∏ p ∈ a.primeFactors, if p ≤ 3 then (2 : ℝ) else 1) * (Nat.totient a : ℝ) := hprod_le
    _ ≤ 4 * (Nat.totient a : ℝ) := mul_le_mul_of_nonneg_right hfac_le4 (Nat.cast_nonneg _)

lemma abs_moebius_div_totient_sq_le (a : ℕ) :
    |(μ a : ℝ)| / (Nat.totient a : ℝ) ^ 2 ≤ 16 * (a : ℝ) ^ (-(3 / 2 : ℝ)) := by
  by_cases ha : Squarefree a
  · have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ha.ne_zero)
    have hphi_pos : (0 : ℝ) < (Nat.totient a : ℝ) :=
      Nat.cast_pos.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero ha.ne_zero))
    have h1 := rpow_three_quarters_le_four_totient ha
    have hsq : (a : ℝ) ^ (3 / 2 : ℝ) ≤ 16 * (Nat.totient a : ℝ) ^ 2 := by
      have h2 := pow_le_pow_left₀ (by positivity) h1 2
      rw [← Real.rpow_natCast, ← Real.rpow_mul ha_pos.le, mul_pow] at h2
      norm_num at h2
      exact h2
    have hmu : |(μ a : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := a)
    calc |(μ a : ℝ)| / (Nat.totient a : ℝ) ^ 2
        ≤ 1 / (Nat.totient a : ℝ) ^ 2 := div_le_div_of_nonneg_right hmu (sq_nonneg _)
      _ ≤ 16 / (a : ℝ) ^ (3 / 2 : ℝ) := by
          rw [div_le_div_iff₀ (sq_pos_of_pos hphi_pos) (Real.rpow_pos_of_pos ha_pos _)]
          linarith
      _ = 16 * (a : ℝ) ^ (-(3 / 2 : ℝ)) := by
          rw [Real.rpow_neg ha_pos.le, div_eq_mul_inv]
  · have hmu0 : μ a = 0 := ArithmeticFunction.moebius_eq_zero_of_not_squarefree ha
    simp only [hmu0, Int.cast_zero, abs_zero, zero_div]
    positivity

lemma abs_moebius_div_mul_totient_le (a : ℕ) :
    |(μ a : ℝ)| / ((a : ℝ) * (Nat.totient a : ℝ)) ≤ 4 * (a : ℝ) ^ (-(7 / 4 : ℝ)) := by
  by_cases ha : Squarefree a
  · have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ha.ne_zero)
    have hphi_pos : (0 : ℝ) < (Nat.totient a : ℝ) :=
      Nat.cast_pos.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero ha.ne_zero))
    have h1 := rpow_three_quarters_le_four_totient ha
    have hmul : (a : ℝ) ^ (7 / 4 : ℝ) ≤ 4 * ((a : ℝ) * (Nat.totient a : ℝ)) := by
      have h74 : (a : ℝ) ^ (7 / 4 : ℝ) = (a : ℝ) * (a : ℝ) ^ (3 / 4 : ℝ) := by
        conv_rhs => arg 1; rw [← Real.rpow_one (a : ℝ)]
        rw [← Real.rpow_add ha_pos]; norm_num
      rw [h74]
      nlinarith
    have hmu : |(μ a : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := a)
    calc |(μ a : ℝ)| / ((a : ℝ) * (Nat.totient a : ℝ))
        ≤ 1 / ((a : ℝ) * (Nat.totient a : ℝ)) := div_le_div_of_nonneg_right hmu (by positivity)
      _ ≤ 4 / (a : ℝ) ^ (7 / 4 : ℝ) := by
          rw [div_le_div_iff₀ (mul_pos ha_pos hphi_pos) (Real.rpow_pos_of_pos ha_pos _)]
          linarith
      _ = 4 * (a : ℝ) ^ (-(7 / 4 : ℝ)) := by
          rw [Real.rpow_neg ha_pos.le, div_eq_mul_inv]
  · have hmu0 : μ a = 0 := ArithmeticFunction.moebius_eq_zero_of_not_squarefree ha
    simp only [hmu0, Int.cast_zero, abs_zero, zero_div]
    positivity

/-- Exact identity `(Nat.totient H : ℝ) / (H : ℝ) = ∏ p ∈ H.primeFactors, (1 - 1 / (p : ℝ))` for `H ≥ 1`. -/
lemma totient_div_eq_prod {H : ℕ} (hH : 0 < H) :
    (Nat.totient H : ℝ) / (H : ℝ) = ∏ p ∈ H.primeFactors, (1 - 1 / (p : ℝ)) := by
  have hq := Nat.totient_eq_mul_prod_factors H
  have hR : (Nat.totient H : ℝ) = (H : ℝ) * ∏ p ∈ H.primeFactors, (1 - 1 / (p : ℝ)) := by
    have hcast := congrArg (fun x : ℚ => (x : ℝ)) hq
    push_cast at hcast
    simpa only [one_div] using hcast
  rw [hR, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hH.ne')]

/-- Exact coprime Möbius-totient convolution identity for every `k ≥ 1`. -/
lemma moebius_div_totient_eq_sum {k : ℕ} (hk : 1 ≤ k) :
    (μ k : ℝ) / (Nat.totient k : ℝ) =
      ∑ a ∈ k.divisors.filter (fun a => a.Coprime (k / a)),
        ((μ a : ℝ) / ((a : ℝ) * (Nat.totient a : ℝ))) * ((μ (k / a) : ℝ) / ((k / a : ℕ) : ℝ)) := by
  by_cases hsq : Squarefree k
  · have hk0 : k ≠ 0 := by omega
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hphi_pos : (0 : ℝ) < (Nat.totient k : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
    -- Every divisor `a | k` of squarefree `k` satisfies `a ⊥ (k / a)` and `μ(a) * μ(k / a) = μ(k)`
    have hfilt : k.divisors.filter (fun a => a.Coprime (k / a)) = k.divisors := by
      refine Finset.filter_true_of_mem fun a ha => ?_
      have hdvd : a ∣ k := (Nat.mem_divisors.mp ha).1
      have hmul : a * (k / a) = k := Nat.mul_div_cancel' hdvd
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      obtain ⟨p, hpr, hp_gcd⟩ := Nat.exists_prime_and_dvd hne
      have hp1 : p ∣ a := hp_gcd.trans (Nat.gcd_dvd_left a (k / a))
      have hp2 : p ∣ k / a := hp_gcd.trans (Nat.gcd_dvd_right a (k / a))
      have hsq_p : p * p ∣ k := by rw [← hmul]; exact mul_dvd_mul hp1 hp2
      exact hpr.ne_one (Nat.isUnit_iff.mp (hsq p hsq_p))
    rw [hfilt]
    have hterm : ∀ a ∈ k.divisors,
        ((μ a : ℝ) / ((a : ℝ) * (Nat.totient a : ℝ))) * ((μ (k / a) : ℝ) / ((k / a : ℕ) : ℝ)) =
          ((μ k : ℝ) / (k : ℝ)) * (1 / (Nat.totient a : ℝ)) := by
      intro a ha
      have hdvd : a ∣ k := (Nat.mem_divisors.mp ha).1
      have hmul : a * (k / a) = k := Nat.mul_div_cancel' hdvd
      have ha0 : a ≠ 0 := fun h0 => hk0 (by rw [h0, zero_dvd_iff] at hdvd; exact hdvd)
      have hb0 : k / a ≠ 0 := by intro h; rw [h, mul_zero] at hmul; exact hk0 hmul.symm
      have hcop : a.Coprime (k / a) := by
        have := Finset.mem_filter.mp (hfilt.symm ▸ ha); exact this.2
      have hmu_mul : (μ a : ℝ) * (μ (k / a) : ℝ) = (μ k : ℝ) := by
        have := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop
        rw [hmul] at this
        exact_mod_cast this.symm
      have hmulR : (a : ℝ) * ((k / a : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast hmul
      have haR : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha0
      have hbR : ((k / a : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb0
      have hphiR : (Nat.totient a : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero ha0)).ne'
      calc ((μ a : ℝ) / ((a : ℝ) * (Nat.totient a : ℝ))) * ((μ (k / a) : ℝ) / ((k / a : ℕ) : ℝ))
          = ((μ a : ℝ) * (μ (k / a) : ℝ)) / (((a : ℝ) * ((k / a : ℕ) : ℝ)) * (Nat.totient a : ℝ)) := by
            field_simp [haR, hbR, hphiR]
        _ = (μ k : ℝ) / ((k : ℝ) * (Nat.totient a : ℝ)) := by rw [hmu_mul, hmulR]
        _ = ((μ k : ℝ) / (k : ℝ)) * (1 / (Nat.totient a : ℝ)) := by ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    -- Show `∑ a ∈ k.divisors, 1 / (Nat.totient a : ℝ) = (k : ℝ) / (Nat.totient k : ℝ)`
    have hsum_inv_phi : ∑ a ∈ k.divisors, (1 : ℝ) / (Nat.totient a : ℝ) =
        (k : ℝ) / (Nat.totient k : ℝ) := by
      have hprod : ∏ p ∈ k.primeFactors, (1 + (1 : ℝ) / ((p - 1 : ℕ) : ℝ)) =
          (k : ℝ) / (Nat.totient k : ℝ) := by
        have h1 : (k : ℝ) = ∏ p ∈ k.primeFactors, (p : ℝ) := by
          conv_lhs => rw [squarefree_eq_prod_primeFactors hsq]
          exact Nat.cast_prod _ _
        have h2 : (Nat.totient k : ℝ) = ∏ p ∈ k.primeFactors, ((p - 1 : ℕ) : ℝ) := by
          conv_lhs => rw [totient_eq_prod_primeFactors_sub_one hsq]
          exact Nat.cast_prod _ _
        rw [h1, h2, ← Finset.prod_div_distrib]
        refine Finset.prod_congr rfl fun p hp => ?_
        have hpr := Nat.prime_of_mem_primeFactors hp
        have hp2 : 2 ≤ p := hpr.two_le
        have hsub : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
        have hne : (p : ℝ) - 1 ≠ 0 := by
          have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
          linarith
        rw [hsub]; field_simp [hne]; ring
      rw [← hprod, Finset.prod_one_add]
      have hprime_dvd_prod : ∀ (s : Finset ℕ) (p : ℕ), p.Prime → p ∣ ∏ q ∈ s, q → ∃ q ∈ s, p ∣ q := by
        intro s p hpr
        induction s using Finset.induction_on with
        | empty => intro h; simp at h; exact absurd h hpr.ne_one
        | insert a s ha ih =>
          rw [Finset.prod_insert ha]
          intro hd
          rcases hpr.dvd_mul.mp hd with hpa | hps
          · exact ⟨a, Finset.mem_insert_self a s, hpa⟩
          · obtain ⟨q, hqs, hpq⟩ := ih hps
            exact ⟨q, Finset.mem_insert_of_mem hqs, hpq⟩
      -- Bijection between `k.primeFactors.powerset` and `k.divisors` via `s ↦ ∏ p ∈ s, p`
      symm
      refine Finset.sum_bij (fun s _ => ∏ p ∈ s, p) ?_ ?_ ?_ ?_
      · intro s hs
        have hsub := Finset.mem_powerset.mp hs
        refine Nat.mem_divisors.mpr ⟨?_, hk0⟩
        conv_rhs => rw [squarefree_eq_prod_primeFactors hsq]
        exact Finset.prod_dvd_prod_of_subset s k.primeFactors id hsub
      · intro s₁ hs₁ s₂ hs₂ heq
        have hsub₁ := Finset.mem_powerset.mp hs₁
        have hsub₂ := Finset.mem_powerset.mp hs₂
        ext p
        have hmem_iff : ∀ s, s ⊆ k.primeFactors → (p ∈ s ↔ p.Prime ∧ p ∣ ∏ q ∈ s, q) := by
          intro s hs
          constructor
          · intro hp
            exact ⟨Nat.prime_of_mem_primeFactors (hs hp), Finset.dvd_prod_of_mem id hp⟩
          · rintro ⟨hpr, hdvd⟩
            obtain ⟨q, hq, hpq⟩ := hprime_dvd_prod s p hpr hdvd
            have hqpr := Nat.prime_of_mem_primeFactors (hs hq)
            have hpeq := (Nat.prime_dvd_prime_iff_eq hpr hqpr).mp hpq
            rwa [hpeq]
        rw [hmem_iff s₁ hsub₁, hmem_iff s₂ hsub₂, heq]
      · intro a ha
        have hdvd := (Nat.mem_divisors.mp ha).1
        have ha_sq : Squarefree a := hsq.squarefree_of_dvd hdvd
        refine ⟨a.primeFactors, Finset.mem_powerset.mpr (Nat.primeFactors_mono hdvd hk0),
          (squarefree_eq_prod_primeFactors ha_sq).symm⟩
      · intro s hs
        have hsub := Finset.mem_powerset.mp hs
        set a := ∏ p ∈ s, p
        have ha_dvd : a ∣ k := by
          conv_rhs => rw [squarefree_eq_prod_primeFactors hsq]
          exact Finset.prod_dvd_prod_of_subset s k.primeFactors id hsub
        have ha_sq : Squarefree a := hsq.squarefree_of_dvd ha_dvd
        have hpf_a : a.primeFactors = s := by
          ext p
          rw [Nat.mem_primeFactors]
          constructor
          · rintro ⟨hpr, hdvd, _⟩
            obtain ⟨q, hq, hpq⟩ := hprime_dvd_prod s p hpr hdvd
            have hqpr := Nat.prime_of_mem_primeFactors (hsub hq)
            rwa [(Nat.prime_dvd_prime_iff_eq hpr hqpr).mp hpq]
          · intro hp
            exact ⟨Nat.prime_of_mem_primeFactors (hsub hp), Finset.dvd_prod_of_mem id hp, ha_sq.ne_zero⟩
        rw [totient_eq_prod_primeFactors_sub_one ha_sq, hpf_a, Nat.cast_prod, one_div,
          ← Finset.prod_inv_distrib]
        refine Finset.prod_congr rfl fun p _ => one_div _
    rw [hsum_inv_phi]
    field_simp [hk_pos.ne', hphi_pos.ne']
  · -- Not squarefree: LHS = 0, and every coprime pair `(a, k / a)` has at least one non-squarefree factor
    have hmu0 : μ k = 0 := ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq
    rw [hmu0, Int.cast_zero, zero_div]
    symm
    refine Finset.sum_eq_zero fun a ha => ?_
    rcases Finset.mem_filter.mp ha with ⟨ha_div, hcop⟩
    have hdvd : a ∣ k := (Nat.mem_divisors.mp ha_div).1
    have hmul : a * (k / a) = k := Nat.mul_div_cancel' hdvd
    have hnot_both : ¬ (Squarefree a ∧ Squarefree (k / a)) := by
      rintro ⟨h1, h2⟩
      exact hsq (hmul ▸ (Nat.squarefree_mul hcop).mpr ⟨h1, h2⟩)
    by_cases h1 : Squarefree a
    · have h2 : ¬ Squarefree (k / a) := fun h => hnot_both ⟨h1, h⟩
      rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree h2]; simp
    · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree h1]; simp

/-! ### 2. Abel summation and `s → 1⁺` evaluation for `∑_{b ≤ X, b ⊥ H} μ(b) / b` and `-μ(b) log b / b` -/

private lemma rpow_neg_diff_bound {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs1 : 1 ≤ s) (hs2 : s ≤ 2) :
    0 ≤ (n : ℝ) ^ (-s) - ((n + 1 : ℕ) : ℝ) ^ (-s) ∧
      (n : ℝ) ^ (-s) - ((n + 1 : ℕ) : ℝ) ^ (-s) ≤ 2 * (n : ℝ) ^ (-(2 : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
  have hnn : 0 ≤ (n : ℝ) ^ (-s) - ((n + 1 : ℕ) : ℝ) ^ (-s) :=
    sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos hn_pos hle (by linarith))
  refine ⟨hnn, ?_⟩
  let f : ℝ → ℝ := fun t => t ^ (-s)
  have hderiv : ∀ t ∈ Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ),
      HasDerivAt f ((-s) * t ^ (-s - 1)) t := fun t ht =>
    Real.hasDerivAt_rpow_const (Or.inl (lt_of_lt_of_le hn_pos ht.1).ne')
  have hmv := exists_hasDerivAt_eq_slope f (fun t => (-s) * t ^ (-s - 1))
    (show (n : ℝ) < ((n + 1 : ℕ) : ℝ) by exact_mod_cast Nat.lt_succ_self n)
    (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht => hderiv t (Set.Ioo_subset_Icc_self ht))
  obtain ⟨c, hc, hceq⟩ := hmv
  have hdiff1 : ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 := by push_cast; ring
  rw [hdiff1, div_one] at hceq
  have hc_pos : 0 < c := lt_trans hn_pos hc.1
  have hceq' : (n : ℝ) ^ (-s) - ((n + 1 : ℕ) : ℝ) ^ (-s) = s * c ^ (-(s + 1)) := by
    have : f ((n + 1 : ℕ) : ℝ) - f (n : ℝ) = (-s) * c ^ (-s - 1) := hceq.symm
    dsimp only [f] at this
    rw [show -s - 1 = -(s + 1) by ring] at this
    linarith
  rw [hceq']
  have hc1 : 1 ≤ c := le_trans (by exact_mod_cast hn) hc.1.le
  have hpow : c ^ (-(s + 1)) ≤ (n : ℝ) ^ (-(2 : ℝ)) := by
    calc c ^ (-(s + 1)) ≤ (n : ℝ) ^ (-(s + 1)) :=
          Real.rpow_le_rpow_of_nonpos hn_pos hc.1.le (by linarith)
      _ ≤ (n : ℝ) ^ (-(2 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)
  nlinarith [Real.rpow_nonneg hn_pos.le (-(2 : ℝ))]

private lemma log_div_diff_bound {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs1 : 1 ≤ s) (hs2 : s ≤ 2) :
    |((Real.log ((n + 1 : ℕ) : ℝ)) * ((n + 1 : ℕ) : ℝ) ^ (-s) -
        Real.log (n : ℝ) * (n : ℝ) ^ (-s))| ≤
      42 * (n : ℝ) ^ (-(19 / 10 : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let ψ : ℝ → ℝ := fun t => Real.log t * t ^ (-s)
  let ψ' : ℝ → ℝ := fun t => (1 - s * Real.log t) * t ^ (-s - 1)
  have hderiv : ∀ t ∈ Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ), HasDerivAt ψ (ψ' t) t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hn_pos ht.1
    have h1 := (Real.hasDerivAt_log ht_pos.ne').mul (Real.hasDerivAt_rpow_const (p := -s) (Or.inl ht_pos.ne'))
    convert h1 using 1
    dsimp only [ψ']
    have hpow : t⁻¹ * t ^ (-s) = t ^ (-s - 1) := by
      rw [← Real.rpow_neg_one t, ← Real.rpow_add ht_pos]; congr 1; ring
    rw [sub_mul, one_mul, ← hpow]; ring
  have hmv := exists_hasDerivAt_eq_slope ψ ψ'
    (show (n : ℝ) < ((n + 1 : ℕ) : ℝ) by exact_mod_cast Nat.lt_succ_self n)
    (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht => hderiv t (Set.Ioo_subset_Icc_self ht))
  obtain ⟨c, hc, hceq⟩ := hmv
  have hdiff1 : ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 := by push_cast; ring
  rw [hdiff1, div_one] at hceq
  change |ψ ((n + 1 : ℕ) : ℝ) - ψ (n : ℝ)| ≤ _
  rw [← hceq]
  dsimp only [ψ']
  rw [abs_mul]
  have hc_pos : 0 < c := lt_trans hn_pos hc.1
  have hc_le : c ≤ 2 * (n : ℝ) := by
    have : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by push_cast; linarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn]
    linarith [hc.2]
  have hlogc : Real.log c ≤ 10 * (2 * (n : ℝ)) ^ (1 / 10 : ℝ) := by
    have h1 := Real.log_le_rpow_div (show 0 ≤ 2 * (n : ℝ) by positivity) (show (0 : ℝ) < 1 / 10 by norm_num)
    have h2 : Real.log c ≤ Real.log (2 * (n : ℝ)) := Real.log_le_log hc_pos hc_le
    linarith
  have h2pow : (2 : ℝ) ^ (1 / 10 : ℝ) ≤ 2 := by
    calc (2 : ℝ) ^ (1 / 10 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  have hlogc' : Real.log c ≤ 20 * (n : ℝ) ^ (1 / 10 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) hn_pos.le] at hlogc
    nlinarith [Real.rpow_nonneg hn_pos.le (1 / 10 : ℝ)]
  have hlogc_nn : 0 ≤ Real.log c := Real.log_nonneg (le_trans (by exact_mod_cast hn) hc.1.le)
  have hcoef : |1 - s * Real.log c| ≤ 42 * (n : ℝ) ^ (1 / 10 : ℝ) := by
    have hn10 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 10 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
    rw [abs_le]
    constructor <;> nlinarith
  have hpow : |c ^ (-s - 1)| ≤ (n : ℝ) ^ (-(2 : ℝ)) := by
    rw [abs_of_pos (Real.rpow_pos_of_pos hc_pos _)]
    calc c ^ (-s - 1) ≤ (n : ℝ) ^ (-s - 1) :=
          Real.rpow_le_rpow_of_nonpos hn_pos hc.1.le (by linarith)
      _ ≤ (n : ℝ) ^ (-(2 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)
  calc |1 - s * Real.log c| * |c ^ (-s - 1)|
      ≤ (42 * (n : ℝ) ^ (1 / 10 : ℝ)) * (n : ℝ) ^ (-(2 : ℝ)) :=
        mul_le_mul hcoef hpow (abs_nonneg _) (by positivity)
    _ = 42 * ((n : ℝ) ^ (1 / 10 : ℝ) * (n : ℝ) ^ (-(2 : ℝ))) := by ring
    _ = 42 * (n : ℝ) ^ (-(19 / 10 : ℝ)) := by rw [← Real.rpow_add hn_pos]; norm_num

private lemma hasDerivAt_const_rpow_neg {c : ℝ} (hc : 0 < c) (s : ℝ) :
    HasDerivAt (fun u : ℝ => c ^ (-u)) (-(Real.log c * c ^ (-s))) s := by
  have heq : (fun u : ℝ => c ^ (-u)) = fun u : ℝ => Real.exp (Real.log c * (-u)) := by
    funext u; exact Real.rpow_def_of_pos hc (-u)
  rw [heq]
  have h1 : HasDerivAt (fun u : ℝ => Real.log c * (-u)) (-Real.log c) s := by
    have ha := (hasDerivAt_const s (Real.log c)).fun_mul (hasDerivAt_neg s)
    convert ha using 1; ring
  have h2 := h1.exp
  convert h2 using 1
  rw [← Real.rpow_def_of_pos hc (-s)]; ring

private lemma rpow_diff_slope_bound {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    |(((n : ℝ) ^ (-(1 + ε)) - ((n + 1 : ℕ) : ℝ) ^ (-(1 + ε))) -
        ((n : ℝ) ^ (-(1 : ℝ)) - ((n + 1 : ℕ) : ℝ) ^ (-(1 : ℝ)))) / ε| ≤
      42 * (n : ℝ) ^ (-(19 / 10 : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  let h : ℝ → ℝ := fun s => (n : ℝ) ^ (-s) - ((n + 1 : ℕ) : ℝ) ^ (-s)
  let h' : ℝ → ℝ := fun s =>
    Real.log ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-s) - Real.log (n : ℝ) * (n : ℝ) ^ (-s)
  have hderiv : ∀ s ∈ Set.Icc (1 : ℝ) (1 + ε), HasDerivAt h (h' s) s := by
    intro s _
    convert (hasDerivAt_const_rpow_neg hn_pos s).fun_sub (hasDerivAt_const_rpow_neg hn1_pos s) using 1
    dsimp only [h']; ring
  have hmv := exists_hasDerivAt_eq_slope h h' (by linarith : (1 : ℝ) < 1 + ε)
    (fun s hs => (hderiv s hs).continuousAt.continuousWithinAt)
    (fun s hs => hderiv s (Set.Ioo_subset_Icc_self hs))
  obtain ⟨c, hc, hceq⟩ := hmv
  rw [show 1 + ε - 1 = ε by ring] at hceq
  change |(h (1 + ε) - h 1) / ε| ≤ _
  rw [← hceq]
  exact log_div_diff_bound hn hc.1.le (by linarith [hc.2])

/-- Tail sum of `n ^ (-(1 + α))` over `Ioc X Y` is bounded by `(1 / α) * X ^ (-α)`. -/
private lemma sum_Ioc_rpow_neg_le {α : ℝ} (hα : 0 < α) (X Y : ℕ) (hX : 1 ≤ X) :
    ∑ n ∈ Finset.Ioc X Y, (n : ℝ) ^ (-(1 + α)) ≤ (1 / α) * (X : ℝ) ^ (-α) := by
  by_cases hXY : X ≤ Y
  · have hstep : ∀ n ∈ Finset.Ioc X Y,
        (n : ℝ) ^ (-(1 + α)) ≤ (1 / α) * (((n - 1 : ℕ) : ℝ) ^ (-α) - (n : ℝ) ^ (-α)) := by
      intro n hn
      have hn2 : 2 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
      have hm_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hmn : ((n - 1 : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : n - 1 < n)
      have hderiv : ∀ t ∈ Set.Icc ((n - 1 : ℕ) : ℝ) (n : ℝ),
          HasDerivAt (fun x : ℝ => x ^ (-α)) ((-α) * t ^ (-α - 1)) t := fun t ht =>
        Real.hasDerivAt_rpow_const (Or.inl (lt_of_lt_of_le hm_pos ht.1).ne')
      obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ => x ^ (-α))
        (fun t => (-α) * t ^ (-α - 1)) hmn
        (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
        (fun t ht => hderiv t (Set.Ioo_subset_Icc_self ht))
      have hdiff1 : (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; ring
      rw [hdiff1, div_one] at hceq
      have hval : ((n - 1 : ℕ) : ℝ) ^ (-α) - (n : ℝ) ^ (-α) = α * c ^ (-(1 + α)) := by
        have h1 : (n : ℝ) ^ (-α) - ((n - 1 : ℕ) : ℝ) ^ (-α) = (-α) * c ^ (-α - 1) := hceq.symm
        rw [show -α - 1 = -(1 + α) by ring] at h1
        linarith
      rw [hval, one_div, inv_mul_cancel_left₀ hα.ne']
      exact Real.rpow_le_rpow_of_nonpos (lt_trans hm_pos hc.1) hc.2.le (by linarith)
    calc ∑ n ∈ Finset.Ioc X Y, (n : ℝ) ^ (-(1 + α))
        ≤ ∑ n ∈ Finset.Ioc X Y, (1 / α) * (((n - 1 : ℕ) : ℝ) ^ (-α) - (n : ℝ) ^ (-α)) :=
          Finset.sum_le_sum hstep
      _ = (1 / α) * ∑ n ∈ Finset.Ioc X Y, (((n - 1 : ℕ) : ℝ) ^ (-α) - (n : ℝ) ^ (-α)) :=
          (Finset.mul_sum _ _ _).symm
      _ = (1 / α) * ((X : ℝ) ^ (-α) - (Y : ℝ) ^ (-α)) := by
          congr 1
          have hgen : ∀ M : ℕ, X ≤ M →
              ∑ n ∈ Finset.Ioc X M, (((n - 1 : ℕ) : ℝ) ^ (-α) - (n : ℝ) ^ (-α)) =
                (X : ℝ) ^ (-α) - (M : ℝ) ^ (-α) := by
            intro M hXM
            induction M, hXM using Nat.le_induction with
            | base => simp
            | succ m hm ih =>
              have hset : Finset.Ioc X (m + 1) = insert (m + 1) (Finset.Ioc X m) := by
                ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
              have hnot : m + 1 ∉ Finset.Ioc X m := by simp
              rw [hset, Finset.sum_insert hnot, Nat.add_sub_cancel, ih]; ring
          exact hgen Y hXY
      _ ≤ (1 / α) * (X : ℝ) ^ (-α) := by
          have hYnn : 0 ≤ (Y : ℝ) ^ (-α) := Real.rpow_nonneg (Nat.cast_nonneg Y) _
          nlinarith [one_div_nonneg.mpr hα.le]
  · have hemp : Finset.Ioc X Y = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    positivity

/-- General summation-by-parts identity on `Icc 1 Y` for any `a : ℕ → ℝ` and `w : ℕ → ℝ`. -/
private lemma abel_sum_Icc (a w : ℕ → ℝ) (Y : ℕ) :
    ∑ n ∈ Finset.Icc 1 Y, a n * w n =
      (∑ k ∈ Finset.Icc 1 Y, a k) * w Y +
        ∑ n ∈ Finset.Icc 1 (Y - 1), (∑ k ∈ Finset.Icc 1 n, a k) * (w n - w (n + 1)) := by
  induction Y with
  | zero => simp
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; simp
    have hIcc1 : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot1 : m + 1 ∉ Finset.Icc 1 m := by simp
    have hIcc2 : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot2 : m ∉ Finset.Icc 1 (m - 1) := by simp; omega
    rw [hIcc1, Finset.sum_insert hnot1, ih, Finset.sum_insert hnot1, show m + 1 - 1 = m by omega]
    conv_rhs => arg 2; rw [hIcc2, Finset.sum_insert hnot2]
    ring

/-- General GRH coprime Möbius sum bound from `GoldbachQuasiRh.q9r` at `Θ = 1/2`. -/
lemma abs_sum_moebius_coprime_le (hGRH : GoldbachQuasiRh.q7f (1 / 2 : ℝ)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (H X : ℕ), 1 ≤ H → 1 ≤ X →
      |∑ n ∈ Finset.Icc 1 X, if n.Coprime H then (μ n : ℝ) else 0| ≤
        C * (H : ℝ) ^ (1 / 10000 : ℝ) * (X : ℝ) ^ (4 / 5 : ℝ) := by
  obtain ⟨C₀, hC₀, hq9r⟩ := GoldbachQuasiRh.q9r (Θ := 1 / 2) (eps := 1 / 10000)
    (by norm_num) (by norm_num) hGRH (by norm_num)
  refine ⟨C₀ * (2 : ℝ) ^ (1 / 10000 : ℝ), by
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (1 / 10000 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
    nlinarith, fun H X hH hX => ?_⟩
  have : NeZero H := ⟨by omega⟩
  have hraw := hq9r 1 H X hX (1 : DirichletCharacter ℂ 1) 0
  have heq : (∑ n ∈ Finset.Icc 1 X,
        (1 : DirichletCharacter ℂ 1) (n : ZMod 1) * (if n.Coprime H then (1 : ℂ) else 0) *
          ((μ n : ℤ) : ℂ) * (n : ℂ) ^ (((0 : ℝ) : ℂ) * Complex.I)) =
      ((∑ n ∈ Finset.Icc 1 X, if n.Coprime H then (μ n : ℝ) else 0 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have h1char : (1 : DirichletCharacter ℂ 1) (n : ZMod 1) = 1 := by
      simp [Subsingleton.elim (n : ZMod 1) 1]
    simp only [h1char, one_mul, Complex.ofReal_zero, zero_mul, Complex.cpow_zero, mul_one]
    split_ifs <;> simp
  rw [heq, Complex.norm_real, Real.norm_eq_abs, Nat.cast_one] at hraw
  have hX_pow : (X : ℝ) ^ (GoldbachQuasiRh.q0a (1 / 2 : ℝ) + 1 / 10000) ≤ (X : ℝ) ^ (4 / 5 : ℝ) := by
    refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX) ?_
    unfold GoldbachQuasiRh.q0a; norm_num
  have hH_pow : ((1 : ℝ) * (H : ℝ) * (2 + |(0 : ℝ)|)) ^ (1 / 10000 : ℝ) =
      (2 : ℝ) ^ (1 / 10000 : ℝ) * (H : ℝ) ^ (1 / 10000 : ℝ) := by
    simp only [one_mul, abs_zero, add_zero]
    rw [mul_comm, Real.mul_rpow (by norm_num) (Nat.cast_nonneg H)]
  rw [hH_pow] at hraw
  calc |∑ n ∈ Finset.Icc 1 X, if n.Coprime H then (μ n : ℝ) else 0|
      ≤ C₀ * ((2 : ℝ) ^ (1 / 10000 : ℝ) * (H : ℝ) ^ (1 / 10000 : ℝ)) *
          (X : ℝ) ^ (GoldbachQuasiRh.q0a (1 / 2 : ℝ) + 1 / 10000) := hraw
    _ ≤ C₀ * ((2 : ℝ) ^ (1 / 10000 : ℝ) * (H : ℝ) ^ (1 / 10000 : ℝ)) * (X : ℝ) ^ (4 / 5 : ℝ) :=
        mul_le_mul_of_nonneg_left hX_pow (by positivity)
    _ = (C₀ * (2 : ℝ) ^ (1 / 10000 : ℝ)) * (H : ℝ) ^ (1 / 10000 : ℝ) * (X : ℝ) ^ (4 / 5 : ℝ) := by ring

private def copMu (H n : ℕ) : ℝ :=
  if n = 0 then 0 else if n.Coprime H then (μ n : ℝ) else 0

private def copMuSum (H k : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 k, copMu H n

private def dRpow (H : ℕ) (s : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else copMuSum H n * ((n : ℝ) ^ (-s) - ((n + 1 : ℕ) : ℝ) ^ (-s))

private def dLog (H : ℕ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else
    copMuSum H n * (Real.log ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) / (n : ℝ))

private lemma copMu_LSeries_eq_qph {H : ℕ} [NeZero H] {ε : ℝ} (hε : 0 < ε) :
    ((∑' n : ℕ, copMu H n * (n : ℝ) ^ (-(1 + ε)) : ℝ) : ℂ) =
      GoldbachQuasiRh.qph (1 : DirichletCharacter ℂ H) (((1 + ε : ℝ) : ℂ)) := by
  have hgt1 : 1 < (((1 + ε : ℝ) : ℂ)).re := by simp; linarith
  rw [GoldbachQuasiRh.qkl (1 : DirichletCharacter ℂ H) hgt1]
  unfold LSeries
  rw [Complex.ofReal_tsum]
  refine tsum_congr fun n => ?_
  by_cases hn : n = 0
  · subst hn; simp [copMu]
  · rw [LSeries.term_of_ne_zero hn]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hpow : (((n : ℝ) ^ (-(1 + ε)) : ℝ) : ℂ) = ((n : ℂ) ^ (((1 + ε : ℝ) : ℂ)))⁻¹ := by
      rw [Real.rpow_neg hn_pos.le, Complex.ofReal_inv, Complex.ofReal_cpow hn_pos.le,
        Complex.ofReal_natCast]
    have hchar : (1 : DirichletCharacter ℂ H) (n : ZMod H) = if n.Coprime H then (1 : ℂ) else 0 := by
      by_cases hcop : n.Coprime H
      · rw [ite_eq_left hcop]
        exact MulChar.one_apply ((ZMod.isUnit_iff_coprime n H).mpr hcop)
      · rw [ite_eq_right hcop]
        exact MulChar.map_nonunit _ fun hu => hcop ((ZMod.isUnit_iff_coprime n H).mp hu)
    simp only [copMu, hn, ite_false, hchar, div_eq_mul_inv, Complex.ofReal_mul, hpow]
    split_ifs <;> simp

private lemma summable_dRpow {H : ℕ} {B : ℝ} (hB : 0 < B)
    (hS_bd : ∀ k : ℕ, 1 ≤ k → |copMuSum H k| ≤ B * (k : ℝ) ^ (4 / 5 : ℝ))
    {s : ℝ} (hs1 : 1 ≤ s) (hs2 : s ≤ 2) : Summable (dRpow H s) := by
  have hnat : Summable (fun n : ℕ => (2 * B) * (n : ℝ) ^ (-(6 / 5 : ℝ))) :=
    ((Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 6 / 5)).congr fun n => by
      rw [Real.rpow_neg (Nat.cast_nonneg n), inv_eq_one_div]).mul_left (2 * B)
  refine Summable.of_norm_bounded hnat fun n => ?_
  dsimp only [dRpow]
  by_cases hn : n = 0
  · subst hn; simp
  · rw [ite_eq_right hn, Real.norm_eq_abs, abs_mul]
    have hn1 : 1 ≤ n := by omega
    have hdiff := rpow_neg_diff_bound hn1 hs1 hs2
    rw [abs_of_nonneg hdiff.1]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    calc |copMuSum H n| * ((n : ℝ) ^ (-s) - ((n + 1 : ℕ) : ℝ) ^ (-s))
        ≤ (B * (n : ℝ) ^ (4 / 5 : ℝ)) * (2 * (n : ℝ) ^ (-(2 : ℝ))) :=
          mul_le_mul (hS_bd n hn1) hdiff.2 hdiff.1 (by positivity)
      _ = (2 * B) * ((n : ℝ) ^ (4 / 5 : ℝ) * (n : ℝ) ^ (-(2 : ℝ))) := by ring
      _ = (2 * B) * (n : ℝ) ^ (-(6 / 5 : ℝ)) := by rw [← Real.rpow_add hn_pos]; norm_num

private lemma tsum_copMu_eq_tsum_dRpow {H : ℕ} {B : ℝ} (hB : 0 < B)
    (hS_bd : ∀ k : ℕ, 1 ≤ k → |copMuSum H k| ≤ B * (k : ℝ) ^ (4 / 5 : ℝ))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (∑' n : ℕ, copMu H n * (n : ℝ) ^ (-(1 + ε))) = ∑' n : ℕ, dRpow H (1 + ε) n := by
  have ha_sum : Summable (fun n : ℕ => copMu H n * (n : ℝ) ^ (-(1 + ε))) := by
    have hnat : Summable (fun n : ℕ => (n : ℝ) ^ (-(1 + ε))) :=
      (Real.summable_nat_rpow_inv.mpr (by linarith : 1 < 1 + ε)).congr fun n => by
        rw [Real.rpow_neg (Nat.cast_nonneg n), inv_eq_one_div]
    refine Summable.of_norm_bounded hnat fun n => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
    have ha1 : |copMu H n| ≤ 1 := by
      dsimp only [copMu]; split_ifs
      · simp
      · exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
      · simp
    exact mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg n) _) ha1
  have hd_sum := summable_dRpow hB hS_bd (by linarith : 1 ≤ 1 + ε) (by linarith)
  have hlim1 : Tendsto (fun Y : ℕ => ∑ n ∈ Finset.Icc 1 Y, copMu H n * (n : ℝ) ^ (-(1 + ε)))
      atTop (𝓝 (∑' n : ℕ, copMu H n * (n : ℝ) ^ (-(1 + ε)))) := by
    have h0 := ha_sum.hasSum.tendsto_sum_nat
    refine (h0.comp (tendsto_add_atTop_nat 1)).congr fun Y => ?_
    dsimp only [Function.comp_def]
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos Y)]
    simp only [copMu, ite_true, zero_mul, zero_add]
    have hset : Finset.Ico 1 (Y + 1) = Finset.Icc 1 Y := by
      ext n; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
    rw [hset]
  have hlim2 : Tendsto (fun Y : ℕ => ∑ n ∈ Finset.Icc 1 (Y - 1), dRpow H (1 + ε) n)
      atTop (𝓝 (∑' n : ℕ, dRpow H (1 + ε) n)) := by
    have h0 := hd_sum.hasSum.tendsto_sum_nat
    refine h0.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with Y hY
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hY]
    simp only [dRpow, ite_true, zero_add]
    have hset : Finset.Ico 1 Y = Finset.Icc 1 (Y - 1) := by
      ext n; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
    rw [hset]
  have hbd_tail : Tendsto (fun Y : ℕ => copMuSum H Y * (Y : ℝ) ^ (-(1 + ε))) atTop (𝓝 0) := by
    have hpow0 : Tendsto (fun Y : ℕ => B * (Y : ℝ) ^ (-(1 / 5 : ℝ))) atTop (𝓝 0) := by
      have h1 := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 5 by norm_num)).comp tendsto_natCast_atTop_atTop
      simpa only [Function.comp_def, mul_zero] using h1.const_mul B
    refine squeeze_zero_norm' ?_ hpow0
    filter_upwards [Filter.eventually_ge_atTop 1] with Y hY
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg Y) _)]
    have hYpos : (0 : ℝ) < (Y : ℝ) := Nat.cast_pos.mpr (by omega)
    calc |copMuSum H Y| * (Y : ℝ) ^ (-(1 + ε))
        ≤ (B * (Y : ℝ) ^ (4 / 5 : ℝ)) * (Y : ℝ) ^ (-(1 : ℝ)) :=
          mul_le_mul (hS_bd Y hY)
            (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hY) (by linarith))
            (Real.rpow_nonneg hYpos.le _) (by positivity)
      _ = B * ((Y : ℝ) ^ (4 / 5 : ℝ) * (Y : ℝ) ^ (-(1 : ℝ))) := by ring
      _ = B * (Y : ℝ) ^ (-(1 / 5 : ℝ)) := by rw [← Real.rpow_add hYpos]; norm_num
  have heq_part : ∀ᶠ Y : ℕ in atTop,
      (∑ n ∈ Finset.Icc 1 Y, copMu H n * (n : ℝ) ^ (-(1 + ε))) =
        copMuSum H Y * (Y : ℝ) ^ (-(1 + ε)) + ∑ n ∈ Finset.Icc 1 (Y - 1), dRpow H (1 + ε) n := by
    filter_upwards [Filter.eventually_ge_atTop 1] with Y _
    have hab := abel_sum_Icc (copMu H) (fun n => (n : ℝ) ^ (-(1 + ε))) Y
    rw [hab]
    congr 1
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
    simp [dRpow, hn0, copMuSum]
  have hlim_rhs : Tendsto (fun Y : ℕ => copMuSum H Y * (Y : ℝ) ^ (-(1 + ε)) +
      ∑ n ∈ Finset.Icc 1 (Y - 1), dRpow H (1 + ε) n) atTop (𝓝 (0 + ∑' n : ℕ, dRpow H (1 + ε) n)) :=
    hbd_tail.add hlim2
  rw [zero_add] at hlim_rhs
  exact tendsto_nhds_unique hlim1 (hlim_rhs.congr' (heq_part.mono fun _ h => h.symm))

private lemma tsum_dRpow_one_eq_zero {H : ℕ} [NeZero H] {B : ℝ} (hB : 0 < B)
    (hS_bd : ∀ k : ℕ, 1 ≤ k → |copMuSum H k| ≤ B * (k : ℝ) ^ (4 / 5 : ℝ)) :
    ∑' n : ℕ, dRpow H 1 n = 0 := by
  have hbound : Summable (fun n : ℕ => (2 * B) * (n : ℝ) ^ (-(6 / 5 : ℝ))) :=
    ((Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 6 / 5)).congr fun n => by
      rw [Real.rpow_neg (Nat.cast_nonneg n), inv_eq_one_div]).mul_left (2 * B)
  have hlim_d : Tendsto (fun ε : ℝ => ∑' n : ℕ, dRpow H (1 + ε) n) (𝓝[>] 0)
      (𝓝 (∑' n : ℕ, dRpow H 1 n)) := by
    refine tendsto_tsum_of_dominated_convergence hbound (fun n => ?_) ?_
    · dsimp only [dRpow]
      by_cases hn : n = 0
      · subst hn; simp
      · simp only [hn, ite_false]
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
        have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
        have h1 : Tendsto (fun ε : ℝ => (n : ℝ) ^ (-(1 + ε))) (𝓝[>] 0) (𝓝 ((n : ℝ) ^ (-(1 : ℝ)))) := by
          have heq : (fun ε : ℝ => (n : ℝ) ^ (-(1 + ε))) = fun ε => Real.exp (Real.log (n : ℝ) * -(1 + ε)) := by
            funext ε; exact Real.rpow_def_of_pos hn_pos _
          rw [heq, Real.rpow_def_of_pos hn_pos]
          have hc : Continuous (fun ε : ℝ => Real.exp (Real.log (n : ℝ) * -(1 + ε))) :=
            Real.continuous_exp.comp (continuous_const.mul (continuous_const.add continuous_id).neg)
          have h0 : ContinuousAt (fun ε : ℝ => Real.exp (Real.log (n : ℝ) * -(1 + ε))) 0 := hc.continuousAt
          have ht := h0.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
          simpa only [add_zero] using ht
        have h2 : Tendsto (fun ε : ℝ => ((n + 1 : ℕ) : ℝ) ^ (-(1 + ε))) (𝓝[>] 0)
            (𝓝 (((n + 1 : ℕ) : ℝ) ^ (-(1 : ℝ)))) := by
          have heq : (fun ε : ℝ => ((n + 1 : ℕ) : ℝ) ^ (-(1 + ε))) =
              fun ε => Real.exp (Real.log ((n + 1 : ℕ) : ℝ) * -(1 + ε)) := by
            funext ε; exact Real.rpow_def_of_pos hn1_pos _
          rw [heq, Real.rpow_def_of_pos hn1_pos]
          have hc : Continuous (fun ε : ℝ => Real.exp (Real.log ((n + 1 : ℕ) : ℝ) * -(1 + ε))) :=
            Real.continuous_exp.comp (continuous_const.mul (continuous_const.add continuous_id).neg)
          have h0 : ContinuousAt (fun ε : ℝ => Real.exp (Real.log ((n + 1 : ℕ) : ℝ) * -(1 + ε))) 0 := hc.continuousAt
          have ht := h0.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
          simpa only [add_zero] using ht
        exact (h1.sub h2).const_mul (copMuSum H n)
    · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ε hε n
      dsimp only [dRpow]
      by_cases hn : n = 0
      · subst hn; simp
      · rw [ite_eq_right hn, Real.norm_eq_abs, abs_mul]
        have hn1 : 1 ≤ n := by omega
        have hdiff := rpow_neg_diff_bound (s := 1 + ε) hn1 (by linarith [hε.1]) (by linarith [hε.2])
        rw [abs_of_nonneg hdiff.1]
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        calc |copMuSum H n| * ((n : ℝ) ^ (-(1 + ε)) - ((n + 1 : ℕ) : ℝ) ^ (-(1 + ε)))
            ≤ (B * (n : ℝ) ^ (4 / 5 : ℝ)) * (2 * (n : ℝ) ^ (-(2 : ℝ))) :=
              mul_le_mul (hS_bd n hn1) hdiff.2 hdiff.1 (by positivity)
          _ = (2 * B) * ((n : ℝ) ^ (4 / 5 : ℝ) * (n : ℝ) ^ (-(2 : ℝ))) := by ring
          _ = (2 * B) * (n : ℝ) ^ (-(6 / 5 : ℝ)) := by rw [← Real.rpow_add hn_pos]; norm_num
  have hlim_qph : Tendsto (fun ε : ℝ => ∑' n : ℕ, dRpow H (1 + ε) n) (𝓝[>] 0) (𝓝 0) := by
    have hL_tend : Tendsto (fun ε : ℝ => DirichletCharacter.LFunctionTrivChar₁ H (((1 + ε : ℝ) : ℂ)))
        (𝓝[>] 0) (𝓝 (DirichletCharacter.LFunctionTrivChar₁ H 1)) := by
      have hL1 := (DirichletCharacter.differentiable_LFunctionTrivChar₁ H).continuous.continuousAt (x := (1 : ℂ))
      have harg : Tendsto (fun ε : ℝ => (((1 + ε : ℝ) : ℂ))) (𝓝[>] 0) (𝓝 (1 : ℂ)) := by
        have hc : ContinuousAt (fun ε : ℝ => (((1 + ε : ℝ) : ℂ))) 0 :=
          (Complex.continuous_ofReal.comp (continuous_const.add continuous_id)).continuousAt
        simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      exact hL1.tendsto.comp harg
    have hnum_tend : Tendsto (fun ε : ℝ => (ε : ℂ)) (𝓝[>] 0) (𝓝 (0 : ℂ)) := by
      simpa using (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    have hdiv_tend : Tendsto (fun ε : ℝ =>
        ((ε : ℂ) / DirichletCharacter.LFunctionTrivChar₁ H (((1 + ε : ℝ) : ℂ))).re) (𝓝[>] 0) (𝓝 0) := by
      have hq := hnum_tend.div hL_tend (DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero H)
      rw [zero_div] at hq
      have hre := (Complex.continuous_re.continuousAt (x := (0 : ℂ))).tendsto.comp hq
      simpa only [Function.comp_def, Pi.div_apply, Complex.zero_re] using hre
    refine hdiv_tend.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ε hε
    have heq := congrArg Complex.re (copMu_LSeries_eq_qph (H := H) hε.1)
    rw [Complex.ofReal_re, tsum_copMu_eq_tsum_dRpow hB hS_bd hε.1 hε.2.le] at heq
    have hqph_eq : GoldbachQuasiRh.qph (1 : DirichletCharacter ℂ H) (((1 + ε : ℝ) : ℂ)) =
        (ε : ℂ) / DirichletCharacter.LFunctionTrivChar₁ H (((1 + ε : ℝ) : ℂ)) := by
      unfold GoldbachQuasiRh.qph
      simp only [ite_true]
      congr 1; push_cast; ring
    rw [hqph_eq] at heq
    exact heq.symm
  exact tendsto_nhds_unique hlim_d hlim_qph

private lemma summable_dLog_and_tsum_eq {H : ℕ} (hH : 1 ≤ H) {B : ℝ} (hB : 0 < B)
    (hS_bd : ∀ k : ℕ, 1 ≤ k → |copMuSum H k| ≤ B * (k : ℝ) ^ (4 / 5 : ℝ)) :
    Summable (dLog H) ∧ ∑' n : ℕ, dLog H n = (H : ℝ) / (Nat.totient H : ℝ) := by
  have : NeZero H := ⟨by omega⟩
  have hlog_bound : Summable (fun n : ℕ => (42 * B) * (n : ℝ) ^ (-(11 / 10 : ℝ))) :=
    ((Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 11 / 10)).congr fun n => by
      rw [Real.rpow_neg (Nat.cast_nonneg n), inv_eq_one_div]).mul_left (42 * B)
  have hd_log_sum : Summable (dLog H) := by
    refine Summable.of_norm_bounded hlog_bound fun n => ?_
    dsimp only [dLog]
    by_cases hn : n = 0
    · subst hn; simp
    · rw [ite_eq_right hn, Real.norm_eq_abs, abs_mul]
      have hn1 : 1 ≤ n := by omega
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hbd := log_div_diff_bound hn1 (le_refl 1) (by norm_num)
      simp only [Real.rpow_neg_one, ← div_eq_mul_inv] at hbd
      calc |copMuSum H n| * |Real.log ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) / (n : ℝ)|
          ≤ (B * (n : ℝ) ^ (4 / 5 : ℝ)) * (42 * (n : ℝ) ^ (-(19 / 10 : ℝ))) :=
            mul_le_mul (hS_bd n hn1) hbd (abs_nonneg _) (by positivity)
        _ = (42 * B) * ((n : ℝ) ^ (4 / 5 : ℝ) * (n : ℝ) ^ (-(19 / 10 : ℝ))) := by ring
        _ = (42 * B) * (n : ℝ) ^ (-(11 / 10 : ℝ)) := by rw [← Real.rpow_add hn_pos]; norm_num
  refine ⟨hd_log_sum, ?_⟩
  let g_ε : ℝ → ℕ → ℝ := fun ε n => (dRpow H (1 + ε) n - dRpow H 1 n) / ε
  have hlim_g : Tendsto (fun ε : ℝ => ∑' n : ℕ, g_ε ε n) (𝓝[>] 0) (𝓝 (∑' n : ℕ, dLog H n)) := by
    refine tendsto_tsum_of_dominated_convergence hlog_bound (fun n => ?_) ?_
    · dsimp only [g_ε, dRpow, dLog]
      by_cases hn : n = 0
      · subst hn; simp
      · simp only [hn, ite_false]
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
        have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
        let hfun : ℝ → ℝ := fun s => (n : ℝ) ^ (-s) - ((n + 1 : ℕ) : ℝ) ^ (-s)
        have hh_deriv : HasDerivAt hfun
            (Real.log ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) / (n : ℝ)) 1 := by
          convert (hasDerivAt_const_rpow_neg hn_pos 1).fun_sub (hasDerivAt_const_rpow_neg hn1_pos 1) using 1
          simp only [Real.rpow_neg_one, div_eq_mul_inv]; ring
        have hsl : Tendsto (fun ε : ℝ => (hfun (1 + ε) - hfun 1) / ε) (𝓝[>] 0)
            (𝓝 (Real.log ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) / (n : ℝ))) := by
          have hs0 := hh_deriv.tendsto_slope_zero_right
          simpa only [smul_eq_mul, inv_mul_eq_div] using hs0
        have heq : (fun ε : ℝ => (copMuSum H n * ((n : ℝ) ^ (-(1 + ε)) - ((n + 1 : ℕ) : ℝ) ^ (-(1 + ε))) -
            copMuSum H n * ((n : ℝ) ^ (-(1 : ℝ)) - ((n + 1 : ℕ) : ℝ) ^ (-(1 : ℝ)))) / ε) =
            fun ε : ℝ => copMuSum H n * ((hfun (1 + ε) - hfun 1) / ε) := by
          funext ε; dsimp only [hfun]; ring
        rw [heq]
        exact hsl.const_mul (copMuSum H n)
    · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ε hε n
      dsimp only [g_ε, dRpow]
      by_cases hn : n = 0
      · subst hn; simp
      · simp only [hn, ite_false]
        rw [Real.norm_eq_abs, ← mul_sub, mul_div_assoc, abs_mul]
        have hn1 : 1 ≤ n := by omega
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        have hbd := rpow_diff_slope_bound hn1 hε.1 hε.2.le
        calc |copMuSum H n| * |(((n : ℝ) ^ (-(1 + ε)) - ((n + 1 : ℕ) : ℝ) ^ (-(1 + ε))) -
              ((n : ℝ) ^ (-(1 : ℝ)) - ((n + 1 : ℕ) : ℝ) ^ (-(1 : ℝ)))) / ε|
            ≤ (B * (n : ℝ) ^ (4 / 5 : ℝ)) * (42 * (n : ℝ) ^ (-(19 / 10 : ℝ))) :=
              mul_le_mul (hS_bd n hn1) hbd (abs_nonneg _) (by positivity)
          _ = (42 * B) * ((n : ℝ) ^ (4 / 5 : ℝ) * (n : ℝ) ^ (-(19 / 10 : ℝ))) := by ring
          _ = (42 * B) * (n : ℝ) ^ (-(11 / 10 : ℝ)) := by rw [← Real.rpow_add hn_pos]; norm_num
  have hlim_rhs : Tendsto (fun ε : ℝ => ∑' n : ℕ, g_ε ε n) (𝓝[>] 0) (𝓝 ((H : ℝ) / (Nat.totient H : ℝ))) := by
    have hcont : ContinuousAt (fun ε : ℝ =>
        ((DirichletCharacter.LFunctionTrivChar₁ H (((1 + ε : ℝ) : ℂ)))⁻¹).re) 0 := by
      have h1 : ContinuousAt (fun s : ℂ => (DirichletCharacter.LFunctionTrivChar₁ H s)⁻¹) 1 :=
        (DirichletCharacter.differentiable_LFunctionTrivChar₁ H).continuous.continuousAt.inv₀
          (DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero H)
      have h2 : ContinuousAt (fun ε : ℝ => (((1 + ε : ℝ) : ℂ))) 0 :=
        (Complex.continuous_ofReal.comp (continuous_const.add continuous_id)).continuousAt
      have h10 : ContinuousAt (fun s : ℂ => (DirichletCharacter.LFunctionTrivChar₁ H s)⁻¹)
          (((1 + (0 : ℝ) : ℝ) : ℂ)) := by simpa using h1
      have h12 : ContinuousAt (fun ε : ℝ => (DirichletCharacter.LFunctionTrivChar₁ H (((1 + ε : ℝ) : ℂ)))⁻¹) 0 :=
        ContinuousAt.comp (f := fun ε : ℝ => (((1 + ε : ℝ) : ℂ))) h10 h2
      exact ContinuousAt.comp
        (f := fun ε : ℝ => (DirichletCharacter.LFunctionTrivChar₁ H (((1 + ε : ℝ) : ℂ)))⁻¹)
        Complex.continuous_re.continuousAt h12
    have hval0 : ((DirichletCharacter.LFunctionTrivChar₁ H (((1 + (0 : ℝ) : ℝ) : ℂ)))⁻¹).re =
        (H : ℝ) / (Nat.totient H : ℝ) := by
      have htriv : DirichletCharacter.LFunctionTrivChar₁ H 1 =
          (((Nat.totient H : ℝ) / (H : ℝ) : ℝ) : ℂ) := by
        simp only [DirichletCharacter.LFunctionTrivChar₁, Function.update_self]
        rw [totient_div_eq_prod (by omega : 0 < H), Complex.ofReal_prod]
        refine Finset.prod_congr rfl fun p _ => by simp [one_div]
      simp only [add_zero, Complex.ofReal_one, htriv, ← Complex.ofReal_inv, Complex.ofReal_re, inv_div]
    rw [← hval0]
    refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ε hε
    have htsum_eq : ∑' n : ℕ, g_ε ε n = (∑' n : ℕ, dRpow H (1 + ε) n) / ε := by
      dsimp only [g_ε]
      rw [tsum_div_const, (summable_dRpow hB hS_bd (by linarith [hε.1]) (by linarith [hε.2])).tsum_sub
        (summable_dRpow hB hS_bd (le_refl 1) (by norm_num)), tsum_dRpow_one_eq_zero hB hS_bd, sub_zero]
    rw [htsum_eq]
    have hL := congrArg (fun w : ℂ => (w / (ε : ℂ)).re) (copMu_LSeries_eq_qph (H := H) hε.1)
    rw [← Complex.ofReal_div, Complex.ofReal_re, tsum_copMu_eq_tsum_dRpow hB hS_bd hε.1 hε.2.le] at hL
    have hqph_div : GoldbachQuasiRh.qph (1 : DirichletCharacter ℂ H) (((1 + ε : ℝ) : ℂ)) / (ε : ℂ) =
        (DirichletCharacter.LFunctionTrivChar₁ H (((1 + ε : ℝ) : ℂ)))⁻¹ := by
      unfold GoldbachQuasiRh.qph
      simp only [ite_true]
      have hsub : (((1 + ε : ℝ) : ℂ)) - 1 = (ε : ℂ) := by push_cast; ring
      rw [hsub, div_div, mul_comm, ← div_div,
        div_self (Complex.ofReal_ne_zero.mpr hε.1.ne'), one_div]
    rw [hqph_div] at hL
    exact hL.symm
  exact tendsto_nhds_unique hlim_g hlim_rhs

/-- Under GRH, `|∑_{b ≤ X, b ⊥ H} μ(b) / b| ≤ C * H^(1/10000) * X^(-1/5)` and
`|(-∑_{b ≤ X, b ⊥ H} μ(b) log b / b) - H / φ(H)| ≤ C * H^(1/10000) * X^(-1/5) * (1 + log X)`. -/
theorem coprime_moebius_div_and_log_bounds (hGRH : GoldbachQuasiRh.q7f (1 / 2 : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (H X : ℕ), 1 ≤ H → 1 ≤ X →
      |∑ b ∈ Finset.Icc 1 X, if b.Coprime H then (μ b : ℝ) / (b : ℝ) else 0| ≤
        C * (H : ℝ) ^ (1 / 10000 : ℝ) * (X : ℝ) ^ (-(1 / 5 : ℝ)) ∧
      |(∑ b ∈ Finset.Icc 1 X, if b.Coprime H then -(μ b : ℝ) * Real.log (b : ℝ) / (b : ℝ) else 0) -
          (H : ℝ) / (Nat.totient H : ℝ)| ≤
        C * (H : ℝ) ^ (1 / 10000 : ℝ) * (X : ℝ) ^ (-(1 / 5 : ℝ)) * (1 + Real.log (X : ℝ)) := by
  obtain ⟨C₀, hC₀, hMu⟩ := abs_sum_moebius_coprime_le hGRH
  refine ⟨250 * C₀, by positivity, fun H X hH hX => ?_⟩
  have : NeZero H := ⟨by omega⟩
  let a := copMu H
  let S := copMuSum H
  let B : ℝ := C₀ * (H : ℝ) ^ (1 / 10000 : ℝ)
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  have hS_bd : ∀ k : ℕ, 1 ≤ k → |copMuSum H k| ≤ B * (k : ℝ) ^ (4 / 5 : ℝ) := by
    intro k hk
    have heq : copMuSum H k = ∑ n ∈ Finset.Icc 1 k, if n.Coprime H then (μ n : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
      simp [copMu, hn0]
    rw [heq]
    exact hMu H k hH hk
  let d_rpow := dRpow H
  let d_log := dLog H
  have hd_summable : ∀ s : ℝ, 1 ≤ s → s ≤ 2 → Summable (d_rpow s) := fun _ hs1 hs2 =>
    summable_dRpow hB_pos hS_bd hs1 hs2
  have htsum_d1_zero : ∑' n : ℕ, d_rpow 1 n = 0 := tsum_dRpow_one_eq_zero hB_pos hS_bd
  obtain ⟨hd_log_sum, htsum_dlog_eq⟩ := summable_dLog_and_tsum_eq hH hB_pos hS_bd
  -- Step C: Deduce finite-sum bounds at `X ≥ 1`
  constructor
  · -- First bound: `|∑_{b ≤ X, b ⊥ H} μ(b) / b| ≤ 250 * C₀ * H^(1/100) * X^(-1/5)`
    have hsum_eq : (∑ b ∈ Finset.Icc 1 X, if b.Coprime H then (μ b : ℝ) / (b : ℝ) else 0) =
        S X / (X : ℝ) + ∑ n ∈ Finset.Icc 1 (X - 1), d_rpow 1 n := by
      have h1 : (∑ b ∈ Finset.Icc 1 X, if b.Coprime H then (μ b : ℝ) / (b : ℝ) else 0) =
          ∑ b ∈ Finset.Icc 1 X, a b * (b : ℝ) ^ (-(1 : ℝ)) := by
        refine Finset.sum_congr rfl fun b hb => ?_
        have hb0 : b ≠ 0 := by have := (Finset.mem_Icc.mp hb).1; omega
        simp only [a, copMu, hb0, ite_false, Real.rpow_neg_one, ← div_eq_mul_inv]
        split_ifs <;> simp
      rw [h1, abel_sum_Icc a (fun b => (b : ℝ) ^ (-(1 : ℝ))) X, Real.rpow_neg_one, ← div_eq_mul_inv]
      congr 1
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
      simp only [d_rpow, dRpow, hn0, ite_false, copMuSum, a]
    have htail_d1 : |∑ n ∈ Finset.Icc 1 (X - 1), d_rpow 1 n| ≤ 12 * B * (X : ℝ) ^ (-(1 / 5 : ℝ)) := by
      -- Since `∑' n, d_rpow 1 n = 0`, the finite sum equals `- ∑_{n ≥ X} d_rpow 1 n`
      have hlim : Tendsto (fun Y : ℕ => ∑ n ∈ Finset.Icc 1 (Y - 1), d_rpow 1 n) atTop (𝓝 0) := by
        rw [← htsum_d1_zero]
        have h0 := (hd_summable 1 (le_refl 1) (by norm_num)).hasSum.tendsto_sum_nat
        refine h0.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop 1] with Y hY
        rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hY]
        simp only [d_rpow, dRpow, ite_true, zero_add]
        have hset : Finset.Ico 1 Y = Finset.Icc 1 (Y - 1) := by
          ext n; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
        rw [hset]
      have htail_le : ∀ Y : ℕ, X ≤ Y →
          |(∑ n ∈ Finset.Icc 1 (Y - 1), d_rpow 1 n) - (∑ n ∈ Finset.Icc 1 (X - 1), d_rpow 1 n)| ≤
            12 * B * (X : ℝ) ^ (-(1 / 5 : ℝ)) := by
        intro Y hXY
        have hsub : Finset.Icc 1 (Y - 1) = Finset.Icc 1 (X - 1) ∪ Finset.Ioc (X - 1) (Y - 1) := by
          ext n; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
        have hdisj : Disjoint (Finset.Icc 1 (X - 1)) (Finset.Ioc (X - 1) (Y - 1)) := by
          rw [Finset.disjoint_left]; intro n h1 h2
          simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
        rw [hsub, Finset.sum_union hdisj, add_sub_cancel_left]
        have hsplitX : ∑ n ∈ Finset.Ioc (X - 1) (Y - 1), |d_rpow 1 n| ≤
            (if X ≤ Y - 1 then |d_rpow 1 X| else 0) + ∑ n ∈ Finset.Ioc X (Y - 1), |d_rpow 1 n| := by
          by_cases hX1 : X ≤ Y - 1
          · rw [ite_eq_left hX1]
            have hset : Finset.Ioc (X - 1) (Y - 1) = insert X (Finset.Ioc X (Y - 1)) := by
              ext n; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
            have hnot : X ∉ Finset.Ioc X (Y - 1) := by simp
            rw [hset, Finset.sum_insert hnot]
          · rw [ite_eq_right hX1]
            have hemp : Finset.Ioc (X - 1) (Y - 1) = ∅ := Finset.Ioc_eq_empty (by omega)
            have hemp2 : Finset.Ioc X (Y - 1) = ∅ := Finset.Ioc_eq_empty (by omega)
            rw [hemp, hemp2]; simp
        have hpt : ∀ n : ℕ, 1 ≤ n → |d_rpow 1 n| ≤ 2 * B * (n : ℝ) ^ (-(6 / 5 : ℝ)) := by
          intro n hn
          dsimp only [d_rpow, dRpow]
          rw [ite_eq_right (by omega), abs_mul]
          have hdiff := rpow_neg_diff_bound hn (le_refl 1) (by norm_num)
          rw [abs_of_nonneg hdiff.1]
          have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
          calc |copMuSum H n| * ((n : ℝ) ^ (-(1 : ℝ)) - ((n + 1 : ℕ) : ℝ) ^ (-(1 : ℝ)))
              ≤ (B * (n : ℝ) ^ (4 / 5 : ℝ)) * (2 * (n : ℝ) ^ (-(2 : ℝ))) :=
                mul_le_mul (hS_bd n hn) hdiff.2 hdiff.1 (by positivity)
            _ = 2 * B * ((n : ℝ) ^ (4 / 5 : ℝ) * (n : ℝ) ^ (-(2 : ℝ))) := by ring
            _ = 2 * B * (n : ℝ) ^ (-(6 / 5 : ℝ)) := by rw [← Real.rpow_add hn_pos]; norm_num
        have hXterm : (if X ≤ Y - 1 then |d_rpow 1 X| else 0) ≤ 2 * B * (X : ℝ) ^ (-(1 / 5 : ℝ)) := by
          split_ifs
          · have h1 := hpt X hX
            have hpow : (X : ℝ) ^ (-(6 / 5 : ℝ)) ≤ (X : ℝ) ^ (-(1 / 5 : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX) (by norm_num)
            nlinarith
          · positivity
        have hrest : ∑ n ∈ Finset.Ioc X (Y - 1), |d_rpow 1 n| ≤ 10 * B * (X : ℝ) ^ (-(1 / 5 : ℝ)) := by
          calc ∑ n ∈ Finset.Ioc X (Y - 1), |d_rpow 1 n|
              ≤ ∑ n ∈ Finset.Ioc X (Y - 1), (2 * B) * (n : ℝ) ^ (-(1 + 1 / 5 : ℝ)) := by
                refine Finset.sum_le_sum fun n hn => ?_
                have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
                have := hpt n hn1; norm_num at this ⊢; exact this
            _ = (2 * B) * ∑ n ∈ Finset.Ioc X (Y - 1), (n : ℝ) ^ (-(1 + 1 / 5 : ℝ)) :=
                (Finset.mul_sum _ _ _).symm
            _ ≤ (2 * B) * ((1 / (1 / 5 : ℝ)) * (X : ℝ) ^ (-(1 / 5 : ℝ))) :=
                mul_le_mul_of_nonneg_left (sum_Ioc_rpow_neg_le (by norm_num) X (Y - 1) hX) (by positivity)
            _ = 10 * B * (X : ℝ) ^ (-(1 / 5 : ℝ)) := by ring
        calc |∑ n ∈ Finset.Ioc (X - 1) (Y - 1), d_rpow 1 n|
            ≤ ∑ n ∈ Finset.Ioc (X - 1) (Y - 1), |d_rpow 1 n| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ (if X ≤ Y - 1 then |d_rpow 1 X| else 0) + ∑ n ∈ Finset.Ioc X (Y - 1), |d_rpow 1 n| := hsplitX
          _ ≤ 2 * B * (X : ℝ) ^ (-(1 / 5 : ℝ)) + 10 * B * (X : ℝ) ^ (-(1 / 5 : ℝ)) := add_le_add hXterm hrest
          _ = 12 * B * (X : ℝ) ^ (-(1 / 5 : ℝ)) := by ring
      have hlim_abs : Tendsto (fun Y : ℕ =>
          |(∑ n ∈ Finset.Icc 1 (Y - 1), d_rpow 1 n) - (∑ n ∈ Finset.Icc 1 (X - 1), d_rpow 1 n)|)
          atTop (𝓝 |0 - ∑ n ∈ Finset.Icc 1 (X - 1), d_rpow 1 n|) :=
        (hlim.sub_const _).abs
      rw [zero_sub, abs_neg] at hlim_abs
      exact le_of_tendsto hlim_abs (Filter.eventually_ge_atTop X |>.mono htail_le)
    have hSX : |S X / (X : ℝ)| ≤ B * (X : ℝ) ^ (-(1 / 5 : ℝ)) := by
      have hXpos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [abs_div, abs_of_pos hXpos]
      calc |S X| / (X : ℝ) ≤ (B * (X : ℝ) ^ (4 / 5 : ℝ)) / (X : ℝ) :=
            div_le_div_of_nonneg_right (hS_bd X hX) hXpos.le
        _ = B * ((X : ℝ) ^ (4 / 5 : ℝ) / (X : ℝ) ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
        _ = B * (X : ℝ) ^ (-(1 / 5 : ℝ)) := by rw [← Real.rpow_sub hXpos]; norm_num
    rw [hsum_eq]
    calc |S X / (X : ℝ) + ∑ n ∈ Finset.Icc 1 (X - 1), d_rpow 1 n|
        ≤ |S X / (X : ℝ)| + |∑ n ∈ Finset.Icc 1 (X - 1), d_rpow 1 n| := abs_add_le _ _
      _ ≤ B * (X : ℝ) ^ (-(1 / 5 : ℝ)) + 12 * B * (X : ℝ) ^ (-(1 / 5 : ℝ)) := add_le_add hSX htail_d1
      _ = 13 * B * (X : ℝ) ^ (-(1 / 5 : ℝ)) := by ring
      _ ≤ 250 * C₀ * (H : ℝ) ^ (1 / 10000 : ℝ) * (X : ℝ) ^ (-(1 / 5 : ℝ)) := by
          dsimp only [B]; nlinarith [Real.rpow_nonneg (Nat.cast_nonneg X) (-(1 / 5 : ℝ))]
  · -- Second bound: `|(-∑_{b ≤ X, b ⊥ H} μ(b) log b / b) - H / φ(H)| ≤ 250 * C₀ * H^(1/100) * X^(-1/5) * (1 + log X)`
    have hsum_eq : (∑ b ∈ Finset.Icc 1 X, if b.Coprime H then -(μ b : ℝ) * Real.log (b : ℝ) / (b : ℝ) else 0) =
        -(S X * (Real.log (X : ℝ) / (X : ℝ))) + ∑ n ∈ Finset.Icc 1 (X - 1), d_log n := by
      have h1 : (∑ b ∈ Finset.Icc 1 X, if b.Coprime H then -(μ b : ℝ) * Real.log (b : ℝ) / (b : ℝ) else 0) =
          ∑ b ∈ Finset.Icc 1 X, a b * (-(Real.log (b : ℝ) / (b : ℝ))) := by
        refine Finset.sum_congr rfl fun b hb => ?_
        have hb0 : b ≠ 0 := by have := (Finset.mem_Icc.mp hb).1; omega
        simp only [a, copMu, hb0, ite_false]
        split_ifs <;> ring
      rw [h1, abel_sum_Icc a (fun b => -(Real.log (b : ℝ) / (b : ℝ))) X]
      have hfirst : S X * -(Real.log (X : ℝ) / (X : ℝ)) = -(S X * (Real.log (X : ℝ) / (X : ℝ))) := by ring
      rw [show (∑ k ∈ Finset.Icc 1 X, a k) = S X from rfl, hfirst]
      congr 1
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
      simp only [d_log, dLog, hn0, ite_false, copMuSum, a]
      ring
    -- Elementary bound on `|d_log n|` for `n ≥ X` using `1 + log n ≤ 2 * (1 + log X) * (n / X)^(1/20)`?
    -- Even simpler: for `n ≥ 1`, `|log(n+1)/(n+1) - log n / n| ≤ (1 + log(n+1)) / n^2`!
    -- Wait: for `n ≥ X`, `1 + log(n+1) ≤ (1 + log X) + log(n/X + 1) ≤ (1 + log X) + 20 * (n/X)^(1/20)`?
    -- Actually `log((n+1)/X) ≤ log(2 * n / X) ≤ 10 * (2 * n / X)^(1/10) ≤ 20 * (n/X)^(1/10)`!
    -- So `1 + log(n+1) ≤ (1 + log X) + 20 * (n/X)^(1/10) ≤ 21 * (1 + log X) * (n/X)^(1/10)`!
    -- Multiplying by `|S n| / n^2 ≤ B * n^(-6/5)` gives `21 * B * (1 + log X) * X^(-1/10) * n^(-11/10)`!
    -- Summing `n^(-11/10)` over `n > X` gives `10 * X^(-1/10)`!
    -- Product: `21 * 10 * X^(-1/10) * X^(-1/10) = 210 * X^(-1/5)`!!
    have hlog_step : ∀ n : ℕ, 1 ≤ n →
        |Real.log ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) / (n : ℝ)| ≤
          (1 + Real.log ((n + 1 : ℕ) : ℝ)) / (n : ℝ) ^ 2 := by
      intro n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      let ψ : ℝ → ℝ := fun t => Real.log t / t
      let ψ' : ℝ → ℝ := fun t => (1 - Real.log t) / t ^ 2
      have hderiv : ∀ t ∈ Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ), HasDerivAt ψ (ψ' t) t := by
        intro t ht
        have ht_pos : 0 < t := lt_of_lt_of_le hn_pos ht.1
        have h1 := (Real.hasDerivAt_log ht_pos.ne').fun_div (hasDerivAt_id' t) ht_pos.ne'
        have hder : (t⁻¹ * t - Real.log t * 1) / t ^ 2 = ψ' t := by
          dsimp only [ψ']; field_simp [ht_pos.ne']
        rwa [hder] at h1
      obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope ψ ψ'
        (show (n : ℝ) < ((n + 1 : ℕ) : ℝ) by exact_mod_cast Nat.lt_succ_self n)
        (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
        (fun t ht => hderiv t (Set.Ioo_subset_Icc_self ht))
      have hdiff1 : ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 := by push_cast; ring
      rw [hdiff1, div_one] at hceq
      change |ψ ((n + 1 : ℕ) : ℝ) - ψ (n : ℝ)| ≤ _
      rw [← hceq]
      dsimp only [ψ']
      have hc_pos : 0 < c := lt_trans hn_pos hc.1
      have hlog_nn : 0 ≤ Real.log c := Real.log_nonneg (le_trans (by exact_mod_cast hn) hc.1.le)
      have hlog_le : Real.log c ≤ Real.log ((n + 1 : ℕ) : ℝ) := Real.log_le_log hc_pos hc.2.le
      rw [abs_div, abs_of_pos (sq_pos_of_pos hc_pos)]
      have hnum : |1 - Real.log c| ≤ 1 + Real.log ((n + 1 : ℕ) : ℝ) := by
        rw [abs_le]; constructor <;> linarith
      have hden : (n : ℝ) ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ hn_pos.le hc.1.le 2
      exact (div_le_div_of_nonneg_right hnum (sq_nonneg c)).trans
        (div_le_div_of_nonneg_left (by linarith) (sq_pos_of_pos hn_pos) hden)
    have hdlog_pt : ∀ n : ℕ, X ≤ n →
        |d_log n| ≤ 21 * B * (1 + Real.log (X : ℝ)) * (X : ℝ) ^ (-(1 / 10 : ℝ)) * (n : ℝ) ^ (-(11 / 10 : ℝ)) := by
      intro n hnX
      have hn1 : 1 ≤ n := le_trans hX hnX
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
      dsimp only [d_log, dLog]
      rw [ite_eq_right (by omega), abs_mul]
      have h1 : 1 + Real.log ((n + 1 : ℕ) : ℝ) ≤
          21 * (1 + Real.log (X : ℝ)) * ((n : ℝ) / (X : ℝ)) ^ (1 / 10 : ℝ) := by
        have hratio_ge1 : (1 : ℝ) ≤ (n : ℝ) / (X : ℝ) := (one_le_div hX_pos).mpr (by exact_mod_cast hnX)
        have h2ratio : ((n + 1 : ℕ) : ℝ) ≤ (X : ℝ) * (2 * ((n : ℝ) / (X : ℝ))) := by
          have : (X : ℝ) * (2 * ((n : ℝ) / (X : ℝ))) = 2 * (n : ℝ) := by field_simp [hX_pos.ne']
          rw [this]; push_cast; linarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn1]
        have hlog_split : Real.log ((n + 1 : ℕ) : ℝ) ≤ Real.log (X : ℝ) + Real.log (2 * ((n : ℝ) / (X : ℝ))) := by
          calc Real.log ((n + 1 : ℕ) : ℝ) ≤ Real.log ((X : ℝ) * (2 * ((n : ℝ) / (X : ℝ)))) :=
                Real.log_le_log (Nat.cast_pos.mpr (Nat.succ_pos n)) h2ratio
            _ = Real.log (X : ℝ) + Real.log (2 * ((n : ℝ) / (X : ℝ))) :=
                Real.log_mul hX_pos.ne' (by positivity)
        have hlog_r : Real.log (2 * ((n : ℝ) / (X : ℝ))) ≤ 20 * ((n : ℝ) / (X : ℝ)) ^ (1 / 10 : ℝ) := by
          have ha := Real.log_le_rpow_div (show 0 ≤ 2 * ((n : ℝ) / (X : ℝ)) by positivity)
            (show (0 : ℝ) < 1 / 10 by norm_num)
          rw [Real.mul_rpow (by norm_num) (by positivity)] at ha
          have h2p : (2 : ℝ) ^ (1 / 10 : ℝ) ≤ 2 := by
            calc (2 : ℝ) ^ (1 / 10 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 2 := Real.rpow_one 2
          nlinarith [Real.rpow_nonneg (show 0 ≤ (n : ℝ) / (X : ℝ) by positivity) (1 / 10 : ℝ)]
        have hpow_ge1 : (1 : ℝ) ≤ ((n : ℝ) / (X : ℝ)) ^ (1 / 10 : ℝ) :=
          Real.one_le_rpow hratio_ge1 (by norm_num)
        have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast hX)
        nlinarith
      have hpow_div : ((n : ℝ) / (X : ℝ)) ^ (1 / 10 : ℝ) = (n : ℝ) ^ (1 / 10 : ℝ) * (X : ℝ) ^ (-(1 / 10 : ℝ)) := by
        rw [Real.div_rpow hn_pos.le hX_pos.le, Real.rpow_neg hX_pos.le, div_eq_mul_inv]
      have hcomb_n : (n : ℝ) ^ (4 / 5 : ℝ) * (n : ℝ) ^ (1 / 10 : ℝ) / (n : ℝ) ^ 2 = (n : ℝ) ^ (-(11 / 10 : ℝ)) := by
        rw [← Real.rpow_add hn_pos, ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_sub hn_pos]; norm_num
      calc |copMuSum H n| * |Real.log ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) / (n : ℝ)|
          ≤ (B * (n : ℝ) ^ (4 / 5 : ℝ)) * ((1 + Real.log ((n + 1 : ℕ) : ℝ)) / (n : ℝ) ^ 2) :=
            mul_le_mul (hS_bd n hn1) (hlog_step n hn1) (abs_nonneg _) (by positivity)
        _ ≤ (B * (n : ℝ) ^ (4 / 5 : ℝ)) *
              ((21 * (1 + Real.log (X : ℝ)) * ((n : ℝ) / (X : ℝ)) ^ (1 / 10 : ℝ)) / (n : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1 (sq_nonneg _)) (by positivity)
        _ = 21 * B * (1 + Real.log (X : ℝ)) * (X : ℝ) ^ (-(1 / 10 : ℝ)) *
              ((n : ℝ) ^ (4 / 5 : ℝ) * (n : ℝ) ^ (1 / 10 : ℝ) / (n : ℝ) ^ 2) := by
            rw [hpow_div]; ring
        _ = 21 * B * (1 + Real.log (X : ℝ)) * (X : ℝ) ^ (-(1 / 10 : ℝ)) * (n : ℝ) ^ (-(11 / 10 : ℝ)) := by
            rw [hcomb_n]
    have htail_dlog : |(∑ n ∈ Finset.Icc 1 (X - 1), d_log n) - (H : ℝ) / (Nat.totient H : ℝ)| ≤
        231 * B * (X : ℝ) ^ (-(1 / 5 : ℝ)) * (1 + Real.log (X : ℝ)) := by
      have hlim : Tendsto (fun Y : ℕ => ∑ n ∈ Finset.Icc 1 (Y - 1), d_log n) atTop
          (𝓝 ((H : ℝ) / (Nat.totient H : ℝ))) := by
        rw [← htsum_dlog_eq]
        have h0 := hd_log_sum.hasSum.tendsto_sum_nat
        refine h0.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop 1] with Y hY
        rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hY]
        simp only [d_log, dLog, ite_true, zero_add]
        have hset : Finset.Ico 1 Y = Finset.Icc 1 (Y - 1) := by
          ext n; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
        rw [hset]
      have htail_le : ∀ Y : ℕ, X ≤ Y →
          |(∑ n ∈ Finset.Icc 1 (Y - 1), d_log n) - (∑ n ∈ Finset.Icc 1 (X - 1), d_log n)| ≤
            231 * B * (X : ℝ) ^ (-(1 / 5 : ℝ)) * (1 + Real.log (X : ℝ)) := by
        intro Y hXY
        have hsub : Finset.Icc 1 (Y - 1) = Finset.Icc 1 (X - 1) ∪ Finset.Ioc (X - 1) (Y - 1) := by
          ext n; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
        have hdisj : Disjoint (Finset.Icc 1 (X - 1)) (Finset.Ioc (X - 1) (Y - 1)) := by
          rw [Finset.disjoint_left]; intro n h1 h2
          simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
        rw [hsub, Finset.sum_union hdisj, add_sub_cancel_left]
        have hsplitX : ∑ n ∈ Finset.Ioc (X - 1) (Y - 1), |d_log n| ≤
            (if X ≤ Y - 1 then |d_log X| else 0) + ∑ n ∈ Finset.Ioc X (Y - 1), |d_log n| := by
          by_cases hX1 : X ≤ Y - 1
          · rw [ite_eq_left hX1]
            have hset : Finset.Ioc (X - 1) (Y - 1) = insert X (Finset.Ioc X (Y - 1)) := by
              ext n; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
            have hnot : X ∉ Finset.Ioc X (Y - 1) := by simp
            rw [hset, Finset.sum_insert hnot]
          · rw [ite_eq_right hX1]
            have hemp : Finset.Ioc (X - 1) (Y - 1) = ∅ := Finset.Ioc_eq_empty (by omega)
            have hemp2 : Finset.Ioc X (Y - 1) = ∅ := Finset.Ioc_eq_empty (by omega)
            rw [hemp, hemp2]; simp
        have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
        have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast hX)
        have hX10 : (X : ℝ) ^ (-(1 / 10 : ℝ)) * (X : ℝ) ^ (-(1 / 10 : ℝ)) = (X : ℝ) ^ (-(1 / 5 : ℝ)) := by
          rw [← Real.rpow_add hX_pos]; norm_num
        have hXterm : (if X ≤ Y - 1 then |d_log X| else 0) ≤
            21 * B * (X : ℝ) ^ (-(1 / 5 : ℝ)) * (1 + Real.log (X : ℝ)) := by
          split_ifs
          · have h1 := hdlog_pt X (le_refl X)
            have hpow : (X : ℝ) ^ (-(11 / 10 : ℝ)) ≤ (X : ℝ) ^ (-(1 / 10 : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX) (by norm_num)
            calc |d_log X| ≤ 21 * B * (1 + Real.log (X : ℝ)) * (X : ℝ) ^ (-(1 / 10 : ℝ)) *
                  (X : ℝ) ^ (-(11 / 10 : ℝ)) := h1
              _ ≤ 21 * B * (1 + Real.log (X : ℝ)) * (X : ℝ) ^ (-(1 / 10 : ℝ)) *
                  (X : ℝ) ^ (-(1 / 10 : ℝ)) := mul_le_mul_of_nonneg_left hpow (by positivity)
              _ = 21 * B * ((X : ℝ) ^ (-(1 / 10 : ℝ)) * (X : ℝ) ^ (-(1 / 10 : ℝ))) *
                  (1 + Real.log (X : ℝ)) := by ring
              _ = 21 * B * (X : ℝ) ^ (-(1 / 5 : ℝ)) * (1 + Real.log (X : ℝ)) := by rw [hX10]
          · positivity
        have hrest : ∑ n ∈ Finset.Ioc X (Y - 1), |d_log n| ≤
            210 * B * (X : ℝ) ^ (-(1 / 5 : ℝ)) * (1 + Real.log (X : ℝ)) := by
          let K_c : ℝ := 21 * B * (1 + Real.log (X : ℝ)) * (X : ℝ) ^ (-(1 / 10 : ℝ))
          calc ∑ n ∈ Finset.Ioc X (Y - 1), |d_log n|
              ≤ ∑ n ∈ Finset.Ioc X (Y - 1), K_c * (n : ℝ) ^ (-(1 + 1 / 10 : ℝ)) := by
                refine Finset.sum_le_sum fun n hn => ?_
                have hnX : X ≤ n := (Finset.mem_Ioc.mp hn).1.le
                have := hdlog_pt n hnX; norm_num at this ⊢; exact this
            _ = K_c * ∑ n ∈ Finset.Ioc X (Y - 1), (n : ℝ) ^ (-(1 + 1 / 10 : ℝ)) :=
                (Finset.mul_sum _ _ _).symm
            _ ≤ K_c * ((1 / (1 / 10 : ℝ)) * (X : ℝ) ^ (-(1 / 10 : ℝ))) :=
                mul_le_mul_of_nonneg_left (sum_Ioc_rpow_neg_le (by norm_num) X (Y - 1) hX) (by dsimp only [K_c]; positivity)
            _ = 210 * B * ((X : ℝ) ^ (-(1 / 10 : ℝ)) * (X : ℝ) ^ (-(1 / 10 : ℝ))) *
                  (1 + Real.log (X : ℝ)) := by dsimp only [K_c]; ring
            _ = 210 * B * (X : ℝ) ^ (-(1 / 5 : ℝ)) * (1 + Real.log (X : ℝ)) := by rw [hX10]
        calc |∑ n ∈ Finset.Ioc (X - 1) (Y - 1), d_log n|
            ≤ ∑ n ∈ Finset.Ioc (X - 1) (Y - 1), |d_log n| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ (if X ≤ Y - 1 then |d_log X| else 0) + ∑ n ∈ Finset.Ioc X (Y - 1), |d_log n| := hsplitX
          _ ≤ 21 * B * (X : ℝ) ^ (-(1 / 5 : ℝ)) * (1 + Real.log (X : ℝ)) +
                210 * B * (X : ℝ) ^ (-(1 / 5 : ℝ)) * (1 + Real.log (X : ℝ)) := add_le_add hXterm hrest
          _ = 231 * B * (X : ℝ) ^ (-(1 / 5 : ℝ)) * (1 + Real.log (X : ℝ)) := by ring
      have hlim_abs : Tendsto (fun Y : ℕ =>
          |(∑ n ∈ Finset.Icc 1 (Y - 1), d_log n) - (∑ n ∈ Finset.Icc 1 (X - 1), d_log n)|)
          atTop (𝓝 |(H : ℝ) / (Nat.totient H : ℝ) - ∑ n ∈ Finset.Icc 1 (X - 1), d_log n|) :=
        (hlim.sub_const _).abs
      rw [abs_sub_comm] at hlim_abs
      exact le_of_tendsto hlim_abs (Filter.eventually_ge_atTop X |>.mono htail_le)
    have hSX : |-(S X * (Real.log (X : ℝ) / (X : ℝ)))| ≤
        B * (X : ℝ) ^ (-(1 / 5 : ℝ)) * (1 + Real.log (X : ℝ)) := by
      have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast hX)
      rw [abs_neg, abs_mul, abs_div, abs_of_nonneg hlogX_nn, abs_of_pos hX_pos]
      calc |S X| * (Real.log (X : ℝ) / (X : ℝ))
          ≤ (B * (X : ℝ) ^ (4 / 5 : ℝ)) * ((1 + Real.log (X : ℝ)) / (X : ℝ)) :=
            mul_le_mul (hS_bd X hX) (div_le_div_of_nonneg_right (by linarith) hX_pos.le)
              (div_nonneg hlogX_nn hX_pos.le) (by positivity)
        _ = B * ((X : ℝ) ^ (4 / 5 : ℝ) / (X : ℝ) ^ (1 : ℝ)) * (1 + Real.log (X : ℝ)) := by
            rw [Real.rpow_one]; ring
        _ = B * (X : ℝ) ^ (-(1 / 5 : ℝ)) * (1 + Real.log (X : ℝ)) := by
            rw [← Real.rpow_sub hX_pos]; norm_num
    rw [hsum_eq]
    have hrearr : -(S X * (Real.log (X : ℝ) / (X : ℝ))) + (∑ n ∈ Finset.Icc 1 (X - 1), d_log n) -
        (H : ℝ) / (Nat.totient H : ℝ) =
        -(S X * (Real.log (X : ℝ) / (X : ℝ))) +
          ((∑ n ∈ Finset.Icc 1 (X - 1), d_log n) - (H : ℝ) / (Nat.totient H : ℝ)) := by ring
    rw [hrearr]
    have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast hX)
    calc |-(S X * (Real.log (X : ℝ) / (X : ℝ))) +
            ((∑ n ∈ Finset.Icc 1 (X - 1), d_log n) - (H : ℝ) / (Nat.totient H : ℝ))|
        ≤ |-(S X * (Real.log (X : ℝ) / (X : ℝ)))| +
            |(∑ n ∈ Finset.Icc 1 (X - 1), d_log n) - (H : ℝ) / (Nat.totient H : ℝ)| := abs_add_le _ _
      _ ≤ B * (X : ℝ) ^ (-(1 / 5 : ℝ)) * (1 + Real.log (X : ℝ)) +
            231 * B * (X : ℝ) ^ (-(1 / 5 : ℝ)) * (1 + Real.log (X : ℝ)) := add_le_add hSX htail_dlog
      _ = 232 * B * (X : ℝ) ^ (-(1 / 5 : ℝ)) * (1 + Real.log (X : ℝ)) := by ring
      _ ≤ 250 * C₀ * (H : ℝ) ^ (1 / 10000 : ℝ) * (X : ℝ) ^ (-(1 / 5 : ℝ)) * (1 + Real.log (X : ℝ)) := by
          dsimp only [B]
          have hpos : 0 ≤ C₀ * (H : ℝ) ^ (1 / 10000 : ℝ) * (X : ℝ) ^ (-(1 / 5 : ℝ)) * (1 + Real.log (X : ℝ)) := by
            positivity
          nlinarith

end

end KcOmegaTargetModmV2.PrincipalMuPhi
