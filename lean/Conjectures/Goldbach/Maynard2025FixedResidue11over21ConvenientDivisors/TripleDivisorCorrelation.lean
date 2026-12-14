import Mathlib
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.TripleDivisorFSum
import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.BirchBound
import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.PrimeCubic
import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.TauZero
import Conjectures.Goldbach.WeakChen17693SmallFactorTail.Dispersion.SmoothPoisson
import Conjectures.Goldbach.WeakChen17693SmallFactorTail.ExceptionalModuli
















namespace Conjectures.Goldbach.Maynard11over21.TripleDivisor

open Finset
open scoped BigOperators ComplexConjugate Classical

noncomputable section




lemma eC_div_eq_eZMod {q : ℕ} [NeZero q] (m : ℤ) :
    SwitchSqrt.eC ((m : ℝ) / (q : ℝ)) = eZMod (m : ZMod q) := by
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  set r : ℕ := (m : ZMod q).val
  have hrm : (r : ZMod q) = (m : ZMod q) := by
    simp [r]
  have hdvd : (q : ℤ) ∣ (m - (r : ℤ)) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hrm, sub_self]
  obtain ⟨t, ht⟩ := hdvd
  have hdiv : (m : ℝ) / (q : ℝ) = ((r : ℕ) : ℝ) / (q : ℝ) + (t : ℝ) := by
    have htr : (m : ℝ) - ((r : ℕ) : ℝ) = (q : ℝ) * (t : ℝ) := by exact_mod_cast ht
    field_simp [hq0]
    linarith
  rw [hdiv, SwitchSqrt.eC_add]
  have het : SwitchSqrt.eC (t : ℝ) = 1 := by
    unfold SwitchSqrt.eC
    have hmul : (((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I) =
        (t : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      ring
    rw [hmul, Complex.exp_int_mul_two_pi_mul_I]
  rw [het, mul_one, eZMod_eq_exp]
  unfold SwitchSqrt.eC
  congr 1
  push_cast [r]
  ring


lemma two_pow_omega_le_divisors_card {q : ℕ} (hq : q ≠ 0) :
    2 ^ q.primeFactors.card ≤ q.divisors.card := by
  rw [← Finset.card_powerset]
  refine Finset.card_le_card_of_injOn (fun S : Finset ℕ => ∏ p ∈ S, p) ?_ ?_
  · intro S hS
    have hsub : S ⊆ q.primeFactors := Finset.mem_powerset.mp hS
    refine Nat.mem_divisors.mpr ⟨?_, hq⟩
    exact (Finset.prod_dvd_prod_of_subset S q.primeFactors id hsub).trans
      (Nat.prod_primeFactors_dvd q)
  · intro S hS T hT heq
    dsimp only at heq
    have hS' : ∀ p ∈ S, p.Prime := fun p hp =>
      (Nat.mem_primeFactors.mp (Finset.mem_powerset.mp hS hp)).1
    have hT' : ∀ p ∈ T, p.Prime := fun p hp =>
      (Nat.mem_primeFactors.mp (Finset.mem_powerset.mp hT hp)).1
    rw [← Nat.primeFactors_prod hS', ← Nat.primeFactors_prod hT', heq]


lemma pow_omega_le_rpow {B : ℝ} {k : ℕ} (hB0 : 0 ≤ B) (hBk : B ≤ (2 : ℝ) ^ k)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, 1 ≤ q → B ^ q.primeFactors.card ≤ C * (q : ℝ) ^ ε := by
  obtain ⟨C, hC, hdiv⟩ := ExceptionalModuli.divisors_card_pow_le_rpow k hε
  refine ⟨C, hC, fun q hq => ?_⟩
  have h2 : ((2 ^ q.primeFactors.card : ℕ) : ℝ) ≤ (q.divisors.card : ℝ) := by
    exact_mod_cast two_pow_omega_le_divisors_card (by omega)
  calc
    B ^ q.primeFactors.card ≤ ((2 : ℝ) ^ k) ^ q.primeFactors.card :=
      pow_le_pow_left₀ hB0 hBk _
    _ = ((2 : ℝ) ^ q.primeFactors.card) ^ k := by rw [← pow_mul, mul_comm, pow_mul]
    _ = (((2 ^ q.primeFactors.card : ℕ) : ℝ)) ^ k := by norm_cast
    _ ≤ (q.divisors.card : ℝ) ^ k := pow_le_pow_left₀ (by positivity) h2 k
    _ ≤ C * (q : ℝ) ^ ε := hdiv q hq



lemma K3sum_eq_Dwork_K3 {q : ℕ} [NeZero q] (t : ZMod q) :
    K3sum t = Dwork.Tau.K3 t := rfl


theorem norm_Kl3_prime {p : ℕ} [Fact p.Prime] (u : (ZMod p)ˣ) :
    ‖Kl3 (u : ZMod p)‖ ≤ 3 := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  unfold Kl3
  rw [K3sum_eq_Dwork_K3, norm_mul, norm_inv, Complex.norm_natCast]
  calc
    (p : ℝ)⁻¹ * ‖Dwork.Tau.K3 (u : ZMod p)‖ ≤ (p : ℝ)⁻¹ * (3 * (p : ℝ)) :=
      mul_le_mul_of_nonneg_left (Dwork.Tau.point_prime (u : ZMod p) u.isUnit) (by positivity)
    _ = 3 := by field_simp [hp.ne']


theorem norm_Kl3_sqfree {q : ℕ} [NeZero q] (hsq : Squarefree q) {a : ZMod q} (ha : IsUnit a) :
    ‖Kl3 a‖ ≤ 3 ^ q.primeFactors.card :=
  norm_Kl3_sqfree_of_prime (fun _ _ u => norm_Kl3_prime u) hsq ha


theorem norm_Kl3_sqfree_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q], Squarefree q →
      ∀ (a : ZMod q), IsUnit a → ‖Kl3 a‖ ≤ C * (q : ℝ) ^ ε := by
  obtain ⟨C, hC, hpow⟩ := pow_omega_le_rpow (B := 3) (k := 2) (by norm_num) (by norm_num) hε
  refine ⟨C, hC, fun q _ hsq a ha => ?_⟩
  exact (norm_Kl3_sqfree hsq ha).trans (hpow q (NeZero.pos q))

private lemma kl3_corr_eq_inv_sq_Dwork_S {q : ℕ} [NeZero q] (k t₁ t₂ : ZMod q) :
    (∑ h : (ZMod q)ˣ, eZMod (k * (h : ZMod q)) * Kl3 (t₁ * (h : ZMod q)) *
      conj (Kl3 (t₂ * (h : ZMod q)))) =
    ((q : ℂ) ^ 2)⁻¹ * Dwork.Tau.S k t₁ t₂ := by
  unfold Kl3 Dwork.Tau.S
  rw [mul_sum]
  refine sum_congr rfl fun h _ => ?_
  rw [K3sum_eq_Dwork_K3, K3sum_eq_Dwork_K3, map_mul, map_inv₀, Complex.conj_natCast]
  change eZMod (k * (h : ZMod q)) * ((q : ℂ)⁻¹ * Dwork.Tau.K3 (t₁ * (h : ZMod q))) *
      ((q : ℂ)⁻¹ * conj (Dwork.Tau.K3 (t₂ * (h : ZMod q)))) =
    ((q : ℂ) ^ 2)⁻¹ * (eZMod (k * (h : ZMod q)) * Dwork.Tau.K3 (t₁ * (h : ZMod q)) *
      conj (Dwork.Tau.K3 (t₂ * (h : ZMod q))))
  ring


theorem norm_kl3_corr_prime_birch (p : ℕ) [Fact p.Prime] (k t₁ t₂ : ZMod p)
    (hk : k ≠ 0) (ht₁ : IsUnit t₁) (ht₂ : IsUnit t₂) :
    ‖∑ h : (ZMod p)ˣ, eZMod (k * (h : ZMod p)) * Kl3 (t₁ * (h : ZMod p)) *
      conj (Kl3 (t₂ * (h : ZMod p)))‖ ≤ (10 ^ 8 : ℝ) * Real.sqrt (p : ℝ) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  rw [kl3_corr_eq_inv_sq_Dwork_S, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
  obtain ⟨u_k, rfl⟩ := isUnit_iff_ne_zero.mpr hk
  obtain ⟨u₁, rfl⟩ := ht₁
  obtain ⟨u₂, rfl⟩ := ht₂
  rw [Dwork.Tau.corr_eq_B u_k u₁ u₂]
  have hb := Dwork.Birch.norm_B_bound p (u₁ * u_k⁻¹) (-(u₂ * u_k⁻¹))
  calc
    ((p : ℝ) ^ 2)⁻¹ * ‖Dwork.Birch.B ZMod.stdAddChar (u₁ * u_k⁻¹) (-(u₂ * u_k⁻¹))‖
      ≤ ((p : ℝ) ^ 2)⁻¹ * ((10 ^ 8 : ℝ) * (p : ℝ) ^ (5 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ = (10 ^ 8 : ℝ) * Real.sqrt (p : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      have hpow : ((p : ℝ) ^ 2)⁻¹ * (p : ℝ) ^ (5 / 2 : ℝ) = (p : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_natCast (p : ℝ) 2, ← Real.rpow_neg hp.le, ← Real.rpow_add hp]
        norm_num
      linarith [show ((p : ℝ) ^ 2)⁻¹ * ((10 ^ 8 : ℝ) * (p : ℝ) ^ (5 / 2 : ℝ)) =
          (10 ^ 8 : ℝ) * (((p : ℝ) ^ 2)⁻¹ * (p : ℝ) ^ (5 / 2 : ℝ)) by ring,
        congrArg ((10 ^ 8 : ℝ) * ·) hpow]

private lemma norm_Dwork_S_zero_prime {p : ℕ} [Fact p.Prime]
    (t₁ t₂ : ZMod p) (ht₁ : IsUnit t₁) (ht₂ : IsUnit t₂) :
    ‖Dwork.Tau.S 0 t₁ t₂‖ ≤ 2 * (p : ℝ) ^ 2 * ((t₁ - t₂).val.gcd p : ℝ) := by
  have haux : ∀ (q : ℕ) [NeZero q], p = q →
      (∀ (a b : ZMod q), IsUnit a → IsUnit b →
        ‖Dwork.Tau.S 0 a b‖ ≤ 2 * (q : ℝ) ^ 2 * ((a - b).val.gcd q : ℝ)) →
      ‖Dwork.Tau.S 0 t₁ t₂‖ ≤ 2 * (p : ℝ) ^ 2 * ((t₁ - t₂).val.gcd p : ℝ) := by
    intro q _ hq h
    subst hq
    exact h t₁ t₂ ht₁ ht₂
  exact haux (p ^ 1) (pow_one p).symm (Dwork.Tau.S_zero_bound p 1 le_rfl)


theorem norm_kl3_corr_prime_zero (p : ℕ) [Fact p.Prime] (t₁ t₂ : ZMod p)
    (ht₁ : IsUnit t₁) (ht₂ : IsUnit t₂) :
    ‖∑ h : (ZMod p)ˣ, Kl3 (t₁ * (h : ZMod p)) * conj (Kl3 (t₂ * (h : ZMod p)))‖ ≤
      2 * ((t₁ - t₂).val.gcd p : ℝ) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have h0 : (∑ h : (ZMod p)ˣ, Kl3 (t₁ * (h : ZMod p)) * conj (Kl3 (t₂ * (h : ZMod p)))) =
      ((p : ℂ) ^ 2)⁻¹ * Dwork.Tau.S 0 t₁ t₂ := by
    simpa only [zero_mul, eZMod_zero, one_mul] using kl3_corr_eq_inv_sq_Dwork_S (0 : ZMod p) t₁ t₂
  rw [h0, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
  calc
    ((p : ℝ) ^ 2)⁻¹ * ‖Dwork.Tau.S 0 t₁ t₂‖
      ≤ ((p : ℝ) ^ 2)⁻¹ * (2 * (p : ℝ) ^ 2 * ((t₁ - t₂).val.gcd p : ℝ)) :=
        mul_le_mul_of_nonneg_left (norm_Dwork_S_zero_prime t₁ t₂ ht₁ ht₂) (by positivity)
    _ = 2 * ((t₁ - t₂).val.gcd p : ℝ) := by field_simp [hp.ne']


theorem norm_kl3CorrComplete_sqfree
    {s r₁ r₂ : ℕ} [NeZero s] [NeZero r₁] [NeZero r₂]
    [NeZero (r₁ * s)] [NeZero (r₂ * s)] [NeZero (Nat.lcm r₁ r₂ * s)]
    (hs : Squarefree s) (hr₁ : Squarefree r₁) (hr₂ : Squarefree r₂)
    (hsr₁ : Nat.Coprime s r₁) (hsr₂ : Nat.Coprime s r₂)
    (a₁ a₂ k : ℤ) (ha₁ : Nat.Coprime a₁.natAbs (r₁ * s)) (ha₂ : Nat.Coprime a₂.natAbs (r₂ * s)) :
    let g := Nat.gcd r₁ r₂
    let Δ : ℤ := a₂ * ((r₁ / g : ℕ) : ℤ) ^ 3 - a₁ * ((r₂ / g : ℕ) : ℤ) ^ 3
    ‖kl3CorrComplete s r₁ r₂ a₁ a₂ k‖ ≤
      (10 ^ 8 : ℝ) ^ (Nat.lcm r₁ r₂ * s).primeFactors.card *
      Real.sqrt ((Nat.lcm r₁ r₂ * s : ℕ) : ℝ) *
      Real.sqrt ((Int.gcd Δ (s * g) : ℕ) : ℝ) :=
  norm_kl3CorrComplete_of_prime (C₀ := 10 ^ 8) (by norm_num)
    norm_kl3_corr_prime_birch norm_kl3_corr_prime_zero
    hs hr₁ hr₂ hsr₁ hsr₂ a₁ a₂ k ha₁ ha₂





private lemma summable_and_tsum_inv_one_add_sq {α : ℝ} (hα : 0 < α) :
    Summable (fun k : ℤ => 1 / (1 + (|k| : ℝ) * α) ^ 2) ∧
    α * (∑' k : ℤ, 1 / (1 + (|k| : ℝ) * α) ^ 2) ≤ 4 * (α + 1) := by
  have hsum_nat_sq : Summable (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) := by
    have h := (Real.summable_nat_rpow_inv (p := 2)).mpr (by norm_num : (1 : ℝ) < 2)
    have hshift : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-(2 : ℝ))) := by
      simpa only [Real.rpow_neg (Nat.cast_nonneg _), inv_eq_one_div] using
        (summable_nat_add_iff 1).mpr h
    refine hshift.congr fun n => ?_
    rw [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_two, inv_eq_one_div]
  have hsum_nat : Summable (fun n : ℕ => 1 / (1 + ((n + 1 : ℕ) : ℝ) * α) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      (hsum_nat_sq.mul_left (α⁻¹ ^ 2))
    have h1 : ((n + 1 : ℕ) : ℝ) * α ≤ 1 + ((n + 1 : ℕ) : ℝ) * α := by linarith
    have h2 : (((n + 1 : ℕ) : ℝ) * α) ^ 2 ≤ (1 + ((n + 1 : ℕ) : ℝ) * α) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    calc
      1 / (1 + ((n + 1 : ℕ) : ℝ) * α) ^ 2 ≤ 1 / (((n + 1 : ℕ) : ℝ) * α) ^ 2 :=
        one_div_le_one_div_of_le (by positivity) h2
      _ = α⁻¹ ^ 2 * (1 / ((n + 1 : ℕ) : ℝ) ^ 2) := by field_simp [hα.ne']
  have hpos_nat : Summable (fun n : ℕ => 1 / (1 + ((n : ℕ) : ℝ) * α) ^ 2) :=
    (summable_nat_add_iff 1).mp hsum_nat
  have hcast_eq (n : ℕ) : |((n : ℤ) : ℝ)| = (n : ℝ) := by
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg n)]
  have hcast_neg_nat (n : ℕ) : |((-(n : ℤ) : ℤ) : ℝ)| = (n : ℝ) := by
    rw [Int.cast_neg, abs_neg, hcast_eq n]
  have hcast_neg_succ (n : ℕ) : |((-((n : ℤ) + 1) : ℤ) : ℝ)| = ((n + 1 : ℕ) : ℝ) := by
    rw [Int.cast_neg, abs_neg]
    push_cast
    exact abs_of_nonneg (by positivity)
  let fz : ℤ → ℝ := fun k => 1 / (1 + |(k : ℝ)| * α) ^ 2
  have hpos_int : Summable (fun n : ℕ => fz (n : ℤ)) :=
    hpos_nat.congr fun n => by dsimp only [fz]; rw [hcast_eq n]
  have hneg_int : Summable (fun n : ℕ => fz (-((n : ℤ) + 1))) :=
    hsum_nat.congr fun n => by dsimp only [fz]; rw [hcast_neg_succ n]
  have hsum_int : Summable fz := by
    rw [summable_int_iff_summable_nat_and_neg]
    refine ⟨hpos_int, ?_⟩
    exact hpos_nat.congr fun n => by dsimp only [fz]; rw [hcast_neg_nat n]
  refine ⟨hsum_int, ?_⟩

  have htsum_eq : (∑' k : ℤ, fz k) =
      1 + 2 * (∑' n : ℕ, 1 / (1 + ((n + 1 : ℕ) : ℝ) * α) ^ 2) := by
    have hsplit_z := tsum_of_nat_of_neg_add_one (f := fz) hpos_int hneg_int
    have h0 : (∑' n : ℕ, fz (n : ℤ)) =
        1 + ∑' n : ℕ, 1 / (1 + ((n + 1 : ℕ) : ℝ) * α) ^ 2 := by
      have hcongr : (∑' n : ℕ, fz (n : ℤ)) = ∑' n : ℕ, 1 / (1 + ((n : ℕ) : ℝ) * α) ^ 2 :=
        tsum_congr fun n => by dsimp only [fz]; rw [hcast_eq n]
      rw [hcongr, hpos_nat.tsum_eq_zero_add]
      norm_num
    have hneg : (∑' n : ℕ, fz (-((n : ℤ) + 1))) =
        ∑' n : ℕ, 1 / (1 + ((n + 1 : ℕ) : ℝ) * α) ^ 2 :=
      tsum_congr fun n => by dsimp only [fz]; rw [hcast_neg_succ n]
    rw [hsplit_z, h0, hneg]
    ring

  let K : ℕ := Nat.ceil (1 / α)
  have hK_ge : 1 / α ≤ (K : ℝ) := Nat.le_ceil (1 / α)
  have hK_pos : 0 < K := by
    have : (0 : ℝ) < (K : ℝ) := (one_div_pos.mpr hα).trans_le hK_ge
    exact_mod_cast this
  have hK_lt : (K : ℝ) < 1 / α + 1 := Nat.ceil_lt_add_one (by positivity)
  have hsplit := hsum_nat.sum_add_tsum_nat_add K
  have hhead : (∑ n ∈ range K, 1 / (1 + ((n + 1 : ℕ) : ℝ) * α) ^ 2) ≤ (K : ℝ) := by
    calc
      (∑ n ∈ range K, 1 / (1 + ((n + 1 : ℕ) : ℝ) * α) ^ 2)
        ≤ ∑ _n ∈ range K, (1 : ℝ) := by
          refine sum_le_sum fun n _ => ?_
          rw [div_le_one (by positivity)]
          have : (1 : ℝ) ≤ 1 + ((n + 1 : ℕ) : ℝ) * α := by
            linarith [show (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * α by positivity]
          nlinarith
      _ = (K : ℝ) := by simp

  have htail : (∑' m : ℕ, 1 / (1 + ((m + K + 1 : ℕ) : ℝ) * α) ^ 2) ≤ (1 / α ^ 2) * (1 / (K : ℝ)) := by
    have hsum_tail : Summable (fun m : ℕ => 1 / (1 + ((m + K + 1 : ℕ) : ℝ) * α) ^ 2) :=
      (summable_nat_add_iff K).mpr hsum_nat
    refine hsum_tail.tsum_le_of_sum_range_le fun N => ?_
    have htele : (∑ m ∈ range N, ((1 : ℝ) / ((K + m : ℕ) : ℝ) - 1 / ((K + m + 1 : ℕ) : ℝ))) =
        1 / (K : ℝ) - 1 / ((K + N : ℕ) : ℝ) := by
      induction N with
      | zero => simp
      | succ n ih =>
        rw [sum_range_succ, ih]
        push_cast
        ring
    have hstep : (∑ m ∈ range N, 1 / (1 + ((m + K + 1 : ℕ) : ℝ) * α) ^ 2) ≤
        (1 / α ^ 2) * ∑ m ∈ range N, ((1 : ℝ) / ((K + m : ℕ) : ℝ) - 1 / ((K + m + 1 : ℕ) : ℝ)) := by
      rw [mul_sum]
      refine sum_le_sum fun m _ => ?_
      have hKm_pos : (0 : ℝ) < ((K + m : ℕ) : ℝ) := by exact_mod_cast (show 0 < K + m by omega)
      have hKm1_pos : (0 : ℝ) < ((K + m + 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < K + m + 1 by omega)
      have hdiff : (1 : ℝ) / ((K + m : ℕ) : ℝ) - 1 / ((K + m + 1 : ℕ) : ℝ) =
          1 / (((K + m : ℕ) : ℝ) * ((K + m + 1 : ℕ) : ℝ)) := by
        have hinc : ((K + m + 1 : ℕ) : ℝ) = ((K + m : ℕ) : ℝ) + 1 := by push_cast; ring
        field_simp [hKm_pos.ne', hKm1_pos.ne']
        linarith
      rw [hdiff]
      have hden : ((K + m : ℕ) : ℝ) * ((K + m + 1 : ℕ) : ℝ) * α ^ 2 ≤
          (1 + ((m + K + 1 : ℕ) : ℝ) * α) ^ 2 := by
        have hle1 : ((K + m : ℕ) : ℝ) ≤ ((m + K + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : K + m ≤ m + K + 1)
        have hle2 : ((K + m + 1 : ℕ) : ℝ) = ((m + K + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : K + m + 1 = m + K + 1)
        rw [hle2]
        have hprod : ((K + m : ℕ) : ℝ) * ((m + K + 1 : ℕ) : ℝ) ≤ ((m + K + 1 : ℕ) : ℝ) ^ 2 := by
          rw [sq]; exact mul_le_mul_of_nonneg_right hle1 (by positivity)
        have hsq : (((m + K + 1 : ℕ) : ℝ) * α) ^ 2 ≤ (1 + ((m + K + 1 : ℕ) : ℝ) * α) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 2
        calc
          ((K + m : ℕ) : ℝ) * ((m + K + 1 : ℕ) : ℝ) * α ^ 2
            ≤ ((m + K + 1 : ℕ) : ℝ) ^ 2 * α ^ 2 := mul_le_mul_of_nonneg_right hprod (by positivity)
          _ = (((m + K + 1 : ℕ) : ℝ) * α) ^ 2 := by ring
          _ ≤ (1 + ((m + K + 1 : ℕ) : ℝ) * α) ^ 2 := hsq
      calc
        1 / (1 + ((m + K + 1 : ℕ) : ℝ) * α) ^ 2
          ≤ 1 / (((K + m : ℕ) : ℝ) * ((K + m + 1 : ℕ) : ℝ) * α ^ 2) :=
            one_div_le_one_div_of_le (by positivity) hden
        _ = (1 / α ^ 2) * (1 / (((K + m : ℕ) : ℝ) * ((K + m + 1 : ℕ) : ℝ))) := by
            field_simp [hKm_pos.ne', hKm1_pos.ne', hα.ne']
    calc
      (∑ m ∈ range N, 1 / (1 + ((m + K + 1 : ℕ) : ℝ) * α) ^ 2)
        ≤ (1 / α ^ 2) * (1 / (K : ℝ) - 1 / ((K + N : ℕ) : ℝ)) := by rwa [htele] at hstep
      _ ≤ (1 / α ^ 2) * (1 / (K : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have : (0 : ℝ) ≤ 1 / ((K + N : ℕ) : ℝ) := by positivity
        linarith
  have htail2 : (1 / α ^ 2) * (1 / (K : ℝ)) ≤ 1 / α := by
    have hinv : 1 / (K : ℝ) ≤ α := by
      have := one_div_le_one_div_of_le (one_div_pos.mpr hα) hK_ge
      simpa using this
    calc
      (1 / α ^ 2) * (1 / (K : ℝ)) ≤ (1 / α ^ 2) * α :=
        mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = 1 / α := by field_simp [hα.ne']
  have hnat_le : (∑' n : ℕ, 1 / (1 + ((n + 1 : ℕ) : ℝ) * α) ^ 2) ≤ 2 / α + 1 := by
    rw [← hsplit]
    have h2div : (2 : ℝ) / α = 1 / α + 1 / α := by ring
    linarith [hhead, htail.trans htail2, hK_lt, h2div]
  rw [htsum_eq]
  have hcomb : 1 + 2 * (∑' n : ℕ, 1 / (1 + ((n + 1 : ℕ) : ℝ) * α) ^ 2) ≤ 4 / α + 3 := by
    have h4div : (4 : ℝ) / α = 2 * (2 / α) := by ring
    linarith [hnat_le, h4div]
  calc
    α * (1 + 2 * ∑' n : ℕ, 1 / (1 + ((n + 1 : ℕ) : ℝ) * α) ^ 2)
      ≤ α * (4 / α + 3) := mul_le_mul_of_nonneg_left hcomb hα.le
    _ = 3 * α + 4 := by field_simp [hα.ne']; ring
    _ ≤ 4 * (α + 1) := by linarith


lemma exists_bumpHat_poisson_l1_const :
    ∃ C : ℝ, 0 < C ∧ ∀ {H M : ℝ}, 0 < H → 0 < M →
      Summable (fun k : ℤ => ‖SwitchSqrt.bumpHat ((k : ℝ) * H / M)‖) ∧
      (H / M) * (∑' k : ℤ, ‖SwitchSqrt.bumpHat ((k : ℝ) * H / M)‖) ≤ C * (H / M + 1) := by
  obtain ⟨C₂, hC₂, hdec⟩ := SwitchSqrt.bumpHat_decay 2
  refine ⟨4 * C₂, by positivity, fun {H M} hH hM => ?_⟩
  have hα : 0 < H / M := div_pos hH hM
  obtain ⟨hsum_ref, hbound_ref⟩ := summable_and_tsum_inv_one_add_sq hα
  have hpoint (k : ℤ) :
      ‖SwitchSqrt.bumpHat ((k : ℝ) * H / M)‖ ≤ C₂ * (1 / (1 + (|k| : ℝ) * (H / M)) ^ 2) := by
    have h1 := hdec ((k : ℝ) * H / M)
    have habs : |(k : ℝ) * H / M| = (|k| : ℝ) * (H / M) := by
      rw [mul_div_assoc, abs_mul, abs_of_pos hα]
    rw [habs] at h1
    simpa only [mul_one_div] using h1
  have hsum : Summable (fun k : ℤ => ‖SwitchSqrt.bumpHat ((k : ℝ) * H / M)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpoint (hsum_ref.mul_left C₂)
  refine ⟨hsum, ?_⟩
  have htsum_le : (∑' k : ℤ, ‖SwitchSqrt.bumpHat ((k : ℝ) * H / M)‖) ≤
      C₂ * ∑' k : ℤ, 1 / (1 + (|k| : ℝ) * (H / M)) ^ 2 := by
    rw [← tsum_mul_left]
    exact hsum.tsum_le_tsum hpoint (hsum_ref.mul_left C₂)
  calc
    (H / M) * (∑' k : ℤ, ‖SwitchSqrt.bumpHat ((k : ℝ) * H / M)‖)
      ≤ (H / M) * (C₂ * ∑' k : ℤ, 1 / (1 + (|k| : ℝ) * (H / M)) ^ 2) :=
        mul_le_mul_of_nonneg_left htsum_le hα.le
    _ = C₂ * ((H / M) * ∑' k : ℤ, 1 / (1 + (|k| : ℝ) * (H / M)) ^ 2) := by ring
    _ ≤ C₂ * (4 * (H / M + 1)) := mul_le_mul_of_nonneg_left hbound_ref hC₂.le
    _ = (4 * C₂) * (H / M + 1) := by ring

private lemma poisson_ap_bump_zmod {M : ℕ} [NeZero M] (u : (ZMod M)ˣ)
    {H : ℝ} {N : ℕ} (hH : 0 < H) (hNH : 3 * H ≤ (N : ℝ)) :
    (∑ h ∈ (Finset.Icc 1 N).filter (fun h => h % M = (u : ZMod M).val),
        SwitchSqrt.bumpC (((h : ℝ) - 0) / H)) =
    ((H / (M : ℝ) : ℝ) : ℂ) *
      ∑' k : ℤ, SwitchSqrt.bumpHat ((k : ℝ) * H / (M : ℝ)) *
        eZMod ((k : ZMod M) * (u : ZMod M)) := by
  have hM_ge1 : 1 ≤ M := NeZero.pos M
  have hlt : (u : ZMod M).val < M := ZMod.val_lt (u : ZMod M)
  rw [SwitchSqrt.finset_ap_bump_eq_tsum M (u : ZMod M).val N hM_ge1 hlt 0 H le_rfl hH (by linarith)]
  have hcast_u : (((u : ZMod M).val : ℕ) : ℝ) = ((((u : ZMod M).val : ℤ) : ℝ)) := by norm_cast
  simp_rw [hcast_u]
  rw [SwitchSqrt.poisson_ap_bump M hM_ge1 ((u : ZMod M).val : ℤ) 0 H hH]
  refine congrArg (((H / (M : ℝ) : ℝ) : ℂ) * ·) ?_
  refine tsum_congr fun k => ?_
  refine congrArg (SwitchSqrt.bumpHat ((k : ℝ) * H / (M : ℝ)) * ·) ?_
  rw [sub_zero, ← Int.cast_mul, eC_div_eq_eZMod]
  simp only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]




theorem norm_kl3CorrSmooth_sqfree :
    ∃ C_corr : ℝ, 0 < C_corr ∧
      ∀ {s r₁ r₂ : ℕ} [NeZero s] [NeZero r₁] [NeZero r₂]
        [NeZero (r₁ * s)] [NeZero (r₂ * s)] [NeZero (Nat.lcm r₁ r₂ * s)],
        Squarefree s → Squarefree r₁ → Squarefree r₂ →
        Nat.Coprime s r₁ → Nat.Coprime s r₂ →
        ∀ (a₁ a₂ : ℤ),
          Nat.Coprime a₁.natAbs (r₁ * s) → Nat.Coprime a₂.natAbs (r₂ * s) →
          ∀ (H : ℝ) (N : ℕ), 1 ≤ H → 3 * H ≤ (N : ℝ) →
            let M := Nat.lcm r₁ r₂ * s
            let g := Nat.gcd r₁ r₂
            let Δ : ℤ := a₂ * ((r₁ / g : ℕ) : ℤ) ^ 3 - a₁ * ((r₂ / g : ℕ) : ℤ) ^ 3
            ‖∑ h ∈ (Finset.Icc 1 N).filter (fun h => Nat.Coprime h (s * r₁ * r₂)),
                SwitchSqrt.bumpC ((h : ℝ) / H) *
                  Kl3 ((a₁ : ZMod (r₁ * s)) * (h : ZMod (r₁ * s))) *
                  conj (Kl3 ((a₂ : ZMod (r₂ * s)) * (h : ZMod (r₂ * s))))‖ ≤
              C_corr * (10 ^ 8 : ℝ) ^ M.primeFactors.card *
                (H / (M : ℝ) + 1) * Real.sqrt (M : ℝ) *
                Real.sqrt ((Int.gcd Δ (s * g) : ℕ) : ℝ) := by
  obtain ⟨C_corr, hC_corr, hl1⟩ := exists_bumpHat_poisson_l1_const
  refine ⟨C_corr, hC_corr, ?_⟩
  intro s r₁ r₂ _ _ _ _ _ _ hs hr₁ hr₂ hsr₁ hsr₂ a₁ a₂ ha₁ ha₂ H N hH hNH M g Δ
  have hM_pos : 0 < M := NeZero.pos M
  have hM_ge1 : 1 ≤ M := hM_pos
  have hM_rpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hH_pos : 0 < H := by linarith

  have hcop_iff (h : ℕ) : Nat.Coprime h (s * r₁ * r₂) ↔ Nat.Coprime h M := by
    have hmul_eq : Nat.gcd r₁ r₂ * Nat.lcm r₁ r₂ = r₁ * r₂ := Nat.gcd_mul_lcm r₁ r₂
    constructor
    · intro hc
      have hcs : Nat.Coprime h s := hc.coprime_dvd_right (dvd_mul_of_dvd_left (dvd_mul_right s r₁) r₂)
      have hcr1 : Nat.Coprime h r₁ := hc.coprime_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left r₁ s) r₂)
      have hcr2 : Nat.Coprime h r₂ := hc.coprime_dvd_right (dvd_mul_left r₂ (s * r₁))
      have hclcm : Nat.Coprime h (Nat.lcm r₁ r₂) :=
        (hcr1.mul_right hcr2).coprime_dvd_right ⟨Nat.gcd r₁ r₂, by linarith⟩
      exact hclcm.mul_right hcs
    · intro hc
      have hcs : Nat.Coprime h s := hc.coprime_dvd_right (dvd_mul_left s (Nat.lcm r₁ r₂))
      have hclcm : Nat.Coprime h (Nat.lcm r₁ r₂) := hc.coprime_dvd_right (dvd_mul_right (Nat.lcm r₁ r₂) s)
      have hcr1 : Nat.Coprime h r₁ := hclcm.coprime_dvd_right (Nat.dvd_lcm_left r₁ r₂)
      have hcr2 : Nat.Coprime h r₂ := hclcm.coprime_dvd_right (Nat.dvd_lcm_right r₁ r₂)
      exact (hcs.mul_right hcr1).mul_right hcr2

  have hpart :
      (∑ h ∈ (Finset.Icc 1 N).filter (fun h => Nat.Coprime h (s * r₁ * r₂)),
          SwitchSqrt.bumpC ((h : ℝ) / H) *
            Kl3 ((a₁ : ZMod (r₁ * s)) * (h : ZMod (r₁ * s))) *
            conj (Kl3 ((a₂ : ZMod (r₂ * s)) * (h : ZMod (r₂ * s))))) =
      ∑ u : (ZMod M)ˣ,
        Kl3 ((a₁ : ZMod (r₁ * s)) *
          ZMod.castHom (Nat.mul_dvd_mul_right (Nat.dvd_lcm_left r₁ r₂) s) (ZMod (r₁ * s)) (u : ZMod M)) *
        conj (Kl3 ((a₂ : ZMod (r₂ * s)) *
          ZMod.castHom (Nat.mul_dvd_mul_right (Nat.dvd_lcm_right r₁ r₂) s) (ZMod (r₂ * s)) (u : ZMod M))) *
        (∑ h ∈ (Finset.Icc 1 N).filter (fun h => h % M = (u : ZMod M).val),
          SwitchSqrt.bumpC (((h : ℝ) - 0) / H)) := by
    have hfilt_eq : (Finset.Icc 1 N).filter (fun h => Nat.Coprime h (s * r₁ * r₂)) =
        (Finset.Icc 1 N).filter (fun h => Nat.Coprime h M) := by
      ext h; simp [hcop_iff]
    rw [hfilt_eq]
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.Icc 1 N).filter (fun h => Nat.Coprime h M))
      (t := (Finset.univ : Finset (ZMod M)ˣ))
      (g := fun h => if hc : Nat.Coprime h M then ZMod.unitOfCoprime h hc else 1)
      (fun _ _ => mem_univ _)
      (fun h => SwitchSqrt.bumpC ((h : ℝ) / H) *
        Kl3 ((a₁ : ZMod (r₁ * s)) * (h : ZMod (r₁ * s))) *
        conj (Kl3 ((a₂ : ZMod (r₂ * s)) * (h : ZMod (r₂ * s)))))
    rw [← hfib]
    refine sum_congr rfl fun u _ => ?_
    rw [mul_sum]
    have hset : ((Finset.Icc 1 N).filter (fun h => Nat.Coprime h M)).filter
        (fun h => (if hc : Nat.Coprime h M then ZMod.unitOfCoprime h hc else 1) = u) =
        (Finset.Icc 1 N).filter (fun h => h % M = (u : ZMod M).val) := by
      ext h
      simp only [mem_filter]
      constructor
      · rintro ⟨⟨hI, hc⟩, heq⟩
        split_ifs at heq
        refine ⟨hI, ?_⟩
        have hval : (h : ZMod M) = (u : ZMod M) := by
          rw [← heq, ZMod.coe_unitOfCoprime]
        rw [← ZMod.val_natCast (n := M) h, hval]
      · rintro ⟨hI, hmod⟩
        have hcast : (h : ZMod M) = (u : ZMod M) := by
          rw [← ZMod.natCast_zmod_val (u : ZMod M), ← hmod, ZMod.natCast_mod]
        have hc : Nat.Coprime h M := (ZMod.isUnit_iff_coprime h M).mp (hcast ▸ u.isUnit)
        refine ⟨⟨hI, hc⟩, ?_⟩
        split_ifs
        apply Units.ext
        rw [ZMod.coe_unitOfCoprime, hcast]
    rw [hset]
    refine sum_congr rfl fun h hh => ?_
    have hmod : h % M = (u : ZMod M).val := (mem_filter.mp hh).2
    have hcastM : (h : ZMod M) = (u : ZMod M) := by
      rw [← ZMod.natCast_zmod_val (u : ZMod M), ← hmod, ZMod.natCast_mod]
    have hcast1 : ZMod.castHom (Nat.mul_dvd_mul_right (Nat.dvd_lcm_left r₁ r₂) s)
        (ZMod (r₁ * s)) (u : ZMod M) = (h : ZMod (r₁ * s)) := by
      rw [← hcastM, map_natCast]
    have hcast2 : ZMod.castHom (Nat.mul_dvd_mul_right (Nat.dvd_lcm_right r₁ r₂) s)
        (ZMod (r₂ * s)) (u : ZMod M) = (h : ZMod (r₂ * s)) := by
      rw [← hcastM, map_natCast]
    rw [hcast1, hcast2, sub_zero]
    ring

  have hpoiss (u : (ZMod M)ˣ) := poisson_ap_bump_zmod u hH_pos hNH

  obtain ⟨hsum_hat, hl1_bound⟩ := hl1 hH_pos hM_rpos
  let Kprod : (ZMod M)ˣ → ℂ := fun u =>
    Kl3 ((a₁ : ZMod (r₁ * s)) *
      ZMod.castHom (Nat.mul_dvd_mul_right (Nat.dvd_lcm_left r₁ r₂) s) (ZMod (r₁ * s)) (u : ZMod M)) *
    conj (Kl3 ((a₂ : ZMod (r₂ * s)) *
      ZMod.castHom (Nat.mul_dvd_mul_right (Nat.dvd_lcm_right r₁ r₂) s) (ZMod (r₂ * s)) (u : ZMod M)))
  have hswap :
      (∑ h ∈ (Finset.Icc 1 N).filter (fun h => Nat.Coprime h (s * r₁ * r₂)),
          SwitchSqrt.bumpC ((h : ℝ) / H) *
            Kl3 ((a₁ : ZMod (r₁ * s)) * (h : ZMod (r₁ * s))) *
            conj (Kl3 ((a₂ : ZMod (r₂ * s)) * (h : ZMod (r₂ * s))))) =
      ((H / (M : ℝ) : ℝ) : ℂ) *
        ∑' k : ℤ, SwitchSqrt.bumpHat ((k : ℝ) * H / (M : ℝ)) *
          kl3CorrComplete s r₁ r₂ a₁ a₂ k := by
    rw [hpart]
    simp_rw [hpoiss]
    change (∑ u : (ZMod M)ˣ, Kprod u * (((H / (M : ℝ) : ℝ) : ℂ) *
        ∑' k : ℤ, SwitchSqrt.bumpHat ((k : ℝ) * H / (M : ℝ)) *
          eZMod ((k : ZMod M) * (u : ZMod M)))) = _
    have hpull :
        (∑ u : (ZMod M)ˣ, Kprod u * (((H / (M : ℝ) : ℝ) : ℂ) *
          ∑' k : ℤ, SwitchSqrt.bumpHat ((k : ℝ) * H / (M : ℝ)) *
            eZMod ((k : ZMod M) * (u : ZMod M)))) =
        ((H / (M : ℝ) : ℝ) : ℂ) *
          ∑ u : (ZMod M)ˣ,
            ∑' k : ℤ,
              SwitchSqrt.bumpHat ((k : ℝ) * H / (M : ℝ)) *
                (eZMod ((k : ZMod M) * (u : ZMod M)) * Kprod u) := by
      rw [mul_sum]
      refine sum_congr rfl fun u _ => ?_
      rw [mul_left_comm, ← tsum_mul_left (a := Kprod u)]
      refine congrArg (((H / (M : ℝ) : ℝ) : ℂ) * ·) ?_
      refine tsum_congr fun k => ?_
      ring
    rw [hpull]
    refine congrArg (((H / (M : ℝ) : ℝ) : ℂ) * ·) ?_
    rw [← Summable.tsum_finsetSum]
    · refine tsum_congr fun k => ?_
      unfold kl3CorrComplete
      rw [mul_sum]
      refine sum_congr rfl fun u _ => ?_
      dsimp only [Kprod]
      ring
    · intro u _
      have hterm_sum : Summable (fun k : ℤ =>
          ‖SwitchSqrt.bumpHat ((k : ℝ) * H / (M : ℝ))‖ * ‖Kprod u‖) :=
        hsum_hat.mul_right (‖Kprod u‖)
      refine Summable.of_norm ?_
      refine hterm_sum.congr fun k => ?_
      simp only [norm_mul, norm_eZMod, one_mul]

  let B_comp : ℝ := (10 ^ 8 : ℝ) ^ M.primeFactors.card *
    Real.sqrt (M : ℝ) * Real.sqrt ((Int.gcd Δ (s * g) : ℕ) : ℝ)
  have hB_nonneg : 0 ≤ B_comp := by positivity
  have hcomp_bound (k : ℤ) : ‖kl3CorrComplete s r₁ r₂ a₁ a₂ k‖ ≤ B_comp :=
    norm_kl3CorrComplete_sqfree hs hr₁ hr₂ hsr₁ hsr₂ a₁ a₂ k ha₁ ha₂
  have hsum_prod : Summable (fun k : ℤ =>
      ‖SwitchSqrt.bumpHat ((k : ℝ) * H / (M : ℝ)) * kl3CorrComplete s r₁ r₂ a₁ a₂ k‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
      (hsum_hat.mul_right B_comp)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hcomp_bound k) (norm_nonneg _)
  rw [hswap, norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_pos hH_pos hM_rpos).le]
  calc
    (H / (M : ℝ)) * ‖∑' k : ℤ, SwitchSqrt.bumpHat ((k : ℝ) * H / (M : ℝ)) *
        kl3CorrComplete s r₁ r₂ a₁ a₂ k‖
      ≤ (H / (M : ℝ)) * ∑' k : ℤ, ‖SwitchSqrt.bumpHat ((k : ℝ) * H / (M : ℝ)) *
          kl3CorrComplete s r₁ r₂ a₁ a₂ k‖ :=
        mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hsum_prod) (div_pos hH_pos hM_rpos).le
    _ ≤ (H / (M : ℝ)) * ∑' k : ℤ, ‖SwitchSqrt.bumpHat ((k : ℝ) * H / (M : ℝ))‖ * B_comp := by
        apply mul_le_mul_of_nonneg_left _ (div_pos hH_pos hM_rpos).le
        refine hsum_prod.tsum_le_tsum (fun k => ?_) (hsum_hat.mul_right B_comp)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hcomp_bound k) (norm_nonneg _)
    _ = ((H / (M : ℝ)) * ∑' k : ℤ, ‖SwitchSqrt.bumpHat ((k : ℝ) * H / (M : ℝ))‖) * B_comp := by
        rw [tsum_mul_right, mul_assoc]
    _ ≤ (C_corr * (H / (M : ℝ) + 1)) * B_comp :=
        mul_le_mul_of_nonneg_right hl1_bound hB_nonneg
    _ = C_corr * (10 ^ 8 : ℝ) ^ M.primeFactors.card *
          (H / (M : ℝ) + 1) * Real.sqrt (M : ℝ) *
          Real.sqrt ((Int.gcd Δ (s * g) : ℕ) : ℝ) := by
        dsimp only [B_comp]
        ring


theorem norm_kl3CorrSmooth_sqfree_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {s r₁ r₂ : ℕ} [NeZero s] [NeZero r₁] [NeZero r₂]
        [NeZero (r₁ * s)] [NeZero (r₂ * s)] [NeZero (Nat.lcm r₁ r₂ * s)],
        Squarefree s → Squarefree r₁ → Squarefree r₂ →
        Nat.Coprime s r₁ → Nat.Coprime s r₂ →
        ∀ (a₁ a₂ : ℤ),
          Nat.Coprime a₁.natAbs (r₁ * s) → Nat.Coprime a₂.natAbs (r₂ * s) →
          ∀ (H : ℝ) (N : ℕ), 1 ≤ H → 3 * H ≤ (N : ℝ) →
            let M := Nat.lcm r₁ r₂ * s
            let g := Nat.gcd r₁ r₂
            let Δ : ℤ := a₂ * ((r₁ / g : ℕ) : ℤ) ^ 3 - a₁ * ((r₂ / g : ℕ) : ℤ) ^ 3
            ‖∑ h ∈ (Finset.Icc 1 N).filter (fun h => Nat.Coprime h (s * r₁ * r₂)),
                SwitchSqrt.bumpC ((h : ℝ) / H) *
                  Kl3 ((a₁ : ZMod (r₁ * s)) * (h : ZMod (r₁ * s))) *
                  conj (Kl3 ((a₂ : ZMod (r₂ * s)) * (h : ZMod (r₂ * s))))‖ ≤
              C * (M : ℝ) ^ ε *
                (H / (M : ℝ) + 1) * Real.sqrt (M : ℝ) *
                Real.sqrt ((Int.gcd Δ (s * g) : ℕ) : ℝ) := by
  obtain ⟨C_corr, hC_corr, hsmooth⟩ := norm_kl3CorrSmooth_sqfree
  obtain ⟨C_div, hC_div, hpow⟩ := pow_omega_le_rpow (B := 10 ^ 8) (k := 27)
    (by norm_num) (by norm_num) hε
  refine ⟨C_corr * C_div, mul_pos hC_corr hC_div, ?_⟩
  intro s r₁ r₂ _ _ _ _ _ _ hs hr₁ hr₂ hsr₁ hsr₂ a₁ a₂ ha₁ ha₂ H N hH hNH M g Δ
  have h1 := hsmooth hs hr₁ hr₂ hsr₁ hsr₂ a₁ a₂ ha₁ ha₂ H N hH hNH
  have h2 : (10 ^ 8 : ℝ) ^ M.primeFactors.card ≤ C_div * (M : ℝ) ^ ε := hpow M (NeZero.pos M)
  have hrest_nonneg : 0 ≤ (H / (M : ℝ) + 1) * Real.sqrt (M : ℝ) *
      Real.sqrt ((Int.gcd Δ (s * g) : ℕ) : ℝ) := by positivity
  calc
    ‖∑ h ∈ (Finset.Icc 1 N).filter (fun h => Nat.Coprime h (s * r₁ * r₂)),
        SwitchSqrt.bumpC ((h : ℝ) / H) *
          Kl3 ((a₁ : ZMod (r₁ * s)) * (h : ZMod (r₁ * s))) *
          conj (Kl3 ((a₂ : ZMod (r₂ * s)) * (h : ZMod (r₂ * s))))‖
      ≤ C_corr * (10 ^ 8 : ℝ) ^ M.primeFactors.card *
          ((H / (M : ℝ) + 1) * Real.sqrt (M : ℝ) *
            Real.sqrt ((Int.gcd Δ (s * g) : ℕ) : ℝ)) := by
        simpa only [mul_assoc] using h1
    _ ≤ C_corr * (C_div * (M : ℝ) ^ ε) *
          ((H / (M : ℝ) + 1) * Real.sqrt (M : ℝ) *
            Real.sqrt ((Int.gcd Δ (s * g) : ℕ) : ℝ)) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h2 hC_corr.le) hrest_nonneg
    _ = C_corr * C_div * (M : ℝ) ^ ε *
          (H / (M : ℝ) + 1) * Real.sqrt (M : ℝ) *
          Real.sqrt ((Int.gcd Δ (s * g) : ℕ) : ℝ) := by ring

end

end Conjectures.Goldbach.Maynard11over21.TripleDivisor
