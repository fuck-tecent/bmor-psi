import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Conjectures.Goldbach.MoebiusShiftedPrimesLargeShift
import Conjectures.Goldbach.KcTargetThm113Powers.Sources.KcOmegaTargetModmV2PrincipalMuPhi

-- Adapted from lean/Conjectures/Goldbach/KcOmegaTargetModmV2/PrincipalMuPhiRough.lean
-- in the Goldbach Proofs project, Apache-2.0, revision ab23f51302aa74b43b4d5486768e6b49b2c6d06f.
-- The module paths have been adjusted for this proof package.

/-!
# Möbius–Totient Euler Identity and `z_r`-Rough Principal Sums (`PrincipalMuPhiRough`)

Builds on `PrincipalMuPhi` to prove:
1. Exact Euler product identity `(K / φ(K)) * ∑'_{a ⊥ K} μ(a) / φ(a)^2 = S0 K` for even `K ≥ 2`.
2. Coprime Möbius–totient bounds for `∑_{k ≤ X, k ⊥ K} μ(k) / φ(k)` and
   `∑_{k ≤ X, k ⊥ K} -(μ(k) log k) / φ(k) - S0 K`.
3. `z_r`-rough Möbius–totient bounds over `d ≤ W, d ⊥ M` (even `M ≤ N^2`) with exact
   Euler-factor cancellation against `∏_{p ∈ P1(z_r, M)} (1 - 1 / (p - 1))`.
-/

namespace KcOmegaTargetModmV2.PrincipalMuPhiRough

open Real Filter Finset Topology ArithmeticFunction
open KcOmegaTargetModmV2.PrincipalMuPhi
open scoped BigOperators Classical ArithmeticFunction.Moebius

noncomputable section

/-! ### 1. Exact Euler product identity `(K / φ(K)) * ∑'_{a ⊥ K} μ(a) / φ(a)^2 = S0 K` -/

lemma summable_moebius_div_totient_sq (K : ℕ) :
    Summable (fun a : ℕ => if a.Coprime K then (μ a : ℝ) / (Nat.totient a : ℝ) ^ 2 else 0) := by
  have hnat : Summable (fun a : ℕ => (16 : ℝ) * (a : ℝ) ^ (-(3 / 2 : ℝ))) :=
    ((Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)).congr fun n => by
      rw [Real.rpow_neg (Nat.cast_nonneg n), inv_eq_one_div]).mul_left 16
  refine Summable.of_norm_bounded hnat fun a => ?_
  rw [Real.norm_eq_abs]
  split_ifs
  · rw [abs_div, abs_of_nonneg (show (0 : ℝ) ≤ (Nat.totient a : ℝ) ^ 2 by positivity)]
    exact abs_moebius_div_totient_sq_le a
  · rw [abs_zero]; positivity

private lemma prod_one_sub_inv_sq_eq_sum_powerset (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    ∏ p ∈ P, (1 - (1 : ℝ) / ((p : ℝ) - 1) ^ 2) =
      ∑ s ∈ P.powerset, (μ (∏ p ∈ s, p) : ℝ) / (Nat.totient (∏ p ∈ s, p) : ℝ) ^ 2 := by
  have hrew : ∏ p ∈ P, (1 - (1 : ℝ) / ((p : ℝ) - 1) ^ 2) =
      ∏ p ∈ P, (1 + (-(1 : ℝ) / ((p : ℝ) - 1) ^ 2)) :=
    Finset.prod_congr rfl fun _ _ => by ring
  rw [hrew, Finset.prod_one_add]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hsP : s ⊆ P := Finset.mem_powerset.mp hs
  have hprime_dvd_prod : ∀ (u : Finset ℕ) (p : ℕ), p.Prime → p ∣ ∏ q ∈ u, q → ∃ q ∈ u, p ∣ q := by
    intro u p hpr
    induction u using Finset.induction_on with
    | empty => intro h; simp at h; exact absurd h hpr.ne_one
    | insert a u ha ih =>
      rw [Finset.prod_insert ha]; intro hd
      rcases hpr.dvd_mul.mp hd with hpa | hpu
      · exact ⟨a, Finset.mem_insert_self a u, hpa⟩
      · obtain ⟨q, hqu, hpq⟩ := ih hpu; exact ⟨q, Finset.mem_insert_of_mem hqu, hpq⟩
  have hsq : Squarefree (∏ p ∈ s, p) := by
    have hgen : ∀ u : Finset ℕ, u ⊆ P → Squarefree (∏ p ∈ u, p) := by
      intro u
      induction u using Finset.induction_on with
      | empty => intro _; simp
      | @insert q t hq ih =>
        intro hqt
        rw [Finset.prod_insert hq]
        have hqpr : q.Prime := hP q (hqt (Finset.mem_insert_self q t))
        have ht_sq : Squarefree (∏ p ∈ t, p) := ih (fun x hx => hqt (Finset.mem_insert_of_mem hx))
        have hcop : q.Coprime (∏ p ∈ t, p) := by
          refine Nat.Coprime.prod_right fun p hp => ?_
          have hppr : p.Prime := hP p (hqt (Finset.mem_insert_of_mem hp))
          have hne : q ≠ p := fun h => hq (h ▸ hp)
          exact (Nat.coprime_primes hqpr hppr).mpr hne
        exact (Nat.squarefree_mul hcop).mpr ⟨hqpr.squarefree, ht_sq⟩
    exact hgen s hsP
  have hpf : (∏ p ∈ s, p).primeFactors = s := by
    ext p
    rw [Nat.mem_primeFactors]
    constructor
    · rintro ⟨hpr, hdvd, _⟩
      obtain ⟨q, hq, hpq⟩ := hprime_dvd_prod s p hpr hdvd
      have hqpr := hP q (hsP hq)
      rwa [(Nat.prime_dvd_prime_iff_eq hpr hqpr).mp hpq]
    · intro hp
      exact ⟨hP p (hsP hp), Finset.dvd_prod_of_mem id hp, hsq.ne_zero⟩
  have hmu : (μ (∏ p ∈ s, p) : ℝ) = (-1 : ℝ) ^ s.card := by
    have hgen : ∀ u : Finset ℕ, u ⊆ P → (μ (∏ p ∈ u, p) : ℝ) = (-1 : ℝ) ^ u.card := by
      intro u
      induction u using Finset.induction_on with
      | empty => intro _; simp
      | @insert q t hq ih =>
        intro hqt
        rw [Finset.prod_insert hq, Finset.card_insert_of_notMem hq, pow_succ']
        have hqpr : q.Prime := hP q (hqt (Finset.mem_insert_self q t))
        have hcop : q.Coprime (∏ p ∈ t, p) := Nat.Coprime.prod_right fun p hp =>
          (Nat.coprime_primes hqpr (hP p (hqt (Finset.mem_insert_of_mem hp)))).mpr
            (fun h => hq (h ▸ hp))
        rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
          ArithmeticFunction.moebius_apply_prime hqpr, Int.cast_mul,
          ih (fun x hx => hqt (Finset.mem_insert_of_mem hx))]
        push_cast; ring
    exact hgen s hsP
  have hphi : (Nat.totient (∏ p ∈ s, p) : ℝ) = ∏ p ∈ s, ((p : ℝ) - 1) := by
    rw [totient_eq_prod_primeFactors_sub_one hsq, hpf, Nat.cast_prod]
    refine Finset.prod_congr rfl fun p hp => ?_
    have h2 := (hP p (hsP hp)).two_le
    rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  rw [hmu, hphi, ← Finset.prod_pow]
  have hneg : ∏ p ∈ s, (-(1 : ℝ) / ((p : ℝ) - 1) ^ 2) =
      (∏ _p ∈ s, (-1 : ℝ)) / ∏ p ∈ s, ((p : ℝ) - 1) ^ 2 := by
    rw [← Finset.prod_div_distrib]
  rw [hneg, Finset.prod_const]

/-- Convergence of the twin-prime product `C2`. -/
lemma multipliable_twin_prime_factor :
    Multipliable (fun p : ℕ => if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) := by
  let f : ℕ → ℝ := fun p => if Nat.Prime p ∧ 2 < p then -(1 / ((p : ℝ) - 1) ^ 2) else 0
  have hf_sum : Summable (fun p : ℕ => |f p|) := by
    have hnat : Summable (fun n : ℕ => (4 : ℝ) * (n : ℝ) ^ (-(2 : ℝ))) :=
      ((Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)).congr fun n => by
        rw [Real.rpow_neg (Nat.cast_nonneg n), inv_eq_one_div]).mul_left 4
    refine hnat.of_nonneg_of_le (fun _ => abs_nonneg _) fun p => ?_
    dsimp only [f]
    split_ifs with hp
    · rw [abs_neg, abs_of_nonneg (by positivity)]
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.2
      have hden : (p : ℝ) / 2 ≤ (p : ℝ) - 1 := by linarith
      have hsq : (p : ℝ) ^ 2 / 4 ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
      calc 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / ((p : ℝ) ^ 2 / 4) :=
            div_le_div_of_nonneg_left zero_le_one (by positivity) hsq
        _ = 4 * (p : ℝ) ^ (-(2 : ℝ)) := by
            rw [Real.rpow_neg (by linarith), Real.rpow_two]; ring
    · rw [abs_zero]; positivity
  have hpos : ∀ p : ℕ, 0 < 1 + f p := by
    intro p; dsimp only [f]
    split_ifs with hp
    · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.2
      have h4 : (4 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
      have hle : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 4 :=
        div_le_div_of_nonneg_left zero_le_one (by norm_num) h4
      linarith
    · norm_num
  -- `Real.log (1 + f p)` is summable since `|log(1 + x)| ≤ 2 * |x|` for `|x| ≤ 1/2`
  have hlog_sum : Summable (fun p : ℕ => Real.log (1 + f p)) := by
    refine Summable.of_norm_bounded (hf_sum.mul_left 2) fun p => ?_
    rw [Real.norm_eq_abs]
    dsimp only [f]
    split_ifs with hp
    · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.2
      have h4 : (4 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
      set x : ℝ := 1 / ((p : ℝ) - 1) ^ 2
      have hx0 : 0 < x := by dsimp only [x]; positivity
      have hx_le : x ≤ 1 / 4 := div_le_div_of_nonneg_left zero_le_one (by norm_num) h4
      have h1 : Real.log (1 - x) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
      have h2 : -(2 * x) ≤ Real.log (1 - x) := by
        have hlo := Real.one_sub_inv_le_log_of_pos (show 0 < 1 - x by linarith)
        have hinv : 1 - (1 - x)⁻¹ ≥ -(2 * x) := by
          have : (1 - x)⁻¹ ≤ 1 + 2 * x := by
            rw [inv_le_iff_one_le_mul₀ (by linarith)]
            nlinarith
          linarith
        linarith
      rw [show 1 + -x = 1 - x by ring, abs_of_nonpos h1, abs_neg, abs_of_pos hx0]
      linarith
    · simp
  have hhas : HasProd (fun p : ℕ => Real.exp (Real.log (1 + f p))) (Real.exp (∑' p : ℕ, Real.log (1 + f p))) :=
    hlog_sum.hasSum.rexp
  refine ⟨Real.exp (∑' p : ℕ, Real.log (1 + f p)), ?_⟩
  refine hhas.congr fun s => Finset.prod_congr rfl fun p _ => ?_
  dsimp only
  rw [Real.exp_log (hpos p)]
  dsimp only [f]
  split_ifs <;> ring

lemma C2_pos : 0 < C2 := by
  obtain ⟨L, hL⟩ := multipliable_twin_prime_factor
  -- Every factor is in `[3/4, 1]` and its log is summable; use `Real.exp` representation
  have hlog : ∀ p : ℕ, 0 < (if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) := by
    intro p; split_ifs with hp
    · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.2
      have h4 : (4 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
      have hle : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 4 :=
        div_le_div_of_nonneg_left zero_le_one (by norm_num) h4
      linarith
    · norm_num
  have hlog_sum : Summable (fun p : ℕ => Real.log (if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1)) := by
    have hnat : Summable (fun n : ℕ => (8 : ℝ) * (n : ℝ) ^ (-(2 : ℝ))) :=
      ((Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)).congr fun n => by
        rw [Real.rpow_neg (Nat.cast_nonneg n), inv_eq_one_div]).mul_left 8
    refine Summable.of_norm_bounded hnat fun p => ?_
    rw [Real.norm_eq_abs]
    split_ifs with hp
    · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.2
      have h4 : (4 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
      set x : ℝ := 1 / ((p : ℝ) - 1) ^ 2
      have hx0 : 0 < x := by dsimp only [x]; positivity
      have hx_le : x ≤ 1 / 4 := div_le_div_of_nonneg_left zero_le_one (by norm_num) h4
      have h1 : Real.log (1 - x) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
      have h2 : -(2 * x) ≤ Real.log (1 - x) := by
        have hlo := Real.one_sub_inv_le_log_of_pos (show 0 < 1 - x by linarith)
        have hinv : (1 - x)⁻¹ ≤ 1 + 2 * x := by
          rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith
        linarith
      rw [abs_of_nonpos h1]
      have hsq : (p : ℝ) ^ 2 / 4 ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
      have hx4 : x ≤ 4 * (p : ℝ) ^ (-(2 : ℝ)) := by
        dsimp only [x]
        calc 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / ((p : ℝ) ^ 2 / 4) :=
              div_le_div_of_nonneg_left zero_le_one (by positivity) hsq
          _ = 4 * (p : ℝ) ^ (-(2 : ℝ)) := by
              rw [Real.rpow_neg (by linarith), Real.rpow_two]; ring
      linarith
    · simp
  have hhas : HasProd (fun p : ℕ => if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1)
      (Real.exp (∑' p : ℕ, Real.log (if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1))) := by
    refine hlog_sum.hasSum.rexp.congr fun s => Finset.prod_congr rfl fun p _ => Real.exp_log (hlog p)
  rw [C2, hhas.tprod_eq]
  exact Real.exp_pos _

/-- Exact Euler product identity for even `K ≥ 2`:
`(K / φ(K)) * ∑'_{a ⊥ K} μ(a) / φ(a)^2 = S0 K`. -/
theorem euler_prod_moebius_totient_sq_eq {K : ℕ} (hK : 2 ≤ K) (hKeven : Even K) :
    ((K : ℝ) / (Nat.totient K : ℝ)) *
      (∑' a : ℕ, if a.Coprime K then (μ a : ℝ) / (Nat.totient a : ℝ) ^ 2 else 0) = S0 K := by
  have h2dvd : 2 ∣ K := even_iff_two_dvd.mp hKeven
  let fC : ℕ → ℝ := fun p => if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1
  let fK : ℕ → ℝ := fun p => if Nat.Prime p ∧ p.Coprime K then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1
  let DK : Finset ℕ := K.primeFactors.filter (fun p => 2 < p)
  have hfK_eq : ∀ p : ℕ, fK p = if p ∈ DK then 1 else fC p := by
    intro p
    dsimp only [fK, fC, DK]
    by_cases hpr : p.Prime
    · by_cases h2 : 2 < p
      · by_cases hdvd : p ∣ K
        · have hmem : p ∈ K.primeFactors.filter (fun p => 2 < p) :=
            Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpr, hdvd, by omega⟩, h2⟩
          have hncop : ¬ p.Coprime K := fun hc => hpr.ne_one (Nat.dvd_one.mp (hc.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl p) hdvd))
          simp [hpr, hmem, hncop]
        · have hnmem : p ∉ K.primeFactors.filter (fun p => 2 < p) := fun hm =>
            hdvd (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hm).1)
          have hcop : p.Coprime K := hpr.coprime_iff_not_dvd.mpr hdvd
          simp [hpr, h2, hnmem, hcop]
      · have hp2 : p = 2 := by have := hpr.two_le; omega
        subst hp2
        have hncop : ¬ (2 : ℕ).Coprime K := fun hc =>
          (by norm_num : (2 : ℕ) ≠ 1) (Nat.dvd_one.mp (hc.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl 2) h2dvd))
        have hnmem : 2 ∉ K.primeFactors.filter (fun p => 2 < p) := by simp
        simp [hpr, hncop, hnmem]
    · have hnmem : p ∉ K.primeFactors.filter (fun p => 2 < p) := fun hm =>
        hpr (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hm).1)
      simp [hpr, hnmem]
  -- Evaluate `lim_{Y → ∞} ∏_{p ≤ Y, p prime, p ⊥ K} (1 - 1/(p-1)^2) = C2 / ∏_{p ∈ DK} (1 - 1/(p-1)^2)`
  have hDK_ne : ∏ p ∈ DK, (1 - 1 / ((p : ℝ) - 1) ^ 2) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun p hp => ?_
    have hgt : 2 < p := (Finset.mem_filter.mp hp).2
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hgt
    have h4 : (4 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
    have hle : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 4 :=
      div_le_div_of_nonneg_left zero_le_one (by norm_num) h4
    linarith
  have hlim_prod : Tendsto (fun Y : ℕ =>
      ∏ p ∈ (Finset.Icc 1 Y).filter (fun p => p.Prime ∧ p.Coprime K), (1 - 1 / ((p : ℝ) - 1) ^ 2))
      atTop (𝓝 (C2 / ∏ p ∈ DK, (1 - 1 / ((p : ℝ) - 1) ^ 2))) := by
    have hC2_lim : Tendsto (fun Y : ℕ => ∏ p ∈ Finset.range (Y + 1), fC p) atTop (𝓝 C2) := by
      have hhas := multipliable_twin_prime_factor.hasProd
      have h0 := hhas.tendsto_prod_nat
      exact h0.comp (tendsto_add_atTop_nat 1)
    have hdiv := hC2_lim.div_const (∏ p ∈ DK, (1 - 1 / ((p : ℝ) - 1) ^ 2))
    refine hdiv.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop K] with Y hYK
    have hDK_sub : DK ⊆ Finset.range (Y + 1) := by
      intro p hp
      have hdvd := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1
      exact Finset.mem_range.mpr (by have := Nat.le_of_dvd (by omega) hdvd; omega)
    have hsplit := (Finset.prod_sdiff hDK_sub (f := fC)).symm
    have hDK_eq : ∏ p ∈ DK, fC p = ∏ p ∈ DK, (1 - 1 / ((p : ℝ) - 1) ^ 2) := by
      refine Finset.prod_congr rfl fun p hp => ?_
      rcases Finset.mem_filter.mp hp with ⟨hpf, h2⟩
      simp [fC, Nat.prime_of_mem_primeFactors hpf, h2]
    rw [hsplit, hDK_eq, mul_div_cancel_right₀ _ hDK_ne]
    -- Show `∏ p ∈ range (Y+1) \ DK, fC p = ∏ p ∈ (Icc 1 Y).filter (prime ∧ coprime K), (1 - 1/(p-1)^2)`
    have hP_sub : (Finset.Icc 1 Y).filter (fun p => p.Prime ∧ p.Coprime K) ⊆ Finset.range (Y + 1) \ DK := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hI, hpr, hcop⟩
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hI).2; omega), ?_⟩
      intro hmem
      have hdvd := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hmem).1
      exact hpr.ne_one (Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl p) hdvd))
    rw [← Finset.prod_subset hP_sub]
    · refine Finset.prod_congr rfl fun p hp => ?_
      rcases Finset.mem_filter.mp hp with ⟨_, hpr, hcop⟩
      have h2 : 2 < p := by
        have hge2 := hpr.two_le
        by_contra hle
        have hp2 : p = 2 := by omega
        subst hp2
        exact (by norm_num : (2 : ℕ) ≠ 1) (Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl 2) h2dvd))
      simp [fC, hpr, h2]
    · intro p hp hnot
      have hnotDK : p ∉ DK := (Finset.mem_sdiff.mp hp).2
      have hltY : p ≤ Y := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_sdiff.mp hp).1)
      dsimp only [fC]
      split_ifs with hcond
      · exfalso
        have hcop : p.Coprime K := hcond.1.coprime_iff_not_dvd.mpr fun hdvd =>
          hnotDK (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hcond.1, hdvd, by omega⟩, hcond.2⟩)
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hcond.1.one_le, hltY⟩, hcond.1, hcop⟩)
      · rfl
  -- Compare finite sum over `P_Y.powerset` with the `tsum`
  have hlim_sum : Tendsto (fun Y : ℕ =>
      ∏ p ∈ (Finset.Icc 1 Y).filter (fun p => p.Prime ∧ p.Coprime K), (1 - 1 / ((p : ℝ) - 1) ^ 2))
      atTop (𝓝 (∑' a : ℕ, if a.Coprime K then (μ a : ℝ) / (Nat.totient a : ℝ) ^ 2 else 0)) := by
    let g : ℕ → ℝ := fun a => if a.Coprime K then (μ a : ℝ) / (Nat.totient a : ℝ) ^ 2 else 0
    have hg_sum : Summable g := summable_moebius_div_totient_sq K
    have hg_abs : Summable (fun a : ℕ => |g a|) := hg_sum.abs
    rw [Metric.tendsto_atTop]
    intro ε hε
    -- Choose `N₀` such that `∑'_{a ≥ N₀} |g a| < ε`
    have htail_lim : Tendsto (fun N : ℕ => (∑' a : ℕ, |g a|) - ∑ a ∈ Finset.range N, |g a|) atTop (𝓝 0) := by
      simpa only [sub_self] using (tendsto_const_nhds (x := ∑' a : ℕ, |g a|)).sub hg_abs.hasSum.tendsto_sum_nat
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp htail_lim (ε / 2) (half_pos hε)
    refine ⟨N₀, fun Y hY => ?_⟩
    set PY := (Finset.Icc 1 Y).filter (fun p => p.Prime ∧ p.Coprime K)
    rw [prod_one_sub_inv_sq_eq_sum_powerset PY (fun p hp => (Finset.mem_filter.mp hp).2.1)]
    -- Rewrite powerset sum as sum over `A_Y := PY.powerset.image (fun s => ∏ p ∈ s, p)`
    set AY := PY.powerset.image (fun s => ∏ p ∈ s, p)
    have hprime_dvd_prod : ∀ (u : Finset ℕ) (p : ℕ), p.Prime → p ∣ ∏ q ∈ u, q → ∃ q ∈ u, p ∣ q := by
      intro u p hpr
      induction u using Finset.induction_on with
      | empty => intro h; simp at h; exact absurd h hpr.ne_one
      | insert a u ha ih =>
        rw [Finset.prod_insert ha]; intro hd
        rcases hpr.dvd_mul.mp hd with hpa | hpu
        · exact ⟨a, Finset.mem_insert_self a u, hpa⟩
        · obtain ⟨q, hqu, hpq⟩ := ih hpu; exact ⟨q, Finset.mem_insert_of_mem hqu, hpq⟩
    have hinj : Set.InjOn (fun s : Finset ℕ => ∏ p ∈ s, p) (PY.powerset : Set (Finset ℕ)) := by
      intro s₁ hs₁ s₂ hs₂ heq
      dsimp only at heq
      have h1 : s₁ ⊆ PY := Finset.mem_powerset.mp (Finset.mem_coe.mp hs₁)
      have h2 : s₂ ⊆ PY := Finset.mem_powerset.mp (Finset.mem_coe.mp hs₂)
      ext p
      have hiff : ∀ s, s ⊆ PY → (p ∈ s ↔ p.Prime ∧ p ∣ ∏ q ∈ s, q) := by
        intro s hs
        constructor
        · intro hp; exact ⟨(Finset.mem_filter.mp (hs hp)).2.1, Finset.dvd_prod_of_mem id hp⟩
        · rintro ⟨hpr, hdvd⟩
          obtain ⟨q, hq, hpq⟩ := hprime_dvd_prod s p hpr hdvd
          have hqpr := (Finset.mem_filter.mp (hs hq)).2.1
          rwa [(Nat.prime_dvd_prime_iff_eq hpr hqpr).mp hpq]
      rw [hiff s₁ h1, hiff s₂ h2, heq]
    have hpow_eq : (∑ s ∈ PY.powerset, (μ (∏ p ∈ s, p) : ℝ) / (Nat.totient (∏ p ∈ s, p) : ℝ) ^ 2) =
        ∑ a ∈ AY, g a := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hsPY : s ⊆ PY := Finset.mem_powerset.mp hs
      have hcop : (∏ p ∈ s, p).Coprime K :=
        Nat.Coprime.prod_left fun p hp => (Finset.mem_filter.mp (hsPY hp)).2.2
      simp [g, hcop]
    rw [hpow_eq, Real.dist_eq]
    -- Every `a ∈ range N₀` with `g a ≠ 0` belongs to `AY`
    have hdiff_le : |(∑ a ∈ AY, g a) - ∑' a : ℕ, g a| ≤
        (∑' a : ℕ, |g a|) - ∑ a ∈ Finset.range N₀, |g a| := by
      have hsub_sum : ∑' a : ℕ, g a = (∑ a ∈ AY, g a) + ∑' a : ℕ, if a ∉ AY then g a else 0 := by
        have h1 : ∀ a : ℕ, g a = (if a ∈ AY then g a else 0) + (if a ∉ AY then g a else 0) := by
          intro a; split_ifs <;> ring
        have hs1 : Summable (fun a : ℕ => if a ∈ AY then g a else 0) :=
          summable_of_ne_finset_zero (s := AY) (fun a ha => ite_eq_right ha)
        have hs2 : Summable (fun a : ℕ => if a ∉ AY then g a else 0) :=
          hg_abs.of_norm_bounded_eventually (Filter.Eventually.of_forall fun a => by
            rw [Real.norm_eq_abs]; split_ifs <;> simp)
        have hts1 : (∑' a : ℕ, if a ∈ AY then g a else 0) = ∑ a ∈ AY, g a := by
          rw [tsum_eq_sum (s := AY) (fun a ha => ite_eq_right ha)]
          exact Finset.sum_congr rfl fun a ha => ite_eq_left ha
        rw [tsum_congr h1, hs1.tsum_add hs2, hts1]
      rw [hsub_sum, sub_add_cancel_left, abs_neg]
      have htsum_le : |∑' a : ℕ, if a ∉ AY then g a else 0| ≤
          ∑' a : ℕ, if a ∉ Finset.range N₀ then |g a| else 0 := by
        have hs2 : Summable (fun a : ℕ => if a ∉ AY then |g a| else 0) :=
          hg_abs.of_nonneg_of_le (fun a => by split_ifs <;> positivity) (fun a => by split_ifs <;> simp)
        have hs2' : Summable (fun a : ℕ => ‖if a ∉ AY then g a else 0‖) :=
          hs2.congr fun a => by rw [Real.norm_eq_abs]; split_ifs <;> simp
        have hs3 : Summable (fun a : ℕ => if a ∉ Finset.range N₀ then |g a| else 0) :=
          hg_abs.of_nonneg_of_le (fun a => by split_ifs <;> positivity) (fun a => by split_ifs <;> simp)
        calc |∑' a : ℕ, if a ∉ AY then g a else 0|
            ≤ ∑' a : ℕ, |if a ∉ AY then g a else 0| :=
              Real.norm_eq_abs _ ▸ norm_tsum_le_tsum_norm hs2'
          _ = ∑' a : ℕ, if a ∉ AY then |g a| else 0 :=
              tsum_congr fun a => by split_ifs <;> simp
          _ ≤ ∑' a : ℕ, if a ∉ Finset.range N₀ then |g a| else 0 := by
              refine hs2.tsum_le_tsum (fun a => ?_) hs3
              by_cases haR : a ∈ Finset.range N₀
              · rw [ite_eq_right (not_not.mpr haR)]
                by_cases hga : g a = 0
                · simp [hga]
                · -- `a < N₀ ≤ Y` and `g a ≠ 0` implies `a ∈ AY`!
                  have hcop : a.Coprime K := by by_contra hnc; exact hga (by simp [g, hnc])
                  have hsq : Squarefree a := by
                    by_contra hnsq
                    exact hga (by simp [g, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq])
                  have hmemAY : a ∈ AY := by
                    refine Finset.mem_image.mpr ⟨a.primeFactors, Finset.mem_powerset.mpr ?_,
                      (squarefree_eq_prod_primeFactors hsq).symm⟩
                    intro p hp
                    have hpr := Nat.prime_of_mem_primeFactors hp
                    have hdvd := Nat.dvd_of_mem_primeFactors hp
                    have hleY : p ≤ Y := by
                      have h1 : p ≤ a := Nat.le_of_dvd (Nat.pos_of_ne_zero hsq.ne_zero) hdvd
                      have h2 : a < N₀ := Finset.mem_range.mp haR
                      omega
                    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.one_le, hleY⟩, hpr,
                      hcop.coprime_dvd_left hdvd⟩
                  simp [hmemAY]
              · rw [ite_eq_left haR]; split_ifs <;> simp
      have hcomp_eq : (∑' a : ℕ, if a ∉ Finset.range N₀ then |g a| else 0) =
          (∑' a : ℕ, |g a|) - ∑ a ∈ Finset.range N₀, |g a| := by
        have h1 : ∀ a : ℕ, |g a| = (if a ∈ Finset.range N₀ then |g a| else 0) +
            (if a ∉ Finset.range N₀ then |g a| else 0) := fun a => by split_ifs <;> ring
        have hs1 : Summable (fun a : ℕ => if a ∈ Finset.range N₀ then |g a| else 0) :=
          summable_of_ne_finset_zero (s := Finset.range N₀) (fun a ha => ite_eq_right ha)
        have hs2 : Summable (fun a : ℕ => if a ∉ Finset.range N₀ then |g a| else 0) :=
          hg_abs.of_nonneg_of_le (fun a => by split_ifs <;> positivity) (fun a => by split_ifs <;> simp)
        have hts1 : (∑' a : ℕ, if a ∈ Finset.range N₀ then |g a| else 0) = ∑ a ∈ Finset.range N₀, |g a| := by
          rw [tsum_eq_sum (s := Finset.range N₀) (fun a ha => ite_eq_right ha)]
          exact Finset.sum_congr rfl fun a ha => ite_eq_left ha
        have hsum_eq : (∑' a : ℕ, |g a|) =
            ∑' a : ℕ, ((if a ∈ Finset.range N₀ then |g a| else 0) + (if a ∉ Finset.range N₀ then |g a| else 0)) :=
          tsum_congr h1
        rw [hs1.tsum_add hs2, hts1] at hsum_eq
        linarith
      linarith
    have hlt := hN₀ N₀ (le_refl N₀)
    rw [Real.dist_eq, sub_zero] at hlt
    have htail_nn : 0 ≤ (∑' a : ℕ, |g a|) - ∑ a ∈ Finset.range N₀, |g a| := by
      have := hg_abs.sum_le_tsum (Finset.range N₀) (fun _ _ => abs_nonneg _)
      linarith
    rw [abs_of_nonneg htail_nn] at hlt
    linarith
  have htsum_eq : (∑' a : ℕ, if a.Coprime K then (μ a : ℝ) / (Nat.totient a : ℝ) ^ 2 else 0) =
      C2 / ∏ p ∈ DK, (1 - 1 / ((p : ℝ) - 1) ^ 2) :=
    tendsto_nhds_unique hlim_sum hlim_prod
  rw [htsum_eq]
  -- Expand `(K : ℝ) / (Nat.totient K : ℝ)` using `2 ∈ K.primeFactors`
  have hKphi : (K : ℝ) / (Nat.totient K : ℝ) =
      2 * ∏ p ∈ DK, ((p : ℝ) / ((p : ℝ) - 1)) := by
    have hinv := totient_div_eq_prod (by omega : 0 < K)
    have h2mem : 2 ∈ K.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, by omega⟩
    have hpf_eq : K.primeFactors = insert 2 DK := by
      ext p; simp only [Finset.mem_insert, DK, Finset.mem_filter]
      constructor
      · intro hp
        have hge2 := (Nat.prime_of_mem_primeFactors hp).two_le
        by_cases h2p : p = 2
        · exact Or.inl h2p
        · exact Or.inr ⟨hp, by omega⟩
      · rintro (rfl | ⟨hp, _⟩)
        · exact h2mem
        · exact hp
    have h2not : 2 ∉ DK := by simp [DK]
    rw [hpf_eq, Finset.prod_insert h2not] at hinv
    have h2fac : (1 : ℝ) - 1 / ((2 : ℕ) : ℝ) = 1 / 2 := by norm_num
    rw [h2fac] at hinv
    have hprod_ne : ∏ p ∈ DK, (1 - 1 / (p : ℝ)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun p hp => ?_
      have hgt : 2 < p := (Finset.mem_filter.mp hp).2
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hgt
      have : 1 / (p : ℝ) ≤ 1 / 3 := div_le_div_of_nonneg_left zero_le_one (by norm_num) hp3
      linarith
    have hinv2 : (K : ℝ) / (Nat.totient K : ℝ) = ((1 / 2) * ∏ p ∈ DK, (1 - 1 / (p : ℝ)))⁻¹ := by
      rw [← hinv, inv_div]
    rw [hinv2, mul_inv, one_div, inv_inv, ← Finset.prod_inv_distrib]
    congr 1
    refine Finset.prod_congr rfl fun p hp => ?_
    have hgt : 2 < p := (Finset.mem_filter.mp hp).2
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hgt
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp [hp0, hp1]
  rw [hKphi]
  unfold S0
  have hprod_comb : (∏ p ∈ DK, ((p : ℝ) / ((p : ℝ) - 1))) / (∏ p ∈ DK, (1 - 1 / ((p : ℝ) - 1) ^ 2)) =
      ∏ p ∈ DK, (((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hgt : 2 < p := (Finset.mem_filter.mp hp).2
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hgt
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
    have hp2 : (p : ℝ) - 2 ≠ 0 := by linarith
    have hfac : 1 - 1 / ((p : ℝ) - 1) ^ 2 = (p : ℝ) * ((p : ℝ) - 2) / ((p : ℝ) - 1) ^ 2 := by
      field_simp [hp1]; ring
    rw [hfac]; field_simp [hp0, hp1, hp2]
  calc (2 * ∏ p ∈ DK, ((p : ℝ) / ((p : ℝ) - 1))) * (C2 / ∏ p ∈ DK, (1 - 1 / ((p : ℝ) - 1) ^ 2))
      = 2 * C2 * ((∏ p ∈ DK, ((p : ℝ) / ((p : ℝ) - 1))) / (∏ p ∈ DK, (1 - 1 / ((p : ℝ) - 1) ^ 2))) := by ring
    _ = 2 * C2 * ∏ p ∈ DK, (((p : ℝ) - 1) / ((p : ℝ) - 2)) := by rw [hprod_comb]

/-! ### 2. Coprime Möbius–totient bounds `∑_{k ≤ X, k ⊥ K} μ(k) / φ(k)` and `-μ(k) log k / φ(k)` -/

lemma sum_Icc_inv_le (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) ≤ 1 + Real.log ((max 1 N : ℕ) : ℝ) := by
  by_cases hN : N = 0
  · subst hN; simp
  have hN1 : 1 ≤ N := by omega
  rw [Nat.max_eq_right hN1]
  clear hN
  induction N, hN1 using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hset : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hset, Finset.sum_insert hnot]
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hlog : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
      have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hm1_pos hm_pos)
      rw [Real.log_div hm1_pos.ne' hm_pos.ne', inv_div] at h1
      have h2 : 1 - (m : ℝ) / ((m : ℝ) + 1) = 1 / ((m : ℝ) + 1) := by field_simp [hm1_pos.ne']; ring
      push_cast; linarith
    linarith

private lemma tail_sum_rpow_neg_three_halves (A : ℕ) (hA : 1 ≤ A) :
    ∑' a : ℕ, (if A < a then (16 : ℝ) * (a : ℝ) ^ (-(3 / 2 : ℝ)) else 0) ≤
      32 * (A : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hnat : Summable (fun a : ℕ => (16 : ℝ) * (a : ℝ) ^ (-(3 / 2 : ℝ))) :=
    ((Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)).congr fun n => by
      rw [Real.rpow_neg (Nat.cast_nonneg n), inv_eq_one_div]).mul_left 16
  have htail_sum : Summable (fun a : ℕ => if A < a then (16 : ℝ) * (a : ℝ) ^ (-(3 / 2 : ℝ)) else 0) :=
    hnat.of_nonneg_of_le (fun a => by split_ifs <;> positivity) (fun a => by split_ifs <;> simp; positivity)
  have hlim := htail_sum.hasSum.tendsto_sum_nat
  refine le_of_tendsto hlim ?_
  filter_upwards [Filter.eventually_ge_atTop (A + 1)] with Y hY
  have heq : (∑ a ∈ Finset.range Y, if A < a then (16 : ℝ) * (a : ℝ) ^ (-(3 / 2 : ℝ)) else 0) =
      16 * ∑ a ∈ Finset.Ioc A (Y - 1), (a : ℝ) ^ (-(1 + 1 / 2 : ℝ)) := by
    rw [← Finset.sum_filter, Finset.mul_sum]
    have hset : (Finset.range Y).filter (fun a => A < a) = Finset.Ioc A (Y - 1) := by
      ext a; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]; omega
    rw [hset]
    refine Finset.sum_congr rfl fun a _ => by norm_num
  rw [heq]
  have hstep : ∀ a ∈ Finset.Ioc A (Y - 1),
      (a : ℝ) ^ (-(1 + 1 / 2 : ℝ)) ≤ 2 * (((a - 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) - (a : ℝ) ^ (-(1 / 2 : ℝ))) := by
    intro a ha
    have ha2 : 2 ≤ a := by have := (Finset.mem_Ioc.mp ha).1; omega
    have hm_pos : (0 : ℝ) < ((a - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hderiv : ∀ t ∈ Set.Icc ((a - 1 : ℕ) : ℝ) (a : ℝ),
        HasDerivAt (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) ((-(1 / 2 : ℝ)) * t ^ (-(1 / 2 : ℝ) - 1)) t := fun t ht =>
      Real.hasDerivAt_rpow_const (Or.inl (lt_of_lt_of_le hm_pos ht.1).ne')
    obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ => x ^ (-(1 / 2 : ℝ)))
      (fun t => (-(1 / 2 : ℝ)) * t ^ (-(1 / 2 : ℝ) - 1))
      (show ((a - 1 : ℕ) : ℝ) < (a : ℝ) by exact_mod_cast (by omega : a - 1 < a))
      (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht => hderiv t (Set.Ioo_subset_Icc_self ht))
    have hdiff1 : (a : ℝ) - ((a - 1 : ℕ) : ℝ) = 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ a), Nat.cast_one]; ring
    rw [hdiff1, div_one] at hceq
    have hval : 2 * (((a - 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) - (a : ℝ) ^ (-(1 / 2 : ℝ))) = c ^ (-(3 / 2 : ℝ)) := by
      have h1 : (a : ℝ) ^ (-(1 / 2 : ℝ)) - ((a - 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) =
          (-(1 / 2 : ℝ)) * c ^ (-(3 / 2 : ℝ)) := by
        simpa only [show (-(1 / 2 : ℝ)) - 1 = -(3 / 2 : ℝ) by norm_num] using hceq.symm
      linarith
    rw [hval, show -(1 + 1 / 2 : ℝ) = -(3 / 2 : ℝ) by norm_num]
    exact Real.rpow_le_rpow_of_nonpos (lt_trans hm_pos hc.1) hc.2.le (by norm_num)
  have htel : ∑ a ∈ Finset.Ioc A (Y - 1), (((a - 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) - (a : ℝ) ^ (-(1 / 2 : ℝ))) ≤
      (A : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have hgen : ∀ M : ℕ, A ≤ M →
        ∑ a ∈ Finset.Ioc A M, (((a - 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) - (a : ℝ) ^ (-(1 / 2 : ℝ))) =
          (A : ℝ) ^ (-(1 / 2 : ℝ)) - (M : ℝ) ^ (-(1 / 2 : ℝ)) := by
      intro M hAM
      induction M, hAM using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
        have hset : Finset.Ioc A (m + 1) = insert (m + 1) (Finset.Ioc A m) := by
          ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
        have hnot : m + 1 ∉ Finset.Ioc A m := by simp
        rw [hset, Finset.sum_insert hnot, Nat.add_sub_cancel, ih]; ring
    rw [hgen (Y - 1) (by omega)]
    linarith [Real.rpow_nonneg (Nat.cast_nonneg (Y - 1)) (-(1 / 2 : ℝ))]
  calc 16 * ∑ a ∈ Finset.Ioc A (Y - 1), (a : ℝ) ^ (-(1 + 1 / 2 : ℝ))
      ≤ 16 * ∑ a ∈ Finset.Ioc A (Y - 1), 2 * (((a - 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) - (a : ℝ) ^ (-(1 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hstep) (by norm_num)
    _ = 32 * ∑ a ∈ Finset.Ioc A (Y - 1), (((a - 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) - (a : ℝ) ^ (-(1 / 2 : ℝ))) := by
        rw [← Finset.mul_sum]; ring
    _ ≤ 32 * (A : ℝ) ^ (-(1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left htel (by norm_num)

lemma sum_Ioc_rpow_neg_seven_quarters_le (A X : ℕ) (hA : 1 ≤ A) :
    ∑ a ∈ Finset.Ioc A X, (a : ℝ) ^ (-(7 / 4 : ℝ)) ≤ (4 / 3 : ℝ) * (A : ℝ) ^ (-(3 / 4 : ℝ)) := by
  by_cases hAX : A ≤ X
  · have hstep : ∀ a ∈ Finset.Ioc A X,
        (a : ℝ) ^ (-(7 / 4 : ℝ)) ≤ (4 / 3 : ℝ) * (((a - 1 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)) - (a : ℝ) ^ (-(3 / 4 : ℝ))) := by
      intro a ha
      have ha2 : 2 ≤ a := by have := (Finset.mem_Ioc.mp ha).1; omega
      have hm_pos : (0 : ℝ) < ((a - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hderiv : ∀ t ∈ Set.Icc ((a - 1 : ℕ) : ℝ) (a : ℝ),
          HasDerivAt (fun x : ℝ => x ^ (-(3 / 4 : ℝ))) ((-(3 / 4 : ℝ)) * t ^ (-(3 / 4 : ℝ) - 1)) t := fun t ht =>
        Real.hasDerivAt_rpow_const (Or.inl (lt_of_lt_of_le hm_pos ht.1).ne')
      obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ => x ^ (-(3 / 4 : ℝ)))
        (fun t => (-(3 / 4 : ℝ)) * t ^ (-(3 / 4 : ℝ) - 1))
        (show ((a - 1 : ℕ) : ℝ) < (a : ℝ) by exact_mod_cast (by omega : a - 1 < a))
        (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
        (fun t ht => hderiv t (Set.Ioo_subset_Icc_self ht))
      have hdiff1 : (a : ℝ) - ((a - 1 : ℕ) : ℝ) = 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ a), Nat.cast_one]; ring
      rw [hdiff1, div_one] at hceq
      have hval : (4 / 3 : ℝ) * (((a - 1 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)) - (a : ℝ) ^ (-(3 / 4 : ℝ))) =
          c ^ (-(7 / 4 : ℝ)) := by
        have h1 : (a : ℝ) ^ (-(3 / 4 : ℝ)) - ((a - 1 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)) =
            (-(3 / 4 : ℝ)) * c ^ (-(7 / 4 : ℝ)) := by
          simpa only [show (-(3 / 4 : ℝ)) - 1 = -(7 / 4 : ℝ) by norm_num] using hceq.symm
        linarith
      rw [hval]
      exact Real.rpow_le_rpow_of_nonpos (lt_trans hm_pos hc.1) hc.2.le (by norm_num)
    have htel : ∑ a ∈ Finset.Ioc A X, (((a - 1 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)) - (a : ℝ) ^ (-(3 / 4 : ℝ))) ≤
        (A : ℝ) ^ (-(3 / 4 : ℝ)) := by
      have hgen : ∀ M : ℕ, A ≤ M →
          ∑ a ∈ Finset.Ioc A M, (((a - 1 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)) - (a : ℝ) ^ (-(3 / 4 : ℝ))) =
            (A : ℝ) ^ (-(3 / 4 : ℝ)) - (M : ℝ) ^ (-(3 / 4 : ℝ)) := by
        intro M hAM
        induction M, hAM using Nat.le_induction with
        | base => simp
        | succ m hm ih =>
          have hset : Finset.Ioc A (m + 1) = insert (m + 1) (Finset.Ioc A m) := by
            ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
          have hnot : m + 1 ∉ Finset.Ioc A m := by simp
          rw [hset, Finset.sum_insert hnot, Nat.add_sub_cancel, ih]; ring
      rw [hgen X hAX]
      linarith [Real.rpow_nonneg (Nat.cast_nonneg X) (-(3 / 4 : ℝ))]
    calc ∑ a ∈ Finset.Ioc A X, (a : ℝ) ^ (-(7 / 4 : ℝ))
        ≤ ∑ a ∈ Finset.Ioc A X, (4 / 3 : ℝ) * (((a - 1 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)) - (a : ℝ) ^ (-(3 / 4 : ℝ))) :=
          Finset.sum_le_sum hstep
      _ = (4 / 3 : ℝ) * ∑ a ∈ Finset.Ioc A X, (((a - 1 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)) - (a : ℝ) ^ (-(3 / 4 : ℝ))) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (4 / 3 : ℝ) * (A : ℝ) ^ (-(3 / 4 : ℝ)) := mul_le_mul_of_nonneg_left htel (by norm_num)
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]; positivity

private lemma sum_Icc_rpow_neg_seven_quarters_le (X : ℕ) :
    ∑ a ∈ Finset.Icc 1 X, (a : ℝ) ^ (-(7 / 4 : ℝ)) ≤ 3 := by
  by_cases hX : X = 0
  · subst hX; simp
  have hX1 : 1 ≤ X := by omega
  have hset : Finset.Icc 1 X = insert 1 (Finset.Ioc 1 X) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
  have hnot : 1 ∉ Finset.Ioc 1 X := by simp
  rw [hset, Finset.sum_insert hnot]
  have htail := sum_Ioc_rpow_neg_seven_quarters_le 1 X (le_refl 1)
  norm_num at htail ⊢
  linarith

lemma coprime_factor_bij (K X : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ k ∈ Finset.Icc 1 X, if k.Coprime K then
        ∑ a ∈ k.divisors.filter (fun a => a.Coprime (k / a)), f a (k / a) else 0) =
      ∑ a ∈ (Finset.Icc 1 X).filter (fun a => a.Coprime K),
        ∑ b ∈ Finset.Icc 1 (X / a), if b.Coprime (K * a) then f a b else 0 := by
  rw [← Finset.sum_filter]
  have hpush : ∀ a ∈ (Finset.Icc 1 X).filter (fun a => a.Coprime K),
      (∑ b ∈ Finset.Icc 1 (X / a), if b.Coprime (K * a) then f a b else 0) =
      ∑ b ∈ (Finset.Icc 1 (X / a)).filter (fun b => b.Coprime (K * a)), f a b := fun _ _ =>
    (Finset.sum_filter _ _).symm
  rw [Finset.sum_congr rfl hpush,
    Finset.sum_sigma' ((Finset.Icc 1 X).filter (fun k => k.Coprime K))
      (fun k => k.divisors.filter (fun a => a.Coprime (k / a))) (fun k a => f a (k / a)),
    Finset.sum_sigma' ((Finset.Icc 1 X).filter (fun a => a.Coprime K))
      (fun a => (Finset.Icc 1 (X / a)).filter (fun b => b.Coprime (K * a))) (fun a b => f a b)]
  refine Finset.sum_bij (fun x _ => ⟨x.2, x.1 / x.2⟩) ?_ ?_ ?_ ?_
  · intro x hx
    rcases Finset.mem_sigma.mp hx with ⟨hxk, hxa⟩
    rcases Finset.mem_filter.mp hxk with ⟨hkI, hkK⟩
    rcases Finset.mem_filter.mp hxa with ⟨ha_div, hacop⟩
    have hk1 : 1 ≤ x.1 := (Finset.mem_Icc.mp hkI).1
    have hkX : x.1 ≤ X := (Finset.mem_Icc.mp hkI).2
    have hadvd : x.2 ∣ x.1 := (Nat.mem_divisors.mp ha_div).1
    have ha1 : 1 ≤ x.2 := Nat.pos_of_dvd_of_pos hadvd (by omega)
    have haX : x.2 ≤ X := le_trans (Nat.le_of_dvd (by omega) hadvd) hkX
    have hmul : x.2 * (x.1 / x.2) = x.1 := Nat.mul_div_cancel' hadvd
    have hb1 : 1 ≤ x.1 / x.2 := Nat.div_pos (Nat.le_of_dvd (by omega) hadvd) ha1
    have hb_le : x.1 / x.2 ≤ X / x.2 := Nat.div_le_div_right hkX
    have hcop_ab := Nat.coprime_mul_iff_left.mp (hmul.symm ▸ hkK)
    refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, haX⟩, hcop_ab.1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hb1, hb_le⟩, hcop_ab.2.mul_right hacop.symm⟩⟩
  · intro x₁ hx₁ x₂ hx₂ heq
    have h1 := (Nat.mem_divisors.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hx₁).2).1).1
    have h2 := (Nat.mem_divisors.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hx₂).2).1).1
    rcases x₁ with ⟨k₁, a₁⟩; rcases x₂ with ⟨k₂, a₂⟩
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    rcases heq with ⟨rfl, hb⟩
    dsimp only at h1 h2 hb
    have hk : k₁ = k₂ := (Nat.mul_div_cancel' h1).symm.trans (hb ▸ Nat.mul_div_cancel' h2)
    subst hk; rfl
  · intro y hy
    rcases Finset.mem_sigma.mp hy with ⟨hya, hyb⟩
    rcases Finset.mem_filter.mp hya with ⟨haI, haK⟩
    rcases Finset.mem_filter.mp hyb with ⟨hbI, hbKa⟩
    have ha1 : 1 ≤ y.1 := (Finset.mem_Icc.mp haI).1
    have hb1 : 1 ≤ y.2 := (Finset.mem_Icc.mp hbI).1
    have hb_le : y.2 ≤ X / y.1 := (Finset.mem_Icc.mp hbI).2
    have hleX : y.1 * y.2 ≤ X := by
      have := (Nat.le_div_iff_mul_le ha1).mp hb_le; rw [mul_comm] at this; exact this
    have hcop_bK : y.2.Coprime K := (Nat.coprime_mul_iff_right.mp hbKa).1
    have hcop_ba : y.2.Coprime y.1 := (Nat.coprime_mul_iff_right.mp hbKa).2
    refine ⟨⟨y.1 * y.2, y.1⟩, Finset.mem_sigma.mpr ⟨
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos ha1 hb1, hleX⟩, haK.mul_left hcop_bK⟩,
      Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_mul_right y.1 y.2, (Nat.mul_pos ha1 hb1).ne'⟩,
        by rw [Nat.mul_div_cancel_left y.2 ha1]; exact hcop_ba.symm⟩⟩, ?_⟩
    simp [Nat.mul_div_cancel_left y.2 ha1]
  · intro _ _; rfl

/-- Exponent helper for `a ∈ Icc 1 ⌊X^(1/4)⌋₊`:
`(K * a)^(1/10000) * (X / a)^(-1/5) ≤ 2 * K^(1/10000) * X^(-1/8)`. -/
private lemma head_exp_bound {K X a : ℕ} (hK : 1 ≤ K) (hX : 1 ≤ X) (ha1 : 1 ≤ a)
    (haA : a ≤ ⌊(X : ℝ) ^ (1 / 4 : ℝ)⌋₊) :
    ((K * a : ℕ) : ℝ) ^ (1 / 10000 : ℝ) * ((X / a : ℕ) : ℝ) ^ (-(1 / 5 : ℝ)) ≤
      2 * (K : ℝ) ^ (1 / 10000 : ℝ) * (X : ℝ) ^ (-(1 / 8 : ℝ)) := by
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hXpos : (0 : ℝ) < (X : ℝ) := by linarith
  have hA_le : ((⌊(X : ℝ) ^ (1 / 4 : ℝ)⌋₊ : ℕ) : ℝ) ≤ (X : ℝ) ^ (1 / 4 : ℝ) := Nat.floor_le (by positivity)
  have hA_le_X : ⌊(X : ℝ) ^ (1 / 4 : ℝ)⌋₊ ≤ X := by
    have : ((⌊(X : ℝ) ^ (1 / 4 : ℝ)⌋₊ : ℕ) : ℝ) ≤ (X : ℝ) := hA_le.trans (by
      calc (X : ℝ) ^ (1 / 4 : ℝ) ≤ (X : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
        _ = (X : ℝ) := Real.rpow_one _)
    exact_mod_cast this
  have ha_le_X : a ≤ X := le_trans haA hA_le_X
  have hXa1 : 1 ≤ X / a := Nat.div_pos ha_le_X ha1
  have hXa_ge : (X : ℝ) ^ (3 / 4 : ℝ) / 2 ≤ ((X / a : ℕ) : ℝ) := by
    have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
    have hdiv_lt : (X : ℝ) / (a : ℝ) < ((X / a : ℕ) : ℝ) + 1 := by
      have hlt := Nat.lt_div_mul_add (a := X) (b := a) (by omega)
      have hR : (X : ℝ) < ((X / a : ℕ) : ℝ) * (a : ℝ) + (a : ℝ) := by exact_mod_cast hlt
      rw [div_lt_iff₀ ha_pos]; linarith
    have hXa_ge1 : (1 : ℝ) ≤ ((X / a : ℕ) : ℝ) := by exact_mod_cast hXa1
    have hratio : (X : ℝ) ^ (3 / 4 : ℝ) ≤ (X : ℝ) / (a : ℝ) := by
      rw [le_div_iff₀ ha_pos]
      calc (X : ℝ) ^ (3 / 4 : ℝ) * (a : ℝ) ≤ (X : ℝ) ^ (3 / 4 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr haA).trans hA_le) (by positivity)
        _ = (X : ℝ) := by rw [← Real.rpow_add hXpos]; norm_num
    linarith
  have hpow_Xa : ((X / a : ℕ) : ℝ) ^ (-(1 / 5 : ℝ)) ≤ 2 * (X : ℝ) ^ (-(3 / 20 : ℝ)) := by
    have h1 : ((X / a : ℕ) : ℝ) ^ (-(1 / 5 : ℝ)) ≤ ((X : ℝ) ^ (3 / 4 : ℝ) / 2) ^ (-(1 / 5 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hXa_ge (by norm_num)
    have h2 : ((X : ℝ) ^ (3 / 4 : ℝ) / 2) ^ (-(1 / 5 : ℝ)) = (2 : ℝ) ^ (1 / 5 : ℝ) * (X : ℝ) ^ (-(3 / 20 : ℝ)) := by
      rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_mul hXpos.le,
        Real.rpow_neg (by norm_num), div_inv_eq_mul, mul_comm]
      norm_num
    have h2le : (2 : ℝ) ^ (1 / 5 : ℝ) ≤ 2 := by
      calc (2 : ℝ) ^ (1 / 5 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right h2le (by positivity))
  have hpow_Ka : ((K * a : ℕ) : ℝ) ^ (1 / 10000 : ℝ) ≤ (K : ℝ) ^ (1 / 10000 : ℝ) * (X : ℝ) ^ (1 / 40000 : ℝ) := by
    rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg K) (Nat.cast_nonneg a)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc (a : ℝ) ^ (1 / 10000 : ℝ) ≤ ((X : ℝ) ^ (1 / 4 : ℝ)) ^ (1 / 10000 : ℝ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg a) ((Nat.cast_le.mpr haA).trans hA_le) (by norm_num)
      _ = (X : ℝ) ^ (1 / 40000 : ℝ) := by rw [← Real.rpow_mul hXpos.le]; norm_num
  have hcomb : (X : ℝ) ^ (1 / 40000 : ℝ) * (X : ℝ) ^ (-(3 / 20 : ℝ)) ≤ (X : ℝ) ^ (-(1 / 8 : ℝ)) := by
    rw [← Real.rpow_add hXpos]
    exact Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
  calc ((K * a : ℕ) : ℝ) ^ (1 / 10000 : ℝ) * ((X / a : ℕ) : ℝ) ^ (-(1 / 5 : ℝ))
      ≤ ((K : ℝ) ^ (1 / 10000 : ℝ) * (X : ℝ) ^ (1 / 40000 : ℝ)) * (2 * (X : ℝ) ^ (-(3 / 20 : ℝ))) :=
        mul_le_mul hpow_Ka hpow_Xa (by positivity) (by positivity)
    _ = 2 * (K : ℝ) ^ (1 / 10000 : ℝ) * ((X : ℝ) ^ (1 / 40000 : ℝ) * (X : ℝ) ^ (-(3 / 20 : ℝ))) := by ring
    _ ≤ 2 * (K : ℝ) ^ (1 / 10000 : ℝ) * (X : ℝ) ^ (-(1 / 8 : ℝ)) :=
        mul_le_mul_of_nonneg_left hcomb (by positivity)

/-- Weighted coprime Möbius sum bound separated out for fast typechecking. -/
private lemma weighted_mu_div_bound {C₁ : ℝ} (hC₁ : 0 < C₁)
    (hCop : ∀ (H X : ℕ), 1 ≤ H → 1 ≤ X →
      |∑ b ∈ Finset.Icc 1 X, if b.Coprime H then (μ b : ℝ) / (b : ℝ) else 0| ≤
        C₁ * (H : ℝ) ^ (1 / 10000 : ℝ) * (X : ℝ) ^ (-(1 / 5 : ℝ)))
    {K X : ℕ} (hK : 1 ≤ K) (hX : 1 ≤ X)
    (w : ℕ → ℝ) (W_max : ℝ) (hWnn : 0 ≤ W_max) (hw : ∀ a ∈ Finset.Icc 1 X, |w a| ≤ W_max) :
    |∑ a ∈ (Finset.Icc 1 X).filter (fun a => a.Coprime K),
        w a * ((μ a : ℝ) / ((a : ℝ) * (Nat.totient a : ℝ))) *
          (∑ b ∈ Finset.Icc 1 (X / a), if b.Coprime (K * a) then (μ b : ℝ) / (b : ℝ) else 0)| ≤
      W_max * (24 * C₁ + 16) * (K : ℝ) ^ (1 / 10000 : ℝ) * (X : ℝ) ^ (-(1 / 8 : ℝ)) * (1 + Real.log (X : ℝ)) := by
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hXpos : (0 : ℝ) < (X : ℝ) := by linarith
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hKpow1 : (1 : ℝ) ≤ (K : ℝ) ^ (1 / 10000 : ℝ) := Real.one_le_rpow hK1 (by norm_num)
  have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hX1
  let A : ℕ := ⌊(X : ℝ) ^ (1 / 4 : ℝ)⌋₊
  have hA1 : 1 ≤ A := Nat.le_floor (Real.one_le_rpow hX1 (by norm_num))
  have hA_le : (A : ℝ) ≤ (X : ℝ) ^ (1 / 4 : ℝ) := Nat.floor_le (by positivity)
  have hA_le_X : A ≤ X := by
    have : (A : ℝ) ≤ (X : ℝ) := hA_le.trans (by
      calc (X : ℝ) ^ (1 / 4 : ℝ) ≤ (X : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
        _ = (X : ℝ) := Real.rpow_one _)
    exact_mod_cast this
  have hA_ge : (X : ℝ) ^ (1 / 4 : ℝ) / 2 ≤ (A : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((X : ℝ) ^ (1 / 4 : ℝ))
    have hA1R : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA1
    dsimp only [A] at hA1R ⊢; linarith
  have htail_A34 : (A : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 2 * (X : ℝ) ^ (-(1 / 8 : ℝ)) := by
    have h1 : (A : ℝ) ^ (-(3 / 4 : ℝ)) ≤ ((X : ℝ) ^ (1 / 4 : ℝ) / 2) ^ (-(3 / 4 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hA_ge (by norm_num)
    have h2 : ((X : ℝ) ^ (1 / 4 : ℝ) / 2) ^ (-(3 / 4 : ℝ)) = (2 : ℝ) ^ (3 / 4 : ℝ) * (X : ℝ) ^ (-(3 / 16 : ℝ)) := by
      rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_mul hXpos.le,
        Real.rpow_neg (by norm_num), div_inv_eq_mul, mul_comm]; norm_num
    have h2le : (2 : ℝ) ^ (3 / 4 : ℝ) ≤ 2 := by
      calc (2 : ℝ) ^ (3 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    have hXle : (X : ℝ) ^ (-(3 / 16 : ℝ)) ≤ (X : ℝ) ^ (-(1 / 8 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
    rw [h2] at h1
    exact h1.trans (mul_le_mul h2le hXle (by positivity) (by norm_num))
  let S_all := (Finset.Icc 1 X).filter (fun a => a.Coprime K)
  rw [← Finset.sum_filter_add_sum_filter_not S_all (fun a => a ≤ A)]
  have hhead : |∑ a ∈ S_all.filter (fun a => a ≤ A),
      w a * ((μ a : ℝ) / ((a : ℝ) * (Nat.totient a : ℝ))) *
        (∑ b ∈ Finset.Icc 1 (X / a), if b.Coprime (K * a) then (μ b : ℝ) / (b : ℝ) else 0)| ≤
      W_max * (24 * C₁) * (K : ℝ) ^ (1 / 10000 : ℝ) * (X : ℝ) ^ (-(1 / 8 : ℝ)) * (1 + Real.log (X : ℝ)) := by
    calc _ ≤ ∑ a ∈ S_all.filter (fun a => a ≤ A),
          |w a * ((μ a : ℝ) / ((a : ℝ) * (Nat.totient a : ℝ))) *
            (∑ b ∈ Finset.Icc 1 (X / a), if b.Coprime (K * a) then (μ b : ℝ) / (b : ℝ) else 0)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a ∈ S_all.filter (fun a => a ≤ A),
          W_max * (4 * (a : ℝ) ^ (-(7 / 4 : ℝ))) * (2 * C₁ * (K : ℝ) ^ (1 / 10000 : ℝ) * (X : ℝ) ^ (-(1 / 8 : ℝ))) := by
          refine Finset.sum_le_sum fun a ha => ?_
          rcases Finset.mem_filter.mp ha with ⟨haS, haA⟩
          have haI := (Finset.mem_filter.mp haS).1
          have ha1 : 1 ≤ a := (Finset.mem_Icc.mp haI).1
          have hXa1 : 1 ≤ X / a := Nat.div_pos (le_trans haA hA_le_X) ha1
          have hinner := hCop (K * a) (X / a) (Nat.mul_pos hK ha1) hXa1
          have hinner' : |∑ b ∈ Finset.Icc 1 (X / a), if b.Coprime (K * a) then (μ b : ℝ) / (b : ℝ) else 0| ≤
              2 * C₁ * (K : ℝ) ^ (1 / 10000 : ℝ) * (X : ℝ) ^ (-(1 / 8 : ℝ)) := by
            calc _ ≤ C₁ * ((K * a : ℕ) : ℝ) ^ (1 / 10000 : ℝ) * ((X / a : ℕ) : ℝ) ^ (-(1 / 5 : ℝ)) := hinner
              _ = C₁ * (((K * a : ℕ) : ℝ) ^ (1 / 10000 : ℝ) * ((X / a : ℕ) : ℝ) ^ (-(1 / 5 : ℝ))) := by ring
              _ ≤ C₁ * (2 * (K : ℝ) ^ (1 / 10000 : ℝ) * (X : ℝ) ^ (-(1 / 8 : ℝ))) :=
                  mul_le_mul_of_nonneg_left (head_exp_bound hK hX ha1 haA) hC₁.le
              _ = 2 * C₁ * (K : ℝ) ^ (1 / 10000 : ℝ) * (X : ℝ) ^ (-(1 / 8 : ℝ)) := by ring
          have hcoef : |(μ a : ℝ) / ((a : ℝ) * (Nat.totient a : ℝ))| ≤ 4 * (a : ℝ) ^ (-(7 / 4 : ℝ)) := by
            rw [abs_div, abs_of_nonneg (show (0 : ℝ) ≤ (a : ℝ) * (Nat.totient a : ℝ) by positivity)]
            exact abs_moebius_div_mul_totient_le a
          rw [abs_mul, abs_mul]
          exact mul_le_mul (mul_le_mul (hw a haI) hcoef (abs_nonneg _) hWnn) hinner' (abs_nonneg _) (by positivity)
      _ ≤ (∑ a ∈ Finset.Icc 1 X, (a : ℝ) ^ (-(7 / 4 : ℝ))) *
          (W_max * 8 * C₁ * (K : ℝ) ^ (1 / 10000 : ℝ) * (X : ℝ) ^ (-(1 / 8 : ℝ))) := by
          have hrew : ∀ a ∈ S_all.filter (fun a => a ≤ A),
              W_max * (4 * (a : ℝ) ^ (-(7 / 4 : ℝ))) * (2 * C₁ * (K : ℝ) ^ (1 / 10000 : ℝ) * (X : ℝ) ^ (-(1 / 8 : ℝ))) =
              (a : ℝ) ^ (-(7 / 4 : ℝ)) * (W_max * 8 * C₁ * (K : ℝ) ^ (1 / 10000 : ℝ) * (X : ℝ) ^ (-(1 / 8 : ℝ))) := fun _ _ => by ring
          rw [Finset.sum_congr rfl hrew, ← Finset.sum_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun a ha => (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1)
            (fun _ _ _ => by positivity)
      _ ≤ 3 * (W_max * 8 * C₁ * (K : ℝ) ^ (1 / 10000 : ℝ) * (X : ℝ) ^ (-(1 / 8 : ℝ))) :=
          mul_le_mul_of_nonneg_right (sum_Icc_rpow_neg_seven_quarters_le X) (by positivity)
      _ ≤ W_max * (24 * C₁) * (K : ℝ) ^ (1 / 10000 : ℝ) * (X : ℝ) ^ (-(1 / 8 : ℝ)) * (1 + Real.log (X : ℝ)) := by
          have hpos : 0 ≤ W_max * (24 * C₁) * (K : ℝ) ^ (1 / 10000 : ℝ) * (X : ℝ) ^ (-(1 / 8 : ℝ)) := by positivity
          nlinarith
  have htail : |∑ a ∈ S_all.filter (fun a => ¬ a ≤ A),
      w a * ((μ a : ℝ) / ((a : ℝ) * (Nat.totient a : ℝ))) *
        (∑ b ∈ Finset.Icc 1 (X / a), if b.Coprime (K * a) then (μ b : ℝ) / (b : ℝ) else 0)| ≤
      W_max * 16 * (K : ℝ) ^ (1 / 10000 : ℝ) * (X : ℝ) ^ (-(1 / 8 : ℝ)) * (1 + Real.log (X : ℝ)) := by
    calc _ ≤ ∑ a ∈ S_all.filter (fun a => ¬ a ≤ A),
          |w a * ((μ a : ℝ) / ((a : ℝ) * (Nat.totient a : ℝ))) *
            (∑ b ∈ Finset.Icc 1 (X / a), if b.Coprime (K * a) then (μ b : ℝ) / (b : ℝ) else 0)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a ∈ S_all.filter (fun a => ¬ a ≤ A),
          W_max * (4 * (a : ℝ) ^ (-(7 / 4 : ℝ))) * (1 + Real.log (X : ℝ)) := by
          refine Finset.sum_le_sum fun a ha => ?_
          have haI := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1
          have hcoef : |(μ a : ℝ) / ((a : ℝ) * (Nat.totient a : ℝ))| ≤ 4 * (a : ℝ) ^ (-(7 / 4 : ℝ)) := by
            rw [abs_div, abs_of_nonneg (show (0 : ℝ) ≤ (a : ℝ) * (Nat.totient a : ℝ) by positivity)]
            exact abs_moebius_div_mul_totient_le a
          have hinner : |∑ b ∈ Finset.Icc 1 (X / a), if b.Coprime (K * a) then (μ b : ℝ) / (b : ℝ) else 0| ≤
              1 + Real.log (X : ℝ) := by
            calc _ ≤ ∑ b ∈ Finset.Icc 1 (X / a), |if b.Coprime (K * a) then (μ b : ℝ) / (b : ℝ) else 0| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ b ∈ Finset.Icc 1 X, (1 : ℝ) / (b : ℝ) := by
                  refine (Finset.sum_le_sum fun b _ => ?_).trans
                    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.div_le_self X a))
                      (fun _ _ _ => by positivity))
                  split_ifs
                  · rw [abs_div, abs_of_nonneg (show (0 : ℝ) ≤ (b : ℝ) by positivity)]
                    exact div_le_div_of_nonneg_right (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := b))
                      (Nat.cast_nonneg b)
                  · rw [abs_zero]; positivity
              _ ≤ 1 + Real.log ((max 1 X : ℕ) : ℝ) := sum_Icc_inv_le X
              _ = 1 + Real.log (X : ℝ) := by rw [Nat.max_eq_right hX]
          rw [abs_mul, abs_mul]
          exact mul_le_mul (mul_le_mul (hw a haI) hcoef (abs_nonneg _) hWnn) hinner (abs_nonneg _) (by positivity)
      _ ≤ (∑ a ∈ Finset.Ioc A X, (a : ℝ) ^ (-(7 / 4 : ℝ))) * (4 * W_max * (1 + Real.log (X : ℝ))) := by
          have hrew : ∀ a ∈ S_all.filter (fun a => ¬ a ≤ A),
              W_max * (4 * (a : ℝ) ^ (-(7 / 4 : ℝ))) * (1 + Real.log (X : ℝ)) =
              (a : ℝ) ^ (-(7 / 4 : ℝ)) * (4 * W_max * (1 + Real.log (X : ℝ))) := fun _ _ => by ring
          rw [Finset.sum_congr rfl hrew, ← Finset.sum_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
          intro a ha
          rcases Finset.mem_filter.mp ha with ⟨haS, hngt⟩
          have haI := Finset.mem_Icc.mp (Finset.mem_filter.mp haS).1
          exact Finset.mem_Ioc.mpr ⟨by omega, haI.2⟩
      _ ≤ ((4 / 3 : ℝ) * (A : ℝ) ^ (-(3 / 4 : ℝ))) * (4 * W_max * (1 + Real.log (X : ℝ))) :=
          mul_le_mul_of_nonneg_right (sum_Ioc_rpow_neg_seven_quarters_le A X hA1) (by positivity)
      _ ≤ ((4 / 3 : ℝ) * (2 * (X : ℝ) ^ (-(1 / 8 : ℝ)))) * (4 * W_max * (1 + Real.log (X : ℝ))) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htail_A34 (by norm_num)) (by positivity)
      _ ≤ W_max * 16 * (K : ℝ) ^ (1 / 10000 : ℝ) * (X : ℝ) ^ (-(1 / 8 : ℝ)) * (1 + Real.log (X : ℝ)) := by
          have hpos : 0 ≤ W_max * (X : ℝ) ^ (-(1 / 8 : ℝ)) * (1 + Real.log (X : ℝ)) := by positivity
          nlinarith
  refine (abs_add_le _ _).trans ?_
  linarith [hhead, htail]

/-- Tail error between the truncated Möbius–totient-square sum and `S0 K`. -/
private lemma main_tail_S0_bound {Cfo : ℝ} (hCfo : 0 < Cfo)
    (hqfo : ∀ (q : ℕ) [NeZero q], ∏ p ∈ q.primeFactors, (1 - (p : ℝ) ^ (-(1 : ℝ)))⁻¹ ≤ Cfo * (q : ℝ) ^ (1 / 10000 : ℝ))
    {K X : ℕ} (hK2 : 2 ≤ K) (hKeven : Even K) (hX : 1 ≤ X) :
    |((K : ℝ) / (Nat.totient K : ℝ)) *
        (∑ a ∈ Finset.range (⌊(X : ℝ) ^ (1 / 4 : ℝ)⌋₊ + 1),
          if a.Coprime K then (μ a : ℝ) / (Nat.totient a : ℝ) ^ 2 else 0) - S0 K| ≤
      64 * Cfo * (K : ℝ) ^ (1 / 10000 : ℝ) * (X : ℝ) ^ (-(1 / 8 : ℝ)) * (1 + Real.log (X : ℝ)) ^ 2 := by
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hXpos : (0 : ℝ) < (X : ℝ) := by linarith
  have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hX1
  let A : ℕ := ⌊(X : ℝ) ^ (1 / 4 : ℝ)⌋₊
  have hA1 : 1 ≤ A := Nat.le_floor (Real.one_le_rpow hX1 (by norm_num))
  have hA_ge : (X : ℝ) ^ (1 / 4 : ℝ) / 2 ≤ (A : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((X : ℝ) ^ (1 / 4 : ℝ))
    have hA1R : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA1
    dsimp only [A] at hA1R ⊢; linarith
  have hKphi_le : (K : ℝ) / (Nat.totient K : ℝ) ≤ Cfo * (K : ℝ) ^ (1 / 10000 : ℝ) := by
    have : NeZero K := ⟨by omega⟩
    have h1 := hqfo K
    have hinv := totient_div_eq_prod (by omega : 0 < K)
    have heq : (K : ℝ) / (Nat.totient K : ℝ) = ∏ p ∈ K.primeFactors, (1 - (p : ℝ) ^ (-(1 : ℝ)))⁻¹ := by
      rw [← inv_div, hinv, ← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun p _ => by rw [Real.rpow_neg_one, one_div]
    rw [heq]; exact h1
  rw [← euler_prod_moebius_totient_sq_eq hK2 hKeven, ← mul_sub, abs_mul,
    abs_of_nonneg (show (0 : ℝ) ≤ (K : ℝ) / (Nat.totient K : ℝ) by positivity)]
  let g : ℕ → ℝ := fun a => if a.Coprime K then (μ a : ℝ) / (Nat.totient a : ℝ) ^ 2 else 0
  have hg_sum : Summable g := summable_moebius_div_totient_sq K
  have hsub : (∑ a ∈ Finset.range (A + 1), g a) - (∑' a : ℕ, g a) =
      -(∑' a : ℕ, if A < a then g a else 0) := by
    have h1 : ∀ a : ℕ, g a = (if a ∈ Finset.range (A + 1) then g a else 0) + (if A < a then g a else 0) := by
      intro a; by_cases hlt : a < A + 1
      · rw [ite_eq_left (Finset.mem_range.mpr hlt), ite_eq_right (by omega), add_zero]
      · rw [ite_eq_right (fun hm => hlt (Finset.mem_range.mp hm)), ite_eq_left (by omega), zero_add]
    have hs1 : Summable (fun a : ℕ => if a ∈ Finset.range (A + 1) then g a else 0) :=
      summable_of_ne_finset_zero (s := Finset.range (A + 1)) (fun a ha => ite_eq_right ha)
    have hs2 : Summable (fun a : ℕ => if A < a then g a else 0) :=
      hg_sum.abs.of_norm_bounded_eventually (Filter.Eventually.of_forall fun a => by
        rw [Real.norm_eq_abs]; split_ifs <;> simp)
    have hts1 : (∑' a : ℕ, if a ∈ Finset.range (A + 1) then g a else 0) = ∑ a ∈ Finset.range (A + 1), g a := by
      rw [tsum_eq_sum (s := Finset.range (A + 1)) (fun a ha => ite_eq_right ha)]
      exact Finset.sum_congr rfl fun a ha => ite_eq_left ha
    have heq : (∑' a : ℕ, g a) =
        ∑' a : ℕ, ((if a ∈ Finset.range (A + 1) then g a else 0) + (if A < a then g a else 0)) :=
      tsum_congr h1
    rw [hs1.tsum_add hs2, hts1] at heq
    linarith
  have htail_g : |∑' a : ℕ, if A < a then g a else 0| ≤ 32 * (A : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have hnat : Summable (fun a : ℕ => (16 : ℝ) * (a : ℝ) ^ (-(3 / 2 : ℝ))) :=
      ((Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)).congr fun n => by
        rw [Real.rpow_neg (Nat.cast_nonneg n), inv_eq_one_div]).mul_left 16
    have hs_dom : Summable (fun a : ℕ => if A < a then (16 : ℝ) * (a : ℝ) ^ (-(3 / 2 : ℝ)) else 0) :=
      hnat.of_nonneg_of_le (fun a => by split_ifs <;> positivity) (fun a => by split_ifs <;> simp; positivity)
    have hs_abs : Summable (fun a : ℕ => |if A < a then g a else 0|) :=
      hs_dom.of_nonneg_of_le (fun _ => abs_nonneg _) fun a => by
        split_ifs
        · dsimp only [g]; split_ifs
          · rw [abs_div, abs_of_nonneg (show (0 : ℝ) ≤ (Nat.totient a : ℝ) ^ 2 by positivity)]
            exact abs_moebius_div_totient_sq_le a
          · rw [abs_zero]; positivity
        · rw [abs_zero]
    calc |∑' a : ℕ, if A < a then g a else 0|
        ≤ ∑' a : ℕ, |if A < a then g a else 0| :=
          Real.norm_eq_abs _ ▸ norm_tsum_le_tsum_norm (by simpa only [Real.norm_eq_abs] using hs_abs)
      _ ≤ ∑' a : ℕ, if A < a then (16 : ℝ) * (a : ℝ) ^ (-(3 / 2 : ℝ)) else 0 := by
          refine hs_abs.tsum_le_tsum (fun a => ?_) hs_dom
          split_ifs
          · dsimp only [g]; split_ifs
            · rw [abs_div, abs_of_nonneg (show (0 : ℝ) ≤ (Nat.totient a : ℝ) ^ 2 by positivity)]
              exact abs_moebius_div_totient_sq_le a
            · rw [abs_zero]; positivity
          · rw [abs_zero]
      _ ≤ 32 * (A : ℝ) ^ (-(1 / 2 : ℝ)) := tail_sum_rpow_neg_three_halves A hA1
  have hA12 : (A : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 2 * (X : ℝ) ^ (-(1 / 8 : ℝ)) := by
    have h1 : (A : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ((X : ℝ) ^ (1 / 4 : ℝ) / 2) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hA_ge (by norm_num)
    have h2 : ((X : ℝ) ^ (1 / 4 : ℝ) / 2) ^ (-(1 / 2 : ℝ)) = (2 : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (-(1 / 8 : ℝ)) := by
      rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_mul hXpos.le,
        Real.rpow_neg (by norm_num), div_inv_eq_mul, mul_comm]; norm_num
    have h2le : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
      calc (2 : ℝ) ^ (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right h2le (by positivity))
  change ((K : ℝ) / (Nat.totient K : ℝ)) * |(∑ a ∈ Finset.range (A + 1), g a) - ∑' a : ℕ, g a| ≤ _
  rw [hsub, abs_neg]
  calc ((K : ℝ) / (Nat.totient K : ℝ)) * |∑' a : ℕ, if A < a then g a else 0|
      ≤ (Cfo * (K : ℝ) ^ (1 / 10000 : ℝ)) * (32 * (2 * (X : ℝ) ^ (-(1 / 8 : ℝ)))) :=
        mul_le_mul hKphi_le (htail_g.trans (mul_le_mul_of_nonneg_left hA12 (by norm_num)))
          (abs_nonneg _) (by positivity)
    _ = 64 * Cfo * (K : ℝ) ^ (1 / 10000 : ℝ) * (X : ℝ) ^ (-(1 / 8 : ℝ)) := by ring
    _ ≤ 64 * Cfo * (K : ℝ) ^ (1 / 10000 : ℝ) * (X : ℝ) ^ (-(1 / 8 : ℝ)) * (1 + Real.log (X : ℝ)) ^ 2 := by
        have hsq1 : (1 : ℝ) ≤ (1 + Real.log (X : ℝ)) ^ 2 := by nlinarith
        exact le_mul_of_one_le_right (by positivity) hsq1

/-- Part 2b head error: replacing inner `-μ(b) log b / b` sum by `(K * a) / φ(K * a)` for `a ≤ A`. -/
private lemma head_mu_log_div_bound {C₁ : ℝ} (hC₁ : 0 < C₁)
    (hCop2 : ∀ (H Y : ℕ), 1 ≤ H → 1 ≤ Y →
      |(∑ n ∈ Finset.Icc 1 Y, if n.Coprime H then -(μ n : ℝ) * Real.log (n : ℝ) / (n : ℝ) else 0) -
        ((H : ℝ) / (Nat.totient H : ℝ))| ≤
        C₁ * (H : ℝ) ^ (1 / 10000 : ℝ) * (Y : ℝ) ^ (-(1 / 5 : ℝ)) * (1 + Real.log (Y : ℝ)))
    {K X : ℕ} (hK : 1 ≤ K) (hX : 1 ≤ X) :
    let A := ⌊(X : ℝ) ^ (1 / 4 : ℝ)⌋₊
    let S_all := (Finset.Icc 1 X).filter (fun a => a.Coprime K)
    |(∑ a ∈ S_all.filter (fun a => a ≤ A),
        ((μ a : ℝ) / ((a : ℝ) * (Nat.totient a : ℝ))) *
          (∑ b ∈ Finset.Icc 1 (X / a), if b.Coprime (K * a) then -(μ b : ℝ) * Real.log (b : ℝ) / (b : ℝ) else 0)) -
      (∑ a ∈ S_all.filter (fun a => a ≤ A),
        ((μ a : ℝ) / ((a : ℝ) * (Nat.totient a : ℝ))) * (((K * a : ℕ) : ℝ) / (Nat.totient (K * a) : ℝ)))| ≤
      24 * C₁ * (K : ℝ) ^ (1 / 10000 : ℝ) * (X : ℝ) ^ (-(1 / 8 : ℝ)) * (1 + Real.log (X : ℝ)) ^ 2 := by
  intro A S_all
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hX1
  have hA_le_X : A ≤ X := by
    have hA_le : (A : ℝ) ≤ (X : ℝ) ^ (1 / 4 : ℝ) := Nat.floor_le (by positivity)
    exact_mod_cast hA_le.trans ((Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
  rw [← Finset.sum_sub_distrib]
  calc _ ≤ ∑ a ∈ S_all.filter (fun a => a ≤ A),
        |((μ a : ℝ) / ((a : ℝ) * (Nat.totient a : ℝ))) *
          ((∑ b ∈ Finset.Icc 1 (X / a), if b.Coprime (K * a) then -(μ b : ℝ) * Real.log (b : ℝ) / (b : ℝ) else 0) -
            (((K * a : ℕ) : ℝ) / (Nat.totient (K * a) : ℝ)))| :=
        (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun a _ => by ring_nf)
    _ ≤ ∑ a ∈ S_all.filter (fun a => a ≤ A),
        (4 * (a : ℝ) ^ (-(7 / 4 : ℝ))) *
          (2 * C₁ * (K : ℝ) ^ (1 / 10000 : ℝ) * (X : ℝ) ^ (-(1 / 8 : ℝ)) * (1 + Real.log (X : ℝ))) := by
        refine Finset.sum_le_sum fun a ha => ?_
        rcases Finset.mem_filter.mp ha with ⟨haS, haA⟩
        have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp haS).1).1
        have hXa1 : 1 ≤ X / a := Nat.div_pos (le_trans haA hA_le_X) ha1
        have hinner := hCop2 (K * a) (X / a) (Nat.mul_pos hK ha1) hXa1
        have hlog_le : 1 + Real.log ((X / a : ℕ) : ℝ) ≤ 1 + Real.log (X : ℝ) := by
          have hle : ((X / a : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast Nat.div_le_self X a
          linarith [Real.log_le_log (Nat.cast_pos.mpr hXa1) hle]
        have hinner' : |(∑ b ∈ Finset.Icc 1 (X / a), if b.Coprime (K * a) then -(μ b : ℝ) * Real.log (b : ℝ) / (b : ℝ) else 0) -
            (((K * a : ℕ) : ℝ) / (Nat.totient (K * a) : ℝ))| ≤
            2 * C₁ * (K : ℝ) ^ (1 / 10000 : ℝ) * (X : ℝ) ^ (-(1 / 8 : ℝ)) * (1 + Real.log (X : ℝ)) := by
          calc _ ≤ C₁ * ((K * a : ℕ) : ℝ) ^ (1 / 10000 : ℝ) * ((X / a : ℕ) : ℝ) ^ (-(1 / 5 : ℝ)) *
                (1 + Real.log ((X / a : ℕ) : ℝ)) := hinner
            _ ≤ C₁ * (2 * (K : ℝ) ^ (1 / 10000 : ℝ) * (X : ℝ) ^ (-(1 / 8 : ℝ))) * (1 + Real.log (X : ℝ)) := by
                have h1 := mul_le_mul_of_nonneg_left (head_exp_bound hK hX ha1 haA) hC₁.le
                have h2 : C₁ * ((K * a : ℕ) : ℝ) ^ (1 / 10000 : ℝ) * ((X / a : ℕ) : ℝ) ^ (-(1 / 5 : ℝ)) ≤
                    C₁ * (2 * (K : ℝ) ^ (1 / 10000 : ℝ) * (X : ℝ) ^ (-(1 / 8 : ℝ))) := by
                  linarith [show C₁ * ((K * a : ℕ) : ℝ) ^ (1 / 10000 : ℝ) * ((X / a : ℕ) : ℝ) ^ (-(1 / 5 : ℝ)) =
                    C₁ * (((K * a : ℕ) : ℝ) ^ (1 / 10000 : ℝ) * ((X / a : ℕ) : ℝ) ^ (-(1 / 5 : ℝ))) by ring]
                exact mul_le_mul h2 hlog_le (by linarith [Real.log_nonneg (by exact_mod_cast hXa1 : (1 : ℝ) ≤ ((X / a : ℕ) : ℝ))]) (by positivity)
            _ = 2 * C₁ * (K : ℝ) ^ (1 / 10000 : ℝ) * (X : ℝ) ^ (-(1 / 8 : ℝ)) * (1 + Real.log (X : ℝ)) := by ring
        have hcoef : |(μ a : ℝ) / ((a : ℝ) * (Nat.totient a : ℝ))| ≤ 4 * (a : ℝ) ^ (-(7 / 4 : ℝ)) := by
          rw [abs_div, abs_of_nonneg (show (0 : ℝ) ≤ (a : ℝ) * (Nat.totient a : ℝ) by positivity)]
          exact abs_moebius_div_mul_totient_le a
        rw [abs_mul]
        exact mul_le_mul hcoef hinner' (abs_nonneg _) (by positivity)
    _ ≤ (∑ a ∈ Finset.Icc 1 X, (a : ℝ) ^ (-(7 / 4 : ℝ))) *
        (8 * C₁ * (K : ℝ) ^ (1 / 10000 : ℝ) * (X : ℝ) ^ (-(1 / 8 : ℝ)) * (1 + Real.log (X : ℝ))) := by
        have hrew : ∀ a ∈ S_all.filter (fun a => a ≤ A),
            (4 * (a : ℝ) ^ (-(7 / 4 : ℝ))) *
              (2 * C₁ * (K : ℝ) ^ (1 / 10000 : ℝ) * (X : ℝ) ^ (-(1 / 8 : ℝ)) * (1 + Real.log (X : ℝ))) =
            (a : ℝ) ^ (-(7 / 4 : ℝ)) *
              (8 * C₁ * (K : ℝ) ^ (1 / 10000 : ℝ) * (X : ℝ) ^ (-(1 / 8 : ℝ)) * (1 + Real.log (X : ℝ))) := fun _ _ => by ring
        rw [Finset.sum_congr rfl hrew, ← Finset.sum_mul]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun a ha => (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1)
          (fun _ _ _ => by positivity)
    _ ≤ 3 * (8 * C₁ * (K : ℝ) ^ (1 / 10000 : ℝ) * (X : ℝ) ^ (-(1 / 8 : ℝ)) * (1 + Real.log (X : ℝ))) :=
        mul_le_mul_of_nonneg_right (sum_Icc_rpow_neg_seven_quarters_le X) (by positivity)
    _ ≤ 24 * C₁ * (K : ℝ) ^ (1 / 10000 : ℝ) * (X : ℝ) ^ (-(1 / 8 : ℝ)) * (1 + Real.log (X : ℝ)) ^ 2 := by
        have hpos : 0 ≤ 24 * C₁ * (K : ℝ) ^ (1 / 10000 : ℝ) * (X : ℝ) ^ (-(1 / 8 : ℝ)) * (1 + Real.log (X : ℝ)) := by positivity
        nlinarith

/-- Part 2b tail error: `a > A` contribution to the `-log b` convolution sum. -/
private lemma tail_mu_log_div_bound {K X : ℕ} (hK : 1 ≤ K) (hX : 1 ≤ X) :
    let A := ⌊(X : ℝ) ^ (1 / 4 : ℝ)⌋₊
    let S_all := (Finset.Icc 1 X).filter (fun a => a.Coprime K)
    |∑ a ∈ S_all.filter (fun a => ¬ a ≤ A),
        ((μ a : ℝ) / ((a : ℝ) * (Nat.totient a : ℝ))) *
          (∑ b ∈ Finset.Icc 1 (X / a), if b.Coprime (K * a) then -(μ b : ℝ) * Real.log (b : ℝ) / (b : ℝ) else 0)| ≤
      16 * (K : ℝ) ^ (1 / 10000 : ℝ) * (X : ℝ) ^ (-(1 / 8 : ℝ)) * (1 + Real.log (X : ℝ)) ^ 2 := by
  intro A S_all
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hXpos : (0 : ℝ) < (X : ℝ) := by linarith
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hKpow1 : (1 : ℝ) ≤ (K : ℝ) ^ (1 / 10000 : ℝ) := Real.one_le_rpow hK1 (by norm_num)
  have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hX1
  have hA1 : 1 ≤ A := Nat.le_floor (Real.one_le_rpow hX1 (by norm_num))
  have hA_ge : (X : ℝ) ^ (1 / 4 : ℝ) / 2 ≤ (A : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((X : ℝ) ^ (1 / 4 : ℝ))
    have hA1R : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA1
    dsimp only [A] at hA1R ⊢; linarith
  have htail_A34 : (A : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 2 * (X : ℝ) ^ (-(1 / 8 : ℝ)) := by
    have h1 : (A : ℝ) ^ (-(3 / 4 : ℝ)) ≤ ((X : ℝ) ^ (1 / 4 : ℝ) / 2) ^ (-(3 / 4 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hA_ge (by norm_num)
    have h2 : ((X : ℝ) ^ (1 / 4 : ℝ) / 2) ^ (-(3 / 4 : ℝ)) = (2 : ℝ) ^ (3 / 4 : ℝ) * (X : ℝ) ^ (-(3 / 16 : ℝ)) := by
      rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_mul hXpos.le,
        Real.rpow_neg (by norm_num), div_inv_eq_mul, mul_comm]; norm_num
    have h2le : (2 : ℝ) ^ (3 / 4 : ℝ) ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (3 / 4 : ℝ) ≤ 1)).trans_eq (Real.rpow_one 2)
    have hXle : (X : ℝ) ^ (-(3 / 16 : ℝ)) ≤ (X : ℝ) ^ (-(1 / 8 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
    rw [h2] at h1
    exact h1.trans (mul_le_mul h2le hXle (by positivity) (by norm_num))
  calc _ ≤ ∑ a ∈ S_all.filter (fun a => ¬ a ≤ A),
        |((μ a : ℝ) / ((a : ℝ) * (Nat.totient a : ℝ))) *
          (∑ b ∈ Finset.Icc 1 (X / a), if b.Coprime (K * a) then -(μ b : ℝ) * Real.log (b : ℝ) / (b : ℝ) else 0)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a ∈ S_all.filter (fun a => ¬ a ≤ A),
        (4 * (a : ℝ) ^ (-(7 / 4 : ℝ))) * (1 + Real.log (X : ℝ)) ^ 2 := by
        refine Finset.sum_le_sum fun a ha => ?_
        have hcoef : |(μ a : ℝ) / ((a : ℝ) * (Nat.totient a : ℝ))| ≤ 4 * (a : ℝ) ^ (-(7 / 4 : ℝ)) := by
          rw [abs_div, abs_of_nonneg (show (0 : ℝ) ≤ (a : ℝ) * (Nat.totient a : ℝ) by positivity)]
          exact abs_moebius_div_mul_totient_le a
        have hinner : |∑ b ∈ Finset.Icc 1 (X / a), if b.Coprime (K * a) then -(μ b : ℝ) * Real.log (b : ℝ) / (b : ℝ) else 0| ≤
            (1 + Real.log (X : ℝ)) ^ 2 := by
          calc _ ≤ ∑ b ∈ Finset.Icc 1 (X / a), |if b.Coprime (K * a) then -(μ b : ℝ) * Real.log (b : ℝ) / (b : ℝ) else 0| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ b ∈ Finset.Icc 1 X, (1 + Real.log (X : ℝ)) * ((1 : ℝ) / (b : ℝ)) := by
                refine (Finset.sum_le_sum fun b hb => ?_).trans
                  (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.div_le_self X a))
                    (fun _ _ _ => by positivity))
                have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hb).1
                have hbX : (b : ℝ) ≤ (X : ℝ) := by
                  exact_mod_cast le_trans (Finset.mem_Icc.mp hb).2 (Nat.div_le_self X a)
                split_ifs
                · rw [abs_div, abs_mul, abs_neg, abs_of_nonneg (Real.log_nonneg hb1),
                    abs_of_nonneg (show (0 : ℝ) ≤ (b : ℝ) by positivity)]
                  have hmu1 : |(μ b : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := b)
                  have hlogb : Real.log (b : ℝ) ≤ 1 + Real.log (X : ℝ) := by linarith [Real.log_le_log (by linarith) hbX]
                  have hnum : |(μ b : ℝ)| * Real.log (b : ℝ) ≤ 1 + Real.log (X : ℝ) :=
                    (mul_le_mul hmu1 hlogb (Real.log_nonneg hb1) zero_le_one).trans_eq (one_mul _)
                  rw [mul_one_div]
                  exact div_le_div_of_nonneg_right hnum (Nat.cast_nonneg b)
                · rw [abs_zero]; positivity
            _ = (1 + Real.log (X : ℝ)) * ∑ b ∈ Finset.Icc 1 X, (1 : ℝ) / (b : ℝ) := (Finset.mul_sum _ _ _).symm
            _ ≤ (1 + Real.log (X : ℝ)) * (1 + Real.log (X : ℝ)) := by
                refine mul_le_mul_of_nonneg_left ?_ (by linarith)
                simpa only [Nat.max_eq_right hX] using sum_Icc_inv_le X
            _ = (1 + Real.log (X : ℝ)) ^ 2 := by ring
        rw [abs_mul]
        exact mul_le_mul hcoef hinner (abs_nonneg _) (by positivity)
    _ ≤ (∑ a ∈ Finset.Ioc A X, (a : ℝ) ^ (-(7 / 4 : ℝ))) * (4 * (1 + Real.log (X : ℝ)) ^ 2) := by
        have hrew : ∀ a ∈ S_all.filter (fun a => ¬ a ≤ A),
            (4 * (a : ℝ) ^ (-(7 / 4 : ℝ))) * (1 + Real.log (X : ℝ)) ^ 2 =
            (a : ℝ) ^ (-(7 / 4 : ℝ)) * (4 * (1 + Real.log (X : ℝ)) ^ 2) := fun _ _ => by ring
        rw [Finset.sum_congr rfl hrew, ← Finset.sum_mul]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
        intro a ha
        rcases Finset.mem_filter.mp ha with ⟨haS, hngt⟩
        have haI := Finset.mem_Icc.mp (Finset.mem_filter.mp haS).1
        exact Finset.mem_Ioc.mpr ⟨by omega, haI.2⟩
    _ ≤ ((4 / 3 : ℝ) * (2 * (X : ℝ) ^ (-(1 / 8 : ℝ)))) * (4 * (1 + Real.log (X : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_right ((sum_Ioc_rpow_neg_seven_quarters_le A X hA1).trans
          (mul_le_mul_of_nonneg_left htail_A34 (by norm_num))) (by positivity)
    _ ≤ 16 * (K : ℝ) ^ (1 / 10000 : ℝ) * (X : ℝ) ^ (-(1 / 8 : ℝ)) * (1 + Real.log (X : ℝ)) ^ 2 := by
        have hpos : 0 ≤ (X : ℝ) ^ (-(1 / 8 : ℝ)) * (1 + Real.log (X : ℝ)) ^ 2 := by positivity
        nlinarith

/-- Part 2b helper: main `-log b` convolution sum minus `S0 K`. -/
private lemma weighted_mu_log_div_main_bound {C₁ Cfo : ℝ} (hC₁ : 0 < C₁) (hCfo : 0 < Cfo)
    (hCop2 : ∀ (H Y : ℕ), 1 ≤ H → 1 ≤ Y →
      |(∑ n ∈ Finset.Icc 1 Y, if n.Coprime H then -(μ n : ℝ) * Real.log (n : ℝ) / (n : ℝ) else 0) -
        ((H : ℝ) / (Nat.totient H : ℝ))| ≤
        C₁ * (H : ℝ) ^ (1 / 10000 : ℝ) * (Y : ℝ) ^ (-(1 / 5 : ℝ)) * (1 + Real.log (Y : ℝ)))
    (hqfo : ∀ (q : ℕ) [NeZero q], ∏ p ∈ q.primeFactors, (1 - (p : ℝ) ^ (-(1 : ℝ)))⁻¹ ≤ Cfo * (q : ℝ) ^ (1 / 10000 : ℝ))
    {K X : ℕ} (hK2 : 2 ≤ K) (hKeven : Even K) (hX : 1 ≤ X) :
    |(∑ a ∈ (Finset.Icc 1 X).filter (fun a => a.Coprime K),
        ((μ a : ℝ) / ((a : ℝ) * (Nat.totient a : ℝ))) *
          (∑ b ∈ Finset.Icc 1 (X / a), if b.Coprime (K * a) then -(μ b : ℝ) * Real.log (b : ℝ) / (b : ℝ) else 0)) - S0 K| ≤
      (24 * C₁ + 16 + 64 * Cfo) * (K : ℝ) ^ (1 / 10000 : ℝ) * (X : ℝ) ^ (-(1 / 8 : ℝ)) * (1 + Real.log (X : ℝ)) ^ 2 := by
  have hK : 1 ≤ K := by omega
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  let A : ℕ := ⌊(X : ℝ) ^ (1 / 4 : ℝ)⌋₊
  have hA_le_X : A ≤ X := by
    have hA_le : (A : ℝ) ≤ (X : ℝ) ^ (1 / 4 : ℝ) := Nat.floor_le (by positivity)
    exact_mod_cast hA_le.trans ((Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
  let S_all := (Finset.Icc 1 X).filter (fun a => a.Coprime K)
  rw [← Finset.sum_filter_add_sum_filter_not S_all (fun a => a ≤ A)]
  have hhead_main_eq : ∑ a ∈ S_all.filter (fun a => a ≤ A),
      ((μ a : ℝ) / ((a : ℝ) * (Nat.totient a : ℝ))) * (((K * a : ℕ) : ℝ) / (Nat.totient (K * a) : ℝ)) =
      ((K : ℝ) / (Nat.totient K : ℝ)) *
        ∑ a ∈ Finset.range (A + 1), if a.Coprime K then (μ a : ℝ) / (Nat.totient a : ℝ) ^ 2 else 0 := by
    rw [← Finset.sum_filter, Finset.mul_sum]
    have hset : S_all.filter (fun a => a ≤ A) = (Finset.range (A + 1)).filter (fun a => a.Coprime K) := by
      ext a; simp only [S_all, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
      constructor
      · rintro ⟨⟨⟨_, _⟩, hcop⟩, haA⟩; exact ⟨by omega, hcop⟩
      · rintro ⟨hlt, hcop⟩
        have ha0 : a ≠ 0 := by intro h0; subst h0; rw [Nat.coprime_zero_left] at hcop; omega
        exact ⟨⟨⟨by omega, le_trans (by omega : a ≤ A) hA_le_X⟩, hcop⟩, by omega⟩
    rw [hset]
    refine Finset.sum_congr rfl fun a ha => ?_
    rcases Finset.mem_filter.mp ha with ⟨_, hcop⟩
    have ha0 : a ≠ 0 := by intro h0; subst h0; rw [Nat.coprime_zero_left] at hcop; omega
    have hphi_mul : Nat.totient (K * a) = Nat.totient K * Nat.totient a := Nat.totient_mul hcop.symm
    have haR : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha0
    have hphiK : (Nat.totient K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (by omega)).ne'
    have hphia : (Nat.totient a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero ha0)).ne'
    rw [hphi_mul, Nat.cast_mul, Nat.cast_mul]
    field_simp [haR, hphiK, hphia]
  set H_sum := ∑ a ∈ S_all.filter (fun a => a ≤ A),
      ((μ a : ℝ) / ((a : ℝ) * (Nat.totient a : ℝ))) *
        (∑ b ∈ Finset.Icc 1 (X / a), if b.Coprime (K * a) then -(μ b : ℝ) * Real.log (b : ℝ) / (b : ℝ) else 0)
  set T_sum := ∑ a ∈ S_all.filter (fun a => ¬ a ≤ A),
      ((μ a : ℝ) / ((a : ℝ) * (Nat.totient a : ℝ))) *
        (∑ b ∈ Finset.Icc 1 (X / a), if b.Coprime (K * a) then -(μ b : ℝ) * Real.log (b : ℝ) / (b : ℝ) else 0)
  set M_sum := ∑ a ∈ S_all.filter (fun a => a ≤ A),
      ((μ a : ℝ) / ((a : ℝ) * (Nat.totient a : ℝ))) * (((K * a : ℕ) : ℝ) / (Nat.totient (K * a) : ℝ))
  have hhead_err : |H_sum - M_sum| ≤
      24 * C₁ * (K : ℝ) ^ (1 / 10000 : ℝ) * (X : ℝ) ^ (-(1 / 8 : ℝ)) * (1 + Real.log (X : ℝ)) ^ 2 :=
    head_mu_log_div_bound hC₁ hCop2 hK hX
  have hmain_diff : |M_sum - S0 K| ≤
      64 * Cfo * (K : ℝ) ^ (1 / 10000 : ℝ) * (X : ℝ) ^ (-(1 / 8 : ℝ)) * (1 + Real.log (X : ℝ)) ^ 2 := by
    rw [hhead_main_eq]; exact main_tail_S0_bound hCfo hqfo hK2 hKeven hX
  have htail_2b : |T_sum| ≤
      16 * (K : ℝ) ^ (1 / 10000 : ℝ) * (X : ℝ) ^ (-(1 / 8 : ℝ)) * (1 + Real.log (X : ℝ)) ^ 2 :=
    tail_mu_log_div_bound hK hX
  have hdecomp : H_sum + T_sum - S0 K = (H_sum - M_sum) + (M_sum - S0 K) + T_sum := by ring
  rw [hdecomp]
  calc |(H_sum - M_sum) + (M_sum - S0 K) + T_sum|
      ≤ |(H_sum - M_sum) + (M_sum - S0 K)| + |T_sum| := abs_add_le _ _
    _ ≤ |H_sum - M_sum| + |M_sum - S0 K| + |T_sum| := add_le_add (abs_add_le _ _) le_rfl
    _ ≤ 24 * C₁ * (K : ℝ) ^ (1 / 10000 : ℝ) * (X : ℝ) ^ (-(1 / 8 : ℝ)) * (1 + Real.log (X : ℝ)) ^ 2 +
        64 * Cfo * (K : ℝ) ^ (1 / 10000 : ℝ) * (X : ℝ) ^ (-(1 / 8 : ℝ)) * (1 + Real.log (X : ℝ)) ^ 2 +
        16 * (K : ℝ) ^ (1 / 10000 : ℝ) * (X : ℝ) ^ (-(1 / 8 : ℝ)) * (1 + Real.log (X : ℝ)) ^ 2 :=
        (add_le_add (add_le_add hhead_err hmain_diff) htail_2b)
    _ = (24 * C₁ + 16 + 64 * Cfo) * (K : ℝ) ^ (1 / 10000 : ℝ) * (X : ℝ) ^ (-(1 / 8 : ℝ)) * (1 + Real.log (X : ℝ)) ^ 2 := by
        ring

/-- Coprime Möbius–totient bounds for `∑_{k ≤ X, k ⊥ K} μ(k) / φ(k)` and
`∑_{k ≤ X, k ⊥ K} -(μ(k) log k) / φ(k) - S0 K` under GRH. -/
theorem sum_moebius_div_totient_coprime_bounds (hGRH : GoldbachQuasiRh.q7f (1 / 2 : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K X : ℕ), 1 ≤ K → 1 ≤ X →
      |∑ k ∈ Finset.Icc 1 X, if k.Coprime K then (μ k : ℝ) / (Nat.totient k : ℝ) else 0| ≤
        C * (K : ℝ) ^ (1 / 10000 : ℝ) * (X : ℝ) ^ (-(1 / 8 : ℝ)) * (1 + Real.log (X : ℝ)) ∧
      (2 ≤ K → Even K →
        |(∑ k ∈ Finset.Icc 1 X, if k.Coprime K then -(μ k : ℝ) * Real.log (k : ℝ) / (Nat.totient k : ℝ) else 0) - S0 K| ≤
          C * (K : ℝ) ^ (1 / 10000 : ℝ) * (X : ℝ) ^ (-(1 / 8 : ℝ)) * (1 + Real.log (X : ℝ)) ^ 2) := by
  obtain ⟨C₁, hC₁, hCop⟩ := coprime_moebius_div_and_log_bounds hGRH
  obtain ⟨Cfo, hCfo, hqfo⟩ := GoldbachQuasiRh.qfo (o := 1) (l := 1 / 10000) (by norm_num) (by norm_num)
  refine ⟨100 * (C₁ + Cfo + 1), by positivity, fun K X hK hX => ?_⟩
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hX1
  have hmu_div_weighted : ∀ (w : ℕ → ℝ) (W_max : ℝ), 0 ≤ W_max →
      (∀ a ∈ Finset.Icc 1 X, |w a| ≤ W_max) →
      |∑ a ∈ (Finset.Icc 1 X).filter (fun a => a.Coprime K),
          w a * ((μ a : ℝ) / ((a : ℝ) * (Nat.totient a : ℝ))) *
            (∑ b ∈ Finset.Icc 1 (X / a), if b.Coprime (K * a) then (μ b : ℝ) / (b : ℝ) else 0)| ≤
        W_max * (24 * C₁ + 16) * (K : ℝ) ^ (1 / 10000 : ℝ) * (X : ℝ) ^ (-(1 / 8 : ℝ)) * (1 + Real.log (X : ℝ)) :=
    weighted_mu_div_bound hC₁ (fun H Y hH hY => (hCop H Y hH hY).1) hK hX
  constructor
  · -- Part 1: `|∑_{k ≤ X, k ⊥ K} μ(k) / φ(k)|`
    have hrew : (∑ k ∈ Finset.Icc 1 X, if k.Coprime K then (μ k : ℝ) / (Nat.totient k : ℝ) else 0) =
        ∑ a ∈ (Finset.Icc 1 X).filter (fun a => a.Coprime K),
          (1 : ℝ) * ((μ a : ℝ) / ((a : ℝ) * (Nat.totient a : ℝ))) *
            (∑ b ∈ Finset.Icc 1 (X / a), if b.Coprime (K * a) then (μ b : ℝ) / (b : ℝ) else 0) := by
      have h1 : (∑ k ∈ Finset.Icc 1 X, if k.Coprime K then (μ k : ℝ) / (Nat.totient k : ℝ) else 0) =
          ∑ k ∈ Finset.Icc 1 X, if k.Coprime K then
            ∑ a ∈ k.divisors.filter (fun a => a.Coprime (k / a)),
              ((μ a : ℝ) / ((a : ℝ) * (Nat.totient a : ℝ))) * ((μ (k / a) : ℝ) / ((k / a : ℕ) : ℝ)) else 0 := by
        refine Finset.sum_congr rfl fun k hk => ?_
        split_ifs
        · exact moebius_div_totient_eq_sum (Finset.mem_Icc.mp hk).1
        · rfl
      rw [h1, coprime_factor_bij K X (fun a b => ((μ a : ℝ) / ((a : ℝ) * (Nat.totient a : ℝ))) * ((μ b : ℝ) / (b : ℝ)))]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [one_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by split_ifs <;> ring
    rw [hrew]
    have hbd := hmu_div_weighted (fun _ => 1) 1 zero_le_one (fun _ _ => by norm_num)
    rw [one_mul] at hbd
    exact hbd.trans (by
      have hpos : 0 ≤ (K : ℝ) ^ (1 / 10000 : ℝ) * (X : ℝ) ^ (-(1 / 8 : ℝ)) * (1 + Real.log (X : ℝ)) := by positivity
      nlinarith)
  · -- Part 2: `|(-∑_{k ≤ X, k ⊥ K} μ(k) log k / φ(k)) - S0 K|` for even `K ≥ 2`
    intro hK2 hKeven
    have hsplit_log : (∑ k ∈ Finset.Icc 1 X, if k.Coprime K then -(μ k : ℝ) * Real.log (k : ℝ) / (Nat.totient k : ℝ) else 0) =
        (∑ a ∈ (Finset.Icc 1 X).filter (fun a => a.Coprime K),
          (-Real.log (a : ℝ)) * ((μ a : ℝ) / ((a : ℝ) * (Nat.totient a : ℝ))) *
            (∑ b ∈ Finset.Icc 1 (X / a), if b.Coprime (K * a) then (μ b : ℝ) / (b : ℝ) else 0)) +
        (∑ a ∈ (Finset.Icc 1 X).filter (fun a => a.Coprime K),
          ((μ a : ℝ) / ((a : ℝ) * (Nat.totient a : ℝ))) *
            (∑ b ∈ Finset.Icc 1 (X / a), if b.Coprime (K * a) then -(μ b : ℝ) * Real.log (b : ℝ) / (b : ℝ) else 0)) := by
      have h1 : (∑ k ∈ Finset.Icc 1 X, if k.Coprime K then -(μ k : ℝ) * Real.log (k : ℝ) / (Nat.totient k : ℝ) else 0) =
          (∑ k ∈ Finset.Icc 1 X, if k.Coprime K then
            ∑ a ∈ k.divisors.filter (fun a => a.Coprime (k / a)),
              (-Real.log (a : ℝ)) * ((μ a : ℝ) / ((a : ℝ) * (Nat.totient a : ℝ))) * ((μ (k / a) : ℝ) / ((k / a : ℕ) : ℝ)) else 0) +
          (∑ k ∈ Finset.Icc 1 X, if k.Coprime K then
            ∑ a ∈ k.divisors.filter (fun a => a.Coprime (k / a)),
              ((μ a : ℝ) / ((a : ℝ) * (Nat.totient a : ℝ))) * (-(μ (k / a) : ℝ) * Real.log ((k / a : ℕ) : ℝ) / ((k / a : ℕ) : ℝ)) else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        split_ifs
        · rw [← Finset.sum_add_distrib]
          have hconv := moebius_div_totient_eq_sum hk1
          have hmul_log : -(μ k : ℝ) * Real.log (k : ℝ) / (Nat.totient k : ℝ) =
              ((μ k : ℝ) / (Nat.totient k : ℝ)) * (-Real.log (k : ℝ)) := by ring
          rw [hmul_log, hconv, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a ha => ?_
          have hadvd : a ∣ k := (Nat.mem_divisors.mp (Finset.mem_filter.mp ha).1).1
          have ha0 : a ≠ 0 := ne_zero_of_dvd_ne_zero (by omega) hadvd
          have hmul : a * (k / a) = k := Nat.mul_div_cancel' hadvd
          have hb0 : k / a ≠ 0 := by intro h; rw [h, mul_zero] at hmul; omega
          have hlogk : Real.log (k : ℝ) = Real.log (a : ℝ) + Real.log ((k / a : ℕ) : ℝ) := by
            conv_lhs => rw [← hmul]
            rw [Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr ha0) (Nat.cast_ne_zero.mpr hb0)]
          rw [hlogk]; ring
        · simp
      rw [h1,
        coprime_factor_bij K X (fun a b => (-Real.log (a : ℝ)) * ((μ a : ℝ) / ((a : ℝ) * (Nat.totient a : ℝ))) * ((μ b : ℝ) / (b : ℝ))),
        coprime_factor_bij K X (fun a b => ((μ a : ℝ) / ((a : ℝ) * (Nat.totient a : ℝ))) * (-(μ b : ℝ) * Real.log (b : ℝ) / (b : ℝ)))]
      congr 1
      · refine Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by split_ifs <;> ring
      · refine Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by split_ifs <;> ring
    rw [hsplit_log]
    have h2a : |∑ a ∈ (Finset.Icc 1 X).filter (fun a => a.Coprime K),
        (-Real.log (a : ℝ)) * ((μ a : ℝ) / ((a : ℝ) * (Nat.totient a : ℝ))) *
          (∑ b ∈ Finset.Icc 1 (X / a), if b.Coprime (K * a) then (μ b : ℝ) / (b : ℝ) else 0)| ≤
        (24 * C₁ + 16) * (K : ℝ) ^ (1 / 10000 : ℝ) * (X : ℝ) ^ (-(1 / 8 : ℝ)) * (1 + Real.log (X : ℝ)) ^ 2 := by
      have hbd := hmu_div_weighted (fun a => -Real.log (a : ℝ)) (1 + Real.log (X : ℝ)) (by linarith) fun a ha => by
        have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp ha).1
        have haX : (a : ℝ) ≤ (X : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp ha).2
        rw [abs_neg, abs_of_nonneg (Real.log_nonneg ha1)]
        linarith [Real.log_le_log (by linarith) haX]
      calc _ ≤ (1 + Real.log (X : ℝ)) * (24 * C₁ + 16) * (K : ℝ) ^ (1 / 10000 : ℝ) * (X : ℝ) ^ (-(1 / 8 : ℝ)) * (1 + Real.log (X : ℝ)) := hbd
        _ = (24 * C₁ + 16) * (K : ℝ) ^ (1 / 10000 : ℝ) * (X : ℝ) ^ (-(1 / 8 : ℝ)) * (1 + Real.log (X : ℝ)) ^ 2 := by ring
    have h2b := weighted_mu_log_div_main_bound hC₁ hCfo (fun H Y hH hY => (hCop H Y hH hY).2) hqfo hK2 hKeven hX
    set P2a := ∑ a ∈ (Finset.Icc 1 X).filter (fun a => a.Coprime K),
        (-Real.log (a : ℝ)) * ((μ a : ℝ) / ((a : ℝ) * (Nat.totient a : ℝ))) *
          (∑ b ∈ Finset.Icc 1 (X / a), if b.Coprime (K * a) then (μ b : ℝ) / (b : ℝ) else 0)
    set P2b := ∑ a ∈ (Finset.Icc 1 X).filter (fun a => a.Coprime K),
        ((μ a : ℝ) / ((a : ℝ) * (Nat.totient a : ℝ))) *
          (∑ b ∈ Finset.Icc 1 (X / a), if b.Coprime (K * a) then -(μ b : ℝ) * Real.log (b : ℝ) / (b : ℝ) else 0)
    have hre : P2a + P2b - S0 K = P2a + (P2b - S0 K) := by ring
    rw [hre]
    have hpos : 0 ≤ (K : ℝ) ^ (1 / 10000 : ℝ) * (X : ℝ) ^ (-(1 / 8 : ℝ)) * (1 + Real.log (X : ℝ)) ^ 2 := by positivity
    calc |P2a + (P2b - S0 K)| ≤ |P2a| + |P2b - S0 K| := abs_add_le _ _
      _ ≤ (48 * C₁ + 32 + 64 * Cfo) * (K : ℝ) ^ (1 / 10000 : ℝ) * (X : ℝ) ^ (-(1 / 8 : ℝ)) * (1 + Real.log (X : ℝ)) ^ 2 := by
          linarith [h2a, h2b]
      _ ≤ 100 * (C₁ + Cfo + 1) * (K : ℝ) ^ (1 / 10000 : ℝ) * (X : ℝ) ^ (-(1 / 8 : ℝ)) * (1 + Real.log (X : ℝ)) ^ 2 := by
          nlinarith

end

end KcOmegaTargetModmV2.PrincipalMuPhiRough
