import Conjectures.EmberEdisonNumberTheory.PrimeGap186Conditional.DirichletEstimates

/-
SPDX-License-Identifier: Apache-2.0
Copyright OpenAI and contributors.
Adapted from https://github.com/openai/PrimeGaps186/blob/61340d0b74163003b32756bb16e91d9209a5e330/PrimeGaps186.lean.
-/

private alias gap186AddLeAdd := add_le_add
private alias gap186AddPow := add_pow
private alias gap186IntegralComplexOfReal := integral_complex_ofReal
private alias gap186IntegralOneDivOfPos := integral_one_div_of_pos
private alias gap186MapNeZero := map_ne_zero
private alias gap186MulInvRev := mul_inv_rev
private alias gap186NeZeroOfDvdNeZero := ne_zero_of_dvd_ne_zero
private alias gap186NegApply := neg_apply
private alias gap186PermOfProdEqProd := perm_of_prod_eq_prod
private abbrev gap186Primorial := primorial
private alias gap186SumApply := sum_apply
private alias gap186TendstoRpowAtTop := tendsto_rpow_atTop
private alias gap186TsumSubtype := tsum_subtype

open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise

open MeasureTheory AddChar Filter Metric

section
open Polynomial

universe u v w

namespace PrimeGap186

open Classical in
theorem maskedReciprocalProduct_integer_interval_completion
    (q : ℕ) [NeZero q] (hq : Squarefree q)
    (M : (p : q.primeFactors) → Finset (ZMod p.1))
    (a : (p : q.primeFactors) → ZMod p.1 → ZMod p.1)
    (hM : ∀ p : q.primeFactors, (M p).card ≤ 2)
    (hactive : ∀ p : q.primeFactors, ∃ z ∈ M p, a p z ≠ 0)
    (A : ℤ) (N : ℕ) (w : ℕ → ℂ) :
    let F : ZMod q → ℂ := maskedReciprocalProduct q M a
    let μ : ℂ := (∑ x : ZMod q, F x) / (q : ℂ)
    let V : ℝ := if N = 0 then 0 else
      ‖w (N - 1)‖ + ∑ n ∈ Finset.range (N - 1), ‖w (n + 1) - w n‖
    (‖∑ n ∈ Finset.range N, w n * F ((A + n : ℤ) : ZMod q)‖ ≤
      2 * V * (6 : ℝ) ^ q.primeFactors.card * Real.sqrt (q : ℝ) *
          (1 + Real.log (q : ℝ)) +
        ‖∑ n ∈ Finset.range N, w n‖ * ‖μ‖) ∧
    (∀ h : ZMod q,
      let g : ℕ := Nat.gcd q h.val
      let C : ZMod q → ℂ := fun x => F (x + h) * star (F x)
      ‖∑ n ∈ Finset.range N, w n * C ((A + n : ℤ) : ZMod q)‖ ≤
        (12 : ℝ) ^ q.primeFactors.card * Real.sqrt ((q / g : ℕ) : ℝ) *
          (2 * V * (g.divisors.card : ℝ) * (1 + Real.log (q : ℝ)) +
            (g : ℝ) / (q : ℝ) * ‖∑ n ∈ Finset.range N, w n‖)) := by
  let F : ZMod q → ℂ := maskedReciprocalProduct q M a
  let W : ZMod q → ℂ := integerIntervalResidueWeight q A N w
  let T : ℂ := ∑ n ∈ Finset.range N, w n
  let V : ℝ := if N = 0 then 0 else
    ‖w (N - 1)‖ + ∑ n ∈ Finset.range (N - 1), ‖w (n + 1) - w n‖
  have hspec := integerIntervalResidueWeight_spec q A N w
  have hpair (G : ZMod q → ℂ) :
      (∑ x : ZMod q, W x * G x) =
        ∑ n ∈ Finset.range N, w n * G ((A + n : ℤ) : ZMod q) :=
    hspec.1 G
  have hmass : (∑ x : ZMod q, W x) = T := hspec.2.2.1
  have hl1 (g : ℕ) (hg : g ∣ q) :
      (1 / (q : ℝ)) *
          ∑ ξ ∈ (Finset.univ : Finset (ZMod q)).erase 0,
            ‖ZMod.dft W ξ‖ * (Nat.gcd g ξ.val : ℝ) ≤
        2 * V * (g.divisors.card : ℝ) * (1 + Real.log (q : ℝ)) :=
    (integerIntervalResidueWeight_variation_and_derivative q A N).1 w g hg
  have hcomplete := maskedReciprocalProduct_weighted_completion q hq M a hM hactive W
  have restore (G : ZMod q → ℂ) :
      ‖∑ x : ZMod q, W x * G x‖ ≤
        ‖(∑ x : ZMod q, W x * G x) - T * ((∑ x : ZMod q, G x) / (q : ℂ))‖ +
          ‖T‖ * ‖(∑ x : ZMod q, G x) / (q : ℂ)‖ := by
    simpa only [norm_mul] using
      norm_le_norm_sub_add (∑ x : ZMod q, W x * G x)
        (T * ((∑ x : ZMod q, G x) / (q : ℂ)))
  refine ⟨?_, ?_⟩
  · have hweight :
        (1 / (q : ℝ)) *
            ∑ ξ ∈ (Finset.univ : Finset (ZMod q)).erase 0, ‖ZMod.dft W ξ‖ ≤
          2 * V * (1 + Real.log (q : ℝ)) := by
      simpa using hl1 1 (one_dvd q)
    have herror :
        ‖(∑ x : ZMod q, W x * F x) - T * ((∑ x : ZMod q, F x) / (q : ℂ))‖ ≤
          2 * V * (6 : ℝ) ^ q.primeFactors.card * Real.sqrt (q : ℝ) *
            (1 + Real.log (q : ℝ)) := by
      calc
        _ ≤ ((6 : ℝ) ^ q.primeFactors.card * Real.sqrt (q : ℝ)) / (q : ℝ) *
              ∑ ξ ∈ (Finset.univ : Finset (ZMod q)).erase 0, ‖ZMod.dft W ξ‖ := by
          simpa only [hmass, mul_div_assoc] using hcomplete.1
        _ = ((6 : ℝ) ^ q.primeFactors.card * Real.sqrt (q : ℝ)) *
              ((1 / (q : ℝ)) *
                ∑ ξ ∈ (Finset.univ : Finset (ZMod q)).erase 0, ‖ZMod.dft W ξ‖) := by
          ring
        _ ≤ ((6 : ℝ) ^ q.primeFactors.card * Real.sqrt (q : ℝ)) *
              (2 * V * (1 + Real.log (q : ℝ))) :=
          mul_le_mul_of_nonneg_left hweight (by positivity)
        _ = _ := by ring
    calc
      _ = ‖∑ x : ZMod q, W x * F x‖ := congrArg norm (hpair F).symm
      _ ≤ _ := (restore F).trans (add_le_add herror le_rfl)
  · intro h
    let g : ℕ := Nat.gcd q h.val
    let C : ZMod q → ℂ := fun x => F (x + h) * star (F x)
    let B : ℝ := (12 : ℝ) ^ q.primeFactors.card * Real.sqrt ((q / g : ℕ) : ℝ)
    have hg : g ∣ q := Nat.gcd_dvd_left q h.val
    have hB : 0 ≤ B := by positivity
    have hmean : ‖(∑ x : ZMod q, C x) / (q : ℂ)‖ ≤
        B * (g : ℝ) / (q : ℝ) := by
      rw [norm_div, Complex.norm_natCast]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg q)
      simpa only [ZMod.dft_apply_zero, ZMod.val_zero, Nat.gcd_zero_right] using
        (maskedReciprocalProduct_correlation_dft_norm_le q hq M a hM hactive h).2.2.1 0
    have herror :
        ‖(∑ x : ZMod q, W x * C x) - T * ((∑ x : ZMod q, C x) / (q : ℂ))‖ ≤
          B * (2 * V * (g.divisors.card : ℝ) * (1 + Real.log (q : ℝ))) := by
      calc
        _ ≤ B / (q : ℝ) *
              ∑ ξ ∈ (Finset.univ : Finset (ZMod q)).erase 0,
                ‖ZMod.dft W ξ‖ * (Nat.gcd g ξ.val : ℝ) := by
          simpa only [hmass, mul_div_assoc, B, C, F, g] using hcomplete.2 h
        _ = B * ((1 / (q : ℝ)) *
              ∑ ξ ∈ (Finset.univ : Finset (ZMod q)).erase 0,
                ‖ZMod.dft W ξ‖ * (Nat.gcd g ξ.val : ℝ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hl1 g hg) hB
    calc
      _ = ‖∑ x : ZMod q, W x * C x‖ := congrArg norm (hpair C).symm
      _ ≤ ‖(∑ x : ZMod q, W x * C x) - T * ((∑ x : ZMod q, C x) / (q : ℂ))‖ +
            ‖T‖ * ‖(∑ x : ZMod q, C x) / (q : ℂ)‖ := restore C
      _ ≤ B * (2 * V * (g.divisors.card : ℝ) * (1 + Real.log (q : ℝ))) +
            ‖T‖ * (B * (g : ℝ) / (q : ℝ)) :=
        (add_le_add) herror (mul_le_mul_of_nonneg_left hmean (norm_nonneg T))
      _ = _ := by ring

open Classical in
theorem norm_sum_maskedReciprocalProduct_shift_mul_star_le
    (s : ℕ) [NeZero s] (hsq : Squarefree s)
    (M : (p : s.primeFactors) → Finset (ZMod p.1))
    (a : (p : s.primeFactors) → ZMod p.1 → ZMod p.1)
    (hM : ∀ p : s.primeFactors, (M p).card ≤ 2)
    (hactive : ∀ p : s.primeFactors, ∃ z ∈ M p, a p z ≠ 0)
    (A : ℤ) (J N h : ℕ) (hJN : J ≤ N) (hh : h < s) :
    let F : ZMod s → ℂ := maskedReciprocalProduct s M a
    let C : ℝ := (12 : ℝ) ^ s.primeFactors.card
    let L : ℝ := C * (s.divisors.card : ℝ) * (1 + Real.log (s : ℝ))
    ‖∑ n ∈ Finset.range J,
        F (((A + n : ℤ) + (h : ℤ)) : ZMod s) *
          star (F ((A + n : ℤ) : ZMod s))‖ ≤
      2 * L * Real.sqrt (s : ℝ) +
        C * (N : ℝ) * Real.sqrt (Nat.gcd s h : ℝ) / Real.sqrt (s : ℝ) := by
  let F : ZMod s → ℂ := maskedReciprocalProduct s M a
  let C : ℝ := (12 : ℝ) ^ s.primeFactors.card
  let L : ℝ := C * (s.divisors.card : ℝ) * (1 + Real.log (s : ℝ))
  let g : ℕ := Nat.gcd s h
  have hC : 0 ≤ C := by positivity
  have hlog : 0 ≤ 1 + Real.log (s : ℝ) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ s by
      exact_mod_cast (NeZero.one_le : 1 ≤ s))
    linarith
  have hL : 0 ≤ L := mul_nonneg (mul_nonneg hC (Nat.cast_nonneg _)) hlog
  by_cases hJ : J = 0
  · subst J
    simp only [Finset.range_zero, Finset.sum_empty, norm_zero]
    positivity
  have hg : g ∣ s := Nat.gcd_dvd_left s h
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left h (NeZero.pos s)
  have hg0 : (g : ℝ) ≠ 0 := by exact_mod_cast hgpos.ne'
  have hτ : (g.divisors.card : ℝ) ≤ (s.divisors.card : ℝ) := by
    exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd (NeZero.ne s) hg)
  have hsqrt : Real.sqrt ((s / g : ℕ) : ℝ) ≤ Real.sqrt (s : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast Nat.div_le_self s g)
  have hgeo :
      Real.sqrt ((s / g : ℕ) : ℝ) * (g : ℝ) / (s : ℝ) =
        Real.sqrt (g : ℝ) / Real.sqrt (s : ℝ) := by
    rw [Nat.cast_div hg hg0, Real.sqrt_div (Nat.cast_nonneg s) (g : ℝ)]
    calc
      _ = (Real.sqrt (s : ℝ) / (s : ℝ)) * ((g : ℝ) / Real.sqrt (g : ℝ)) := by ring
      _ = _ := by rw [Real.sqrt_div_self', Real.div_sqrt]; ring
  have hbase :
      ‖∑ n ∈ Finset.range J,
          F (((A + n : ℤ) + (h : ℤ)) : ZMod s) *
            star (F ((A + n : ℤ) : ZMod s))‖ ≤
        C * Real.sqrt ((s / g : ℕ) : ℝ) *
          (2 * (g.divisors.card : ℝ) * (1 + Real.log (s : ℝ)) +
            (g : ℝ) / (s : ℝ) * (J : ℝ)) := by
    simpa [F, C, g, hJ, ZMod.val_natCast_of_lt hh] using
      (maskedReciprocalProduct_integer_interval_completion s hsq M a hM hactive
        A J (fun _ => 1)).2 (h : ZMod s)
  calc
    _ ≤ C * Real.sqrt ((s / g : ℕ) : ℝ) *
          (2 * (g.divisors.card : ℝ) * (1 + Real.log (s : ℝ)) +
            (g : ℝ) / (s : ℝ) * (J : ℝ)) := hbase
    _ = 2 * C * (1 + Real.log (s : ℝ)) *
          (Real.sqrt ((s / g : ℕ) : ℝ) * (g.divisors.card : ℝ)) +
        C * (J : ℝ) * (Real.sqrt ((s / g : ℕ) : ℝ) * (g : ℝ) / (s : ℝ)) := by ring
    _ ≤ 2 * C * (1 + Real.log (s : ℝ)) *
          (Real.sqrt (s : ℝ) * (s.divisors.card : ℝ)) +
        C * (N : ℝ) * (Real.sqrt (g : ℝ) / Real.sqrt (s : ℝ)) := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left
          (mul_le_mul hsqrt hτ (Nat.cast_nonneg _) (Real.sqrt_nonneg _)) (by positivity)
      · rw [hgeo]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by exact_mod_cast hJN) hC) (by positivity)
    _ = _ := by dsimp only [L, g]; ring

open Classical in
theorem maskedReciprocalProduct_coprime_interval_differencing
    (r s : ℕ) [NeZero r] [NeZero s]
    (hrs : Nat.Coprime r s) (hq : Squarefree (r * s))
    (M : (p : (r * s).primeFactors) → Finset (ZMod p.1))
    (a : (p : (r * s).primeFactors) → ZMod p.1 → ZMod p.1)
    (hM : ∀ p : (r * s).primeFactors, (M p).card ≤ 2)
    (hactive : ∀ p : (r * s).primeFactors, ∃ z ∈ M p, a p z ≠ 0)
    (A : ℤ) (N : ℕ) (hrN : r ≤ N) (hNs : N < s) (w : ℕ → ℂ) :
    let F : ZMod (r * s) → ℂ := maskedReciprocalProduct (r * s) M a
    let μ : ℂ := (∑ x : ZMod (r * s), F x) / ((r * s : ℕ) : ℂ)
    let V : ℝ := if N = 0 then 0 else
      ‖w (N - 1)‖ + ∑ n ∈ Finset.range (N - 1), ‖w (n + 1) - w n‖
    let L : ℝ := (12 : ℝ) ^ s.primeFactors.card *
      (s.divisors.card : ℝ) * (1 + Real.log (s : ℝ))
    ‖∑ n ∈ Finset.range N,
        w n * F ((A + n : ℤ) : ZMod (r * s))‖ ≤
      4 * V * L * Real.sqrt (N : ℝ) *
          (Real.sqrt (r : ℝ) + Real.sqrt (Real.sqrt (s : ℝ))) +
        ‖∑ n ∈ Finset.range N, w n‖ * ‖μ‖ := by
  let F : ZMod (r * s) → ℂ := maskedReciprocalProduct (r * s) M a
  let μ : ℂ := (∑ x : ZMod (r * s), F x) / ((r * s : ℕ) : ℂ)
  let V : ℝ := if N = 0 then 0 else
    ‖w (N - 1)‖ + ∑ n ∈ Finset.range (N - 1), ‖w (n + 1) - w n‖
  let C : ℝ := (12 : ℝ) ^ s.primeFactors.card
  let τ : ℝ := (s.divisors.card : ℝ)
  let ell : ℝ := 1 + Real.log (s : ℝ)
  let L : ℝ := C * τ * ell
  let ιr : r.primeFactors → (r * s).primeFactors := fun p =>
    ⟨p.1, Nat.primeFactors_mono (dvd_mul_right r s) (NeZero.ne (r * s)) p.2⟩
  let ιs : s.primeFactors → (r * s).primeFactors := fun p =>
    ⟨p.1, Nat.primeFactors_mono (dvd_mul_left s r) (NeZero.ne (r * s)) p.2⟩
  let Mr := fun p : r.primeFactors => M (ιr p)
  let aR := fun p : r.primeFactors => a (ιr p)
  let Ms := fun p : s.primeFactors => M (ιs p)
  let aS := fun p : s.primeFactors => a (ιs p)
  let R := fun n : ℤ => maskedReciprocalProduct r Mr aR (n : ZMod r)
  let S := fun n : ℤ => maskedReciprocalProduct s Ms aS (n : ZMod s)
  have hsplit :
      (∀ n : ℤ, F (n : ZMod (r * s)) = R n * S n) ∧
        Function.Periodic R (r : ℤ) ∧ (∀ n, ‖R n‖ ≤ 1) ∧ (∀ n, ‖S n‖ ≤ 1) :=
    maskedReciprocalProduct_coprime_split r s hrs M a
  have hsq : Squarefree s := hq.of_mul_right
  have hC : 1 ≤ C := one_le_pow₀ (by norm_num)
  have hτ : 1 ≤ τ := by
    change (1 : ℝ) ≤ (s.divisors.card : ℝ)
    exact_mod_cast Finset.one_le_card.mpr ⟨1, Nat.one_mem_divisors.mpr (NeZero.ne s)⟩
  have hell : 1 ≤ ell := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ s by exact_mod_cast (NeZero.one_le : 1 ≤ s))
    dsimp only [ell]
    linarith
  have hL : 1 ≤ L := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hC hτ) hell
  have hraw (m : ℕ) (hrm : r ≤ m) (hms : m < s) :
      ‖∑ n ∈ Finset.range m, F ((A + n : ℤ) : ZMod (r * s))‖ ≤
        4 * L * Real.sqrt (m : ℝ) *
          (Real.sqrt (r : ℝ) + Real.sqrt (Real.sqrt (s : ℝ))) := by
    let K : ℕ := m / r
    let H : ℕ → ℝ := fun h =>
      ‖∑ n ∈ Finset.range (m - h * r),
        S (A + (n : ℤ) + ((h * r : ℕ) : ℤ)) * star (S (A + n))‖
    have hK : 0 < K := Nat.div_pos hrm (NeZero.pos r)
    have hgcd := reciprocal_differencing_gcd_sums s K (NeZero.pos s)
    have hG : 2 * ∑ h ∈ Finset.Icc 1 (K - 1),
        (K - h : ℝ) * Real.sqrt (Nat.gcd s h : ℝ) ≤ 2 * (K : ℝ) ^ 2 * τ := by
      rw [← hgcd.2.1]
      exact hgcd.2.2.1
    have hCor : ∀ h ∈ Finset.Icc 1 (K - 1),
        H h ≤ 2 * (C * τ * ell) * Real.sqrt (s : ℝ) +
          C * (m : ℝ) * Real.sqrt (Nat.gcd s h : ℝ) / Real.sqrt (s : ℝ) := by
      intro h hh
      have hhK : h ≤ K := (Finset.mem_Icc.mp hh).2.trans (Nat.sub_le K 1)
      have hshift : h * r < s :=
        ((Nat.mul_le_mul_right r hhK).trans (Nat.div_mul_le_self m r)).trans_lt hms
      have hcop : Nat.gcd s (h * r) = Nat.gcd s h := by
        simpa only [Nat.mul_comm] using hgcd.2.2.2 r hrs.symm h
      simpa only [H, S, C, τ, ell, hcop, Int.cast_add, Int.cast_natCast] using
        norm_sum_maskedReciprocalProduct_shift_mul_star_le s hsq Ms aS (fun p => hM (ιs p))
          (fun p => hactive (ιs p)) A (m - h * r) m (h * r) (Nat.sub_le m _) hshift
    have hvdc :
        ‖∑ n ∈ Finset.range m, F ((A + n : ℤ) : ZMod (r * s))‖ ^ 2 ≤
          (((m + (K - 1) * r : ℕ) : ℝ) / (K : ℝ) ^ 2) *
            ((K : ℝ) * (m : ℝ) +
              2 * ∑ h ∈ Finset.Icc 1 (K - 1), (K - h : ℝ) * H h) := by
      simpa only [H, hsplit.1] using
        finite_periodic_factor_van_der_corput A m r K (NeZero.pos r) hK R S
          hsplit.2.1 hsplit.2.2.1 hsplit.2.2.2
    exact (reciprocal_differencing_numeric r s m K (NeZero.pos r) (NeZero.pos s)
      hrm hms rfl C τ ell hC hτ hell
      (∑ n ∈ Finset.range m, F ((A + n : ℤ) : ZMod (r * s))) H hG hCor hvdc).2
  let B : ℝ := 4 * L * Real.sqrt (N : ℝ) *
    (Real.sqrt (r : ℝ) + Real.sqrt (Real.sqrt (s : ℝ)))
  have hprefix (m : ℕ) (hmN : m ≤ N) :
      ‖∑ n ∈ Finset.range m, F ((A + n : ℤ) : ZMod (r * s))‖ ≤ B := by
    by_cases hrm : r ≤ m
    · refine (hraw m hrm (hmN.trans_lt hNs)).trans ?_
      dsimp only [B]
      gcongr
    · have hpoint (n : ℕ) : ‖F ((A + n : ℤ) : ZMod (r * s))‖ ≤ 1 := by
        rw [hsplit.1, norm_mul]
        exact (mul_le_mul (hsplit.2.2.1 _) (hsplit.2.2.2 _)
          (norm_nonneg _) (by norm_num)).trans_eq (one_mul 1)
      have hsum : ‖∑ n ∈ Finset.range m, F ((A + n : ℤ) : ZMod (r * s))‖ ≤ (m : ℝ) := by
        simpa using norm_sum_le_of_le (Finset.range m) (fun n _ => hpoint n)
      have hmN' : (m : ℝ) ≤ N := by exact_mod_cast hmN
      have hmr : (m : ℝ) ≤ r := by exact_mod_cast (show m ≤ r by omega)
      have hroot : (m : ℝ) ≤ Real.sqrt (N : ℝ) * Real.sqrt (r : ℝ) := by
        rw [← Real.sqrt_mul (Nat.cast_nonneg N)]
        apply Real.le_sqrt_of_sq_le
        simpa only [sq] using mul_le_mul hmN' hmr (Nat.cast_nonneg m) (Nat.cast_nonneg N)
      have hrootB : Real.sqrt (N : ℝ) * Real.sqrt (r : ℝ) ≤ B := by
        calc
          _ ≤ Real.sqrt (N : ℝ) *
              (Real.sqrt (r : ℝ) + Real.sqrt (Real.sqrt (s : ℝ))) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.sqrt_nonneg _))
              (Real.sqrt_nonneg _)
          _ ≤ (4 * L) * (Real.sqrt (N : ℝ) *
              (Real.sqrt (r : ℝ) + Real.sqrt (Real.sqrt (s : ℝ)))) := by
            exact le_mul_of_one_le_left (by positivity) (by linarith only [hL])
          _ = B := by dsimp only [B]; ring
      exact hsum.trans (hroot.trans hrootB)
  have hN : N ≠ 0 := Nat.ne_of_gt ((NeZero.pos r).trans_le hrN)
  have hweight :
      ‖∑ n ∈ Finset.range N, w n * F ((A + n : ℤ) : ZMod (r * s))‖ ≤ V * B := by
    simpa only [V, hN, ↓reduceIte] using
      rs_weighted_prefix_bound N (fun n => F ((A + n : ℤ) : ZMod (r * s))) w B hprefix
  change ‖∑ n ∈ Finset.range N, w n * F ((A + n : ℤ) : ZMod (r * s))‖ ≤
    4 * V * L * Real.sqrt (N : ℝ) *
        (Real.sqrt (r : ℝ) + Real.sqrt (Real.sqrt (s : ℝ))) +
      ‖∑ n ∈ Finset.range N, w n‖ * ‖μ‖
  calc
    _ ≤ V * B := hweight
    _ ≤ V * B + ‖∑ n ∈ Finset.range N, w n‖ * ‖μ‖ :=
      le_add_of_nonneg_right (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = _ := by dsimp only [B]; ring

theorem inactive_active_centered_completion
    (q : ℕ) [NeZero q] (hq : Squarefree q)
    (M : (p : q.primeFactors) → Finset (ZMod p.1))
    (a : (p : q.primeFactors) → ZMod p.1 → ZMod p.1)
    (hM : ∀ p : q.primeFactors, (M p).card ≤ 2)
    (hactive : ∀ p : q.primeFactors, ∃ z ∈ M p, a p z ≠ 0)
    (A : ℤ) (N : ℕ) :
    let F : ZMod q → ℂ := maskedReciprocalProduct q M a
    let μ : ℂ := (∑ x : ZMod q, F x) / (q : ℂ)
    ‖(∑ n ∈ Finset.range N, F ((A + n : ℤ) : ZMod q)) - (N : ℂ) * μ‖ ≤
      2 * (6 : ℝ) ^ q.primeFactors.card * Real.sqrt (q : ℝ) *
        (1 + Real.log (q : ℝ)) := by
  classical
  let F : ZMod q → ℂ := maskedReciprocalProduct q M a
  let W : ZMod q → ℂ := integerIntervalResidueWeight q A N (fun _ => 1)
  have hspec := integerIntervalResidueWeight_spec q A N (fun _ => 1)
  have hpair : (∑ x : ZMod q, W x * F x) =
      ∑ n ∈ Finset.range N, F ((A + n : ℤ) : ZMod q) := by
    simpa only [one_mul] using hspec.1 F
  have hmass : (∑ x : ZMod q, W x) = (N : ℂ) := by
    simpa using hspec.2.2.1
  have hl1 : (1 / (q : ℝ)) *
      ∑ ξ ∈ (Finset.univ : Finset (ZMod q)).erase 0, ‖ZMod.dft W ξ‖ ≤
        2 * (1 + Real.log (q : ℝ)) := by
    simpa only [Nat.gcd_one_left, Nat.cast_one, mul_one, Nat.divisors_one,
      Finset.card_singleton] using
      ((integerIntervalResidueWeight_geometric_l1 q A N).2.2.2 1 (one_dvd q)).1
  have hb := (maskedReciprocalProduct_weighted_completion q hq M a hM hactive W).1
  change ‖(∑ x : ZMod q, W x * F x) -
      (∑ x : ZMod q, W x) * (∑ x : ZMod q, F x) / (q : ℂ)‖ ≤ _ at hb
  rw [hpair, hmass] at hb
  change ‖(∑ n ∈ Finset.range N, F ((A + n : ℤ) : ZMod q)) -
    (N : ℂ) * ((∑ x : ZMod q, F x) / (q : ℂ))‖ ≤ _
  calc
    _ ≤ ((6 : ℝ) ^ q.primeFactors.card * Real.sqrt (q : ℝ)) / (q : ℝ) *
        ∑ ξ ∈ (Finset.univ : Finset (ZMod q)).erase 0, ‖ZMod.dft W ξ‖ := by
      simpa only [mul_div_assoc] using hb
    _ = ((6 : ℝ) ^ q.primeFactors.card * Real.sqrt (q : ℝ)) *
        ((1 / (q : ℝ)) *
          ∑ ξ ∈ (Finset.univ : Finset (ZMod q)).erase 0, ‖ZMod.dft W ξ‖) := by ring
    _ ≤ ((6 : ℝ) ^ q.primeFactors.card * Real.sqrt (q : ℝ)) *
        (2 * (1 + Real.log (q : ℝ))) :=
      mul_le_mul_of_nonneg_left hl1 (by positivity)
    _ = _ := by ring

theorem inactive_active_centered_bounds
    (r s : ℕ) [NeZero r] [NeZero s]
    (hrs : Nat.Coprime r s) (hq : Squarefree (r * s))
    (M : (p : (r * s).primeFactors) → Finset (ZMod p.1))
    (a : (p : (r * s).primeFactors) → ZMod p.1 → ZMod p.1)
    (hM : ∀ p : (r * s).primeFactors, (M p).card ≤ 2)
    (hactive : ∀ p : (r * s).primeFactors, ∃ z ∈ M p, a p z ≠ 0)
    (A : ℤ) (N : ℕ) :
    let F : ZMod (r * s) → ℂ := maskedReciprocalProduct (r * s) M a
    let μ : ℂ := (∑ x : ZMod (r * s), F x) / ((r * s : ℕ) : ℂ)
    let H : ℝ := 1 + Real.log ((r * s : ℕ) : ℝ)
    let C : ℝ := (6 : ℝ) ^ (r * s).primeFactors.card
    let L : ℝ := (12 : ℝ) ^ (r * s).primeFactors.card *
      ((r * s).divisors.card : ℝ) * H
    (‖(∑ n ∈ Finset.range N, F ((A + n : ℤ) : ZMod (r * s))) - (N : ℂ) * μ‖ ≤
      2 * C * Real.sqrt ((r * s : ℕ) : ℝ) * H) ∧
    (‖(∑ n ∈ Finset.range N, F ((A + n : ℤ) : ZMod (r * s))) - (N : ℂ) * μ‖ ≤
      6 * L * Real.sqrt (N : ℝ) *
        (Real.sqrt (r : ℝ) + Real.sqrt (Real.sqrt (s : ℝ)))) := by
  classical
  let q : ℕ := r * s
  let F : ZMod q → ℂ := maskedReciprocalProduct q M a
  let μ : ℂ := (∑ x : ZMod q, F x) / (q : ℂ)
  let H : ℝ := 1 + Real.log (q : ℝ)
  let C : ℝ := (6 : ℝ) ^ q.primeFactors.card
  let L : ℝ := (12 : ℝ) ^ q.primeFactors.card * (q.divisors.card : ℝ) * H
  let Ls : ℝ := (12 : ℝ) ^ s.primeFactors.card *
    (s.divisors.card : ℝ) * (1 + Real.log (s : ℝ))
  let G : ℝ := Real.sqrt (N : ℝ) *
    (Real.sqrt (r : ℝ) + Real.sqrt (Real.sqrt (s : ℝ)))
  let Z : ℂ := (∑ n ∈ Finset.range N, F ((A + n : ℤ) : ZMod q)) - (N : ℂ) * μ
  have hcomplete : ‖Z‖ ≤ 2 * C * Real.sqrt (q : ℝ) * H :=
    inactive_active_centered_completion q hq M a hM hactive A N
  refine ⟨hcomplete, ?_⟩
  change ‖Z‖ ≤ 6 * L * Real.sqrt (N : ℝ) *
    (Real.sqrt (r : ℝ) + Real.sqrt (Real.sqrt (s : ℝ)))
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (NeZero.pos q)
  have hspos : (0 : ℝ) < s := by exact_mod_cast (NeZero.pos s)
  have hrone : (1 : ℝ) ≤ r := by exact_mod_cast (NeZero.one_le : 1 ≤ r)
  have hqone : (1 : ℝ) ≤ q := by exact_mod_cast (NeZero.one_le : 1 ≤ q)
  have hH : 1 ≤ H := by
    dsimp only [H]
    linarith [Real.log_nonneg hqone]
  have hHs : 1 ≤ 1 + Real.log (s : ℝ) := by
    have hsone : (1 : ℝ) ≤ s := by exact_mod_cast (NeZero.one_le : 1 ≤ s)
    linarith [Real.log_nonneg hsone]
  have hτ : (1 : ℝ) ≤ q.divisors.card := by
    exact_mod_cast Finset.one_le_card.mpr ⟨1, Nat.one_mem_divisors.mpr (NeZero.ne q)⟩
  have hL : 1 ≤ L := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hτ) hH
  have hCp : C ≤ (12 : ℝ) ^ q.primeFactors.card :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hCL : C ≤ L := by
    calc
      C ≤ (12 : ℝ) ^ q.primeFactors.card := hCp
      _ ≤ (12 : ℝ) ^ q.primeFactors.card * (q.divisors.card : ℝ) :=
        le_mul_of_one_le_right (by positivity) hτ
      _ ≤ L := le_mul_of_one_le_right (by positivity) hH
  have hCH : C * H ≤ L := by
    exact mul_le_mul_of_nonneg_right
      (hCp.trans (le_mul_of_one_le_right (by positivity) hτ)) (by linarith only [hH])
  have hsdvd : s ∣ q := dvd_mul_left s r
  have hsleq : (s : ℝ) ≤ q := by
    exact_mod_cast Nat.le_of_dvd (NeZero.pos q) hsdvd
  have hLS : Ls ≤ L := by
    have hp : s.primeFactors.card ≤ q.primeFactors.card :=
      Finset.card_le_card (Nat.primeFactors_mono hsdvd (NeZero.ne q))
    have ht : (s.divisors.card : ℝ) ≤ q.divisors.card := by
      exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd (NeZero.ne q) hsdvd)
    have he : 1 + Real.log (s : ℝ) ≤ H := by
      dsimp only [H]
      linarith [Real.log_le_log hspos hsleq]
    exact mul_le_mul
      (mul_le_mul (pow_le_pow_right₀ (by norm_num) hp) ht
        (Nat.cast_nonneg _) (by positivity)) he
      (by linarith only [hHs]) (by positivity)
  have hG : 0 ≤ G := by positivity
  have hrootG : Real.sqrt (N : ℝ) * Real.sqrt (r : ℝ) ≤ G :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _)
  have hpoint (x : ZMod q) : ‖F x‖ ≤ 1 := by
    dsimp only [F, maskedReciprocalProduct]
    rw [norm_prod]
    apply Finset.prod_le_one₀
    · intro p hp
      exact norm_nonneg _
    · intro p hp
      let : Fact p.1.Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
      rw [norm_maskedReciprocalLocal]
      split_ifs <;> norm_num
  have hmeanone : ‖μ‖ ≤ 1 := by
    dsimp only [μ]
    rw [norm_div, Complex.norm_natCast]
    apply (div_le_one₀ hqpos).2
    simpa [ZMod.card] using norm_sum_le_of_le Finset.univ (fun x _ => hpoint x)
  have hsqrtq : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr hqpos
  have hmean : ‖μ‖ ≤ C / Real.sqrt (q : ℝ) := by
    dsimp only [μ]
    rw [norm_div, Complex.norm_natCast]
    have hdft := maskedReciprocalProduct_dft_norm_le q hq M a hM hactive 0
    rw [ZMod.dft_apply_zero] at hdft
    calc
      ‖∑ x : ZMod q, F x‖ / (q : ℝ) ≤ C * Real.sqrt (q : ℝ) / (q : ℝ) :=
        div_le_div_of_nonneg_right hdft hqpos.le
      _ = C / Real.sqrt (q : ℝ) := by
        apply (div_eq_div_iff (ne_of_gt hqpos) (ne_of_gt hsqrtq)).2
        rw [mul_assoc, Real.mul_self_sqrt hqpos.le]
  by_cases hN : N = 0
  · subst N
    simp [Z]
  have hnormN : ‖(N : ℂ) * μ‖ = (N : ℝ) * ‖μ‖ := by
    rw [norm_mul, Complex.norm_natCast]
  by_cases hrN : r ≤ N
  · by_cases hNs : N < s
    · have hraw : ‖∑ n ∈ Finset.range N, F ((A + n : ℤ) : ZMod q)‖ ≤
          4 * Ls * G + (N : ℝ) * ‖μ‖ := by
        simpa [q, F, μ, Ls, G, hN, mul_assoc] using
          maskedReciprocalProduct_coprime_interval_differencing r s hrs hq
            M a hM hactive A N hrN hNs (fun _ => 1)
      have hratio : (N : ℝ) / Real.sqrt (q : ℝ) ≤
          Real.sqrt (N : ℝ) * Real.sqrt (r : ℝ) := by
        apply (div_le_iff₀ hsqrtq).2
        rw [← Real.sqrt_mul (Nat.cast_nonneg N),
          ← Real.sqrt_mul (mul_nonneg (Nat.cast_nonneg N) (Nat.cast_nonneg r))]
        apply Real.le_sqrt_of_sq_le
        have hnq : (N : ℝ) ≤ (r : ℝ) * (q : ℝ) := by
          have hns : (N : ℝ) ≤ s := by exact_mod_cast hNs.le
          exact (hns.trans hsleq).trans (le_mul_of_one_le_left hqpos.le hrone)
        nlinarith only [mul_le_mul_of_nonneg_left hnq (Nat.cast_nonneg N)]
      have hmeanN : (N : ℝ) * ‖μ‖ ≤ L * G := by
        calc
          _ ≤ (N : ℝ) * (C / Real.sqrt (q : ℝ)) :=
            mul_le_mul_of_nonneg_left hmean (Nat.cast_nonneg N)
          _ = C * ((N : ℝ) / Real.sqrt (q : ℝ)) := by ring
          _ ≤ C * (Real.sqrt (N : ℝ) * Real.sqrt (r : ℝ)) :=
            mul_le_mul_of_nonneg_left hratio (by positivity)
          _ ≤ C * G := mul_le_mul_of_nonneg_left hrootG (by positivity)
          _ ≤ L * G := mul_le_mul_of_nonneg_right hCL hG
      calc
        ‖Z‖ ≤ ‖∑ n ∈ Finset.range N, F ((A + n : ℤ) : ZMod q)‖ +
            (N : ℝ) * ‖μ‖ := by
          simpa only [Z, hnormN] using
            (norm_sub_le (∑ n ∈ Finset.range N, F ((A + n : ℤ) : ZMod q)) ((N : ℂ) * μ))
        _ ≤ 4 * Ls * G + 2 * ((N : ℝ) * ‖μ‖) := by linarith only [hraw]
        _ ≤ 6 * L * G := by
          have ht := mul_le_mul_of_nonneg_right hLS hG
          nlinarith only [ht, hmeanN]
        _ = _ := by dsimp only [G]; ring
    · have hsN : (s : ℝ) ≤ N := by exact_mod_cast (show s ≤ N by omega)
      have hroot : Real.sqrt (q : ℝ) ≤ Real.sqrt (N : ℝ) * Real.sqrt (r : ℝ) := by
        rw [← Real.sqrt_mul (Nat.cast_nonneg N)]
        apply Real.sqrt_le_sqrt
        dsimp only [q]
        push_cast
        nlinarith only [mul_le_mul_of_nonneg_left hsN (Nat.cast_nonneg r)]
      calc
        ‖Z‖ ≤ 2 * C * Real.sqrt (q : ℝ) * H := hcomplete
        _ = 2 * (C * H) * Real.sqrt (q : ℝ) := by ring
        _ ≤ 2 * L * (Real.sqrt (N : ℝ) * Real.sqrt (r : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hCH (by norm_num)) hroot
            (Real.sqrt_nonneg _) (by positivity)
        _ ≤ 2 * L * G := mul_le_mul_of_nonneg_left hrootG (by positivity)
        _ ≤ 6 * L * G := by
          have hLG : 0 ≤ L * G := mul_nonneg (by linarith only [hL]) hG
          nlinarith only [hLG]
        _ = _ := by dsimp only [G]; ring
  · have hNr : (N : ℝ) ≤ r := by exact_mod_cast (show N ≤ r by omega)
    have hroot : (N : ℝ) ≤ Real.sqrt (N : ℝ) * Real.sqrt (r : ℝ) := by
      rw [← Real.sqrt_mul (Nat.cast_nonneg N)]
      apply Real.le_sqrt_of_sq_le
      nlinarith only [mul_le_mul_of_nonneg_left hNr (Nat.cast_nonneg N)]
    have hsum : ‖∑ n ∈ Finset.range N, F ((A + n : ℤ) : ZMod q)‖ ≤ (N : ℝ) := by
      simpa using norm_sum_le_of_le (Finset.range N)
        (fun n _ => hpoint ((A + n : ℤ) : ZMod q))
    have hmuN : (N : ℝ) * ‖μ‖ ≤ (N : ℝ) := by
      simpa using mul_le_mul_of_nonneg_left hmeanone (Nat.cast_nonneg N)
    calc
      ‖Z‖ ≤ ‖∑ n ∈ Finset.range N, F ((A + n : ℤ) : ZMod q)‖ +
          (N : ℝ) * ‖μ‖ := by
        simpa only [Z, hnormN] using
          (norm_sub_le (∑ n ∈ Finset.range N, F ((A + n : ℤ) : ZMod q)) ((N : ℂ) * μ))
      _ ≤ 2 * (N : ℝ) := by linarith only [hsum, hmuN]
      _ ≤ 2 * (Real.sqrt (N : ℝ) * Real.sqrt (r : ℝ)) :=
        mul_le_mul_of_nonneg_left hroot (by norm_num)
      _ ≤ 2 * G := mul_le_mul_of_nonneg_left hrootG (by norm_num)
      _ ≤ 6 * L * G := by
        have ht := mul_le_mul_of_nonneg_right hL hG
        nlinarith only [ht, hG]
      _ = _ := by dsimp only [G]; ring

open Classical in
theorem inactive_active_progression_centered_bounds
    (r s : ℕ) [NeZero r] [NeZero s]
    (hrs : Nat.Coprime r s) (hq : Squarefree (r * s))
    (M : (p : (r * s).primeFactors) → Finset (ZMod p.1))
    (a : (p : (r * s).primeFactors) → ZMod p.1 → ZMod p.1)
    (hM : ∀ p : (r * s).primeFactors, (M p).card ≤ 2)
    (hactive : ∀ p : (r * s).primeFactors, ∃ z ∈ M p, a p z ≠ 0)
    (d : ℕ) (hd : 0 < d) (hdt : Nat.Coprime d (r * s))
    (A : ℤ) (N : ℕ) (b : ℤ) :
    let F : ZMod (r * s) → ℂ := maskedReciprocalProduct (r * s) M a
    let μ : ℂ := (∑ x : ZMod (r * s), F x) / ((r * s : ℕ) : ℂ)
    let H : ℝ := 1 + Real.log ((r * s : ℕ) : ℝ)
    let C : ℝ := (6 : ℝ) ^ (r * s).primeFactors.card
    let L : ℝ := (12 : ℝ) ^ (r * s).primeFactors.card *
      ((r * s).divisors.card : ℝ) * H
    let Z : ℂ := (∑ n ∈ Finset.range N,
      if Int.ModEq (d : ℤ) (A + n) b then F ((A + n : ℤ) : ZMod (r * s)) else 0) -
        ((N : ℂ) / (d : ℂ)) * μ
    (‖Z‖ ≤ 2 * C * Real.sqrt ((r * s : ℕ) : ℝ) * H + 1) ∧
    (‖Z‖ ≤ 6 * L * Real.sqrt (N : ℝ) *
      (Real.sqrt (r : ℝ) + Real.sqrt (Real.sqrt (s : ℝ))) + 1) := by
  let q : ℕ := r * s
  let F : ZMod q → ℂ := maskedReciprocalProduct q M a
  let μ : ℂ := (∑ x : ZMod q, F x) / (q : ℂ)
  let H : ℝ := 1 + Real.log (q : ℝ)
  let C : ℝ := (6 : ℝ) ^ q.primeFactors.card
  let L : ℝ := (12 : ℝ) ^ q.primeFactors.card * (q.divisors.card : ℝ) * H
  let Z : ℂ := (∑ n ∈ Finset.range N,
    if Int.ModEq (d : ℤ) (A + n) b then F ((A + n : ℤ) : ZMod q) else 0) -
      ((N : ℂ) / (d : ℂ)) * μ
  let l : ℤ := ⌈((A - b : ℤ) : ℚ) / (d : ℚ)⌉
  let u : ℤ := ⌈((A + (N : ℤ) - b : ℤ) : ℚ) / (d : ℚ)⌉
  let m : ℕ := (u - l).toNat
  let β : ℤ := b + (d : ℤ) * l
  have hcount := integer_interval_modEq_reindex_count A N d hd b
  change (∀ f : ℤ → ℂ,
      (∑ n ∈ Finset.range N,
        if Int.ModEq (d : ℤ) (A + n) b then f (A + n) else 0) =
      ∑ j ∈ Finset.range m, f (β + (d : ℤ) * (j : ℤ))) ∧
    m ≤ N ∧ |(m : ℝ) - (N : ℝ) / (d : ℝ)| ≤ 1 at hcount
  have (p : q.primeFactors) : Fact p.1.Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
  let M' : (p : q.primeFactors) → Finset (ZMod p.1) := fun p =>
    (M p).image (fun z => (z - (β : ZMod p.1)) / (d : ZMod p.1))
  let a' : (p : q.primeFactors) → ZMod p.1 → ZMod p.1 := fun p y =>
    a p ((β : ZMod p.1) + (d : ZMod p.1) * y) / (d : ZMod p.1)
  let F' : ZMod q → ℂ := maskedReciprocalProduct q M' a'
  have haff := maskedReciprocalProduct_affine_transport q d hdt M a β
  have hM' : ∀ p : q.primeFactors, (M' p).card ≤ 2 := by
    intro p
    exact (haff.1 p).trans_le (hM p)
  have hactive' : ∀ p : q.primeFactors, ∃ z ∈ M' p, a' p z ≠ 0 :=
    fun p => (haff.2.1 p).mpr (hactive p)
  have hmean' : (∑ x : ZMod q, F' x) / (q : ℂ) = μ := haff.2.2.2
  have hphase (n : ℕ) :
      F ((β + (d : ℤ) * (n : ℤ) : ℤ) : ZMod q) = F' (n : ZMod q) := by
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast] using haff.2.2.1 (n : ZMod q)
  have hreindex : (∑ n ∈ Finset.range N,
      if Int.ModEq (d : ℤ) (A + n) b then F ((A + n : ℤ) : ZMod q) else 0) =
      ∑ n ∈ Finset.range m, F' (n : ZMod q) :=
    (hcount.1 (fun z : ℤ => F (z : ZMod q))).trans
      (Finset.sum_congr rfl (fun n _ => hphase n))
  let Zm : ℂ := (∑ n ∈ Finset.range m, F' (n : ZMod q)) - (m : ℂ) * μ
  have hb := inactive_active_centered_bounds r s hrs hq M' a' hM' hactive' 0 m
  change (‖(∑ n ∈ Finset.range m, F' ((0 + n : ℤ) : ZMod q)) -
      (m : ℂ) * ((∑ x : ZMod q, F' x) / (q : ℂ))‖ ≤
      2 * C * Real.sqrt (q : ℝ) * H) ∧
    (‖(∑ n ∈ Finset.range m, F' ((0 + n : ℤ) : ZMod q)) -
      (m : ℂ) * ((∑ x : ZMod q, F' x) / (q : ℂ))‖ ≤
      6 * L * Real.sqrt (m : ℝ) *
        (Real.sqrt (r : ℝ) + Real.sqrt (Real.sqrt (s : ℝ)))) at hb
  rw [hmean'] at hb
  have hbounds : (‖Zm‖ ≤ 2 * C * Real.sqrt (q : ℝ) * H) ∧
      (‖Zm‖ ≤ 6 * L * Real.sqrt (m : ℝ) *
        (Real.sqrt (r : ℝ) + Real.sqrt (Real.sqrt (s : ℝ)))) := by
    simpa only [Zm, zero_add, Int.cast_natCast] using hb
  have hpoint (x : ZMod q) : ‖F x‖ ≤ 1 := by
    dsimp only [F, maskedReciprocalProduct]
    rw [norm_prod]
    apply Finset.prod_le_one₀
    · intro p hp
      exact norm_nonneg _
    · intro p hp
      rw [norm_maskedReciprocalLocal]
      split_ifs <;> norm_num
  have hmeanone : ‖μ‖ ≤ 1 := by
    dsimp only [μ]
    rw [norm_div, Complex.norm_natCast]
    apply (div_le_one₀ (show (0 : ℝ) < q by exact_mod_cast NeZero.pos q)).2
    simpa [ZMod.card] using norm_sum_le_of_le Finset.univ (fun x _ => hpoint x)
  have hcast : (m : ℂ) - (N : ℂ) / (d : ℂ) =
      (((m : ℝ) - (N : ℝ) / (d : ℝ) : ℝ) : ℂ) := by
    simp only [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_natCast]
  have hdiscrepancy : ‖((m : ℂ) - (N : ℂ) / (d : ℂ)) * μ‖ ≤ 1 := by
    rw [norm_mul, hcast, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul hcount.2.2 hmeanone (norm_nonneg μ) (by norm_num)).trans_eq
      (one_mul 1)
  have hsplit : Z = Zm + ((m : ℂ) - (N : ℂ) / (d : ℂ)) * μ := by
    dsimp only [Z, Zm]
    rw [hreindex]
    ring
  have hZ : ‖Z‖ ≤ ‖Zm‖ + 1 := by
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add_right hdiscrepancy ‖Zm‖)
  have hqone : (1 : ℝ) ≤ q := by exact_mod_cast (NeZero.one_le : 1 ≤ q)
  have hH : 0 ≤ H := by
    dsimp only [H]
    linarith [Real.log_nonneg hqone]
  have hL : 0 ≤ L := mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg _)) hH
  have hroot : Real.sqrt (m : ℝ) ≤ Real.sqrt (N : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast hcount.2.1)
  have hboundN : 6 * L * Real.sqrt (m : ℝ) *
      (Real.sqrt (r : ℝ) + Real.sqrt (Real.sqrt (s : ℝ))) ≤
      6 * L * Real.sqrt (N : ℝ) *
        (Real.sqrt (r : ℝ) + Real.sqrt (Real.sqrt (s : ℝ))) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hroot (by positivity)) (by positivity)
  exact ⟨hZ.trans (add_le_add_left hbounds.1 1),
    hZ.trans (add_le_add_left (hbounds.2.trans hboundN) 1)⟩

open Classical in
theorem maskedReciprocalProduct_integer_interval_centered_bounds
    (r s : ℕ) [NeZero r] [NeZero s]
    (hrs : Nat.Coprime r s) (hq : Squarefree (r * s))
    (M : (p : (r * s).primeFactors) → Finset (ZMod p.1))
    (a : (p : (r * s).primeFactors) → ZMod p.1 → ZMod p.1)
    (hM : ∀ p : (r * s).primeFactors, (M p).card ≤ 2)
    (A : ℤ) (N : ℕ) :
    let F : ZMod (r * s) → ℂ := maskedReciprocalProduct (r * s) M a
    let μ : ℂ := (∑ x : ZMod (r * s), F x) / ((r * s : ℕ) : ℂ)
    let H : ℝ := 1 + Real.log ((r * s : ℕ) : ℝ)
    let C : ℝ := (6 : ℝ) ^ (r * s).primeFactors.card
    let L : ℝ := (12 : ℝ) ^ (r * s).primeFactors.card *
      ((r * s).divisors.card : ℝ) * H
    (‖(∑ n ∈ Finset.range N, F ((A + n : ℤ) : ZMod (r * s))) - (N : ℂ) * μ‖ ≤
      3 * C * Real.sqrt ((r * s : ℕ) : ℝ) * H) ∧
    (‖(∑ n ∈ Finset.range N, F ((A + n : ℤ) : ZMod (r * s))) - (N : ℂ) * μ‖ ≤
      7 * L * Real.sqrt (N : ℝ) *
        (Real.sqrt (r : ℝ) + Real.sqrt (Real.sqrt (s : ℝ)))) := by
  let q : ℕ := r * s
  let F : ZMod q → ℂ := maskedReciprocalProduct q M a
  let μ : ℂ := (∑ x : ZMod q, F x) / (q : ℂ)
  let Z : ℂ := (∑ n ∈ Finset.range N, F ((A + n : ℤ) : ZMod q)) - (N : ℂ) * μ
  have hqone : (1 : ℝ) ≤ q := by exact_mod_cast (NeZero.one_le : 1 ≤ q)
  have hlog := Real.log_nonneg hqone
  by_cases hN : N = 0
  · subst N
    dsimp only
    simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_mul, sub_zero,
      norm_zero, Real.sqrt_zero, mul_zero]
    exact ⟨by positivity, le_rfl⟩
  have hNpos : 0 < N := Nat.pos_of_ne_zero hN
  let J : Finset q.primeFactors := Finset.univ.filter (fun p => ∀ z ∈ M p, a p z = 0)
  have hi (p : q.primeFactors) (hp : p ∈ J) : ∀ z ∈ M p, a p z = 0 :=
    (Finset.mem_filter.mp hp).2
  let t : ℕ := ∏ p ∈ Finset.univ \ J, p.1
  let u : ℕ := ∏ p ∈ J, p.1
  have ht := prime_subtype_product_spec q hq (Finset.univ \ J)
  let : NeZero t := ⟨ht.1⟩
  have hpart := prime_subtype_partition q hq J
  let R := Nat.gcd t r
  let S := Nat.gcd t s
  have hvt : R * S = t := (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hrs).2 ht.2.1
  have hmulne : R * S ≠ 0 := hvt.symm ▸ ht.1
  let : NeZero R := ⟨left_ne_zero_of_mul hmulne⟩
  let : NeZero S := ⟨right_ne_zero_of_mul hmulne⟩
  let v : ℕ := R * S
  have hvq : v ∣ q := hvt.dvd.trans ht.2.1
  have hvsq : Squarefree v := hq.squarefree_of_dvd hvq
  have hRS : Nat.Coprime R S := hrs.gcd_both t t
  have hR : R ≤ r := Nat.gcd_le_right t (NeZero.pos r)
  have hS : S ≤ s := Nat.gcd_le_right t (NeZero.pos s)
  have hchar (p : q.primeFactors) : p.1 ∣ v ↔ p ∉ J := by
    change p.1 ∣ R * S ↔ p ∉ J
    rw [hvt]
    constructor
    · intro hp
      have hm := (Nat.prime_of_mem_primeFactors p.2).mem_primeFactors' hp
      rw [ht.2.2] at hm
      obtain ⟨p', hp', heq⟩ := Finset.mem_image.mp hm
      have hpp : p' = p := Subtype.ext heq
      subst p'
      exact (Finset.mem_sdiff.mp hp').2
    · intro hp
      apply Nat.dvd_of_mem_primeFactors
      rw [ht.2.2]
      exact Finset.mem_image.mpr ⟨p, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hp⟩, rfl⟩
  have hfilter : (Finset.univ : Finset q.primeFactors).filter (fun p => p.1 ∣ v) =
      Finset.univ \ J := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, hchar]
  let ι : v.primeFactors → q.primeFactors := fun p =>
    ⟨p.1, Nat.primeFactors_mono hvq (NeZero.ne q) p.2⟩
  let Mv := fun p : v.primeFactors => M (ι p)
  let av := fun p : v.primeFactors => a (ι p)
  let Fv : ZMod v → ℂ := maskedReciprocalProduct v Mv av
  let μv : ℂ := (∑ x : ZMod v, Fv x) / (v : ℂ)
  have hvM (p : v.primeFactors) : (Mv p).card ≤ 2 := hM (ι p)
  have hvactive (p : v.primeFactors) : ∃ z ∈ Mv p, av p z ≠ 0 := by
    by_contra! h
    exact ((hchar (ι p)).mp (Nat.dvd_of_mem_primeFactors p.2))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have hrestrict := maskedReciprocalProduct_divisor_restriction q v hvq hvsq M a
  have hactiveprod (n : ℤ) :
      (∏ p ∈ (Finset.univ : Finset q.primeFactors) \ J,
        @maskedReciprocalLocal p.1 ⟨Nat.prime_of_mem_primeFactors p.2⟩
          (M p) (a p) (n : ZMod p.1)) = Fv (n : ZMod v) := by
    dsimp only [Fv, Mv, av, ι]
    rw [hrestrict.1 n, ← Finset.prod_filter, hfilter]
  have hmeanv : μv =
      ∏ p ∈ (Finset.univ : Finset q.primeFactors) \ J,
        letI : Fact p.1.Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
        (∑ x : ZMod p.1, maskedReciprocalLocal p.1 (M p) (a p) x) / (p.1 : ℂ) := by
    dsimp only [μv, Fv, Mv, av, ι]
    rw [hrestrict.2, ← Finset.prod_filter, hfilter]
  let κ := (p : J) → Option (M p.1)
  let D : κ → Finset J := fun σ => Finset.univ.filter (fun p => (σ p).isSome)
  let d : κ → ℕ := fun σ => ∏ p ∈ D σ, p.1.1
  let ε : κ → ℂ := fun σ => (-1 : ℂ) ^ (D σ).card
  obtain ⟨hdd, b, hb, hphase, hcoef, hcard⟩ :=
    maskedReciprocalProduct_inactive_crt_expansion q M a J (fun p _ => hM p) hi
  have hmean : μ = μv * ∑ σ : κ, ε σ / (d σ : ℂ) := by
    dsimp only [μ, F]
    rw [inactive_product_mean_split q hq M a J hi, ← hmeanv]
    congr 1
    calc
      _ = ∏ p : J, (1 - ((M p.1).card : ℂ) / (p.1.1 : ℂ)) :=
        (Finset.prod_coe_sort J
          (fun p : q.primeFactors => (1 : ℂ) - ((M p).card : ℂ) / (p.1 : ℂ))).symm
      _ = _ := by convert! hcoef.symm
  have hdcop (σ : κ) : Nat.Coprime (d σ) v := by
    have hddu : d σ ∣ u := by
      simpa only [Finset.prod_coe_sort J (fun p : q.primeFactors => p.1)] using hdd σ
    simpa only [v, hvt] using hpart.2.1.symm.of_dvd_left hddu
  have hphase' (n : ℤ) : F (n : ZMod q) =
      ∑ σ : κ, ε σ *
        (if Int.ModEq (d σ : ℤ) n (b σ : ℤ) then Fv (n : ZMod v) else 0) := by
    dsimp only [F]
    rw [hphase n, hactiveprod n, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ hσ
    split_ifs <;> ring
  let T : κ → ℂ := fun σ =>
    (∑ n ∈ Finset.range N,
      if Int.ModEq (d σ : ℤ) (A + n) (b σ : ℤ) then Fv ((A + n : ℤ) : ZMod v) else 0) -
      ((N : ℂ) / (d σ : ℂ)) * μv
  have hsum : (∑ n ∈ Finset.range N, F ((A + n : ℤ) : ZMod q)) =
      ∑ σ : κ, ε σ *
        ∑ n ∈ Finset.range N,
          if Int.ModEq (d σ : ℤ) (A + n) (b σ : ℤ) then Fv ((A + n : ℤ) : ZMod v) else 0 := by
    simp_rw [hphase']
    rw [Finset.sum_comm]
    simp_rw [Finset.mul_sum]
  have hZ : Z = ∑ σ : κ, ε σ * T σ := by
    dsimp only [Z, T]
    rw [hsum, hmean]
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    simp only [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro σ hσ
    ring
  have hnorm (B : ℝ) (hB : ∀ σ : κ, ‖T σ‖ ≤ B) : ‖Z‖ ≤ (Fintype.card κ : ℝ) * B := by
    rw [hZ]
    have hb (σ : κ) (_ : σ ∈ Finset.univ) : ‖ε σ * T σ‖ ≤ B := by
      simpa only [ε, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] using hB σ
    simpa using norm_sum_le_of_le Finset.univ hb
  have hlocal (σ : κ) := inactive_active_progression_centered_bounds R S hRS hvsq
    Mv av hvM hvactive (d σ) (hb σ).1 (hdcop σ) A N (b σ : ℤ)
  have hω : v.primeFactors.card + J.card = q.primeFactors.card := by
    simpa only [v, hvt, hpart.2.2.2] using hpart.2.2.1
  have hamb := inactive_ambient_loss_bounds q v R S r s N (Fintype.card κ) J.card
    hvq hω hcard hR hS hNpos
  exact ⟨(hnorm _ (fun σ => (hlocal σ).1)).trans hamb.1,
    (hnorm _ (fun σ => (hlocal σ).2)).trans hamb.2⟩

open Classical in
theorem maskedReciprocalProduct_integer_interval_bounds
    (r s : ℕ) [NeZero r] [NeZero s]
    (hrs : Nat.Coprime r s) (hq : Squarefree (r * s))
    (M : (p : (r * s).primeFactors) → Finset (ZMod p.1))
    (a : (p : (r * s).primeFactors) → ZMod p.1 → ZMod p.1)
    (hM : ∀ p : (r * s).primeFactors, (M p).card ≤ 2)
    (A : ℤ) (N : ℕ) (w : ℕ → ℂ) :
    let F : ZMod (r * s) → ℂ := maskedReciprocalProduct (r * s) M a
    let μ : ℂ := (∑ x : ZMod (r * s), F x) / ((r * s : ℕ) : ℂ)
    let V : ℝ := if N = 0 then 0 else
      ‖w (N - 1)‖ + ∑ n ∈ Finset.range (N - 1), ‖w (n + 1) - w n‖
    let H : ℝ := 1 + Real.log ((r * s : ℕ) : ℝ)
    let C : ℝ := (6 : ℝ) ^ (r * s).primeFactors.card
    let L : ℝ := (12 : ℝ) ^ (r * s).primeFactors.card *
      ((r * s).divisors.card : ℝ) * H
    (‖∑ n ∈ Finset.range N, w n * F ((A + n : ℤ) : ZMod (r * s))‖ ≤
      3 * V * C * Real.sqrt ((r * s : ℕ) : ℝ) * H +
        ‖∑ n ∈ Finset.range N, w n‖ * ‖μ‖) ∧
    (‖∑ n ∈ Finset.range N, w n * F ((A + n : ℤ) : ZMod (r * s))‖ ≤
      7 * V * L * Real.sqrt (N : ℝ) *
          (Real.sqrt (r : ℝ) + Real.sqrt (Real.sqrt (s : ℝ))) +
        ‖∑ n ∈ Finset.range N, w n‖ * ‖μ‖)
:= by
  let F : ZMod (r * s) → ℂ := maskedReciprocalProduct (r * s) M a
  let μ : ℂ := (∑ x : ZMod (r * s), F x) / ((r * s : ℕ) : ℂ)
  let V : ℝ := if N = 0 then 0 else
    ‖w (N - 1)‖ + ∑ n ∈ Finset.range (N - 1), ‖w (n + 1) - w n‖
  let H : ℝ := 1 + Real.log ((r * s : ℕ) : ℝ)
  let C : ℝ := (6 : ℝ) ^ (r * s).primeFactors.card
  let L : ℝ := (12 : ℝ) ^ (r * s).primeFactors.card *
    ((r * s).divisors.card : ℝ) * H
  let B₁ : ℝ := 3 * C * Real.sqrt ((r * s : ℕ) : ℝ) * H
  let B₂ : ℝ := 7 * L * Real.sqrt (N : ℝ) *
    (Real.sqrt (r : ℝ) + Real.sqrt (Real.sqrt (s : ℝ)))
  by_cases hN : N = 0
  · subst N
    simp
  have hH : 0 ≤ H := by
    have hqone : (1 : ℝ) ≤ ((r * s : ℕ) : ℝ) := by
      exact_mod_cast (NeZero.one_le : 1 ≤ r * s)
    dsimp only [H]
    linarith [Real.log_nonneg hqone]
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hprefix₁ (m : ℕ) (_hm : m ≤ N) :
      ‖∑ n ∈ Finset.range m, (F ((A + n : ℤ) : ZMod (r * s)) - μ)‖ ≤ B₁ := by
    simpa only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      using (maskedReciprocalProduct_integer_interval_centered_bounds r s hrs hq M a hM A m).1
  have hprefix₂ (m : ℕ) (hm : m ≤ N) :
      ‖∑ n ∈ Finset.range m, (F ((A + n : ℤ) : ZMod (r * s)) - μ)‖ ≤ B₂ := by
    have hb := (maskedReciprocalProduct_integer_interval_centered_bounds r s hrs hq M a hM A m).2
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    refine hb.trans ?_
    change 7 * L * Real.sqrt (m : ℝ) *
      (Real.sqrt (r : ℝ) + Real.sqrt (Real.sqrt (s : ℝ))) ≤ B₂
    dsimp only [B₂]
    gcongr
  have hweighted (B : ℝ)
      (hprefix : ∀ m ≤ N,
        ‖∑ n ∈ Finset.range m, (F ((A + n : ℤ) : ZMod (r * s)) - μ)‖ ≤ B) :
      ‖∑ n ∈ Finset.range N, w n * F ((A + n : ℤ) : ZMod (r * s))‖ ≤
        V * B + ‖∑ n ∈ Finset.range N, w n‖ * ‖μ‖ := by
    have hc := rs_weighted_prefix_bound N
      (fun n => F ((A + n : ℤ) : ZMod (r * s)) - μ) w B hprefix
    have hv : V = ‖w (N - 1)‖ +
        ∑ n ∈ Finset.range (N - 1), ‖w (n + 1) - w n‖ := ite_eq_right hN
    rw [← hv] at hc
    have hid : (∑ n ∈ Finset.range N, w n * F ((A + n : ℤ) : ZMod (r * s))) =
        (∑ n ∈ Finset.range N, w n * (F ((A + n : ℤ) : ZMod (r * s)) - μ)) +
          (∑ n ∈ Finset.range N, w n) * μ := by
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
      ring
    calc
      _ ≤ ‖∑ n ∈ Finset.range N, w n * (F ((A + n : ℤ) : ZMod (r * s)) - μ)‖ +
          ‖(∑ n ∈ Finset.range N, w n) * μ‖ := by rw [hid]; exact norm_add_le _ _
      _ ≤ V * B + ‖∑ n ∈ Finset.range N, w n‖ * ‖μ‖ := by
        rw [norm_mul]
        exact add_le_add hc le_rfl
  dsimp only
  constructor
  · calc
      _ ≤ V * B₁ + ‖∑ n ∈ Finset.range N, w n‖ * ‖μ‖ := hweighted B₁ hprefix₁
      _ = _ := by dsimp only [B₁]; ring
  · calc
      _ ≤ V * B₂ + ‖∑ n ∈ Finset.range N, w n‖ * ‖μ‖ := hweighted B₂ hprefix₂
      _ = _ := by dsimp only [B₂]; ring

open Classical in
theorem reciprocalUnitPhase_pair_progression_bounds
    (m : Fin 2 → ℕ) (hm : ∀ i, Squarefree (m i))
    (d r s : ℕ) (hd : d ∣ Nat.lcm (m 0) (m 1))
    (hrs : Nat.Coprime r s)
    (hrs_q : r * s = Nat.lcm (m 0) (m 1) / d)
    (c ℓ : Fin 2 → ℤ) (A : ℤ) (K : ℕ) (w : ℕ → ℂ) :
    let q : ℕ := Nat.lcm (m 0) (m 1)
    let F : ℤ → ℂ := fun t => ∏ i : Fin 2,
      letI : NeZero (m i) := ⟨(hm i).ne_zero⟩
      reciprocalUnitPhase (m i) (c i : ZMod (m i))
        ((t + ℓ i : ℤ) : ZMod (m i))
    let δ : Fin 2 → ℕ := fun i => m i / Nat.gcd (m 0) (m 1)
    let δ' : Fin 2 → ℕ := fun i => δ i / Nat.gcd d (δ i)
    let B : ℝ := ∏ i : Fin 2,
      (Nat.gcd (c i).natAbs (δ' i) : ℝ) / (δ' i : ℝ)
    let V : ℝ := if K = 0 then 0 else
      ‖w (K - 1)‖ + ∑ n ∈ Finset.range (K - 1), ‖w (n + 1) - w n‖
    let H : ℝ := 1 + Real.log (q : ℝ)
    let C : ℝ := (6 : ℝ) ^ q.primeFactors.card
    let L : ℝ := (12 : ℝ) ^ q.primeFactors.card *
      (q.divisors.card : ℝ) * H
    (‖∑ n ∈ Finset.range K, w n * F (A + (d : ℤ) * (n : ℤ))‖ ≤
      3 * V * C * Real.sqrt ((q / d : ℕ) : ℝ) * H +
        ‖∑ n ∈ Finset.range K, w n‖ * B) ∧
    (‖∑ n ∈ Finset.range K, w n * F (A + (d : ℤ) * (n : ℤ))‖ ≤
      7 * V * L * Real.sqrt (K : ℝ) *
          (Real.sqrt (r : ℝ) + Real.sqrt (Real.sqrt (s : ℝ))) +
        ‖∑ n ∈ Finset.range K, w n‖ * B) := by
  let q := Nat.lcm (m 0) (m 1)
  let F : ℤ → ℂ := fun b => ∏ i : Fin 2,
    letI : NeZero (m i) := ⟨(hm i).ne_zero⟩
    reciprocalUnitPhase (m i) (c i : ZMod (m i)) ((b + ℓ i : ℤ) : ZMod (m i))
  let δ : Fin 2 → ℕ := fun i => m i / Nat.gcd (m 0) (m 1)
  let δ' : Fin 2 → ℕ := fun i => δ i / Nat.gcd d (δ i)
  let B : ℝ := ∏ i : Fin 2, (Nat.gcd (c i).natAbs (δ' i) : ℝ) / (δ' i : ℝ)
  let V : ℝ := if K = 0 then 0 else
    ‖w (K - 1)‖ + ∑ n ∈ Finset.range (K - 1), ‖w (n + 1) - w n‖
  let H : ℝ := 1 + Real.log (q : ℝ)
  let C : ℝ := (6 : ℝ) ^ q.primeFactors.card
  let L : ℝ := (12 : ℝ) ^ q.primeFactors.card * (q.divisors.card : ℝ) * H
  have hq : Squarefree q := squarefree_lcm_pair (hm 0) (hm 1)
  let _ : NeZero q := ⟨hq.ne_zero⟩
  let _ : NeZero d := ⟨ne_zero_of_dvd_ne_zero hq.ne_zero hd⟩
  let _ (i : Fin 2) : NeZero (m i) := ⟨(hm i).ne_zero⟩
  have hmi (i : Fin 2) : m i ∣ q := by
    fin_cases i
    · exact Nat.dvd_lcm_left _ _
    · exact Nat.dvd_lcm_right _ _
  let t := r * s
  have hmul : d * t = q := by
    simpa [t, hrs_q, mul_comm] using (Nat.div_mul_cancel hd)
  have htq : t ∣ q := by rw [← hmul]; exact dvd_mul_left t d
  have hhs : Squarefree t := hq.squarefree_of_dvd htq
  let _ : NeZero t := ⟨hhs.ne_zero⟩
  let _ : NeZero r := ⟨left_ne_zero_of_mul (show r * s ≠ 0 from hhs.ne_zero)⟩
  let _ : NeZero s := ⟨right_ne_zero_of_mul (show r * s ≠ 0 from hhs.ne_zero)⟩
  have hdt : Nat.Coprime d t := Nat.coprime_of_squarefree_mul (by rwa [hmul])
  have hchoice (p : q.primeFactors) : p.1 ∣ t ↔ ¬p.1 ∣ d := by
    have hp := Nat.prime_of_mem_primeFactors p.2
    constructor
    · intro hpd
      exact hp.coprime_iff_not_dvd.mp (hdt.symm.of_dvd_left hpd)
    · intro hpnd
      have hqpd : p.1 ∣ d * t := by rw [hmul]; exact Nat.dvd_of_mem_primeFactors p.2
      exact (hp.dvd_mul.mp hqpd).resolve_left hpnd
  let I : (p : q.primeFactors) → Finset (Fin 2) := fun p =>
    Finset.univ.filter (fun i => p.1 ∣ m i)
  let M : (p : q.primeFactors) → Finset (ZMod p.1) := fun p =>
    (I p).image (fun i => -(ℓ i : ZMod p.1))
  let a : (p : q.primeFactors) → ZMod p.1 → ZMod p.1 := fun p z =>
    ∑ i ∈ I p, if -(ℓ i : ZMod p.1) = z then
      (c i : ZMod p.1) * (((m i / p.1 : ℕ) : ZMod p.1)⁻¹) else 0
  have hident := reciprocalUnitPhase_pair_eq_maskedReciprocalProduct q hq m hmi c ℓ
  have hM : ∀ p : q.primeFactors, (M p).card ≤ 2 := hident.1
  have hid (u : ℤ) : F u = maskedReciprocalProduct q M a (u : ZMod q) := by
    rw [← hident.2 (u : ZMod q)]
    apply Finset.prod_congr rfl
    intro i hi
    have heq : (((u : ZMod q).val : ℕ) : ZMod (m i)) = (u : ZMod (m i)) := by
      simpa only [ZMod.cast_eq_val] using ZMod.cast_intCast (R := ZMod (m i)) (hmi i) u
    rw [Int.cast_add, ← heq]
  let sign : ℂ := ∏ p : q.primeFactors, if p.1 ∣ d then
    @maskedReciprocalLocal p.1 ⟨Nat.prime_of_mem_primeFactors p.2⟩ (M p) (a p) (A : ZMod p.1)
    else 1
  have hsign : ‖sign‖ ≤ 1 := by
    dsimp only [sign]
    rw [norm_prod]
    apply Finset.prod_le_one₀
    · intro p hp
      split_ifs <;> exact norm_nonneg _
    · intro p hp
      split_ifs
      · rw [norm_maskedReciprocalLocal]; split_ifs <;> norm_num
      · simp
  let ι : t.primeFactors → q.primeFactors := fun p =>
    ⟨p.1, Nat.primeFactors_mono htq (NeZero.ne q) p.2⟩
  let Mt := fun p : t.primeFactors => M (ι p)
  let aT : (p : t.primeFactors) → ZMod p.1 → ZMod p.1 := fun p : t.primeFactors => a (ι p)
  let Ft := maskedReciprocalProduct t Mt aT
  have hseparate (u : ℤ) : F (A + (d : ℤ) * u) =
      sign * Ft ((A + (d : ℤ) * u : ℤ) : ZMod t) := by
    rw [hid]
    exact restrict_masked_constants q d t htq hhs hchoice M a A u
  have (p : t.primeFactors) : Fact p.1.Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
  let M' : (p : t.primeFactors) → Finset (ZMod p.1) := fun p =>
    (Mt p).image (fun z => (z - (A : ZMod p.1)) / (d : ZMod p.1))
  let a' : (p : t.primeFactors) → ZMod p.1 → ZMod p.1 := fun p y =>
    aT p ((A : ZMod p.1) + (d : ZMod p.1) * y) / (d : ZMod p.1)
  let F' := maskedReciprocalProduct t M' a'
  let μ' : ℂ := (∑ x : ZMod t, F' x) / (t : ℂ)
  have haff := maskedReciprocalProduct_affine_transport t d hdt Mt aT A
  have hM' (p : t.primeFactors) : (M' p).card ≤ 2 := (haff.1 p).trans_le (hM (ι p))
  have hph (n : ℕ) : F (A + (d : ℤ) * (n : ℤ)) = sign * F' (n : ZMod t) := by
    rw [hseparate]
    congr 1
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast] using haff.2.2.1 (n : ZMod t)
  have hmean : ‖μ'‖ ≤ B := by
    rw [show μ' = (∑ x : ZMod t, maskedReciprocalProduct t Mt aT x) / (t : ℂ) from haff.2.2.2]
    exact residual_pair_mean q d t hmul hdt hq hhs m hmi c ℓ
  have hsmall : ‖∑ n ∈ Finset.range K, w n * F (A + (d : ℤ) * (n : ℤ))‖ ≤
      ‖∑ n ∈ Finset.range K, w n * F' (n : ZMod t)‖ := by
    have heq : (∑ n ∈ Finset.range K, w n * F (A + (d : ℤ) * (n : ℤ))) =
        sign * (∑ n ∈ Finset.range K, w n * F' (n : ZMod t)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n hn
      rw [hph]
      ring
    rw [heq, norm_mul]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hsign (norm_nonneg
      (∑ n ∈ Finset.range K, w n * F' (n : ZMod t)))
  let Ht : ℝ := 1 + Real.log (t : ℝ)
  let Ct : ℝ := (6 : ℝ) ^ t.primeFactors.card
  let Lt : ℝ := (12 : ℝ) ^ t.primeFactors.card * (t.divisors.card : ℝ) * Ht
  have hv : 0 ≤ V := by dsimp only [V]; split_ifs <;> positivity
  obtain ⟨hhle, hcle, hlle⟩ := residual_to_ambient_losses t q htq
  change Ht ≤ H at hhle
  change Ct ≤ C at hcle
  change Lt ≤ L at hlle
  have hb := maskedReciprocalProduct_integer_interval_bounds r s hrs hhs M' a' hM' 0 K w
  change (‖∑ n ∈ Finset.range K, w n * F' ((0 + (n : ℤ) : ℤ) : ZMod t)‖ ≤
      3 * V * Ct * Real.sqrt (t : ℝ) * Ht + ‖∑ n ∈ Finset.range K, w n‖ * ‖μ'‖) ∧
    (‖∑ n ∈ Finset.range K, w n * F' ((0 + (n : ℤ) : ℤ) : ZMod t)‖ ≤
      7 * V * Lt * Real.sqrt (K : ℝ) *
        (Real.sqrt (r : ℝ) + Real.sqrt (Real.sqrt (s : ℝ))) +
      ‖∑ n ∈ Finset.range K, w n‖ * ‖μ'‖) at hb
  have hb' : (‖∑ n ∈ Finset.range K, w n * F' (n : ZMod t)‖ ≤
      3 * V * Ct * Real.sqrt (t : ℝ) * Ht + ‖∑ n ∈ Finset.range K, w n‖ * ‖μ'‖) ∧
    (‖∑ n ∈ Finset.range K, w n * F' (n : ZMod t)‖ ≤
      7 * V * Lt * Real.sqrt (K : ℝ) *
        (Real.sqrt (r : ℝ) + Real.sqrt (Real.sqrt (s : ℝ))) +
      ‖∑ n ∈ Finset.range K, w n‖ * ‖μ'‖) := by simpa only [zero_add, Int.cast_natCast] using hb
  have hmule : ‖∑ n ∈ Finset.range K, w n‖ * ‖μ'‖ ≤ ‖∑ n ∈ Finset.range K, w n‖ * B :=
    mul_le_mul_of_nonneg_left hmean (norm_nonneg _)
  change (_ ≤ _) ∧ (_ ≤ _)
  constructor
  · calc
      _ ≤ ‖∑ n ∈ Finset.range K, w n * F' (n : ZMod t)‖ := hsmall
      _ ≤ _ := hb'.1
      _ ≤ 3 * V * C * Real.sqrt ((q / d : ℕ) : ℝ) * H + ‖∑ n ∈ Finset.range K, w n‖ * B := by
        rw [← hrs_q]
        gcongr
      _ = _ := rfl
  · calc
      _ ≤ ‖∑ n ∈ Finset.range K, w n * F' (n : ZMod t)‖ := hsmall
      _ ≤ _ := hb'.2
      _ ≤ 7 * V * L * Real.sqrt (K : ℝ) *
            (Real.sqrt (r : ℝ) + Real.sqrt (Real.sqrt (s : ℝ))) +
          ‖∑ n ∈ Finset.range K, w n‖ * B := by
        gcongr
      _ = _ := rfl

end PrimeGap186
end

namespace PrimeGap186

open Set

theorem intervalIntegrable_exp_sub_one_div (T : ℝ) (hT : 0 < T) :
    IntervalIntegrable (fun t : ℝ => (Real.exp (-t) - 1) / t) volume 0 T := by
  classical
  let g := Function.update (fun t : ℝ => (Real.exp (-t) - 1) / t) 0 (-1)
  have hg : Continuous g := by
    apply continuous_iff_continuousAt.mpr
    intro t
    by_cases ht : t = 0
    · subst t
      have hd : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-1) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).neg.exp
      simpa [g] using hd.continuousAt_div
    · rw [continuousAt_update_of_ne ht]
      exact ((Real.continuous_exp.comp continuous_neg).continuousAt.sub
        continuousAt_const).div continuousAt_id ht
  apply (hg.intervalIntegrable 0 T).congr_uIoo
  intro t ht
  have ht' : t ∈ Ioo 0 T := by simpa [uIoo_of_lt hT] using ht
  have ht0 : t ≠ 0 := ht'.1.ne'
  simp [g, Function.update_of_ne ht0]

theorem exp_sub_one_mul_log_tendsto_zero :
    Tendsto (fun t : ℝ => (Real.exp (-t) - 1) * Real.log t) (𝓝[>] 0) (𝓝 0) := by
  have hd : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-1) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).neg.exp
  have hs := hd.tendsto_slope_zero_right
  have hl := tendsto_log_mul_rpow_nhdsGT_zero (r := (1 : ℝ)) zero_lt_one
  have h := hs.mul hl
  simp only [zero_add, neg_zero, Real.exp_zero, smul_eq_mul, Real.rpow_one,
    mul_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : t ≠ 0 := (show 0 < t from ht).ne'
  calc
    _ = (t⁻¹ * t) * ((Real.exp (-t) - 1) * Real.log t) := by ring
    _ = _ := by rw [inv_mul_cancel₀ ht0, one_mul]

theorem log_add_integral_exp_sub_one_div (T : ℝ) (hT : 0 < T) :
    Real.log T + (∫ t in (0 : ℝ)..T, (Real.exp (-t) - 1) / t) =
      Real.exp (-T) * Real.log T + ∫ t in (0 : ℝ)..T, Real.log t * Real.exp (-t) := by
  have hi := intervalIntegrable_exp_sub_one_div T hT
  have hj : IntervalIntegrable (fun t : ℝ => Real.log t * Real.exp (-t)) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr
      (integrableOn_log_mul_exp_neg.mono_set Ioc_subset_Ioi_self)
  have hder (t : ℝ) (ht : t ∈ Ioo 0 T) :
      HasDerivAt (fun t : ℝ => (Real.exp (-t) - 1) * Real.log t)
        ((Real.exp (-t) - 1) / t - Real.log t * Real.exp (-t)) t := by
    convert! ((hasDerivAt_id t).neg.exp.sub_const 1).mul
      (Real.hasDerivAt_log ht.1.ne') using 1
    dsimp
    ring
  have hb : Tendsto (fun t : ℝ => (Real.exp (-t) - 1) * Real.log t)
      (𝓝[<] T) (𝓝 ((Real.exp (-T) - 1) * Real.log T)) :=
    (((Real.continuous_exp.comp continuous_neg).continuousAt.sub continuousAt_const).mul
      (Real.continuousAt_log hT.ne')).tendsto.mono_left nhdsWithin_le_nhds
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hT hder
    (hi.sub hj) exp_sub_one_mul_log_tendsto_zero hb
  rw [intervalIntegral.integral_sub hi hj, sub_zero] at h
  nlinarith

theorem scaled_exp_integral_tendsto :
    Tendsto (fun T : ℝ => T * Real.exp
      (∫ t in (0 : ℝ)..T, (Real.exp (-t) - 1) / t)) atTop
      (𝓝 (Real.exp (-Real.eulerMascheroniConstant))) := by
  have hb : Tendsto (fun T : ℝ => Real.exp (-T) * Real.log T) atTop (𝓝 0) := by
    apply squeeze_zero'
    · filter_upwards [eventually_ge_atTop 1] with T hT
      exact mul_nonneg (Real.exp_nonneg _) (Real.log_nonneg hT)
    · filter_upwards [eventually_ge_atTop 1] with T hT
      exact mul_le_mul_of_nonneg_left (Real.log_le_self (by positivity)) (Real.exp_nonneg _)
    · simpa [pow_one, mul_comm] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have hi := intervalIntegral_tendsto_integral_Ioi 0 integrableOn_log_mul_exp_neg
    (tendsto_id : Tendsto (fun T : ℝ => T) atTop atTop)
  rw [integral_log_mul_exp_neg_eq_deriv_Gamma, Real.hasDerivAt_Gamma_one.deriv] at hi
  have hlog : Tendsto (fun T : ℝ => Real.log T +
      ∫ t in (0 : ℝ)..T, (Real.exp (-t) - 1) / t) atTop
      (𝓝 (-Real.eulerMascheroniConstant)) := by
    have hsum := hb.add hi
    rw [zero_add] at hsum
    apply hsum.congr'
    filter_upwards [eventually_gt_atTop 0] with T hT
    exact (log_add_integral_exp_sub_one_div T hT).symm
  apply (Real.continuous_exp.tendsto _ |>.comp hlog).congr'
  filter_upwards [eventually_gt_atTop 0] with T hT
  simp [Real.exp_add, Real.exp_log hT]

end PrimeGap186

section
open Set

theorem PrimeGap186.fragmentLaplace_scaled_tendsto
    (κ : ℝ) (hκ : 0 < κ) :
    Filter.Tendsto
      (fun s : ℝ => s * Real.exp
        (∫ u in (0 : ℝ)..κ, (Real.exp (-s * u) - 1) / u))
      Filter.atTop
      (nhds (Real.exp (-Real.eulerMascheroniConstant) / κ)) := by
  have h := PrimeGap186.scaled_exp_integral_tendsto.comp
    (Tendsto.atTop_mul_const hκ (tendsto_id : Tendsto (fun s : ℝ => s) atTop atTop))
  apply (h.div_const κ).congr'
  filter_upwards [eventually_gt_atTop 0] with s hs
  have hsub : (∫ u in (0 : ℝ)..κ, (Real.exp (-s * u) - 1) / u) =
      ∫ t in (0 : ℝ)..s * κ, (Real.exp (-t) - 1) / t := by
    simpa only [smul_eq_mul, div_eq_mul_inv, neg_mul, mul_neg, mul_zero, mul_comm] using
      (Frullani.integral_comp_mul_inv_smul
        (f := fun t : ℝ => Real.exp (-t) - 1) (ε := 0) (r := κ) hs.ne')
  dsimp only [Function.comp_apply, id_eq]
  rw [hsub, mul_assoc, mul_div_assoc, mul_div_cancel_left₀ _ hκ.ne']

end

section
open Set

theorem PrimeGap186.uniform_mixture_restrict_and_remainder
    (κ : ℝ) (hκ : 0 < κ) (μ : MeasureTheory.Measure ℝ)
    [MeasureTheory.IsProbabilityMeasure μ]
    (hμ : ∀ᵐ z ∂μ, 0 ≤ z) :
    let ν := MeasureTheory.Measure.map
      (fun p : ℝ × ℝ => p.1 * (κ + p.2))
      ((MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)).prod μ)
    let A := ∫ z, (κ + z)⁻¹ ∂μ
    MeasureTheory.IsProbabilityMeasure ν ∧
      (∀ᵐ z ∂ν, 0 ≤ z) ∧
      ν.restrict (Set.Ioo 0 κ) =
        ENNReal.ofReal A • MeasureTheory.volume.restrict (Set.Ioo 0 κ) ∧
      ∀ s : ℝ, 0 < s →
        0 ≤ A - s * (∫ z, Real.exp (-s * z) ∂ν) ∧
        A - s * (∫ z, Real.exp (-s * z) ∂ν) ≤ Real.exp (-κ * s) / κ := by
  let U : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  let F : ℝ × ℝ → ℝ := fun p => p.1 * (κ + p.2)
  have hF : Measurable F := by fun_prop
  let : IsProbabilityMeasure U := ⟨by simp [U]⟩
  have hprod : ∀ᵐ p ∂U.prod μ, 0 ≤ F p := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_le measurable_const hF)).2
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    filter_upwards [hμ] with z hz
    exact mul_nonneg hu.1.le (by dsimp; linarith)
  have hν : IsProbabilityMeasure (Measure.map F (U.prod μ)) :=
    inferInstance
  have hνpos : ∀ᵐ z ∂Measure.map F (U.prod μ), 0 ≤ z :=
    (ae_map_iff hF.aemeasurable measurableSet_Ici).2 hprod
  have hinv : Integrable (fun z : ℝ => (κ + z)⁻¹) μ := by
    apply Integrable.of_bound (by fun_prop) κ⁻¹
    filter_upwards [hμ] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (by linarith))]
    exact inv_anti₀ hκ (by linarith)
  have hnonneg : ∀ᵐ z ∂μ, 0 ≤ (κ + z)⁻¹ :=
    hμ.mono fun z hz => inv_nonneg.mpr (by linarith)
  refine ⟨hν, hνpos, ?_, ?_⟩
  · apply Measure.ext
    intro t ht
    rw [Measure.restrict_apply ht, Measure.map_apply hF (ht.inter measurableSet_Ioo),
      Measure.prod_apply_symm (hF (ht.inter measurableSet_Ioo)), smul_apply, smul_eq_mul,
      Measure.restrict_apply ht, ofReal_integral_eq_lintegral_ofReal hinv hnonneg,
      ← lintegral_mul_const _ (by fun_prop)]
    apply lintegral_congr_ae
    filter_upwards [hμ] with z hz
    have ha : 0 < κ + z := by linarith
    have hs : (fun u : ℝ => u * (κ + z)) ⁻¹' (t ∩ Ioo 0 κ) ⊆ Ioc 0 1 := by
      intro u hu
      change u * (κ + z) ∈ t ∩ Ioo 0 κ at hu
      have hu0 : 0 < u := (mul_pos_iff_of_pos_right ha).mp hu.2.1
      refine ⟨hu0, ?_⟩
      have hlt : u * (κ + z) < 1 * (κ + z) := by nlinarith [hu.2.2]
      exact ((mul_lt_mul_iff_left₀ ha).mp hlt).le
    change (volume.restrict (Ioc (0 : ℝ) 1))
      ((fun u : ℝ => u * (κ + z)) ⁻¹' (t ∩ Ioo 0 κ)) = _
    rw [Measure.restrict_apply' (s := Ioc (0 : ℝ) 1) measurableSet_Ioc, inter_eq_left.mpr hs,
      Real.volume_preimage_mul_right ha.ne', abs_of_pos (inv_pos.mpr ha)]
  · intro s hs
    have hrem : Integrable (fun z : ℝ => Real.exp (-s * (κ + z)) * (κ + z)⁻¹) μ := by
      apply hinv.mono' (by fun_prop)
      filter_upwards [hμ] with z hz
      have ha : 0 < κ + z := by linarith
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (inv_pos.mpr ha).le)]
      exact mul_le_of_le_one_left (inv_pos.mpr ha).le
        (Real.exp_le_one_iff.mpr (by nlinarith))
    have hexp : Integrable (fun p : ℝ × ℝ => Real.exp (-s * F p)) (U.prod μ) := by
      apply Integrable.of_bound (by fun_prop) 1
      filter_upwards [hprod] with p hp
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by nlinarith)
    have hinner (z : ℝ) (hz : 0 ≤ z) :
        s * (∫ u, Real.exp (-s * (u * (κ + z))) ∂U) =
          (κ + z)⁻¹ - Real.exp (-s * (κ + z)) * (κ + z)⁻¹ := by
      have ha : κ + z ≠ 0 := ne_of_gt (by linarith)
      have hc : -s * (κ + z) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hs.ne') ha
      have hscale := intervalIntegral.integral_comp_mul_left
        (a := (0 : ℝ)) (b := 1) Real.exp hc
      simp only [mul_zero, mul_one, integral_exp,
        Real.exp_zero, smul_eq_mul] at hscale
      rw [show (∫ u, Real.exp (-s * (u * (κ + z))) ∂U) =
          ∫ u in (0 : ℝ)..1, Real.exp ((-s * (κ + z)) * u) by
        rw [intervalIntegral.integral_of_le zero_le_one]
        congr 1
        ext u
        congr 1
        ring, hscale]
      field_simp
      ring
    have hid :
        (∫ z, (κ + z)⁻¹ ∂μ) -
            s * (∫ z, Real.exp (-s * z) ∂Measure.map F (U.prod μ)) =
          ∫ z, Real.exp (-s * (κ + z)) * (κ + z)⁻¹ ∂μ := by
      rw [integral_map_of_stronglyMeasurable hF (by fun_prop), integral_prod_symm _ hexp,
        ← integral_const_mul]
      have heq :
          (∫ z, s * (∫ u, Real.exp (-s * F (u, z)) ∂U) ∂μ) =
            ∫ z, (κ + z)⁻¹ - Real.exp (-s * (κ + z)) * (κ + z)⁻¹ ∂μ := by
        apply integral_congr_ae
        filter_upwards [hμ] with z hz using hinner z hz
      rw [heq, integral_sub hinv hrem]
      ring
    change 0 ≤ (∫ z, (κ + z)⁻¹ ∂μ) -
        s * (∫ z, Real.exp (-s * z) ∂Measure.map F (U.prod μ)) ∧ _
    rw [hid]
    constructor
    · apply integral_nonneg_of_ae
      filter_upwards [hμ] with z hz
      exact mul_nonneg (Real.exp_pos _).le (inv_nonneg.mpr (by linarith))
    · calc
        (∫ z, Real.exp (-s * (κ + z)) * (κ + z)⁻¹ ∂μ) ≤
            ∫ _ : ℝ, Real.exp (-κ * s) / κ ∂μ := by
          apply integral_mono_ae hrem (integrable_const _)
          filter_upwards [hμ] with z hz
          have ha : 0 < κ + z := by linarith
          rw [div_eq_mul_inv]
          apply mul_le_mul
          · exact Real.exp_le_exp.mpr (by nlinarith)
          · exact inv_anti₀ hκ (by linarith)
          · exact (inv_pos.mpr ha).le
          · exact (Real.exp_pos _).le
        _ = Real.exp (-κ * s) / κ := by simp

end

namespace PrimeGap186

open Set

theorem nonnegative_laplace_measure_ext
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ x ∂μ, 0 ≤ x) (hν : ∀ᵐ x ∂ν, 0 ≤ x)
    (hL : ∀ s : ℝ, 0 ≤ s →
      (∫ x, Real.exp (-s * x) ∂μ) = ∫ x, Real.exp (-s * x) ∂ν) :
    μ = ν := by
  let E := Fin 1 → ℝ≥0
  let f : ℝ → E := fun x _ => x.toNNReal
  have hf : Measurable f := by fun_prop
  let P : ProbabilityMeasure E :=
    ⟨Measure.map f μ, inferInstance⟩
  let Q : ProbabilityMeasure E :=
    ⟨Measure.map f ν, inferInstance⟩
  have htransform (s : Fin 1 → ℝ≥0) :
      (∫ v, Real.exp (-(∑ j, (s j : ℝ) * (v j : ℝ))) ∂(P : Measure E)) =
        ∫ v, Real.exp (-(∑ j, (s j : ℝ) * (v j : ℝ))) ∂(Q : Measure E) := by
    change (∫ v, Real.exp (-(∑ j, (s j : ℝ) * (v j : ℝ))) ∂Measure.map f μ) =
      ∫ v, Real.exp (-(∑ j, (s j : ℝ) * (v j : ℝ))) ∂Measure.map f ν
    have hc : Continuous (fun v : E =>
        Real.exp (-(∑ j, (s j : ℝ) * (v j : ℝ)))) := by fun_prop
    rw [integral_map hf.aemeasurable hc.aestronglyMeasurable,
      integral_map hf.aemeasurable hc.aestronglyMeasurable]
    calc
      _ = ∫ x, Real.exp (-(s 0 : ℝ) * x) ∂μ := by
        apply integral_congr_ae
        filter_upwards [hμ] with x hx
        simp [f, Real.toNNReal_of_nonneg hx]
      _ = ∫ x, Real.exp (-(s 0 : ℝ) * x) ∂ν := hL _ (s 0).coe_nonneg
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [hν] with x hx
        simp [f, Real.toNNReal_of_nonneg hx]
  have hlim : Tendsto (fun _ : ℕ => P) atTop (𝓝 Q) := by
    apply tendsto_of_tight_of_joint_nonnegative_laplace
    · simpa only [Set.range_const] using
        (isTightMeasureSet_singleton (μ := (P : Measure E)))
    · intro s
      rw [htransform]
      exact tendsto_const_nhds
  have heq : P = Q := tendsto_nhds_unique tendsto_const_nhds hlim
  have heq' : Measure.map f μ = Measure.map f ν :=
    congrArg (fun p : ProbabilityMeasure E => (p : Measure E)) heq
  let g : E → ℝ := fun v => (v 0 : ℝ)
  have hg : Measurable g := by fun_prop
  have hback (η : Measure ℝ) (hη : ∀ᵐ x ∂η, 0 ≤ x) :
      Measure.map g (Measure.map f η) = η := by
    rw [Measure.map_map hg hf]
    calc
      _ = Measure.map id η := Measure.map_congr (by
        filter_upwards [hη] with x hx
        simp [g, f, Real.toNNReal_of_nonneg hx])
      _ = η := Measure.map_id
  simpa only [hback μ hμ, hback ν hν] using congrArg (Measure.map g) heq'

theorem fragmentLaplace_primitive (κ s : ℝ) (hκ : 0 < κ) (hs : 0 ≤ s) :
    (∫ v in (0 : ℝ)..s, Real.exp (-κ * v) *
      Real.exp (∫ u in (0 : ℝ)..κ, (Real.exp (-v * u) - 1) / u)) =
      s * Real.exp (∫ u in (0 : ℝ)..κ, (Real.exp (-s * u) - 1) / u) := by
  let f : ℝ → ℝ := fun u => (Real.exp (-u) - 1) / u
  let F : ℝ → ℝ := fun t => ∫ u in (0 : ℝ)..t, f u
  let L : ℝ → ℝ := fun v => Real.exp (F (v * κ))
  have hfm : Measurable f := by dsimp [f]; fun_prop
  have hfi (t : ℝ) (ht : 0 ≤ t) : IntervalIntegrable f volume 0 t := by
    rcases ht.eq_or_lt with rfl | ht
    · simp
    · exact intervalIntegrable_exp_sub_one_div t ht
  have hscale (v : ℝ) :
      (∫ u in (0 : ℝ)..κ, (Real.exp (-v * u) - 1) / u) = F (v * κ) := by
    by_cases hv : v = 0
    · simp [hv, F, f]
    simpa only [f, F, smul_eq_mul, div_eq_mul_inv, neg_mul, mul_neg, mul_zero, mul_comm] using
      (Frullani.integral_comp_mul_inv_smul
        (f := fun u : ℝ => Real.exp (-u) - 1) (ε := 0) (r := κ) hv)
  simp_rw [hscale]
  change (∫ v in (0 : ℝ)..s, Real.exp (-κ * v) * L v) = s * L s
  have hFcont : ContinuousOn F (Set.Icc 0 (s * κ)) := by
    simpa only [Set.uIcc_of_le (mul_nonneg hs hκ.le)] using
      (intervalIntegral.continuousOn_primitive_interval' (hfi (s * κ) (mul_nonneg hs hκ.le))
        (a := 0) Set.left_mem_uIcc)
  have hLc : ContinuousOn L (Set.Icc 0 s) := by
    apply (hFcont.comp (continuous_id.mul_const κ).continuousOn ?_).rexp
    intro v hv
    exact ⟨mul_nonneg hv.1 hκ.le, mul_le_mul_of_nonneg_right hv.2 hκ.le⟩
  have hLd (v : ℝ) (hv : 0 < v) :
      HasDerivAt (fun t => t * L t) (Real.exp (-κ * v) * L v) v := by
    have hvκ : 0 < v * κ := mul_pos hv hκ
    have hfc : ContinuousAt f (v * κ) := by
      dsimp [f]
      exact (Real.continuous_exp.continuousAt.comp continuousAt_id.neg |>.sub
        continuousAt_const).div continuousAt_id hvκ.ne'
    have hFd : HasDerivAt F (f (v * κ)) (v * κ) :=
      intervalIntegral.integral_hasDerivAt_right (hfi (v * κ) hvκ.le)
        hfm.stronglyMeasurable.stronglyMeasurableAtFilter hfc
    convert! (hasDerivAt_id v).mul
      ((hFd.comp v ((hasDerivAt_id v).mul_const κ)).exp) using 1
    dsimp [f, L]
    rw [show -κ * v = -(v * κ) by ring]
    field_simp [hv.ne', hκ.ne']
    ring
  have hc : ContinuousOn (fun v => v * L v) (Set.Icc 0 s) :=
    continuousOn_id.mul hLc
  have hi : IntervalIntegrable (fun v => Real.exp (-κ * v) * L v) volume 0 s :=
    ((by fun_prop : Continuous (fun v : ℝ => Real.exp (-κ * v))).continuousOn.mul
      hLc).intervalIntegrable_of_Icc hs
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs hc
    (fun v hv => hLd v hv.1) hi
  simpa using h

end PrimeGap186

section
open Set

theorem PrimeGap186.fragmentLaw_mass_perpetuity
    (κ : ℝ) (hκ : 0 < κ) :
    let μ := MeasureTheory.Measure.map
      (fun c : MeasureTheory.FiniteMeasure ℝ => (c.mass : ℝ))
      (PrimeGap186.fragmentLaw κ)
    μ = MeasureTheory.Measure.map
      (fun p : ℝ × ℝ => p.1 * (κ + p.2))
      ((MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)).prod μ) := by
  let μ := Measure.map (fun c : FiniteMeasure ℝ => (c.mass : ℝ)) (PrimeGap186.fragmentLaw κ)
  let U : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  let f : ℝ × ℝ → ℝ := fun p => p.1 * (κ + p.2)
  let ν := Measure.map f (U.prod μ)
  let L : ℝ → ℝ := fun s => Real.exp
    (∫ u in (0 : ℝ)..κ, (Real.exp (-s * u) - 1) / u)
  change μ = ν
  have hm : Measurable (fun c : FiniteMeasure ℝ => (c.mass : ℝ)) := by
    have h : Measurable (fun c : FiniteMeasure ℝ => (c : Measure ℝ) Set.univ) :=
      (Measure.measurable_coe MeasurableSet.univ).comp measurable_subtype_coe
    simpa only [← FiniteMeasure.ennreal_mass, ENNReal.coe_toReal] using h.ennreal_toReal
  let : IsProbabilityMeasure (PrimeGap186.fragmentLaw κ) :=
    PrimeGap186.fragmentLaw_isProbabilityMeasure κ
  let : IsProbabilityMeasure μ := inferInstance
  let : IsProbabilityMeasure U := ⟨by simp [U]⟩
  have hf : Measurable f := by fun_prop
  have hμ : ∀ᵐ z ∂μ, 0 ≤ z :=
    (ae_map_iff hm.aemeasurable measurableSet_Ici).2
      (ae_of_all _ fun c => c.mass.coe_nonneg)
  have hmix := PrimeGap186.uniform_mixture_restrict_and_remainder κ hκ μ hμ
  let : IsProbabilityMeasure ν := hmix.1
  have hν : ∀ᵐ z ∂ν, 0 ≤ z := hmix.2.1
  have hprod : ∀ᵐ p ∂U.prod μ, 0 ≤ f p :=
    (ae_map_iff hf.aemeasurable measurableSet_Ici).1 hν
  have hLaplace (v : ℝ) (hv : 0 ≤ v) :
      (∫ z, Real.exp (-v * z) ∂μ) = L v := by
    rw [integral_map_of_stronglyMeasurable hm (by fun_prop)]
    exact PrimeGap186.integral_exp_neg_mass_fragmentLaw κ v hκ hv
  apply PrimeGap186.nonnegative_laplace_measure_ext μ ν hμ hν
  intro s hs
  rcases hs.eq_or_lt with rfl | hs
  · simp
  have hi : Integrable (fun p : ℝ × ℝ => Real.exp (-s * f p)) (U.prod μ) := by
    apply Integrable.of_bound (by fun_prop) 1
    filter_upwards [hprod] with p hp
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by nlinarith)
  rw [hLaplace s hs.le]
  symm
  change (∫ z, Real.exp (-s * z) ∂Measure.map f (U.prod μ)) = L s
  rw [integral_map_of_stronglyMeasurable hf (by fun_prop), integral_prod _ hi]
  have hinner :
      (∫ u, ∫ z, Real.exp (-s * f (u, z)) ∂μ ∂U) =
        ∫ u in (0 : ℝ)..1, Real.exp (-κ * (s * u)) * L (s * u) := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have he (z : ℝ) :
        Real.exp (-s * f (u, z)) =
          Real.exp (-κ * (s * u)) * Real.exp (-(s * u) * z) := by
      rw [← Real.exp_add]
      congr 1
      dsimp [f]
      ring
    simp_rw [he]
    rw [integral_const_mul, hLaplace (s * u) (mul_nonneg hs.le hu.1.le)]
  rw [hinner]
  have hscale := intervalIntegral.integral_comp_mul_left
    (a := (0 : ℝ)) (b := 1)
    (fun v : ℝ => Real.exp (-κ * v) * L v) hs.ne'
  simp only [mul_zero, mul_one, smul_eq_mul] at hscale
  have hprimitive :
      (∫ v in (0 : ℝ)..s, Real.exp (-κ * v) * L v) = s * L s :=
    PrimeGap186.fragmentLaplace_primitive κ s hκ hs.le
  rw [hscale, hprimitive, inv_mul_cancel_left₀ hs.ne']

theorem PrimeGap186.fragmentLaw_mass_restrict_Ioo
    (κ : ℝ) (hκ : 0 < κ) :
    ((ENNReal.ofReal (Real.exp Real.eulerMascheroniConstant * κ)) •
        MeasureTheory.Measure.map
          (fun c : MeasureTheory.FiniteMeasure ℝ => (c.mass : ℝ))
          (PrimeGap186.fragmentLaw κ)).restrict (Set.Ioo 0 κ) =
      MeasureTheory.volume.restrict (Set.Ioo 0 κ) := by
  let μ := Measure.map (fun c : FiniteMeasure ℝ => (c.mass : ℝ)) (PrimeGap186.fragmentLaw κ)
  let ν := Measure.map (fun p : ℝ × ℝ => p.1 * (κ + p.2))
    ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod μ)
  let A := ∫ z, (κ + z)⁻¹ ∂μ
  have hm : Measurable (fun c : FiniteMeasure ℝ => (c.mass : ℝ)) := by
    have h : Measurable (fun c : FiniteMeasure ℝ => (c : Measure ℝ) Set.univ) :=
      (Measure.measurable_coe MeasurableSet.univ).comp measurable_subtype_coe
    simpa only [← FiniteMeasure.ennreal_mass, ENNReal.coe_toReal] using h.ennreal_toReal
  let : IsProbabilityMeasure (PrimeGap186.fragmentLaw κ) :=
    PrimeGap186.fragmentLaw_isProbabilityMeasure κ
  let : IsProbabilityMeasure μ := inferInstance
  have hμ : ∀ᵐ z ∂μ, 0 ≤ z :=
    (ae_map_iff hm.aemeasurable measurableSet_Ici).2
      (ae_of_all _ fun c => c.mass.coe_nonneg)
  have heq : μ = ν := PrimeGap186.fragmentLaw_mass_perpetuity κ hκ
  have hmix := PrimeGap186.uniform_mixture_restrict_and_remainder κ hκ μ hμ
  have hrestrict :
      μ.restrict (Set.Ioo 0 κ) =
        ENNReal.ofReal A • volume.restrict (Set.Ioo 0 κ) := by
    rw [heq]
    exact hmix.2.2.1
  have hrem (s : ℝ) (hs : 0 < s) :
      0 ≤ A - s * (∫ z, Real.exp (-s * z) ∂μ) ∧
        A - s * (∫ z, Real.exp (-s * z) ∂μ) ≤ Real.exp (-κ * s) / κ := by
    rw [heq]
    exact hmix.2.2.2 s hs
  have hbound : Tendsto (fun s : ℝ => Real.exp (-κ * s) / κ) atTop (𝓝 0) := by
    have hn : Tendsto (fun s : ℝ => -κ * s) atTop atBot :=
      (tendsto_id : Tendsto (fun s : ℝ => s) atTop atTop).const_mul_atTop_of_neg
        (neg_lt_zero.mpr hκ)
    simpa using (Real.tendsto_exp_atBot.comp hn).div_const κ
  have hzero : Tendsto (fun s : ℝ => A - s * (∫ z, Real.exp (-s * z) ∂μ))
      atTop (𝓝 0) := by
    apply squeeze_zero'
    · filter_upwards [eventually_gt_atTop 0] with s hs using (hrem s hs).1
    · filter_upwards [eventually_gt_atTop 0] with s hs using (hrem s hs).2
    · exact hbound
  have hA_limit : Tendsto (fun s : ℝ => s * (∫ z, Real.exp (-s * z) ∂μ))
      atTop (𝓝 A) := by
    simpa only [sub_sub_cancel, sub_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => A) atTop (𝓝 A)).sub hzero
  have hLaplace (s : ℝ) (hs : 0 ≤ s) :
      (∫ z, Real.exp (-s * z) ∂μ) =
        Real.exp (∫ u in (0 : ℝ)..κ, (Real.exp (-s * u) - 1) / u) := by
    rw [integral_map_of_stronglyMeasurable hm (by fun_prop)]
    exact PrimeGap186.integral_exp_neg_mass_fragmentLaw κ s hκ hs
  have hscalar := (PrimeGap186.fragmentLaplace_scaled_tendsto κ hκ).congr'
    (show (fun s : ℝ => s * Real.exp
        (∫ u in (0 : ℝ)..κ, (Real.exp (-s * u) - 1) / u)) =ᶠ[atTop]
      (fun s : ℝ => s * (∫ z, Real.exp (-s * z) ∂μ)) from by
      filter_upwards [eventually_ge_atTop 0] with s hs
      rw [hLaplace s hs])
  have hA : A = Real.exp (-Real.eulerMascheroniConstant) / κ :=
    tendsto_nhds_unique hA_limit hscalar
  have hconstant :
      (Real.exp Real.eulerMascheroniConstant * κ) * A = 1 := by
    rw [hA]
    calc
      _ = Real.exp Real.eulerMascheroniConstant *
          (Real.exp (-Real.eulerMascheroniConstant) / κ * κ) := by ring
      _ = Real.exp Real.eulerMascheroniConstant * Real.exp (-Real.eulerMascheroniConstant) := by
        rw [div_mul_cancel₀ _ hκ.ne']
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  change (ENNReal.ofReal (Real.exp Real.eulerMascheroniConstant * κ) • μ).restrict
    (Set.Ioo 0 κ) = volume.restrict (Set.Ioo 0 κ)
  rw [Measure.restrict_smul, hrestrict, smul_smul,
    ← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le hκ.le),
    hconstant, ENNReal.ofReal_one, one_smul]

end

namespace PrimeGap186

theorem sum_Icc_divisorsAntidiagonal_fixed (m N p : ℕ) (hm : 0 < m)
    (hp : 0 < p) (f : ℕ → ℝ) :
    (∑ n ∈ Finset.Icc m N, ∑ d ∈ n.divisorsAntidiagonal,
      if d.1 = p then f d.2 else 0) =
      ∑ q ∈ Finset.Icc 1 N, if m ≤ p * q ∧ p * q ≤ N then f q else 0 := by
  classical
  simp_rw [← Finset.sum_filter]
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun a _ => a.2.2) ?_ ?_ ?_ (by intros; rfl)
  · rintro ⟨n, a, b⟩ hn
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc,
      Nat.mem_divisorsAntidiagonal] at hn ⊢
    rcases hn with ⟨⟨hmn, hnN⟩, ⟨hprod, _⟩, rfl⟩
    subst n
    exact ⟨⟨Nat.pos_of_mul_pos_left (hm.trans_le hmn),
      (Nat.le_mul_of_pos_left b hp).trans hnN⟩, hmn, hnN⟩
  · rintro ⟨n, a, b⟩ hn ⟨n', a', b'⟩ hn' h
    simp only [Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisorsAntidiagonal] at hn hn'
    rcases hn with ⟨_, ⟨hprod, _⟩, rfl⟩
    rcases hn' with ⟨_, ⟨hprod', _⟩, rfl⟩
    dsimp at h
    subst n
    subst n'
    cases h
    rfl
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_Icc] at hq
    refine ⟨⟨p * q, p, q⟩, ?_, rfl⟩
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc,
      Nat.mem_divisorsAntidiagonal]
    exact ⟨hq.2, ⟨True.intro, (mul_pos hp hq.1.1).ne'⟩, True.intro⟩

theorem sum_real_Icc_divisorsAntidiagonal_fixed (A B : ℝ) (p : ℕ)
    (hA : 0 < A) (hAB : A ≤ B) (hp : 0 < p) (f : ℕ → ℝ) :
    (∑ n ∈ Finset.Icc ⌈A⌉₊ ⌊B⌋₊, ∑ d ∈ n.divisorsAntidiagonal,
      if d.1 = p then f d.2 else 0) =
      ∑ q ∈ Finset.Icc ⌈A / (p : ℝ)⌉₊ ⌊B / (p : ℝ)⌋₊, f q := by
  classical
  rw [sum_Icc_divisorsAntidiagonal_fixed _ _ p (Nat.ceil_pos.mpr hA) hp,
    ← Finset.sum_filter]
  congr 1
  ext q
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp
  have hB : 0 ≤ B := le_trans hA.le hAB
  have hBp : 0 ≤ B / (p : ℝ) := div_nonneg hB hpR.le
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.ceil_le,
    Nat.le_floor_iff hB, Nat.le_floor_iff hBp, Nat.cast_mul]
  constructor
  · rintro ⟨⟨_, _⟩, hlo, hhi⟩
    exact ⟨(div_le_iff₀ hpR).mpr (by simpa [mul_comm] using hlo),
      (le_div_iff₀ hpR).mpr (by simpa [mul_comm] using hhi)⟩
  · rintro ⟨hlo, hhi⟩
    have hlo' : A ≤ (p : ℝ) * q := by
      simpa [mul_comm] using (div_le_iff₀ hpR).mp hlo
    have hhi' : (p : ℝ) * q ≤ B := by
      simpa [mul_comm] using (le_div_iff₀ hpR).mp hhi
    have hqpos : 0 < q := by
      exact_mod_cast (div_pos hA hpR).trans_le hlo
    refine ⟨⟨hqpos, ?_⟩, hlo', hhi'⟩
    have hqp : (q : ℝ) ≤ (p : ℝ) * q := by
      exact_mod_cast Nat.le_mul_of_pos_left q hp
    exact hqp.trans hhi'

open Real Finset Filter Asymptotics Topology
open ArithmeticFunction hiding log

theorem integral_semiprime_logarithmic_kernel_substitution (x : ℝ) (hx : 1 < x) :
    (∫ t in x ^ ((9519 : ℝ) / 50000)..x ^ ((40481 : ℝ) / 100000),
      (1 - Real.log t / Real.log x)⁻¹ / (t * Real.log t)) =
      ∫ u in ((9519 : ℝ) / 50000)..((40481 : ℝ) / 100000),
        (u * (1 - u))⁻¹ := by
  let α : ℝ := 9519 / 50000
  let β : ℝ := 40481 / 100000
  change (∫ t in x ^ α..x ^ β,
    (1 - Real.log t / Real.log x)⁻¹ / (t * Real.log t)) =
    ∫ u in α..β, (u * (1 - u))⁻¹
  have hα : 0 < α := by norm_num [α]
  have hαβ : α ≤ β := by norm_num [α, β]
  have hβ : β < 1 := by norm_num [β]
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hlogx : 0 < Real.log x := Real.log_pos hx
  have hAB : x ^ α ≤ x ^ β := Real.rpow_le_rpow_of_exponent_le hx.le hαβ
  let f : ℝ → ℝ := fun t => Real.log t / Real.log x
  let fp : ℝ → ℝ := fun t => t⁻¹ / Real.log x
  let g : ℝ → ℝ := fun u => (u * (1 - u))⁻¹
  have ht_one {t : ℝ} (ht : t ∈ Set.uIcc (x ^ α) (x ^ β)) : 1 < t := by
    rw [Set.uIcc_of_le hAB] at ht
    exact (Real.one_lt_rpow hx hα).trans_le ht.1
  have hft {t : ℝ} (ht : t ∈ Set.uIcc (x ^ α) (x ^ β)) : 0 < f t ∧ f t < 1 := by
    have ht1 := ht_one ht
    rw [Set.uIcc_of_le hAB] at ht
    exact ⟨Real.logb_pos hx ht1,
      ((Real.logb_le_iff_le_rpow hx (zero_lt_one.trans ht1)).2 ht.2).trans_lt hβ⟩
  have hf : ∀ t ∈ Set.uIcc (x ^ α) (x ^ β), HasDerivAt f (fp t) t := by
    intro t ht
    exact (Real.hasDerivAt_log (zero_lt_one.trans (ht_one ht)).ne').div_const _
  have hfp : ContinuousOn fp (Set.uIcc (x ^ α) (x ^ β)) :=
    (continuousOn_id.inv₀ (fun t ht => (zero_lt_one.trans (ht_one ht)).ne')).div_const _
  have hg : ContinuousOn g (f '' Set.uIcc (x ^ α) (x ^ β)) := by
    refine (continuousOn_id.mul (continuousOn_const.sub continuousOn_id)).inv₀ ?_
    rintro u ⟨t, ht, rfl⟩
    exact mul_ne_zero (hft ht).1.ne' (sub_pos.mpr (hft ht).2).ne'
  have hfa : f (x ^ α) = α := Real.logb_rpow hx0 hx.ne'
  have hfb : f (x ^ β) = β := Real.logb_rpow hx0 hx.ne'
  have hsub := intervalIntegral.integral_comp_mul_deriv'
    (a := x ^ α) (b := x ^ β) (f := f) (f' := fp) (g := g) hf hfp hg
  have hleft :
      (∫ t in x ^ α..x ^ β, (1 - Real.log t / Real.log x)⁻¹ / (t * Real.log t)) =
      ∫ t in x ^ α..x ^ β, (g ∘ f) t * fp t := by
    apply intervalIntegral.integral_congr
    intro t ht
    have ht0 : 0 < t := zero_lt_one.trans (ht_one ht)
    have hlogt : 0 < Real.log t := Real.log_pos (ht_one ht)
    have hu : 1 - Real.log t / Real.log x ≠ 0 := (sub_pos.mpr (hft ht).2).ne'
    dsimp only [Function.comp_def, f, fp, g]
    field_simp [ht0.ne', hlogt.ne', hlogx.ne', hu]
  exact hleft.trans (by simpa only [hfa, hfb, g] using hsub)

theorem prime_band_semiprime_kernel_error (α β : ℝ)
    (hα : 0 < α) (hαβ : α ≤ β) (hβ : β < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 < x → 2 ≤ x ^ α →
      |(∑ p ∈ (Nat.primesLE ⌊x ^ β⌋₊).filter
          (fun p : ℕ => x ^ α < (p : ℝ)),
          (1 - Real.log p / Real.log x)⁻¹ / (p : ℝ)) -
        ∫ t in x ^ α..x ^ β,
          (1 - Real.log t / Real.log x)⁻¹ / (t * Real.log t)| ≤ C / Real.log x := by
  obtain ⟨C, hC, herror⟩ := prime_second_error_bounded
  let K : ℝ := (1 - β)⁻¹
  have hK : 0 < K := inv_pos.mpr (sub_pos.mpr hβ)
  have hβpos : 0 < β := hα.trans_le hαβ
  have hlogβα : 0 ≤ Real.log (β / α) :=
    Real.log_nonneg ((one_le_div hα).mpr hαβ)
  refine ⟨2 * K * C / α + K ^ 2 * C * Real.log (β / α), by positivity,
    fun x hx hA => ?_⟩
  let A : ℝ := x ^ α
  let B : ℝ := x ^ β
  let f : ℝ → ℝ := fun t => (1 - Real.log t / Real.log x)⁻¹
  let fp : ℝ → ℝ := fun t =>
    (t⁻¹ / Real.log x) * ((1 - Real.log t / Real.log x)⁻¹) ^ 2
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hlogx : 0 < Real.log x := Real.log_pos hx
  have hAB : A ≤ B := Real.rpow_le_rpow_of_exponent_le hx.le hαβ
  have ht1 {t : ℝ} (ht : t ∈ Set.Icc A B) : 1 < t :=
    one_lt_two.trans_le (hA.trans ht.1)
  have htβ {t : ℝ} (ht : t ∈ Set.Icc A B) :
      Real.log t / Real.log x ≤ β :=
    (Real.logb_le_iff_le_rpow hx (zero_lt_one.trans (ht1 ht))).2 ht.2
  have hden {t : ℝ} (ht : t ∈ Set.Icc A B) :
      0 < 1 - Real.log t / Real.log x :=
    sub_pos.mpr ((htβ ht).trans_lt hβ)
  have hlogc : ContinuousOn Real.log (Set.Icc A B) :=
    continuousOn_id.log (fun _ ht => (zero_lt_one.trans (ht1 ht)).ne')
  have hf : ∀ t ∈ Set.Icc A B, HasDerivAt f (fp t) t := by
    intro t ht
    have hd := ((((Real.hasDerivAt_log (zero_lt_one.trans (ht1 ht)).ne').div_const
      (Real.log x)).const_sub 1).inv (hden ht).ne')
    convert! hd using 1
    simp [fp, div_eq_mul_inv, inv_pow]
  have hfc : ContinuousOn f (Set.Icc A B) :=
    (continuousOn_const.sub (hlogc.div_const _)).inv₀ (fun _ ht => (hden ht).ne')
  have hfp : ContinuousOn fp (Set.Icc A B) :=
    ((continuousOn_id.inv₀
      (fun _ ht => (zero_lt_one.trans (ht1 ht)).ne')).div_const _).mul (hfc.pow 2)
  have hfbound {t : ℝ} (ht : t ∈ Set.Icc A B) : |f t| ≤ K := by
    change |(1 - Real.log t / Real.log x)⁻¹| ≤ (1 - β)⁻¹
    rw [abs_of_pos (inv_pos.mpr (hden ht))]
    exact inv_anti₀ (sub_pos.mpr hβ) (sub_le_sub_left (htβ ht) 1)
  have he {t : ℝ} (ht : t ∈ Set.Icc A B) :
      |primeSecondError t| ≤ C / (α * Real.log x) := by
    have hAt : 2 ≤ t := hA.trans ht.1
    apply (herror t hAt).trans
    apply div_le_div_of_nonneg_left hC.le (mul_pos hα hlogx)
    have hl := Real.log_le_log (Real.rpow_pos_of_pos hx0 α) ht.1
    simpa only [A, Real.log_rpow hx0] using hl
  have hkernel : ContinuousOn (fun t : ℝ => t⁻¹ / Real.log t) (Set.Icc A B) :=
    (continuousOn_id.inv₀ (fun _ ht => (zero_lt_one.trans (ht1 ht)).ne')).div
      hlogc (fun _ ht => (Real.log_pos (ht1 ht)).ne')
  have hkerIntegral :
      (∫ t in A..B, t⁻¹ / Real.log t) = Real.log (β / α) := by
    rw [integral_inv_div_log (ht1 ⟨le_rfl, hAB⟩) (ht1 ⟨hAB, le_rfl⟩)]
    dsimp only [A, B]
    rw [Real.log_rpow hx0, Real.log_rpow hx0,
      Real.log_mul hβpos.ne' hlogx.ne', Real.log_mul hα.ne' hlogx.ne',
      Real.log_div hβpos.ne' hα.ne']
    ring
  have hint :
      |∫ t in A..B, fp t * primeSecondError t| ≤
        (K ^ 2 * C / Real.log x) * Real.log (β / α) := by
    calc
      _ ≤ ∫ t in A..B, (K ^ 2 * C / Real.log x) * (t⁻¹ / Real.log t) := by
        rw [← Real.norm_eq_abs]
        apply intervalIntegral.norm_integral_le_of_norm_le hAB
          (Filter.Eventually.of_forall ?_)
          ((hkernel.intervalIntegrable_of_Icc hAB).const_mul _)
        intro t ht
        have hti : t ∈ Set.Icc A B := ⟨ht.1.le, ht.2⟩
        have ht0 : 0 < t := zero_lt_one.trans (ht1 hti)
        have hlogt : 0 < Real.log t := Real.log_pos (ht1 hti)
        have hft : 0 ≤ f t := (inv_pos.mpr (hden hti)).le
        have hftK : f t ≤ K := (le_abs_self _).trans (hfbound hti)
        have hfp0 : 0 ≤ fp t := by dsimp only [fp]; positivity
        have hfpbound : fp t ≤ (t⁻¹ / Real.log x) * K ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hft hftK 2) (by positivity)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hfp0]
        calc
          _ ≤ ((t⁻¹ / Real.log x) * K ^ 2) * (C / Real.log t) :=
            mul_le_mul hfpbound (herror t (hA.trans hti.1)) (abs_nonneg _)
              (by positivity)
          _ = _ := by ring
      _ = _ := by rw [intervalIntegral.integral_const_mul, hkerIntegral]
  have hid := prime_band_abel_identity A B hA hAB f fp hf hfp
  change |(∑ p ∈ (Nat.primesLE ⌊B⌋₊).filter (fun p : ℕ => A < (p : ℝ)),
    f p / (p : ℝ)) - ∫ t in A..B, f t / (t * Real.log t)| ≤ _
  rw [hid]
  calc
    _ ≤ |f B * primeSecondError B| + |f A * primeSecondError A| +
        |∫ t in A..B, fp t * primeSecondError t| :=
      (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ K * (C / (α * Real.log x)) + K * (C / (α * Real.log x)) +
        (K ^ 2 * C / Real.log x) * Real.log (β / α) := by
      rw [abs_mul, abs_mul]
      exact add_le_add
        (add_le_add
          (mul_le_mul (hfbound ⟨hAB, le_rfl⟩) (he ⟨hAB, le_rfl⟩)
            (abs_nonneg _) hK.le)
          (mul_le_mul (hfbound ⟨le_rfl, hAB⟩) (he ⟨le_rfl, hAB⟩)
            (abs_nonneg _) hK.le)) hint
    _ = _ := by ring

theorem semiprime_named_band_endpoint_error (x : ℝ) (hx : 1 < x) :
    |(∑ p ∈ (Nat.primesBelow (Nat.ceil (x ^ ((40481 : ℝ) / 100000)))).filter
          (fun p : ℕ => x ^ ((9519 : ℝ) / 50000) ≤ (p : ℝ)),
          ((p : ℝ) * (1 - Real.logb x (p : ℝ)))⁻¹) -
        ∑ p ∈ (Nat.primesLE (Nat.floor (x ^ ((40481 : ℝ) / 100000)))).filter
          (fun p : ℕ => x ^ ((9519 : ℝ) / 50000) < (p : ℝ)),
          ((p : ℝ) * (1 - Real.logb x (p : ℝ)))⁻¹| ≤
      2 / ((1 - (40481 : ℝ) / 100000) * x ^ ((9519 : ℝ) / 50000)) := by
  classical
  let α : ℝ := 9519 / 50000
  let β : ℝ := 40481 / 100000
  let A : ℝ := x ^ α
  let B : ℝ := x ^ β
  let S := (Nat.primesBelow (Nat.ceil B)).filter (fun p : ℕ => A ≤ (p : ℝ))
  let T := (Nat.primesLE (Nat.floor B)).filter (fun p : ℕ => A < (p : ℝ))
  let g : ℕ → ℝ := fun p => ((p : ℝ) * (1 - Real.logb x (p : ℝ)))⁻¹
  change |(∑ p ∈ S, g p) - ∑ p ∈ T, g p| ≤ 2 / ((1 - β) * A)
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hβ : β < 1 := by norm_num [β]
  have hβgap : 0 < 1 - β := sub_pos.mpr hβ
  have hApos : 0 < A := Real.rpow_pos_of_pos hx0 α
  have hBpos : 0 < B := Real.rpow_pos_of_pos hx0 β
  have hS (p : ℕ) : p ∈ S ↔ (p : ℝ) < B ∧ p.Prime ∧ A ≤ (p : ℝ) := by
    simp only [S, mem_filter, Nat.mem_primesBelow, Nat.lt_ceil, and_assoc]
  have hT (p : ℕ) : p ∈ T ↔ (p : ℝ) ≤ B ∧ p.Prime ∧ A < (p : ℝ) := by
    simp only [T, mem_filter, Nat.mem_primesLE, Nat.le_floor_iff hBpos.le, and_assoc]
  have hleft (p : ℕ) (hp : p ∈ S \ T) : (p : ℝ) = A := by
    rcases mem_sdiff.mp hp with ⟨hpS, hpT⟩
    obtain ⟨hpB, hpprime, hpA⟩ := (hS p).mp hpS
    have hnot : ¬A < (p : ℝ) := by
      intro hlt
      exact hpT ((hT p).mpr ⟨hpB.le, hpprime, hlt⟩)
    exact le_antisymm (le_of_not_gt hnot) hpA
  have hright (p : ℕ) (hp : p ∈ T \ S) : (p : ℝ) = B := by
    rcases mem_sdiff.mp hp with ⟨hpT, hpS⟩
    obtain ⟨hpB, hpprime, hpA⟩ := (hT p).mp hpT
    have hnot : ¬(p : ℝ) < B := by
      intro hlt
      exact hpS ((hS p).mpr ⟨hlt, hpprime, hpA.le⟩)
    exact le_antisymm hpB (le_of_not_gt hnot)
  have hleftCard : (S \ T).card ≤ 1 := by
    apply card_le_one.mpr
    intro p hp q hq
    exact_mod_cast (hleft p hp).trans (hleft q hq).symm
  have hrightCard : (T \ S).card ≤ 1 := by
    apply card_le_one.mpr
    intro p hp q hq
    exact_mod_cast (hright p hp).trans (hright q hq).symm
  have hpoint (p : ℕ) (hpA : A ≤ (p : ℝ)) (hpB : (p : ℝ) ≤ B) :
      0 ≤ g p ∧ g p ≤ (1 - β)⁻¹ / A := by
    have hp0 : 0 < (p : ℝ) := hApos.trans_le hpA
    have halpha : Real.logb x (p : ℝ) ≤ β :=
      (Real.logb_le_iff_le_rpow hx hp0).2 hpB
    have hden : 0 < 1 - Real.logb x (p : ℝ) := sub_pos.mpr (halpha.trans_lt hβ)
    refine ⟨(inv_pos.mpr (mul_pos hp0 hden)).le, ?_⟩
    calc
      g p ≤ ((1 - β) * A)⁻¹ := by
        apply inv_anti₀ (mul_pos hβgap hApos)
        rw [mul_comm (1 - β) A]
        exact mul_le_mul hpA (sub_le_sub_left halpha 1) hβgap.le hp0.le
      _ = (1 - β)⁻¹ / A := by rw [mul_inv, div_eq_mul_inv]
  have hsum (s : Finset ℕ) (hc : s.card ≤ 1)
      (hs : ∀ p ∈ s, A ≤ (p : ℝ) ∧ (p : ℝ) ≤ B) :
      0 ≤ ∑ p ∈ s, g p ∧ (∑ p ∈ s, g p) ≤ (1 - β)⁻¹ / A := by
    refine ⟨sum_nonneg (fun p hp => (hpoint p (hs p hp).1 (hs p hp).2).1), ?_⟩
    have hcap : 0 ≤ (1 - β)⁻¹ / A := by positivity
    exact (Finset.sum_le_card_nsmul s g _
      (fun p hp => (hpoint p (hs p hp).1 (hs p hp).2).2)).trans
        (by simpa only [one_nsmul] using nsmul_le_nsmul_left hcap hc)
  have hleftSum := hsum (S \ T) hleftCard (fun p hp => by
    have h := (hS p).mp (mem_sdiff.mp hp).1
    exact ⟨h.2.2, h.1.le⟩)
  have hrightSum := hsum (T \ S) hrightCard (fun p hp => by
    have h := (hT p).mp (mem_sdiff.mp hp).1
    exact ⟨h.2.2.le, h.1⟩)
  rw [← sum_sdiff_sub_sum_sdiff]
  calc
    |(∑ p ∈ S \ T, g p) - ∑ p ∈ T \ S, g p| ≤
        |∑ p ∈ S \ T, g p| + |∑ p ∈ T \ S, g p| := abs_sub _ _
    _ = (∑ p ∈ S \ T, g p) + ∑ p ∈ T \ S, g p := by
      rw [abs_of_nonneg hleftSum.1, abs_of_nonneg hrightSum.1]
    _ ≤ (1 - β)⁻¹ / A + (1 - β)⁻¹ / A := add_le_add hleftSum.2 hrightSum.2
    _ = 2 / ((1 - β) * A) := by simp only [div_eq_mul_inv, mul_inv]; ring

theorem semiprime_weighted_prime_kernel_tendsto :
    Tendsto
      (fun x : ℝ =>
        ∑ p ∈ (Nat.primesBelow (Nat.ceil (x ^ ((40481 : ℝ) / 100000)))).filter
          (fun p : ℕ => x ^ ((9519 : ℝ) / 50000) ≤ (p : ℝ)),
          ((p : ℝ) * (1 - Real.logb x (p : ℝ)))⁻¹)
      atTop (nhds (∫ t in ((9519 : ℝ) / 50000)..((40481 : ℝ) / 100000),
        (t * (1 - t))⁻¹)) := by
  let I : ℝ := ∫ t in ((9519 : ℝ) / 50000)..((40481 : ℝ) / 100000),
    (t * (1 - t))⁻¹
  let S : ℝ → ℝ := fun x =>
    ∑ p ∈ (Nat.primesBelow (Nat.ceil (x ^ ((40481 : ℝ) / 100000)))).filter
      (fun p : ℕ => x ^ ((9519 : ℝ) / 50000) ≤ (p : ℝ)),
      ((p : ℝ) * (1 - Real.logb x (p : ℝ)))⁻¹
  let O : ℝ → ℝ := fun x =>
    ∑ p ∈ (Nat.primesLE (Nat.floor (x ^ ((40481 : ℝ) / 100000)))).filter
      (fun p : ℕ => x ^ ((9519 : ℝ) / 50000) < (p : ℝ)),
      ((p : ℝ) * (1 - Real.logb x (p : ℝ)))⁻¹
  obtain ⟨C, _, hbound⟩ := prime_band_semiprime_kernel_error
    ((9519 : ℝ) / 50000) ((40481 : ℝ) / 100000)
    (by norm_num) (by norm_num) (by norm_num)
  have hA := tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 9519 / 50000)
  have herror : Tendsto (fun x : ℝ => O x - I) atTop (nhds 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    apply squeeze_zero' (g := fun x : ℝ => C / Real.log x)
      (Eventually.of_forall (fun _ => abs_nonneg _))
    · filter_upwards [eventually_gt_atTop (1 : ℝ), hA.eventually_ge_atTop 2] with x hx hAx
      have h := hbound x hx hAx
      rw [integral_semiprime_logarithmic_kernel_substitution x hx] at h
      simpa only [O, I, Real.logb, mul_inv, div_eq_mul_inv, mul_comm] using h
    · exact tendsto_log_atTop.const_div_atTop C
  have hendpoint : Tendsto (fun x : ℝ => S x - O x) atTop (nhds 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall (fun _ => abs_nonneg _))
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      exact semiprime_named_band_endpoint_error x hx
    · simpa only [div_div] using
        hA.const_div_atTop (2 / (1 - (40481 : ℝ) / 100000))
  simpa only [S, sub_add_cancel, zero_add] using
    hendpoint.add (tendsto_sub_nhds_zero_iff.1 herror)

end PrimeGap186

section
open Set

theorem PrimeGap186.ae_restrict_Ioc_fragmentLaw (ζ : ℝ) :
    ∀ᵐ c ∂PrimeGap186.fragmentLaw ζ,
      c.restrict (Set.Ioc (0 : ℝ) ζ) = c := by
  have hm : Measurable (fun c : FiniteMeasure ℝ =>
      (c : Measure ℝ) (Set.Ioc (0 : ℝ) ζ)ᶜ) :=
    (Measure.measurable_coe measurableSet_Ioc.compl).comp measurable_subtype_coe
  have hz : (∫⁻ c, (c : Measure ℝ) (Set.Ioc (0 : ℝ) ζ)ᶜ
      ∂PrimeGap186.fragmentLaw ζ) = 0 := by
    have h := PrimeGap186.lintegral_fragmentLaw ζ
      ((Set.Ioc (0 : ℝ) ζ)ᶜ.indicator (fun _ => 1))
      (measurable_const.indicator measurableSet_Ioc.compl)
    simpa only [lintegral_indicator_fun_one measurableSet_Ioc.compl,
      Measure.restrict_apply measurableSet_Ioc.compl, Set.compl_inter_self,
      measure_empty] using h
  filter_upwards [(lintegral_eq_zero_iff hm).1 hz] with c hc
  apply FiniteMeasure.toMeasure_injective
  exact Measure.restrict_eq_self_of_ae_mem (ae_iff.2 hc)

end

namespace PrimeGap186

open Set
open Classical in
theorem fragment_divisor_configuration_mass (W : ℕ) (x κ : ℝ) (hx : 1 < x)
    (hκ : 0 < κ) (s : ℕ)
    (hs : s ∈ (∏ p ∈ fragmentPrimes W x κ, p).divisors) :
    (((primeLogConfiguration x s).restrict (Set.Ioc (0 : ℝ) κ)).mass : ℝ) =
      Real.log s / Real.log x := by
  have hd := (mem_fragment_divisors_iff W x κ
    (Real.one_le_rpow hx.le hκ.le) s).mp hs
  rw [seed_configuration_identity x s κ hx]
  have hfilter : s.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ x ^ κ) =
      s.primeFactors := by
    apply Finset.filter_eq_self.mpr
    intro p hp
    calc
      (p : ℝ) ≤ ((s.primeFactors.sup id : ℕ) : ℝ) := by
        exact_mod_cast Finset.le_sup (f := id) hp
      _ ≤ ((max 1 (s.primeFactors.sup id) : ℕ) : ℝ) :=
        Nat.cast_le.mpr (le_max_right _ _)
      _ ≤ x ^ κ := hd.2.2
  rw [hfilter, ← Finset.sum_div]
  congr 1
  rw [← Real.log_prod (fun p hp => by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero), ← Nat.cast_prod,
    Nat.prod_primeFactors_of_squarefree hd.1]

end PrimeGap186

section
open Set

end

namespace PrimeGap186

theorem lintegral_exp_neg_fragmentLaw_restrict_cap
    (κ c : ℝ) (hc : 0 < c) (hcκ : c ≤ κ)
    (h : ℝ → ℝ≥0∞) (hh : Measurable h) :
    (∫⁻ μ, EReal.exp (-((∫⁻ u, h u ∂(μ : Measure ℝ)) : EReal))
      ∂((fragmentLaw κ).restrict
        {μ : FiniteMeasure ℝ | (μ : Measure ℝ) (Set.Ioi c) = 0})) =
      ENNReal.ofReal (c / κ) *
        ∫⁻ μ, EReal.exp (-((∫⁻ u, h u ∂(μ : Measure ℝ)) : EReal))
          ∂fragmentLaw c := by
  classical
  have hκ : 0 < κ := hc.trans_le hcκ
  let C : Set (FiniteMeasure ℝ) :=
    {μ : FiniteMeasure ℝ | (μ : Measure ℝ) (Set.Ioi c) = 0}
  let F : FiniteMeasure ℝ → ℝ≥0∞ := fun μ =>
    EReal.exp (-((∫⁻ u, h u ∂(μ : Measure ℝ)) : EReal))
  let H : ℝ → ℝ≥0∞ := fun u =>
    h u + (Set.Ioi c).indicator (fun _ => ∞) u
  let J : ℝ → (ℝ → ℝ≥0∞) → ℝ≥0∞ := fun z f =>
    ∫⁻ u, 1 - EReal.exp (-((ENNReal.ofReal u * f u : ℝ≥0∞) : EReal))
      ∂((volume.restrict (Set.Ioc (0 : ℝ) z)).withDensity
        (fun u : ℝ => ENNReal.ofReal (1 / u)))
  have hC : MeasurableSet C :=
    measurableSet_eq_fun
      ((Measure.measurable_coe measurableSet_Ioi).comp measurable_subtype_coe)
      measurable_const
  have hH : Measurable H :=
    hh.add (measurable_const.indicator measurableSet_Ioi)
  have hkill (μ : FiniteMeasure ℝ) :
      EReal.exp (-((∫⁻ u, H u ∂(μ : Measure ℝ)) : EReal)) = C.indicator F μ := by
    dsimp only [H]
    rw [lintegral_add_left hh, lintegral_indicator_const measurableSet_Ioi]
    by_cases hμ : (μ : Measure ℝ) (Set.Ioi c) = 0
    · simp [hμ, C, F]
    · simp [ENNReal.top_mul hμ, hμ, C]
  have hreciprocal :
      (∫⁻ u in Set.Ioc c κ, ENNReal.ofReal (1 / u)) =
        ENNReal.ofReal (Real.log (κ / c)) := by
    have hi : IntervalIntegrable (fun u : ℝ => 1 / u) volume c κ := by
      simpa only [one_div] using
        (intervalIntegrable_inv_iff.mpr (Or.inr (Set.notMem_uIcc_of_lt hc hκ)))
    have hn : 0 ≤ᵐ[volume.restrict (Set.Ioc c κ)] fun u : ℝ => 1 / u := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      exact (one_div_pos.mpr (hc.trans hu.1)).le
    rw [← ofReal_integral_eq_lintegral_ofReal hi.1 hn,
      ← intervalIntegral.integral_of_le hcκ,
      gap186IntegralOneDivOfPos hc hκ]
  have hw : Measurable (fun u : ℝ => ENNReal.ofReal (1 / u)) := by fun_prop
  have hsplit : J κ H = J c h + ENNReal.ofReal (Real.log (κ / c)) := by
    dsimp only [J]
    rw [lintegral_withDensity_eq_lintegral_mul_non_measurable _ hw
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) _,
      lintegral_withDensity_eq_lintegral_mul_non_measurable _ hw
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) _,
      ← Set.Ioc_union_Ioc_eq_Ioc hc.le hcκ,
      Measure.restrict_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc,
      lintegral_add_measure]
    congr 1
    · apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have hnot : u ∉ Set.Ioi c := not_lt.mpr hu.2
      simp [H, hnot]
    · calc
        _ = ∫⁻ u in Set.Ioc c κ, ENNReal.ofReal (1 / u) := by
          apply lintegral_congr_ae
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
          have hHu : ENNReal.ofReal u * H u = ∞ := by
            rw [show H u = ∞ by simp [H, hu.1]]
            exact ENNReal.mul_top (ne_of_gt (ENNReal.ofReal_pos.mpr (hc.trans hu.1)))
          change ENNReal.ofReal (1 / u) *
            (1 - EReal.exp (-((ENNReal.ofReal u * H u : ℝ≥0∞) : EReal))) = _
          rw [hHu]
          simp
        _ = _ := hreciprocal
  have hlog : 0 ≤ Real.log (κ / c) :=
    Real.log_nonneg ((le_div_iff₀ hc).mpr (by simpa using hcκ))
  have hfactor :
      EReal.exp (-((ENNReal.ofReal (Real.log (κ / c))) : EReal)) =
        ENNReal.ofReal (c / κ) := by
    rw [← EReal.coe_ennreal_toReal ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hlog, ← EReal.coe_neg, EReal.exp_coe,
      Real.exp_neg, Real.exp_log (div_pos hκ hc), inv_div]
  change (∫⁻ μ, F μ ∂(fragmentLaw κ).restrict C) =
    ENNReal.ofReal (c / κ) * ∫⁻ μ, F μ ∂fragmentLaw c
  calc
    _ = ∫⁻ μ, EReal.exp (-((∫⁻ u, H u ∂(μ : Measure ℝ)) : EReal))
        ∂fragmentLaw κ := by
      rw [← lintegral_indicator hC]
      exact lintegral_congr fun μ => (hkill μ).symm
    _ = EReal.exp (-(J κ H : EReal)) := lintegral_exp_neg_fragmentLaw κ H hH
    _ = EReal.exp (-(J c h : EReal)) * ENNReal.ofReal (c / κ) := by
      rw [hsplit, EReal.coe_ennreal_add,
        EReal.neg_add (.inl (EReal.coe_ennreal_ne_bot _))
          (.inr (EReal.coe_ennreal_ne_bot _)),
        sub_eq_add_neg, EReal.exp_add, hfactor]
    _ = ENNReal.ofReal (c / κ) * ∫⁻ μ, F μ ∂fragmentLaw c := by
      rw [mul_comm]
      congr 1
      exact (lintegral_exp_neg_fragmentLaw c h hh).symm

theorem map_mass_fragmentLaw_restrict_cap
    (κ c : ℝ) (hc : 0 < c) (hcκ : c ≤ κ) :
    Measure.map (fun μ : FiniteMeasure ℝ => (μ.mass : ℝ))
        (((ENNReal.ofReal (Real.exp Real.eulerMascheroniConstant * κ)) •
          fragmentLaw κ).restrict
            {μ : FiniteMeasure ℝ | (μ : Measure ℝ) (Set.Ioi c) = 0}) =
      (ENNReal.ofReal (Real.exp Real.eulerMascheroniConstant * c)) •
        Measure.map (fun μ : FiniteMeasure ℝ => (μ.mass : ℝ)) (fragmentLaw c) := by
  have hκ : 0 < κ := hc.trans_le hcκ
  let P : Measure (FiniteMeasure ℝ) :=
    (fragmentLaw κ).restrict
      {μ : FiniteMeasure ℝ | (μ : Measure ℝ) (Set.Ioi c) = 0}
  let a : ℝ≥0∞ := ENNReal.ofReal (c / κ)
  have ha0 : a ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr (div_pos hc hκ))
  have hatop : a ≠ ∞ := ENNReal.ofReal_ne_top
  let : IsProbabilityMeasure (fragmentLaw c) := fragmentLaw_isProbabilityMeasure c
  have hPmass : P Set.univ = a := by
    simpa [P, a] using
      lintegral_exp_neg_fragmentLaw_restrict_cap κ c hc hcκ
        (fun _ => 0) measurable_const
  let N : Measure (FiniteMeasure ℝ) := a⁻¹ • P
  let : IsProbabilityMeasure N := ⟨by
    change (a⁻¹ • P) Set.univ = 1
    rw [smul_apply, smul_eq_mul, hPmass,
      ENNReal.inv_mul_cancel ha0 hatop]⟩
  have hm : Measurable (fun μ : FiniteMeasure ℝ => (μ.mass : ℝ)) := by
    have h : Measurable (fun μ : FiniteMeasure ℝ => (μ : Measure ℝ) Set.univ) :=
      (Measure.measurable_coe MeasurableSet.univ).comp measurable_subtype_coe
    simpa only [← FiniteMeasure.ennreal_mass, ENNReal.coe_toReal] using h.ennreal_toReal
  let μ : Measure ℝ := Measure.map (fun ξ : FiniteMeasure ℝ => (ξ.mass : ℝ)) N
  let ν : Measure ℝ :=
    Measure.map (fun ξ : FiniteMeasure ℝ => (ξ.mass : ℝ)) (fragmentLaw c)
  let : IsProbabilityMeasure μ := inferInstance
  let : IsProbabilityMeasure ν := inferInstance
  have hμ : ∀ᵐ x ∂μ, 0 ≤ x :=
    (ae_map_iff hm.aemeasurable measurableSet_Ici).2
      (ae_of_all _ fun ξ => ξ.mass.coe_nonneg)
  have hν : ∀ᵐ x ∂ν, 0 ≤ x :=
    (ae_map_iff hm.aemeasurable measurableSet_Ici).2
      (ae_of_all _ fun ξ => ξ.mass.coe_nonneg)
  have heq : μ = ν := by
    apply nonnegative_laplace_measure_ext μ ν hμ hν
    intro s hs
    have hE (ξ : FiniteMeasure ℝ) :
        EReal.exp (-((∫⁻ u, ENNReal.ofReal s ∂(ξ : Measure ℝ)) : EReal)) =
          ENNReal.ofReal (Real.exp (-s * (ξ.mass : ℝ))) := by
      rw [lintegral_const, ← FiniteMeasure.ennreal_mass,
        ← ENNReal.ofReal_coe_nnreal (p := ξ.mass), ← ENNReal.ofReal_mul hs,
        ← EReal.coe_ennreal_toReal ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (mul_nonneg hs ξ.mass.coe_nonneg),
        ← EReal.coe_neg, EReal.exp_coe, neg_mul]
    have hL :
        (∫⁻ ξ, ENNReal.ofReal (Real.exp (-s * (ξ.mass : ℝ))) ∂P) =
          a * ∫⁻ ξ, ENNReal.ofReal (Real.exp (-s * (ξ.mass : ℝ))) ∂fragmentLaw c := by
      simpa only [hE] using lintegral_exp_neg_fragmentLaw_restrict_cap κ c hc hcκ
        (fun _ => ENNReal.ofReal s) measurable_const
    have hf : Measurable (fun ξ : FiniteMeasure ℝ => Real.exp (-s * (ξ.mass : ℝ))) :=
      (hm.const_mul (-s)).exp
    change (∫ x, Real.exp (-s * x) ∂Measure.map
        (fun ξ : FiniteMeasure ℝ => (ξ.mass : ℝ)) N) =
      ∫ x, Real.exp (-s * x) ∂Measure.map
        (fun ξ : FiniteMeasure ℝ => (ξ.mass : ℝ)) (fragmentLaw c)
    rw [integral_map_of_stronglyMeasurable hm (by fun_prop),
      integral_map_of_stronglyMeasurable hm (by fun_prop),
      integral_eq_lintegral_of_nonneg_ae
        (ae_of_all _ fun _ => (Real.exp_pos _).le) hf.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae
        (ae_of_all _ fun _ => (Real.exp_pos _).le) hf.aestronglyMeasurable]
    congr 1
    dsimp only [N]
    rw [lintegral_smul_measure, smul_eq_mul, hL,
      ENNReal.inv_mul_cancel_left ha0 hatop]
  have hscaled :
      Measure.map (fun ξ : FiniteMeasure ℝ => (ξ.mass : ℝ)) P =
        a • Measure.map (fun ξ : FiniteMeasure ℝ => (ξ.mass : ℝ)) (fragmentLaw c) := by
    have h := congrArg (fun η : Measure ℝ => a • η) heq
    change a • Measure.map (fun ξ : FiniteMeasure ℝ => (ξ.mass : ℝ)) (a⁻¹ • P) =
      a • Measure.map (fun ξ : FiniteMeasure ℝ => (ξ.mass : ℝ)) (fragmentLaw c) at h
    simpa only [Measure.map_smul _ hm.aemeasurable, smul_smul,
      ENNReal.mul_inv_cancel ha0 hatop, one_smul] using h
  have hcoefficient :
      ENNReal.ofReal (Real.exp Real.eulerMascheroniConstant * κ) * a =
        ENNReal.ofReal (Real.exp Real.eulerMascheroniConstant * c) := by
    dsimp only [a]
    rw [← ENNReal.ofReal_mul
      (mul_nonneg (Real.exp_pos Real.eulerMascheroniConstant).le hκ.le)]
    congr 1
    field_simp [hκ.ne']
  rw [Measure.restrict_smul, Measure.map_smul _ hm.aemeasurable]
  change ENNReal.ofReal (Real.exp Real.eulerMascheroniConstant * κ) •
      Measure.map (fun ξ : FiniteMeasure ℝ => (ξ.mass : ℝ)) P = _
  rw [hscaled, smul_smul, hcoefficient]

section
open Real Finset Topology

theorem exists_real_reciprocal_prefix :
    ∃ D M : ℝ, 0 < D ∧
      ∀ y : ℝ, 2 ≤ y →
        |(∑ p ∈ Nat.primesLE (Nat.floor y), (p : ℝ)⁻¹) - Real.log (Real.log y) - M| ≤
          D / Real.log y := by
  obtain ⟨D, hD, hbound⟩ := prime_second_error_bounded
  exact ⟨D, primeMertensConstant, hD, hbound⟩

end

theorem exists_primeFactors_power_bound {a ε : ℝ}
    (ha : 1 ≤ a) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, n ≠ 0 →
      a ^ n.primeFactors.card ≤ C * (n : ℝ) ^ ε := by
  classical
  obtain ⟨B, hB⟩ := exists_nat_gt (a ^ ε⁻¹)
  have ha0 : 0 ≤ a := le_trans zero_le_one ha
  have hlarge : ∀ p : ℕ, B ≤ p → a ≤ (p : ℝ) ^ ε := by
    intro p hp
    apply (Real.rpow_inv_le_iff_of_pos ha0 (Nat.cast_nonneg p) hε).mp
    exact hB.le.trans (by exact_mod_cast hp)
  refine ⟨a ^ B, pow_pos (lt_of_lt_of_le zero_lt_one ha) _, ?_⟩
  intro n hn
  let small := n.primeFactors.filter (fun p => p < B)
  let large := n.primeFactors.filter (fun p => ¬p < B)
  have hsmall : small.card ≤ B := by
    calc
      small.card ≤ (Finset.range B).card := by
        apply Finset.card_le_card
        intro p hp
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
      _ = B := Finset.card_range B
  have hcard : small.card + large.card = n.primeFactors.card :=
    Finset.card_filter_add_card_filter_not (s := n.primeFactors) (fun p => p < B)
  have hlargeBound : a ^ large.card ≤ (∏ p ∈ large, (p : ℝ)) ^ ε := by
    rw [← Real.finsetProd_rpow large (fun p : ℕ => (p : ℝ))
      (fun p _ => Nat.cast_nonneg p) ε, ← Finset.prod_const]
    apply Finset.prod_le_prod₀ (fun _ _ => ha0)
    intro p hp
    exact hlarge p (Nat.le_of_not_gt (Finset.mem_filter.mp hp).2)
  have hproduct : (∏ p ∈ large, (p : ℝ)) ≤ (n : ℝ) := by
    rw [← Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hn)
      ((Finset.prod_dvd_prod_of_subset large n.primeFactors (fun p : ℕ => p)
        (Finset.filter_subset _ _)).trans (Nat.prod_primeFactors_dvd n))
  calc
    a ^ n.primeFactors.card = a ^ small.card * a ^ large.card := by
      rw [← hcard, pow_add]
    _ ≤ a ^ B * (n : ℝ) ^ ε := by
      apply mul_le_mul (pow_le_pow_right₀ ha hsmall)
        (hlargeBound.trans (Real.rpow_le_rpow
          (Finset.prod_nonneg (fun p _ => Nat.cast_nonneg p)) hproduct hε.le))
      · exact pow_nonneg ha0 _
      · exact pow_nonneg ha0 _

section
open Real Finset

theorem abs_sum_div_le_of_card_le_one (s : Finset ℕ) (A K : ℝ)
    (f : ℕ → ℝ) (hA : 0 < A) (hK : 0 ≤ K) (hc : s.card ≤ 1)
    (hf : ∀ p ∈ s, A ≤ (p : ℝ) ∧ |f p| ≤ K) :
    |∑ p ∈ s, f p / (p : ℝ)| ≤ K / A := by
  have hpoint (p : ℕ) (hp : p ∈ s) : |f p / (p : ℝ)| ≤ K / A := by
    obtain ⟨hpA, hfp⟩ := hf p hp
    rw [abs_div, abs_of_pos (hA.trans_le hpA)]
    exact div_le_div₀ hK hfp hA hpA
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_card_nsmul s (fun p => |f p / (p : ℝ)|) _ hpoint).trans
      (by simpa only [one_nsmul] using nsmul_le_nsmul_left (div_nonneg hK hA.le) hc))

theorem prime_band_closed_lower_endpoint_error (A B K : ℝ) (f : ℕ → ℝ)
    (hA : 0 < A) (hAB : A ≤ B) (hK : 0 ≤ K)
    (hf : ∀ p : ℕ, p.Prime → A ≤ (p : ℝ) → (p : ℝ) ≤ B → |f p| ≤ K) :
    |(∑ p ∈ (Nat.primesLE (Nat.floor B)).filter (fun p : ℕ => A ≤ (p : ℝ)),
        f p / (p : ℝ)) -
      ∑ p ∈ (Nat.primesLE (Nat.floor B)).filter (fun p : ℕ => A < (p : ℝ)),
        f p / (p : ℝ)| ≤ K / A := by
  classical
  let S := (Nat.primesLE (Nat.floor B)).filter (fun p : ℕ => A ≤ (p : ℝ))
  let T := (Nat.primesLE (Nat.floor B)).filter (fun p : ℕ => A < (p : ℝ))
  have hS (p : ℕ) : p ∈ S ↔ (p : ℝ) ≤ B ∧ p.Prime ∧ A ≤ (p : ℝ) := by
    simp only [S, mem_filter, Nat.mem_primesLE, Nat.le_floor_iff (hA.le.trans hAB),
      and_assoc]
  have hT (p : ℕ) : p ∈ T ↔ (p : ℝ) ≤ B ∧ p.Prime ∧ A < (p : ℝ) := by
    simp only [T, mem_filter, Nat.mem_primesLE, Nat.le_floor_iff (hA.le.trans hAB),
      and_assoc]
  have hsub : T ⊆ S := Finset.monotone_filter_right _ (fun _ _ h => h.le)
  have heq (p : ℕ) (hp : p ∈ S \ T) : (p : ℝ) = A := by
    obtain ⟨hpS, hpT⟩ := mem_sdiff.mp hp
    obtain ⟨hpB, hp, hpA⟩ := (hS p).mp hpS
    exact le_antisymm (le_of_not_gt fun h => hpT ((hT p).mpr ⟨hpB, hp, h⟩)) hpA
  have hc : (S \ T).card ≤ 1 := by
    apply card_le_one.mpr
    intro p hp q hq
    exact_mod_cast (heq p hp).trans (heq q hq).symm
  change |(∑ p ∈ S, f p / (p : ℝ)) - ∑ p ∈ T, f p / (p : ℝ)| ≤ K / A
  rw [← sum_sdiff_eq_sub hsub]
  apply abs_sum_div_le_of_card_le_one _ A K f hA hK hc
  intro p hp
  obtain ⟨hpB, hprime, hpA⟩ := (hS p).mp (mem_sdiff.mp hp).1
  exact ⟨hpA, hf p hprime hpA hpB⟩

theorem prime_band_half_open_endpoint_error (A B K : ℝ) (f : ℕ → ℝ)
    (hA : 0 < A) (hAB : A ≤ B) (hK : 0 ≤ K)
    (hf : ∀ p : ℕ, p.Prime → A ≤ (p : ℝ) → (p : ℝ) ≤ B → |f p| ≤ K) :
    |(∑ p ∈ (Nat.primesBelow (Nat.ceil B)).filter (fun p : ℕ => A ≤ (p : ℝ)),
        f p / (p : ℝ)) -
      ∑ p ∈ (Nat.primesLE (Nat.floor B)).filter (fun p : ℕ => A < (p : ℝ)),
        f p / (p : ℝ)| ≤ 2 * K / A := by
  classical
  let S := (Nat.primesBelow (Nat.ceil B)).filter (fun p : ℕ => A ≤ (p : ℝ))
  let T := (Nat.primesLE (Nat.floor B)).filter (fun p : ℕ => A < (p : ℝ))
  have hS (p : ℕ) : p ∈ S ↔ (p : ℝ) < B ∧ p.Prime ∧ A ≤ (p : ℝ) := by
    simp only [S, mem_filter, Nat.mem_primesBelow, Nat.lt_ceil, and_assoc]
  have hT (p : ℕ) : p ∈ T ↔ (p : ℝ) ≤ B ∧ p.Prime ∧ A < (p : ℝ) := by
    simp only [T, mem_filter, Nat.mem_primesLE, Nat.le_floor_iff (hA.le.trans hAB),
      and_assoc]
  have hleft (p : ℕ) (hp : p ∈ S \ T) : (p : ℝ) = A := by
    obtain ⟨hpS, hpT⟩ := mem_sdiff.mp hp
    obtain ⟨hpB, hp, hpA⟩ := (hS p).mp hpS
    exact le_antisymm (le_of_not_gt fun h => hpT ((hT p).mpr ⟨hpB.le, hp, h⟩)) hpA
  have hright (p : ℕ) (hp : p ∈ T \ S) : (p : ℝ) = B := by
    obtain ⟨hpT, hpS⟩ := mem_sdiff.mp hp
    obtain ⟨hpB, hp, hpA⟩ := (hT p).mp hpT
    exact le_antisymm hpB (le_of_not_gt fun h => hpS ((hS p).mpr ⟨h, hp, hpA.le⟩))
  have hleftCard : (S \ T).card ≤ 1 := by
    apply card_le_one.mpr
    intro p hp q hq
    exact_mod_cast (hleft p hp).trans (hleft q hq).symm
  have hrightCard : (T \ S).card ≤ 1 := by
    apply card_le_one.mpr
    intro p hp q hq
    exact_mod_cast (hright p hp).trans (hright q hq).symm
  have hl := abs_sum_div_le_of_card_le_one (S \ T) A K f hA hK hleftCard
    (fun p hp => by
      obtain ⟨hpB, hprime, hpA⟩ := (hS p).mp (mem_sdiff.mp hp).1
      exact ⟨hpA, hf p hprime hpA hpB.le⟩)
  have hr := abs_sum_div_le_of_card_le_one (T \ S) A K f hA hK hrightCard
    (fun p hp => by
      obtain ⟨hpB, hprime, hpA⟩ := (hT p).mp (mem_sdiff.mp hp).1
      exact ⟨hpA.le, hf p hprime hpA.le hpB⟩)
  change |(∑ p ∈ S, f p / (p : ℝ)) - ∑ p ∈ T, f p / (p : ℝ)| ≤ 2 * K / A
  rw [← sum_sdiff_sub_sum_sdiff]
  calc
    _ ≤ |∑ p ∈ S \ T, f p / (p : ℝ)| + |∑ p ∈ T \ S, f p / (p : ℝ)| :=
      abs_sub _ _
    _ ≤ K / A + K / A := add_le_add hl hr
    _ = 2 * K / A := by ring

theorem prime_band_logarithmic_weight_error
    (α γ : ℝ) (hα : 0 < α) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (f fp : ℝ → ℝ) (M0 M1 : ℝ), 0 ≤ M0 → 0 ≤ M1 →
        (∀ t ∈ Set.Icc α γ, HasDerivAt f (fp t) t) →
        ContinuousOn fp (Set.Icc α γ) →
        (∀ t ∈ Set.Icc α γ, |f t| ≤ M0) →
        (∀ t ∈ Set.Icc α γ, |fp t| ≤ M1) →
        ∀ x : ℝ, 1 < x → 2 ≤ x ^ α →
          ∀ β : ℝ, α ≤ β → β ≤ γ →
            |(∑ p ∈ (Nat.primesLE ⌊x ^ β⌋₊).filter
                (fun p : ℕ => x ^ α < (p : ℝ)),
                f (Real.logb x (p : ℝ)) / (p : ℝ)) -
              ∫ t in α..β, f t / t| ≤
              (2 * M0 * C / α + M1 * C * Real.log (γ / α)) / Real.log x := by
  obtain ⟨C, hC, herror⟩ := prime_second_error_bounded
  refine ⟨C, hC, fun f fp M0 M1 hM0 hM1 hf hfp hfbound hfpbound x hx hA β hαβ hβγ => ?_⟩
  let A : ℝ := x ^ α
  let B : ℝ := x ^ β
  let u : ℝ → ℝ := fun y => Real.log y / Real.log x
  let up : ℝ → ℝ := fun y => y⁻¹ / Real.log x
  let F : ℝ → ℝ := fun y => f (u y)
  let Fp : ℝ → ℝ := fun y => fp (u y) * up y
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hL : 0 < Real.log x := Real.log_pos hx
  have hβ0 : 0 < β := hα.trans_le hαβ
  have hAB : A ≤ B := Real.rpow_le_rpow_of_exponent_le hx.le hαβ
  have ht1 {y : ℝ} (hy : y ∈ Set.Icc A B) : 1 < y :=
    one_lt_two.trans_le (hA.trans hy.1)
  have huI {y : ℝ} (hy : y ∈ Set.Icc A B) : u y ∈ Set.Icc α γ := by
    have hy0 : 0 < y := zero_lt_one.trans (ht1 hy)
    exact ⟨(Real.le_logb_iff_rpow_le hx hy0).2 hy.1,
      ((Real.logb_le_iff_le_rpow hx hy0).2 hy.2).trans hβγ⟩
  have hlogc : ContinuousOn Real.log (Set.Icc A B) :=
    continuousOn_id.log (fun _ hy => (zero_lt_one.trans (ht1 hy)).ne')
  have hup : ContinuousOn up (Set.Icc A B) :=
    (continuousOn_id.inv₀ (fun _ hy => (zero_lt_one.trans (ht1 hy)).ne')).div_const _
  have hu : ContinuousOn u (Set.Icc A B) := hlogc.div_const _
  have huDeriv {y : ℝ} (hy : y ∈ Set.Icc A B) : HasDerivAt u (up y) y :=
    (Real.hasDerivAt_log (zero_lt_one.trans (ht1 hy)).ne').div_const _
  have hF : ∀ y ∈ Set.Icc A B, HasDerivAt F (Fp y) y := by
    intro y hy
    exact (hf (u y) (huI hy)).comp y (huDeriv hy)
  have hFp : ContinuousOn Fp (Set.Icc A B) :=
    (hfp.comp hu (fun _ hy => huI hy)).mul hup
  have he {y : ℝ} (hy : y ∈ Set.Icc A B) :
      |primeSecondError y| ≤ C / (α * Real.log x) := by
    apply (herror y (hA.trans hy.1)).trans
    apply div_le_div_of_nonneg_left hC.le (mul_pos hα hL)
    have hl := Real.log_le_log (Real.rpow_pos_of_pos hx0 α) hy.1
    simpa only [A, Real.log_rpow hx0] using hl
  have hkernel : ContinuousOn (fun y : ℝ => y⁻¹ / Real.log y) (Set.Icc A B) :=
    (continuousOn_id.inv₀ (fun _ hy => (zero_lt_one.trans (ht1 hy)).ne')).div
      hlogc (fun _ hy => (Real.log_pos (ht1 hy)).ne')
  have hkerIntegral :
      (∫ y in A..B, y⁻¹ / Real.log y) = Real.log (β / α) := by
    rw [integral_inv_div_log (ht1 ⟨le_rfl, hAB⟩) (ht1 ⟨hAB, le_rfl⟩)]
    dsimp only [A, B]
    rw [Real.log_rpow hx0, Real.log_rpow hx0,
      Real.log_mul hβ0.ne' hL.ne', Real.log_mul hα.ne' hL.ne',
      Real.log_div hβ0.ne' hα.ne']
    ring
  have hint :
      |∫ y in A..B, Fp y * primeSecondError y| ≤
        (M1 * C / Real.log x) * Real.log (γ / α) := by
    calc
      _ ≤ ∫ y in A..B, (M1 * C / Real.log x) * (y⁻¹ / Real.log y) := by
        rw [← Real.norm_eq_abs]
        apply intervalIntegral.norm_integral_le_of_norm_le hAB
          (Filter.Eventually.of_forall ?_)
          ((hkernel.intervalIntegrable_of_Icc hAB).const_mul _)
        intro y hy
        have hyI : y ∈ Set.Icc A B := ⟨hy.1.le, hy.2⟩
        have hy0 : 0 < y := zero_lt_one.trans (ht1 hyI)
        have hlogy : 0 < Real.log y := Real.log_pos (ht1 hyI)
        have hup0 : 0 ≤ up y := by dsimp only [up]; positivity
        rw [Real.norm_eq_abs, abs_mul]
        calc
          _ ≤ (M1 * up y) * (C / Real.log y) := by
            apply mul_le_mul _ (herror y (hA.trans hyI.1)) (abs_nonneg _) (by positivity)
            dsimp only [Fp]
            rw [abs_mul, abs_of_nonneg hup0]
            exact mul_le_mul_of_nonneg_right (hfpbound (u y) (huI hyI)) hup0
          _ = _ := by dsimp only [up]; ring
      _ = (M1 * C / Real.log x) * Real.log (β / α) := by
        rw [intervalIntegral.integral_const_mul, hkerIntegral]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Real.log_le_log (div_pos hβ0 hα)
          (div_le_div_of_nonneg_right hβγ hα.le)
  have hsub :
      (∫ y in A..B, F y / (y * Real.log y)) = ∫ t in α..β, f t / t := by
    have hfc := HasDerivAt.continuousOn hf
    have hg : ContinuousOn (fun t => f t / t) (u '' Set.uIcc A B) := by
      apply (hfc.div continuousOn_id (fun t ht => (hα.trans_le ht.1).ne')).mono
      rintro t ⟨y, hy, rfl⟩
      exact huI (by rwa [Set.uIcc_of_le hAB] at hy)
    have hs := intervalIntegral.integral_comp_mul_deriv'
      (a := A) (b := B) (f := u) (f' := up) (g := fun t => f t / t)
      (fun y hy => huDeriv (by rwa [Set.uIcc_of_le hAB] at hy))
      (by rwa [Set.uIcc_of_le hAB]) hg
    have hua : u A = α := Real.logb_rpow hx0 hx.ne'
    have hub : u B = β := Real.logb_rpow hx0 hx.ne'
    rw [hua, hub] at hs
    rw [← hs]
    apply intervalIntegral.integral_congr
    intro y hy
    have hyI : y ∈ Set.Icc A B := by rwa [Set.uIcc_of_le hAB] at hy
    have hy0 : 0 < y := zero_lt_one.trans (ht1 hyI)
    have hlogy : 0 < Real.log y := Real.log_pos (ht1 hyI)
    dsimp only [F, Function.comp_def, u, up]
    field_simp
  have hid := prime_band_abel_identity A B hA hAB F Fp hF hFp
  change |(∑ p ∈ (Nat.primesLE ⌊B⌋₊).filter (fun p : ℕ => A < (p : ℝ)),
    F p / (p : ℝ)) - ∫ t in α..β, f t / t| ≤ _
  rw [← hsub, hid]
  calc
    _ ≤ |F B * primeSecondError B| + |F A * primeSecondError A| +
        |∫ y in A..B, Fp y * primeSecondError y| :=
      (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ M0 * (C / (α * Real.log x)) + M0 * (C / (α * Real.log x)) +
        (M1 * C / Real.log x) * Real.log (γ / α) := by
      rw [abs_mul, abs_mul]
      exact add_le_add
        (add_le_add
          (mul_le_mul (hfbound (u B) (huI ⟨hAB, le_rfl⟩)) (he ⟨hAB, le_rfl⟩)
            (abs_nonneg _) hM0)
          (mul_le_mul (hfbound (u A) (huI ⟨le_rfl, hAB⟩)) (he ⟨le_rfl, hAB⟩)
            (abs_nonneg _) hM0)) hint
    _ = _ := by ring

theorem three_prime_inner_open_kernel_error :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 < x →
      2 ≤ x ^ ((9519 : ℝ) / 50000) →
      ∀ t ∈ Set.Icc ((9519 : ℝ) / 50000) ((40481 : ℝ) / 100000),
        |(∑ q ∈ (Nat.primesLE ⌊x ^ ((1 - t) / 2)⌋₊).filter
            (fun q : ℕ => x ^ ((9519 : ℝ) / 50000) < (q : ℝ)),
            ((q : ℝ) * (1 - t - Real.logb x (q : ℝ)))⁻¹) -
          ∫ s in ((9519 : ℝ) / 50000)..((1 - t) / 2),
            (s * (1 - t - s))⁻¹| ≤ C / Real.log x := by
  let α : ℝ := 9519 / 50000
  let γ : ℝ := 40481 / 100000
  have hα : 0 < α := by norm_num [α]
  have hαγ : α ≤ γ := by norm_num [α, γ]
  have hrel : 1 - 2 * γ = α := by norm_num [α, γ]
  have hlog : 0 ≤ Real.log (γ / α) :=
    Real.log_nonneg ((one_le_div hα).2 hαγ)
  obtain ⟨C, hC, hb⟩ := prime_band_logarithmic_weight_error α γ hα
  refine ⟨2 * α⁻¹ * C / α + α⁻¹ ^ 2 * C * Real.log (γ / α),
    by positivity, fun x hx hA t ht => ?_⟩
  change t ∈ Set.Icc α γ at ht
  have hβ : α ≤ (1 - t) / 2 ∧ (1 - t) / 2 ≤ γ := by
    dsimp [α, γ] at ht ⊢
    constructor <;> linarith [ht.1, ht.2]
  let f : ℝ → ℝ := fun s => (1 - t - s)⁻¹
  let fp : ℝ → ℝ := fun s => (1 - t - s)⁻¹ ^ 2
  have hden {s : ℝ} (hs : s ∈ Set.Icc α γ) : α ≤ 1 - t - s := by
    linarith [ht.2, hs.2]
  have hden0 {s : ℝ} (hs : s ∈ Set.Icc α γ) : 0 < 1 - t - s :=
    hα.trans_le (hden hs)
  have hf : ∀ s ∈ Set.Icc α γ, HasDerivAt f (fp s) s := by
    intro s hs
    have hd := ((hasDerivAt_id s).const_sub (1 - t)).inv (hden0 hs).ne'
    convert! hd using 1
    simp [fp, inv_pow]
  have hfc := HasDerivAt.continuousOn hf
  have hfp : ContinuousOn fp (Set.Icc α γ) := hfc.pow 2
  have hfbound : ∀ s ∈ Set.Icc α γ, |f s| ≤ α⁻¹ := by
    intro s hs
    change |(1 - t - s)⁻¹| ≤ α⁻¹
    rw [abs_of_pos (inv_pos.mpr (hden0 hs))]
    exact inv_anti₀ hα (hden hs)
  have hfpbound : ∀ s ∈ Set.Icc α γ, |fp s| ≤ α⁻¹ ^ 2 := by
    intro s hs
    simpa only [fp, f, abs_pow] using
      pow_le_pow_left₀ (abs_nonneg (f s)) (hfbound s hs) 2
  have hb' := hb f fp α⁻¹ (α⁻¹ ^ 2) (by positivity) (by positivity)
    hf hfp hfbound hfpbound x hx hA ((1 - t) / 2) hβ.1 hβ.2
  simpa only [f, α, div_eq_mul_inv, mul_inv, mul_comm] using hb'

theorem prime_band_logarithmic_weight_tendsto
    (α β : ℝ) (hα : 0 < α) (hαβ : α ≤ β) (f fp : ℝ → ℝ)
    (hf : ∀ t ∈ Set.Icc α β, HasDerivAt f (fp t) t)
    (hfp : ContinuousOn fp (Set.Icc α β)) :
    Tendsto
      (fun x : ℝ =>
        ∑ p ∈ (Nat.primesBelow (Nat.ceil (x ^ β))).filter
          (fun p : ℕ => x ^ α ≤ (p : ℝ)),
          f (Real.logb x (p : ℝ)) / (p : ℝ))
      atTop (nhds (∫ t in α..β, f t / t)) := by
  have hfc := HasDerivAt.continuousOn hf
  obtain ⟨M0, hM0b⟩ := isCompact_Icc.exists_bound_of_continuousOn hfc
  obtain ⟨M1, hM1b⟩ := isCompact_Icc.exists_bound_of_continuousOn hfp
  have hM0 : 0 ≤ M0 := (norm_nonneg _).trans (hM0b α ⟨le_rfl, hαβ⟩)
  have hM1 : 0 ≤ M1 := (norm_nonneg _).trans (hM1b α ⟨le_rfl, hαβ⟩)
  have hM0' : ∀ t ∈ Set.Icc α β, |f t| ≤ M0 := by
    simpa only [Real.norm_eq_abs] using hM0b
  have hM1' : ∀ t ∈ Set.Icc α β, |fp t| ≤ M1 := by
    simpa only [Real.norm_eq_abs] using hM1b
  obtain ⟨C, _, hb⟩ := prime_band_logarithmic_weight_error α β hα
  let S : ℝ → ℝ := fun x =>
    ∑ p ∈ (Nat.primesBelow (Nat.ceil (x ^ β))).filter
      (fun p : ℕ => x ^ α ≤ (p : ℝ)), f (Real.logb x (p : ℝ)) / (p : ℝ)
  let O : ℝ → ℝ := fun x =>
    ∑ p ∈ (Nat.primesLE (Nat.floor (x ^ β))).filter
      (fun p : ℕ => x ^ α < (p : ℝ)), f (Real.logb x (p : ℝ)) / (p : ℝ)
  let I : ℝ := ∫ t in α..β, f t / t
  have hA := tendsto_rpow_atTop hα
  have herror : Tendsto (fun x : ℝ => O x - I) atTop (nhds 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    apply squeeze_zero' (g := fun x : ℝ =>
      (2 * M0 * C / α + M1 * C * Real.log (β / α)) / Real.log x)
      (Eventually.of_forall (fun _ => abs_nonneg _))
    · filter_upwards [eventually_gt_atTop (1 : ℝ), hA.eventually_ge_atTop 2] with x hx hAx
      exact hb f fp M0 M1 hM0 hM1 hf hfp hM0' hM1' x hx hAx β hαβ le_rfl
    · exact tendsto_log_atTop.const_div_atTop _
  have hendpoint : Tendsto (fun x : ℝ => S x - O x) atTop (nhds 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    apply squeeze_zero' (g := fun x : ℝ => 2 * M0 / x ^ α)
      (Eventually.of_forall (fun _ => abs_nonneg _))
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      have hx0 : 0 < x := zero_lt_one.trans hx
      apply prime_band_half_open_endpoint_error (x ^ α) (x ^ β) M0
        (fun p => f (Real.logb x (p : ℝ))) (Real.rpow_pos_of_pos hx0 α)
        (Real.rpow_le_rpow_of_exponent_le hx.le hαβ) hM0
      intro p hp hpA hpB
      have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.pos
      exact hM0' _ ⟨(Real.le_logb_iff_rpow_le hx hp0).2 hpA,
        (Real.logb_le_iff_le_rpow hx hp0).2 hpB⟩
    · exact hA.const_div_atTop _
  simpa only [S, sub_add_cancel, zero_add] using
    hendpoint.add (tendsto_sub_nhds_zero_iff.1 herror)

theorem three_prime_inner_closed_kernel_error :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 < x →
      2 ≤ x ^ ((9519 : ℝ) / 50000) →
      ∀ t ∈ Set.Icc ((9519 : ℝ) / 50000) ((40481 : ℝ) / 100000),
        |(∑ q ∈ (Nat.primesLE ⌊x ^ ((1 - t) / 2)⌋₊).filter
            (fun q : ℕ => x ^ ((9519 : ℝ) / 50000) ≤ (q : ℝ)),
            ((q : ℝ) * (1 - t - Real.logb x (q : ℝ)))⁻¹) -
          ∫ s in ((9519 : ℝ) / 50000)..((1 - t) / 2),
            (s * (1 - t - s))⁻¹| ≤
          C / Real.log x + ((9519 : ℝ) / 50000)⁻¹ / x ^ ((9519 : ℝ) / 50000) := by
  obtain ⟨C, hC, hb⟩ := three_prime_inner_open_kernel_error
  refine ⟨C, hC, fun x hx hA t ht => ?_⟩
  let α : ℝ := 9519 / 50000
  let γ : ℝ := 40481 / 100000
  let β : ℝ := (1 - t) / 2
  have hα : 0 < α := by norm_num [α]
  have ht' : t ∈ Set.Icc α γ := ht
  have hβ : α ≤ β ∧ β ≤ γ := by
    dsimp [α, γ, β] at ht' ⊢
    constructor <;> linarith [ht'.1, ht'.2]
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hep := prime_band_closed_lower_endpoint_error (x ^ α) (x ^ β) α⁻¹
    (fun q => (1 - t - Real.logb x (q : ℝ))⁻¹)
    (Real.rpow_pos_of_pos hx0 α)
    (Real.rpow_le_rpow_of_exponent_le hx.le hβ.1) (by positivity) (by
      intro q hq _ hqB
      have hq0 : 0 < (q : ℝ) := by exact_mod_cast hq.pos
      have hqβ := (Real.logb_le_iff_le_rpow hx hq0).2 hqB
      have hd : α ≤ 1 - t - Real.logb x (q : ℝ) := by
        have hqγ := hqβ.trans hβ.2
        dsimp [α, γ] at ht' hqγ ⊢
        linarith [ht'.2]
      rw [abs_of_pos (inv_pos.mpr (hα.trans_le hd))]
      exact inv_anti₀ hα hd)
  have hep' :
      |(∑ q ∈ (Nat.primesLE ⌊x ^ β⌋₊).filter (fun q : ℕ => x ^ α ≤ (q : ℝ)),
          ((q : ℝ) * (1 - t - Real.logb x (q : ℝ)))⁻¹) -
        ∑ q ∈ (Nat.primesLE ⌊x ^ β⌋₊).filter (fun q : ℕ => x ^ α < (q : ℝ)),
          ((q : ℝ) * (1 - t - Real.logb x (q : ℝ)))⁻¹| ≤ α⁻¹ / x ^ α := by
    simpa only [mul_inv, div_eq_mul_inv, mul_comm] using hep
  exact (abs_sub_le _ _ _).trans ((add_le_add hep' (hb x hx hA t ht)).trans
    (by rw [add_comm]))

theorem eventually_prime_reciprocal_band_bounded (α β : ℝ)
    (hα : 0 < α) (hαβ : α ≤ β) :
    ∃ H : ℝ, 0 < H ∧ ∀ᶠ x : ℝ in atTop,
      ∑ p ∈ (Nat.primesLE (Nat.floor (x ^ β))).filter
          (fun p : ℕ => x ^ α ≤ (p : ℝ)), (p : ℝ)⁻¹ ≤ H := by
  classical
  obtain ⟨C, hC, herror⟩ :=
    prime_band_logarithmic_weight_error α β hα
  have hβ : 0 < β := hα.trans_le hαβ
  have hlogratio : 0 ≤ log (β / α) := log_nonneg ((one_le_div₀ hα).2 hαβ)
  refine ⟨1 + log (β / α) + 2 * C / α, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    (tendsto_rpow_atTop hα).eventually_ge_atTop 2,
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with x hx hA hL
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hA0 : 0 < x ^ α := Real.rpow_pos_of_pos hx0 α
  have hAB : x ^ α ≤ x ^ β := Real.rpow_le_rpow_of_exponent_le hx.le hαβ
  have hopen := herror (fun _ => 1) (fun _ => 0) 1 0 (by norm_num) (by norm_num)
    (fun t _ => hasDerivAt_const t 1) continuousOn_const
    (by intros; norm_num) (by intros; norm_num) x hx hA β hαβ le_rfl
  simp only [one_div, mul_one, zero_mul, add_zero, integral_inv_of_pos hα hβ] at hopen
  have hopen' := (abs_le.mp hopen).2
  have hscale : (2 * C / α) / log x ≤ 2 * C / α := div_le_self (by positivity) hL
  have he := prime_band_closed_lower_endpoint_error (x ^ α) (x ^ β) 1 (fun _ => 1)
    hA0 hAB (by norm_num) (by intros; norm_num)
  simp only [one_div] at he
  have hunit : (x ^ α)⁻¹ ≤ 1 := (inv_le_one₀ hA0).2 (by linarith)
  have hclosed := (le_abs_self _).trans he
  linarith

theorem reciprocal_split_integral {c z : ℝ} (hz : 0 < z) (hzc : z ≤ c / 2) :
    (∫ s in z..(c / 2), (s * (c - s))⁻¹) = Real.log ((c - z) / z) / c := by
  have hc : 0 < c := by linarith
  have hcz : 0 < c - z := by linarith
  have hden (s : ℝ) (hs : s ∈ Set.uIcc z (c / 2)) :
      0 < s ∧ 0 < c - s := by
    rw [Set.uIcc_of_le hzc] at hs
    constructor <;> linarith [hs.1, hs.2]
  have hint : IntervalIntegrable (fun s : ℝ => (s * (c - s))⁻¹) volume z (c / 2) := by
    apply ContinuousOn.intervalIntegrable
    apply (continuous_id.continuousOn.mul
      (continuous_const.sub continuous_id).continuousOn).inv₀
    intro s hs
    exact mul_ne_zero (hden s hs).1.ne' (hden s hs).2.ne'
  have hder (s : ℝ) (hs : s ∈ Set.uIcc z (c / 2)) :
      HasDerivAt (fun s : ℝ => (Real.log s - Real.log (c - s)) / c)
        (s * (c - s))⁻¹ s := by
    have hd := ((Real.hasDerivAt_log (hden s hs).1.ne').fun_sub
      ((Real.hasDerivAt_log (hden s hs).2.ne').comp_const_sub c s)).div_const c
    convert hd using 1
    field_simp [hc.ne', (hden s hs).1.ne', (hden s hs).2.ne']
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint]
  rw [sub_half, sub_self, zero_div, zero_sub, Real.log_div hcz.ne' hz.ne']
  ring

theorem three_prime_inner_integral {t : ℝ}
    (ht : t ∈ Set.Icc ((9519 : ℝ) / 50000) ((40481 : ℝ) / 100000)) :
    (∫ s in ((9519 : ℝ) / 50000)..((1 - t) / 2), (s * (1 - t - s))⁻¹) =
      Real.log ((1 - t - (9519 : ℝ) / 50000) / ((9519 : ℝ) / 50000)) / (1 - t) := by
  apply reciprocal_split_integral (by norm_num)
  linarith [ht.2]

theorem three_prime_inner_density_integral {t : ℝ}
    (ht : t ∈ Set.Icc ((9519 : ℝ) / 50000) ((40481 : ℝ) / 100000)) :
    (∫ s in ((9519 : ℝ) / 50000)..((1 - t) / 2), (t * s * (1 - t - s))⁻¹) =
      Real.log ((1 - t - (9519 : ℝ) / 50000) / ((9519 : ℝ) / 50000)) /
        (t * (1 - t)) := by
  simp_rw [mul_assoc, mul_inv t]
  rw [intervalIntegral.integral_const_mul, three_prime_inner_integral ht]
  simp only [div_eq_mul_inv, mul_inv, mul_left_comm]

theorem three_prime_coefficient_regular :
    let f : ℝ → ℝ := fun t =>
      Real.log ((1 - t - (9519 : ℝ) / 50000) / ((9519 : ℝ) / 50000)) / (1 - t)
    let f' : ℝ → ℝ := fun t =>
      Real.log ((1 - t - (9519 : ℝ) / 50000) / ((9519 : ℝ) / 50000)) / (1 - t) ^ 2 -
        1 / ((1 - t) * (1 - t - (9519 : ℝ) / 50000))
    (∀ t ∈ Set.Icc ((9519 : ℝ) / 50000) ((40481 : ℝ) / 100000),
      HasDerivAt f (f' t) t) ∧
    ContinuousOn f' (Set.Icc ((9519 : ℝ) / 50000) ((40481 : ℝ) / 100000)) := by
  dsimp only
  have hpos (t : ℝ)
      (ht : t ∈ Set.Icc ((9519 : ℝ) / 50000) ((40481 : ℝ) / 100000)) :
      0 < 1 - t ∧ 0 < 1 - t - (9519 : ℝ) / 50000 := by
    constructor <;> linarith [ht.2]
  constructor
  · intro t ht
    have hd := (((((hasDerivAt_id' t).const_sub 1).sub_const
      ((9519 : ℝ) / 50000)).div_const ((9519 : ℝ) / 50000)).log
      (div_ne_zero (hpos t ht).2.ne' (by norm_num))).div
      ((hasDerivAt_id' t).const_sub 1) (hpos t ht).1.ne'
    convert hd using 1
    field_simp [(hpos t ht).1.ne', (hpos t ht).2.ne']
    ring
  · fun_prop (disch := intro t ht; obtain ⟨h₁, h₂⟩ := hpos t ht; positivity)

theorem three_prime_weighted_prime_kernel_tendsto :
    Tendsto
      (fun x : ℝ =>
        ∑ p ∈ (Nat.primesBelow (Nat.ceil (x ^ ((40481 : ℝ) / 100000)))).filter
          (fun p : ℕ => x ^ ((9519 : ℝ) / 50000) ≤ (p : ℝ)),
          ∑ q ∈ (Nat.primesLE (Nat.floor (Real.sqrt (x / (p : ℝ))))).filter
            (fun q : ℕ => x ^ ((9519 : ℝ) / 50000) ≤ (q : ℝ)),
            ((p : ℝ) * (q : ℝ) *
              (1 - Real.logb x (p : ℝ) - Real.logb x (q : ℝ)))⁻¹)
      atTop (nhds
        (∫ t in ((9519 : ℝ) / 50000)..((40481 : ℝ) / 100000),
          ∫ s in ((9519 : ℝ) / 50000)..((1 - t) / 2),
            (t * s * (1 - t - s))⁻¹)) := by
  classical
  let α : ℝ := 9519 / 50000
  let γ : ℝ := 40481 / 100000
  let f : ℝ → ℝ := fun t => Real.log ((1 - t - α) / α) / (1 - t)
  let fp : ℝ → ℝ := fun t =>
    Real.log ((1 - t - α) / α) / (1 - t) ^ 2 - 1 / ((1 - t) * (1 - t - α))
  let P : ℝ → Finset ℕ := fun x =>
    (Nat.primesBelow (Nat.ceil (x ^ γ))).filter (fun p : ℕ => x ^ α ≤ (p : ℝ))
  let Q : ℝ → ℕ → Finset ℕ := fun x p =>
    (Nat.primesLE (Nat.floor (Real.sqrt (x / (p : ℝ))))).filter
      (fun q : ℕ => x ^ α ≤ (q : ℝ))
  let S : ℝ → ℝ := fun x =>
    ∑ p ∈ P x, ∑ q ∈ Q x p,
      ((p : ℝ) * (q : ℝ) * (1 - Real.logb x (p : ℝ) - Real.logb x (q : ℝ)))⁻¹
  let O : ℝ → ℝ := fun x =>
    ∑ p ∈ P x, f (Real.logb x (p : ℝ)) / (p : ℝ)
  have hα : 0 < α := by norm_num [α]
  have hαγ : α ≤ γ := by norm_num [α, γ]
  have hreg := three_prime_coefficient_regular
  have houter : Tendsto O atTop (nhds (∫ t in α..γ, f t / t)) :=
    prime_band_logarithmic_weight_tendsto α γ hα hαγ f fp hreg.1 hreg.2
  have hI :
      (∫ t in α..γ, f t / t) =
        ∫ t in α..γ, ∫ s in α..((1 - t) / 2), (t * s * (1 - t - s))⁻¹ := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hαγ] at ht
    simpa only [f, α, div_div, mul_comm] using
      (three_prime_inner_density_integral ht).symm
  obtain ⟨C, hC, hb⟩ := three_prime_inner_closed_kernel_error
  obtain ⟨H, _, hband⟩ := eventually_prime_reciprocal_band_bounded α γ hα hαγ
  have hA := tendsto_rpow_atTop hα
  have herror : Tendsto (fun x : ℝ => S x - O x) atTop (nhds 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    apply squeeze_zero' (g := fun x : ℝ =>
      H * (C / Real.log x + α⁻¹ / x ^ α))
      (Eventually.of_forall (fun _ => abs_nonneg _))
    · filter_upwards [eventually_gt_atTop (1 : ℝ), hA.eventually_ge_atTop 2, hband]
        with x hx hAx hBx
      have hx0 : 0 < x := zero_lt_one.trans hx
      have hL : 0 < Real.log x := Real.log_pos hx
      have hPx : ∑ p ∈ P x, (p : ℝ)⁻¹ ≤ H := by
        apply le_trans _ hBx
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · exact Finset.filter_subset_filter _
            (Nat.primesBelow_mono (Nat.ceil_le_floor_add_one _))
        · intro p _ _
          positivity
      have hpoint (p : ℕ) (hp : p ∈ P x) :
          |(∑ q ∈ Q x p,
              ((p : ℝ) * (q : ℝ) *
                (1 - Real.logb x (p : ℝ) - Real.logb x (q : ℝ)))⁻¹) -
            f (Real.logb x (p : ℝ)) / (p : ℝ)| ≤
          (C / Real.log x + α⁻¹ / x ^ α) / (p : ℝ) := by
        obtain ⟨hp, hpA⟩ := mem_filter.mp hp
        obtain ⟨hpB, hpprime⟩ := Nat.mem_primesBelow.mp hp
        have hp0 : 0 < (p : ℝ) := by exact_mod_cast hpprime.pos
        have hpγ : (p : ℝ) < x ^ γ := Nat.lt_ceil.mp hpB
        have ht : Real.logb x (p : ℝ) ∈ Set.Icc α γ :=
          ⟨(Real.le_logb_iff_rpow_le hx hp0).2 hpA,
            ((Real.logb_lt_iff_lt_rpow hx hp0).2 hpγ).le⟩
        have hsqrt :
            Real.sqrt (x / (p : ℝ)) = x ^ ((1 - Real.logb x (p : ℝ)) / 2) := by
          have heq : x / (p : ℝ) = x ^ (1 - Real.logb x (p : ℝ)) := by
            rw [Real.rpow_sub hx0, Real.rpow_one, Real.rpow_logb hx0 hx.ne' hp0]
          rw [Real.sqrt_eq_rpow, heq, ← Real.rpow_mul hx0.le, mul_one_div]
        have hi := hb x hx hAx (Real.logb x (p : ℝ)) ht
        rw [three_prime_inner_integral ht] at hi
        have hsum :
            (∑ q ∈ Q x p,
                ((p : ℝ) * (q : ℝ) *
                  (1 - Real.logb x (p : ℝ) - Real.logb x (q : ℝ)))⁻¹) =
              (∑ q ∈ Q x p,
                ((q : ℝ) * (1 - Real.logb x (p : ℝ) - Real.logb x (q : ℝ)))⁻¹) /
                (p : ℝ) := by
          rw [Finset.sum_div]
          simp only [mul_inv_rev, div_eq_mul_inv, mul_assoc]
        rw [hsum, ← sub_div, abs_div, abs_of_pos hp0]
        apply div_le_div_of_nonneg_right _ hp0.le
        simpa only [Q, hsqrt, f, α] using hi
      change |(∑ p ∈ P x, _) - ∑ p ∈ P x, _| ≤ _
      rw [← sum_sub_distrib]
      calc
        _ ≤ ∑ p ∈ P x, (C / Real.log x + α⁻¹ / x ^ α) / (p : ℝ) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum hpoint)
        _ = (∑ p ∈ P x, (p : ℝ)⁻¹) * (C / Real.log x + α⁻¹ / x ^ α) := by
          simp_rw [Finset.sum_mul, div_eq_mul_inv, mul_comm]
        _ ≤ H * (C / Real.log x + α⁻¹ / x ^ α) :=
          mul_le_mul_of_nonneg_right hPx (by positivity)
    · simpa only [add_zero, mul_zero] using
        tendsto_const_nhds.mul
          ((tendsto_log_atTop.const_div_atTop C).add (hA.const_div_atTop α⁻¹))
  rw [hI] at houter
  simpa only [S, P, Q, α, γ, sub_add_cancel, zero_add] using herror.add houter

end

section
open scoped ComplexOrder
open ArithmeticFunction

section GoldfeldCoefficient
local instance goldfeldLcmNeZero {q1 q : ℕ} [NeZero q1] [NeZero q] :
    NeZero (Nat.lcm q1 q) :=
  ⟨Nat.lcm_ne_zero (NeZero.ne q1) (NeZero.ne q)⟩

end GoldfeldCoefficient
end

theorem goldfeldCharactersDistinct_same_level_iff
    {q : ℕ} [NeZero q]
    (chi1 chi : DirichletCharacter Complex q) :
    (chi1.changeLevel (Nat.dvd_lcm_left q q) ≠
      chi.changeLevel (Nat.dvd_lcm_right q q)) ↔ chi1 ≠ chi := by
  let : NeZero (Nat.lcm q q) :=
    ⟨Nat.lcm_ne_zero (NeZero.ne q) (NeZero.ne q)⟩
  exact (DirichletCharacter.changeLevel_injective
    (R := Complex) (Nat.dvd_lcm_left q q)).ne_iff

theorem goldfeldCharactersDistinct_of_modulus_ne
    {q1 q : ℕ} [NeZero q1] [NeZero q]
    (chi1 : DirichletCharacter Complex q1)
    (chi : DirichletCharacter Complex q)
    (hprimitive1 : DirichletCharacter.IsPrimitive chi1)
    (hprimitive : DirichletCharacter.IsPrimitive chi)
    (hmodulus : q1 ≠ q) :
    (chi1.changeLevel (Nat.dvd_lcm_left q1 q) ≠ chi.changeLevel (Nat.dvd_lcm_right q1 q)) := by
  let : NeZero (Nat.lcm q1 q) :=
    ⟨Nat.lcm_ne_zero (NeZero.ne q1) (NeZero.ne q)⟩
  intro heq
  apply hmodulus
  have hconductor := congrArg DirichletCharacter.conductor heq
  rw [chi1.conductor_changeLevel, chi.conductor_changeLevel] at hconductor
  exact hprimitive1.symm.trans (hconductor.trans hprimitive)

theorem goldfeldCrossLevelMul_ne_one
    {q1 q : ℕ}
    (chi1 : DirichletCharacter Complex q1)
    (chi : DirichletCharacter Complex q)
    (hsquare1 : chi1 ^ 2 = 1)
    (hdistinct : (chi1.changeLevel (Nat.dvd_lcm_left q1 q) ≠
      chi.changeLevel (Nat.dvd_lcm_right q1 q))) :
    DirichletCharacter.mul chi1 chi ≠ 1 := by
  intro h
  apply hdistinct
  apply mul_left_cancel (a := chi1.changeLevel (Nat.dvd_lcm_left q1 q))
  simpa only [DirichletCharacter.mul, ← pow_two, ← map_pow, hsquare1, map_one] using h.symm

section
open Complex

theorem norm_inducingEulerProduct_le_sq_of_neg_one_le_re
    {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q)
    {s : ℂ} (hs : -(1 : ℝ) ≤ s.re) :
    ‖inducingEulerProduct chi s‖ ≤ (q : ℝ) ^ 2 := by
  rw [inducingEulerProduct]
  calc
    ‖∏ p ∈ q.primeFactors,
        (1 - chi.primitiveCharacter p * (p : ℂ) ^ (-s))‖ ≤
        ∏ p ∈ q.primeFactors,
          ‖1 - chi.primitiveCharacter p * (p : ℂ) ^ (-s)‖ :=
      Finset.norm_prod_le _ _
    _ ≤ ∏ p ∈ q.primeFactors, (p : ℝ) ^ 2 := by
      apply Finset.prod_le_prod₀
      · intro p hp
        positivity
      · intro p hp
        have hpPrime := Nat.prime_of_mem_primeFactors hp
        have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hpPrime.one_le
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpPrime.two_le
        have hpow : (p : ℝ) ^ (-s.re) ≤ (p : ℝ) := by
          calc
            (p : ℝ) ^ (-s.re) ≤ (p : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
            _ = (p : ℝ) := Real.rpow_one _
        calc
          ‖1 - chi.primitiveCharacter p * (p : ℂ) ^ (-s)‖ ≤
              1 + ‖chi.primitiveCharacter p * (p : ℂ) ^ (-s)‖ := by
            simpa using norm_sub_le (1 : ℂ)
              (chi.primitiveCharacter p * (p : ℂ) ^ (-s))
          _ = 1 + ‖chi.primitiveCharacter p‖ * (p : ℝ) ^ (-s.re) := by
            rw [norm_mul, Complex.norm_natCast_cpow_of_pos hpPrime.pos, neg_re]
          _ ≤ 1 + 1 * (p : ℝ) := by
            gcongr
            exact chi.primitiveCharacter.norm_le_one p
          _ ≤ (p : ℝ) ^ 2 := by nlinarith
    _ = (∏ p ∈ q.primeFactors, (p : ℝ)) ^ 2 :=
      Finset.prod_pow q.primeFactors 2 (fun p : ℕ => (p : ℝ))
    _ = ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) ^ 2 := by
      push_cast
      rfl
    _ ≤ (q : ℝ) ^ 2 := by
      gcongr
      exact_mod_cast Nat.le_of_dvd (NeZero.pos q)
        (Nat.prod_primeFactors_dvd q)

section DirichletLFunctionClosedStripGrowth

theorem exists_norm_primitiveLFunction_closedStrip_le_pow :
    ∃ A : ℕ, 12 ≤ A ∧
      ∀ (q : ℕ) [NeZero q], 1 < q →
        ∀ (chi : DirichletCharacter ℂ q), chi.IsPrimitive →
          ∀ s : ℂ, -(1 : ℝ) ≤ s.re → s.re ≤ 3 →
            ‖DirichletCharacter.LFunction chi s‖ ≤
              ((q : ℝ) * (|s.im| + 2)) ^ A := by
  obtain ⟨A, hA, hleft⟩ := exists_norm_LFunction_fixedStrip_le_pow
  refine ⟨A, hA, ?_⟩
  intro q _ hq chi hchi s hslo hshi
  let T : ℝ := |s.im| + 2
  let B : ℝ := (q : ℝ) * T
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ q := one_le_two.trans hq2
  have hT2 : (2 : ℝ) ≤ T := by
    dsimp [T]
    linarith [abs_nonneg s.im]
  have hB4 : (4 : ℝ) ≤ B := by
    dsimp [B]
    nlinarith
  have hB1 : (1 : ℝ) ≤ B := by linarith
  by_cases hleftCase : s.re ≤ (1 / 2 : ℝ)
  · exact hleft q hq chi hchi s (by linarith) hleftCase
  · have hhalf : (1 / 2 : ℝ) ≤ s.re := le_of_not_ge hleftCase
    by_cases hcentral : s.re ≤ 2
    · have hc := norm_LFunction_centralStrip_le hq chi hchi
          (sigma := s.re) (t := s.im) hhalf hcentral
      have hsarg : (((s.re : ℝ) : ℂ) + ((s.im : ℝ) : ℂ) * I) = s := by
        apply Complex.ext <;> simp
      rw [hsarg] at hc
      have hsqrt : Real.sqrt (q : ℝ) ≤ q :=
        Real.sqrt_le_self_iff.mpr (Or.inr hq1)
      have hlog : Real.log (q : ℝ) ≤ q :=
        (Real.log_le_sub_one_of_pos (by positivity)).trans
          (sub_le_self _ zero_le_one)
      have hcentralBound :
          2 * T * Real.sqrt (q : ℝ) * Real.log (q : ℝ) ≤ B ^ 2 := by
        calc
          2 * T * Real.sqrt (q : ℝ) * Real.log (q : ℝ) ≤
              2 * T * (q : ℝ) * (q : ℝ) := by gcongr
          _ ≤ ((q : ℝ) * T) ^ 2 := by nlinarith
          _ = B ^ 2 := rfl
      calc
        ‖DirichletCharacter.LFunction chi s‖ ≤
            2 * T * Real.sqrt (q : ℝ) * Real.log (q : ℝ) := by
          simpa [T] using hc
        _ ≤ B ^ 2 := hcentralBound
        _ ≤ B ^ A := pow_le_pow_right₀ hB1 (by omega)
    · have hfar : (2 : ℝ) ≤ s.re := le_of_not_ge hcentral
      have hf := norm_LFunction_farRight_le_three chi s hfar
      calc
        ‖DirichletCharacter.LFunction chi s‖ ≤ 3 := hf
        _ ≤ B ^ 1 := by simp; linarith
        _ ≤ B ^ A := pow_le_pow_right₀ hB1 (by omega)

end DirichletLFunctionClosedStripGrowth

theorem exists_norm_LFunction_closedStrip_le_pow :
    ∃ A : ℕ, 14 ≤ A ∧
      ∀ (q : ℕ) [NeZero q], 1 < q →
        ∀ (chi : DirichletCharacter ℂ q), chi ≠ 1 →
          ∀ s : ℂ, -(1 : ℝ) ≤ s.re → s.re ≤ 3 →
            ‖DirichletCharacter.LFunction chi s‖ ≤
              ((q : ℝ) * (|s.im| + 2)) ^ A := by
  obtain ⟨A, hA, hprimitive⟩ :=
    exists_norm_primitiveLFunction_closedStrip_le_pow
  refine ⟨A + 2, by omega, ?_⟩
  intro q _ hq chi hchi s hslo hshi
  let d := chi.conductor
  let : NeZero d := ⟨chi.conductor_ne_zero⟩
  have hd1 : 1 < d := by
    have hdne : d ≠ 1 := by
      intro hd
      apply hchi
      exact DirichletCharacter.eq_one_iff_conductor_eq_one.mpr hd
    have hd0 : d ≠ 0 := NeZero.ne d
    omega
  have hdq : d ≤ q :=
    Nat.le_of_dvd (NeZero.pos q) chi.conductor_dvd_level
  let T : ℝ := |s.im| + 2
  let B : ℝ := (q : ℝ) * T
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ q := one_le_two.trans hq2
  have hT2 : (2 : ℝ) ≤ T := by
    dsimp [T]
    linarith [abs_nonneg s.im]
  have hT0 : (0 : ℝ) ≤ T := zero_le_two.trans hT2
  have hB1 : (1 : ℝ) ≤ B := by
    dsimp [B]
    nlinarith
  have hprimitiveBound := hprimitive d hd1 chi.primitiveCharacter
    chi.primitiveCharacter_isPrimitive s hslo hshi
  have hbase : (d : ℝ) * T ≤ B := by
    dsimp [B]
    gcongr
  have hprimitiveBound' :
      ‖DirichletCharacter.LFunction chi.primitiveCharacter s‖ ≤ B ^ A :=
    hprimitiveBound.trans (by
      simpa [T] using
        pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg d) hT0) hbase A)
  have hEuler := norm_inducingEulerProduct_le_sq_of_neg_one_le_re chi hslo
  have hqB : (q : ℝ) ≤ B := by
    dsimp [B]
    nlinarith
  have hqSq : (q : ℝ) ^ 2 ≤ B ^ 2 := by gcongr
  rw [LFunction_eq_inducingPrimitive_mul_inducingEulerProduct chi (.inl hchi),
    norm_mul]
  calc
    ‖DirichletCharacter.LFunction chi.primitiveCharacter s‖ *
        ‖inducingEulerProduct chi s‖ ≤ B ^ A * B ^ 2 :=
      mul_le_mul hprimitiveBound' (hEuler.trans hqSq)
        (norm_nonneg _) (pow_nonneg (zero_le_one.trans hB1) A)
    _ = B ^ (A + 2) := by rw [pow_add]

end

section
open scoped ComplexOrder
open ArithmeticFunction

local instance {q₁ q : ℕ} [NeZero q₁] [NeZero q] : NeZero (Nat.lcm q₁ q) :=
  goldfeldLcmNeZero

noncomputable def goldfeldCoefficient
    {q1 q : ℕ}
    (chi1 : DirichletCharacter ℂ q1)
    (chi : DirichletCharacter ℂ q) : ArithmeticFunction ℂ :=
  ((ArithmeticFunction.zeta * toArithmeticFunction (chi1 ·)) *
      toArithmeticFunction (chi ·)) *
    toArithmeticFunction (DirichletCharacter.mul chi1 chi ·)

theorem goldfeldCrossLevelMul_apply
    {q1 q n : ℕ}
    (chi1 : DirichletCharacter ℂ q1)
    (chi : DirichletCharacter ℂ q) :
    DirichletCharacter.mul chi1 chi n = chi1 n * chi n := by
  by_cases h1 : Nat.Coprime n q1
  · by_cases h2 : Nat.Coprime n q
    · have hlcm : Nat.Coprime n (Nat.lcm q1 q) :=
        Nat.Coprime.of_dvd_right (Nat.lcm_dvd_mul q1 q) (h1.mul_right h2)
      change
        (chi1.changeLevel (Nat.dvd_lcm_left q1 q) *
          chi.changeLevel (Nat.dvd_lcm_right q1 q)) n = _
      rw [MulChar.mul_apply]
      have hInt : IsCoprime (n : ℤ) (Nat.lcm q1 q : ℤ) :=
        Nat.Coprime.isCoprime hlcm
      simpa using congrArg₂ (· * ·)
        (DirichletCharacter.changeLevel_eq_cast_of_dvd' chi1
          (Nat.dvd_lcm_left q1 q) hInt)
        (DirichletCharacter.changeLevel_eq_cast_of_dvd' chi
          (Nat.dvd_lcm_right q1 q) hInt)
    · have hlcm : ¬Nat.Coprime n (Nat.lcm q1 q) := fun h =>
        h2 (Nat.Coprime.of_dvd_right (Nat.dvd_lcm_right q1 q) h)
      have hpzero : DirichletCharacter.mul chi1 chi n = 0 :=
        MulChar.map_nonunit _ (by
          simpa [ZMod.isUnit_iff_coprime] using hlcm)
      have hzero : chi n = 0 :=
        MulChar.map_nonunit _ (by
          simpa [ZMod.isUnit_iff_coprime] using h2)
      rw [hpzero, hzero, mul_zero]
  · have hlcm : ¬Nat.Coprime n (Nat.lcm q1 q) := fun h =>
      h1 (Nat.Coprime.of_dvd_right (Nat.dvd_lcm_left q1 q) h)
    have hpzero : DirichletCharacter.mul chi1 chi n = 0 :=
      MulChar.map_nonunit _ (by
        simpa [ZMod.isUnit_iff_coprime] using hlcm)
    have hzero : chi1 n = 0 :=
      MulChar.map_nonunit _ (by
        simpa [ZMod.isUnit_iff_coprime] using h1)
    rw [hpzero, hzero, zero_mul]

theorem goldfeldCoefficient_one
    {q1 q : ℕ}
    (chi1 : DirichletCharacter ℂ q1)
    (chi : DirichletCharacter ℂ q) :
    goldfeldCoefficient chi1 chi 1 = 1 := by
  simp only [goldfeldCoefficient, ArithmeticFunction.mul_apply_one]
  simp [toArithmeticFunction]

end

section
open scoped ComplexOrder
open ArithmeticFunction

section GoldfeldCoefficient

local instance {q₁ q : ℕ} [NeZero q₁] [NeZero q] : NeZero (Nat.lcm q₁ q) :=
  goldfeldLcmNeZero
theorem characterAF_prime_pow
    {q p k : ℕ} (chi : DirichletCharacter ℂ q) (hp : p.Prime) :
    toArithmeticFunction (chi ·) (p ^ k) = (chi p) ^ k := by
  rw [← chi.apply_eq_toArithmeticFunction_apply (pow_ne_zero k hp.ne_zero)]
  simpa only [Nat.cast_pow] using map_pow chi (p : ZMod q) k

theorem productAF_prime_pow
    {q1 q p k : ℕ}
    (chi1 : DirichletCharacter ℂ q1) (chi : DirichletCharacter ℂ q)
    (hp : p.Prime) :
    toArithmeticFunction (DirichletCharacter.mul chi1 chi ·) (p ^ k) =
      (chi1 p * chi p) ^ k := by
  rw [characterAF_prime_pow _ hp, goldfeldCrossLevelMul_apply]

theorem zeta_prime_pow {p k : ℕ} (hp : p.Prime) :
    (ArithmeticFunction.zeta : ArithmeticFunction ℂ) (p ^ k) = 1 := by
  have hpow : p ^ k ≠ 0 := pow_ne_zero k hp.ne_zero
  simp only [ArithmeticFunction.natCoe_apply,
    ArithmeticFunction.zeta_apply_ne hpow, Nat.cast_one]

theorem mul_apply_prime_pow
    (f g : ArithmeticFunction ℂ) {p k : ℕ} (hp : p.Prime) :
    (f * g) (p ^ k) =
      ∑ i ∈ Finset.range (k + 1), f (p ^ i) * g (p ^ (k - i)) := by
  rw [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun x y => f x * g y),
    Nat.sum_divisors_prime_pow hp]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Nat.pow_div (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hp.pos]

theorem mul_apply_prime_pow_eq_left_of_right_unit
    (f g : ArithmeticFunction ℂ) {p k : ℕ} (hp : p.Prime)
    (hone : g 1 = 1) (hzero : ∀ j, 0 < j → g (p ^ j) = 0) :
    (f * g) (p ^ k) = f (p ^ k) := by
  rw [mul_apply_prime_pow f g hp]
  classical
  rw [Finset.sum_eq_single k]
  · simp [hone]
  · intro i hi hik
    have hik' : i < k :=
      (Nat.le_of_lt_succ (Finset.mem_range.mp hi)).lt_of_ne hik
    rw [hzero (k - i) (Nat.sub_pos_of_lt hik'), mul_zero]
  · simp

theorem mul_prime_pow_nonneg_of_local_eq
    (f g : ArithmeticFunction ℂ) {p k : ℕ} (hp : p.Prime)
    (hf : ∀ n, 0 ≤ f n) (hlocal : ∀ j, g (p ^ j) = f (p ^ j)) :
    0 ≤ (f * g) (p ^ k) := by
  rw [mul_apply_prime_pow f g hp]
  exact Finset.sum_nonneg fun i _ => by
    rw [hlocal]
    exact mul_nonneg (hf _) (hf _)

theorem goldfeldCoefficient_prime_pow_nonneg
    {q1 q p : ℕ}
    (chi1 : DirichletCharacter ℂ q1) (chi : DirichletCharacter ℂ q)
    (hsquare1 : chi1 ^ 2 = 1) (hsquare : chi ^ 2 = 1)
    (hp : p.Prime) (k : ℕ) :
    0 ≤ goldfeldCoefficient chi1 chi (p ^ k) := by
  let A := toArithmeticFunction (chi1 ·)
  let B := toArithmeticFunction (chi ·)
  let C := toArithmeticFunction (DirichletCharacter.mul chi1 chi ·)
  let Z : ArithmeticFunction ℂ := ArithmeticFunction.zeta
  have hA : ∀ j, A (p ^ j) = (chi1 p) ^ j := fun _ =>
    characterAF_prime_pow chi1 hp
  have hB : ∀ j, B (p ^ j) = (chi p) ^ j := fun _ =>
    characterAF_prime_pow chi hp
  have hC : ∀ j, C (p ^ j) = (chi1 p * chi p) ^ j := fun _ =>
    productAF_prime_pow chi1 chi hp
  have hZ : ∀ j, Z (p ^ j) = 1 := fun _ => zeta_prime_pow hp
  have hZA : ∀ n, 0 ≤ (Z * A) n := fun n => by
    simpa [Z, A, DirichletCharacter.zetaMul] using
      chi1.zetaMul_nonneg hsquare1 n
  have hZB : ∀ n, 0 ≤ (Z * B) n := fun n => by
    simpa [Z, B, DirichletCharacter.zetaMul] using
      chi.zetaMul_nonneg hsquare n
  rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hsquare1 p with ha | ha | ha
  · have hCunit : C 1 = 1 := by simpa using hC 0
    have hCzero : ∀ j, 0 < j → C (p ^ j) = 0 := by
      intro j hj
      rw [hC]
      simp [ha, zero_pow hj.ne']
    have hAC (j : ℕ) : (A * C) (p ^ j) = A (p ^ j) :=
      mul_apply_prime_pow_eq_left_of_right_unit A C hp hCunit hCzero
    have hACunit : (A * C) 1 = 1 := by
      calc
        (A * C) 1 = (A * C) (p ^ 0) := by simp
        _ = A (p ^ 0) := hAC 0
        _ = (chi1 p) ^ 0 := hA 0
        _ = 1 := by simp
    have hACzero : ∀ j, 0 < j → (A * C) (p ^ j) = 0 := by
      intro j hj
      rw [hAC, hA]
      simp [ha, zero_pow hj.ne']
    rw [goldfeldCoefficient]
    rw [show ((Z * A) * B) * C = (Z * B) * (A * C) by ac_rfl]
    rw [mul_apply_prime_pow_eq_left_of_right_unit (Z * B) (A * C)
      hp hACunit hACzero]
    exact hZB _
  · rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hsquare p with hb | hb | hb
    · have hBunit : B 1 = 1 := by simpa using hB 0
      have hBzero : ∀ j, 0 < j → B (p ^ j) = 0 := by
        intro j hj
        rw [hB]
        simp [hb, zero_pow hj.ne']
      have hCB (j : ℕ) : (C * B) (p ^ j) = C (p ^ j) :=
        mul_apply_prime_pow_eq_left_of_right_unit C B hp hBunit hBzero
      have hCBunit : (C * B) 1 = 1 := by
        calc
          (C * B) 1 = (C * B) (p ^ 0) := by simp
          _ = C (p ^ 0) := hCB 0
          _ = (chi1 p * chi p) ^ 0 := hC 0
          _ = 1 := by simp
      have hCBzero : ∀ j, 0 < j → (C * B) (p ^ j) = 0 := by
        intro j hj
        rw [hCB, hC]
        simp [hb, zero_pow hj.ne']
      rw [goldfeldCoefficient]
      rw [show ((Z * A) * B) * C = (Z * A) * (C * B) by ac_rfl]
      rw [mul_apply_prime_pow_eq_left_of_right_unit (Z * A) (C * B)
        hp hCBunit hCBzero]
      exact hZA _
    · have hpair (j : ℕ) : (B * C) (p ^ j) = (Z * A) (p ^ j) := by
        rw [mul_apply_prime_pow B C hp,
          mul_apply_prime_pow Z A hp]
        apply Finset.sum_congr rfl
        intro i hi
        rw [hB, hC, hZ, hA]
        simp [ha, hb]
      rw [goldfeldCoefficient]
      rw [show ((Z * A) * B) * C = (Z * A) * (B * C) by ac_rfl]
      exact mul_prime_pow_nonneg_of_local_eq (Z * A) (B * C) hp hZA hpair
    · have hpair (j : ℕ) : (A * C) (p ^ j) = (Z * B) (p ^ j) := by
        rw [mul_apply_prime_pow A C hp,
          mul_apply_prime_pow Z B hp]
        apply Finset.sum_congr rfl
        intro i hi
        rw [hA, hC, hZ, hB]
        simp [ha, hb]
      rw [goldfeldCoefficient]
      rw [show ((Z * A) * B) * C = (Z * B) * (A * C) by ac_rfl]
      exact mul_prime_pow_nonneg_of_local_eq (Z * B) (A * C) hp hZB hpair
  · rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hsquare p with hb | hb | hb
    · have hBunit : B 1 = 1 := by simpa using hB 0
      have hBzero : ∀ j, 0 < j → B (p ^ j) = 0 := by
        intro j hj
        rw [hB]
        simp [hb, zero_pow hj.ne']
      have hCB (j : ℕ) : (C * B) (p ^ j) = C (p ^ j) :=
        mul_apply_prime_pow_eq_left_of_right_unit C B hp hBunit hBzero
      have hCBunit : (C * B) 1 = 1 := by
        calc
          (C * B) 1 = (C * B) (p ^ 0) := by simp
          _ = C (p ^ 0) := hCB 0
          _ = (chi1 p * chi p) ^ 0 := hC 0
          _ = 1 := by simp
      have hCBzero : ∀ j, 0 < j → (C * B) (p ^ j) = 0 := by
        intro j hj
        rw [hCB, hC]
        simp [hb, zero_pow hj.ne']
      rw [goldfeldCoefficient]
      rw [show ((Z * A) * B) * C = (Z * A) * (C * B) by ac_rfl]
      rw [mul_apply_prime_pow_eq_left_of_right_unit (Z * A) (C * B)
        hp hCBunit hCBzero]
      exact hZA _
    · have hpair (j : ℕ) : (B * C) (p ^ j) = (Z * A) (p ^ j) := by
        rw [mul_apply_prime_pow B C hp,
          mul_apply_prime_pow Z A hp]
        apply Finset.sum_congr rfl
        intro i hi
        rw [hB, hC, hZ, hA]
        simp [ha, hb]
      rw [goldfeldCoefficient]
      rw [show ((Z * A) * B) * C = (Z * A) * (B * C) by ac_rfl]
      exact mul_prime_pow_nonneg_of_local_eq (Z * A) (B * C) hp hZA hpair
    · have hpair (j : ℕ) : (C * B) (p ^ j) = (Z * A) (p ^ j) := by
        rw [mul_apply_prime_pow C B hp,
          mul_apply_prime_pow Z A hp]
        apply Finset.sum_congr rfl
        intro i hi
        rw [hC, hB, hZ, hA]
        simp [ha, hb]
      rw [goldfeldCoefficient]
      rw [show ((Z * A) * B) * C = (Z * A) * (C * B) by ac_rfl]
      exact mul_prime_pow_nonneg_of_local_eq (Z * A) (C * B) hp hZA hpair

theorem goldfeldCoefficient_isMultiplicative
    {q1 q : ℕ}
    (chi1 : DirichletCharacter ℂ q1) (chi : DirichletCharacter ℂ q) :
    (goldfeldCoefficient chi1 chi).IsMultiplicative :=
  (((ArithmeticFunction.isMultiplicative_zeta.natCast.mul
    chi1.isMultiplicative_toArithmeticFunction).mul
      chi.isMultiplicative_toArithmeticFunction).mul
        (DirichletCharacter.mul chi1 chi).isMultiplicative_toArithmeticFunction)

theorem characterAF_LSeriesHasSum
    {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (toArithmeticFunction (chi ·)) s
      (DirichletCharacter.LFunction chi s) := by
  have hsummable : LSeriesSummable (toArithmeticFunction (chi ·)) s :=
    (LSeriesSummable_congr s fun hn =>
      chi.apply_eq_toArithmeticFunction_apply hn).mp
        (ZMod.LSeriesSummable_of_one_lt_re chi hs)
  rw [chi.LFunction_eq_LSeries hs,
    LSeries_congr (fun hn => chi.apply_eq_toArithmeticFunction_apply hn) s]
  exact hsummable.LSeriesHasSum

end GoldfeldCoefficient
end

section
open scoped ComplexOrder
open ArithmeticFunction

local instance {q₁ q : ℕ} [NeZero q₁] [NeZero q] : NeZero (Nat.lcm q₁ q) :=
  goldfeldLcmNeZero
theorem goldfeldCoefficient_nonneg
    {q1 q : ℕ}
    (chi1 : DirichletCharacter ℂ q1) (chi : DirichletCharacter ℂ q)
    (hsquare1 : chi1 ^ 2 = 1) (hsquare : chi ^ 2 = 1) (n : ℕ) :
    0 ≤ goldfeldCoefficient chi1 chi n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [(goldfeldCoefficient_isMultiplicative
      chi1 chi).multiplicative_factorization _ hn]
    exact Finset.prod_nonneg fun p hp =>
      goldfeldCoefficient_prime_pow_nonneg chi1 chi hsquare1 hsquare
        (Nat.prime_of_mem_primeFactors hp) _

theorem goldfeldCoefficient_LSeriesHasSum
    {q1 q : ℕ} [NeZero q1] [NeZero q]
    (chi1 : DirichletCharacter ℂ q1)
    (chi : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (goldfeldCoefficient chi1 chi) s
      (riemannZeta s * DirichletCharacter.LFunction chi1 s *
        DirichletCharacter.LFunction chi s *
          DirichletCharacter.LFunction
            (DirichletCharacter.mul chi1 chi) s) :=
  ArithmeticFunction.LSeriesHasSum_mul
    (ArithmeticFunction.LSeriesHasSum_mul
      (ArithmeticFunction.LSeriesHasSum_mul
        (ArithmeticFunction.LSeriesHasSum_zeta hs)
        (characterAF_LSeriesHasSum chi1 hs))
      (characterAF_LSeriesHasSum chi hs))
    (characterAF_LSeriesHasSum (DirichletCharacter.mul chi1 chi) hs)

end

section
open Complex

section GoldfeldMellinInversion

theorem cpow_neg_div_of_pos
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (s : ℂ) :
    ((x / y : ℝ) : ℂ) ^ (-s) =
      (x : ℂ) ^ (-s) * (y : ℂ) ^ s := by
  rw [cpow_div_of_pos hx hy, Complex.cpow_neg, Complex.cpow_neg,
    div_inv_eq_mul]

end GoldfeldMellinInversion

theorem smoothMellinLSeriesInversion
    (a : ℕ → ℂ) (ha0 : a 0 = 0)
    (phi : ℝ → ℂ) {alpha x : ℝ}
    (_halpha : 0 < alpha) (hx : 0 < x)
    (hsum : LSeriesSummable a (alpha : ℂ))
    (hphi : MellinConvergent phi (alpha : ℂ))
    (hphiVertical : VerticalIntegrable (mellin phi) alpha)
    (hphiContinuous : Continuous phi) :
    (∑' n : ℕ, a n * phi ((n : ℝ) / x)) =
      (((2 * Real.pi : ℝ) : ℂ)⁻¹) *
        ∫ t : ℝ,
          LSeries a ((alpha : ℂ) + t * I) *
            mellin phi ((alpha : ℂ) + t * I) *
            (x : ℂ) ^ ((alpha : ℂ) + t * I) := by
  let s : ℝ → ℂ := fun t => (alpha : ℂ) + t * I
  let phiLine : ℝ → ℂ := fun t => mellin phi (s t)
  let F : ℕ → ℝ → ℂ := fun n t =>
    LSeries.term a (s t) n * phiLine t * (x : ℂ) ^ (s t)
  let G : ℝ → ℂ := fun t =>
    LSeries a (s t) * phiLine t * (x : ℂ) ^ (s t)
  have hsContinuous : Continuous s := by
    fun_prop
  have hxPowContinuous : Continuous fun t : ℝ => (x : ℂ) ^ (s t) :=
    continuous_const.cpow hsContinuous fun _ =>
      Complex.ofReal_mem_slitPlane.mpr hx
  have htermContinuous (n : ℕ) :
      Continuous fun t : ℝ => LSeries.term a (s t) n := by
    rcases eq_or_ne n 0 with rfl | hn
    · simpa using (continuous_const : Continuous fun _ : ℝ => (0 : ℂ))
    · have hnReal : (0 : ℝ) < n := by
        exact_mod_cast Nat.pos_of_ne_zero hn
      have hpow : Continuous fun t : ℝ => (n : ℂ) ^ (s t) := by
        exact continuous_const.cpow hsContinuous fun _ => by
          simpa only [← Complex.ofReal_natCast] using
            Complex.ofReal_mem_slitPlane.mpr hnReal
      have hpowNe (t : ℝ) : (n : ℂ) ^ (s t) ≠ 0 :=
        Complex.cpow_ne_zero_iff.mpr <| Or.inl <| Nat.cast_ne_zero.mpr hn
      simp only [LSeries.term_of_ne_zero hn]
      exact continuous_const.div hpow hpowNe
  have hphiLineIntegrable : Integrable phiLine := by
    simpa [VerticalIntegrable, phiLine, s] using hphiVertical
  have hmultiplierContinuous (n : ℕ) : Continuous fun t : ℝ =>
      LSeries.term a (s t) n * (x : ℂ) ^ (s t) :=
    (htermContinuous n).mul hxPowContinuous
  have hmultiplierNorm (n : ℕ) (t : ℝ) :
      ‖LSeries.term a (s t) n * (x : ℂ) ^ (s t)‖ =
        ‖LSeries.term a (alpha : ℂ) n‖ * x ^ alpha := by
    rw [norm_mul, LSeries.norm_term_eq, LSeries.norm_term_eq,
      Complex.norm_cpow_eq_rpow_re_of_pos hx]
    simp [s]
  have hFIntegrable (n : ℕ) : Integrable (F n) := by
    have h := hphiLineIntegrable.mul_bdd
      (hmultiplierContinuous n).aestronglyMeasurable
      (ae_of_all _ fun t => (hmultiplierNorm n t).le)
    convert h using 1
    funext t
    simp only [F, phiLine]
    ring
  have hFNormIntegral (n : ℕ) :
      (∫ t : ℝ, ‖F n t‖) =
        ‖LSeries.term a (alpha : ℂ) n‖ * x ^ alpha *
          ∫ t : ℝ, ‖phiLine t‖ := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with t
    rw [show F n t = phiLine t *
        (LSeries.term a (s t) n * (x : ℂ) ^ (s t)) by
      simp only [F]
      ring]
    rw [norm_mul, hmultiplierNorm]
    ring
  have hFNormSummable : Summable fun n : ℕ => ∫ t : ℝ, ‖F n t‖ := by
    refine (hsum.norm.mul_right
      (x ^ alpha * ∫ t : ℝ, ‖phiLine t‖)).congr ?_
    intro n
    rw [hFNormIntegral]
    ring
  have hFHasSum (t : ℝ) : HasSum (fun n : ℕ => F n t) (G t) := by
    have hline : LSeriesSummable a (s t) :=
      hsum.of_re_le_re (by simp [s])
    have h := (hline.LSeriesHasSum.mul_right (phiLine t)).mul_right
      ((x : ℂ) ^ (s t))
    simpa [F, G] using h
  have hinterchange : HasSum (fun n : ℕ => ∫ t : ℝ, F n t)
      (∫ t : ℝ, G t) := by
    have h := hasSum_integral_of_summable_integral_norm hFIntegrable hFNormSummable
    rw [← integral_congr_ae
      (ae_of_all _ fun t => (hFHasSum t).tsum_eq)]
    exact h
  have hterm (n : ℕ) :
      (((2 * Real.pi : ℝ) : ℂ)⁻¹) * (∫ t : ℝ, F n t) =
        a n * phi ((n : ℝ) / x) := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [ha0, F]
    · have hnReal : (0 : ℝ) < n := by
        exact_mod_cast Nat.pos_of_ne_zero hn
      have hratio : 0 < (n : ℝ) / x := div_pos hnReal hx
      have hpoint (t : ℝ) : F n t =
          a n * (((n : ℝ) / x : ℝ) : ℂ) ^ (-(s t)) * phiLine t := by
        dsimp only [F]
        rw [LSeries.term_def₀ ha0, cpow_neg_div_of_pos hnReal hx]
        simp only [Complex.ofReal_natCast]
        ring
      have hintegral : (∫ t : ℝ, F n t) =
          a n * ∫ t : ℝ,
            (((n : ℝ) / x : ℝ) : ℂ) ^ (-(s t)) * phiLine t := by
        calc
          (∫ t : ℝ, F n t) = ∫ t : ℝ,
              a n * ((((n : ℝ) / x : ℝ) : ℂ) ^ (-(s t)) * phiLine t) := by
            apply integral_congr_ae
            exact ae_of_all _ fun t => by rw [hpoint]; ring
          _ = a n * ∫ t : ℝ,
              (((n : ℝ) / x : ℝ) : ℂ) ^ (-(s t)) * phiLine t :=
            MeasureTheory.integral_const_mul _ _
      have hinversion := mellinInv_mellin_eq alpha phi hratio hphi
        hphiVertical (hphiContinuous.continuousAt)
      have hinversion' :
          (((2 * Real.pi : ℝ) : ℂ)⁻¹) *
              (∫ t : ℝ,
                (((n : ℝ) / x : ℝ) : ℂ) ^ (-(s t)) * phiLine t) =
            phi ((n : ℝ) / x) := by
        simpa [mellinInv, s, phiLine, smul_eq_mul, div_eq_mul_inv,
          mul_comm] using hinversion
      rw [hintegral, ← mul_assoc, mul_comm _ (a n), mul_assoc,
        hinversion']
  have hscaled := hinterchange.mul_left (((2 * Real.pi : ℝ) : ℂ)⁻¹)
  have hsumSmoothed : HasSum (fun n : ℕ =>
      a n * phi ((n : ℝ) / x))
      ((((2 * Real.pi : ℝ) : ℂ)⁻¹) * ∫ t : ℝ, G t) :=
    hscaled.congr_fun fun n => (hterm n).symm
  simpa [G, phiLine, s] using hsumSmoothed.tsum_eq

end

section
open Complex Set
open scoped ContDiff

section GoldfeldPlateauMellin

noncomputable def goldfeldPlateauBump : ContDiffBump (1 / 2 : ℝ) :=
  ⟨1 / 2, 3 / 2, by norm_num, by norm_num⟩

end GoldfeldPlateauMellin

noncomputable def goldfeldPlateau : ℝ → ℝ := goldfeldPlateauBump

theorem goldfeldPlateau_contDiff : ContDiff ℝ ∞ goldfeldPlateau := by
  simpa [goldfeldPlateau] using
    (goldfeldPlateauBump.contDiff :
      ContDiff ℝ ∞ (goldfeldPlateauBump : ℝ → ℝ))

theorem goldfeldPlateau_range : Set.range goldfeldPlateau ⊆ Icc 0 1 := by
  rintro _ ⟨y, rfl⟩
  exact ⟨goldfeldPlateauBump.nonneg,
    goldfeldPlateauBump.le_one⟩

theorem goldfeldPlateau_nonneg (y : ℝ) : 0 ≤ goldfeldPlateau y :=
  (goldfeldPlateau_range ⟨y, rfl⟩).1

theorem goldfeldPlateau_le_one (y : ℝ) : goldfeldPlateau y ≤ 1 :=
  (goldfeldPlateau_range ⟨y, rfl⟩).2

theorem goldfeldPlateau_eq_one {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    goldfeldPlateau y = 1 := by
  apply goldfeldPlateauBump.one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq]
  simp only [goldfeldPlateauBump]
  rw [abs_le]
  constructor <;> linarith

theorem goldfeldPlateau_eq_zero {y : ℝ} (hy : 2 ≤ y) :
    goldfeldPlateau y = 0 := by
  apply goldfeldPlateauBump.zero_of_le_dist
  rw [Real.dist_eq]
  simp only [goldfeldPlateauBump]
  rw [abs_of_nonneg (by linarith : 0 ≤ y - 1 / 2)]
  linarith

theorem goldfeldPlateau_hasCompactSupport :
    HasCompactSupport goldfeldPlateau := by
  simpa [goldfeldPlateau] using goldfeldPlateauBump.hasCompactSupport

noncomputable def goldfeldPlateauDerivativeComplex : ℝ → ℂ :=
  fun y => ((deriv goldfeldPlateau) y : ℂ)

noncomputable def goldfeldMellinDerivativeWeight (y : ℝ) : ℂ :=
  (y : ℂ) * goldfeldPlateauDerivativeComplex y

theorem goldfeldPlateau_deriv_contDiff :
    ContDiff ℝ ∞ (deriv goldfeldPlateau) :=
  (contDiff_infty_iff_deriv.mp goldfeldPlateau_contDiff).2

theorem goldfeldPlateau_deriv_eq_zero_of_pos_of_lt_one
    {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    deriv goldfeldPlateau y = 0 := by
  have hconst : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 y := hasDerivAt_const y 1
  have h := hconst.congr_of_eventuallyEq
    (show (fun z : ℝ => goldfeldPlateau z) =ᶠ[𝓝 y] (fun _ => (1 : ℝ)) by
      filter_upwards [Ioo_mem_nhds hy0 hy1] with z hz
      exact goldfeldPlateau_eq_one hz.1.le hz.2.le)
  exact h.deriv

theorem goldfeldPlateau_deriv_eq_zero_of_two_lt
    {y : ℝ} (hy : 2 < y) : deriv goldfeldPlateau y = 0 := by
  have hconst : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 y := hasDerivAt_const y 0
  have h := hconst.congr_of_eventuallyEq
    (show (fun z : ℝ => goldfeldPlateau z) =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) by
      filter_upwards [Ioi_mem_nhds hy] with z hz
      exact goldfeldPlateau_eq_zero hz.le)
  exact h.deriv

noncomputable def goldfeldDerivativeMellin (s : ℂ) : ℂ :=
  mellin goldfeldPlateauDerivativeComplex (s + 1)

theorem goldfeldDerivativeMellin_eq_weight (s : ℂ) :
    goldfeldDerivativeMellin s = mellin goldfeldMellinDerivativeWeight s := by
  unfold goldfeldDerivativeMellin goldfeldMellinDerivativeWeight
  rw [← mellin_cpow_smul]
  simp only [Complex.cpow_one, smul_eq_mul]

noncomputable def goldfeldPlateauMellinContinuation (s : ℂ) : ℂ :=
  -goldfeldDerivativeMellin s / s

section GoldfeldPlateauMellin

noncomputable def goldfeldPlateauComplex : ℝ → ℂ :=
  fun y => goldfeldPlateau y

theorem goldfeldPlateauComplex_locallyIntegrable :
    LocallyIntegrableOn goldfeldPlateauComplex (Ioi (0 : ℝ)) := by
  apply (Complex.continuous_ofReal.comp goldfeldPlateau_contDiff.continuous).continuousOn
    |>.locallyIntegrableOn measurableSet_Ioi

theorem goldfeldPlateauComplex_isBigO_top :
    ∀ a : ℝ, goldfeldPlateauComplex =O[atTop] (fun x : ℝ => x ^ (-a)) := by
  intro a
  refine Filter.Eventually.isBigO ?_
  filter_upwards [eventually_gt_atTop (2 : ℝ)] with y hy
  change ‖(goldfeldPlateau y : ℂ)‖ ≤ _
  rw [goldfeldPlateau_eq_zero hy.le]
  simp only [Complex.ofReal_zero, norm_zero]
  exact Real.rpow_nonneg (by linarith) _

theorem goldfeldPlateauComplex_isBigO_zero :
    goldfeldPlateauComplex =O[nhdsWithin 0 (Ioi 0)]
      (fun _ : ℝ => (1 : ℝ)) := by
  refine Filter.Eventually.isBigO ?_
  filter_upwards [] with y
  change ‖(goldfeldPlateau y : ℂ)‖ ≤ 1
  calc
    ‖(goldfeldPlateau y : ℂ)‖ = |goldfeldPlateau y| := RCLike.norm_ofReal _
    _ = goldfeldPlateau y := abs_of_nonneg (goldfeldPlateau_nonneg y)
    _ ≤ 1 := goldfeldPlateau_le_one y

theorem goldfeldPlateau_deriv_hasCompactSupport :
    HasCompactSupport (deriv goldfeldPlateau) :=
  goldfeldPlateau_hasCompactSupport.deriv

theorem goldfeldPlateauDerivativeComplex_locallyIntegrable :
    LocallyIntegrableOn goldfeldPlateauDerivativeComplex (Ioi (0 : ℝ)) := by
  have hcont : Continuous (deriv goldfeldPlateau) :=
    goldfeldPlateau_contDiff.continuous_deriv (by norm_num)
  exact (Complex.continuous_ofReal.comp hcont).continuousOn.locallyIntegrableOn
    (μ := volume) measurableSet_Ioi

theorem goldfeldPlateauDerivativeComplex_isBigO_top :
    ∀ a : ℝ, goldfeldPlateauDerivativeComplex =O[atTop]
      (fun x : ℝ => x ^ (-a)) := by
  intro a
  refine Filter.Eventually.isBigO ?_
  filter_upwards [eventually_gt_atTop (2 : ℝ)] with y hy
  change ‖((deriv goldfeldPlateau) y : ℂ)‖ ≤ _
  rw [goldfeldPlateau_deriv_eq_zero_of_two_lt hy]
  simp only [Complex.ofReal_zero, norm_zero]
  exact Real.rpow_nonneg (by linarith) _

theorem goldfeldPlateauDerivativeComplex_isBigO_zero :
    ∀ b : ℝ, goldfeldPlateauDerivativeComplex =O[nhdsWithin 0 (Ioi 0)]
      (fun x : ℝ => x ^ (-b)) := by
  intro b
  refine Filter.Eventually.isBigO ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with y hy
  change ‖((deriv goldfeldPlateau) y : ℂ)‖ ≤ _
  rw [goldfeldPlateau_deriv_eq_zero_of_pos_of_lt_one hy.1 hy.2]
  simp only [Complex.ofReal_zero, norm_zero]
  exact Real.rpow_nonneg hy.1.le _

theorem goldfeldPlateauDerivativeComplex_mellin_differentiableAt
    (s : ℂ) :
    DifferentiableAt ℂ (mellin goldfeldPlateauDerivativeComplex) s := by
  refine mellin_differentiableAt_of_isBigO_rpow
    (a := s.re + 1) (b := s.re - 1)
    goldfeldPlateauDerivativeComplex_locallyIntegrable ?_ ?_ ?_ ?_
  · simpa using goldfeldPlateauDerivativeComplex_isBigO_top (s.re + 1)
  · linarith
  · simpa using goldfeldPlateauDerivativeComplex_isBigO_zero (s.re - 1)
  · linarith

theorem goldfeldDerivativeMellin_differentiableAt (s : ℂ) :
    DifferentiableAt ℂ goldfeldDerivativeMellin s :=
  (goldfeldPlateauDerivativeComplex_mellin_differentiableAt (s + 1)).comp s
    ((hasDerivAt_id' s).add_const 1).differentiableAt

theorem goldfeldDerivativeMellin_zero :
    goldfeldDerivativeMellin 0 = -1 := by
  unfold goldfeldDerivativeMellin
  rw [show (0 : ℂ) + 1 = 1 by norm_num]
  rw [mellin]
  simp only [sub_self, cpow_zero, one_smul]
  have h := goldfeldPlateau_hasCompactSupport.integral_Ioi_deriv_eq
    (goldfeldPlateau_contDiff.of_le (by norm_num)) (0 : ℝ)
  unfold goldfeldPlateauDerivativeComplex
  change (∫ t : ℝ in Ioi 0, ((deriv goldfeldPlateau t : ℝ) : ℂ)) = -1
  have hcast := (integral_ofReal (𝕜 := ℂ) (μ := volume.restrict (Ioi (0 : ℝ)))
    (f := fun t : ℝ => (deriv goldfeldPlateau) t))
  calc
    (∫ t : ℝ in Ioi 0, (((deriv goldfeldPlateau) t : ℝ) : ℂ)) =
        Complex.ofReal (∫ t : ℝ in Ioi 0, (deriv goldfeldPlateau) t) :=
          hcast
    _ = -Complex.ofReal (goldfeldPlateau 0) := by
      simpa using congrArg Complex.ofReal h
    _ = -1 := by
      rw [goldfeldPlateau_eq_one (by norm_num) (by norm_num)]
      norm_num

end GoldfeldPlateauMellin

noncomputable def goldfeldPlateauMellin (s : ℂ) : ℂ :=
  mellin goldfeldPlateauComplex s

theorem mellinConvergent_goldfeldPlateauComplex {s : ℂ} (hs : 0 < s.re) :
    MellinConvergent goldfeldPlateauComplex s := by
  refine mellinConvergent_of_isBigO_rpow (a := s.re + 1) (b := 0)
    goldfeldPlateauComplex_locallyIntegrable ?_ ?_ ?_ ?_
  · simpa using goldfeldPlateauComplex_isBigO_top (s.re + 1)
  · linarith
  · simpa using goldfeldPlateauComplex_isBigO_zero
  · linarith

theorem differentiable_goldfeldDerivativeMellin :
    Differentiable ℂ goldfeldDerivativeMellin :=
  fun s => goldfeldDerivativeMellin_differentiableAt s

theorem goldfeldPlateauMellinContinuation_eq_plateauMellin {s : ℂ} (hs : 0 < s.re) :
    goldfeldPlateauMellinContinuation s = goldfeldPlateauMellin s := by
  have hs0 : s ≠ 0 := by
    intro h
    subst s
    simp at hs
  let u : ℝ → ℂ := fun x => (x : ℂ) ^ s
  let v : ℝ → ℂ := goldfeldPlateauComplex
  let uD : ℝ → ℂ := fun x => s * (x : ℂ) ^ (s - 1)
  let vD : ℝ → ℂ := fun x => Complex.ofReal ((deriv goldfeldPlateau) x)
  have hu : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt u (uD x) x := by
    intro x hx
    exact hasDerivAt_ofReal_cpow_const hx.ne' hs0
  have hv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt v (vD x) x := by
    intro x hx
    exact (goldfeldPlateau_contDiff.differentiable (by simp)).differentiableAt
      |>.hasDerivAt.ofReal_comp
  have hvD_cont : Continuous vD :=
    Complex.continuous_ofReal.comp goldfeldPlateau_deriv_contDiff.continuous
  have hvD_compact : HasCompactSupport vD := by
    change HasCompactSupport (Complex.ofReal ∘ deriv goldfeldPlateau)
    exact goldfeldPlateau_deriv_hasCompactSupport.comp_left
      Complex.ofReal_zero
  have huvD : IntegrableOn (u * vD) (Ioi 0) := by
    apply Integrable.integrableOn
    exact ((Complex.continuous_ofReal_cpow_const hs).mul hvD_cont)
      |>.integrable_of_hasCompactSupport hvD_compact.mul_left
  have huDv : IntegrableOn (uD * v) (Ioi 0) := by
    have hm := mellinConvergent_goldfeldPlateauComplex hs
    rw [MellinConvergent] at hm
    change Integrable
      (fun x : ℝ => (s * (x : ℂ) ^ (s - 1)) * goldfeldPlateauComplex x)
      (volume.restrict (Ioi 0))
    simpa only [smul_eq_mul, mul_assoc] using hm.const_mul s
  have hzero : Tendsto (u * v) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hp : Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hc := (Complex.continuousAt_ofReal_cpow_const 0 s (Or.inl hs)).tendsto
      change Tendsto u (𝓝 0 ⊓ 𝓟 (Ioi 0)) (𝓝 0)
      simpa [u, Complex.zero_cpow hs0] using hc.mono_left inf_le_left
    have hv0 : Tendsto v (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have hphi0 : goldfeldPlateauComplex 0 = 1 := by
        change (goldfeldPlateau 0 : ℂ) = 1
        rw [goldfeldPlateau_eq_one (by norm_num) (by norm_num)]
        norm_num
      have hc : Tendsto goldfeldPlateauComplex (𝓝 (0 : ℝ))
          (𝓝 (goldfeldPlateauComplex 0)) :=
        (Complex.continuous_ofReal.comp goldfeldPlateau_contDiff.continuous)
          |>.continuousAt.tendsto
      change Tendsto v (𝓝 0 ⊓ 𝓟 (Ioi 0)) (𝓝 1)
      simpa [v, hphi0] using hc.mono_left inf_le_left
    change Tendsto (fun x => u x * v x) (𝓝[>] (0 : ℝ)) (𝓝 0)
    simpa using hp.mul hv0
  have hinfty : Tendsto (u * v) atTop (𝓝 0) := by
    have heq : u * v =ᶠ[atTop] 0 := by
      filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
      simp [Pi.mul_apply, v, goldfeldPlateauComplex,
        goldfeldPlateau_eq_zero hx]
    exact heq.tendsto
  have hibp := MeasureTheory.integral_Ioi_mul_deriv_eq_deriv_mul
    (a := 0) hu hv huvD huDv hzero hinfty
  have hweight : mellin goldfeldMellinDerivativeWeight s =
      ∫ x : ℝ in Ioi 0, u x * vD x := by
    rw [mellin]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    simp only [goldfeldMellinDerivativeWeight, goldfeldPlateauDerivativeComplex,
      u, vD, smul_eq_mul]
    have hpow : (x : ℂ) ^ (s - 1) * (x : ℂ) = (x : ℂ) ^ s := by
      calc
        (x : ℂ) ^ (s - 1) * (x : ℂ) =
            (x : ℂ) ^ (s - 1) * (x : ℂ) ^ (1 : ℂ) := by
              rw [Complex.cpow_one]
        _ = (x : ℂ) ^ ((s - 1) + 1) :=
          (Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hx.ne')).symm
        _ = (x : ℂ) ^ s := by rw [sub_add_cancel]
    rw [← mul_assoc, hpow]
  have hraw : ∫ x : ℝ in Ioi 0, uD x * v x =
      s * ∫ x : ℝ in Ioi 0,
        (x : ℂ) ^ (s - 1) * goldfeldPlateauComplex x := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    simp [uD, v, mul_assoc]
  rw [hraw] at hibp
  rw [goldfeldPlateauMellinContinuation, goldfeldDerivativeMellin_eq_weight, hweight,
    goldfeldPlateauMellin, mellin]
  simp only [smul_eq_mul, zero_sub, sub_zero] at hibp ⊢
  rw [hibp]
  field_simp [hs0]

theorem meromorphicOn_goldfeldPlateauMellinContinuation :
    MeromorphicOn goldfeldPlateauMellinContinuation Set.univ := by
  have hJ : AnalyticOnNhd ℂ goldfeldDerivativeMellin Set.univ :=
    Complex.analyticOnNhd_univ_iff_differentiable.mpr
      (fun s => goldfeldDerivativeMellin_differentiableAt s)
  have hneg : AnalyticOnNhd ℂ (fun s : ℂ => -goldfeldDerivativeMellin s) Set.univ :=
    hJ.neg
  exact hneg.meromorphicOn.div analyticOnNhd_id.meromorphicOn

theorem analyticAt_goldfeldPlateauMellinContinuation_of_ne_zero {s : ℂ} (hs : s ≠ 0) :
    AnalyticAt ℂ goldfeldPlateauMellinContinuation s := by
  have hJ : AnalyticOnNhd ℂ goldfeldDerivativeMellin Set.univ :=
    Complex.analyticOnNhd_univ_iff_differentiable.mpr
      (fun z => goldfeldDerivativeMellin_differentiableAt z)
  have hneg : AnalyticOnNhd ℂ (fun z : ℂ => -goldfeldDerivativeMellin z) {0}ᶜ :=
    hJ.neg.mono (by intro z hz; exact Set.mem_univ z)
  have hdiv : AnalyticOnNhd ℂ goldfeldPlateauMellinContinuation {0}ᶜ := by
    change AnalyticOnNhd ℂ (fun z : ℂ => -goldfeldDerivativeMellin z / z) {0}ᶜ
    exact hneg.div (analyticOnNhd_id.mono (by intro z hz; exact Set.mem_univ z))
      (fun z hz => hz)
  exact hdiv s (by simp [hs])

theorem tendsto_mul_goldfeldPlateauMellinContinuation_nhdsNE_zero :
    Tendsto (fun s => s * goldfeldPlateauMellinContinuation s) (𝓝[≠] 0) (𝓝 1) := by
  have hcont : Tendsto goldfeldDerivativeMellin (𝓝 0) (𝓝 (-(1 : ℂ))) := by
    have hc := (goldfeldDerivativeMellin_differentiableAt 0).continuousAt
    change Tendsto goldfeldDerivativeMellin (𝓝 0)
      (𝓝 (goldfeldDerivativeMellin 0)) at hc
    simpa only [goldfeldDerivativeMellin_zero] using hc
  have hpunct : Tendsto (fun s : ℂ => s * goldfeldPlateauMellinContinuation s)
      (𝓝[≠] 0) (𝓝 (1 : ℂ)) := by
    have heq : (fun s : ℂ => s * goldfeldPlateauMellinContinuation s) =ᶠ[𝓝[≠] 0]
        (fun s => -goldfeldDerivativeMellin s) := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      simp only [goldfeldPlateauMellinContinuation]
      calc
        s * (-goldfeldDerivativeMellin s / s) =
            (-goldfeldDerivativeMellin s) * s / s := by ring
        _ = -goldfeldDerivativeMellin s := mul_div_cancel_right₀ _ hs
    have hneg : Tendsto (fun s : ℂ => -goldfeldDerivativeMellin s)
        (𝓝[≠] 0) (𝓝 (1 : ℂ)) := by
      simpa using ((hcont.mono_left
        (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℂ) ≤ 𝓝 0)).neg)
    exact hneg.congr' heq.symm
  exact hpunct

structure GoldfeldMellinContinuationData where

  Phi : ℂ → ℂ
  agrees_on_right : ∀ {s : ℂ}, 0 < s.re → Phi s = goldfeldPlateauMellin s
  eq_plateauMellinContinuation : ∀ s, Phi s = goldfeldPlateauMellinContinuation s
  meromorphic : MeromorphicOn Phi Set.univ
  analytic_off_zero : ∀ {s : ℂ}, s ≠ 0 → AnalyticAt ℂ Phi s
  residue_one : Tendsto (fun s => s * Phi s) (𝓝[≠] 0) (𝓝 1)
  decay_on_neg_one : ∀ (A : ℕ), 1 ≤ A →
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ,
      ‖Phi ((-1 : ℂ) + t * I)‖ ≤ C / (1 + |t|) ^ A

noncomputable def goldfeldMellinContinuationDataOfDecay
    (hdecay : ∀ (A : ℕ), 1 ≤ A → ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ,
      ‖goldfeldPlateauMellinContinuation ((-1 : ℂ) + t * I)‖ ≤ C / (1 + |t|) ^ A) :
    GoldfeldMellinContinuationData :=
  { Phi := goldfeldPlateauMellinContinuation
    agrees_on_right := fun hs => goldfeldPlateauMellinContinuation_eq_plateauMellin hs
    eq_plateauMellinContinuation := fun _ => rfl
    meromorphic := meromorphicOn_goldfeldPlateauMellinContinuation
    analytic_off_zero := fun hs => analyticAt_goldfeldPlateauMellinContinuation_of_ne_zero hs
    residue_one := tendsto_mul_goldfeldPlateauMellinContinuation_nhdsNE_zero
    decay_on_neg_one := hdecay }

end

section
open Complex Set Real
open scoped ContDiff SchwartzMap FourierTransform

section GoldfeldPlateauMellinDecay

noncomputable def goldfeldLogKernel (u : ℝ) : ℂ :=
  (Real.exp u : ℂ) * goldfeldMellinDerivativeWeight (Real.exp (-u))

theorem goldfeldMellinDerivativeWeight_contDiff :
    ContDiff ℝ ∞ goldfeldMellinDerivativeWeight := by
  have hd : ContDiff ℝ ∞ goldfeldPlateauDerivativeComplex :=
    Complex.ofRealCLM.contDiff.comp goldfeldPlateau_deriv_contDiff
  unfold goldfeldMellinDerivativeWeight
  exact (Complex.ofRealCLM.contDiff.comp contDiff_id).mul hd

theorem goldfeldLogKernel_contDiff :
    ContDiff ℝ ∞ goldfeldLogKernel := by
  unfold goldfeldLogKernel
  exact (Complex.ofRealCLM.contDiff.comp contDiff_id.exp).mul
    (goldfeldMellinDerivativeWeight_contDiff.comp contDiff_id.neg.exp)

theorem goldfeldLogKernel_eq_zero_of_pos {u : ℝ} (hu : 0 < u) :
    goldfeldLogKernel u = 0 := by
  have harg : 0 < Real.exp (-u) := Real.exp_pos _
  have hlt : Real.exp (-u) < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith
  have hd := goldfeldPlateau_deriv_eq_zero_of_pos_of_lt_one harg hlt
  simp [goldfeldLogKernel, goldfeldMellinDerivativeWeight,
    goldfeldPlateauDerivativeComplex, hd]

theorem goldfeldLogKernel_eq_zero_of_lt_neg_log_two
    {u : ℝ} (hu : u < -Real.log 2) : goldfeldLogKernel u = 0 := by
  have harg : 0 < Real.exp (-u) := Real.exp_pos _
  have hlog : Real.log 2 < -u := by linarith
  have hgt : 2 < Real.exp (-u) := by
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    exact (Real.exp_lt_exp).2 hlog
  have hd := goldfeldPlateau_deriv_eq_zero_of_two_lt hgt
  simp [goldfeldLogKernel, goldfeldMellinDerivativeWeight,
    goldfeldPlateauDerivativeComplex, hd]

theorem goldfeldLogKernel_support_subset :
    Function.support goldfeldLogKernel ⊆ Icc (-Real.log 2) 0 := by
  refine Function.support_subset_iff'.2 fun u hu => ?_
  simp only [mem_Icc, not_and_or, not_le] at hu
  exact hu.elim
    (goldfeldLogKernel_eq_zero_of_lt_neg_log_two)
    (goldfeldLogKernel_eq_zero_of_pos)

theorem goldfeldLogKernel_hasCompactSupport :
    HasCompactSupport goldfeldLogKernel := by
  apply HasCompactSupport.of_support_subset_isCompact (K := Icc (-Real.log 2) 0)
    isCompact_Icc
  exact goldfeldLogKernel_support_subset

noncomputable def goldfeldLogKernelSchwartz : 𝓢(ℝ, ℂ) :=
  goldfeldLogKernel_hasCompactSupport.toSchwartzMap
    goldfeldLogKernel_contDiff

theorem goldfeldDerivativeMellin_on_neg_one (t : ℝ) :
    goldfeldDerivativeMellin ((-1 : ℂ) + t * I) =
      𝓕 goldfeldLogKernelSchwartz (t / (2 * π)) := by
  calc
    goldfeldDerivativeMellin ((-1 : ℂ) + t * I) =
        mellin goldfeldMellinDerivativeWeight ((-1 : ℂ) + t * I) :=
      goldfeldDerivativeMellin_eq_weight _
    _ = 𝓕 (fun u : ℝ =>
        Real.exp (-((-1 : ℂ) + t * I).re * u) •
          goldfeldMellinDerivativeWeight (Real.exp (-u)))
        (((-1 : ℂ) + t * I).im / (2 * π)) :=
      mellin_eq_fourier goldfeldMellinDerivativeWeight
    _ = 𝓕 goldfeldLogKernelSchwartz (t / (2 * π)) := by
      norm_num
      rw [SchwartzMap.fourier_coe]
      apply congrArg (fun f : ℝ → ℂ => 𝓕 f (t / (2 * π)))
      funext u
      simp [goldfeldLogKernelSchwartz,
        goldfeldLogKernel]

theorem schwartz_pointwise_bound (f : 𝓢(ℝ, ℂ)) (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ,
      ‖(f : ℝ → ℂ) x‖ ≤ C / (1 + |x|) ^ A := by
  obtain ⟨C, hC, hbound⟩ := f.decay A 0
  obtain ⟨C0, hC0, hbound0⟩ := f.decay 0 0
  refine ⟨max (C * 2 ^ A) (C0 * 2 ^ A), by positivity, ?_⟩
  intro x
  by_cases hx : 1 ≤ |x|
  · have hpow : (1 + |x|) ^ A ≤ (2 * |x|) ^ A := by
      apply pow_le_pow_left₀ (by positivity) _ _
      linarith
    have hprod := hbound x
    simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hprod
    have hxpos : 0 < |x| := lt_of_lt_of_le (by norm_num) hx
    have hnorm : ‖(f : ℝ → ℂ) x‖ ≤ C / |x| ^ A := by
      apply (le_div_iff₀ (pow_pos hxpos A)).2
      simpa [mul_comm] using hprod
    calc
      ‖(f : ℝ → ℂ) x‖ ≤ C / |x| ^ A := hnorm
      _ ≤ (C * 2 ^ A) / (1 + |x|) ^ A := by
        apply (div_le_div_iff₀ (pow_pos hxpos A) (by positivity)).2
        calc
          C * (1 + |x|) ^ A ≤ C * (2 * |x|) ^ A :=
            mul_le_mul_of_nonneg_left hpow hC.le
          _ = (C * 2 ^ A) * |x| ^ A := by rw [mul_pow]; ring
      _ ≤ max (C * 2 ^ A) (C0 * 2 ^ A) / (1 + |x|) ^ A := by
        apply (div_le_div_iff₀ (by positivity) (by positivity)).2
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · have hx' : |x| < 1 := lt_of_not_ge hx
    have h0 := hbound0 x
    have h0' : ‖(f : ℝ → ℂ) x‖ ≤ C0 := by
      simpa [norm_iteratedFDeriv_zero] using h0
    have hsmall : C0 ≤ C0 * 2 ^ A / (1 + |x|) ^ A := by
      have hden : (1 + |x|) ^ A ≤ 2 ^ A := by
        apply pow_le_pow_left₀ (by positivity) _ _
        linarith
      have hdenpos : 0 < (1 + |x|) ^ A := by positivity
      apply (le_div_iff₀ hdenpos).2
      exact mul_le_mul_of_nonneg_left hden hC0.le
    have hmax : C0 * 2 ^ A / (1 + |x|) ^ A ≤
        max (C * 2 ^ A) (C0 * 2 ^ A) / (1 + |x|) ^ A := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    calc
      ‖(f : ℝ → ℂ) x‖ ≤ C0 := h0'
      _ ≤ C0 * 2 ^ A / (1 + |x|) ^ A := hsmall
      _ ≤ max (C * 2 ^ A) (C0 * 2 ^ A) / (1 + |x|) ^ A := hmax

end GoldfeldPlateauMellinDecay

theorem goldfeldPlateauMellinContinuation_decay_on_neg_one (A : ℕ) (_hA : 1 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ,
      ‖goldfeldPlateauMellinContinuation ((-1 : ℂ) + t * I)‖ ≤ C / (1 + |t|) ^ A := by
  obtain ⟨C, hC, hpoint⟩ :=
    schwartz_pointwise_bound
      (𝓕 goldfeldLogKernelSchwartz) A
  refine ⟨C * (2 * π) ^ A, by positivity, ?_⟩
  intro t
  have hs : ((-1 : ℂ) + t * I) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    norm_num at this
  have hnorms : 1 ≤ ‖(-1 : ℂ) + t * I‖ := by
    have h := Complex.abs_re_le_norm ((-1 : ℂ) + t * I)
    norm_num at h ⊢
    exact h
  rw [goldfeldPlateauMellinContinuation, norm_div, norm_neg]
  calc
    ‖goldfeldDerivativeMellin ((-1 : ℂ) + t * I)‖ /
        ‖(-1 : ℂ) + t * I‖ ≤
      ‖goldfeldDerivativeMellin ((-1 : ℂ) + t * I)‖ :=
        (div_le_self (norm_nonneg _) hnorms)
    _ = ‖𝓕 goldfeldLogKernelSchwartz (t / (2 * π))‖ := by
      rw [goldfeldDerivativeMellin_on_neg_one]
    _ ≤ C / (1 + |t / (2 * π)|) ^ A := hpoint _
    _ ≤ C * (2 * π) ^ A / (1 + |t|) ^ A := by
      have hpi : 0 < (2 * π : ℝ) := by positivity
      have hpi1 : (1 : ℝ) ≤ 2 * π := by
        nlinarith [two_le_pi]
      rw [abs_div, abs_of_pos hpi]
      have hscale : 1 + |t| ≤ (2 * π) * (1 + |t| / (2 * π)) := by
        rw [mul_add, mul_div_cancel₀ _ (ne_of_gt hpi)]
        nlinarith
      have hpowscale : (1 + |t|) ^ A ≤
          ((2 * π) * (1 + |t| / (2 * π))) ^ A :=
        pow_le_pow_left₀ (by positivity) hscale A
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      calc
        C * (1 + |t|) ^ A ≤
            C * ((2 * π) ^ A * (1 + |t| / (2 * π)) ^ A) := by
          apply mul_le_mul_of_nonneg_left _ hC.le
          simpa [mul_pow] using hpowscale
        _ = (C * (2 * π) ^ A) * (1 + |t| / (2 * π)) ^ A := by ring

noncomputable def goldfeldMellinContinuationData :
    GoldfeldMellinContinuationData :=
  goldfeldMellinContinuationDataOfDecay
    goldfeldPlateauMellinContinuation_decay_on_neg_one

end

section
open Complex Set Real
open scoped ContDiff SchwartzMap FourierTransform

section GoldfeldMellinPositiveLine

noncomputable def goldfeldPositiveLineKernel
    (alpha u : ℝ) : ℂ :=
  (Real.exp (-alpha * u) : ℂ) *
    goldfeldMellinDerivativeWeight (Real.exp (-u))

theorem goldfeldPositiveLineKernel_contDiff (alpha : ℝ) :
    ContDiff ℝ ∞ (goldfeldPositiveLineKernel alpha) := by
  unfold goldfeldPositiveLineKernel
  exact (Complex.ofRealCLM.contDiff.comp
    (contDiff_const.mul contDiff_id).exp).mul
      (goldfeldMellinDerivativeWeight_contDiff.comp
        contDiff_id.neg.exp)

theorem goldfeldPositiveLineKernel_eq_zero_of_pos
    (alpha : ℝ) {u : ℝ} (hu : 0 < u) :
    goldfeldPositiveLineKernel alpha u = 0 := by
  have harg : 0 < Real.exp (-u) := Real.exp_pos _
  have hlt : Real.exp (-u) < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith
  have hd := goldfeldPlateau_deriv_eq_zero_of_pos_of_lt_one harg hlt
  simp [goldfeldPositiveLineKernel, goldfeldMellinDerivativeWeight,
    goldfeldPlateauDerivativeComplex, hd]

theorem goldfeldPositiveLineKernel_eq_zero_of_lt_neg_log_two
    (alpha : ℝ) {u : ℝ} (hu : u < -Real.log 2) :
    goldfeldPositiveLineKernel alpha u = 0 := by
  have harg : 0 < Real.exp (-u) := Real.exp_pos _
  have hlog : Real.log 2 < -u := by linarith
  have hgt : 2 < Real.exp (-u) := by
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    exact (Real.exp_lt_exp).2 hlog
  have hd := goldfeldPlateau_deriv_eq_zero_of_two_lt hgt
  simp [goldfeldPositiveLineKernel, goldfeldMellinDerivativeWeight,
    goldfeldPlateauDerivativeComplex, hd]

theorem goldfeldPositiveLineKernel_support_subset (alpha : ℝ) :
    Function.support (goldfeldPositiveLineKernel alpha) ⊆
      Icc (-Real.log 2) 0 := by
  refine Function.support_subset_iff'.2 fun u hu => ?_
  simp only [mem_Icc, not_and_or, not_le] at hu
  exact hu.elim
    (goldfeldPositiveLineKernel_eq_zero_of_lt_neg_log_two alpha)
    (goldfeldPositiveLineKernel_eq_zero_of_pos alpha)

theorem goldfeldPositiveLineKernel_hasCompactSupport (alpha : ℝ) :
    HasCompactSupport (goldfeldPositiveLineKernel alpha) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (K := Icc (-Real.log 2) 0) isCompact_Icc
  exact goldfeldPositiveLineKernel_support_subset alpha

noncomputable def goldfeldPositiveLineKernelSchwartz
    (alpha : ℝ) : 𝓢(ℝ, ℂ) :=
  (goldfeldPositiveLineKernel_hasCompactSupport alpha).toSchwartzMap
    (goldfeldPositiveLineKernel_contDiff alpha)

theorem goldfeldDerivativeMellin_on_positiveLine
    (alpha t : ℝ) :
    goldfeldDerivativeMellin ((alpha : ℂ) + t * I) =
      𝓕 (goldfeldPositiveLineKernelSchwartz alpha) (t / (2 * π)) := by
  calc
    goldfeldDerivativeMellin ((alpha : ℂ) + t * I) =
        mellin goldfeldMellinDerivativeWeight ((alpha : ℂ) + t * I) :=
      goldfeldDerivativeMellin_eq_weight _
    _ = 𝓕 (fun u : ℝ =>
        Real.exp (-((alpha : ℂ) + t * I).re * u) •
          goldfeldMellinDerivativeWeight (Real.exp (-u)))
        (((alpha : ℂ) + t * I).im / (2 * π)) :=
      mellin_eq_fourier goldfeldMellinDerivativeWeight
    _ = 𝓕 (goldfeldPositiveLineKernelSchwartz alpha) (t / (2 * π)) := by
      norm_num
      rw [SchwartzMap.fourier_coe]
      apply congrArg (fun f : ℝ → ℂ => 𝓕 f (t / (2 * π)))
      funext u
      simp [goldfeldPositiveLineKernelSchwartz,
        goldfeldPositiveLineKernel]

end GoldfeldMellinPositiveLine

theorem verticalIntegrable_goldfeldPlateauMellin
    {alpha : ℝ} (halpha : 0 < alpha) :
    VerticalIntegrable goldfeldPlateauMellin alpha := by
  let fourierLine : ℝ → ℂ := fun t =>
    𝓕 (goldfeldPositiveLineKernelSchwartz alpha) (t / (2 * π))
  let z : ℝ → ℂ := fun t => (alpha : ℂ) + t * I
  let invFactor : ℝ → ℂ := fun t => -(z t)⁻¹
  have hfourier : Integrable fourierLine := by
    have h := (𝓕 (goldfeldPositiveLineKernelSchwartz alpha)).integrable
      |>.comp_mul_right'
        (show (2 * π : ℝ)⁻¹ ≠ 0 by positivity)
    simpa [fourierLine, div_eq_mul_inv] using h
  have hzContinuous : Continuous z := by
    fun_prop
  have hzNe (t : ℝ) : z t ≠ 0 := by
    intro ht
    exact halpha.ne' (by simpa [z] using congrArg Complex.re ht)
  have hinvContinuous : Continuous invFactor :=
    (hzContinuous.inv₀ hzNe).neg
  have hzNorm (t : ℝ) : alpha ≤ ‖z t‖ := by
    have h := Complex.abs_re_le_norm (z t)
    simpa [z, abs_of_pos halpha] using h
  have hinvBound : ∀ᵐ t : ℝ, ‖invFactor t‖ ≤ alpha⁻¹ :=
    ae_of_all _ fun t => by
      change ‖-(z t)⁻¹‖ ≤ alpha⁻¹
      rw [norm_neg, norm_inv]
      exact (inv_le_inv₀ (halpha.trans_le (hzNorm t)) halpha).2 (hzNorm t)
  have hproduct : Integrable fun t => fourierLine t * invFactor t :=
    hfourier.mul_bdd hinvContinuous.aestronglyMeasurable hinvBound
  rw [VerticalIntegrable]
  refine hproduct.congr (ae_of_all _ fun t => ?_)
  have hraw : goldfeldPlateauMellin (z t) = fourierLine t * invFactor t := by
    rw [← goldfeldPlateauMellinContinuation_eq_plateauMellin (by simp [z, halpha])]
    rw [goldfeldPlateauMellinContinuation,
      goldfeldDerivativeMellin_on_positiveLine alpha t]
    simp only [fourierLine, invFactor, div_eq_mul_inv]
    ring
  simpa [z] using hraw.symm

end

section
open Complex

local instance {q₁ q : ℕ} [NeZero q₁] [NeZero q] : NeZero (Nat.lcm q₁ q) :=
  goldfeldLcmNeZero

noncomputable def goldfeldFourFactorLFunction
    {q1 q : ℕ} [NeZero q1] [NeZero q]
    (chi1 : DirichletCharacter ℂ q1)
    (chi : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  riemannZeta s * DirichletCharacter.LFunction chi1 s *
    DirichletCharacter.LFunction chi s *
      DirichletCharacter.LFunction (DirichletCharacter.mul chi1 chi) s

noncomputable def goldfeldBetaCoefficient
    {q1 q : ℕ}
    (chi1 : DirichletCharacter ℂ q1)
    (chi : DirichletCharacter ℂ q)
    (beta : ℝ) (n : ℕ) : ℂ :=
  LSeries.term (goldfeldCoefficient chi1 chi) (beta : ℂ) n

end

section
open Complex

section GoldfeldSmoothedSum

local instance {q₁ q : ℕ} [NeZero q₁] [NeZero q] : NeZero (Nat.lcm q₁ q) :=
  goldfeldLcmNeZero
theorem goldfeldBetaCoefficient_term
    {q1 q : ℕ}
    (chi1 : DirichletCharacter ℂ q1)
    (chi : DirichletCharacter ℂ q)
    (beta : ℝ) (s : ℂ) (n : ℕ) :
    LSeries.term (goldfeldBetaCoefficient chi1 chi beta) s n =
      LSeries.term (goldfeldCoefficient chi1 chi)
        (s + (beta : ℂ)) n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp only [goldfeldBetaCoefficient, LSeries.term_of_ne_zero hn]
    rw [Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hn)]
    field_simp

end GoldfeldSmoothedSum
end

section
open Complex

local instance {q₁ q : ℕ} [NeZero q₁] [NeZero q] : NeZero (Nat.lcm q₁ q) :=
  goldfeldLcmNeZero
theorem goldfeldBetaCoefficient_LSeriesHasSum
    {q1 q : ℕ} [NeZero q1] [NeZero q]
    (chi1 : DirichletCharacter ℂ q1)
    (chi : DirichletCharacter ℂ q)
    (beta : ℝ) {s : ℂ}
    (hs : 1 < (s + (beta : ℂ)).re) :
    LSeriesHasSum (goldfeldBetaCoefficient chi1 chi beta) s
      (goldfeldFourFactorLFunction chi1 chi (s + (beta : ℂ))) := by
  have h := goldfeldCoefficient_LSeriesHasSum chi1 chi hs
  change HasSum (LSeries.term (goldfeldBetaCoefficient chi1 chi beta) s) _
  simpa [goldfeldFourFactorLFunction] using
    h.congr_fun (goldfeldBetaCoefficient_term chi1 chi beta s)

noncomputable def goldfeldSmoothedSum
    {q1 q : ℕ}
    (chi1 : DirichletCharacter ℂ q1)
    (chi : DirichletCharacter ℂ q)
    (beta x : ℝ) : ℂ :=
  ∑' n : ℕ,
    goldfeldBetaCoefficient chi1 chi beta n *
      (goldfeldPlateau ((n : ℝ) / x) : ℂ)

noncomputable def goldfeldContourIntegrand
    {q1 q : ℕ} [NeZero q1] [NeZero q]
    (chi1 : DirichletCharacter ℂ q1)
    (chi : DirichletCharacter ℂ q)
    (beta x : ℝ) (s : ℂ) : ℂ :=
  goldfeldFourFactorLFunction chi1 chi (s + (beta : ℂ)) *
    goldfeldMellinContinuationData.Phi s * (x : ℂ) ^ s

noncomputable def goldfeldVerticalIntegral
    {q1 q : ℕ} [NeZero q1] [NeZero q]
    (chi1 : DirichletCharacter ℂ q1)
    (chi : DirichletCharacter ℂ q)
    (beta x alpha : ℝ) : ℂ :=
  (((2 * Real.pi : ℝ) : ℂ)⁻¹) *
    ∫ t : ℝ,
      goldfeldContourIntegrand chi1 chi beta x
        ((alpha : ℂ) + t * I)

theorem goldfeldSmoothedSum_eq_verticalIntegral_two
    {q1 q : ℕ} [NeZero q1] [NeZero q]
    (chi1 : DirichletCharacter ℂ q1)
    (chi : DirichletCharacter ℂ q)
    {beta x : ℝ} (hbeta : -1 < beta) (hx : 1 ≤ x) :
    goldfeldSmoothedSum chi1 chi beta x =
      goldfeldVerticalIntegral chi1 chi beta x 2 := by
  have hxpos : 0 < x := zero_lt_one.trans_le hx
  have hsum : LSeriesSummable
      (goldfeldBetaCoefficient chi1 chi beta) (2 : ℂ) := by
    apply (goldfeldBetaCoefficient_LSeriesHasSum
      chi1 chi beta (s := (2 : ℂ)) ?_).LSeriesSummable
    norm_num
    linarith
  have hinversion := smoothMellinLSeriesInversion
    (goldfeldBetaCoefficient chi1 chi beta) (by simp [goldfeldBetaCoefficient])
    (fun y : ℝ => (goldfeldPlateau y : ℂ))
    (alpha := 2) (x := x) (by norm_num) hxpos hsum
    (mellinConvergent_goldfeldPlateauComplex (by norm_num))
    (verticalIntegrable_goldfeldPlateauMellin (by norm_num))
    (Complex.continuous_ofReal.comp goldfeldPlateau_contDiff.continuous)
  rw [goldfeldSmoothedSum, goldfeldVerticalIntegral]
  calc
    (∑' n : ℕ,
        goldfeldBetaCoefficient chi1 chi beta n *
          (goldfeldPlateau ((n : ℝ) / x) : ℂ)) =
        (((2 * Real.pi : ℝ) : ℂ)⁻¹) *
          ∫ t : ℝ,
            LSeries (goldfeldBetaCoefficient chi1 chi beta)
                ((2 : ℂ) + t * I) *
              goldfeldPlateauMellin ((2 : ℂ) + t * I) *
              (x : ℂ) ^ ((2 : ℂ) + t * I) := hinversion
    _ = (((2 * Real.pi : ℝ) : ℂ)⁻¹) *
          ∫ t : ℝ,
            goldfeldContourIntegrand chi1 chi beta x
              ((2 : ℂ) + t * I) := by
      congr 1
      apply integral_congr_ae
      filter_upwards [] with t
      have hs : 1 < (((2 : ℂ) + t * I) + (beta : ℂ)).re := by
        norm_num
        linarith
      have hseries := (goldfeldBetaCoefficient_LSeriesHasSum
        chi1 chi beta (s := (2 : ℂ) + t * I) hs).LSeries_eq
      have hphi := goldfeldMellinContinuationData.agrees_on_right
        (s := (2 : ℂ) + t * I) (by norm_num)
      rw [hseries, ← hphi]
      rfl

end

section
open Complex Set

theorem exists_norm_riemannZeta₁_closedStrip_le_pow :
    ∃ E : ℕ, 1 ≤ E ∧
      ∀ z : ℂ, -(1 : ℝ) ≤ z.re → z.re ≤ 3 →
        ‖riemannZeta₁ z‖ ≤ (|z.im| + 2) ^ E := by
  obtain ⟨E, hE, hsphere⟩ :=
    exists_nat_norm_riemannZeta₁_radiusFourSphere_le
  refine ⟨E, hE, ?_⟩
  intro z hzlo hzhi
  let c : ℂ := (2 : ℂ) + z.im * I
  have hzmem : z ∈ closedBall c 4 := by
    rw [mem_closedBall, Complex.dist_eq]
    have heq : z - c = ((z.re - 2 : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [c]
    rw [heq, norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  apply Complex.norm_le_of_forall_mem_frontier_norm_le
    (U := ball c 4) Metric.isBounded_ball
    differentiable_riemannZeta₁.diffContOnCl
    (C := (|z.im| + 2) ^ E)
  · intro w hw
    rw [frontier_ball c (by norm_num)] at hw
    exact hsphere z.im w (by simpa [c] using hw)
  · rw [closure_ball c (by norm_num)]
    exact hzmem

theorem exists_norm_riemannZeta_closedStrip_le_pow :
    ∃ E : ℕ, 1 ≤ E ∧
      ∀ z : ℂ, -(1 : ℝ) ≤ z.re → z.re ≤ 3 → 1 ≤ |z.im| →
        ‖riemannZeta z‖ ≤ (|z.im| + 2) ^ E := by
  obtain ⟨E, hE, hzetaOne⟩ :=
    exists_norm_riemannZeta₁_closedStrip_le_pow
  refine ⟨E, hE, ?_⟩
  intro z hzlo hzhi hzim
  have hz1 : z ≠ 1 := by
    intro h
    subst z
    norm_num at hzim
  have hsub : (1 : ℝ) ≤ ‖z - 1‖ := by
    have him := Complex.abs_im_le_norm (z - 1)
    simp only [sub_im, one_im, sub_zero] at him
    exact hzim.trans him
  have hinv : ‖(z - 1)⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    exact inv_le_one₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hz1)) |>.2 hsub
  rw [riemannZeta_eq_inv_sub_mul hz1, norm_mul]
  calc
    ‖(z - 1)⁻¹‖ * ‖riemannZeta₁ z‖ ≤ 1 * ‖riemannZeta₁ z‖ :=
      mul_le_mul_of_nonneg_right hinv (norm_nonneg _)
    _ ≤ (|z.im| + 2) ^ E := by simpa using hzetaOne z hzlo hzhi

end

section
open Complex

local instance {q₁ q : ℕ} [NeZero q₁] [NeZero q] : NeZero (Nat.lcm q₁ q) :=
  goldfeldLcmNeZero
theorem exists_norm_goldfeldFourFactorLFunction_closedStrip_le_pow :
    ∃ A : ℕ, 57 ≤ A ∧
      ∀ (q1 q : ℕ) [NeZero q1] [NeZero q],
        1 < q1 → q1 ≤ q →
        ∀ (chi1 : DirichletCharacter ℂ q1)
          (chi : DirichletCharacter ℂ q),
          chi1 ≠ 1 → chi ≠ 1 →
          DirichletCharacter.mul chi1 chi ≠ 1 →
          ∀ (beta : ℝ) (s : ℂ),
            0 ≤ beta → beta ≤ 1 →
            -(1 : ℝ) ≤ s.re → s.re ≤ 2 → 1 ≤ |s.im| →
            ‖goldfeldFourFactorLFunction chi1 chi
                (s + (beta : ℂ))‖ ≤
              ((q : ℝ) * (|s.im| + 2)) ^ A := by
  obtain ⟨L, hLexp, hL⟩ := exists_norm_LFunction_closedStrip_le_pow
  obtain ⟨E, hEexp, hZeta⟩ := exists_norm_riemannZeta_closedStrip_le_pow
  refine ⟨E + 4 * L, by omega, ?_⟩
  intro q1 q _ _ hq1 hq1q chi1 chi hchi1 hchi hcross beta s
    hbeta0 hbeta1 hslo hshi hheight
  have hq : 1 < q := hq1.trans_le hq1q
  let w : ℂ := s + (beta : ℂ)
  let T : ℝ := |s.im| + 2
  let B : ℝ := (q : ℝ) * T
  have hwre : w.re = s.re + beta := by simp [w]
  have hwim : w.im = s.im := by simp [w]
  have hwlo : -(1 : ℝ) ≤ w.re := by rw [hwre]; linarith
  have hwhi : w.re ≤ 3 := by rw [hwre]; linarith
  have hwheight : 1 ≤ |w.im| := by simpa [hwim] using hheight
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq1r : (1 : ℝ) ≤ q := one_le_two.trans hq2
  have hq0 : (0 : ℝ) ≤ q := zero_le_one.trans hq1r
  have hT3 : (3 : ℝ) ≤ T := by
    dsimp [T]
    linarith
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hT0 : (0 : ℝ) ≤ T := zero_le_one.trans hT1
  have hB1 : (1 : ℝ) ≤ B := by
    dsimp [B]
    nlinarith
  have hq1qReal : (q1 : ℝ) ≤ q := by exact_mod_cast hq1q
  have hZetaBound : ‖riemannZeta w‖ ≤ B ^ E := by
    have hz := hZeta w hwlo hwhi hwheight
    have hTB : T ≤ B := by
      dsimp [B]
      nlinarith
    exact hz.trans (by
      simpa [T, hwim] using pow_le_pow_left₀ hT0 hTB E)
  have hchar (d : ℕ) [NeZero d] (hd : 1 < d)
      (psi : DirichletCharacter ℂ d) (hpsi : psi ≠ 1)
      (k : ℕ) (hk : k ≠ 0) (hdq : (d : ℝ) ≤ (q : ℝ) ^ k) :
      ‖DirichletCharacter.LFunction psi w‖ ≤ B ^ (k * L) := by
    have hbase : (d : ℝ) * (|w.im| + 2) ≤ B ^ k := by
      simpa only [B, T, hwim, mul_pow] using
        mul_le_mul hdq (le_self_pow₀ hT1 hk) hT0 (pow_nonneg hq0 k)
    exact (hL d hd psi hpsi w hwlo hwhi).trans (by
      simpa only [pow_mul] using pow_le_pow_left₀ (by positivity) hbase L)
  have hchi1Bound : ‖DirichletCharacter.LFunction chi1 w‖ ≤ B ^ L := by
    simpa only [one_mul] using hchar q1 hq1 chi1 hchi1 1 one_ne_zero
      (by simpa only [pow_one] using hq1qReal)
  have hchiBound : ‖DirichletCharacter.LFunction chi w‖ ≤ B ^ L := by
    simpa [B, T, hwim] using hL q hq chi hchi w hwlo hwhi
  let m := Nat.lcm q1 q
  have hmpos : 0 < m := Nat.lcm_pos (NeZero.pos q1) (NeZero.pos q)
  let : NeZero m := ⟨hmpos.ne'⟩
  have hm1 : 1 < m := hq.trans_le
    (Nat.le_of_dvd hmpos (Nat.dvd_lcm_right q1 q))
  have hmqqReal : (m : ℝ) ≤ (q : ℝ) ^ 2 := by
    exact_mod_cast (show m ≤ q ^ 2 from by
      simpa only [pow_two] using
        (Nat.lcm_le_mul (NeZero.pos q1) (NeZero.pos q)).trans
          (Nat.mul_le_mul_right q hq1q))
  have hcrossBound :
      ‖DirichletCharacter.LFunction (DirichletCharacter.mul chi1 chi) w‖ ≤
        B ^ (2 * L) :=
    hchar m hm1 (DirichletCharacter.mul chi1 chi) hcross 2 two_ne_zero hmqqReal
  rw [goldfeldFourFactorLFunction, norm_mul, norm_mul, norm_mul]
  calc
    ‖riemannZeta w‖ * ‖DirichletCharacter.LFunction chi1 w‖ *
          ‖DirichletCharacter.LFunction chi w‖ *
        ‖DirichletCharacter.LFunction
            (DirichletCharacter.mul chi1 chi) w‖ ≤
      B ^ E * B ^ L * B ^ L * B ^ (2 * L) := by gcongr
    _ = B ^ (E + 4 * L) := by ring

end

section
open Complex

local instance {q₁ q : ℕ} [NeZero q₁] [NeZero q] : NeZero (Nat.lcm q₁ q) :=
  goldfeldLcmNeZero
theorem exists_norm_goldfeldFourFactorLFunction_leftLine_le_pow :
    ∃ A : ℕ, 57 ≤ A ∧
      ∀ (q1 q : ℕ) [NeZero q1] [NeZero q],
        1 < q1 → q1 ≤ q →
        ∀ (chi1 : DirichletCharacter ℂ q1)
          (chi : DirichletCharacter ℂ q),
          chi1 ≠ 1 → chi ≠ 1 →
          DirichletCharacter.mul chi1 chi ≠ 1 →
          ∀ (beta t : ℝ),
            0 ≤ beta → beta ≤ 1 →
            ‖goldfeldFourFactorLFunction chi1 chi
                (((-1 : ℂ) + t * I) + (beta : ℂ))‖ ≤
              ((q : ℝ) * (|t| + 2)) ^ A := by
  obtain ⟨L, hLexp, hL⟩ := exists_norm_LFunction_closedStrip_le_pow
  obtain ⟨E, hEexp, hZetaOne⟩ :=
    exists_norm_riemannZeta₁_closedStrip_le_pow
  refine ⟨E + 4 * L, by omega, ?_⟩
  intro q1 q _ _ hq1 hq1q chi1 chi hchi1 hchi hcross
    beta t hbeta0 hbeta1
  let w : ℂ := ((-1 : ℂ) + t * I) + (beta : ℂ)
  let T : ℝ := |t| + 2
  let B : ℝ := (q : ℝ) * T
  have hwre : w.re = -1 + beta := by simp [w]
  have hwim : w.im = t := by simp [w]
  have hwlo : -(1 : ℝ) ≤ w.re := by rw [hwre]; linarith
  have hwhi : w.re ≤ 3 := by rw [hwre]; linarith
  have hq : 1 < q := hq1.trans_le hq1q
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq1r : (1 : ℝ) ≤ q := one_le_two.trans hq2
  have hq0 : (0 : ℝ) ≤ q := zero_le_one.trans hq1r
  have hT2 : (2 : ℝ) ≤ T := by
    dsimp [T]
    linarith [abs_nonneg t]
  have hT1 : (1 : ℝ) ≤ T := one_le_two.trans hT2
  have hT0 : (0 : ℝ) ≤ T := zero_le_one.trans hT1
  have hB1 : (1 : ℝ) ≤ B := by
    dsimp [B]
    nlinarith
  have hwOne : w ≠ 1 := by
    intro h
    have hre := congrArg Complex.re h
    rw [hwre] at hre
    norm_num at hre
    linarith
  have hwSubNorm : (1 : ℝ) ≤ ‖w - 1‖ := by
    have hre : (w - 1).re ≤ -1 := by
      simp only [sub_re, one_re]
      rw [hwre]
      linarith
    have habs : (1 : ℝ) ≤ |(w - 1).re| := by
      rw [abs_of_nonpos (hre.trans (by norm_num))]
      linarith
    exact habs.trans (Complex.abs_re_le_norm (w - 1))
  have hZetaInv : ‖(w - 1)⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    exact (inv_le_one₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hwOne))).2 hwSubNorm
  have hZetaBound : ‖riemannZeta w‖ ≤ B ^ E := by
    have hregular := hZetaOne w hwlo hwhi
    have hTB : T ≤ B := by
      dsimp [B]
      nlinarith
    rw [riemannZeta_eq_inv_sub_mul hwOne, norm_mul]
    calc
      ‖(w - 1)⁻¹‖ * ‖riemannZeta₁ w‖ ≤
          1 * ‖riemannZeta₁ w‖ :=
        mul_le_mul_of_nonneg_right hZetaInv (norm_nonneg _)
      _ ≤ T ^ E := by simpa [T, hwim] using hregular
      _ ≤ B ^ E := pow_le_pow_left₀ hT0 hTB E
  have hq1qReal : (q1 : ℝ) ≤ q := by exact_mod_cast hq1q
  have hchar (d : ℕ) [NeZero d] (hd : 1 < d)
      (psi : DirichletCharacter ℂ d) (hpsi : psi ≠ 1)
      (k : ℕ) (hk : k ≠ 0) (hdq : (d : ℝ) ≤ (q : ℝ) ^ k) :
      ‖DirichletCharacter.LFunction psi w‖ ≤ B ^ (k * L) := by
    have hbase : (d : ℝ) * (|w.im| + 2) ≤ B ^ k := by
      simpa only [B, T, hwim, mul_pow] using
        mul_le_mul hdq (le_self_pow₀ hT1 hk) hT0 (pow_nonneg hq0 k)
    exact (hL d hd psi hpsi w hwlo hwhi).trans (by
      simpa only [pow_mul] using pow_le_pow_left₀ (by positivity) hbase L)
  have hchi1Bound : ‖DirichletCharacter.LFunction chi1 w‖ ≤ B ^ L := by
    simpa only [one_mul] using hchar q1 hq1 chi1 hchi1 1 one_ne_zero
      (by simpa only [pow_one] using hq1qReal)
  have hchiBound : ‖DirichletCharacter.LFunction chi w‖ ≤ B ^ L := by
    simpa [B, T, hwim] using hL q hq chi hchi w hwlo hwhi
  let m := Nat.lcm q1 q
  have hmpos : 0 < m := Nat.lcm_pos (NeZero.pos q1) (NeZero.pos q)
  let : NeZero m := ⟨hmpos.ne'⟩
  have hm1 : 1 < m := hq.trans_le
    (Nat.le_of_dvd hmpos (Nat.dvd_lcm_right q1 q))
  have hmqqReal : (m : ℝ) ≤ (q : ℝ) ^ 2 := by
    exact_mod_cast (show m ≤ q ^ 2 from by
      simpa only [pow_two] using
        (Nat.lcm_le_mul (NeZero.pos q1) (NeZero.pos q)).trans
          (Nat.mul_le_mul_right q hq1q))
  have hcrossBound :
      ‖DirichletCharacter.LFunction (DirichletCharacter.mul chi1 chi) w‖ ≤
        B ^ (2 * L) :=
    hchar m hm1 (DirichletCharacter.mul chi1 chi) hcross 2 two_ne_zero hmqqReal
  rw [goldfeldFourFactorLFunction, norm_mul, norm_mul, norm_mul]
  calc
    ‖riemannZeta w‖ * ‖DirichletCharacter.LFunction chi1 w‖ *
          ‖DirichletCharacter.LFunction chi w‖ *
        ‖DirichletCharacter.LFunction
            (DirichletCharacter.mul chi1 chi) w‖ ≤
      B ^ E * B ^ L * B ^ L * B ^ (2 * L) := by gcongr
    _ = B ^ (E + 4 * L) := by ring

end

section
open Complex

section GoldfeldLeftLineBounds

local instance {q₁ q : ℕ} [NeZero q₁] [NeZero q] : NeZero (Nat.lcm q₁ q) :=
  goldfeldLcmNeZero
theorem goldfeld_leftLine_decay_product_le
    {q u x C : ℝ} {A : ℕ}
    (hq : 0 ≤ q) (hu : 0 ≤ u) (hx : 0 < x) (hC : 0 ≤ C) :
    (q * (u + 2)) ^ A * (C / (1 + u) ^ (A + 2)) * x⁻¹ ≤
      (C * (2 : ℝ) ^ A) * q ^ A /
        (x * (1 + u) ^ 2) := by
  have hbase : u + 2 ≤ 2 * (1 + u) := by linarith
  have hpow : (u + 2) ^ A ≤ (2 * (1 + u)) ^ A :=
    pow_le_pow_left₀ (by linarith) hbase A
  have hqpow : 0 ≤ q ^ A := pow_nonneg hq A
  have hprod :
      q ^ A * (u + 2) ^ A * (C / (1 + u) ^ (A + 2)) * x⁻¹ ≤
        q ^ A * (2 * (1 + u)) ^ A *
          (C / (1 + u) ^ (A + 2)) * x⁻¹ := by
    gcongr
  calc
    (q * (u + 2)) ^ A * (C / (1 + u) ^ (A + 2)) * x⁻¹ =
        q ^ A * (u + 2) ^ A *
          (C / (1 + u) ^ (A + 2)) * x⁻¹ := by rw [mul_pow]
    _ ≤ q ^ A * (2 * (1 + u)) ^ A *
          (C / (1 + u) ^ (A + 2)) * x⁻¹ := hprod
    _ = (C * (2 : ℝ) ^ A) * q ^ A /
          (x * (1 + u) ^ 2) := by
      rw [mul_pow]
      field_simp
      ring

end GoldfeldLeftLineBounds
end

section
open Complex

local instance {q₁ q : ℕ} [NeZero q₁] [NeZero q] : NeZero (Nat.lcm q₁ q) :=
  goldfeldLcmNeZero
theorem exists_norm_goldfeldContourIntegrand_leftLine_le :
    ∃ A : ℕ, 57 ≤ A ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (q1 q : ℕ) [NeZero q1] [NeZero q],
        1 < q1 → q1 ≤ q →
        ∀ (chi1 : DirichletCharacter ℂ q1)
          (chi : DirichletCharacter ℂ q),
          chi1 ≠ 1 → chi ≠ 1 →
          DirichletCharacter.mul chi1 chi ≠ 1 →
          ∀ (beta x t : ℝ),
            0 ≤ beta → beta ≤ 1 → 1 ≤ x →
            ‖goldfeldContourIntegrand chi1 chi beta x
                ((-1 : ℂ) + t * I)‖ ≤
              C * (q : ℝ) ^ A / (x * (1 + |t|) ^ 2) := by
  obtain ⟨A, hA, hF⟩ :=
    exists_norm_goldfeldFourFactorLFunction_leftLine_le_pow
  obtain ⟨Cphi, hCphi, hPhi⟩ :=
    goldfeldMellinContinuationData.decay_on_neg_one (A + 2) (by omega)
  let C : ℝ := Cphi * (2 : ℝ) ^ A
  have hC : 0 < C := by
    dsimp [C]
    positivity
  refine ⟨A, hA, C, hC, ?_⟩
  intro q1 q _ _ hq1 hq1q chi1 chi hchi1 hchi hcross
    beta x t hbeta0 hbeta1 hx
  have hxpos : 0 < x := zero_lt_one.trans_le hx
  have hq0 : (0 : ℝ) ≤ q := by positivity
  have hF' := hF q1 q hq1 hq1q chi1 chi hchi1 hchi hcross
    beta t hbeta0 hbeta1
  have hPhi' := hPhi t
  have hxpow : ‖(x : ℂ) ^ ((-1 : ℂ) + t * I)‖ = x⁻¹ := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hxpos]
    simp [Real.rpow_neg_one]
  rw [goldfeldContourIntegrand, norm_mul, norm_mul, hxpow]
  calc
    ‖goldfeldFourFactorLFunction chi1 chi
          (((-1 : ℂ) + t * I) + (beta : ℂ))‖ *
        ‖goldfeldMellinContinuationData.Phi ((-1 : ℂ) + t * I)‖ * x⁻¹ ≤
      ((q : ℝ) * (|t| + 2)) ^ A *
        (Cphi / (1 + |t|) ^ (A + 2)) * x⁻¹ := by gcongr
    _ ≤ (Cphi * (2 : ℝ) ^ A) * (q : ℝ) ^ A /
          (x * (1 + |t|) ^ 2) :=
      goldfeld_leftLine_decay_product_le hq0 (abs_nonneg t)
        hxpos hCphi.le
    _ = C * (q : ℝ) ^ A / (x * (1 + |t|) ^ 2) := by rfl

end

section
open Complex

section GoldfeldLeftLineIntegral

local instance {q₁ q : ℕ} [NeZero q₁] [NeZero q] : NeZero (Nat.lcm q₁ q) :=
  goldfeldLcmNeZero
theorem continuous_goldfeldContourIntegrand_leftLine
    {q1 q : ℕ} [NeZero q1] [NeZero q]
    {chi1 : DirichletCharacter ℂ q1}
    {chi : DirichletCharacter ℂ q}
    (hchi1 : chi1 ≠ 1) (hchi : chi ≠ 1)
    (hcross : DirichletCharacter.mul chi1 chi ≠ 1)
    {beta x : ℝ} (hbeta1 : beta ≤ 1) (hx : 0 < x) :
    Continuous (fun t : ℝ =>
      goldfeldContourIntegrand chi1 chi beta x
        ((-1 : ℂ) + t * I)) := by
  let s : ℝ → ℂ := fun t => (-1 : ℂ) + t * I
  have hs : Continuous s := by fun_prop
  have hs0 (t : ℝ) : s t ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp [s] at hre
  have hshift : Continuous (fun t : ℝ => s t + (beta : ℂ)) :=
    hs.add continuous_const
  have hshiftOne (t : ℝ) : s t + (beta : ℂ) ≠ 1 := by
    intro h
    have hre := congrArg Complex.re h
    simp [s] at hre
    linarith
  have hzeta : Continuous (fun t : ℝ =>
      riemannZeta (s t + (beta : ℂ))) := by
    rw [continuous_iff_continuousAt]
    intro t
    have hcomp :=
      (differentiableAt_riemannZeta (hshiftOne t)).continuousAt.comp
        (f := fun u : ℝ => s u + (beta : ℂ)) hshift.continuousAt
    simpa [Function.comp_def] using hcomp
  have hLchi1 : Continuous (fun t : ℝ =>
      DirichletCharacter.LFunction chi1 (s t + (beta : ℂ))) :=
    (DirichletCharacter.differentiable_LFunction hchi1).continuous.comp
      hshift
  have hLchi : Continuous (fun t : ℝ =>
      DirichletCharacter.LFunction chi (s t + (beta : ℂ))) :=
    (DirichletCharacter.differentiable_LFunction hchi).continuous.comp
      hshift
  have hLcross : Continuous (fun t : ℝ =>
      DirichletCharacter.LFunction (DirichletCharacter.mul chi1 chi)
        (s t + (beta : ℂ))) :=
    (DirichletCharacter.differentiable_LFunction hcross).continuous.comp
      hshift
  have hPhi : Continuous (fun t : ℝ =>
      goldfeldMellinContinuationData.Phi (s t)) := by
    rw [continuous_iff_continuousAt]
    intro t
    simpa [Function.comp_def] using
      (goldfeldMellinContinuationData.analytic_off_zero
        (hs0 t)).continuousAt.comp hs.continuousAt
  have hxpow : Continuous (fun t : ℝ => (x : ℂ) ^ s t) :=
    continuous_const.cpow hs fun _ => Complex.ofReal_mem_slitPlane.mpr hx
  have hproduct :=
    (((((hzeta.mul hLchi1).mul hLchi).mul hLcross).mul hPhi).mul hxpow)
  convert hproduct using 1
  ext t
  simp [s, goldfeldContourIntegrand, goldfeldFourFactorLFunction]

theorem goldfeld_leftLine_source_envelope_le_cauchy
    {q A : ℕ} {C x t y : ℝ}
    (hC : 0 ≤ C) (hx : 0 < x)
    (hy : y ≤ C * (q : ℝ) ^ A / (x * (1 + |t|) ^ 2)) :
    y ≤ (C * (q : ℝ) ^ A / x) * (1 + t ^ 2)⁻¹ := by
  let K : ℝ := C * (q : ℝ) ^ A / x
  have hK : 0 ≤ K := by
    dsimp [K]
    positivity
  have hden : 1 + t ^ 2 ≤ (1 + |t|) ^ 2 := by
    nlinarith [sq_abs t, abs_nonneg t]
  have hinv : ((1 + |t|) ^ 2)⁻¹ ≤ (1 + t ^ 2)⁻¹ :=
    (inv_le_inv₀ (by positivity) (by positivity)).2 hden
  calc
    y ≤ C * (q : ℝ) ^ A / (x * (1 + |t|) ^ 2) := hy
    _ = K * ((1 + |t|) ^ 2)⁻¹ := by
      dsimp [K]
      field_simp
    _ ≤ K * (1 + t ^ 2)⁻¹ :=
      mul_le_mul_of_nonneg_left hinv hK

end GoldfeldLeftLineIntegral
end

section
open Complex

local instance {q₁ q : ℕ} [NeZero q₁] [NeZero q] : NeZero (Nat.lcm q₁ q) :=
  goldfeldLcmNeZero
theorem goldfeldContourIntegrand_leftLine_verticalIntegrable
    {q1 q : ℕ} [NeZero q1] [NeZero q]
    (hq1 : 1 < q1) (hq1q : q1 ≤ q)
    (chi1 : DirichletCharacter ℂ q1)
    (chi : DirichletCharacter ℂ q)
    (hchi1 : chi1 ≠ 1) (hchi : chi ≠ 1)
    (hcross : DirichletCharacter.mul chi1 chi ≠ 1)
    {beta x : ℝ} (hbeta0 : 0 ≤ beta) (hbeta1 : beta ≤ 1)
    (hx : 1 ≤ x) :
    VerticalIntegrable
      (goldfeldContourIntegrand chi1 chi beta x) (-1) := by
  obtain ⟨A, _hA, C, hC, hpoint⟩ :=
    exists_norm_goldfeldContourIntegrand_leftLine_le
  let K : ℝ := C * (q : ℝ) ^ A / x
  have hmajor : Integrable (fun t : ℝ => K * (1 + t ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.const_mul K
  have hcontinuous := continuous_goldfeldContourIntegrand_leftLine
    hchi1 hchi hcross hbeta1 (zero_lt_one.trans_le hx)
  rw [VerticalIntegrable]
  refine hmajor.mono' ?_ ?_
  · simpa using hcontinuous.aestronglyMeasurable
  · filter_upwards [] with t
    have hp := hpoint q1 q hq1 hq1q chi1 chi hchi1 hchi hcross
      beta x t hbeta0 hbeta1 hx
    have hcauchy := goldfeld_leftLine_source_envelope_le_cauchy
      hC.le (zero_lt_one.trans_le hx) hp
    simpa [K] using hcauchy

theorem exists_norm_goldfeldVerticalIntegral_neg_one_le :
    ∃ A : ℕ, 57 ≤ A ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (q1 q : ℕ) [NeZero q1] [NeZero q],
        1 < q1 → q1 ≤ q →
        ∀ (chi1 : DirichletCharacter ℂ q1)
          (chi : DirichletCharacter ℂ q),
          chi1 ≠ 1 → chi ≠ 1 →
          DirichletCharacter.mul chi1 chi ≠ 1 →
          ∀ (beta x : ℝ),
            0 ≤ beta → beta ≤ 1 → 1 ≤ x →
            ‖goldfeldVerticalIntegral chi1 chi beta x (-1)‖ ≤
              C * (q : ℝ) ^ A / x := by
  obtain ⟨A, hA, C0, hC0, hpoint⟩ :=
    exists_norm_goldfeldContourIntegrand_leftLine_le
  let C : ℝ := C0 * Real.pi
  have hC : 0 < C := by
    dsimp [C]
    positivity
  refine ⟨A, hA, C, hC, ?_⟩
  intro q1 q _ _ hq1 hq1q chi1 chi hchi1 hchi hcross
    beta x hbeta0 hbeta1 hx
  let f : ℝ → ℂ := fun t =>
    goldfeldContourIntegrand chi1 chi beta x
      (((-1 : ℝ) : ℂ) + t * I)
  let K : ℝ := C0 * (q : ℝ) ^ A / x
  have hvertical := goldfeldContourIntegrand_leftLine_verticalIntegrable
    hq1 hq1q chi1 chi hchi1 hchi hcross hbeta0 hbeta1 hx
  have hraw : Integrable f := by
    simpa [VerticalIntegrable, f] using hvertical
  have hmajor : Integrable (fun t : ℝ => K * (1 + t ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.const_mul K
  have hmajorPoint : ∀ t : ℝ, ‖f t‖ ≤ K * (1 + t ^ 2)⁻¹ := by
    intro t
    have hp := hpoint q1 q hq1 hq1q chi1 chi hchi1 hchi hcross
      beta x t hbeta0 hbeta1 hx
    have hcauchy := goldfeld_leftLine_source_envelope_le_cauchy
      hC0.le (zero_lt_one.trans_le hx) hp
    simpa [f, K] using hcauchy
  have hnormIntegral : ‖∫ t : ℝ, f t‖ ≤ K * Real.pi := by
    calc
      ‖∫ t : ℝ, f t‖ ≤ ∫ t : ℝ, ‖f t‖ :=
        norm_integral_le_integral_norm f
      _ ≤ ∫ t : ℝ, K * (1 + t ^ 2)⁻¹ :=
        integral_mono_ae hraw.norm hmajor (ae_of_all _ hmajorPoint)
      _ = K * Real.pi := by
        rw [integral_const_mul, integral_univ_inv_one_add_sq]
  have hcoefficient :
      ‖(((2 * Real.pi : ℝ) : ℂ)⁻¹)‖ ≤ 1 := by
    rw [norm_inv, norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    exact (inv_le_one₀ (by positivity : 0 < 2 * Real.pi)).2
      (by nlinarith [Real.two_le_pi])
  rw [goldfeldVerticalIntegral, norm_mul]
  calc
    ‖(((2 * Real.pi : ℝ) : ℂ)⁻¹)‖ * ‖∫ t : ℝ, f t‖ ≤
        1 * (K * Real.pi) := by gcongr
    _ = C * (q : ℝ) ^ A / x := by
      dsimp [C, K]
      ring

end

section
open Complex Set

local instance {q₁ q : ℕ} [NeZero q₁] [NeZero q] : NeZero (Nat.lcm q₁ q) :=
  goldfeldLcmNeZero

noncomputable def goldfeldShiftedZetaPole (beta : ℝ) : ℂ :=
  ((1 - beta : ℝ) : ℂ)

noncomputable def goldfeldShiftedLFunctionDividedSlope
    {q1 : ℕ} [NeZero q1]
    (chi1 : DirichletCharacter ℂ q1) (beta : ℝ) (s : ℂ) : ℂ :=
  dslope
    (fun z : ℂ => DirichletCharacter.LFunction chi1 (z + (beta : ℂ))) 0 s

noncomputable def goldfeldContourNumerator
    {q1 q : ℕ} [NeZero q1] [NeZero q]
    (chi1 : DirichletCharacter ℂ q1)
    (chi : DirichletCharacter ℂ q)
    (beta x : ℝ) (s : ℂ) : ℂ :=
  riemannZeta₁ (s + (beta : ℂ)) *
    goldfeldShiftedLFunctionDividedSlope chi1 beta s *
    DirichletCharacter.LFunction chi (s + (beta : ℂ)) *
    DirichletCharacter.LFunction (DirichletCharacter.mul chi1 chi)
      (s + (beta : ℂ)) *
    (-goldfeldDerivativeMellin s) * (x : ℂ) ^ s

noncomputable def goldfeldRegularizedContourIntegrand
    {q1 q : ℕ} [NeZero q1] [NeZero q]
    (chi1 : DirichletCharacter ℂ q1)
    (chi : DirichletCharacter ℂ q)
    (beta x : ℝ) (s : ℂ) : ℂ :=
  goldfeldContourNumerator chi1 chi beta x s /
    (s - goldfeldShiftedZetaPole beta)

noncomputable def goldfeldContourResidue
    {q1 q : ℕ} [NeZero q1] [NeZero q]
    (chi1 : DirichletCharacter ℂ q1)
    (chi : DirichletCharacter ℂ q)
    (beta x : ℝ) : ℂ :=
  (x : ℂ) ^ goldfeldShiftedZetaPole beta *
    DirichletCharacter.LFunction chi1 1 *
    DirichletCharacter.LFunction chi 1 *
    DirichletCharacter.LFunction (DirichletCharacter.mul chi1 chi) 1 *
    goldfeldMellinContinuationData.Phi (goldfeldShiftedZetaPole beta)

end

section
open Complex Set

section GoldfeldLocalCancellation

local instance {q₁ q : ℕ} [NeZero q₁] [NeZero q] : NeZero (Nat.lcm q₁ q) :=
  goldfeldLcmNeZero
theorem goldfeldShiftedLFunctionDividedSlope_mul
    {q1 : ℕ} [NeZero q1]
    (chi1 : DirichletCharacter ℂ q1) (beta : ℝ)
    (hzero : DirichletCharacter.LFunction chi1 (beta : ℂ) = 0)
    (s : ℂ) :
    s * goldfeldShiftedLFunctionDividedSlope chi1 beta s =
      DirichletCharacter.LFunction chi1 (s + (beta : ℂ)) := by
  simpa [goldfeldShiftedLFunctionDividedSlope, smul_eq_mul] using
    (sub_smul_dslope_of_zero (f := fun z : ℂ =>
      DirichletCharacter.LFunction chi1 (z + (beta : ℂ)))
      (a := (0 : ℂ)) (by simpa using hzero) s)

end GoldfeldLocalCancellation
end

section
open Complex Set

local instance {q₁ q : ℕ} [NeZero q₁] [NeZero q] : NeZero (Nat.lcm q₁ q) :=
  goldfeldLcmNeZero
theorem differentiable_goldfeldShiftedLFunctionDividedSlope
    {q1 : ℕ} [NeZero q1]
    {chi1 : DirichletCharacter ℂ q1} (hchi1 : chi1 ≠ 1)
    (beta : ℝ) :
    Differentiable ℂ (goldfeldShiftedLFunctionDividedSlope chi1 beta) := by
  rw [← differentiableOn_univ]
  exact (Complex.differentiableOn_dslope Filter.univ_mem).2
    (((DirichletCharacter.differentiable_LFunction hchi1).comp
      (differentiable_id.add_const (beta : ℂ))).differentiableOn)

theorem differentiable_goldfeldContourNumerator
    {q1 q : ℕ} [NeZero q1] [NeZero q]
    {chi1 : DirichletCharacter ℂ q1}
    {chi : DirichletCharacter ℂ q}
    (hchi1 : chi1 ≠ 1) (hchi : chi ≠ 1)
    (hcross : DirichletCharacter.mul chi1 chi ≠ 1)
    (beta : ℝ) {x : ℝ} (hx : 0 < x) :
    Differentiable ℂ (goldfeldContourNumerator chi1 chi beta x) := by
  have hshift : Differentiable ℂ (fun s : ℂ => s + (beta : ℂ)) :=
    differentiable_id.add_const _
  have hzeta : Differentiable ℂ (fun s : ℂ =>
      riemannZeta₁ (s + (beta : ℂ))) :=
    differentiable_riemannZeta₁.comp hshift
  have hLchi : Differentiable ℂ (fun s : ℂ =>
      DirichletCharacter.LFunction chi (s + (beta : ℂ))) :=
    (DirichletCharacter.differentiable_LFunction hchi).comp hshift
  have hLcross : Differentiable ℂ (fun s : ℂ =>
      DirichletCharacter.LFunction (DirichletCharacter.mul chi1 chi)
        (s + (beta : ℂ))) :=
    (DirichletCharacter.differentiable_LFunction hcross).comp hshift
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hxpow : Differentiable ℂ (fun s : ℂ => (x : ℂ) ^ s) :=
    differentiable_id.const_cpow (.inl hx0)
  unfold goldfeldContourNumerator
  exact (((((hzeta.mul
    (differentiable_goldfeldShiftedLFunctionDividedSlope hchi1 beta)).mul
      hLchi).mul hLcross).mul
        differentiable_goldfeldDerivativeMellin.neg).mul hxpow)

theorem goldfeldRegularizedContourIntegrand_eq_contourIntegrand
    {q1 q : ℕ} [NeZero q1] [NeZero q]
    (chi1 : DirichletCharacter ℂ q1)
    (chi : DirichletCharacter ℂ q)
    {beta x : ℝ}
    (hzero : DirichletCharacter.LFunction chi1 (beta : ℂ) = 0)
    {s : ℂ} (hs0 : s ≠ 0)
    (hspole : s ≠ goldfeldShiftedZetaPole beta) :
    goldfeldRegularizedContourIntegrand chi1 chi beta x s =
      goldfeldContourIntegrand chi1 chi beta x s := by
  have hL := goldfeldShiftedLFunctionDividedSlope_mul chi1 beta hzero s
  have harg : s + (beta : ℂ) ≠ 1 := by
    intro h
    apply hspole
    rw [goldfeldShiftedZetaPole]
    norm_num at h ⊢
    linear_combination h
  have hshift : s + (beta : ℂ) - 1 =
      s - goldfeldShiftedZetaPole beta := by
    rw [goldfeldShiftedZetaPole]
    norm_num
    ring
  have hzeta := riemannZeta_eq_inv_sub_mul harg
  rw [hshift] at hzeta
  rw [goldfeldRegularizedContourIntegrand, goldfeldContourNumerator,
    goldfeldContourIntegrand, goldfeldFourFactorLFunction,
    hzeta, ← hL, goldfeldMellinContinuationData.eq_plateauMellinContinuation,
    goldfeldPlateauMellinContinuation]
  field_simp [hs0, sub_ne_zero.mpr hspole]

theorem goldfeldContourNumerator_apply_shiftedZetaPole
    {q1 q : ℕ} [NeZero q1] [NeZero q]
    (chi1 : DirichletCharacter ℂ q1)
    (chi : DirichletCharacter ℂ q)
    {beta x : ℝ} (hbeta : beta < 1)
    (hzero : DirichletCharacter.LFunction chi1 (beta : ℂ) = 0) :
    goldfeldContourNumerator chi1 chi beta x
        (goldfeldShiftedZetaPole beta) =
      goldfeldContourResidue chi1 chi beta x := by
  have hdelta0 : goldfeldShiftedZetaPole beta ≠ 0 := by
    rw [goldfeldShiftedZetaPole]
    exact Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hbeta.ne')
  have hshift : goldfeldShiftedZetaPole beta + (beta : ℂ) = 1 := by
    rw [goldfeldShiftedZetaPole]
    norm_num
  have hL := goldfeldShiftedLFunctionDividedSlope_mul chi1 beta hzero
    (goldfeldShiftedZetaPole beta)
  rw [hshift] at hL
  have hphi := goldfeldMellinContinuationData.eq_plateauMellinContinuation
    (goldfeldShiftedZetaPole beta)
  rw [goldfeldPlateauMellinContinuation] at hphi
  have hphiMul : goldfeldShiftedZetaPole beta *
      goldfeldMellinContinuationData.Phi (goldfeldShiftedZetaPole beta) =
      -goldfeldDerivativeMellin (goldfeldShiftedZetaPole beta) := by
    rw [hphi]
    field_simp [hdelta0]
  rw [goldfeldContourNumerator, goldfeldContourResidue, hshift,
    riemannZeta₁_one, one_mul, ← hphiMul, ← hL]
  ring

end

section
open Complex Set Real
open scoped ContDiff SchwartzMap FourierTransform RealInnerProductSpace

section GoldfeldMellinStripDecay

theorem iteratedDeriv_real_smul
    (n : ℕ) (f : ℝ → ℝ) (g : ℝ → ℂ) (u : ℝ)
    (hf : ContDiffAt ℝ n f u) (hg : ContDiffAt ℝ n g u) :
    iteratedDeriv n (f • g) u = ∑ i ∈ Finset.range (n + 1),
      n.choose i • iteratedDeriv i f u • iteratedDeriv (n - i) g u := by
  simpa only [iteratedDerivWithin_univ] using
    iteratedDerivWithin_smul (Set.mem_univ u) uniqueDiffOn_univ
      hf.contDiffWithinAt hg.contDiffWithinAt

noncomputable def goldfeldMellinBaseKernel (u : ℝ) : ℂ :=
  goldfeldMellinDerivativeWeight (Real.exp (-u))

noncomputable def goldfeldMellinStripKernel (sigma u : ℝ) : ℂ :=
  Real.exp (-sigma * u) • goldfeldMellinBaseKernel u

theorem contDiff_goldfeldMellinBaseKernel : ContDiff ℝ ∞ goldfeldMellinBaseKernel := by
  unfold goldfeldMellinBaseKernel
  exact goldfeldMellinDerivativeWeight_contDiff.comp (contDiff_id.neg.exp)

theorem contDiff_goldfeldMellinStripKernel (sigma : ℝ) :
    ContDiff ℝ ∞ (goldfeldMellinStripKernel sigma) := by
  unfold goldfeldMellinStripKernel
  exact (contDiff_const.mul contDiff_id).exp.smul contDiff_goldfeldMellinBaseKernel

theorem goldfeldMellinBaseKernel_eq_zero_of_pos {u : ℝ} (hu : 0 < u) :
    goldfeldMellinBaseKernel u = 0 := by
  have harg : 0 < Real.exp (-u) := Real.exp_pos _
  have hlt : Real.exp (-u) < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith
  have hd := goldfeldPlateau_deriv_eq_zero_of_pos_of_lt_one harg hlt
  simp [goldfeldMellinBaseKernel, goldfeldMellinDerivativeWeight,
    goldfeldPlateauDerivativeComplex, hd]

theorem goldfeldMellinBaseKernel_eq_zero_of_lt_neg_log_two
    {u : ℝ} (hu : u < -Real.log 2) : goldfeldMellinBaseKernel u = 0 := by
  have harg : 0 < Real.exp (-u) := Real.exp_pos _
  have hlog : Real.log 2 < -u := by linarith
  have hgt : 2 < Real.exp (-u) := by
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    exact (Real.exp_lt_exp).2 hlog
  have hd := goldfeldPlateau_deriv_eq_zero_of_two_lt hgt
  simp [goldfeldMellinBaseKernel, goldfeldMellinDerivativeWeight,
    goldfeldPlateauDerivativeComplex, hd]

theorem support_goldfeldMellinBaseKernel_subset :
    Function.support goldfeldMellinBaseKernel ⊆ Icc (-Real.log 2) 0 := by
  refine Function.support_subset_iff'.2 fun u hu => ?_
  simp only [mem_Icc, not_and_or, not_le] at hu
  exact hu.elim
    (goldfeldMellinBaseKernel_eq_zero_of_lt_neg_log_two)
    (goldfeldMellinBaseKernel_eq_zero_of_pos)

theorem hasCompactSupport_goldfeldMellinBaseKernel :
    HasCompactSupport goldfeldMellinBaseKernel := by
  apply HasCompactSupport.of_support_subset_isCompact
    (K := Icc (-Real.log 2) 0) isCompact_Icc
  exact support_goldfeldMellinBaseKernel_subset

noncomputable def goldfeldMellinBaseSchwartz : 𝓢(ℝ, ℂ) :=
  hasCompactSupport_goldfeldMellinBaseKernel.toSchwartzMap
    contDiff_goldfeldMellinBaseKernel

theorem goldfeldDerivativeMellin_eq_fourier (sigma t : ℝ) :
    goldfeldDerivativeMellin ((sigma : ℂ) + t * I) =
      𝓕 (goldfeldMellinStripKernel sigma) (t / (2 * π)) := by
  calc
    goldfeldDerivativeMellin ((sigma : ℂ) + t * I) =
        mellin goldfeldMellinDerivativeWeight ((sigma : ℂ) + t * I) :=
      goldfeldDerivativeMellin_eq_weight _
    _ = 𝓕 (fun u : ℝ =>
        Real.exp (-((sigma : ℂ) + t * I).re * u) •
          goldfeldMellinDerivativeWeight (Real.exp (-u)))
        (((sigma : ℂ) + t * I).im / (2 * π)) :=
      mellin_eq_fourier goldfeldMellinDerivativeWeight
    _ = 𝓕 (goldfeldMellinStripKernel sigma) (t / (2 * π)) := by
      norm_num
      apply congrArg (fun f : ℝ → ℂ => 𝓕 f (t / (2 * π)))
      funext u
      simp [goldfeldMellinStripKernel, goldfeldMellinBaseKernel]

theorem iteratedDeriv_goldfeldMellinBaseKernel_eq_zero_of_not_mem
    (n : ℕ) {u : ℝ} (hu : u ∉ Icc (-Real.log 2) 0) :
    iteratedDeriv n goldfeldMellinBaseKernel u = 0 := by
  have heq : Set.EqOn goldfeldMellinBaseKernel 0 (Icc (-Real.log 2) 0)ᶜ :=
    Function.support_subset_iff'.mp support_goldfeldMellinBaseKernel_subset
  simpa using heq.iteratedDeriv_of_isOpen isClosed_Icc.isOpen_compl n hu

theorem norm_iteratedDeriv_goldfeldMellinBaseKernel_le_seminorm (n : ℕ) (u : ℝ) :
    ‖iteratedDeriv n goldfeldMellinBaseKernel u‖ ≤
      SchwartzMap.seminorm ℝ 0 n goldfeldMellinBaseSchwartz := by
  have h := SchwartzMap.le_seminorm' ℝ 0 n goldfeldMellinBaseSchwartz u
  change ‖iteratedDeriv n (goldfeldMellinBaseSchwartz : ℝ → ℂ) u‖ ≤
    SchwartzMap.seminorm ℝ 0 n goldfeldMellinBaseSchwartz
  simpa using h

theorem iteratedDeriv_exp_neg_mul (sigma : ℝ) (n : ℕ) :
    iteratedDeriv n (fun u : ℝ => Real.exp (-sigma * u)) =
      fun u => (-sigma) ^ n * Real.exp (-sigma * u) := by
  simpa only [neg_mul] using iteratedDeriv_exp_const_mul n (-sigma)

theorem exp_neg_mul_le_four_of_mem_Icc
    {sigma u : ℝ} (hsigma : sigma ∈ Icc (-(1 : ℝ)) 2)
    (hu : u ∈ Icc (-Real.log 2) 0) :
    Real.exp (-sigma * u) ≤ 4 := by
  have hlog0 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hsigmaAbs : |sigma| ≤ 2 :=
    (abs_le).2 ⟨by linarith [hsigma.1], hsigma.2⟩
  have huAbs : |u| ≤ Real.log 2 := by
    rw [abs_of_nonpos hu.2]
    linarith [hu.1]
  have hprod : |sigma * u| ≤ 2 * Real.log 2 := by
    rw [abs_mul]
    exact mul_le_mul hsigmaAbs huAbs (abs_nonneg u) (by norm_num)
  have harg : -sigma * u ≤ 2 * Real.log 2 := by
    calc
      -sigma * u = -(sigma * u) := by ring
      _ ≤ |sigma * u| := neg_le_abs _
      _ ≤ 2 * Real.log 2 := hprod
  calc
    Real.exp (-sigma * u) ≤ Real.exp (2 * Real.log 2) :=
      Real.exp_le_exp.mpr harg
    _ = 4 := by
      rw [show (2 : ℝ) * Real.log 2 = Real.log 2 + Real.log 2 by ring,
        Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      norm_num

theorem norm_iteratedDeriv_goldfeldMellinStripKernel_le
    (n : ℕ) {sigma : ℝ} (hsigma : sigma ∈ Icc (-(1 : ℝ)) 2)
    (u : ℝ) :
    ‖iteratedDeriv n (goldfeldMellinStripKernel sigma) u‖ ≤
      ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * 2 ^ i * 4 *
          SchwartzMap.seminorm ℝ 0 (n - i) goldfeldMellinBaseSchwartz := by
  have hExp : ContDiffAt ℝ n (fun u : ℝ => Real.exp (-sigma * u)) u :=
    (contDiff_const.mul contDiff_id).exp.contDiffAt.of_le (by
      exact_mod_cast le_top)
  have hBase : ContDiffAt ℝ n goldfeldMellinBaseKernel u :=
    contDiff_goldfeldMellinBaseKernel.contDiffAt.of_le (by exact_mod_cast le_top)
  by_cases hu : u ∈ Icc (-Real.log 2) 0
  · rw [show goldfeldMellinStripKernel sigma =
        (fun u : ℝ => Real.exp (-sigma * u)) • goldfeldMellinBaseKernel by rfl]
    rw [iteratedDeriv_real_smul n _ _ u hExp hBase]
    apply norm_sum_le_of_le
    intro i hi
    rw [iteratedDeriv_exp_neg_mul]
    rw [RCLike.norm_nsmul (K := ℂ), nsmul_eq_mul,
      norm_smul, Real.norm_eq_abs]
    have hsigmaPow : |(-sigma) ^ i| ≤ (2 : ℝ) ^ i := by
      rw [abs_pow, abs_neg]
      exact pow_le_pow_left₀ (abs_nonneg sigma) (by
        exact (abs_le).2 ⟨by linarith [hsigma.1], hsigma.2⟩) i
    have hexp := exp_neg_mul_le_four_of_mem_Icc hsigma hu
    have hbase := norm_iteratedDeriv_goldfeldMellinBaseKernel_le_seminorm (n - i) u
    rw [abs_mul, abs_of_nonneg (Real.exp_pos _).le]
    change (n.choose i : ℝ) *
        (|(-sigma) ^ i| * Real.exp (-sigma * u) *
          ‖iteratedDeriv (n - i) goldfeldMellinBaseKernel u‖) ≤ _
    calc
      (n.choose i : ℝ) *
            (|(-sigma) ^ i| * Real.exp (-sigma * u) *
              ‖iteratedDeriv (n - i) goldfeldMellinBaseKernel u‖) ≤
          (n.choose i : ℝ) *
            ((2 : ℝ) ^ i * 4 *
              SchwartzMap.seminorm ℝ 0 (n - i) goldfeldMellinBaseSchwartz) := by
        gcongr
      _ = (n.choose i : ℝ) * 2 ^ i * 4 *
          SchwartzMap.seminorm ℝ 0 (n - i) goldfeldMellinBaseSchwartz := by ring
  · have hzero : iteratedDeriv n (goldfeldMellinStripKernel sigma) u = 0 := by
      rw [show goldfeldMellinStripKernel sigma =
        (fun u : ℝ => Real.exp (-sigma * u)) • goldfeldMellinBaseKernel by rfl]
      rw [iteratedDeriv_real_smul n _ _ u hExp hBase]
      apply Finset.sum_eq_zero
      intro i hi
      rw [iteratedDeriv_goldfeldMellinBaseKernel_eq_zero_of_not_mem (n - i) hu]
      simp
    rw [hzero, norm_zero]
    positivity

theorem hasCompactSupport_goldfeldMellinStripKernel (sigma : ℝ) :
    HasCompactSupport (goldfeldMellinStripKernel sigma) := by
  change HasCompactSupport
    ((fun u : ℝ => Real.exp (-sigma * u)) • goldfeldMellinBaseKernel)
  exact hasCompactSupport_goldfeldMellinBaseKernel.smul_left

theorem hasCompactSupport_iteratedDeriv
    {f : ℝ → ℂ} (hf : HasCompactSupport f) :
    ∀ n : ℕ, HasCompactSupport (iteratedDeriv n f) := by
  intro n
  rw [iteratedDeriv_eq_equiv_comp]
  exact (hf.iteratedFDeriv (𝕜 := ℝ) n).comp_left (map_zero _)

theorem integrable_iteratedDeriv_goldfeldMellinStripKernel
    (sigma : ℝ) (n : ℕ) :
    Integrable (iteratedDeriv n (goldfeldMellinStripKernel sigma)) := by
  apply Continuous.integrable_of_hasCompactSupport
  · exact (contDiff_goldfeldMellinStripKernel sigma).continuous_iteratedDeriv n (by
      exact_mod_cast le_top)
  · exact hasCompactSupport_iteratedDeriv
      (hasCompactSupport_goldfeldMellinStripKernel sigma) n

theorem iteratedDeriv_goldfeldMellinStripKernel_eq_zero_of_not_mem
    (n : ℕ) (sigma : ℝ) {u : ℝ}
    (hu : u ∉ Icc (-Real.log 2) 0) :
    iteratedDeriv n (goldfeldMellinStripKernel sigma) u = 0 := by
  have heq : Set.EqOn (goldfeldMellinStripKernel sigma) 0
      (Icc (-Real.log 2) 0)ᶜ := by
    intro v hv
    simp [goldfeldMellinStripKernel,
      Function.support_subset_iff'.mp support_goldfeldMellinBaseKernel_subset v hv]
  simpa using heq.iteratedDeriv_of_isOpen isClosed_Icc.isOpen_compl n hu

theorem integral_norm_iteratedDeriv_goldfeldMellinStripKernel_le
    (n : ℕ) {sigma : ℝ} (hsigma : sigma ∈ Icc (-(1 : ℝ)) 2) :
    ∫ u : ℝ, ‖iteratedDeriv n (goldfeldMellinStripKernel sigma) u‖ ≤
      (∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * 2 ^ i * 4 *
          SchwartzMap.seminorm ℝ 0 (n - i) goldfeldMellinBaseSchwartz) * Real.log 2 := by
  let M : ℝ := ∑ i ∈ Finset.range (n + 1),
    (n.choose i : ℝ) * 2 ^ i * 4 *
      SchwartzMap.seminorm ℝ 0 (n - i) goldfeldMellinBaseSchwartz
  have hM : 0 ≤ M := by
    dsimp [M]
    positivity
  have hsupport : (fun u : ℝ => ‖iteratedDeriv n (goldfeldMellinStripKernel sigma) u‖) =
      (Icc (-Real.log 2) 0).indicator
        (fun u : ℝ => ‖iteratedDeriv n (goldfeldMellinStripKernel sigma) u‖) := by
    funext u
    by_cases hu : u ∈ Icc (-Real.log 2) 0
    · simp [hu]
    · rw [iteratedDeriv_goldfeldMellinStripKernel_eq_zero_of_not_mem n sigma hu]
      simp [hu]
  rw [hsupport, integral_indicator measurableSet_Icc]
  calc
    (∫ u : ℝ in Icc (-Real.log 2) 0,
        ‖iteratedDeriv n (goldfeldMellinStripKernel sigma) u‖) ≤
        ∫ _u : ℝ in Icc (-Real.log 2) 0, M := by
      apply setIntegral_mono_on
      · exact
          (integrable_iteratedDeriv_goldfeldMellinStripKernel sigma n).norm.integrableOn
      · apply integrableOn_const
        · exact ne_of_lt isCompact_Icc.measure_lt_top
        · finiteness
      · exact measurableSet_Icc
      · intro u hu
        simpa [M] using norm_iteratedDeriv_goldfeldMellinStripKernel_le n hsigma u
    _ = M * Real.log 2 := by
      rw [setIntegral_const, Measure.real, Real.volume_Icc]
      rw [show 0 - -Real.log 2 = Real.log 2 by ring]
      rw [ENNReal.toReal_ofReal (Real.log_nonneg (by norm_num))]
      simp [smul_eq_mul, mul_comm]
    _ = (∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * 2 ^ i * 4 *
          SchwartzMap.seminorm ℝ 0 (n - i) goldfeldMellinBaseSchwartz) *
            Real.log 2 := rfl

theorem abs_pow_mul_norm_fourier_goldfeldMellinStripKernel_le
    (n : ℕ) {sigma : ℝ} (hsigma : sigma ∈ Icc (-(1 : ℝ)) 2)
    (t : ℝ) :
    |t| ^ n * ‖𝓕 (goldfeldMellinStripKernel sigma) (t / (2 * π))‖ ≤
      (∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * 2 ^ i * 4 *
          SchwartzMap.seminorm ℝ 0 (n - i) goldfeldMellinBaseSchwartz) * Real.log 2 := by
  let xi : ℝ := t / (2 * π)
  have hFourier := congrFun
    (Real.fourier_iteratedDeriv (N := n)
      ((contDiff_goldfeldMellinStripKernel sigma).of_le (by exact_mod_cast le_top))
      (fun m _hm => integrable_iteratedDeriv_goldfeldMellinStripKernel sigma m)
      (n := n) (by rfl)) xi
  have hfreq : ‖(2 * (π : ℂ) * I * (xi : ℂ))‖ = |t| := by
    have hcoeff : 2 * (π : ℂ) * I * (xi : ℂ) = (t : ℂ) * I := by
      dsimp [xi]
      push_cast
      field_simp [Real.pi_ne_zero]
    rw [hcoeff, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs]
  calc
    |t| ^ n * ‖𝓕 (goldfeldMellinStripKernel sigma) (t / (2 * π))‖ =
        ‖(2 * (π : ℂ) * I * (xi : ℂ)) ^ n •
          𝓕 (goldfeldMellinStripKernel sigma) xi‖ := by
      rw [norm_smul, norm_pow, hfreq]
    _ = ‖𝓕 (iteratedDeriv n (goldfeldMellinStripKernel sigma)) xi‖ := by
      rw [hFourier]
    _ ≤ ∫ u : ℝ, ‖iteratedDeriv n (goldfeldMellinStripKernel sigma) u‖ :=
      VectorFourier.norm_fourierIntegral_le_integral_norm
        𝐞 volume (innerₗ ℝ) (iteratedDeriv n (goldfeldMellinStripKernel sigma)) xi
    _ ≤ (∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * 2 ^ i * 4 *
          SchwartzMap.seminorm ℝ 0 (n - i) goldfeldMellinBaseSchwartz) * Real.log 2 :=
      integral_norm_iteratedDeriv_goldfeldMellinStripKernel_le n hsigma

end GoldfeldMellinStripDecay

theorem goldfeldPlateauMellinContinuation_decay_on_closedStrip
    (A : ℕ) (_hA : 1 ≤ A) :
    ∃ C : ℝ, 0 < C ∧
      ∀ sigma t : ℝ, sigma ∈ Icc (-(1 : ℝ)) 2 →
        1 ≤ |t| →
          ‖goldfeldPlateauMellinContinuation ((sigma : ℂ) + t * I)‖ ≤
            C / (1 + |t|) ^ A := by
  let M : ℝ := (∑ i ∈ Finset.range (A + 1),
    (A.choose i : ℝ) * 2 ^ i * 4 *
      SchwartzMap.seminorm ℝ 0 (A - i) goldfeldMellinBaseSchwartz) * Real.log 2
  have hM : 0 ≤ M := by
    dsimp [M]
    positivity
  let C : ℝ := (M + 1) * 2 ^ A
  have hC : 0 < C := by
    dsimp [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro sigma t hsigma ht
  let s : ℂ := (sigma : ℂ) + t * I
  have htpos : 0 < |t| := zero_lt_one.trans_le ht
  have hsNorm : (1 : ℝ) ≤ ‖s‖ := by
    have him := Complex.abs_im_le_norm s
    have him' : |t| ≤ ‖s‖ := by simpa [s] using him
    exact ht.trans him'
  have hcandidate :
      ‖goldfeldPlateauMellinContinuation s‖ ≤ ‖goldfeldDerivativeMellin s‖ := by
    rw [goldfeldPlateauMellinContinuation, norm_div, norm_neg]
    exact div_le_self (norm_nonneg _) hsNorm
  have hfourier :
      ‖goldfeldDerivativeMellin s‖ =
        ‖𝓕 (goldfeldMellinStripKernel sigma) (t / (2 * π))‖ := by
    rw [goldfeldDerivativeMellin_eq_fourier]
  have hpow := abs_pow_mul_norm_fourier_goldfeldMellinStripKernel_le A hsigma t
  have hfourierDecay :
      ‖𝓕 (goldfeldMellinStripKernel sigma) (t / (2 * π))‖ ≤ M / |t| ^ A := by
    apply (le_div_iff₀ (pow_pos htpos A)).2
    simpa [M, mul_comm] using hpow
  have hscale : 1 + |t| ≤ 2 * |t| := by linarith
  have hpowscale : (1 + |t|) ^ A ≤ (2 * |t|) ^ A :=
    pow_le_pow_left₀ (by positivity) hscale A
  have hconvert : M / |t| ^ A ≤ C / (1 + |t|) ^ A := by
    apply (div_le_div_iff₀ (pow_pos htpos A) (by positivity)).2
    calc
      M * (1 + |t|) ^ A ≤ M * (2 * |t|) ^ A :=
        mul_le_mul_of_nonneg_left hpowscale hM
      _ ≤ (M + 1) * (2 * |t|) ^ A := by
        gcongr
        linarith
      _ = C * |t| ^ A := by
        dsimp [C]
        rw [mul_pow]
        ring
  calc
    ‖goldfeldPlateauMellinContinuation s‖ ≤ ‖goldfeldDerivativeMellin s‖ := hcandidate
    _ = ‖𝓕 (goldfeldMellinStripKernel sigma) (t / (2 * π))‖ := hfourier
    _ ≤ M / |t| ^ A := hfourierDecay
    _ ≤ C / (1 + |t|) ^ A := hconvert

theorem goldfeldMellinContinuation_decay_on_closedStrip
    (A : ℕ) (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 < C ∧
      ∀ sigma t : ℝ, sigma ∈ Icc (-(1 : ℝ)) 2 →
        1 ≤ |t| →
          ‖goldfeldMellinContinuationData.Phi
              ((sigma : ℂ) + t * I)‖ ≤
            C / (1 + |t|) ^ A := by
  obtain ⟨C, hC, hbound⟩ :=
    goldfeldPlateauMellinContinuation_decay_on_closedStrip A hA
  refine ⟨C, hC, ?_⟩
  intro sigma t hsigma ht
  rw [goldfeldMellinContinuationData.eq_plateauMellinContinuation]
  exact hbound sigma t hsigma ht

end

section
open Complex Set
open scoped Interval

section GoldfeldHorizontalEdge

local instance {q₁ q : ℕ} [NeZero q₁] [NeZero q] : NeZero (Nat.lcm q₁ q) :=
  goldfeldLcmNeZero
theorem goldfeld_mul_decay_bound
    {q u x C : ℝ} {A : ℕ} (hq : 0 ≤ q) (hu : 0 ≤ u)
    (_hx : 0 ≤ x) (hC : 0 ≤ C) :
    (q * (u + 2)) ^ A * (C / (1 + u) ^ (A + 2)) * x ^ 2 ≤
      (C * (2 : ℝ) ^ A) * q ^ A * x ^ 2 / (1 + u) ^ 2 := by
  have hbase : u + 2 ≤ 2 * (1 + u) := by linarith
  have hpow : (u + 2) ^ A ≤ (2 * (1 + u)) ^ A :=
    pow_le_pow_left₀ (by linarith) hbase A
  have hqpow : 0 ≤ q ^ A := pow_nonneg hq A
  have hprod :
      q ^ A * (u + 2) ^ A * (C / (1 + u) ^ (A + 2)) * x ^ 2 ≤
        q ^ A * (2 * (1 + u)) ^ A *
          (C / (1 + u) ^ (A + 2)) * x ^ 2 := by
    gcongr
  calc
    (q * (u + 2)) ^ A * (C / (1 + u) ^ (A + 2)) * x ^ 2 =
        q ^ A * (u + 2) ^ A * (C / (1 + u) ^ (A + 2)) * x ^ 2 := by
      rw [mul_pow]
    _ ≤ q ^ A * (2 * (1 + u)) ^ A *
          (C / (1 + u) ^ (A + 2)) * x ^ 2 := hprod
    _ = (C * (2 : ℝ) ^ A) * q ^ A * x ^ 2 / (1 + u) ^ 2 := by
      rw [mul_pow]
      field_simp
      ring

theorem norm_goldfeldContourIntegrand_horizontal_le_of_bounds
    {q1 q : ℕ} [NeZero q1] [NeZero q]
    {chi1 : DirichletCharacter ℂ q1}
    {chi : DirichletCharacter ℂ q}
    {A : ℕ} {Cphi beta x sigma t : ℝ}
    (hx : 1 ≤ x)
    (hsigma : sigma ∈ Icc (-(1 : ℝ)) 2) (ht : 1 ≤ |t|)
    (hF : ‖goldfeldFourFactorLFunction chi1 chi
        (((sigma : ℂ) + t * I) + (beta : ℂ))‖ ≤
      ((q : ℝ) * (|t| + 2)) ^ A)
    (hPhi : ‖goldfeldMellinContinuationData.Phi
        ((sigma : ℂ) + t * I)‖ ≤ Cphi / (1 + |t|) ^ (A + 2))
    (hCphi : 0 ≤ Cphi) :
    ‖goldfeldContourIntegrand chi1 chi beta x
        ((sigma : ℂ) + t * I)‖ ≤
      (Cphi * (2 : ℝ) ^ A) * (q : ℝ) ^ A * x ^ 2 /
        (1 + |t|) ^ 2 := by
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hq0 : (0 : ℝ) ≤ q := by positivity
  have hsigmaPow : x ^ sigma ≤ x ^ (2 : ℕ) := by
    calc
      x ^ sigma ≤ x ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hx hsigma.2
      _ = x ^ (2 : ℕ) := Real.rpow_two x
  have hpowprod := goldfeld_mul_decay_bound (A := A) hq0 (abs_nonneg t)
    (by positivity : 0 ≤ x) hCphi
  have hcpow : ‖(x : ℂ) ^ ((sigma : ℂ) + t * I)‖ = x ^ sigma := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hxpos]
    simp
  rw [goldfeldContourIntegrand, norm_mul, norm_mul, hcpow]
  calc
    ‖goldfeldFourFactorLFunction chi1 chi
        (((sigma : ℂ) + t * I) + (beta : ℂ))‖ *
        ‖goldfeldMellinContinuationData.Phi ((sigma : ℂ) + t * I)‖ *
        x ^ sigma ≤
      ((q : ℝ) * (|t| + 2)) ^ A *
        (Cphi / (1 + |t|) ^ (A + 2)) * x ^ 2 := by
      calc
        _ ≤
            ‖goldfeldFourFactorLFunction chi1 chi
                (((sigma : ℂ) + t * I) + (beta : ℂ))‖ *
              ‖goldfeldMellinContinuationData.Phi ((sigma : ℂ) + t * I)‖ *
              x ^ (2 : ℕ) :=
          mul_le_mul_of_nonneg_left hsigmaPow
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ ≤ _ := by
          gcongr
    _ ≤ (Cphi * (2 : ℝ) ^ A) * (q : ℝ) ^ A * x ^ 2 /
          (1 + |t|) ^ 2 := hpowprod

theorem continuous_goldfeldRegularizedContourIntegrand_horizontal_plus
    {q1 q : ℕ} [NeZero q1] [NeZero q]
    {chi1 : DirichletCharacter ℂ q1} {chi : DirichletCharacter ℂ q}
    (hchi1 : chi1 ≠ 1) (hchi : chi ≠ 1)
    (hcross : DirichletCharacter.mul chi1 chi ≠ 1)
    {beta x T : ℝ} (hx : 0 < x) (hT : 1 ≤ T) :
    Continuous (fun sigma : ℝ => goldfeldRegularizedContourIntegrand
      chi1 chi beta x ((sigma : ℂ) + T * I)) := by
  have hpath : Continuous (fun sigma : ℝ => (sigma : ℂ) + T * I) :=
    Complex.continuous_ofReal.add continuous_const
  have hnum : Continuous (goldfeldContourNumerator chi1 chi beta x) :=
    (differentiable_goldfeldContourNumerator hchi1 hchi hcross beta hx).continuous
  have hden : Continuous (fun sigma : ℝ =>
      ((sigma : ℂ) + T * I) - goldfeldShiftedZetaPole beta) :=
    hpath.sub continuous_const
  have hden_ne : ∀ sigma : ℝ,
      ((sigma : ℂ) + T * I) - goldfeldShiftedZetaPole beta ≠ 0 := by
    intro sigma hs
    have hi := congrArg Complex.im hs
    simp [goldfeldShiftedZetaPole] at hi
    linarith
  unfold goldfeldRegularizedContourIntegrand
  exact (hnum.comp hpath).div hden hden_ne

theorem continuous_goldfeldRegularizedContourIntegrand_horizontal_minus
    {q1 q : ℕ} [NeZero q1] [NeZero q]
    {chi1 : DirichletCharacter ℂ q1} {chi : DirichletCharacter ℂ q}
    (hchi1 : chi1 ≠ 1) (hchi : chi ≠ 1)
    (hcross : DirichletCharacter.mul chi1 chi ≠ 1)
    {beta x T : ℝ} (hx : 0 < x) (hT : 1 ≤ T) :
    Continuous (fun sigma : ℝ => goldfeldRegularizedContourIntegrand
      chi1 chi beta x ((sigma : ℂ) - T * I)) := by
  have hpath : Continuous (fun sigma : ℝ => (sigma : ℂ) - T * I) :=
    Complex.continuous_ofReal.sub continuous_const
  have hnum : Continuous (goldfeldContourNumerator chi1 chi beta x) :=
    (differentiable_goldfeldContourNumerator hchi1 hchi hcross beta hx).continuous
  have hden : Continuous (fun sigma : ℝ =>
      ((sigma : ℂ) - T * I) - goldfeldShiftedZetaPole beta) :=
    hpath.sub continuous_const
  have hden_ne : ∀ sigma : ℝ,
      ((sigma : ℂ) - T * I) - goldfeldShiftedZetaPole beta ≠ 0 := by
    intro sigma hs
    have hi := congrArg Complex.im hs
    simp [goldfeldShiftedZetaPole] at hi
    linarith
  unfold goldfeldRegularizedContourIntegrand
  exact (hnum.comp hpath).div hden hden_ne

theorem goldfeldRegularizedContourIntegrand_eq_horizontal_plus
    {q1 q : ℕ} [NeZero q1] [NeZero q]
    (chi1 : DirichletCharacter ℂ q1) (chi : DirichletCharacter ℂ q)
    {beta x T : ℝ}
    (hzero : DirichletCharacter.LFunction chi1 (beta : ℂ) = 0)
    (hT : 1 ≤ T) (sigma : ℝ) :
    goldfeldRegularizedContourIntegrand chi1 chi beta x
        ((sigma : ℂ) + T * I) =
      goldfeldContourIntegrand chi1 chi beta x
        ((sigma : ℂ) + T * I) := by
  have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one hT
  have hs0 : ((sigma : ℂ) + T * I) ≠ 0 := by
    intro hs
    have hi := congrArg Complex.im hs
    simp at hi
    linarith
  have hsp : ((sigma : ℂ) + T * I) ≠ goldfeldShiftedZetaPole beta := by
    intro hs
    have hi := congrArg Complex.im hs
    simp [goldfeldShiftedZetaPole] at hi
    linarith
  exact goldfeldRegularizedContourIntegrand_eq_contourIntegrand
    chi1 chi hzero hs0 hsp

theorem goldfeldRegularizedContourIntegrand_eq_horizontal_minus
    {q1 q : ℕ} [NeZero q1] [NeZero q]
    (chi1 : DirichletCharacter ℂ q1) (chi : DirichletCharacter ℂ q)
    {beta x T : ℝ}
    (hzero : DirichletCharacter.LFunction chi1 (beta : ℂ) = 0)
    (hT : 1 ≤ T) (sigma : ℝ) :
    goldfeldRegularizedContourIntegrand chi1 chi beta x
        ((sigma : ℂ) - T * I) =
      goldfeldContourIntegrand chi1 chi beta x
        ((sigma : ℂ) - T * I) := by
  have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one hT
  have hs0 : ((sigma : ℂ) - T * I) ≠ 0 := by
    intro hs
    have hi := congrArg Complex.im hs
    simp at hi
    linarith
  have hsp : ((sigma : ℂ) - T * I) ≠ goldfeldShiftedZetaPole beta := by
    intro hs
    have hi := congrArg Complex.im hs
    simp [goldfeldShiftedZetaPole] at hi
    linarith
  exact goldfeldRegularizedContourIntegrand_eq_contourIntegrand
    chi1 chi hzero hs0 hsp

end GoldfeldHorizontalEdge
end

section
open Complex Set
open scoped Interval

local instance {q₁ q : ℕ} [NeZero q₁] [NeZero q] : NeZero (Nat.lcm q₁ q) :=
  goldfeldLcmNeZero
theorem exists_norm_goldfeldContourIntegrand_horizontal_le :
    ∃ A : ℕ, 57 ≤ A ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (q1 q : ℕ) [NeZero q1] [NeZero q],
        1 < q1 → q1 ≤ q →
        ∀ (chi1 : DirichletCharacter ℂ q1)
          (chi : DirichletCharacter ℂ q),
          chi1 ≠ 1 → chi ≠ 1 →
          DirichletCharacter.mul chi1 chi ≠ 1 →
          ∀ (beta x sigma t : ℝ),
            0 ≤ beta → beta ≤ 1 → 1 ≤ x →
            sigma ∈ Icc (-(1 : ℝ)) 2 → 1 ≤ |t| →
            ‖goldfeldContourIntegrand chi1 chi beta x
                ((sigma : ℂ) + t * I)‖ ≤
              C * (q : ℝ) ^ A * x ^ 2 / (1 + |t|) ^ 2 := by
  obtain ⟨A, hA, hF⟩ :=
    exists_norm_goldfeldFourFactorLFunction_closedStrip_le_pow
  obtain ⟨Cphi, hCphi, hPhi⟩ :=
    goldfeldMellinContinuation_decay_on_closedStrip (A + 2) (by omega)
  let C : ℝ := Cphi * (2 : ℝ) ^ A
  have hC : 0 < C := by
    dsimp [C]
    positivity
  refine ⟨A, hA, C, hC, ?_⟩
  intro q1 q _ _ hq1 hq1q chi1 chi hchi1 hchi hcross
    beta x sigma t hbeta0 hbeta1 hx hsigma ht
  have him : (((sigma : ℂ) + t * I).im) = t := by simp
  have hF' : ‖goldfeldFourFactorLFunction chi1 chi
        (((sigma : ℂ) + t * I) + (beta : ℂ))‖ ≤
      ((q : ℝ) * (|t| + 2)) ^ A := by
    have h := hF q1 q hq1 hq1q chi1 chi hchi1 hchi hcross
      beta ((sigma : ℂ) + t * I) hbeta0 hbeta1
        (by simpa using hsigma.1) (by simpa using hsigma.2)
        (by simpa [him] using ht)
    simpa [him] using h
  have hPhi' := hPhi sigma t hsigma ht
  have hpoint := norm_goldfeldContourIntegrand_horizontal_le_of_bounds
    (A := A) (q := q) (chi1 := chi1) (chi := chi)
    hx hsigma ht hF' hPhi' hCphi.le
  simpa [C, mul_assoc, mul_left_comm, mul_comm] using hpoint

theorem intervalIntegrable_goldfeldRegularizedContourIntegrand_horizontal
    {q1 q : ℕ} [NeZero q1] [NeZero q]
    {chi1 : DirichletCharacter ℂ q1} {chi : DirichletCharacter ℂ q}
    (hchi1 : chi1 ≠ 1) (hchi : chi ≠ 1)
    (hcross : DirichletCharacter.mul chi1 chi ≠ 1)
    {beta x T : ℝ} (hx : 0 < x) (hT : 1 ≤ T) :
    IntervalIntegrable
      (fun sigma : ℝ => goldfeldRegularizedContourIntegrand
        chi1 chi beta x ((sigma : ℂ) + T * I)) volume (-1) 2 ∧
    IntervalIntegrable
      (fun sigma : ℝ => goldfeldRegularizedContourIntegrand
        chi1 chi beta x ((sigma : ℂ) - T * I)) volume (-1) 2 :=
  ⟨(continuous_goldfeldRegularizedContourIntegrand_horizontal_plus
      hchi1 hchi hcross hx hT).intervalIntegrable _ _,
    (continuous_goldfeldRegularizedContourIntegrand_horizontal_minus
      hchi1 hchi hcross hx hT).intervalIntegrable _ _⟩

theorem goldfeldRegularizedContourIntegrand_eq_intervalIntegral_goldfeldContourIntegrand_horizontal
    {q1 q : ℕ} [NeZero q1] [NeZero q]
    {chi1 : DirichletCharacter ℂ q1} {chi : DirichletCharacter ℂ q}
    {beta x T : ℝ}
    (hzero : DirichletCharacter.LFunction chi1 (beta : ℂ) = 0)
    (hT : 1 ≤ T) :
    (∫ sigma in (-1)..2,
      goldfeldRegularizedContourIntegrand chi1 chi beta x
        ((sigma : ℂ) + T * I)) =
      ∫ sigma in (-1)..2,
        goldfeldContourIntegrand chi1 chi beta x
          ((sigma : ℂ) + T * I) ∧
    (∫ sigma in (-1)..2,
      goldfeldRegularizedContourIntegrand chi1 chi beta x
        ((sigma : ℂ) - T * I)) =
      ∫ sigma in (-1)..2,
        goldfeldContourIntegrand chi1 chi beta x
          ((sigma : ℂ) - T * I) := by
  have hplus : Set.EqOn
      (fun sigma : ℝ => goldfeldRegularizedContourIntegrand chi1 chi beta x
        ((sigma : ℂ) + T * I))
      (fun sigma : ℝ => goldfeldContourIntegrand chi1 chi beta x
        ((sigma : ℂ) + T * I)) (uIcc (-1) 2) := by
    intro sigma _hsigma
    exact goldfeldRegularizedContourIntegrand_eq_horizontal_plus
      chi1 chi hzero hT sigma
  have hminus : Set.EqOn
      (fun sigma : ℝ => goldfeldRegularizedContourIntegrand chi1 chi beta x
        ((sigma : ℂ) - T * I))
      (fun sigma : ℝ => goldfeldContourIntegrand chi1 chi beta x
        ((sigma : ℂ) - T * I)) (uIcc (-1) 2) := by
    intro sigma _hsigma
    exact goldfeldRegularizedContourIntegrand_eq_horizontal_minus
      chi1 chi hzero hT sigma
  exact ⟨intervalIntegral.integral_congr hplus,
    intervalIntegral.integral_congr hminus⟩

theorem intervalIntegrable_goldfeldContourIntegrand_horizontal
    {q1 q : ℕ} [NeZero q1] [NeZero q]
    {chi1 : DirichletCharacter ℂ q1} {chi : DirichletCharacter ℂ q}
    (hchi1 : chi1 ≠ 1) (hchi : chi ≠ 1)
    (hcross : DirichletCharacter.mul chi1 chi ≠ 1)
    {beta x T : ℝ} (hx : 0 < x) (hT : 1 ≤ T)
    (hzero : DirichletCharacter.LFunction chi1 (beta : ℂ) = 0) :
    IntervalIntegrable
      (fun sigma : ℝ => goldfeldContourIntegrand chi1 chi beta x
        ((sigma : ℂ) + T * I)) volume (-1) 2 ∧
    IntervalIntegrable
      (fun sigma : ℝ => goldfeldContourIntegrand chi1 chi beta x
        ((sigma : ℂ) - T * I)) volume (-1) 2 := by
  have hreg := intervalIntegrable_goldfeldRegularizedContourIntegrand_horizontal
    (beta := beta) hchi1 hchi hcross hx hT
  constructor
  · exact hreg.1.congr fun sigma _hsigma =>
      goldfeldRegularizedContourIntegrand_eq_horizontal_plus
        chi1 chi hzero hT sigma
  · exact hreg.2.congr fun sigma _hsigma =>
      goldfeldRegularizedContourIntegrand_eq_horizontal_minus
        chi1 chi hzero hT sigma

end

section
open Complex Set
open scoped Interval

local instance {q₁ q : ℕ} [NeZero q₁] [NeZero q] : NeZero (Nat.lcm q₁ q) :=
  goldfeldLcmNeZero

noncomputable def goldfeldContourAnalyticRemainder
    {q1 q : ℕ} [NeZero q1] [NeZero q]
    (chi1 : DirichletCharacter ℂ q1)
    (chi : DirichletCharacter ℂ q)
    (beta x : ℝ) (s : ℂ) : ℂ :=
  dslope (goldfeldContourNumerator chi1 chi beta x)
    (goldfeldShiftedZetaPole beta) s

noncomputable def goldfeldTruncatedVerticalIntegral
    {q1 q : ℕ} [NeZero q1] [NeZero q]
    (chi1 : DirichletCharacter ℂ q1)
    (chi : DirichletCharacter ℂ q)
    (beta x alpha T : ℝ) : ℂ :=
  (((2 * Real.pi : ℝ) : ℂ)⁻¹) *
    ∫ t in (-T)..T,
      goldfeldContourIntegrand chi1 chi beta x
        ((alpha : ℂ) + t * I)

noncomputable def goldfeldTruncatedLowerIntegral
    {q1 q : ℕ} [NeZero q1] [NeZero q]
    (chi1 : DirichletCharacter ℂ q1)
    (chi : DirichletCharacter ℂ q)
    (beta x T : ℝ) : ℂ :=
  ((((2 * Real.pi : ℝ) : ℂ) * I)⁻¹) *
    (-(∫ sigma in (-1)..2,
      goldfeldContourIntegrand chi1 chi beta x
        ((sigma : ℂ) - T * I)))

noncomputable def goldfeldTruncatedUpperIntegral
    {q1 q : ℕ} [NeZero q1] [NeZero q]
    (chi1 : DirichletCharacter ℂ q1)
    (chi : DirichletCharacter ℂ q)
    (beta x T : ℝ) : ℂ :=
  ((((2 * Real.pi : ℝ) : ℂ) * I)⁻¹) *
    ∫ sigma in (-1)..2,
      goldfeldContourIntegrand chi1 chi beta x
        ((sigma : ℂ) + T * I)

theorem differentiable_goldfeldContourAnalyticRemainder
    {q1 q : ℕ} [NeZero q1] [NeZero q]
    {chi1 : DirichletCharacter ℂ q1}
    {chi : DirichletCharacter ℂ q}
    (hchi1 : chi1 ≠ 1) (hchi : chi ≠ 1)
    (hcross : DirichletCharacter.mul chi1 chi ≠ 1)
    (beta : ℝ) {x : ℝ} (hx : 0 < x) :
    Differentiable ℂ
      (goldfeldContourAnalyticRemainder chi1 chi beta x) := by
  rw [← differentiableOn_univ]
  exact (Complex.differentiableOn_dslope Filter.univ_mem).2
    (differentiable_goldfeldContourNumerator
      hchi1 hchi hcross beta hx).differentiableOn

theorem goldfeldRegularizedContourIntegrand_eq_remainder_add
    {q1 q : ℕ} [NeZero q1] [NeZero q]
    (chi1 : DirichletCharacter ℂ q1)
    (chi : DirichletCharacter ℂ q)
    {beta x : ℝ} (hbeta : beta < 1)
    (hzero : DirichletCharacter.LFunction chi1 (beta : ℂ) = 0)
    {s : ℂ} (hs : s ≠ goldfeldShiftedZetaPole beta) :
    goldfeldRegularizedContourIntegrand chi1 chi beta x s =
      goldfeldContourAnalyticRemainder chi1 chi beta x s +
        goldfeldContourResidue chi1 chi beta x /
          (s - goldfeldShiftedZetaPole beta) := by
  have hnum := sub_smul_dslope
    (goldfeldContourNumerator chi1 chi beta x)
    (goldfeldShiftedZetaPole beta) s
  have hp := goldfeldContourNumerator_apply_shiftedZetaPole
    chi1 chi (x := x) hbeta hzero
  rw [hp] at hnum
  unfold goldfeldRegularizedContourIntegrand
    goldfeldContourAnalyticRemainder
  have hsub : s - goldfeldShiftedZetaPole beta ≠ 0 :=
    sub_ne_zero.mpr hs
  simp only [smul_eq_mul] at hnum
  apply (div_eq_iff hsub).2
  rw [add_mul, div_mul_cancel₀ _ hsub]
  calc
    goldfeldContourNumerator chi1 chi beta x s =
        (goldfeldContourNumerator chi1 chi beta x s -
          goldfeldContourResidue chi1 chi beta x) +
          goldfeldContourResidue chi1 chi beta x := by ring
    _ = (s - goldfeldShiftedZetaPole beta) *
          dslope (goldfeldContourNumerator chi1 chi beta x)
            (goldfeldShiftedZetaPole beta) s +
          goldfeldContourResidue chi1 chi beta x := by rw [hnum]
    _ = dslope (goldfeldContourNumerator chi1 chi beta x)
          (goldfeldShiftedZetaPole beta) s *
          (s - goldfeldShiftedZetaPole beta) +
          goldfeldContourResidue chi1 chi beta x := by ring

end

section
open Complex Set
open scoped Interval

section GoldfeldContourRectangle

local instance {q₁ q : ℕ} [NeZero q₁] [NeZero q] : NeZero (Nat.lcm q₁ q) :=
  goldfeldLcmNeZero

theorem rectangle_boundary_eq_two_pi_I_mul_of_decomposition
    (f F : ℂ → ℂ) (z w p c : ℂ)
    (hF : Differentiable ℂ F)
    (hdecomp : ∀ s, s ≠ p → f s = F s + c / (s - p))
    (hzRe : z.re < p.re) (hpRe : p.re < w.re)
    (hzIm : z.im < p.im) (hpIm : p.im < w.im) :
    Complex.wedgeIntegral z w f + Complex.wedgeIntegral w z f =
      (2 * Real.pi * I) * c := by
  let G : ℂ → ℂ := fun s => c / (s - p)
  have hFcontinuous : Continuous F := hF.continuous
  have hFbottom : IntervalIntegrable
      (fun t : ℝ => F ((t : ℂ) + z.im * I)) volume z.re w.re :=
    (hFcontinuous.comp (by fun_prop)).intervalIntegrable _ _
  have hFtop : IntervalIntegrable
      (fun t : ℝ => F ((t : ℂ) + w.im * I)) volume w.re z.re :=
    (hFcontinuous.comp (by fun_prop)).intervalIntegrable _ _
  have hFright : IntervalIntegrable
      (fun t : ℝ => F ((w.re : ℂ) + t * I)) volume z.im w.im :=
    (hFcontinuous.comp (by fun_prop)).intervalIntegrable _ _
  have hFleft : IntervalIntegrable
      (fun t : ℝ => F ((z.re : ℂ) + t * I)) volume w.im z.im :=
    (hFcontinuous.comp (by fun_prop)).intervalIntegrable _ _
  have hGbottom : IntervalIntegrable
      (fun t : ℝ => G ((t : ℂ) + z.im * I)) volume z.re w.re :=
    (continuous_horizontal_principal_part c p z.im
      (ne_of_lt hzIm)).intervalIntegrable _ _
  have hGtop : IntervalIntegrable
      (fun t : ℝ => G ((t : ℂ) + w.im * I)) volume w.re z.re :=
    (continuous_horizontal_principal_part c p w.im
      (ne_of_gt hpIm)).intervalIntegrable _ _
  have hGright : IntervalIntegrable
      (fun t : ℝ => G ((w.re : ℂ) + t * I)) volume z.im w.im :=
    (continuous_vertical_principal_part c p w.re
      (ne_of_gt hpRe)).intervalIntegrable _ _
  have hGleft : IntervalIntegrable
      (fun t : ℝ => G ((z.re : ℂ) + t * I)) volume w.im z.im :=
    (continuous_vertical_principal_part c p z.re
      (ne_of_lt hzRe)).intervalIntegrable _ _
  have hnotBottom (t : ℝ) : (t : ℂ) + z.im * I ≠ p := by
    intro h
    exact (ne_of_lt hzIm) (by simpa using congrArg Complex.im h)
  have hnotTop (t : ℝ) : (t : ℂ) + w.im * I ≠ p := by
    intro h
    exact (ne_of_gt hpIm) (by simpa using congrArg Complex.im h)
  have hnotRight (t : ℝ) : (w.re : ℂ) + t * I ≠ p := by
    intro h
    exact (ne_of_gt hpRe) (by simpa using congrArg Complex.re h)
  have hnotLeft (t : ℝ) : (z.re : ℂ) + t * I ≠ p := by
    intro h
    exact (ne_of_lt hzRe) (by simpa using congrArg Complex.re h)
  have hbottom :
      (∫ t : ℝ in z.re..w.re, f ((t : ℂ) + z.im * I)) =
        ∫ t : ℝ in z.re..w.re,
          F ((t : ℂ) + z.im * I) + G ((t : ℂ) + z.im * I) := by
    apply intervalIntegral.integral_congr
    intro t _ht
    exact hdecomp _ (hnotBottom t)
  have htop :
      (∫ t : ℝ in w.re..z.re, f ((t : ℂ) + w.im * I)) =
        ∫ t : ℝ in w.re..z.re,
          F ((t : ℂ) + w.im * I) + G ((t : ℂ) + w.im * I) := by
    apply intervalIntegral.integral_congr
    intro t _ht
    exact hdecomp _ (hnotTop t)
  have hright :
      (∫ t : ℝ in z.im..w.im, f ((w.re : ℂ) + t * I)) =
        ∫ t : ℝ in z.im..w.im,
          F ((w.re : ℂ) + t * I) + G ((w.re : ℂ) + t * I) := by
    apply intervalIntegral.integral_congr
    intro t _ht
    exact hdecomp _ (hnotRight t)
  have hleft :
      (∫ t : ℝ in w.im..z.im, f ((z.re : ℂ) + t * I)) =
        ∫ t : ℝ in w.im..z.im,
          F ((z.re : ℂ) + t * I) + G ((z.re : ℂ) + t * I) := by
    apply intervalIntegral.integral_congr
    intro t _ht
    exact hdecomp _ (hnotLeft t)
  have hzw : Complex.wedgeIntegral z w f =
      Complex.wedgeIntegral z w F + Complex.wedgeIntegral z w G := by
    simp only [Complex.wedgeIntegral]
    rw [hbottom, hright,
      intervalIntegral.integral_add hFbottom hGbottom,
      intervalIntegral.integral_add hFright hGright]
    simp only [smul_add]
    abel
  have hwz : Complex.wedgeIntegral w z f =
      Complex.wedgeIntegral w z F + Complex.wedgeIntegral w z G := by
    simp only [Complex.wedgeIntegral]
    rw [htop, hleft,
      intervalIntegral.integral_add hFtop hGtop,
      intervalIntegral.integral_add hFleft hGleft]
    simp only [smul_add]
    abel
  have hFzero : Complex.wedgeIntegral z w F +
      Complex.wedgeIntegral w z F = 0 := by
    have hconservative := hF.differentiableOn.isConservativeOn z w
      (fun _ _ => mem_univ _)
    rw [hconservative]
    simp
  have hGsum : Complex.wedgeIntegral z w G +
      Complex.wedgeIntegral w z G = (2 * Real.pi * I) * c :=
    wedgeIntegral_add_wedgeIntegral_div_sub_eq_two_pi_I_mul
      z w p c hzRe hpRe hzIm hpIm
  rw [hzw, hwz]
  calc
    (Complex.wedgeIntegral z w F + Complex.wedgeIntegral z w G) +
        (Complex.wedgeIntegral w z F + Complex.wedgeIntegral w z G) =
      (Complex.wedgeIntegral z w F + Complex.wedgeIntegral w z F) +
        (Complex.wedgeIntegral z w G + Complex.wedgeIntegral w z G) := by
          abel
    _ = (2 * Real.pi * I) * c := by rw [hFzero, hGsum, zero_add]

end GoldfeldContourRectangle
end

section
open Complex Set
open scoped Interval

local instance {q₁ q : ℕ} [NeZero q₁] [NeZero q] : NeZero (Nat.lcm q₁ q) :=
  goldfeldLcmNeZero
theorem goldfeldRegularizedContourIntegrand_rectangle_boundary_eq
    {q1 q : ℕ} [NeZero q1] [NeZero q]
    (chi1 : DirichletCharacter ℂ q1)
    (chi : DirichletCharacter ℂ q)
    (hchi1 : chi1 ≠ 1) (hchi : chi ≠ 1)
    (hcross : DirichletCharacter.mul chi1 chi ≠ 1)
    {beta x T : ℝ}
    (hbeta0 : 0 ≤ beta) (hbeta1 : beta < 1)
    (hx : 0 < x) (hT : 1 ≤ T)
    (hzero : DirichletCharacter.LFunction chi1 (beta : ℂ) = 0) :
    (∫ sigma in (-1)..2,
        goldfeldRegularizedContourIntegrand chi1 chi beta x
          ((sigma : ℂ) - T * I)) -
      (∫ sigma in (-1)..2,
        goldfeldRegularizedContourIntegrand chi1 chi beta x
          ((sigma : ℂ) + T * I)) +
      I * (∫ t in (-T)..T,
        goldfeldRegularizedContourIntegrand chi1 chi beta x
          ((2 : ℂ) + t * I)) -
      I * (∫ t in (-T)..T,
        goldfeldRegularizedContourIntegrand chi1 chi beta x
          ((-1 : ℂ) + t * I)) =
      (2 * Real.pi * I) *
        goldfeldContourResidue chi1 chi beta x := by
  let z : ℂ := (-1 : ℂ) - T * I
  let w : ℂ := (2 : ℂ) + T * I
  let p : ℂ := goldfeldShiftedZetaPole beta
  let f : ℂ → ℂ := goldfeldRegularizedContourIntegrand chi1 chi beta x
  let F : ℂ → ℂ := goldfeldContourAnalyticRemainder chi1 chi beta x
  let c : ℂ := goldfeldContourResidue chi1 chi beta x
  have hzRe : z.re < p.re := by
    simp [z, p, goldfeldShiftedZetaPole]
    linarith
  have hpRe : p.re < w.re := by
    simp [w, p, goldfeldShiftedZetaPole]
    linarith
  have hzIm : z.im < p.im := by
    simp [z, p, goldfeldShiftedZetaPole]
    linarith
  have hpIm : p.im < w.im := by
    simp [w, p, goldfeldShiftedZetaPole]
    linarith
  have hboundary := rectangle_boundary_eq_two_pi_I_mul_of_decomposition
    f F z w p c
    (differentiable_goldfeldContourAnalyticRemainder
      hchi1 hchi hcross beta hx)
    (fun s hs => goldfeldRegularizedContourIntegrand_eq_remainder_add
      chi1 chi hbeta1 hzero hs)
    hzRe hpRe hzIm hpIm
  rw [Complex.wedgeIntegral_add_wedgeIntegral_eq] at hboundary
  simpa [f, F, c, z, w, p, smul_eq_mul, sub_eq_add_neg] using hboundary

theorem goldfeldContourIntegrand_truncated_rectangle_decomposition
    {q1 q : ℕ} [NeZero q1] [NeZero q]
    (chi1 : DirichletCharacter ℂ q1)
    (chi : DirichletCharacter ℂ q)
    (hchi1 : chi1 ≠ 1) (hchi : chi ≠ 1)
    (hcross : DirichletCharacter.mul chi1 chi ≠ 1)
    {beta x T : ℝ}
    (hbeta0 : 0 ≤ beta) (hbeta1 : beta < 1)
    (hx : 0 < x) (hT : 1 ≤ T)
    (hzero : DirichletCharacter.LFunction chi1 (beta : ℂ) = 0) :
    goldfeldTruncatedVerticalIntegral chi1 chi beta x 2 T =
      goldfeldTruncatedLowerIntegral chi1 chi beta x T +
        goldfeldTruncatedVerticalIntegral chi1 chi beta x (-1) T +
        goldfeldTruncatedUpperIntegral chi1 chi beta x T +
        goldfeldContourResidue chi1 chi beta x := by
  have hboundary :=
    goldfeldRegularizedContourIntegrand_rectangle_boundary_eq
      chi1 chi hchi1 hchi hcross hbeta0 hbeta1 hx hT hzero
  have hhorizontal :=
    goldfeldRegularizedContourIntegrand_eq_intervalIntegral_goldfeldContourIntegrand_horizontal
      (chi1 := chi1) (chi := chi) (x := x) hzero hT
  have hright :
      (∫ t in (-T)..T,
        goldfeldRegularizedContourIntegrand chi1 chi beta x
          ((2 : ℂ) + t * I)) =
      ∫ t in (-T)..T,
        goldfeldContourIntegrand chi1 chi beta x
          ((2 : ℂ) + t * I) := by
    apply intervalIntegral.integral_congr
    intro t _ht
    exact goldfeldRegularizedContourIntegrand_eq_contourIntegrand
      chi1 chi hzero (by
        intro hs
        have hre := congrArg Complex.re hs
        norm_num at hre)
      (by
        intro hs
        have hre := congrArg Complex.re hs
        simp [goldfeldShiftedZetaPole] at hre
        linarith)
  have hleft :
      (∫ t in (-T)..T,
        goldfeldRegularizedContourIntegrand chi1 chi beta x
          ((-1 : ℂ) + t * I)) =
      ∫ t in (-T)..T,
        goldfeldContourIntegrand chi1 chi beta x
          ((-1 : ℂ) + t * I) := by
    apply intervalIntegral.integral_congr
    intro t _ht
    exact goldfeldRegularizedContourIntegrand_eq_contourIntegrand
      chi1 chi hzero (by
        intro hs
        have hre := congrArg Complex.re hs
        norm_num at hre)
      (by
        intro hs
        have hre := congrArg Complex.re hs
        simp [goldfeldShiftedZetaPole] at hre
        linarith)
  rw [hhorizontal.2, hhorizontal.1, hright, hleft] at hboundary
  let lower : ℂ := ∫ sigma in (-1)..2,
    goldfeldContourIntegrand chi1 chi beta x
      ((sigma : ℂ) - T * I)
  let upper : ℂ := ∫ sigma in (-1)..2,
    goldfeldContourIntegrand chi1 chi beta x
      ((sigma : ℂ) + T * I)
  let right : ℂ := ∫ t in (-T)..T,
    goldfeldContourIntegrand chi1 chi beta x
      ((2 : ℂ) + t * I)
  let left : ℂ := ∫ t in (-T)..T,
    goldfeldContourIntegrand chi1 chi beta x
      ((-1 : ℂ) + t * I)
  change lower - upper + I * right - I * left =
    (2 * Real.pi * I) * goldfeldContourResidue chi1 chi beta x at hboundary
  have hIright :
      I * right =
        (2 * Real.pi * I) * goldfeldContourResidue chi1 chi beta x -
          lower + upper + I * left := by
    linear_combination hboundary
  have hmainMul :
      -I * ((2 * Real.pi * I) *
        goldfeldContourResidue chi1 chi beta x) =
        (((2 * Real.pi : ℝ) : ℂ)) *
          goldfeldContourResidue chi1 chi beta x := by
    calc
      _ = (-I * I) * ((((2 * Real.pi : ℝ) : ℂ)) *
          goldfeldContourResidue chi1 chi beta x) := by
        push_cast
        ring
      _ = _ := by rw [neg_mul, I_mul_I]; simp
  have hleftMul : -I * (I * left) = left := by
    rw [← mul_assoc, neg_mul, I_mul_I]
    simp
  have hrightEq :
      right = (((2 * Real.pi : ℝ) : ℂ)) *
          goldfeldContourResidue chi1 chi beta x +
        I * lower - I * upper + left := by
    calc
      _ = -I * (I * right) := by
        rw [← mul_assoc, neg_mul, I_mul_I]
        simp
      _ = -I * ((2 * Real.pi * I) *
          goldfeldContourResidue chi1 chi beta x -
          lower + upper + I * left) := by rw [hIright]
      _ = _ := by
        rw [mul_add, mul_add, mul_sub, hmainMul, hleftMul]
        ring
  simp only [goldfeldTruncatedVerticalIntegral,
    goldfeldTruncatedLowerIntegral, goldfeldTruncatedUpperIntegral]
  norm_num only [ofReal_neg, ofReal_one]
  change (((2 * Real.pi : ℝ) : ℂ)⁻¹) * right =
    ((((2 * Real.pi : ℝ) : ℂ) * I)⁻¹) * (-lower) +
      (((2 * Real.pi : ℝ) : ℂ)⁻¹) * left +
      ((((2 * Real.pi : ℝ) : ℂ) * I)⁻¹) * upper +
      goldfeldContourResidue chi1 chi beta x
  have hpi : (((2 * Real.pi : ℝ) : ℂ)) ≠ 0 := by
    exact_mod_cast Real.two_pi_pos.ne'
  rw [hrightEq]
  field_simp [hpi, I_ne_zero]
  simp [mul_add, mul_sub, ← mul_assoc, I_mul_I]
  ring

end

section
open Complex Set
open scoped Interval

section GoldfeldHorizontalEdgeLimit

local instance {q₁ q : ℕ} [NeZero q₁] [NeZero q] : NeZero (Nat.lcm q₁ q) :=
  goldfeldLcmNeZero
theorem norm_intervalIntegral_le_const_of_intervalIntegrable
    {f : ℝ → ℂ} {a b M : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b)
    (hpoint : ∀ x ∈ Icc a b, ‖f x‖ ≤ M) :
    ‖∫ x in a..b, f x‖ ≤ M * (b - a) := by
  simpa [mul_comm] using
    (intervalIntegral.norm_integral_le_integral_norm hab).trans
      (intervalIntegral.integral_mono_on hab hf.norm intervalIntegrable_const hpoint)

end GoldfeldHorizontalEdgeLimit
end

section
open Complex Set
open scoped Interval

local instance {q₁ q : ℕ} [NeZero q₁] [NeZero q] : NeZero (Nat.lcm q₁ q) :=
  goldfeldLcmNeZero
theorem exists_norm_intervalIntegral_goldfeldContourIntegrand_horizontal_le :
    ∃ A : ℕ, 57 ≤ A ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (q1 q : ℕ) [NeZero q1] [NeZero q],
        1 < q1 → q1 ≤ q →
        ∀ (chi1 : DirichletCharacter ℂ q1)
          (chi : DirichletCharacter ℂ q),
          chi1 ≠ 1 → chi ≠ 1 →
          DirichletCharacter.mul chi1 chi ≠ 1 →
          ∀ (beta x T : ℝ),
            0 ≤ beta → beta ≤ 1 → 1 ≤ x → 1 ≤ T →
            DirichletCharacter.LFunction chi1 (beta : ℂ) = 0 →
            (‖∫ sigma in (-1)..2,
              goldfeldContourIntegrand chi1 chi beta x
                ((sigma : ℂ) + T * I)‖ ≤
                3 * C * (q : ℝ) ^ A * x ^ 2 / (1 + |T|) ^ 2) ∧
            (‖∫ sigma in (-1)..2,
              goldfeldContourIntegrand chi1 chi beta x
                ((sigma : ℂ) - T * I)‖ ≤
                3 * C * (q : ℝ) ^ A * x ^ 2 / (1 + |T|) ^ 2) := by
  obtain ⟨A, hA, C, hC, hpoint⟩ :=
    exists_norm_goldfeldContourIntegrand_horizontal_le
  refine ⟨A, hA, C, hC, ?_⟩
  intro q1 q _ _ hq1 hq1q chi1 chi hchi1 hchi hcross
    beta x T hbeta0 hbeta1 hx hT hzero
  have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one hT
  have hTabs : 1 ≤ |T| := by simpa [abs_of_pos hTpos] using hT
  have hraw := intervalIntegrable_goldfeldContourIntegrand_horizontal
    (beta := beta) hchi1 hchi hcross (zero_lt_one.trans_le hx) hT hzero
  have hplusBound : ∀ sigma ∈ Icc (-(1 : ℝ)) 2,
      ‖goldfeldContourIntegrand chi1 chi beta x
        ((sigma : ℂ) + T * I)‖ ≤
        C * (q : ℝ) ^ A * x ^ 2 / (1 + |T|) ^ 2 := by
    intro sigma hsigma
    exact hpoint q1 q hq1 hq1q chi1 chi hchi1 hchi hcross
      beta x sigma T hbeta0 hbeta1 hx hsigma hTabs
  have hminusBound : ∀ sigma ∈ Icc (-(1 : ℝ)) 2,
      ‖goldfeldContourIntegrand chi1 chi beta x
        ((sigma : ℂ) - T * I)‖ ≤
        C * (q : ℝ) ^ A * x ^ 2 / (1 + |T|) ^ 2 := by
    intro sigma hsigma
    have h := hpoint q1 q hq1 hq1q chi1 chi hchi1 hchi hcross
      beta x sigma (-T) hbeta0 hbeta1 hx hsigma
      (by simpa [abs_of_pos hTpos, abs_neg] using hT)
    simpa [sub_eq_add_neg, abs_neg] using h
  have hplus := norm_intervalIntegral_le_const_of_intervalIntegrable
    (by norm_num : (-1 : ℝ) ≤ 2) hraw.1 hplusBound
  have hminus := norm_intervalIntegral_le_const_of_intervalIntegrable
    (by norm_num : (-1 : ℝ) ≤ 2) hraw.2 hminusBound
  constructor
  · calc
      ‖∫ sigma in (-1)..2,
          goldfeldContourIntegrand chi1 chi beta x
            ((sigma : ℂ) + T * I)‖ ≤
          (C * (q : ℝ) ^ A * x ^ 2 / (1 + |T|) ^ 2) *
            ((2 : ℝ) - (-1)) := hplus
      _ = 3 * C * (q : ℝ) ^ A * x ^ 2 / (1 + |T|) ^ 2 := by ring
  · calc
      ‖∫ sigma in (-1)..2,
          goldfeldContourIntegrand chi1 chi beta x
            ((sigma : ℂ) - T * I)‖ ≤
          (C * (q : ℝ) ^ A * x ^ 2 / (1 + |T|) ^ 2) *
            ((2 : ℝ) - (-1)) := hminus
      _ = 3 * C * (q : ℝ) ^ A * x ^ 2 / (1 + |T|) ^ 2 := by ring

theorem exists_tendsto_goldfeldContourIntegrand_horizontal_integrals_zero :
    ∃ A : ℕ, 57 ≤ A ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (q1 q : ℕ) [NeZero q1] [NeZero q],
        1 < q1 → q1 ≤ q →
        ∀ (chi1 : DirichletCharacter ℂ q1)
          (chi : DirichletCharacter ℂ q),
          chi1 ≠ 1 → chi ≠ 1 →
          DirichletCharacter.mul chi1 chi ≠ 1 →
          ∀ (beta x : ℝ),
            0 ≤ beta → beta ≤ 1 → 1 ≤ x →
            DirichletCharacter.LFunction chi1 (beta : ℂ) = 0 →
            Tendsto
              (fun T : ℝ => ∫ sigma in (-1)..2,
                goldfeldContourIntegrand chi1 chi beta x
                  ((sigma : ℂ) + T * I)) atTop (𝓝 0) ∧
            Tendsto
              (fun T : ℝ => -(∫ sigma in (-1)..2,
                goldfeldContourIntegrand chi1 chi beta x
                  ((sigma : ℂ) - T * I))) atTop (𝓝 0) := by
  obtain ⟨A, hA, C, hC, hbound⟩ :=
    exists_norm_intervalIntegral_goldfeldContourIntegrand_horizontal_le
  refine ⟨A, hA, C, hC, ?_⟩
  intro q1 q _ _ hq1 hq1q chi1 chi hchi1 hchi hcross
    beta x hbeta0 hbeta1 hx hzero
  let K : ℝ := 3 * C * (q : ℝ) ^ A * x ^ 2
  have hlinear : Tendsto (fun T : ℝ => 1 + T) atTop atTop := by
    simpa [add_comm] using
      (tendsto_atTop_add_const_right atTop (1 : ℝ)
        (tendsto_id : Tendsto (fun T : ℝ => T) atTop atTop))
  have hsquare : Tendsto (fun T : ℝ => (1 + T) ^ 2) atTop atTop := by
    have h := tendsto_mul_self_atTop.comp hlinear
    simpa [Function.comp_def, pow_two] using h
  have hdecay : Tendsto (fun T : ℝ => K / (1 + T) ^ 2)
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hsquare
  have hupperNorm : Tendsto
      (fun T : ℝ => ‖∫ sigma in (-1)..2,
        goldfeldContourIntegrand chi1 chi beta x
          ((sigma : ℂ) + T * I)‖) atTop (𝓝 0) := by
    apply squeeze_zero' (g := fun T : ℝ => K / (1 + T) ^ 2)
    · exact Eventually.of_forall fun _ => norm_nonneg _
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
      have h := (hbound q1 q hq1 hq1q chi1 chi hchi1 hchi hcross
        beta x T hbeta0 hbeta1 hx hT hzero).1
      simpa [K, abs_of_nonneg (zero_le_one.trans hT)] using h
    · exact hdecay
  have hlowerNorm : Tendsto
      (fun T : ℝ => ‖-(∫ sigma in (-1)..2,
        goldfeldContourIntegrand chi1 chi beta x
          ((sigma : ℂ) - T * I))‖) atTop (𝓝 0) := by
    apply squeeze_zero' (g := fun T : ℝ => K / (1 + T) ^ 2)
    · exact Eventually.of_forall fun _ => norm_nonneg _
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
      have h := (hbound q1 q hq1 hq1q chi1 chi hchi1 hchi hcross
        beta x T hbeta0 hbeta1 hx hT hzero).2
      simpa [K, norm_neg, abs_of_nonneg (zero_le_one.trans hT)] using h
    · exact hdecay
  exact ⟨tendsto_zero_iff_norm_tendsto_zero.mpr hupperNorm,
    tendsto_zero_iff_norm_tendsto_zero.mpr hlowerNorm⟩

end

section
open Complex

section GoldfeldContourLimit

local instance {q₁ q : ℕ} [NeZero q₁] [NeZero q] : NeZero (Nat.lcm q₁ q) :=
  goldfeldLcmNeZero
theorem continuous_goldfeldRightLineMultiplier
    {q1 q : ℕ} [NeZero q1] [NeZero q]
    (chi1 : DirichletCharacter ℂ q1)
    (chi : DirichletCharacter ℂ q)
    {beta x : ℝ} (hbeta : -1 < beta) (hx : 0 < x) :
    Continuous (fun t : ℝ =>
      goldfeldFourFactorLFunction chi1 chi
          (((2 : ℂ) + t * I) + (beta : ℂ)) *
        (x : ℂ) ^ ((2 : ℂ) + t * I)) := by
  let s : ℝ → ℂ := fun t => (2 : ℂ) + t * I
  have hs : Continuous s := by fun_prop
  have hshift : Continuous (fun t : ℝ => s t + (beta : ℂ)) :=
    hs.add continuous_const
  have hnotOne (t : ℝ) : s t + (beta : ℂ) ≠ 1 := by
    intro h
    have hre := congrArg Complex.re h
    simp [s] at hre
    linarith
  have hzeta : Continuous (fun t : ℝ =>
      riemannZeta (s t + (beta : ℂ))) := by
    rw [continuous_iff_continuousAt]
    intro t
    simpa [Function.comp_def] using
      (differentiableAt_riemannZeta (hnotOne t)).continuousAt.comp
        (f := fun u : ℝ => s u + (beta : ℂ)) hshift.continuousAt
  have hchi1 : Continuous (fun t : ℝ =>
      DirichletCharacter.LFunction chi1 (s t + (beta : ℂ))) := by
    rw [continuous_iff_continuousAt]
    intro t
    simpa [Function.comp_def] using
      (DirichletCharacter.differentiableAt_LFunction chi1
        (s t + (beta : ℂ)) (.inl (hnotOne t))).continuousAt.comp
          (f := fun u : ℝ => s u + (beta : ℂ)) hshift.continuousAt
  have hchi : Continuous (fun t : ℝ =>
      DirichletCharacter.LFunction chi (s t + (beta : ℂ))) := by
    rw [continuous_iff_continuousAt]
    intro t
    simpa [Function.comp_def] using
      (DirichletCharacter.differentiableAt_LFunction chi
        (s t + (beta : ℂ)) (.inl (hnotOne t))).continuousAt.comp
          (f := fun u : ℝ => s u + (beta : ℂ)) hshift.continuousAt
  have hcross : Continuous (fun t : ℝ =>
      DirichletCharacter.LFunction (DirichletCharacter.mul chi1 chi)
        (s t + (beta : ℂ))) := by
    rw [continuous_iff_continuousAt]
    intro t
    simpa [Function.comp_def] using
      (DirichletCharacter.differentiableAt_LFunction
        (DirichletCharacter.mul chi1 chi)
        (s t + (beta : ℂ)) (.inl (hnotOne t))).continuousAt.comp
          (f := fun u : ℝ => s u + (beta : ℂ)) hshift.continuousAt
  have hxpow : Continuous (fun t : ℝ => (x : ℂ) ^ (s t)) :=
    continuous_const.cpow hs fun _ => Complex.ofReal_mem_slitPlane.mpr hx
  have hfour := (((hzeta.mul hchi1).mul hchi).mul hcross)
  change Continuous (fun t : ℝ =>
    (((riemannZeta (s t + (beta : ℂ)) *
      DirichletCharacter.LFunction chi1 (s t + (beta : ℂ))) *
      DirichletCharacter.LFunction chi (s t + (beta : ℂ))) *
      DirichletCharacter.LFunction (DirichletCharacter.mul chi1 chi)
        (s t + (beta : ℂ))) * (x : ℂ) ^ (s t))
  exact hfour.mul hxpow

theorem tendsto_goldfeldTruncatedVerticalIntegral_of_verticalIntegrable
    {q1 q : ℕ} [NeZero q1] [NeZero q]
    (chi1 : DirichletCharacter ℂ q1)
    (chi : DirichletCharacter ℂ q)
    (beta x alpha : ℝ)
    (hvertical : VerticalIntegrable
      (goldfeldContourIntegrand chi1 chi beta x) alpha) :
    Tendsto
      (goldfeldTruncatedVerticalIntegral chi1 chi beta x alpha)
      atTop
      (𝓝 (goldfeldVerticalIntegral chi1 chi beta x alpha)) := by
  let f : ℝ → ℂ := fun t =>
    goldfeldContourIntegrand chi1 chi beta x
      ((alpha : ℂ) + t * I)
  have hraw : Integrable f := by
    simpa [VerticalIntegrable, f] using hvertical
  have hlimit := MeasureTheory.intervalIntegral_tendsto_integral hraw
    tendsto_neg_atTop_atBot tendsto_id
  have hnormalized := hlimit.const_mul (((2 * Real.pi : ℝ) : ℂ)⁻¹)
  change Tendsto
    (fun T : ℝ => (((2 * Real.pi : ℝ) : ℂ)⁻¹) *
      ∫ t in (-T)..T, f t) atTop
    (𝓝 ((((2 * Real.pi : ℝ) : ℂ)⁻¹) * ∫ t : ℝ, f t))
  exact hnormalized

end GoldfeldContourLimit
end

section
open Complex

local instance {q₁ q : ℕ} [NeZero q₁] [NeZero q] : NeZero (Nat.lcm q₁ q) :=
  goldfeldLcmNeZero
theorem goldfeldContourIntegrand_two_verticalIntegrable
    {q1 q : ℕ} [NeZero q1] [NeZero q]
    (chi1 : DirichletCharacter ℂ q1)
    (chi : DirichletCharacter ℂ q)
    {beta x : ℝ} (hbeta : -1 < beta) (hx : 0 < x) :
    VerticalIntegrable
      (goldfeldContourIntegrand chi1 chi beta x) 2 := by
  let a : ℕ → ℂ := goldfeldBetaCoefficient chi1 chi beta
  let s : ℝ → ℂ := fun t => (2 : ℂ) + t * I
  let phiLine : ℝ → ℂ := fun t => goldfeldPlateauMellin (s t)
  let multiplier : ℝ → ℂ := fun t =>
    goldfeldFourFactorLFunction chi1 chi (s t + (beta : ℂ)) *
      (x : ℂ) ^ (s t)
  have hsum : LSeriesSummable a (2 : ℂ) := by
    apply (goldfeldBetaCoefficient_LSeriesHasSum
      chi1 chi beta (s := (2 : ℂ)) ?_).LSeriesSummable
    norm_num
    linarith
  let K : ℝ := ∑' n : ℕ, ‖LSeries.term a (2 : ℂ) n‖
  have hfactor (t : ℝ) :
      ‖goldfeldFourFactorLFunction chi1 chi
        (s t + (beta : ℂ))‖ ≤ K := by
    have hsReal : 1 < ((s t + (beta : ℂ))).re := by
      simp [s]
      linarith
    have hseries := goldfeldBetaCoefficient_LSeriesHasSum
      chi1 chi beta (s := s t) hsReal
    have hline : LSeriesSummable a (s t) := by
      simpa [a] using hseries.LSeriesSummable
    have hlineNorm : Summable fun n : ℕ => ‖LSeries.term a (s t) n‖ :=
      summable_norm_iff.mpr hline
    calc
      ‖goldfeldFourFactorLFunction chi1 chi
          (s t + (beta : ℂ))‖ = ‖LSeries a (s t)‖ := by
            rw [hseries.LSeries_eq]
      _ ≤ ∑' n : ℕ, ‖LSeries.term a (s t) n‖ :=
        norm_tsum_le_tsum_norm hlineNorm
      _ = K := by
        apply tsum_congr
        intro n
        simp only [LSeries.norm_term_eq]
        congr 2
        simp [s]
  have hmultiplierContinuous : Continuous multiplier := by
    simpa [multiplier, s] using
      continuous_goldfeldRightLineMultiplier chi1 chi hbeta hx
  have hmultiplierBound : ∀ᵐ t : ℝ, ‖multiplier t‖ ≤ K * x ^ 2 :=
    ae_of_all _ fun t => by
      simp only [multiplier, norm_mul]
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]
      have hxpow : x ^ (s t).re = x ^ 2 := by
        rw [show (s t).re = 2 by simp [s], Real.rpow_two]
      rw [hxpow]
      exact mul_le_mul_of_nonneg_right (hfactor t) (sq_nonneg x)
  have hphi : Integrable phiLine := by
    simpa [phiLine, s, VerticalIntegrable] using
      (verticalIntegrable_goldfeldPlateauMellin (alpha := 2) (by norm_num))
  have hproduct : Integrable fun t => phiLine t * multiplier t :=
    hphi.mul_bdd hmultiplierContinuous.aestronglyMeasurable
      hmultiplierBound
  rw [VerticalIntegrable]
  refine hproduct.congr (ae_of_all _ fun t => ?_)
  change phiLine t * multiplier t =
    goldfeldContourIntegrand chi1 chi beta x (s t)
  have hPhi := goldfeldMellinContinuationData.agrees_on_right
    (s := s t) (by simp [s])
  rw [goldfeldContourIntegrand, hPhi]
  simp only [phiLine, multiplier, s]
  ring

theorem tendsto_goldfeldContourIntegrand_truncated_vertical_two
    {q1 q : ℕ} [NeZero q1] [NeZero q]
    (chi1 : DirichletCharacter ℂ q1)
    (chi : DirichletCharacter ℂ q)
    {beta x : ℝ} (hbeta : -1 < beta) (hx : 0 < x) :
    Tendsto
      (goldfeldTruncatedVerticalIntegral chi1 chi beta x 2)
      atTop
      (𝓝 (goldfeldVerticalIntegral chi1 chi beta x 2)) :=
  tendsto_goldfeldTruncatedVerticalIntegral_of_verticalIntegrable
    chi1 chi beta x 2
      (goldfeldContourIntegrand_two_verticalIntegrable
        chi1 chi hbeta hx)

theorem tendsto_goldfeldContourIntegrand_truncated_vertical_neg_one
    {q1 q : ℕ} [NeZero q1] [NeZero q]
    (hq1 : 1 < q1) (hq1q : q1 ≤ q)
    (chi1 : DirichletCharacter ℂ q1)
    (chi : DirichletCharacter ℂ q)
    (hchi1 : chi1 ≠ 1) (hchi : chi ≠ 1)
    (hcross : DirichletCharacter.mul chi1 chi ≠ 1)
    {beta x : ℝ} (hbeta0 : 0 ≤ beta) (hbeta1 : beta ≤ 1)
    (hx : 1 ≤ x) :
    Tendsto
      (goldfeldTruncatedVerticalIntegral chi1 chi beta x (-1))
      atTop
      (𝓝 (goldfeldVerticalIntegral chi1 chi beta x (-1))) :=
  tendsto_goldfeldTruncatedVerticalIntegral_of_verticalIntegrable
    chi1 chi beta x (-1)
      (goldfeldContourIntegrand_leftLine_verticalIntegrable
        hq1 hq1q chi1 chi hchi1 hchi hcross hbeta0 hbeta1 hx)

theorem goldfeldVerticalIntegral_two_eq_residue_add_neg_one
    {q1 q : ℕ} [NeZero q1] [NeZero q]
    (hq1 : 1 < q1) (hq1q : q1 ≤ q)
    (chi1 : DirichletCharacter ℂ q1)
    (chi : DirichletCharacter ℂ q)
    (hchi1 : chi1 ≠ 1) (hchi : chi ≠ 1)
    (hcross : DirichletCharacter.mul chi1 chi ≠ 1)
    {beta x : ℝ}
    (hbeta0 : 0 ≤ beta) (hbeta1 : beta < 1)
    (hx : 1 ≤ x)
    (hzero : DirichletCharacter.LFunction chi1 (beta : ℂ) = 0) :
    goldfeldVerticalIntegral chi1 chi beta x 2 =
      goldfeldContourResidue chi1 chi beta x +
        goldfeldVerticalIntegral chi1 chi beta x (-1) := by
  have hxpos : 0 < x := zero_lt_one.trans_le hx
  have hright := tendsto_goldfeldContourIntegrand_truncated_vertical_two
    chi1 chi (show -1 < beta by linarith) hxpos
  have hleft := tendsto_goldfeldContourIntegrand_truncated_vertical_neg_one
    hq1 hq1q chi1 chi hchi1 hchi hcross hbeta0 hbeta1.le hx
  obtain ⟨_A, _hA, _C, _hC, hhorizontal⟩ :=
    exists_tendsto_goldfeldContourIntegrand_horizontal_integrals_zero
  have hedges := hhorizontal q1 q hq1 hq1q chi1 chi
    hchi1 hchi hcross beta x hbeta0 hbeta1.le hx hzero
  have hlower : Tendsto
      (goldfeldTruncatedLowerIntegral chi1 chi beta x)
      atTop (𝓝 0) := by
    have h := hedges.2.const_mul
      ((((2 * Real.pi : ℝ) : ℂ) * I)⁻¹)
    change Tendsto (fun T : ℝ =>
      ((((2 * Real.pi : ℝ) : ℂ) * I)⁻¹) *
        (-(∫ sigma in (-1)..2,
          goldfeldContourIntegrand chi1 chi beta x
            ((sigma : ℂ) - T * I)))) atTop (𝓝 0)
    simpa only [mul_zero] using h
  have hupper : Tendsto
      (goldfeldTruncatedUpperIntegral chi1 chi beta x)
      atTop (𝓝 0) := by
    have h := hedges.1.const_mul
      ((((2 * Real.pi : ℝ) : ℂ) * I)⁻¹)
    change Tendsto (fun T : ℝ =>
      ((((2 * Real.pi : ℝ) : ℂ) * I)⁻¹) *
        ∫ sigma in (-1)..2,
          goldfeldContourIntegrand chi1 chi beta x
            ((sigma : ℂ) + T * I)) atTop (𝓝 0)
    simpa only [mul_zero] using h
  let rhs : ℝ → ℂ := fun T =>
    goldfeldTruncatedLowerIntegral chi1 chi beta x T +
      goldfeldTruncatedVerticalIntegral chi1 chi beta x (-1) T +
      goldfeldTruncatedUpperIntegral chi1 chi beta x T +
      goldfeldContourResidue chi1 chi beta x
  have hrhs : Tendsto rhs atTop
      (𝓝 (goldfeldVerticalIntegral chi1 chi beta x (-1) +
        goldfeldContourResidue chi1 chi beta x)) := by
    have hconstant : Tendsto
        (fun _ : ℝ => goldfeldContourResidue chi1 chi beta x) atTop
        (𝓝 (goldfeldContourResidue chi1 chi beta x)) :=
      tendsto_const_nhds
    have h := ((hlower.add hleft).add hupper).add hconstant
    simpa [rhs] using h
  have heq :
      (goldfeldTruncatedVerticalIntegral chi1 chi beta x 2) =ᶠ[atTop]
        rhs := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    exact goldfeldContourIntegrand_truncated_rectangle_decomposition
      chi1 chi hchi1 hchi hcross hbeta0 hbeta1 hxpos hT hzero
  have hright' := hright.congr' heq
  have hresult := tendsto_nhds_unique hright' hrhs
  simpa [add_comm] using hresult

theorem goldfeldSmoothedSum_eq_residue_add_verticalIntegral_neg_one
    {q1 q : ℕ} [NeZero q1] [NeZero q]
    (hq1 : 1 < q1) (hq1q : q1 ≤ q)
    (chi1 : DirichletCharacter ℂ q1)
    (chi : DirichletCharacter ℂ q)
    (hchi1 : chi1 ≠ 1) (hchi : chi ≠ 1)
    (hcross : DirichletCharacter.mul chi1 chi ≠ 1)
    {beta x : ℝ}
    (hbeta0 : 0 ≤ beta) (hbeta1 : beta < 1)
    (hx : 1 ≤ x)
    (hzero : DirichletCharacter.LFunction chi1 (beta : ℂ) = 0) :
    goldfeldSmoothedSum chi1 chi beta x =
      goldfeldContourResidue chi1 chi beta x +
        goldfeldVerticalIntegral chi1 chi beta x (-1) := by
  rw [goldfeldSmoothedSum_eq_verticalIntegral_two
    chi1 chi (show -1 < beta by linarith) hx]
  exact goldfeldVerticalIntegral_two_eq_residue_add_neg_one
    hq1 hq1q chi1 chi hchi1 hchi hcross hbeta0 hbeta1 hx hzero

end

section
open scoped ArithmeticFunction.Moebius

section ImprimitivePolyaVinogradovPrefix

theorem card_divisors_le_two_mul_sqrt
    {n : ℕ} (hn : 0 < n) :
    n.divisors.card ≤ 2 * Nat.sqrt n := by
  classical
  let small := n.divisors.filter fun d ↦ d ≤ Nat.sqrt n
  let large := n.divisors.filter fun d ↦ ¬d ≤ Nat.sqrt n
  have hsmall : small.card ≤ (Finset.Icc 1 (Nat.sqrt n)).card := by
    apply Finset.card_le_card
    intro d hd
    simp only [small, Finset.mem_filter] at hd
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd.1, hd.2⟩
  have hlarge : large.card ≤ (Finset.Icc 1 (Nat.sqrt n)).card := by
    refine Finset.card_le_card_of_injOn (fun d ↦ n / d) ?_ ?_
    · intro d hd
      simp only [large, Finset.mem_coe, Finset.mem_filter] at hd
      have hdDvd : d ∣ n := (Nat.mem_divisors.mp hd.1).1
      have hdPos : 0 < d := Nat.pos_of_mem_divisors hd.1
      have hquotPos : 0 < n / d :=
        Nat.div_pos (Nat.le_of_dvd hn hdDvd) hdPos
      have hfactor : n = d * (n / d) := (Nat.mul_div_cancel' hdDvd).symm
      exact Finset.mem_Icc.mpr
        ⟨hquotPos, (Nat.le_sqrt_of_eq_mul hfactor).resolve_left hd.2⟩
    · intro d₁ hd₁ d₂ hd₂ heq
      have h₁ := Nat.div_div_self
        (Nat.mem_divisors.mp (Finset.mem_filter.mp hd₁).1).1 hn.ne'
      have h₂ := Nat.div_div_self
        (Nat.mem_divisors.mp (Finset.mem_filter.mp hd₂).1).1 hn.ne'
      exact h₁.symm.trans ((congrArg (fun d : ℕ => n / d) heq).trans h₂)
  have hsmall' : small.card ≤ Nat.sqrt n := by
    simpa only [Nat.card_Icc, Nat.add_sub_cancel] using hsmall
  have hlarge' : large.card ≤ Nat.sqrt n := by
    simpa only [Nat.card_Icc, Nat.add_sub_cancel] using hlarge
  have hpartition : small.card + large.card = n.divisors.card := by
    simpa [small, large] using
      (Finset.card_filter_add_card_filter_not (s := n.divisors)
        (fun d ↦ d ≤ Nat.sqrt n))
  omega

theorem divisors_gcd_eq_filter
    {n r : ℕ} (hn : 0 < n) (hr : 0 < r) :
    (n.gcd r).divisors = r.divisors.filter (fun a ↦ a ∣ n) := by
  ext a
  simp [Nat.mem_divisors, Nat.dvd_gcd_iff, hr.ne',
    (Nat.gcd_pos_of_pos_left r hn).ne', and_comm]

theorem sum_moebius_divisors_eq_coprimeIndicator
    {n r : ℕ} (hn : 0 < n) (hr : 0 < r) :
    (∑ a ∈ r.divisors,
      if a ∣ n then
        ((ArithmeticFunction.moebius a : ℤ) : ℂ)
      else 0) =
      if n.Coprime r then 1 else 0 := by
  rw [← Finset.sum_filter,
    ← divisors_gcd_eq_filter hn hr]
  change (∑ a ∈ (n.gcd r).divisors,
    (ArithmeticFunction.moebius : ArithmeticFunction ℂ) a) = _
  rw [← ArithmeticFunction.coe_mul_zeta_apply,
    ArithmeticFunction.coe_moebius_mul_coe_zeta]
  by_cases hcop : n.Coprime r <;> simp [hcop]

theorem character_eq_primitive_mul_coprimeIndicator
    {q : ℕ} (chi : DirichletCharacter ℂ q) (n : ℕ) :
    chi n = chi.primitiveCharacter n *
      (if n.Coprime (q / chi.conductor) then 1 else 0) := by
  have hdvd : chi.conductor ∣ q := chi.conductor_dvd_level
  have hfactor : chi.conductor * (q / chi.conductor) = q :=
    Nat.mul_div_cancel' hdvd
  by_cases hnr : n.Coprime (q / chi.conductor)
  · rw [ite_eq_left hnr, mul_one]
    by_cases hnd : n.Coprime chi.conductor
    · have hnq : n.Coprime q := by
        rw [← hfactor, Nat.coprime_mul_iff_right]
        exact ⟨hnd, hnr⟩
      simpa only [Int.cast_natCast] using
        (chi.primitiveCharacter_apply_of_isCoprime
          (Nat.isCoprime_iff_coprime.mpr hnq)).symm
    · have hnq : ¬n.Coprime q := by
        rw [← hfactor, Nat.coprime_mul_iff_right]
        exact fun h ↦ hnd h.1
      have hchiZero : chi (n : ℤ) = 0 :=
        (DirichletCharacter.apply_eq_zero_iff chi (n : ℤ)).2
          (fun h ↦ hnq (Nat.isCoprime_iff_coprime.mp h))
      have hpsiZero : chi.primitiveCharacter (n : ℤ) = 0 :=
        (DirichletCharacter.apply_eq_zero_iff chi.primitiveCharacter (n : ℤ)).2
          (fun h ↦ hnd (Nat.isCoprime_iff_coprime.mp h))
      simpa only [Int.cast_natCast] using hchiZero.trans hpsiZero.symm
  · rw [ite_eq_right hnr, mul_zero]
    have hnq : ¬n.Coprime q := by
      rw [← hfactor, Nat.coprime_mul_iff_right]
      exact fun h ↦ hnr h.2
    simpa only [Int.cast_natCast] using
      (DirichletCharacter.apply_eq_zero_iff chi (n : ℤ)).2
        (fun h ↦ hnq (Nat.isCoprime_iff_coprime.mp h))

theorem sum_multiples_character
    {d a Y : ℕ} (ha : 0 < a) (psi : DirichletCharacter ℂ d) :
    (∑ n ∈ (Finset.Icc 1 Y).filter (fun n ↦ a ∣ n), psi n) =
      ∑ m ∈ Finset.Icc 1 (Y / a), psi (a * m) := by
  classical
  refine Finset.sum_bij'
    (fun n _ ↦ n / a) (fun m _ ↦ a * m) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    have hnPos : 0 < n := zero_lt_one.trans_le hn.1.1
    exact Finset.mem_Icc.mpr
      ⟨Nat.div_pos (Nat.le_of_dvd hnPos hn.2) ha,
        Nat.div_le_div_right hn.1.2⟩
  · intro m hm
    simp only [Finset.mem_Icc] at hm
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos ha hm.1,
        by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le ha).mp hm.2⟩,
        Nat.dvd_mul_right a m⟩
  · intro n hn
    simp only [Finset.mem_filter] at hn
    exact Nat.mul_div_cancel' hn.2
  · intro m hm
    exact Nat.mul_div_cancel_left m ha
  · intro n hn
    simp only [Finset.mem_filter] at hn
    congr 1
    simpa only [Nat.cast_mul] using
      congrArg (fun k : ℕ ↦ (k : ZMod d))
        (Nat.mul_div_cancel' hn.2).symm

theorem imprimitivePrefix_eq_divisorSum
    {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q) (Y : ℕ) :
    dirichletCharacterIntervalSum 1 Y q chi =
      ∑ a ∈ (q / chi.conductor).divisors,
        (((ArithmeticFunction.moebius a : ℤ) : ℂ) *
            chi.primitiveCharacter a) *
          dirichletCharacterIntervalSum 1 (Y / a) chi.conductor
            chi.primitiveCharacter := by
  classical
  have hdPos : 0 < chi.conductor := Nat.pos_of_ne_zero chi.conductor_ne_zero
  have hrPos : 0 < q / chi.conductor :=
    Nat.div_pos
      (Nat.le_of_dvd (NeZero.pos q) chi.conductor_dvd_level) hdPos
  rw [dirichletCharacterIntervalSum]
  calc
    (∑ n ∈ Finset.Icc 1 Y, chi n) =
        ∑ n ∈ Finset.Icc 1 Y,
          chi.primitiveCharacter n *
            (if n.Coprime (q / chi.conductor) then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro n hn
      exact character_eq_primitive_mul_coprimeIndicator chi n
    _ = ∑ n ∈ Finset.Icc 1 Y,
          chi.primitiveCharacter n *
            (∑ a ∈ (q / chi.conductor).divisors,
              if a ∣ n then
                ((ArithmeticFunction.moebius a : ℤ) : ℂ)
              else 0) := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [sum_moebius_divisors_eq_coprimeIndicator
        (zero_lt_one.trans_le (Finset.mem_Icc.mp hn).1) hrPos]
    _ = ∑ a ∈ (q / chi.conductor).divisors,
          ∑ n ∈ Finset.Icc 1 Y,
            chi.primitiveCharacter n *
              (if a ∣ n then
                ((ArithmeticFunction.moebius a : ℤ) : ℂ)
              else 0) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
    _ = ∑ a ∈ (q / chi.conductor).divisors,
        (((ArithmeticFunction.moebius a : ℤ) : ℂ) *
            chi.primitiveCharacter a) *
          dirichletCharacterIntervalSum 1 (Y / a) chi.conductor
            chi.primitiveCharacter := by
      apply Finset.sum_congr rfl
      intro a ha
      have haPos : 0 < a := Nat.pos_of_mem_divisors ha
      calc
        (∑ n ∈ Finset.Icc 1 Y,
            chi.primitiveCharacter n *
              (if a ∣ n then
                ((ArithmeticFunction.moebius a : ℤ) : ℂ)
              else 0)) =
            ∑ n ∈ (Finset.Icc 1 Y).filter (fun n ↦ a ∣ n),
              chi.primitiveCharacter n *
                ((ArithmeticFunction.moebius a : ℤ) : ℂ) := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro n hn
          by_cases han : a ∣ n <;> simp [han]
        _ = ∑ m ∈ Finset.Icc 1 (Y / a),
              chi.primitiveCharacter (a * m) *
                ((ArithmeticFunction.moebius a : ℤ) : ℂ) := by
          rw [← Finset.sum_mul, sum_multiples_character haPos,
            Finset.sum_mul]
        _ = (((ArithmeticFunction.moebius a : ℤ) : ℂ) *
              chi.primitiveCharacter a) *
            (∑ m ∈ Finset.Icc 1 (Y / a),
              chi.primitiveCharacter m) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro m hm
          rw [map_mul]
          ring
        _ = (((ArithmeticFunction.moebius a : ℤ) : ℂ) *
              chi.primitiveCharacter a) *
            dirichletCharacterIntervalSum 1 (Y / a) chi.conductor
              chi.primitiveCharacter := by
          rw [dirichletCharacterIntervalSum]

end ImprimitivePolyaVinogradovPrefix

theorem norm_dirichletCharacterPrefixSum_le_two_mul_sqrt_mul_log
    {q : ℕ} [NeZero q] (hq : 1 < q)
    (chi : DirichletCharacter ℂ q) (hchi : chi ≠ 1) (Y : ℕ) :
    ‖dirichletCharacterIntervalSum 1 Y q chi‖ ≤
      2 * Real.sqrt (q : ℝ) * Real.log (q : ℝ) := by
  let d := chi.conductor
  let r := q / d
  have hdPos : 0 < d := Nat.pos_of_ne_zero chi.conductor_ne_zero
  have hdDvd : d ∣ q := chi.conductor_dvd_level
  have hfactor : d * r = q := Nat.mul_div_cancel' hdDvd
  have hrPos : 0 < r :=
    Nat.div_pos (Nat.le_of_dvd (NeZero.pos q) hdDvd) hdPos
  have hdNeOne : d ≠ 1 := by
    intro hd
    exact hchi (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr hd)
  have hd : 1 < d := by omega
  have hdLeq : d ≤ q := Nat.le_of_dvd (NeZero.pos q) hdDvd
  let : NeZero d := ⟨hdPos.ne'⟩
  have hscalePos :
      0 < Real.sqrt (d : ℝ) * Real.log (d : ℝ) :=
    mul_pos (Real.sqrt_pos.2 (by exact_mod_cast hdPos))
      (Real.log_pos (by exact_mod_cast hd))
  have hcard : r.divisors.card ≤ 2 * Nat.sqrt r :=
    card_divisors_le_two_mul_sqrt hrPos
  have hcardReal :
      (r.divisors.card : ℝ) ≤ 2 * Real.sqrt (r : ℝ) := by
    calc
      (r.divisors.card : ℝ) ≤ ((2 * Nat.sqrt r : ℕ) : ℝ) := by
        exact_mod_cast hcard
      _ = 2 * (Nat.sqrt r : ℝ) := by norm_num
      _ ≤ 2 * Real.sqrt (r : ℝ) := by
        gcongr
        exact Real.nat_sqrt_le_real_sqrt
  have hsqrt :
      Real.sqrt (d : ℝ) * Real.sqrt (r : ℝ) = Real.sqrt (q : ℝ) := by
    calc
      Real.sqrt (d : ℝ) * Real.sqrt (r : ℝ) =
          Real.sqrt ((d : ℝ) * (r : ℝ)) :=
        (Real.sqrt_mul (by positivity) _).symm
      _ = Real.sqrt (q : ℝ) := by rw [← Nat.cast_mul, hfactor]
  have hlog : Real.log (d : ℝ) ≤ Real.log (q : ℝ) :=
    Real.log_le_log (by exact_mod_cast hdPos) (by exact_mod_cast hdLeq)
  rw [imprimitivePrefix_eq_divisorSum chi Y]
  calc
    _ ≤ ∑ _a ∈ r.divisors,
        Real.sqrt (d : ℝ) * Real.log (d : ℝ) := by
      apply norm_sum_le_of_le
      intro a _ha
      have hmu : ‖((ArithmeticFunction.moebius a : ℤ) : ℂ)‖ ≤ 1 := by
        rcases ArithmeticFunction.moebius_eq_or a with hzero | hone | hneg
        · simp [hzero]
        · simp [hone]
        · simp [hneg]
      have hcoeff :
          ‖((ArithmeticFunction.moebius a : ℤ) : ℂ) *
              chi.primitiveCharacter a‖ ≤ 1 := by
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) hmu).trans
          (chi.primitiveCharacter.norm_le_one a)
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hcoeff).trans
        (norm_dirichletCharacterIntervalSum_lt_sqrt_mul_log
          hd chi.primitiveCharacter chi.primitiveCharacter_isPrimitive 1 (Y / a)).le
    _ = (r.divisors.card : ℝ) *
        (Real.sqrt (d : ℝ) * Real.log (d : ℝ)) := by simp
    _ ≤ (2 * Real.sqrt (r : ℝ)) *
        (Real.sqrt (d : ℝ) * Real.log (d : ℝ)) :=
      mul_le_mul_of_nonneg_right hcardReal hscalePos.le
    _ = 2 * Real.sqrt (q : ℝ) * Real.log (d : ℝ) := by
      calc
        (2 * Real.sqrt (r : ℝ)) *
            (Real.sqrt (d : ℝ) * Real.log (d : ℝ)) =
            2 * (Real.sqrt (d : ℝ) * Real.sqrt (r : ℝ)) *
              Real.log (d : ℝ) := by ring
        _ = 2 * Real.sqrt (q : ℝ) * Real.log (d : ℝ) := by rw [hsqrt]
    _ ≤ 2 * Real.sqrt (q : ℝ) * Real.log (q : ℝ) := by
      gcongr

end

section
open Asymptotics Complex Filter Set
open scoped Real

theorem LFunction_eq_abelIntegral_of_ne_one
    {q : ℕ} [NeZero q] (hq : 1 < q)
    (chi : DirichletCharacter ℂ q) (hchi : chi ≠ 1)
    (s : ℂ) (hs : 0 < s.re) :
    DirichletCharacter.LFunction chi s =
      s * ∫ y in Set.Ioi (1 : ℝ),
        dirichletCharacterIntervalSum 1 ⌊y⌋₊ q chi *
          (y : ℂ) ^ (-(s + 1)) := by
  simpa [dirichletCharacterIntervalSum] using
    LFunction_eq_abelIntegral_of_prefixBound chi hchi
      (2 * Real.sqrt (q : ℝ) * Real.log (q : ℝ))
      (fun n ↦ by
        simpa [dirichletCharacterIntervalSum] using
          norm_dirichletCharacterPrefixSum_le_two_mul_sqrt_mul_log
            hq chi hchi n)
      s hs

end

section
open Complex Set
open scoped Real

section NearOneLFunction

theorem three_le_modulus_of_character_ne_one
    {q : ℕ} [NeZero q]
    (chi : DirichletCharacter ℂ q) (hchi : chi ≠ 1) :
    3 ≤ q := by
  by_contra hq
  have hqPos : 0 < q := NeZero.pos q
  have hqNeOne : q ≠ 1 := fun h ↦ hchi (chi.level_one' h)
  have hqTwo : q = 2 := by omega
  subst q
  have hcard : Nat.card (DirichletCharacter ℂ 2) = 1 := by
    rw [DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
    norm_num
  exact hchi ((Nat.card_eq_one_iff_unique.mp hcard).1.elim chi 1)

theorem one_lt_log_modulus
    {q : ℕ} [NeZero q]
    (chi : DirichletCharacter ℂ q) (hchi : chi ≠ 1) :
    1 < Real.log (q : ℝ) := by
  have hqThree : (3 : ℝ) ≤ q := by
    exact_mod_cast three_le_modulus_of_character_ne_one chi hchi
  exact (by norm_num : (1 : ℝ) < 1.0986122885).trans
    (Real.log_three_gt_d9.trans_le
      (Real.log_le_log (by norm_num) hqThree))

theorem norm_characterIntervalSum_floor_le
    {q : ℕ} (chi : DirichletCharacter ℂ q)
    {y : ℝ} (hy : 1 < y) :
    ‖dirichletCharacterIntervalSum 1 ⌊y⌋₊ q chi‖ ≤ y := by
  refine le_trans ?_ (Nat.floor_le (zero_lt_one.trans hy).le)
  simpa [dirichletCharacterIntervalSum, Nat.card_Icc] using
    norm_sum_le_of_le (Finset.Icc 1 ⌊y⌋₊) (fun n _ => chi.norm_le_one n)

theorem measurable_characterAbelIntegrand
    {q : ℕ} (chi : DirichletCharacter ℂ q) (s : ℂ) :
    AEStronglyMeasurable
      (fun y : ℝ ↦
        dirichletCharacterIntervalSum 1 ⌊y⌋₊ q chi *
          (y : ℂ) ^ (-(s + 1)))
      (volume.restrict (Ioi 1)) := by
  have hPrefix : Measurable
      (fun y : ℝ ↦ dirichletCharacterIntervalSum 1 ⌊y⌋₊ q chi) :=
    (measurable_of_countable
      (fun n : ℕ ↦ dirichletCharacterIntervalSum 1 n q chi)).comp
      Nat.measurable_floor
  have hCpow : ContinuousOn
      (fun y : ℝ ↦ (y : ℂ) ^ (-(s + 1))) (Ioi 1) :=
    continuousOn_of_forall_continuousAt fun y hy ↦
      continuousAt_ofReal_cpow_const y (-(s + 1))
        (Or.inr (zero_lt_one.trans hy).ne')
  exact hPrefix.aestronglyMeasurable.mul
    (hCpow.aestronglyMeasurable measurableSet_Ioi)

theorem integrableOn_characterAbelIntegrand
    {q : ℕ} [NeZero q] (hq : 1 < q)
    (chi : DirichletCharacter ℂ q) (hchi : chi ≠ 1)
    {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn
      (fun y : ℝ ↦
        dirichletCharacterIntervalSum 1 ⌊y⌋₊ q chi *
          (y : ℂ) ^ (-(s + 1)))
      (Ioi 1) := by
  let C := 2 * Real.sqrt (q : ℝ) * Real.log (q : ℝ)
  have hPower : IntegrableOn
      (fun y : ℝ ↦ y ^ (-(s.re + 1))) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  have hMajorant : IntegrableOn
      (fun y : ℝ ↦ C * y ^ (-(s.re + 1))) (Ioi 1) :=
    hPower.const_mul C
  have hBound : ∀ᵐ (y : ℝ) ∂volume.restrict (Ioi 1),
      ‖dirichletCharacterIntervalSum 1 ⌊y⌋₊ q chi *
          (y : ℂ) ^ (-(s + 1))‖ ≤
        C * y ^ (-(s.re + 1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hyPos : 0 < y := zero_lt_one.trans hy
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hyPos]
    simp only [neg_re, add_re, one_re]
    exact mul_le_mul_of_nonneg_right
      (by
        simpa [C] using
          norm_dirichletCharacterPrefixSum_le_two_mul_sqrt_mul_log
            hq chi hchi ⌊y⌋₊)
      (Real.rpow_nonneg hyPos.le _)
  exact hMajorant.mono' (measurable_characterAbelIntegrand chi s) hBound

theorem initial_characterAbelIntegral_le
    {q : ℕ} [NeZero q] (hq : 1 < q)
    (chi : DirichletCharacter ℂ q) (hchi : chi ≠ 1) {s : ℂ}
    (hsRe : 1 - 5 / (16 * Real.log (q : ℝ)) ≤ s.re) :
    ‖∫ y in Ioc (1 : ℝ) q,
        dirichletCharacterIntervalSum 1 ⌊y⌋₊ q chi *
          (y : ℂ) ^ (-(s + 1))‖ ≤
      3 * Real.log (q : ℝ) := by
  let L := Real.log (q : ℝ)
  let f : ℝ → ℂ := fun y ↦
    dirichletCharacterIntervalSum 1 ⌊y⌋₊ q chi *
      (y : ℂ) ^ (-(s + 1))
  let g : ℝ → ℝ := fun y ↦ 3 * y ^ (-1 : ℝ)
  have hqOne : (1 : ℝ) ≤ q := by exact_mod_cast hq.le
  have hqPos : (0 : ℝ) < q := zero_lt_one.trans_le hqOne
  have hLpos : 0 < L := by
    exact Real.log_pos (by exact_mod_cast hq)
  have hLone : 1 < L := one_lt_log_modulus chi hchi
  have hMajorant : IntegrableOn g (Ioc (1 : ℝ) q) := by
    apply (continuousOn_const.mul ?_).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    exact continuousOn_of_forall_continuousAt fun y hy ↦
      Real.continuousAt_rpow_const _ _
        (Or.inl (zero_lt_one.trans_le hy.1).ne')
  have hPoint : ∀ y ∈ Ioc (1 : ℝ) q, ‖f y‖ ≤ g y := by
    intro y hy
    have hyPos : 0 < y := zero_lt_one.trans hy.1
    have hyOne : 1 ≤ y := hy.1.le
    have hdelta : 1 - s.re ≤ 5 / (16 * L) := by
      dsimp [L]
      linarith
    have hpow : y ^ (1 - s.re) ≤ 3 := by
      by_cases hdeltaNonpos : 1 - s.re ≤ 0
      · exact (Real.rpow_le_one_of_one_le_of_nonpos hyOne hdeltaNonpos).trans
          (by norm_num)
      · have hdeltaNonneg : 0 ≤ 1 - s.re := le_of_not_ge hdeltaNonpos
        have hbase : y ^ (1 - s.re) ≤ (q : ℝ) ^ (1 - s.re) :=
          Real.rpow_le_rpow hyPos.le hy.2 hdeltaNonneg
        have hexponent :
            (q : ℝ) ^ (1 - s.re) ≤ (q : ℝ) ^ (5 / (16 * L)) :=
          Real.rpow_le_rpow_of_exponent_le hqOne hdelta
        have heval : (q : ℝ) ^ (5 / (16 * L)) = Real.exp (5 / 16) := by
          rw [Real.rpow_def_of_pos hqPos]
          congr 1
          dsimp [L]
          have hlogNe : Real.log (q : ℝ) ≠ 0 :=
            (Real.log_pos (by exact_mod_cast hq)).ne'
          field_simp [hlogNe]
        calc
          y ^ (1 - s.re) ≤ (q : ℝ) ^ (1 - s.re) := hbase
          _ ≤ (q : ℝ) ^ (5 / (16 * L)) := hexponent
          _ = Real.exp (5 / 16) := heval
          _ ≤ Real.exp 1 := Real.exp_le_exp.mpr (by norm_num)
          _ ≤ 3 := Real.exp_one_lt_three.le
    dsimp [f, g]
    rw [norm_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos hyPos]
    simp only [neg_re, add_re, one_re]
    calc
      ‖dirichletCharacterIntervalSum 1 ⌊y⌋₊ q chi‖ *
          y ^ (-(s.re + 1)) ≤
          y * y ^ (-(s.re + 1)) :=
        mul_le_mul_of_nonneg_right
          (norm_characterIntervalSum_floor_le chi hy.1)
          (Real.rpow_nonneg hyPos.le _)
      _ = y ^ (-s.re) := by
        rw [mul_comm, ← Real.rpow_add_one hyPos.ne']
        congr 1
        ring
      _ = y ^ (-1 : ℝ) * y ^ (1 - s.re) := by
        rw [← Real.rpow_add hyPos]
        congr 1
        ring
      _ ≤ y ^ (-1 : ℝ) * 3 :=
        mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hyPos.le _)
      _ = 3 * y ^ (-1 : ℝ) := by ring
  have hsPos : 0 < s.re := by
    have hfrac : 5 / (16 * L) ≤ 5 / 16 := by
      rw [div_le_iff₀ (by positivity : 0 < 16 * L)]
      nlinarith
    linarith
  have hActual : IntegrableOn f (Ioc (1 : ℝ) q) :=
    (integrableOn_characterAbelIntegrand hq chi hchi hsPos).mono_set
      Ioc_subset_Ioi_self
  calc
    ‖∫ y in Ioc (1 : ℝ) q, f y‖ ≤
        ∫ y in Ioc (1 : ℝ) q, ‖f y‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y in Ioc (1 : ℝ) q, g y :=
      setIntegral_mono_on hActual.norm hMajorant measurableSet_Ioc hPoint
    _ = 3 * Real.log (q : ℝ) := by
      rw [integral_const_mul]
      rw [← intervalIntegral.integral_of_le hqOne]
      simp_rw [Real.rpow_neg_one]
      rw [integral_inv_of_pos zero_lt_one hqPos]
      simp

theorem tail_characterAbelIntegral_le
    {q : ℕ} [NeZero q] (hq : 1 < q)
    (chi : DirichletCharacter ℂ q) (hchi : chi ≠ 1)
    {s : ℂ} (hsRe : 1 - 5 / (16 * Real.log (q : ℝ)) ≤ s.re) :
    ‖∫ y in Ioi (q : ℝ),
        dirichletCharacterIntervalSum 1 ⌊y⌋₊ q chi *
          (y : ℂ) ^ (-(s + 1))‖ ≤
      4 * Real.log (q : ℝ) := by
  let L := Real.log (q : ℝ)
  let C := 2 * Real.sqrt (q : ℝ) * L
  let f : ℝ → ℂ := fun y ↦
    dirichletCharacterIntervalSum 1 ⌊y⌋₊ q chi *
      (y : ℂ) ^ (-(s + 1))
  let g : ℝ → ℝ := fun y ↦ C * y ^ (-(s.re + 1))
  have hqThree := three_le_modulus_of_character_ne_one chi hchi
  have hqOne : (1 : ℝ) ≤ q := by exact_mod_cast hqThree.trans' (by norm_num)
  have hqPos : (0 : ℝ) < q := zero_lt_one.trans_le hqOne
  have hLone : 1 < L := one_lt_log_modulus chi hchi
  have hLpos : 0 < L := zero_lt_one.trans hLone
  have hfrac : 5 / (16 * L) ≤ 5 / 16 := by
    rw [div_le_iff₀ (by positivity : 0 < 16 * L)]
    nlinarith
  have hsLower : (11 / 16 : ℝ) ≤ s.re := by
    dsimp [L] at hfrac
    linarith
  have hsPos : 0 < s.re := by linarith
  have hCnonneg : 0 ≤ C := by positivity
  have hPower : IntegrableOn (fun y : ℝ ↦ y ^ (-(s.re + 1))) (Ioi q) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) hqPos
  have hMajorant : IntegrableOn g (Ioi (q : ℝ)) := hPower.const_mul C
  have hPoint : ∀ y ∈ Ioi (q : ℝ), ‖f y‖ ≤ g y := by
    intro y hy
    have hyPos : 0 < y := hqPos.trans hy
    dsimp [f, g, C]
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hyPos]
    simp only [neg_re, add_re, one_re]
    exact mul_le_mul_of_nonneg_right
      (norm_dirichletCharacterPrefixSum_le_two_mul_sqrt_mul_log
        hq chi hchi ⌊y⌋₊)
      (Real.rpow_nonneg hyPos.le _)
  have hActual : IntegrableOn f (Ioi (q : ℝ)) :=
    (integrableOn_characterAbelIntegrand hq chi hchi hsPos).mono_set
      (Ioi_subset_Ioi hqOne)
  have hnormIntegral :
      ‖∫ y in Ioi (q : ℝ), f y‖ ≤
        C * ((q : ℝ) ^ (-s.re) / s.re) := by
    calc
      ‖∫ y in Ioi (q : ℝ), f y‖ ≤
          ∫ y in Ioi (q : ℝ), ‖f y‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y in Ioi (q : ℝ), g y :=
        setIntegral_mono_on hActual.norm hMajorant measurableSet_Ioi hPoint
      _ = C * ∫ y in Ioi (q : ℝ), y ^ (-(s.re + 1)) := by
        rw [integral_const_mul]
      _ = C * ((q : ℝ) ^ (-s.re) / s.re) := by
        rw [integral_Ioi_rpow_of_lt (by linarith) hqPos]
        congr 1
        field_simp [hsPos.ne']
        ring_nf
  have hsHalf : (1 / 2 : ℝ) ≤ s.re := by linarith
  have hpowProduct :
      Real.sqrt (q : ℝ) * (q : ℝ) ^ (-s.re) ≤ 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hqPos]
    exact Real.rpow_le_one_of_one_le_of_nonpos hqOne (by linarith)
  have hinv : 1 / s.re ≤ 2 := by
    exact (div_le_iff₀ hsPos).2 (by linarith)
  calc
    ‖∫ y in Ioi (q : ℝ), f y‖ ≤
        C * ((q : ℝ) ^ (-s.re) / s.re) := hnormIntegral
    _ = 2 * L *
        (Real.sqrt (q : ℝ) * (q : ℝ) ^ (-s.re)) * (1 / s.re) := by
      dsimp [C]
      ring
    _ ≤ 2 * L * 1 * 2 := by
      gcongr
    _ = 4 * Real.log (q : ℝ) := by
      dsimp [L]
      ring

end NearOneLFunction

theorem norm_LFunction_near_one_le
    {q : ℕ} [NeZero q] (hq : 1 < q)
    (chi : DirichletCharacter ℂ q) (hchi : chi ≠ 1)
    {s : ℂ}
    (hsRe : 1 - 5 / (16 * Real.log (q : ℝ)) ≤ s.re)
    (hsNorm : ‖s‖ ≤ 2) :
    ‖DirichletCharacter.LFunction chi s‖ ≤
      32 * Real.log (q : ℝ) := by
  let f : ℝ → ℂ := fun y ↦
    dirichletCharacterIntervalSum 1 ⌊y⌋₊ q chi *
      (y : ℂ) ^ (-(s + 1))
  have hLone := one_lt_log_modulus chi hchi
  have hLpos : 0 < Real.log (q : ℝ) := zero_lt_one.trans hLone
  have hRePos : 0 < s.re := by
    have hfrac : 5 / (16 * Real.log (q : ℝ)) ≤ 5 / 16 := by
      rw [div_le_iff₀ (by positivity : 0 < 16 * Real.log (q : ℝ))]
      nlinarith
    linarith
  have hqOne : (1 : ℝ) ≤ q := by exact_mod_cast hq.le
  have hInitial := initial_characterAbelIntegral_le hq chi hchi hsRe
  have hTail := tail_characterAbelIntegral_le hq chi hchi hsRe
  have hIntegrable := integrableOn_characterAbelIntegrand hq chi hchi hRePos
  have hSplit :
      (∫ y in Ioi (1 : ℝ), f y) =
        (∫ y in Ioc (1 : ℝ) q, f y) +
          (∫ y in Ioi (q : ℝ), f y) := by
    rw [← Ioc_union_Ioi_eq_Ioi hqOne,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hIntegrable.mono_set Ioc_subset_Ioi_self)
        (hIntegrable.mono_set (Ioi_subset_Ioi hqOne))]
  rw [LFunction_eq_abelIntegral_of_ne_one hq chi hchi s hRePos, norm_mul]
  change ‖s‖ * ‖∫ y in Ioi (1 : ℝ), f y‖ ≤ _
  rw [hSplit]
  calc
    ‖s‖ * ‖(∫ y in Ioc (1 : ℝ) q, f y) +
        (∫ y in Ioi (q : ℝ), f y)‖ ≤
      ‖s‖ * (‖∫ y in Ioc (1 : ℝ) q, f y‖ +
        ‖∫ y in Ioi (q : ℝ), f y‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg s)
    _ ≤ 2 * (3 * Real.log (q : ℝ) + 4 * Real.log (q : ℝ)) := by
      gcongr
    _ ≤ 32 * Real.log (q : ℝ) := by nlinarith

theorem norm_deriv_LFunction_ofReal_near_one_le
    {q : ℕ} [NeZero q] (hq : 1 < q)
    (chi : DirichletCharacter ℂ q) (hchi : chi ≠ 1)
    {sigma : ℝ}
    (hsigmaNear :
      1 - 1 / (4 * Real.log (q : ℝ)) ≤ sigma)
    (hsigmaOne : sigma ≤ 1) :
    ‖deriv (DirichletCharacter.LFunction chi) (sigma : ℂ)‖ ≤
      512 * (Real.log (q : ℝ)) ^ 2 := by
  let L := Real.log (q : ℝ)
  let r := 1 / (16 * L)
  have hLone : 1 < L := one_lt_log_modulus chi hchi
  have hLpos : 0 < L := zero_lt_one.trans hLone
  have hrPos : 0 < r := by positivity
  have hrLe : r ≤ 1 / 16 := by
    dsimp [r]
    rw [div_le_iff₀ (by positivity : 0 < 16 * L)]
    nlinarith
  have hsigmaPos : 0 < sigma := by
    have hquarter : 1 / (4 * L) < 1 := by
      rw [div_lt_one (by positivity : 0 < 4 * L)]
      nlinarith
    change 1 - 1 / (4 * L) ≤ sigma at hsigmaNear
    linarith
  have hsphere : ∀ z ∈ sphere (sigma : ℂ) r,
      ‖DirichletCharacter.LFunction chi z‖ ≤ 32 * L := by
    intro z hz
    have hdist : ‖z - (sigma : ℂ)‖ = r := by
      simpa [dist_eq_norm] using mem_sphere.mp hz
    have hreDiff : |z.re - sigma| ≤ r := by
      calc
        |z.re - sigma| = |(z - (sigma : ℂ)).re| := by simp
        _ ≤ ‖z - (sigma : ℂ)‖ := Complex.abs_re_le_norm _
        _ = r := hdist
    have hzRe : 1 - 5 / (16 * L) ≤ z.re := by
      have hrad : r = 1 / (16 * L) := rfl
      rw [hrad] at hreDiff
      have hlower := (abs_le.mp hreDiff).1
      change 1 - 1 / (4 * L) ≤ sigma at hsigmaNear
      have hratio : 1 / (4 * L) = 4 * (1 / (16 * L)) := by
        field_simp [hLpos.ne']
        ring
      rw [hratio] at hsigmaNear
      have hfive : 5 / (16 * L) = 5 * (1 / (16 * L)) := by ring
      rw [hfive]
      linarith
    have hzNorm : ‖z‖ ≤ 2 := by
      calc
        ‖z‖ ≤ ‖(sigma : ℂ)‖ + ‖z - (sigma : ℂ)‖ := by
          simpa [add_comm] using norm_add_le (z - (sigma : ℂ)) (sigma : ℂ)
        _ = sigma + r := by simp [abs_of_pos hsigmaPos, hdist]
        _ ≤ 2 := by linarith
    simpa [L] using norm_LFunction_near_one_le hq chi hchi hzRe hzNorm
  have hCauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    hrPos (DirichletCharacter.differentiable_LFunction hchi).diffContOnCl hsphere
  calc
    ‖deriv (DirichletCharacter.LFunction chi) (sigma : ℂ)‖ ≤
        (32 * L) / r := hCauchy
    _ = 512 * (Real.log (q : ℝ)) ^ 2 := by
      change (32 * L) / (1 / (16 * L)) = 512 * L ^ 2
      field_simp [hLpos.ne']
      ring

end

section
open Set

theorem norm_LFunction_one_sub_ofReal_le
    {q : ℕ} [NeZero q] (hq : 1 < q)
    (chi : DirichletCharacter ℂ q) (hchi : chi ≠ 1)
    {beta : ℝ}
    (hbetaNear :
      1 - 1 / (4 * Real.log (q : ℝ)) ≤ beta)
    (hbetaOne : beta ≤ 1) :
    ‖DirichletCharacter.LFunction chi (1 : ℂ) -
        DirichletCharacter.LFunction chi (beta : ℂ)‖ ≤
      512 * (Real.log (q : ℝ)) ^ 2 * (1 - beta) := by
  let f : ℝ → ℂ := fun sigma ↦
    DirichletCharacter.LFunction chi (sigma : ℂ)
  let f' : ℝ → ℂ := fun sigma ↦
    deriv (DirichletCharacter.LFunction chi) (sigma : ℂ)
  have hderiv : ∀ sigma ∈ Icc beta 1,
      HasDerivWithinAt f (f' sigma) (Icc beta 1) sigma := by
    intro sigma _
    exact ((DirichletCharacter.differentiable_LFunction hchi
      (sigma : ℂ)).hasDerivAt.comp_ofReal).hasDerivWithinAt
  have hbound : ∀ sigma ∈ Ico beta 1,
      ‖f' sigma‖ ≤ 512 * (Real.log (q : ℝ)) ^ 2 := by
    intro sigma hsigma
    dsimp [f']
    apply norm_deriv_LFunction_ofReal_near_one_le hq chi hchi
    · exact hbetaNear.trans hsigma.1
    · exact hsigma.2.le
  have hmean := norm_image_sub_le_of_norm_deriv_le_segment'
    hderiv hbound (1 : ℝ) (right_mem_Icc.mpr hbetaOne)
  simpa [f] using hmean

end

theorem norm_LFunction_one_of_real_zero_le
    {q : ℕ} [NeZero q] (hq : 1 < q)
    (chi : DirichletCharacter ℂ q) (hchi : chi ≠ 1)
    {beta : ℝ} (hbetaOne : beta ≤ 1)
    (hzero : DirichletCharacter.LFunction chi (beta : ℂ) = 0) :
    ‖DirichletCharacter.LFunction chi (1 : ℂ)‖ ≤
      512 * (1 - beta) * (q : ℝ) ^ ((1 - beta) / 2) *
        (Real.log (q : ℝ)) ^ 2 := by
  let L := Real.log (q : ℝ)
  let Q := (q : ℝ) ^ ((1 - beta) / 2)
  have hLpos : 0 < L := by
    exact Real.log_pos (by exact_mod_cast hq)
  have hdelta : 0 ≤ 1 - beta := sub_nonneg.mpr hbetaOne
  have hqOne : (1 : ℝ) ≤ q := by
    exact_mod_cast hq.le
  have hQone : 1 ≤ Q := by
    exact Real.one_le_rpow hqOne (div_nonneg hdelta (by norm_num))
  by_cases hbetaNear : 1 - 1 / (4 * L) ≤ beta
  · have hmean := norm_LFunction_one_sub_ofReal_le hq chi hchi
      (by simpa [L] using hbetaNear) hbetaOne
    have hbase :
        ‖DirichletCharacter.LFunction chi (1 : ℂ)‖ ≤
          512 * L ^ 2 * (1 - beta) := by
      simpa [hzero, L] using hmean
    calc
      ‖DirichletCharacter.LFunction chi (1 : ℂ)‖ ≤
          512 * L ^ 2 * (1 - beta) := hbase
      _ = 512 * (1 - beta) * 1 * L ^ 2 := by ring
      _ ≤ 512 * (1 - beta) * Q * L ^ 2 := by gcongr
      _ = 512 * (1 - beta) * (q : ℝ) ^ ((1 - beta) / 2) *
          (Real.log (q : ℝ)) ^ 2 := rfl
  · have hfar : 1 / (4 * L) < 1 - beta := by
      linarith
    have hvalue :
        ‖DirichletCharacter.LFunction chi (1 : ℂ)‖ ≤ 32 * L := by
      simpa [L] using
        norm_LFunction_near_one_le hq chi hchi (s := (1 : ℂ))
          (by
            have hfrac : 0 ≤ 5 / (16 * L) := by positivity
            simpa [L] using sub_le_self (1 : ℝ) hfrac)
          (by norm_num)
    calc
      ‖DirichletCharacter.LFunction chi (1 : ℂ)‖ ≤ 32 * L := hvalue
      _ ≤ 128 * L := by nlinarith
      _ = 512 * (1 / (4 * L)) * 1 * L ^ 2 := by
        field_simp [hLpos.ne']
        ring
      _ ≤ 512 * (1 - beta) * Q * L ^ 2 := by gcongr
      _ = 512 * (1 - beta) * (q : ℝ) ^ ((1 - beta) / 2) *
          (Real.log (q : ℝ)) ^ 2 := rfl

section
open Complex Set

theorem norm_goldfeldMellinContinuationData_Phi_ofReal_le_two_div
    {delta : ℝ} (hdelta0 : 0 < delta) (hdelta1 : delta ≤ 1) :
    ‖goldfeldMellinContinuationData.Phi (delta : ℂ)‖ ≤ 2 / delta := by
  rw [goldfeldMellinContinuationData.agrees_on_right (by simpa using hdelta0)]
  let f : ℝ → ℂ := fun y =>
    (y : ℂ) ^ (((delta : ℝ) : ℂ) - 1) * (goldfeldPlateau y : ℂ)
  have hfIoi : IntegrableOn f (Ioi (0 : ℝ)) := by
    have hconv := mellinConvergent_goldfeldPlateauComplex
      (s := ((delta : ℝ) : ℂ)) (by simpa using hdelta0)
    rw [MellinConvergent] at hconv
    change IntegrableOn f (Ioi (0 : ℝ)) at hconv
    exact hconv
  have htruncate :
      (∫ y in Ioi (0 : ℝ), f y) = ∫ y in Ioc (0 : ℝ) 2, f y := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := Ioc (0 : ℝ) 2) (t := Ioi 0)
      measurableSet_Ioi
      (fun _ hy => hy.1)
    intro y hy
    have hyTwo : 2 ≤ y :=
      (lt_of_not_ge fun hyLe => hy.2 ⟨hy.1, hyLe⟩).le
    simp [f, goldfeldPlateau_eq_zero hyTwo]
  have hfIoc : IntegrableOn f (Ioc (0 : ℝ) 2) :=
    hfIoi.mono_set (fun _ hy => hy.1)
  have hpowInterval : IntervalIntegrable
      (fun y : ℝ => y ^ (delta - 1)) volume 0 2 :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hpowIoc : IntegrableOn (fun y : ℝ => y ^ (delta - 1))
      (Ioc (0 : ℝ) 2) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).1
      hpowInterval
  have hpoint : ∀ y ∈ Ioc (0 : ℝ) 2, ‖f y‖ ≤ y ^ (delta - 1) := by
    intro y hy
    dsimp only [f]
    rw [norm_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos hy.1]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.one_re]
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (goldfeldPlateau_nonneg y)]
    exact mul_le_of_le_one_right (Real.rpow_nonneg hy.1.le _)
      (goldfeldPlateau_le_one y)
  have heval :
      (∫ y in Ioc (0 : ℝ) 2, y ^ (delta - 1)) =
        (2 : ℝ) ^ delta / delta := by
    calc
      (∫ y in Ioc (0 : ℝ) 2, y ^ (delta - 1)) =
          ∫ y in (0 : ℝ)..2, y ^ (delta - 1) := by
        exact (intervalIntegral.integral_of_le (by norm_num)).symm
      _ = ((2 : ℝ) ^ ((delta - 1) + 1) -
            (0 : ℝ) ^ ((delta - 1) + 1)) / ((delta - 1) + 1) := by
        rw [integral_rpow (Or.inl (by linarith))]
      _ = (2 : ℝ) ^ delta / delta := by
        rw [show delta - 1 + 1 = delta by ring,
          Real.zero_rpow hdelta0.ne']
        ring
  have hpow : (2 : ℝ) ^ delta ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1 : ℝ) ≤ 2) hdelta1
  rw [goldfeldPlateauMellin, mellin]
  change ‖∫ y in Ioi (0 : ℝ), f y‖ ≤ 2 / delta
  rw [htruncate]
  calc
    ‖∫ y in Ioc (0 : ℝ) 2, f y‖ ≤
        ∫ y in Ioc (0 : ℝ) 2, ‖f y‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ y in Ioc (0 : ℝ) 2, y ^ (delta - 1) :=
      setIntegral_mono_on hfIoc.norm hpowIoc measurableSet_Ioc hpoint
    _ = (2 : ℝ) ^ delta / delta := heval
    _ ≤ 2 / delta :=
      (div_le_div_iff_of_pos_right hdelta0).2 hpow

end

section
open scoped ComplexOrder

section GoldfeldSmoothedSumLowerBound

local instance {q₁ q : ℕ} [NeZero q₁] [NeZero q] : NeZero (Nat.lcm q₁ q) :=
  goldfeldLcmNeZero
theorem goldfeldSmoothedSummand_nonneg
    {q1 q : ℕ}
    (chi1 : DirichletCharacter ℂ q1)
    (chi : DirichletCharacter ℂ q)
    (hsquare1 : chi1 ^ 2 = 1) (hsquare : chi ^ 2 = 1)
    (beta x : ℝ) (n : ℕ) :
    0 ≤ goldfeldBetaCoefficient chi1 chi beta n *
      (goldfeldPlateau ((n : ℝ) / x) : ℂ) := by
  apply mul_nonneg
  · simpa [goldfeldBetaCoefficient] using
      LSeries.term_nonneg
        (goldfeldCoefficient_nonneg chi1 chi hsquare1 hsquare n) beta
  · exact (RCLike.ofReal_nonneg (K := ℂ)).2
      (goldfeldPlateau_nonneg _)

theorem goldfeldSmoothedSummand_summable
    {q1 q : ℕ}
    (chi1 : DirichletCharacter ℂ q1)
    (chi : DirichletCharacter ℂ q)
    (beta : ℝ) {x : ℝ} (hx : 0 < x) :
    Summable fun n : ℕ =>
      goldfeldBetaCoefficient chi1 chi beta n *
        (goldfeldPlateau ((n : ℝ) / x) : ℂ) := by
  apply summable_of_ne_finset_zero
    (s := Finset.range (Nat.ceil (2 * x)))
  intro n hn
  have hnceil : Nat.ceil (2 * x) ≤ n := by
    simpa only [Finset.mem_range, not_lt] using hn
  have hcutoff : 2 * x ≤ (n : ℝ) := by
    calc
      2 * x ≤ (Nat.ceil (2 * x) : ℕ) := Nat.le_ceil _
      _ ≤ n := by exact_mod_cast hnceil
  have hratio : 2 ≤ (n : ℝ) / x :=
    (le_div_iff₀ hx).2 hcutoff
  rw [goldfeldPlateau_eq_zero hratio]
  simp

end GoldfeldSmoothedSumLowerBound
end

section
open scoped ComplexOrder

local instance {q₁ q : ℕ} [NeZero q₁] [NeZero q] : NeZero (Nat.lcm q₁ q) :=
  goldfeldLcmNeZero
theorem one_le_goldfeldSmoothedSum
    {q1 q : ℕ}
    (chi1 : DirichletCharacter ℂ q1)
    (chi : DirichletCharacter ℂ q)
    (hsquare1 : chi1 ^ 2 = 1) (hsquare : chi ^ 2 = 1)
    {beta x : ℝ} (hx : 1 ≤ x) :
    (1 : ℂ) ≤ goldfeldSmoothedSum chi1 chi beta x := by
  have hxpos : 0 < x := zero_lt_one.trans_le hx
  have hsummable :=
    goldfeldSmoothedSummand_summable chi1 chi beta hxpos
  rw [goldfeldSmoothedSum]
  calc
    (1 : ℂ) = goldfeldBetaCoefficient chi1 chi beta 1 *
        (goldfeldPlateau ((1 : ℝ) / x) : ℂ) := by
      rw [goldfeldBetaCoefficient,
        LSeries.term_of_ne_zero one_ne_zero, goldfeldCoefficient_one]
      have hplateau : goldfeldPlateau ((1 : ℝ) / x) = 1 :=
        goldfeldPlateau_eq_one
          (div_nonneg zero_le_one hxpos.le)
          ((div_le_one hxpos).2 hx)
      rw [hplateau]
      norm_num
    _ ≤ ∑' n : ℕ,
        goldfeldBetaCoefficient chi1 chi beta n *
          (goldfeldPlateau ((n : ℝ) / x) : ℂ) := by
      simpa using hsummable.sum_le_tsum {1} fun n _ =>
        goldfeldSmoothedSummand_nonneg
          chi1 chi hsquare1 hsquare beta x n

end

section
open Complex
open scoped ComplexOrder

local instance {q₁ q : ℕ} [NeZero q₁] [NeZero q] : NeZero (Nat.lcm q₁ q) :=
  goldfeldLcmNeZero
theorem half_le_norm_goldfeldContourResidue_of_leftLine
    {q1 q : ℕ} [NeZero q1] [NeZero q]
    (hq1 : 1 < q1) (hq1q : q1 ≤ q)
    (chi1 : DirichletCharacter ℂ q1)
    (chi : DirichletCharacter ℂ q)
    (hchi1 : chi1 ≠ 1) (hchi : chi ≠ 1)
    (hcross : DirichletCharacter.mul chi1 chi ≠ 1)
    (hsquare1 : chi1 ^ 2 = 1) (hsquare : chi ^ 2 = 1)
    {beta x : ℝ}
    (hbeta0 : 0 ≤ beta) (hbeta1 : beta < 1)
    (hx : 1 ≤ x)
    (hzero : DirichletCharacter.LFunction chi1 (beta : ℂ) = 0)
    (hleft : ‖goldfeldVerticalIntegral chi1 chi beta x (-1)‖ ≤ 1 / 2) :
    1 / 2 ≤ ‖goldfeldContourResidue chi1 chi beta x‖ := by
  have hsumOrder := one_le_goldfeldSmoothedSum
    chi1 chi hsquare1 hsquare (beta := beta) hx
  have hsumRe : 1 ≤ (goldfeldSmoothedSum chi1 chi beta x).re := by
    have hre := Complex.re_le_re hsumOrder
    simpa using hre
  have hsumNorm : 1 ≤ ‖goldfeldSmoothedSum chi1 chi beta x‖ :=
    hsumRe.trans (Complex.re_le_norm _)
  rw [goldfeldSmoothedSum_eq_residue_add_verticalIntegral_neg_one
    hq1 hq1q chi1 chi hchi1 hchi hcross hbeta0 hbeta1 hx hzero] at hsumNorm
  have htriangle :
      1 ≤ ‖goldfeldContourResidue chi1 chi beta x‖ +
        ‖goldfeldVerticalIntegral chi1 chi beta x (-1)‖ :=
    hsumNorm.trans (norm_add_le _ _)
  linarith

theorem norm_goldfeldContourResidue_le
    {q1 q : ℕ} [NeZero q1] [NeZero q]
    (hq1 : 1 < q1) (hq1q : q1 ≤ q)
    (chi1 : DirichletCharacter ℂ q1)
    (chi : DirichletCharacter ℂ q)
    (hchi1 : chi1 ≠ 1)
    (hcross : DirichletCharacter.mul chi1 chi ≠ 1)
    {beta x : ℝ}
    (hbeta0 : 0 ≤ beta) (hbeta1 : beta < 1)
    (hx : 1 ≤ x)
    (hzero : DirichletCharacter.LFunction chi1 (beta : ℂ) = 0) :
    ‖goldfeldContourResidue chi1 chi beta x‖ ≤
      65536 * x ^ (1 - beta) *
        (q : ℝ) ^ ((1 - beta) / 2) *
        (Real.log (q : ℝ)) ^ 3 *
        ‖DirichletCharacter.LFunction chi (1 : ℂ)‖ := by
  let delta : ℝ := 1 - beta
  have hdelta0 : 0 < delta := by dsimp [delta]; linarith
  have hdelta1 : delta ≤ 1 := by dsimp [delta]; linarith
  have hdeltaNonneg : 0 ≤ delta := hdelta0.le
  have hq1Pos : 0 < (q1 : ℝ) := by positivity
  have hq1qReal : (q1 : ℝ) ≤ q := by exact_mod_cast hq1q
  have hlogq1Nonneg : 0 ≤ Real.log (q1 : ℝ) :=
    (Real.log_pos (by exact_mod_cast hq1)).le
  have hlogq1q : Real.log (q1 : ℝ) ≤ Real.log (q : ℝ) :=
    Real.log_le_log hq1Pos hq1qReal
  have hqpow :
      (q1 : ℝ) ^ (delta / 2) ≤ (q : ℝ) ^ (delta / 2) :=
    Real.rpow_le_rpow hq1Pos.le hq1qReal (by positivity)
  have hlogpow :
      (Real.log (q1 : ℝ)) ^ 2 ≤ (Real.log (q : ℝ)) ^ 2 :=
    pow_le_pow_left₀ hlogq1Nonneg hlogq1q 2
  have hLone := norm_LFunction_one_of_real_zero_le
    hq1 chi1 hchi1 hbeta1.le hzero
  have hLoneQ :
      ‖DirichletCharacter.LFunction chi1 (1 : ℂ)‖ ≤
        512 * delta * (q : ℝ) ^ (delta / 2) *
          (Real.log (q : ℝ)) ^ 2 := by
    calc
      ‖DirichletCharacter.LFunction chi1 (1 : ℂ)‖ ≤
          512 * delta * (q1 : ℝ) ^ (delta / 2) *
            (Real.log (q1 : ℝ)) ^ 2 := by simpa [delta] using hLone
      _ ≤ 512 * delta * (q : ℝ) ^ (delta / 2) *
          (Real.log (q : ℝ)) ^ 2 := by
        gcongr
  let : NeZero (Nat.lcm q1 q) :=
    ⟨Nat.lcm_ne_zero (NeZero.ne q1) (NeZero.ne q)⟩
  have hlcmPos : 0 < Nat.lcm q1 q := NeZero.pos _
  have hq1lcm : q1 ≤ Nat.lcm q1 q :=
    Nat.le_of_dvd hlcmPos (Nat.dvd_lcm_left q1 q)
  have hlcmOne : 1 < Nat.lcm q1 q := hq1.trans_le hq1lcm
  have hlcmNat : Nat.lcm q1 q ≤ q ^ 2 := by
    calc
      Nat.lcm q1 q ≤ q1 * q :=
        Nat.le_of_dvd (Nat.mul_pos (NeZero.pos q1) (NeZero.pos q))
          (Nat.lcm_dvd_mul q1 q)
      _ ≤ q * q := Nat.mul_le_mul_right q hq1q
      _ = q ^ 2 := by ring
  have hlcmReal : (Nat.lcm q1 q : ℝ) ≤ (q : ℝ) ^ 2 := by
    exact_mod_cast hlcmNat
  have hlcmLog :
      Real.log (Nat.lcm q1 q : ℝ) ≤ 2 * Real.log (q : ℝ) := by
    calc
      Real.log (Nat.lcm q1 q : ℝ) ≤ Real.log ((q : ℝ) ^ 2) :=
        Real.log_le_log (by exact_mod_cast hlcmPos) hlcmReal
      _ = 2 * Real.log (q : ℝ) := by rw [Real.log_pow]; norm_num
  have hcrossValue := norm_LFunction_near_one_le hlcmOne
    (DirichletCharacter.mul chi1 chi) hcross (s := (1 : ℂ))
    (by
      exact sub_le_self 1 (div_nonneg (by norm_num) (by positivity)))
    (by norm_num)
  have hcrossQ :
      ‖DirichletCharacter.LFunction (DirichletCharacter.mul chi1 chi)
          (1 : ℂ)‖ ≤ 64 * Real.log (q : ℝ) := by
    nlinarith
  have hPhi :=
    norm_goldfeldMellinContinuationData_Phi_ofReal_le_two_div
      hdelta0 hdelta1
  have hxPos : 0 < x := zero_lt_one.trans_le hx
  have hxpow :
      ‖(x : ℂ) ^ goldfeldShiftedZetaPole beta‖ = x ^ delta := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hxPos]
    simp [goldfeldShiftedZetaPole, delta]
  rw [goldfeldContourResidue]
  simp only [norm_mul]
  rw [hxpow]
  calc
    x ^ delta * ‖DirichletCharacter.LFunction chi1 1‖ *
          ‖DirichletCharacter.LFunction chi 1‖ *
          ‖DirichletCharacter.LFunction (DirichletCharacter.mul chi1 chi) 1‖ *
          ‖goldfeldMellinContinuationData.Phi
            (goldfeldShiftedZetaPole beta)‖ ≤
        x ^ delta *
          (512 * delta * (q : ℝ) ^ (delta / 2) *
            (Real.log (q : ℝ)) ^ 2) *
          ‖DirichletCharacter.LFunction chi 1‖ *
          (64 * Real.log (q : ℝ)) * (2 / delta) := by
      have hPhi' :
          ‖goldfeldMellinContinuationData.Phi
              (goldfeldShiftedZetaPole beta)‖ ≤ 2 / delta := by
        simpa [goldfeldShiftedZetaPole, delta] using hPhi
      gcongr
    _ = 65536 * x ^ (1 - beta) *
        (q : ℝ) ^ ((1 - beta) / 2) *
        (Real.log (q : ℝ)) ^ 3 *
        ‖DirichletCharacter.LFunction chi (1 : ℂ)‖ := by
      have hbetaNe : 1 - beta ≠ 0 := by linarith
      dsimp [delta]
      field_simp [hbetaNe]
      ring

end

section
open Complex

local instance {q₁ q : ℕ} [NeZero q₁] [NeZero q] : NeZero (Nat.lcm q₁ q) :=
  goldfeldLcmNeZero
theorem exists_goldfeldDistinctLValueLowerBound :
    ∃ A : ℕ, 58 ≤ A ∧ ∃ c : ℝ, 0 < c ∧
      ∀ (q1 q : ℕ) [NeZero q1] [NeZero q],
        1 < q1 → q1 ≤ q →
        ∀ (chi1 : DirichletCharacter ℂ q1)
          (chi : DirichletCharacter ℂ q),
          chi1 ≠ 1 → chi ≠ 1 →
          chi1 ^ 2 = 1 → chi ^ 2 = 1 →
          (chi1.changeLevel (Nat.dvd_lcm_left q1 q) ≠ chi.changeLevel (Nat.dvd_lcm_right q1 q)) →
          ∀ beta : ℝ, 0 ≤ beta → beta < 1 →
            DirichletCharacter.LFunction chi1 (beta : ℂ) = 0 →
            c * (q : ℝ) ^ (-((A : ℝ) * (1 - beta))) /
                (Real.log (q : ℝ)) ^ 3 ≤
              ‖DirichletCharacter.LFunction chi (1 : ℂ)‖ := by
  obtain ⟨E, hE, C, hC, hleft⟩ :=
    exists_norm_goldfeldVerticalIntegral_neg_one_le
  let D : ℝ := 2 * max 1 C
  let A : ℕ := E + 1
  let c : ℝ := (131072 * D)⁻¹
  have hDpos : 0 < D := by
    dsimp [D]
    positivity
  have hDone : 1 ≤ D := by
    dsimp [D]
    nlinarith [le_max_left (1 : ℝ) C]
  have hcpos : 0 < c := by
    dsimp [c]
    positivity
  refine ⟨A, ?_, c, hcpos, ?_⟩
  · dsimp [A]
    omega
  intro q1 q _ _ hq1 hq1q chi1 chi hchi1 hchi
    hsquare1 hsquare hdistinct beta hbeta0 hbeta1 hzero
  have hqOne : 1 < q := hq1.trans_le hq1q
  have hqPos : 0 < (q : ℝ) := by positivity
  have hqRealOne : (1 : ℝ) ≤ q := by exact_mod_cast hqOne.le
  have hlogqPos : 0 < Real.log (q : ℝ) :=
    Real.log_pos (by exact_mod_cast hqOne)
  have hcross : DirichletCharacter.mul chi1 chi ≠ 1 :=
    goldfeldCrossLevelMul_ne_one chi1 chi hsquare1 hdistinct
  let x : ℝ := D * (q : ℝ) ^ E
  have hqPowPos : 0 < (q : ℝ) ^ E := pow_pos hqPos E
  have hqPowOne : (1 : ℝ) ≤ (q : ℝ) ^ E := one_le_pow₀ hqRealOne
  have hxOne : 1 ≤ x := by
    dsimp [x]
    exact one_le_mul_of_one_le_of_one_le hDone hqPowOne
  have hleftAtScale := hleft q1 q hq1 hq1q chi1 chi
    hchi1 hchi hcross beta x hbeta0 hbeta1.le hxOne
  have hscaleIdentity : C * (q : ℝ) ^ E / x = C / D := by
    dsimp [x]
    field_simp [hDpos.ne', hqPowPos.ne']
  have hCmax : C ≤ max 1 C := le_max_right 1 C
  have hCdiv : C / D ≤ (1 : ℝ) / 2 := by
    apply (div_le_iff₀ hDpos).2
    dsimp [D]
    nlinarith
  have hleftSmall :
      ‖goldfeldVerticalIntegral chi1 chi beta x (-1)‖ ≤ 1 / 2 :=
    hleftAtScale.trans (hscaleIdentity.trans_le hCdiv)
  have hresLower := half_le_norm_goldfeldContourResidue_of_leftLine
    hq1 hq1q chi1 chi hchi1 hchi hcross hsquare1 hsquare
    hbeta0 hbeta1 hxOne hzero hleftSmall
  have hresUpper := norm_goldfeldContourResidue_le
    hq1 hq1q chi1 chi hchi1 hcross hbeta0 hbeta1 hxOne hzero
  let delta : ℝ := 1 - beta
  have hdelta0 : 0 < delta := by dsimp [delta]; linarith
  have hdelta1 : delta ≤ 1 := by dsimp [delta]; linarith
  have hdeltaNonneg : 0 ≤ delta := hdelta0.le
  have hmaster :
      1 ≤ 131072 * x ^ delta * (q : ℝ) ^ (delta / 2) *
        (Real.log (q : ℝ)) ^ 3 *
        ‖DirichletCharacter.LFunction chi (1 : ℂ)‖ := by
    calc
      (1 : ℝ) = 2 * (1 / 2 : ℝ) := by norm_num
      _ ≤ 2 * ‖goldfeldContourResidue chi1 chi beta x‖ :=
        mul_le_mul_of_nonneg_left hresLower (by norm_num)
      _ ≤ 2 * (65536 * x ^ (1 - beta) *
          (q : ℝ) ^ ((1 - beta) / 2) *
          (Real.log (q : ℝ)) ^ 3 *
          ‖DirichletCharacter.LFunction chi (1 : ℂ)‖) :=
        mul_le_mul_of_nonneg_left hresUpper (by norm_num)
      _ = 131072 * x ^ delta * (q : ℝ) ^ (delta / 2) *
          (Real.log (q : ℝ)) ^ 3 *
          ‖DirichletCharacter.LFunction chi (1 : ℂ)‖ := by
        dsimp [delta]
        ring
  have hDpow : D ^ delta ≤ D := by
    simpa using Real.rpow_le_rpow_of_exponent_le hDone hdelta1
  have hexponent :
      (E : ℝ) * delta + delta / 2 ≤ (A : ℝ) * delta := by
    dsimp [A]
    push_cast
    nlinarith
  have hqExponent :
      (q : ℝ) ^ ((E : ℝ) * delta + delta / 2) ≤
        (q : ℝ) ^ ((A : ℝ) * delta) :=
    Real.rpow_le_rpow_of_exponent_le hqRealOne hexponent
  have hscalePower :
      x ^ delta * (q : ℝ) ^ (delta / 2) ≤
        D * (q : ℝ) ^ ((A : ℝ) * delta) := by
    calc
      x ^ delta * (q : ℝ) ^ (delta / 2) =
          (D ^ delta * (((q : ℝ) ^ E) ^ delta)) *
            (q : ℝ) ^ (delta / 2) := by
        dsimp [x]
        rw [Real.mul_rpow hDpos.le (pow_nonneg hqPos.le E)]
      _ = D ^ delta *
          (q : ℝ) ^ ((E : ℝ) * delta + delta / 2) := by
        rw [← Real.rpow_natCast_mul hqPos.le E delta,
          mul_assoc, ← Real.rpow_add hqPos]
      _ ≤ D * (q : ℝ) ^ ((E : ℝ) * delta + delta / 2) :=
        mul_le_mul_of_nonneg_right hDpow (Real.rpow_nonneg hqPos.le _)
      _ ≤ D * (q : ℝ) ^ ((A : ℝ) * delta) :=
        mul_le_mul_of_nonneg_left hqExponent hDpos.le
  have hmaster' :
      1 ≤ 131072 * D * (q : ℝ) ^ ((A : ℝ) * delta) *
        (Real.log (q : ℝ)) ^ 3 *
        ‖DirichletCharacter.LFunction chi (1 : ℂ)‖ := by
    calc
      (1 : ℝ) ≤ 131072 *
          (x ^ delta * (q : ℝ) ^ (delta / 2)) *
          (Real.log (q : ℝ)) ^ 3 *
          ‖DirichletCharacter.LFunction chi (1 : ℂ)‖ := by
        simpa [mul_assoc] using hmaster
      _ ≤ 131072 *
          (D * (q : ℝ) ^ ((A : ℝ) * delta)) *
          (Real.log (q : ℝ)) ^ 3 *
          ‖DirichletCharacter.LFunction chi (1 : ℂ)‖ := by
        gcongr
      _ = 131072 * D * (q : ℝ) ^ ((A : ℝ) * delta) *
          (Real.log (q : ℝ)) ^ 3 *
          ‖DirichletCharacter.LFunction chi (1 : ℂ)‖ := by ring
  have hdenPos :
      0 < 131072 * D * (q : ℝ) ^ ((A : ℝ) * delta) *
        (Real.log (q : ℝ)) ^ 3 := by
    positivity
  have hdivided :
      1 / (131072 * D * (q : ℝ) ^ ((A : ℝ) * delta) *
          (Real.log (q : ℝ)) ^ 3) ≤
        ‖DirichletCharacter.LFunction chi (1 : ℂ)‖ := by
    apply (div_le_iff₀ hdenPos).2
    simpa [mul_comm, mul_left_comm, mul_assoc] using hmaster'
  calc
    c * (q : ℝ) ^ (-((A : ℝ) * (1 - beta))) /
          (Real.log (q : ℝ)) ^ 3 =
        1 / (131072 * D * (q : ℝ) ^ ((A : ℝ) * delta) *
          (Real.log (q : ℝ)) ^ 3) := by
      dsimp [c, delta]
      rw [Real.rpow_neg hqPos.le]
      field_simp [hDpos.ne',
        (Real.rpow_pos_of_pos hqPos ((A : ℝ) * (1 - beta))).ne',
        hlogqPos.ne']
    _ ≤ ‖DirichletCharacter.LFunction chi (1 : ℂ)‖ := hdivided

end

section
open Complex Set

local instance {q₁ q : ℕ} [NeZero q₁] [NeZero q] : NeZero (Nat.lcm q₁ q) :=
  goldfeldLcmNeZero

structure GoldfeldPrimitiveRealCharacter where

  modulus : ℕ
  modulus_gt_one : 1 < modulus

  character : DirichletCharacter ℂ modulus
  isPrimitive : character.IsPrimitive
  ne_one : character ≠ 1
  sq_eq_one : character ^ 2 = 1

end

section
open Complex Set

local instance instNeZeroNatModulus (psi : GoldfeldPrimitiveRealCharacter) :
    NeZero psi.modulus :=
  ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt psi.modulus_gt_one)⟩

end

open Complex Set

local instance {q₁ q : ℕ} [NeZero q₁] [NeZero q] : NeZero (Nat.lcm q₁ q) :=
  goldfeldLcmNeZero
local instance (psi : PrimeGap186.GoldfeldPrimitiveRealCharacter) : NeZero psi.modulus :=
  PrimeGap186.instNeZeroNatModulus psi
theorem goldfeldPrimitiveRealCharacter_distinct_iff_ne
    (psi1 psi2 : GoldfeldPrimitiveRealCharacter) :
    (psi1.character.changeLevel (Nat.dvd_lcm_left psi1.modulus psi2.modulus) ≠
      psi2.character.changeLevel (Nat.dvd_lcm_right psi1.modulus psi2.modulus)) ↔
      psi1 ≠ psi2 := by
  constructor
  · intro hdistinct heq
    subst psi2
    exact (goldfeldCharactersDistinct_same_level_iff _ _).mp hdistinct rfl
  · intro hne
    by_cases hmodulus : psi1.modulus = psi2.modulus
    · cases psi1 with
      | mk q hq chi hprimitive hchi hsquare =>
        cases psi2 with
        | mk q' hq' chi' hprimitive' hchi' hsquare' =>
          dsimp at hmodulus
          subst q'
          let : NeZero q :=
            ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt hq)⟩
          rw [goldfeldCharactersDistinct_same_level_iff]
          intro hcharacters
          apply hne
          cases hcharacters
          rfl
    · exact goldfeldCharactersDistinct_of_modulus_ne
        psi1.character psi2.character psi1.isPrimitive psi2.isPrimitive
        hmodulus

theorem goldfeldPrimitiveNearOneZero_iff_not_zeroFree
    (epsilon c : ℝ) (psi : GoldfeldPrimitiveRealCharacter) :
    (∃ beta : ℝ,
      1 - c * (psi.modulus : ℝ) ^ (-epsilon) < beta ∧ beta < 1 ∧
        DirichletCharacter.LFunction psi.character (beta : ℂ) = 0) ↔
      ¬ (∀ sigma : ℝ,
        1 - c * (psi.modulus : ℝ) ^ (-epsilon) < sigma →
          DirichletCharacter.LFunction psi.character (sigma : ℂ) ≠ 0) := by
  constructor
  · rintro ⟨beta, hbetaLower, _, hzero⟩ hzeroFree
    exact hzeroFree beta hbetaLower hzero
  · intro hnotZeroFree
    classical
    simp only [not_forall,
      not_ne_iff] at hnotZeroFree
    obtain ⟨sigma, hsigmaLower, hzero⟩ := hnotZeroFree
    refine ⟨sigma, hsigmaLower, ?_, hzero⟩
    by_contra hsigmaOne
    have hone : 1 ≤ sigma := le_of_not_gt hsigmaOne
    exact (DirichletCharacter.LFunction_ne_zero_of_one_le_re
      psi.character (.inl psi.ne_one) (by simpa using hone)) hzero

theorem exists_goldfeldPrimitiveNearOneZero_subsingleton :
    ∀ epsilon : ℝ, 0 < epsilon →
      ∃ c : ℝ, 0 < c ∧
        Set.Subsingleton
          {psi : GoldfeldPrimitiveRealCharacter |
            (∃ beta : ℝ,
              1 - c * (psi.modulus : ℝ) ^ (-epsilon) < beta ∧ beta < 1 ∧
                DirichletCharacter.LFunction psi.character (beta : ℂ) = 0)} := by
  intro epsilon hepsilon
  obtain ⟨A, hA, c0, hc0, hLValueLower⟩ :=
    exists_goldfeldDistinctLValueLowerBound
  let r : ℝ := epsilon / 20
  let c : ℝ := min (1 / 2) (min
    (epsilon / (2 * (A : ℝ))) (c0 * r ^ 5 / 1024))
  have hAOne : (1 : ℝ) ≤ A := by exact_mod_cast (by omega : 1 ≤ A)
  have hAPos : (0 : ℝ) < A := zero_lt_one.trans_le hAOne
  have hrPos : 0 < r := by dsimp [r]; positivity
  have hcPos : 0 < c := by
    dsimp [c]
    exact lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hcHalf : c ≤ 1 / 2 := by
    dsimp [c]
    exact min_le_left _ _
  have hcExponent : c ≤ epsilon / (2 * (A : ℝ)) := by
    dsimp [c]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hcLog : c ≤ c0 * r ^ 5 / 1024 := by
    dsimp [c]
    exact (min_le_right _ _).trans (min_le_right _ _)
  have hordered :
      ∀ (psi1 psi : GoldfeldPrimitiveRealCharacter),
        psi1.modulus ≤ psi.modulus →
          (∃ beta : ℝ,
            1 - c * (psi1.modulus : ℝ) ^ (-epsilon) < beta ∧ beta < 1 ∧
              DirichletCharacter.LFunction psi1.character (beta : ℂ) = 0) →
            (∃ beta : ℝ,
              1 - c * (psi.modulus : ℝ) ^ (-epsilon) < beta ∧ beta < 1 ∧
                DirichletCharacter.LFunction psi.character (beta : ℂ) = 0) →
              (psi1.character.changeLevel (Nat.dvd_lcm_left psi1.modulus psi.modulus) ≠
                psi.character.changeLevel (Nat.dvd_lcm_right psi1.modulus psi.modulus)) →
                False := by
    intro psi1 psi hmoduli hnear1 hnear hdistinct
    obtain ⟨beta1, hbeta1Lower, hbeta1One, hzero1⟩ := hnear1
    obtain ⟨beta, hbetaLower, hbetaOne, hzero⟩ := hnear
    let Q : ℝ := psi.modulus
    let L : ℝ := Real.log Q
    let delta1 : ℝ := 1 - beta1
    let delta : ℝ := 1 - beta
    have hQOne : 1 ≤ Q := by
      dsimp [Q]
      exact_mod_cast psi.modulus_gt_one.le
    have hQPos : 0 < Q := zero_lt_one.trans_le hQOne
    have hLPos : 0 < L := by
      dsimp [L, Q]
      exact Real.log_pos (by exact_mod_cast psi.modulus_gt_one)
    have hq1PowLeOne :
        (psi1.modulus : ℝ) ^ (-epsilon) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos
        (by exact_mod_cast psi1.modulus_gt_one.le) (by linarith)
    have hqPowLeOne : Q ^ (-epsilon) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hQOne (by linarith)
    have hdelta1Near :
        delta1 < c * (psi1.modulus : ℝ) ^ (-epsilon) := by
      dsimp [delta1]
      linarith
    have hdeltaNear : delta < c * Q ^ (-epsilon) := by
      dsimp [delta, Q] at hbetaLower ⊢
      linarith
    have hdelta1LtC : delta1 < c :=
      hdelta1Near.trans_le (mul_le_of_le_one_right hcPos.le hq1PowLeOne)
    have hdeltaLtC : delta < c :=
      hdeltaNear.trans_le (mul_le_of_le_one_right hcPos.le hqPowLeOne)
    have hbeta1Half : 1 / 2 < beta1 := by
      have hbase : 1 - c ≤
          1 - c * (psi1.modulus : ℝ) ^ (-epsilon) := by
        linarith [mul_le_of_le_one_right hcPos.le hq1PowLeOne]
      linarith
    have hbetaHalf : 1 / 2 < beta := by
      have hbase : 1 - c ≤ 1 - c * Q ^ (-epsilon) := by
        linarith [mul_le_of_le_one_right hcPos.le hqPowLeOne]
      dsimp [Q] at hbase hbetaLower
      linarith
    have hLower := hLValueLower psi1.modulus psi.modulus
      psi1.modulus_gt_one hmoduli psi1.character psi.character
      psi1.ne_one psi.ne_one psi1.sq_eq_one psi.sq_eq_one hdistinct
      beta1 (by linarith) hbeta1One hzero1
    have hUpper := norm_LFunction_one_of_real_zero_le
      psi.modulus_gt_one psi.character psi.ne_one hbetaOne.le hzero
    have hLThreePos : 0 < L ^ 3 := pow_pos hLPos 3
    have hcomparison :
        c0 * Q ^ (-((A : ℝ) * delta1)) ≤
          512 * delta * Q ^ (delta / 2) * L ^ 5 := by
      calc
        c0 * Q ^ (-((A : ℝ) * delta1)) ≤
            ‖DirichletCharacter.LFunction psi.character (1 : ℂ)‖ *
              L ^ 3 := by
          apply (div_le_iff₀ hLThreePos).mp
          simpa [Q, L, delta1] using hLower
        _ ≤ (512 * delta * Q ^ (delta / 2) * L ^ 2) * L ^ 3 :=
          mul_le_mul_of_nonneg_right (by simpa [Q, L, delta] using hUpper)
            hLThreePos.le
        _ = 512 * delta * Q ^ (delta / 2) * L ^ 5 := by ring
    have hdelta1Exponent :
        (A : ℝ) * delta1 < epsilon / 2 := by
      have hdelta1Bound :
          delta1 < epsilon / (2 * (A : ℝ)) :=
        hdelta1LtC.trans_le hcExponent
      calc
        (A : ℝ) * delta1 <
            (A : ℝ) * (epsilon / (2 * (A : ℝ))) :=
          mul_lt_mul_of_pos_left hdelta1Bound hAPos
        _ = epsilon / 2 := by field_simp [hAPos.ne']
    have hleftFloor :
        c0 * Q ^ (-epsilon / 2) ≤
          c0 * Q ^ (-((A : ℝ) * delta1)) := by
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hQOne (by linarith)) hc0.le
    have hcScaled : c * (2 * (A : ℝ)) ≤ epsilon :=
      (le_div_iff₀ (by positivity : 0 < 2 * (A : ℝ))).mp hcExponent
    have hcEpsilonHalf : c ≤ epsilon / 2 := by
      have htwoC : 2 * c ≤ c * (2 * (A : ℝ)) := by
        calc
          2 * c = c * (2 * 1) := by ring
          _ ≤ c * (2 * (A : ℝ)) := by gcongr
      linarith
    have hdeltaQuarter : delta / 2 ≤ epsilon / 4 := by
      linarith
    have hdeltaPower : Q ^ (delta / 2) ≤ Q ^ (epsilon / 4) :=
      Real.rpow_le_rpow_of_exponent_le hQOne hdeltaQuarter
    have hlogBase : L ≤ Q ^ r / r := by
      simpa [L, Q] using
        Real.log_natCast_le_rpow_div psi.modulus hrPos
    have hlogPow : L ^ 5 ≤ Q ^ (epsilon / 4) / r ^ 5 := by
      calc
        L ^ 5 ≤ (Q ^ r / r) ^ 5 :=
          pow_le_pow_left₀ hLPos.le hlogBase 5
        _ = Q ^ (epsilon / 4) / r ^ 5 := by
          rw [div_pow, ← Real.rpow_mul_natCast hQPos.le]
          congr 2
          dsimp [r]
          ring
    have hpowThreeQuarter :
        Q ^ (-epsilon) * Q ^ (epsilon / 4) =
          Q ^ (-3 * epsilon / 4) := by
      rw [← Real.rpow_add hQPos]
      congr 1
      ring
    have hpowHalf :
        Q ^ (-3 * epsilon / 4) * Q ^ (epsilon / 4) =
          Q ^ (-epsilon / 2) := by
      rw [← Real.rpow_add hQPos]
      congr 1
      ring
    have hupperStrict :
        512 * delta * Q ^ (delta / 2) * L ^ 5 <
          c0 * Q ^ (-epsilon / 2) := by
      calc
        512 * delta * Q ^ (delta / 2) * L ^ 5 <
            512 * (c * Q ^ (-epsilon)) * Q ^ (delta / 2) *
              L ^ 5 := by gcongr
        _ ≤ 512 * (c * Q ^ (-epsilon)) * Q ^ (epsilon / 4) *
              L ^ 5 := by gcongr
        _ = 512 * c * Q ^ (-3 * epsilon / 4) * L ^ 5 := by
          rw [show 512 * (c * Q ^ (-epsilon)) * Q ^ (epsilon / 4) *
              L ^ 5 = 512 * c *
                (Q ^ (-epsilon) * Q ^ (epsilon / 4)) * L ^ 5 by ring,
            hpowThreeQuarter]
        _ ≤ 512 * (c0 * r ^ 5 / 1024) *
              Q ^ (-3 * epsilon / 4) *
                (Q ^ (epsilon / 4) / r ^ 5) := by gcongr
        _ = (c0 / 2) * Q ^ (-epsilon / 2) := by
          calc
            512 * (c0 * r ^ 5 / 1024) * Q ^ (-3 * epsilon / 4) *
                (Q ^ (epsilon / 4) / r ^ 5) =
                (c0 / 2) *
                  (Q ^ (-3 * epsilon / 4) * Q ^ (epsilon / 4)) := by
              field_simp [hrPos.ne']; ring
            _ = (c0 / 2) * Q ^ (-epsilon / 2) := by rw [hpowHalf]
        _ < c0 * Q ^ (-epsilon / 2) := by
          have hproductPos : 0 < c0 * Q ^ (-epsilon / 2) :=
            mul_pos hc0 (Real.rpow_pos_of_pos hQPos _)
          nlinarith
    exact (not_lt_of_ge (hleftFloor.trans hcomparison)) hupperStrict
  refine ⟨c, hcPos, ?_⟩
  intro psi1 hnear1 psi2 hnear2
  by_contra hne
  rcases le_total psi1.modulus psi2.modulus with hle | hle
  · exact hordered psi1 psi2 hle hnear1 hnear2
      ((goldfeldPrimitiveRealCharacter_distinct_iff_ne _ _).2 hne)
  · exact hordered psi2 psi1 hle hnear2 hnear1
      ((goldfeldPrimitiveRealCharacter_distinct_iff_ne _ _).2 (Ne.symm hne))

theorem exists_goldfeldPrimitiveExceptionalCharacter :
    ∀ epsilon : ℝ, 0 < epsilon →
      ∃ c : ℝ, 0 < c ∧
        ∃ exception : Option GoldfeldPrimitiveRealCharacter,
          ∀ psi : GoldfeldPrimitiveRealCharacter,
            some psi ≠ exception →
              (∀ sigma : ℝ,
                1 - c * (psi.modulus : ℝ) ^ (-epsilon) < sigma →
                  DirichletCharacter.LFunction psi.character (sigma : ℂ) ≠ 0) := by
  intro epsilon hepsilon
  obtain ⟨c, hc, hsubsingleton⟩ :=
    exists_goldfeldPrimitiveNearOneZero_subsingleton epsilon hepsilon
  refine ⟨c, hc, ?_⟩
  classical
  by_cases hnonempty :
      Set.Nonempty
        {psi : GoldfeldPrimitiveRealCharacter |
          (∃ beta : ℝ,
            1 - c * (psi.modulus : ℝ) ^ (-epsilon) < beta ∧ beta < 1 ∧
              DirichletCharacter.LFunction psi.character (beta : ℂ) = 0)}
  · obtain ⟨exception, hexception⟩ := hnonempty
    refine ⟨some exception, ?_⟩
    intro psi hpsi
    by_contra hnotZeroFree
    have hnear :=
      (goldfeldPrimitiveNearOneZero_iff_not_zeroFree _ _ _).2
        hnotZeroFree
    have heq : psi = exception := hsubsingleton hnear hexception
    exact hpsi (congrArg some heq)
  · refine ⟨none, ?_⟩
    intro psi _
    by_contra hnotZeroFree
    exact hnonempty ⟨psi,
      (goldfeldPrimitiveNearOneZero_iff_not_zeroFree _ _ _).2
        hnotZeroFree⟩

end PrimeGap186

section
open Complex

local instance {q₁ q : ℕ} [NeZero q₁] [NeZero q] : NeZero (Nat.lcm q₁ q) :=
  PrimeGap186.goldfeldLcmNeZero
local instance (psi : PrimeGap186.GoldfeldPrimitiveRealCharacter) : NeZero psi.modulus :=
  PrimeGap186.instNeZeroNatModulus psi
theorem PrimeGap186.exists_siegelPrimitiveRealCharacterZeroFree :
    ∀ epsilon : ℝ, 0 < epsilon →
      ∃ c : ℝ, 0 < c ∧
        ∀ psi : PrimeGap186.GoldfeldPrimitiveRealCharacter,
          ∀ sigma : ℝ,
            1 - c * (psi.modulus : ℝ) ^ (-epsilon) < sigma →
              DirichletCharacter.LFunction psi.character (sigma : ℂ) ≠ 0
  := by
  classical
  intro epsilon hepsilon
  obtain ⟨c0, hc0, exception, hzeroFree⟩ :=
    PrimeGap186.exists_goldfeldPrimitiveExceptionalCharacter epsilon hepsilon
  cases exception with
  | none =>
      let c : ℝ := min c0 (1 / 2)
      have hcPos : 0 < c := by
        dsimp [c]
        exact lt_min hc0 (by norm_num)
      refine ⟨c, hcPos, ?_⟩
      intro psi sigma hsigma
      apply hzeroFree psi (by simp) sigma
      have hcLe : c ≤ c0 := by
        dsimp [c]
        exact min_le_left _ _
      have hweightNonneg : 0 ≤ (psi.modulus : ℝ) ^ (-epsilon) :=
        Real.rpow_nonneg (Nat.cast_nonneg psi.modulus) _
      have hscaled := mul_le_mul_of_nonneg_right hcLe hweightNonneg
      linarith
  | some exception =>
      let : NeZero exception.modulus := PrimeGap186.instNeZeroNatModulus exception
      have hLone : DirichletCharacter.LFunction exception.character (1 : ℂ) ≠ 0 :=
        DirichletCharacter.LFunction_apply_one_ne_zero exception.ne_one
      have hLcontinuous :
          ContinuousAt (DirichletCharacter.LFunction exception.character) (1 : ℂ) :=
        (DirichletCharacter.differentiable_LFunction exception.ne_one (1 : ℂ)).continuousAt
      obtain ⟨delta, hdeltaPos, hdelta⟩ :=
        Metric.eventually_nhds_iff.mp (hLcontinuous.eventually_ne hLone)
      let weight : ℝ := (exception.modulus : ℝ) ^ (-epsilon)
      let c : ℝ := min (min c0 (1 / 2)) (delta / weight)
      have hmodulusPos : (0 : ℝ) < exception.modulus := by
        exact_mod_cast (Nat.zero_lt_of_lt exception.modulus_gt_one)
      have hweightPos : 0 < weight := by
        dsimp [weight]
        exact Real.rpow_pos_of_pos hmodulusPos _
      have hcPos : 0 < c := by
        dsimp [c]
        exact lt_min (lt_min hc0 (by norm_num)) (div_pos hdeltaPos hweightPos)
      have hcLe : c ≤ c0 := by
        dsimp [c]
        exact (min_le_left _ _).trans (min_le_left _ _)
      have hcRadius : c * weight ≤ delta := by
        apply (le_div_iff₀ hweightPos).mp
        dsimp [c]
        exact min_le_right _ _
      refine ⟨c, hcPos, ?_⟩
      intro psi
      by_cases hpsi : psi = exception
      · subst psi
        intro sigma hsigma
        by_cases hsigmaOne : 1 ≤ sigma
        · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re
            exception.character (s := (sigma : ℂ)) (.inl exception.ne_one)
            (by simpa only [Complex.ofReal_re] using hsigmaOne)
        · have hsigmaLt : sigma < 1 := lt_of_not_ge hsigmaOne
          have hdist : dist (sigma : ℂ) 1 = 1 - sigma := by
            rw [Complex.dist_eq, ← Complex.ofReal_one, ← Complex.ofReal_sub,
              Complex.norm_real, Real.norm_eq_abs, abs_of_neg (sub_neg.mpr hsigmaLt)]
            ring
          apply hdelta
          rw [hdist]
          have hsigma' : 1 - c * weight < sigma := by
            simpa only [weight] using hsigma
          have hgap : 1 - sigma < c * weight := by linarith
          exact hgap.trans_le hcRadius
      · intro sigma hsigma
        apply hzeroFree psi (by simpa using hpsi) sigma
        have hweightNonneg : 0 ≤ (psi.modulus : ℝ) ^ (-epsilon) :=
          Real.rpow_nonneg (Nat.cast_nonneg psi.modulus) _
        have hscaled := mul_le_mul_of_nonneg_right hcLe hweightNonneg
        linarith

end

namespace PrimeGap186

open Complex

section

local instance {q₁ q : ℕ} [NeZero q₁] [NeZero q] : NeZero (Nat.lcm q₁ q) :=
  goldfeldLcmNeZero
local instance (psi : PrimeGap186.GoldfeldPrimitiveRealCharacter) : NeZero psi.modulus :=
  PrimeGap186.instNeZeroNatModulus psi
theorem exists_siegelRealCharacterZeroFree :
    ∀ epsilon : ℝ, 0 < epsilon →
      ∃ c : ℝ, 0 < c ∧
        ∀ (q : ℕ) [NeZero q]
          (chi : DirichletCharacter ℂ q),
            chi ≠ 1 →
              chi ^ 2 = 1 →
                ∀ sigma : ℝ,
                  1 - c * (q : ℝ) ^ (-epsilon) < sigma →
                    DirichletCharacter.LFunction chi (sigma : ℂ) ≠ 0 := by
  intro epsilon hepsilon
  obtain ⟨c0, hc0, hprimitive⟩ :=
    exists_siegelPrimitiveRealCharacterZeroFree epsilon hepsilon
  let c : ℝ := min c0 (1 / 2)
  have hcPos : 0 < c := by
    dsimp [c]
    exact lt_min hc0 (by norm_num)
  have hcLe : c ≤ c0 := by
    dsimp [c]
    exact min_le_left _ _
  have hcHalf : c ≤ 1 / 2 := by
    dsimp [c]
    exact min_le_right _ _
  refine ⟨c, hcPos, ?_⟩
  intro q _ chi hchi hsquare sigma hsigma
  have hconductorOne : 1 < chi.conductor := by
    have hconductorZero : chi.conductor ≠ 0 := chi.conductor_ne_zero
    have hconductorNeOne : chi.conductor ≠ 1 := by
      intro hconductor
      exact hchi
        (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr hconductor)
    omega
  let : NeZero chi.conductor := ⟨chi.conductor_ne_zero⟩
  have hprimitiveNeOne : chi.primitiveCharacter ≠ 1 := by
    intro hprincipal
    apply hchi
    rw [← chi.changeLevel_primitiveCharacter]
    exact (DirichletCharacter.changeLevel_eq_one_iff
      chi.conductor_dvd_level).2 hprincipal
  have hprimitiveSquare : chi.primitiveCharacter ^ 2 = 1 := by
    apply DirichletCharacter.changeLevel_injective
      chi.conductor_dvd_level
    rw [map_pow, chi.changeLevel_primitiveCharacter, hsquare, map_one]
  let psi : GoldfeldPrimitiveRealCharacter :=
    { modulus := chi.conductor
      modulus_gt_one := hconductorOne
      character := chi.primitiveCharacter
      isPrimitive := chi.primitiveCharacter_isPrimitive
      ne_one := hprimitiveNeOne
      sq_eq_one := hprimitiveSquare }
  have hconductorLe : chi.conductor ≤ q :=
    Nat.le_of_dvd (NeZero.pos q) chi.conductor_dvd_level
  have hconductorPos : (0 : ℝ) < chi.conductor := by
    exact_mod_cast (Nat.zero_lt_of_lt hconductorOne)
  have hconductorLevel : (chi.conductor : ℝ) ≤ q := by
    exact_mod_cast hconductorLe
  have hnegativePower :
      (q : ℝ) ^ (-epsilon) ≤
        (chi.conductor : ℝ) ^ (-epsilon) :=
    Real.rpow_le_rpow_of_nonpos hconductorPos hconductorLevel
      (by linarith)
  have hconductorWeightNonneg :
      0 ≤ (chi.conductor : ℝ) ^ (-epsilon) :=
    Real.rpow_nonneg (Nat.cast_nonneg chi.conductor) _
  have hscaled :
      c * (q : ℝ) ^ (-epsilon) ≤
        c0 * (chi.conductor : ℝ) ^ (-epsilon) := by
    calc
      c * (q : ℝ) ^ (-epsilon) ≤
          c * (chi.conductor : ℝ) ^ (-epsilon) :=
        mul_le_mul_of_nonneg_left hnegativePower hcPos.le
      _ ≤ c0 * (chi.conductor : ℝ) ^ (-epsilon) :=
        mul_le_mul_of_nonneg_right hcLe hconductorWeightNonneg
  have hprimitiveThreshold :
      1 - c0 * (chi.conductor : ℝ) ^ (-epsilon) < sigma := by
    linarith
  have hprimitiveNonzero :
      DirichletCharacter.LFunction chi.primitiveCharacter
          (sigma : ℂ) ≠ 0 := by
    apply hprimitive psi sigma
    simpa [psi] using hprimitiveThreshold
  have hlevelOne : (1 : ℝ) ≤ q := by
    exact_mod_cast NeZero.pos q
  have hlevelWeightLeOne :
      (q : ℝ) ^ (-epsilon) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hlevelOne (by linarith)
  have hscaledHalf : c * (q : ℝ) ^ (-epsilon) ≤ 1 / 2 :=
    (mul_le_of_le_one_right hcPos.le hlevelWeightLeOne).trans hcHalf
  have hsigmaPos : 0 < sigma := by
    linarith
  rw [LFunction_eq_inducingPrimitive_mul_inducingEulerProduct chi
    (.inl hchi)]
  exact mul_ne_zero hprimitiveNonzero
    (inducingEulerProduct_ne_zero_of_re_pos chi (by simpa using hsigmaPos))

end

open Set
open scoped ComplexOrder Interval

theorem moebiusCharacterSeries_eq_inv {q : ℕ} [NeZero q]
    (chi : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => chi n * (ArithmeticFunction.moebius n : ℂ)) s =
      (DirichletCharacter.LFunction chi s)⁻¹ := by
  have hprod : LSeries (fun n : ℕ => chi n) s *
      LSeries (fun n => chi n * (ArithmeticFunction.moebius n : ℂ)) s = 1 := by
    have hfun : (fun n : ℕ => chi n * (ArithmeticFunction.moebius n : ℂ)) =
        (fun n : ℕ => chi n) * (fun n : ℕ => (ArithmeticFunction.moebius n : ℂ)) := by
      funext n
      rfl
    rw [hfun]
    exact DirichletCharacter.LSeries.mul_mu_eq_one chi hs
  rw [DirichletCharacter.LFunction_eq_LSeries chi hs]
  exact (inv_eq_of_mul_eq_one_right hprod).symm

noncomputable def zeroFreeWidth (M : ℕ) (c epsilon : ℝ) (q : ℕ) (T : ℝ) : ℝ :=
  min (1 / 2) (min
    (1 / ((M : ℝ) ^ 2 * Real.log ((q : ℝ) * (T + 2))))
    (c * (q : ℝ) ^ (-epsilon)))

theorem zeroFreeWidth_pos {M q : ℕ} [NeZero q] {c epsilon T : ℝ}
    (hM : 2 ≤ M) (hc : 0 < c) (hT : 0 ≤ T) :
    0 < zeroFreeWidth M c epsilon q T := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hqpos : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hlevel : (2 : ℝ) ≤ (q : ℝ) * (T + 2) := by
    simpa only [abs_of_nonneg hT] using (two_le_level_height (q := q) T)
  have hlog : 0 < Real.log ((q : ℝ) * (T + 2)) :=
    Real.log_pos (one_lt_two.trans_le hlevel)
  exact lt_min (by norm_num) (lt_min
    (one_div_pos.mpr (mul_pos (sq_pos_of_pos hMpos) hlog))
    (mul_pos hc (Real.rpow_pos_of_pos hqpos _)))

theorem zeroFreeWidth_antitone_level {M d q : ℕ} [NeZero d]
    {c epsilon T : ℝ} (hM : 2 ≤ M) (hc : 0 ≤ c) (hepsilon : 0 ≤ epsilon)
    (hT : 0 ≤ T) (hdq : d ≤ q) :
    zeroFreeWidth M c epsilon q T ≤ zeroFreeWidth M c epsilon d T := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hdpos : (0 : ℝ) < d := by exact_mod_cast NeZero.pos d
  have hdqR : (d : ℝ) ≤ q := by exact_mod_cast hdq
  have hlevel : (2 : ℝ) ≤ (d : ℝ) * (T + 2) := by
    simpa only [abs_of_nonneg hT] using two_le_level_height (q := d) T
  have hlogpos : 0 < Real.log ((d : ℝ) * (T + 2)) :=
    Real.log_pos (one_lt_two.trans_le hlevel)
  apply min_le_min le_rfl
  apply min_le_min
  · exact one_div_le_one_div_of_le (mul_pos (sq_pos_of_pos hMpos) hlogpos)
      (mul_le_mul_of_nonneg_left
        (Real.log_le_log (zero_lt_two.trans_le hlevel)
          (mul_le_mul_of_nonneg_right hdqR (by linarith))) (sq_nonneg _))
  · exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hdpos hdqR (neg_nonpos.mpr hepsilon)) hc

theorem zeroFreeWidth_mono_constants {M M' q : ℕ} [NeZero q]
    {c c' epsilon T : ℝ} (hM : 2 ≤ M) (hMM' : M ≤ M')
    (hcc' : c' ≤ c) (hT : 0 ≤ T) :
    zeroFreeWidth M' c' epsilon q T ≤ zeroFreeWidth M c epsilon q T := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hMM'R : (M : ℝ) ≤ M' := by exact_mod_cast hMM'
  have hlevel : (2 : ℝ) ≤ (q : ℝ) * (T + 2) := by
    simpa only [abs_of_nonneg hT] using two_le_level_height (q := q) T
  have hlog : 0 < Real.log ((q : ℝ) * (T + 2)) :=
    Real.log_pos (one_lt_two.trans_le hlevel)
  apply min_le_min le_rfl
  apply min_le_min
  · exact one_div_le_one_div_of_le (mul_pos (sq_pos_of_pos hMpos) hlog)
      (mul_le_mul_of_nonneg_right
        ((sq_le_sq₀ hMpos.le (Nat.cast_nonneg M')).mpr hMM'R) hlog.le)
  · exact mul_le_mul_of_nonneg_right hcc' (Real.rpow_nonneg (Nat.cast_nonneg q) _)

theorem exists_nonprincipal_zeroFree_rectangle {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ M : ℕ, 2 ≤ M ∧ ∃ c : ℝ, 0 < c ∧
      ∀ (q : ℕ) [NeZero q] (chi : DirichletCharacter ℂ q), chi ≠ 1 →
        ∀ T : ℝ, 0 ≤ T → ∀ s : ℂ, |s.im| ≤ T →
          1 - zeroFreeWidth M c epsilon q T < s.re →
            DirichletCharacter.LFunction chi s ≠ 0 := by
  obtain ⟨M, hM, hshape⟩ :=
    exists_nat_nonprincipalNontrivialLFunctionZero_sq_eq_one_real_simple
  obtain ⟨c, hc, hsiegel⟩ := exists_siegelRealCharacterZeroFree epsilon hepsilon
  refine ⟨M, hM, c, hc, ?_⟩
  intro q _ chi hchi T hT s him hnear hzero
  let : NeZero chi.conductor := ⟨chi.conductor_ne_zero⟩
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hqpos : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hhalf : zeroFreeWidth M c epsilon q T ≤ 1 / 2 := min_le_left _ _
  have hwidthLog : zeroFreeWidth M c epsilon q T ≤
      1 / ((M : ℝ) ^ 2 * Real.log ((q : ℝ) * (T + 2))) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hwidthSiegel : zeroFreeWidth M c epsilon q T ≤ c * (q : ℝ) ^ (-epsilon) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hre0 : 0 < s.re := by linarith
  have hre1 : s.re < 1 := by
    by_contra h
    exact chi.LFunction_ne_zero_of_one_le_re (.inl hchi) (le_of_not_gt h) hzero
  have hrho : (chi ≠ 1 ∧
      DirichletCharacter.completedLFunction chi.primitiveCharacter s = 0) :=
    (isNonprincipalNontrivialLFunctionZero_iff chi s).mpr ⟨hchi, hzero, hre0, hre1⟩
  have hlevel : (2 : ℝ) ≤ (q : ℝ) * (|s.im| + 2) := two_le_level_height s.im
  have hlogpos : 0 < Real.log ((q : ℝ) * (|s.im| + 2)) :=
    Real.log_pos (one_lt_two.trans_le hlevel)
  have hlogle : Real.log ((q : ℝ) * (|s.im| + 2)) ≤
      Real.log ((q : ℝ) * (T + 2)) :=
    Real.log_le_log (zero_lt_two.trans_le hlevel)
      (mul_le_mul_of_nonneg_left (by linarith : |s.im| + 2 ≤ T + 2) hqpos.le)
  have hgap : 1 / ((M : ℝ) ^ 2 * Real.log ((q : ℝ) * (T + 2))) ≤
      1 / ((M : ℝ) ^ 2 * Real.log ((q : ℝ) * (|s.im| + 2))) :=
    one_div_le_one_div_of_le (mul_pos (sq_pos_of_pos hMpos) hlogpos)
      (mul_le_mul_of_nonneg_left hlogle (sq_nonneg _))
  have hshapeNear :
      1 - 1 / ((M : ℝ) ^ 2 * Real.log ((q : ℝ) * (|s.im| + 2))) ≤ s.re := by
    linarith [hwidthLog.trans hgap]
  obtain ⟨hsquare, himzero, _⟩ := hshape q chi s hrho hshapeNear
  have hsreal : s = (s.re : ℂ) := by
    apply Complex.ext <;> simp [himzero]
  have hrealNear : 1 - c * (q : ℝ) ^ (-epsilon) < s.re := by linarith
  exact hsiegel q chi hchi hsquare s.re hrealNear (by simpa only [← hsreal] using hzero)

theorem norm_inv_horizontal_le_exp {f : ℂ → ℂ} {c : ℂ} {L B : ℝ}
    (hL : 0 ≤ L)
    (hdiff : ∀ u ∈ Icc (0 : ℝ) L, DifferentiableAt ℂ f (c - (u : ℂ)))
    (hne : ∀ u ∈ Icc (0 : ℝ) L, f (c - (u : ℂ)) ≠ 0)
    (hlog : ∀ u ∈ Icc (0 : ℝ) L, ‖logDeriv f (c - (u : ℂ))‖ ≤ B) :
    ‖(f (c - (L : ℂ)))⁻¹‖ ≤ ‖(f c)⁻¹‖ * Real.exp (B * L) := by
  let F : ℝ → ℂ := fun u => (f (c - (u : ℂ)))⁻¹
  let F' : ℝ → ℂ := fun u => logDeriv f (c - (u : ℂ)) * F u
  have hderiv : ∀ u ∈ Icc (0 : ℝ) L, HasDerivAt F (F' u) u := by
    intro u hu
    change HasDerivAt (fun v : ℝ => (f (c - (v : ℂ)))⁻¹)
      (logDeriv f (c - (u : ℂ)) * (f (c - (u : ℂ)))⁻¹) u
    have hcomp := HasDerivAt.comp_const_sub c (u : ℂ) (hdiff u hu).hasDerivAt
    have hinv := (hcomp.inv (hne u hu)).comp_ofReal
    change HasDerivAt (fun v : ℝ => (f (c - (v : ℂ)))⁻¹)
      (-(-deriv f (c - (u : ℂ))) / f (c - (u : ℂ)) ^ 2) u at hinv
    apply hinv.congr_deriv
    rw [logDeriv_apply]
    field_simp [hne u hu]
  have hcont : ContinuousOn F (Icc (0 : ℝ) L) :=
    fun u hu => (hderiv u hu).continuousAt.continuousWithinAt
  have hbound : ∀ u ∈ Ico (0 : ℝ) L, ‖F' u‖ ≤ B * ‖F u‖ + 0 := by
    intro u hu
    dsimp [F']
    rw [norm_mul, add_zero]
    exact mul_le_mul_of_nonneg_right (hlog u ⟨hu.1, hu.2.le⟩) (norm_nonneg _)
  have hg := norm_le_gronwallBound_of_norm_deriv_right_le hcont
    (fun u hu => (hderiv u ⟨hu.1, hu.2.le⟩).hasDerivWithinAt)
    (le_refl ‖F 0‖) hbound L ⟨hL, le_rfl⟩
  simpa only [gronwallBound_ε0, sub_zero, F, Complex.ofReal_zero, sub_zero] using hg

theorem tsum_norm_term_of_bounded_le_zeta (a : ℕ → ℂ)
    (ha : ∀ n, ‖a n‖ ≤ 1) {s : ℂ} (hs : 1 < s.re) :
    (∑' n, ‖LSeries.term a s n‖) ≤ ‖riemannZeta (s.re : ℂ)‖ := by
  have hsum : LSeriesSummable a s :=
    LSeriesSummable_of_bounded_of_one_lt_re (fun n _ => ha n) hs
  have hone : LSeriesSummable 1 (s.re : ℂ) :=
    LSeriesSummable_one_iff.mpr (by simpa using hs)
  have hterm : ∀ n : ℕ, ‖LSeries.term a s n‖ ≤
      ‖LSeries.term 1 (s.re : ℂ) n‖ := by
    intro n
    simp only [LSeries.norm_term_eq, Complex.ofReal_re]
    split_ifs with hn
    · exact le_rfl
    · simpa using div_le_div_of_nonneg_right (ha n)
        (Real.rpow_nonneg (Nat.cast_nonneg n) s.re)
  have hreal : ∀ n : ℕ, (LSeries.term 1 (s.re : ℂ) n).re =
      ‖LSeries.term 1 (s.re : ℂ) n‖ := by
    intro n
    exact Complex.re_eq_norm.mpr (LSeries.term_nonneg (by exact zero_le_one) s.re)
  calc
    _ ≤ ∑' n, ‖LSeries.term 1 (s.re : ℂ) n‖ :=
      hsum.norm.tsum_le_tsum hterm hone.norm
    _ = (LSeries 1 (s.re : ℂ)).re := by
      rw [LSeries, Complex.re_tsum hone]
      exact tsum_congr fun n => (hreal n).symm
    _ = (riemannZeta (s.re : ℂ)).re := by
      rw [LSeries_one_eq_riemannZeta (by simpa using hs)]
    _ ≤ ‖riemannZeta (s.re : ℂ)‖ := Complex.re_le_norm _

theorem norm_LSeries_of_bounded_le_zeta (a : ℕ → ℂ)
    (ha : ∀ n, ‖a n‖ ≤ 1) {s : ℂ} (hs : 1 < s.re) :
    ‖LSeries a s‖ ≤ ‖riemannZeta (s.re : ℂ)‖ := by
  have hsum : LSeriesSummable a s :=
    LSeriesSummable_of_bounded_of_one_lt_re (fun n _ => ha n) hs
  exact (norm_tsum_le_tsum_norm hsum.norm).trans
    (tsum_norm_term_of_bounded_le_zeta a ha hs)

theorem norm_riemannZeta_real_le_three_div_sub {sigma : ℝ}
    (hsigma : 1 < sigma) (hupper : sigma ≤ 2) :
    ‖riemannZeta (sigma : ℂ)‖ ≤ 3 / (sigma - 1) := by
  have hpos : 0 < sigma := zero_lt_one.trans hsigma
  have hgap : 0 < sigma - 1 := sub_pos.mpr hsigma
  have hne : (sigma : ℂ) ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    simp only [Complex.ofReal_re, Complex.one_re] at this
    linarith
  have hnorm : ‖(sigma : ℂ)‖ = sigma := by
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
  have hsubnorm : ‖(sigma : ℂ) - 1‖ = sigma - 1 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hgap]
  have hreg := norm_riemannZeta₁_le_abel (sigma : ℂ) (by simpa using hpos)
  rw [hnorm, hsubnorm, Complex.ofReal_re] at hreg
  have hcancel : sigma * (sigma - 1) / sigma = sigma - 1 := by
    field_simp
  have hreg3 : ‖riemannZeta₁ (sigma : ℂ)‖ ≤ 3 := by
    rw [hcancel] at hreg
    linarith
  rw [riemannZeta_eq_inv_sub_mul hne, norm_mul, norm_inv, hsubnorm]
  calc
    _ ≤ (sigma - 1)⁻¹ * 3 :=
      mul_le_mul_of_nonneg_left hreg3 (inv_nonneg.mpr hgap.le)
    _ = _ := by ring

theorem norm_inv_LFunction_le_three_div_sub
    {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) (hupper : s.re ≤ 2) :
    ‖(DirichletCharacter.LFunction chi s)⁻¹‖ ≤ 3 / (s.re - 1) := by
  rw [← moebiusCharacterSeries_eq_inv chi hs]
  exact (norm_LSeries_of_bounded_le_zeta _
    (norm_character_mul_moebius_le_one chi) hs).trans
      (norm_riemannZeta_real_le_three_div_sub hs hupper)

theorem exists_primitive_nearOne_logDeriv_bound {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ M : ℕ, 2 ≤ M ∧ ∃ c : ℝ, 0 < c ∧ ∃ A : ℕ, 37 ≤ A ∧
      ∀ (q : ℕ) [NeZero q], 1 < q →
        ∀ chi : DirichletCharacter ℂ q, chi.IsPrimitive →
          ∀ T : ℝ, 0 ≤ T → ∀ t sigma : ℝ, |t| ≤ T →
            1 - zeroFreeWidth M c epsilon q (T + 6) / 2 ≤ sigma → sigma ≤ 2 →
              DirichletCharacter.LFunction chi ((sigma : ℂ) + t * I) ≠ 0 ∧
                ‖logDeriv (DirichletCharacter.LFunction chi)
                    ((sigma : ℂ) + t * I)‖ ≤
                  10 * (A : ℝ) * Real.log ((q : ℝ) * (T + 8)) /
                    zeroFreeWidth M c epsilon q (T + 6) := by
  obtain ⟨M, hM, c, hc, hzeroFree⟩ := exists_nonprincipal_zeroFree_rectangle hepsilon
  obtain ⟨Af, hAf, hfixed⟩ :=
    exists_nat_norm_logDeriv_LFunction_sub_radiusSix_divisor_finsum_le
  obtain ⟨Ad, _hAd, hmass⟩ := exists_nat_finsum_divisor_LFunction_radiusSix_le
  let A : ℕ := max Af Ad
  refine ⟨M, hM, c, hc, A, hAf.trans (le_max_left _ _), ?_⟩
  intro q _ hq chi hchi T hT t sigma ht hsigma hsigmaupper
  let W : ℝ := zeroFreeWidth M c epsilon q (T + 6)
  let H : ℝ := Real.log ((q : ℝ) * (T + 8))
  let s : ℂ := (sigma : ℂ) + t * I
  let Z : ℂ → ℤ := MeromorphicOn.divisor (DirichletCharacter.LFunction chi)
    (closedBall ((2 : ℂ) + t * I) 6)
  have hW : 0 < W := zeroFreeWidth_pos hM hc (by linarith)
  have hWhalf : W ≤ 1 / 2 := min_le_left _ _
  have hchiNe : chi ≠ 1 := character_ne_one_of_isPrimitive hq chi hchi
  have hsnonzero : DirichletCharacter.LFunction chi s ≠ 0 := by
    apply hzeroFree q chi hchiNe (T + 6) (by linarith) s
    · simpa [s] using (ht.trans (by linarith : T ≤ T + 6))
    · have hsnear : 1 - W < sigma := by
        change 1 - W / 2 ≤ sigma at hsigma
        linarith
      simpa [s] using hsnear
  have hsdisk : s ∈ closedBall ((2 : ℂ) + t * I) 3 := by
    rw [mem_closedBall, Complex.dist_eq]
    have hsub : s - ((2 : ℂ) + t * I) = ((sigma - 2 : ℝ) : ℂ) := by
      dsimp [s]
      push_cast
      ring
    rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_le]
    change 1 - W / 2 ≤ sigma at hsigma
    constructor <;> linarith
  have hZfinite : Z.support.Finite :=
    divisor_LFunction_closedBall_support_finite hchiNe _ _
  have hZnonneg : 0 ≤ Z := divisor_LFunction_nonneg hchiNe _
  have hZsep : ∀ rho ∈ Z.support, W / 2 ≤ ‖s - rho‖ := by
    intro rho hrho
    have hrhoDisk : rho ∈ closedBall ((2 : ℂ) + t * I) 6 :=
      (MeromorphicOn.divisor (DirichletCharacter.LFunction chi)
        (closedBall ((2 : ℂ) + t * I) 6)).supportWithinDomain hrho
    have hrhoZero : DirichletCharacter.LFunction chi rho = 0 :=
      (mem_support_divisor_LFunction_iff hchiNe hrhoDisk).mp hrho
    have himdiff : |rho.im - t| ≤ 6 := by
      have habs := Complex.abs_im_le_norm (rho - ((2 : ℂ) + t * I))
      have hnorm := mem_closedBall.mp hrhoDisk
      rw [Complex.dist_eq] at hnorm
      simpa using habs.trans hnorm
    have hrhoim : |rho.im| ≤ T + 6 := by
      have htri := abs_add_le (rho.im - t) t
      rw [sub_add_cancel] at htri
      linarith
    have hrhore : rho.re ≤ 1 - W := by
      by_contra h
      exact hzeroFree q chi hchiNe (T + 6) (by linarith) rho hrhoim
        (lt_of_not_ge h) hrhoZero
    calc
      W / 2 ≤ sigma - rho.re := by
        change 1 - W / 2 ≤ sigma at hsigma
        linarith
      _ ≤ |sigma - rho.re| := le_abs_self _
      _ = |(s - rho).re| := by simp [s]
      _ ≤ ‖s - rho‖ := Complex.abs_re_le_norm _
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hlogt0 : 0 ≤ Real.log ((q : ℝ) * (|t| + 2)) :=
    Real.log_nonneg (one_le_two.trans (two_le_level_height (q := q) t))
  have hlogtH : Real.log ((q : ℝ) * (|t| + 2)) ≤ H := by
    apply Real.log_le_log (zero_lt_two.trans_le (two_le_level_height (q := q) t))
    exact mul_le_mul_of_nonneg_left (by linarith : |t| + 2 ≤ T + 8) hqpos.le
  have hH : 0 ≤ H := hlogt0.trans hlogtH
  have hAfA : (Af : ℝ) ≤ A := by exact_mod_cast (le_max_left Af Ad)
  have hAdA : (Ad : ℝ) ≤ A := by exact_mod_cast (le_max_right Af Ad)
  have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  have hresidual : ‖logDeriv (DirichletCharacter.LFunction chi) s -
      ∑ᶠ rho : ℂ, (Z rho : ℂ) / (s - rho)‖ ≤ 16 * ((A : ℝ) * H) / 3 := by
    apply (hfixed q hq chi hchi t s hsdisk hsnonzero).trans
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul hAfA hlogtH hlogt0 hA0) (by norm_num))
      (by norm_num)
  have hZmass : ((∑ᶠ rho : ℂ, Z rho : ℤ) : ℝ) ≤ 2 * (A : ℝ) * H := by
    apply (hmass q hq chi hchi t).trans
    nlinarith [mul_le_mul hAdA hlogtH hlogt0 hA0]
  have hsum : ‖∑ᶠ rho : ℂ, (Z rho : ℂ) / (s - rho)‖ ≤
      4 * (A : ℝ) * H / W := by
    calc
      _ ≤ ((∑ᶠ rho : ℂ, Z rho : ℤ) : ℝ) / (W / 2) :=
        norm_finsum_intCast_div_sub_le Z hZfinite hZnonneg (by positivity) hZsep
      _ ≤ (2 * (A : ℝ) * H) / (W / 2) :=
        div_le_div_of_nonneg_right hZmass (by positivity)
      _ = _ := by ring
  refine ⟨hsnonzero, ?_⟩
  change ‖logDeriv (DirichletCharacter.LFunction chi) s‖ ≤ 10 * (A : ℝ) * H / W
  calc
    _ ≤ ‖logDeriv (DirichletCharacter.LFunction chi) s -
        ∑ᶠ rho : ℂ, (Z rho : ℂ) / (s - rho)‖ +
        ‖∑ᶠ rho : ℂ, (Z rho : ℂ) / (s - rho)‖ := norm_le_norm_sub_add _ _
    _ ≤ 16 * ((A : ℝ) * H) / 3 + 4 * (A : ℝ) * H / W :=
      (add_le_add) hresidual hsum
    _ = ((A : ℝ) * H / W) * (16 * W / 3 + 4) := by
      field_simp [hW.ne']
    _ ≤ ((A : ℝ) * H / W) * 10 :=
      mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (mul_nonneg hA0 hH) hW.le)
    _ = _ := by ring

theorem exists_primitive_nearOne_reciprocal_bound {epsilon eta : ℝ}
    (hepsilon : 0 < epsilon) (heta : 0 < eta) :
    ∃ M : ℕ, 2 ≤ M ∧ ∃ c : ℝ, 0 < c ∧
      ∃ alpha : ℝ, 0 < alpha ∧ alpha ≤ 1 / 2 ∧
        ∀ (q : ℕ) [NeZero q], 1 < q →
          ∀ chi : DirichletCharacter ℂ q, chi.IsPrimitive →
            ∀ T : ℝ, 0 ≤ T → ∀ t sigma : ℝ, |t| ≤ T →
              1 - alpha * zeroFreeWidth M c epsilon q (T + 6) ≤ sigma →
                sigma ≤ 2 →
                  DirichletCharacter.LFunction chi ((sigma : ℂ) + t * I) ≠ 0 ∧
                  ‖(DirichletCharacter.LFunction chi
                      ((sigma : ℂ) + t * I))⁻¹‖ ≤
                    (3 / (alpha * zeroFreeWidth M c epsilon q (T + 6))) *
                      ((q : ℝ) * (T + 8)) ^ eta := by
  obtain ⟨M, hM, c, hc, A, hA, hlogBound⟩ :=
    exists_primitive_nearOne_logDeriv_bound hepsilon
  have hApos : (0 : ℝ) < A := by exact_mod_cast (show 0 < A by omega)
  let alpha : ℝ := min (1 / 2) (eta / (20 * (A : ℝ)))
  have halpha : 0 < alpha := lt_min (by norm_num) (div_pos heta (by positivity))
  have halphaHalf : alpha ≤ 1 / 2 := min_le_left _ _
  have halphaEta : 20 * (A : ℝ) * alpha ≤ eta := by
    have h := (le_div_iff₀ (show (0 : ℝ) < 20 * A by positivity)).mp
      (show alpha ≤ eta / (20 * (A : ℝ)) from min_le_right _ _)
    nlinarith
  refine ⟨M, hM, c, hc, alpha, halpha, halphaHalf, ?_⟩
  intro q _ hq chi hchi T hT t sigma ht hsigma hupper
  let W : ℝ := zeroFreeWidth M c epsilon q (T + 6)
  let H : ℝ := Real.log ((q : ℝ) * (T + 8))
  let sigma0 : ℝ := 1 + alpha * W
  let z0 : ℂ := (sigma0 : ℂ) + t * I
  let B : ℝ := 10 * (A : ℝ) * H / W
  have hW : 0 < W := zeroFreeWidth_pos hM hc (by linarith)
  have hWhalf : W ≤ 1 / 2 := min_le_left _ _
  have halphaW : 0 < alpha * W := mul_pos halpha hW
  have halphaWHalf : alpha * W ≤ W / 2 := by
    nlinarith [mul_le_mul_of_nonneg_right halphaHalf hW.le]
  have hsigmalo : 1 - W / 2 ≤ sigma := by
    change 1 - alpha * W ≤ sigma at hsigma
    linarith
  have hsigma0 : 1 < sigma0 := by dsimp [sigma0]; linarith
  have hsigma0Upper : sigma0 ≤ 2 := by dsimp [sigma0]; linarith
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hbase : 1 ≤ (q : ℝ) * (T + 8) := by
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
    nlinarith
  have hH : 0 ≤ H := Real.log_nonneg hbase
  have hB : 0 ≤ B := div_nonneg (by positivity) hW.le
  have hexp : Real.exp (eta * H) = ((q : ℝ) * (T + 8)) ^ eta := by
    rw [Real.rpow_def_of_pos (zero_lt_one.trans_le hbase)]
    dsimp [H]
    rw [mul_comm]
  have hpow : 1 ≤ ((q : ℝ) * (T + 8)) ^ eta :=
    Real.one_le_rpow hbase heta.le
  have hnonzero := (hlogBound q hq chi hchi T hT t sigma ht hsigmalo hupper).1
  refine ⟨hnonzero, ?_⟩
  change ‖(DirichletCharacter.LFunction chi ((sigma : ℂ) + t * I))⁻¹‖ ≤
    (3 / (alpha * W)) * ((q : ℝ) * (T + 8)) ^ eta
  by_cases hsright : sigma0 ≤ sigma
  · have hsone : 1 < sigma := hsigma0.trans_le hsright
    have hstart := norm_inv_LFunction_le_three_div_sub chi
      (s := (sigma : ℂ) + t * I) (by simpa using hsone) (by simpa using hupper)
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
      sub_zero, add_zero] at hstart
    calc
      _ ≤ 3 / (sigma - 1) := hstart
      _ ≤ 3 / (alpha * W) :=
        div_le_div_of_nonneg_left (by norm_num) halphaW (by dsimp [sigma0] at hsright; linarith)
      _ ≤ (3 / (alpha * W)) * ((q : ℝ) * (T + 8)) ^ eta := by
        simpa using mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ 3 / (alpha * W))
  · have hL : 0 ≤ sigma0 - sigma := sub_nonneg.mpr (le_of_not_ge hsright)
    have hLupper : sigma0 - sigma ≤ 2 * alpha * W := by
      change 1 - alpha * W ≤ sigma at hsigma
      dsimp [sigma0]
      linarith
    have hpoint (u : ℝ) : z0 - (u : ℂ) = ((sigma0 - u : ℝ) : ℂ) + t * I := by
      dsimp [z0]
      push_cast
      ring
    have hsegment (u : ℝ) (hu : u ∈ Icc (0 : ℝ) (sigma0 - sigma)) :
        1 - W / 2 ≤ sigma0 - u ∧ sigma0 - u ≤ 2 := by
      constructor <;> linarith [hu.1, hu.2]
    have hchiNe : chi ≠ 1 := character_ne_one_of_isPrimitive hq chi hchi
    have hprop := norm_inv_horizontal_le_exp (f := DirichletCharacter.LFunction chi)
      (c := z0) (L := sigma0 - sigma) (B := B) hL
      (fun u _ => DirichletCharacter.differentiable_LFunction hchiNe _)
      (fun u hu => by
        rw [hpoint]
        exact (hlogBound q hq chi hchi T hT t (sigma0 - u) ht
          (hsegment u hu).1 (hsegment u hu).2).1)
      (fun u hu => by
        rw [hpoint]
        exact (hlogBound q hq chi hchi T hT t (sigma0 - u) ht
          (hsegment u hu).1 (hsegment u hu).2).2)
    have hend : z0 - ((sigma0 - sigma : ℝ) : ℂ) =
        (sigma : ℂ) + t * I := by rw [hpoint]; simp
    rw [hend] at hprop
    have hstart : ‖(DirichletCharacter.LFunction chi z0)⁻¹‖ ≤ 3 / (alpha * W) := by
      have h := norm_inv_LFunction_le_three_div_sub chi (s := z0)
        (by simpa [z0] using hsigma0) (by simpa [z0] using hsigma0Upper)
      simpa [z0, sigma0] using h
    have hBL : B * (sigma0 - sigma) ≤ eta * H := by
      calc
        _ ≤ B * (2 * alpha * W) := mul_le_mul_of_nonneg_left hLupper hB
        _ = (20 * (A : ℝ) * alpha) * H := by
          dsimp [B]
          field_simp [hW.ne']
          ring
        _ ≤ eta * H := mul_le_mul_of_nonneg_right halphaEta hH
    calc
      _ ≤ ‖(DirichletCharacter.LFunction chi z0)⁻¹‖ *
          Real.exp (B * (sigma0 - sigma)) := hprop
      _ ≤ (3 / (alpha * W)) * Real.exp (eta * H) :=
        mul_le_mul hstart (Real.exp_le_exp.mpr hBL) (Real.exp_pos _).le (by positivity)
      _ = _ := by rw [hexp]

theorem norm_inv_inducingEulerProduct_le_sq
    {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q)
    {s : ℂ} (hs : (1 / 2 : ℝ) ≤ s.re) :
    ‖(inducingEulerProduct chi s)⁻¹‖ ≤ (q : ℝ) ^ 2 := by
  have hfactor (p : ℕ) (hp : p.Prime) :
      ‖(1 - chi.primitiveCharacter p * (p : ℂ) ^ (-s))⁻¹‖ ≤ (p : ℝ) ^ 2 := by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hp1 : (1 : ℝ) ≤ p := by linarith
    have hroot : (4 / 3 : ℝ) ≤ Real.sqrt (p : ℝ) := by
      nlinarith [Real.sq_sqrt (Nat.cast_nonneg p), Real.sqrt_nonneg (p : ℝ)]
    have hpow : (4 / 3 : ℝ) ≤ (p : ℝ) ^ s.re := by
      calc
        _ ≤ Real.sqrt (p : ℝ) := hroot
        _ = (p : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hp1 hs
    have hw : ‖chi.primitiveCharacter p * (p : ℂ) ^ (-s)‖ ≤ (3 / 4 : ℝ) := by
      rw [norm_mul, Complex.norm_natCast_cpow_of_pos hp.pos, neg_re,
        Real.rpow_neg (Nat.cast_nonneg p)]
      calc
        _ ≤ 1 * ((p : ℝ) ^ s.re)⁻¹ :=
          mul_le_mul_of_nonneg_right (chi.primitiveCharacter.norm_le_one p)
            (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg p) _))
        _ ≤ (3 / 4 : ℝ) := by
          have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4 / 3) hpow
          norm_num [one_div] at h ⊢
          exact h
    have hden : (1 / 4 : ℝ) ≤
        ‖1 - chi.primitiveCharacter p * (p : ℂ) ^ (-s)‖ := by
      have hreverse := norm_sub_norm_le (1 : ℂ)
        (chi.primitiveCharacter p * (p : ℂ) ^ (-s))
      simp only [norm_one] at hreverse
      linarith
    calc
      _ ≤ (4 : ℝ) := by
        rw [norm_inv]
        have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 4) hden
        norm_num [one_div] at h ⊢
        exact h
      _ ≤ _ := by nlinarith
  rw [inducingEulerProduct, ← Finset.prod_inv_distrib]
  calc
    _ ≤ ∏ p ∈ q.primeFactors,
        ‖(1 - chi.primitiveCharacter p * (p : ℂ) ^ (-s))⁻¹‖ :=
      Finset.norm_prod_le _ _
    _ ≤ ∏ p ∈ q.primeFactors, (p : ℝ) ^ 2 :=
      Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
        (fun p hp => hfactor p (Nat.prime_of_mem_primeFactors hp))
    _ = (∏ p ∈ q.primeFactors, (p : ℝ)) ^ 2 :=
      Finset.prod_pow q.primeFactors 2 (fun p : ℕ => (p : ℝ))
    _ = ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) ^ 2 := by
      push_cast
      rfl
    _ ≤ (q : ℝ) ^ 2 := by
      gcongr
      exact_mod_cast Nat.le_of_dvd (NeZero.pos q) (Nat.prod_primeFactors_dvd q)

theorem exists_nonprincipal_nearOne_reciprocal_bound {epsilon eta : ℝ}
    (hepsilon : 0 < epsilon) (heta : 0 < eta) :
    ∃ M : ℕ, 2 ≤ M ∧ ∃ c : ℝ, 0 < c ∧
      ∃ alpha : ℝ, 0 < alpha ∧ alpha ≤ 1 / 2 ∧
        ∀ (q : ℕ) [NeZero q] (chi : DirichletCharacter ℂ q), chi ≠ 1 →
          ∀ T : ℝ, 0 ≤ T → ∀ t sigma : ℝ, |t| ≤ T →
            1 - alpha * zeroFreeWidth M c epsilon q (T + 6) ≤ sigma →
              sigma ≤ 2 →
                DirichletCharacter.LFunction chi ((sigma : ℂ) + t * I) ≠ 0 ∧
                ‖(DirichletCharacter.LFunction chi
                    ((sigma : ℂ) + t * I))⁻¹‖ ≤
                  (q : ℝ) ^ 2 *
                    (3 / (alpha * zeroFreeWidth M c epsilon q (T + 6))) *
                    ((q : ℝ) * (T + 8)) ^ eta := by
  obtain ⟨M, hM, c, hc, alpha, halpha, halphaHalf, hprimitive⟩ :=
    exists_primitive_nearOne_reciprocal_bound hepsilon heta
  refine ⟨M, hM, c, hc, alpha, halpha, halphaHalf, ?_⟩
  intro q _ chi hchi T hT t sigma ht hsigma hupper
  let d : ℕ := chi.conductor
  have hdne : d ≠ 0 := chi.conductor_ne_zero
  let : NeZero d := ⟨hdne⟩
  have hd1 : 1 < d := by
    have hdnotone : d ≠ 1 := by
      intro h
      exact hchi (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h)
    omega
  have hdq : d ≤ q := Nat.le_of_dvd (NeZero.pos q) chi.conductor_dvd_level
  let Wq : ℝ := zeroFreeWidth M c epsilon q (T + 6)
  let Wd : ℝ := zeroFreeWidth M c epsilon d (T + 6)
  have hWq : 0 < Wq := zeroFreeWidth_pos hM hc (by linarith)
  have hWd : 0 < Wd := zeroFreeWidth_pos hM hc (by linarith)
  have hWqd : Wq ≤ Wd :=
    zeroFreeWidth_antitone_level hM hc.le hepsilon.le (by linarith) hdq
  have hsigmaD : 1 - alpha * Wd ≤ sigma := by
    have := mul_le_mul_of_nonneg_left hWqd halpha.le
    change 1 - alpha * Wq ≤ sigma at hsigma
    linarith
  have hsigmaHalf : (1 / 2 : ℝ) ≤ sigma := by
    have hWqhalf : Wq ≤ 1 / 2 := min_le_left _ _
    have hprod := mul_le_mul halphaHalf hWqhalf hWq.le (by norm_num : (0 : ℝ) ≤ 1 / 2)
    change 1 - alpha * Wq ≤ sigma at hsigma
    nlinarith
  have hprim := hprimitive d hd1 chi.primitiveCharacter
    chi.primitiveCharacter_isPrimitive T hT t sigma ht hsigmaD hupper
  let s : ℂ := (sigma : ℂ) + t * I
  have hEuler : inducingEulerProduct chi s ≠ 0 :=
    inducingEulerProduct_ne_zero_of_re_pos chi (by simp [s]; linarith)
  have hnonzero : DirichletCharacter.LFunction chi s ≠ 0 := by
    rw [LFunction_eq_inducingPrimitive_mul_inducingEulerProduct chi (.inl hchi)]
    exact mul_ne_zero hprim.1 hEuler
  refine ⟨hnonzero, ?_⟩
  change ‖(DirichletCharacter.LFunction chi s)⁻¹‖ ≤
    (q : ℝ) ^ 2 * (3 / (alpha * Wq)) * ((q : ℝ) * (T + 8)) ^ eta
  have hquot : 3 / (alpha * Wd) ≤ 3 / (alpha * Wq) :=
    div_le_div_of_nonneg_left (by norm_num) (mul_pos halpha hWq)
      (mul_le_mul_of_nonneg_left hWqd halpha.le)
  have hlevel : ((d : ℝ) * (T + 8)) ^ eta ≤
      ((q : ℝ) * (T + 8)) ^ eta := by
    apply Real.rpow_le_rpow (by positivity)
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hdq) (by linarith)) heta.le
  have hboundPrim : ‖(DirichletCharacter.LFunction chi.primitiveCharacter s)⁻¹‖ ≤
      (3 / (alpha * Wq)) * ((q : ℝ) * (T + 8)) ^ eta := by
    apply hprim.2.trans
    exact mul_le_mul hquot hlevel (Real.rpow_nonneg (by positivity) _)
      (by positivity)
  rw [LFunction_eq_inducingPrimitive_mul_inducingEulerProduct chi (.inl hchi),
    mul_inv_rev, norm_mul]
  calc
    _ ≤ (q : ℝ) ^ 2 *
        ((3 / (alpha * Wq)) * ((q : ℝ) * (T + 8)) ^ eta) :=
      mul_le_mul (norm_inv_inducingEulerProduct_le_sq chi (by simpa [s] using hsigmaHalf))
        hboundPrim (norm_nonneg _) (sq_nonneg _)
    _ = _ := by ring

noncomputable def zetaZeroFreeWidth (M : ℕ) (T : ℝ) : ℝ :=
  min (1 / 2) (1 / ((M : ℝ) ^ 2 * Real.log (T + 2)))

theorem zetaZeroFreeWidth_pos {M : ℕ} {T : ℝ}
    (hM : 2 ≤ M) (hT : 0 ≤ T) : 0 < zetaZeroFreeWidth M T := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  exact lt_min (by norm_num)
    (one_div_pos.mpr (mul_pos (sq_pos_of_pos hMpos) (Real.log_pos (by linarith))))

theorem zeroFreeWidth_le_zetaZeroFreeWidth {M Mz q : ℕ} [NeZero q]
    {c epsilon T : ℝ} (hMz : 2 ≤ Mz) (hMzM : Mz ≤ M) (hT : 0 ≤ T) :
    zeroFreeWidth M c epsilon q T ≤ zetaZeroFreeWidth Mz T := by
  have hMzpos : (0 : ℝ) < Mz := by exact_mod_cast (show 0 < Mz by omega)
  have hMzMR : (Mz : ℝ) ≤ M := by exact_mod_cast hMzM
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q from NeZero.pos q)
  have hlogpos : 0 < Real.log (T + 2) := Real.log_pos (by linarith)
  have hlogle : Real.log (T + 2) ≤ Real.log ((q : ℝ) * (T + 2)) :=
    Real.log_le_log (by linarith) (by nlinarith)
  apply le_min (min_le_left _ _)
  apply ((min_le_right _ _).trans (min_le_left _ _)).trans
  exact one_div_le_one_div_of_le (mul_pos (sq_pos_of_pos hMzpos) hlogpos)
    (mul_le_mul ((sq_le_sq₀ hMzpos.le (Nat.cast_nonneg M)).mpr hMzMR)
      hlogle hlogpos.le (sq_nonneg _))

theorem exists_regularizedZeta_zeroFree_rectangle :
    ∃ M : ℕ, 2 ≤ M ∧ ∀ T : ℝ, 0 ≤ T → ∀ s : ℂ, |s.im| ≤ T →
      1 - zetaZeroFreeWidth M T < s.re → riemannZeta₁ s ≠ 0 := by
  obtain ⟨M, hM, hzero⟩ := exists_nat_riemannZeta_zero_re_lt
  refine ⟨M, hM, ?_⟩
  intro T hT s him hnear hregzero
  have hsone : s ≠ 1 := by
    intro h
    subst s
    simp at hregzero
  have hzetazero : riemannZeta s = 0 := by
    rw [riemannZeta_eq_inv_sub_mul hsone, hregzero, mul_zero]
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hlogpos : 0 < Real.log (|s.im| + 2) := Real.log_pos (by linarith [abs_nonneg s.im])
  have hlogle : Real.log (|s.im| + 2) ≤ Real.log (T + 2) :=
    Real.log_le_log (by positivity) (by linarith)
  have hgap : 1 / ((M : ℝ) ^ 2 * Real.log (T + 2)) ≤
      1 / ((M : ℝ) ^ 2 * Real.log (|s.im| + 2)) :=
    one_div_le_one_div_of_le (mul_pos (sq_pos_of_pos hMpos) hlogpos)
      (mul_le_mul_of_nonneg_left hlogle (sq_nonneg _))
  have hwidth : zetaZeroFreeWidth M T ≤
      1 / ((M : ℝ) ^ 2 * Real.log (|s.im| + 2)) :=
    (min_le_right _ _).trans hgap
  linarith [hzero s hzetazero]

theorem exists_regularizedZeta_nearOne_logDeriv_bound :
    ∃ M : ℕ, 2 ≤ M ∧ ∃ A : ℕ, 37 ≤ A ∧
      ∀ T : ℝ, 0 ≤ T → ∀ t sigma : ℝ, |t| ≤ T →
        1 - zetaZeroFreeWidth M (T + 6) / 2 ≤ sigma → sigma ≤ 2 →
          riemannZeta₁ ((sigma : ℂ) + t * I) ≠ 0 ∧
          ‖logDeriv riemannZeta₁ ((sigma : ℂ) + t * I)‖ ≤
            10 * (A : ℝ) * Real.log (T + 8) / zetaZeroFreeWidth M (T + 6) := by
  obtain ⟨M, hM, hzeroFree⟩ := exists_regularizedZeta_zeroFree_rectangle
  obtain ⟨Af, hAf, hfixed⟩ :=
    exists_nat_norm_logDeriv_riemannZeta₁_sub_radiusSix_divisor_finsum_le
  obtain ⟨Ad, _hAd, hmass⟩ := exists_nat_finsum_divisor_riemannZeta₁_radiusSix_le
  let A : ℕ := max Af Ad
  refine ⟨M, hM, A, hAf.trans (le_max_left _ _), ?_⟩
  intro T hT t sigma ht hsigma hupper
  let W : ℝ := zetaZeroFreeWidth M (T + 6)
  let H : ℝ := Real.log (T + 8)
  let s : ℂ := (sigma : ℂ) + t * I
  let Z : ℂ → ℤ := MeromorphicOn.divisor riemannZeta₁
    (closedBall ((2 : ℂ) + t * I) 6)
  have hW : 0 < W := zetaZeroFreeWidth_pos hM (by linarith)
  have hWhalf : W ≤ 1 / 2 := min_le_left _ _
  have hsnonzero : riemannZeta₁ s ≠ 0 := by
    apply hzeroFree (T + 6) (by linarith) s
    · simpa [s] using (ht.trans (by linarith : T ≤ T + 6))
    · have hsnear : 1 - W < sigma := by
        change 1 - W / 2 ≤ sigma at hsigma
        linarith
      simpa [s] using hsnear
  have hsdisk : s ∈ closedBall ((2 : ℂ) + t * I) 3 := by
    rw [mem_closedBall, Complex.dist_eq]
    have hsub : s - ((2 : ℂ) + t * I) = ((sigma - 2 : ℝ) : ℂ) := by
      dsimp [s]
      push_cast
      ring
    rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_le]
    change 1 - W / 2 ≤ sigma at hsigma
    constructor <;> linarith
  have hZfinite : Z.support.Finite :=
    divisor_riemannZeta₁_closedBall_support_finite _ _
  have hZnonneg : 0 ≤ Z := divisor_riemannZeta₁_nonneg _
  have hZsep : ∀ rho ∈ Z.support, W / 2 ≤ ‖s - rho‖ := by
    intro rho hrho
    have hrhoDisk : rho ∈ closedBall ((2 : ℂ) + t * I) 6 :=
      (MeromorphicOn.divisor riemannZeta₁
        (closedBall ((2 : ℂ) + t * I) 6)).supportWithinDomain hrho
    have hrhoZero : riemannZeta₁ rho = 0 :=
      (mem_support_divisor_riemannZeta₁_iff hrhoDisk).mp hrho
    have himdiff : |rho.im - t| ≤ 6 := by
      have habs := Complex.abs_im_le_norm (rho - ((2 : ℂ) + t * I))
      have hnorm := mem_closedBall.mp hrhoDisk
      rw [Complex.dist_eq] at hnorm
      simpa using habs.trans hnorm
    have hrhoim : |rho.im| ≤ T + 6 := by
      have htri := abs_add_le (rho.im - t) t
      rw [sub_add_cancel] at htri
      linarith
    have hrhore : rho.re ≤ 1 - W := by
      by_contra h
      exact hzeroFree (T + 6) (by linarith) rho hrhoim (lt_of_not_ge h) hrhoZero
    calc
      W / 2 ≤ sigma - rho.re := by
        change 1 - W / 2 ≤ sigma at hsigma
        linarith
      _ ≤ |sigma - rho.re| := le_abs_self _
      _ = |(s - rho).re| := by simp [s]
      _ ≤ ‖s - rho‖ := Complex.abs_re_le_norm _
  have hlogt0 : 0 ≤ Real.log (|t| + 2) := Real.log_nonneg (by linarith [abs_nonneg t])
  have hlogtH : Real.log (|t| + 2) ≤ H :=
    Real.log_le_log (by positivity) (by linarith)
  have hH : 0 ≤ H := hlogt0.trans hlogtH
  have hAfA : (Af : ℝ) ≤ A := by exact_mod_cast (le_max_left Af Ad)
  have hAdA : (Ad : ℝ) ≤ A := by exact_mod_cast (le_max_right Af Ad)
  have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  have hresidual : ‖logDeriv riemannZeta₁ s -
      ∑ᶠ rho : ℂ, (Z rho : ℂ) / (s - rho)‖ ≤ 16 * ((A : ℝ) * H) / 3 := by
    apply (hfixed t s hsdisk hsnonzero).trans
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul hAfA hlogtH hlogt0 hA0) (by norm_num))
      (by norm_num)
  have hZmass : ((∑ᶠ rho : ℂ, Z rho : ℤ) : ℝ) ≤ 2 * (A : ℝ) * H := by
    apply (hmass t).trans
    nlinarith [mul_le_mul hAdA hlogtH hlogt0 hA0]
  have hsum : ‖∑ᶠ rho : ℂ, (Z rho : ℂ) / (s - rho)‖ ≤
      4 * (A : ℝ) * H / W := by
    calc
      _ ≤ ((∑ᶠ rho : ℂ, Z rho : ℤ) : ℝ) / (W / 2) :=
        norm_finsum_intCast_div_sub_le Z hZfinite hZnonneg (by positivity) hZsep
      _ ≤ (2 * (A : ℝ) * H) / (W / 2) :=
        div_le_div_of_nonneg_right hZmass (by positivity)
      _ = _ := by ring
  refine ⟨hsnonzero, ?_⟩
  change ‖logDeriv riemannZeta₁ s‖ ≤ 10 * (A : ℝ) * H / W
  calc
    _ ≤ ‖logDeriv riemannZeta₁ s - ∑ᶠ rho : ℂ, (Z rho : ℂ) / (s - rho)‖ +
        ‖∑ᶠ rho : ℂ, (Z rho : ℂ) / (s - rho)‖ := norm_le_norm_sub_add _ _
    _ ≤ 16 * ((A : ℝ) * H) / 3 + 4 * (A : ℝ) * H / W := add_le_add hresidual hsum
    _ = ((A : ℝ) * H / W) * (16 * W / 3 + 4) := by field_simp [hW.ne']
    _ ≤ ((A : ℝ) * H / W) * 10 :=
      mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (mul_nonneg hA0 hH) hW.le)
    _ = _ := by ring

noncomputable def regularizedReciprocalZeta (s : ℂ) : ℂ := (s - 1) / riemannZeta₁ s

theorem regularizedReciprocalZeta_eq_inv {s : ℂ} (hs : s ≠ 1) :
    regularizedReciprocalZeta s = (riemannZeta s)⁻¹ := by
  rw [regularizedReciprocalZeta, riemannZeta_eq_inv_sub_mul hs, mul_inv_rev, inv_inv]
  ring

theorem differentiableAt_regularizedReciprocalZeta {s : ℂ}
    (hs : riemannZeta₁ s ≠ 0) : DifferentiableAt ℂ regularizedReciprocalZeta s :=
  by
    have hd := (differentiableAt_id (𝕜 := ℂ) (x := s)).sub_const (1 : ℂ)
    exact hd.div differentiable_riemannZeta₁.differentiableAt hs

theorem norm_regularizedReciprocalZeta_le_three_div_sub
    {s : ℂ} (hs : 1 < s.re) (hupper : s.re ≤ 2) :
    ‖regularizedReciprocalZeta s‖ ≤ 3 / (s.re - 1) := by
  have hsone : s ≠ 1 := by
    intro h
    subst s
    norm_num at hs
  rw [regularizedReciprocalZeta_eq_inv hsone]
  simpa only [DirichletCharacter.LFunction_modOne_eq] using
    norm_inv_LFunction_le_three_div_sub (1 : DirichletCharacter ℂ 1) hs hupper

theorem exists_regularizedZeta_nearOne_reciprocal_bound {eta : ℝ} (heta : 0 < eta) :
    ∃ M : ℕ, 2 ≤ M ∧ ∃ alpha : ℝ, 0 < alpha ∧ alpha ≤ 1 / 2 ∧
      ∀ T : ℝ, 0 ≤ T → ∀ t sigma : ℝ, |t| ≤ T →
        1 - alpha * zetaZeroFreeWidth M (T + 6) ≤ sigma → sigma ≤ 2 →
          riemannZeta₁ ((sigma : ℂ) + t * I) ≠ 0 ∧
          ‖regularizedReciprocalZeta ((sigma : ℂ) + t * I)‖ ≤
            (3 / (alpha * zetaZeroFreeWidth M (T + 6))) * (T + 8) ^ eta := by
  obtain ⟨M, hM, A, hA, hlogBound⟩ := exists_regularizedZeta_nearOne_logDeriv_bound
  have hApos : (0 : ℝ) < A := by exact_mod_cast (show 0 < A by omega)
  let alpha : ℝ := min (1 / 2) (eta / (20 * (A : ℝ)))
  have halpha : 0 < alpha := lt_min (by norm_num) (div_pos heta (by positivity))
  have halphaHalf : alpha ≤ 1 / 2 := min_le_left _ _
  have halphaEta : 20 * (A : ℝ) * alpha ≤ eta := by
    have h := (le_div_iff₀ (show (0 : ℝ) < 20 * A by positivity)).mp
      (show alpha ≤ eta / (20 * (A : ℝ)) from min_le_right _ _)
    nlinarith
  refine ⟨M, hM, alpha, halpha, halphaHalf, ?_⟩
  intro T hT t sigma ht hsigma hupper
  let W : ℝ := zetaZeroFreeWidth M (T + 6)
  let H : ℝ := Real.log (T + 8)
  let sigma0 : ℝ := 1 + alpha * W
  let z0 : ℂ := (sigma0 : ℂ) + t * I
  let B : ℝ := 10 * (A : ℝ) * H / W
  have hW : 0 < W := zetaZeroFreeWidth_pos hM (by linarith)
  have hWhalf : W ≤ 1 / 2 := min_le_left _ _
  have halphaW : 0 < alpha * W := mul_pos halpha hW
  have halphaWHalf : alpha * W ≤ W / 2 := by
    nlinarith [mul_le_mul_of_nonneg_right halphaHalf hW.le]
  have hsigmalo : 1 - W / 2 ≤ sigma := by
    change 1 - alpha * W ≤ sigma at hsigma
    linarith
  have hsigma0 : 1 < sigma0 := by dsimp [sigma0]; linarith
  have hsigma0Upper : sigma0 ≤ 2 := by dsimp [sigma0]; linarith
  have hbase : 1 ≤ T + 8 := by linarith
  have hH : 0 ≤ H := Real.log_nonneg hbase
  have hB : 0 ≤ B := div_nonneg (by positivity) hW.le
  have hexp : Real.exp (eta * H) = (T + 8) ^ eta := by
    rw [Real.rpow_def_of_pos (zero_lt_one.trans_le hbase)]
    dsimp [H]
    rw [mul_comm]
  have hpow : 1 ≤ (T + 8) ^ eta := Real.one_le_rpow hbase heta.le
  refine ⟨(hlogBound T hT t sigma ht hsigmalo hupper).1, ?_⟩
  change ‖regularizedReciprocalZeta ((sigma : ℂ) + t * I)‖ ≤
    (3 / (alpha * W)) * (T + 8) ^ eta
  by_cases hsright : sigma0 ≤ sigma
  · have hsone : 1 < sigma := hsigma0.trans_le hsright
    have hstart := norm_regularizedReciprocalZeta_le_three_div_sub
      (s := (sigma : ℂ) + t * I) (by simpa using hsone) (by simpa using hupper)
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
      sub_zero, add_zero] at hstart
    calc
      _ ≤ 3 / (sigma - 1) := hstart
      _ ≤ 3 / (alpha * W) :=
        div_le_div_of_nonneg_left (by norm_num) halphaW (by dsimp [sigma0] at hsright; linarith)
      _ ≤ (3 / (alpha * W)) * (T + 8) ^ eta := by
        simpa using mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ 3 / (alpha * W))
  · have hL : 0 ≤ sigma0 - sigma := sub_nonneg.mpr (le_of_not_ge hsright)
    have hLupper : sigma0 - sigma ≤ 2 * alpha * W := by
      change 1 - alpha * W ≤ sigma at hsigma
      dsimp [sigma0]
      linarith
    have hpoint (u : ℝ) : z0 - (u : ℂ) = ((sigma0 - u : ℝ) : ℂ) + t * I := by
      dsimp [z0]
      push_cast
      ring
    have hsegment (u : ℝ) (hu : u ∈ Icc (0 : ℝ) (sigma0 - sigma)) :
        1 - W / 2 ≤ sigma0 - u ∧ sigma0 - u ≤ 2 := by
      constructor <;> linarith [hu.1, hu.2]
    have hprop := norm_inv_horizontal_le_exp (f := riemannZeta₁)
      (c := z0) (L := sigma0 - sigma) (B := B) hL
      (fun _ _ => differentiable_riemannZeta₁.differentiableAt)
      (fun u hu => by
        rw [hpoint]
        exact (hlogBound T hT t (sigma0 - u) ht
          (hsegment u hu).1 (hsegment u hu).2).1)
      (fun u hu => by
        rw [hpoint]
        exact (hlogBound T hT t (sigma0 - u) ht
          (hsegment u hu).1 (hsegment u hu).2).2)
    have hend : z0 - ((sigma0 - sigma : ℝ) : ℂ) =
        (sigma : ℂ) + t * I := by rw [hpoint]; simp
    rw [hend] at hprop
    have hnormSquare (r : ℝ) :
        ‖((r : ℂ) + t * I) - 1‖ ^ 2 = (r - 1) ^ 2 + t ^ 2 := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re,
        Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.one_re, Complex.sub_im,
        Complex.add_im, Complex.mul_im, Complex.one_im]
      ring
    have hrealSquare : (sigma - 1) ^ 2 ≤ (alpha * W) ^ 2 := by
      apply sq_le_sq.mpr
      rw [abs_of_pos halphaW, abs_le]
      change 1 - alpha * W ≤ sigma at hsigma
      dsimp [sigma0] at hsright
      constructor <;> linarith
    have hnumerator : ‖((sigma : ℂ) + t * I) - 1‖ ≤ ‖z0 - 1‖ := by
      apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      change ‖((sigma : ℂ) + t * I) - 1‖ ^ 2 ≤
        ‖((sigma0 : ℂ) + t * I) - 1‖ ^ 2
      rw [hnormSquare, hnormSquare]
      dsimp [sigma0]
      nlinarith
    have hstart : ‖regularizedReciprocalZeta z0‖ ≤ 3 / (alpha * W) := by
      have h := norm_regularizedReciprocalZeta_le_three_div_sub (s := z0)
        (by simpa [z0] using hsigma0) (by simpa [z0] using hsigma0Upper)
      simpa [z0, sigma0] using h
    have hBL : B * (sigma0 - sigma) ≤ eta * H := by
      calc
        _ ≤ B * (2 * alpha * W) := mul_le_mul_of_nonneg_left hLupper hB
        _ = (20 * (A : ℝ) * alpha) * H := by
          dsimp [B]
          field_simp [hW.ne']
          ring
        _ ≤ eta * H := mul_le_mul_of_nonneg_right halphaEta hH
    calc
      _ = ‖((sigma : ℂ) + t * I) - 1‖ *
          ‖(riemannZeta₁ ((sigma : ℂ) + t * I))⁻¹‖ := by
        simp only [regularizedReciprocalZeta, div_eq_mul_inv, norm_mul]
      _ ≤ ‖((sigma : ℂ) + t * I) - 1‖ *
          (‖(riemannZeta₁ z0)⁻¹‖ * Real.exp (B * (sigma0 - sigma))) :=
        mul_le_mul_of_nonneg_left hprop (norm_nonneg _)
      _ ≤ ‖z0 - 1‖ *
          (‖(riemannZeta₁ z0)⁻¹‖ * Real.exp (B * (sigma0 - sigma))) :=
        mul_le_mul_of_nonneg_right hnumerator (by positivity)
      _ = ‖regularizedReciprocalZeta z0‖ * Real.exp (B * (sigma0 - sigma)) := by
        simp only [regularizedReciprocalZeta, div_eq_mul_inv, norm_mul]
        ring
      _ ≤ (3 / (alpha * W)) * Real.exp (eta * H) :=
        mul_le_mul hstart (Real.exp_le_exp.mpr hBL) (Real.exp_pos _).le (by positivity)
      _ = _ := by rw [hexp]

theorem inducingEulerProduct_one_eq (q : ℕ) [NeZero q] (s : ℂ) :
    inducingEulerProduct (1 : DirichletCharacter ℂ q) s =
      ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-s)) := by
  unfold inducingEulerProduct
  apply Finset.prod_congr rfl
  intro p hp
  have : Subsingleton (ZMod (1 : DirichletCharacter ℂ q).conductor) := by
    rw [DirichletCharacter.conductor_one]
    infer_instance
  simp only [DirichletCharacter.primitiveCharacter_one]
  rw [MulChar.one_apply (isUnit_of_subsingleton _), one_mul]

noncomputable def analyticReciprocalL {q : ℕ} [NeZero q]
    (chi : DirichletCharacter ℂ q) (s : ℂ) : ℂ := by
  classical
  exact if chi = 1 then regularizedReciprocalZeta s / inducingEulerProduct chi s
    else (DirichletCharacter.LFunction chi s)⁻¹

theorem analyticReciprocalL_eq_inv_of_ne_one {q : ℕ} [NeZero q]
    (chi : DirichletCharacter ℂ q) {s : ℂ} (hs : s ≠ 1) :
    analyticReciprocalL chi s = (DirichletCharacter.LFunction chi s)⁻¹ := by
  classical
  by_cases hchi : chi = 1
  · subst chi
    rw [analyticReciprocalL, ite_eq_left rfl, regularizedReciprocalZeta_eq_inv hs]
    have hfactor : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q) s =
        inducingEulerProduct (1 : DirichletCharacter ℂ q) s * riemannZeta s := by
      rw [inducingEulerProduct_one_eq]
      exact DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hs
    rw [hfactor, mul_inv_rev]
    ring
  · simp only [analyticReciprocalL, ite_eq_right hchi]

theorem analyticReciprocalL_eq_moebiusSeries {q : ℕ} [NeZero q]
    (chi : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    analyticReciprocalL chi s =
      LSeries (fun n => chi n * (ArithmeticFunction.moebius n : ℂ)) s := by
  have hsone : s ≠ 1 := by intro h; subst s; norm_num at hs
  rw [analyticReciprocalL_eq_inv_of_ne_one chi hsone,
    moebiusCharacterSeries_eq_inv chi hs]

theorem differentiableAt_analyticReciprocalL {q : ℕ} [NeZero q]
    (chi : DirichletCharacter ℂ q) {s : ℂ} (hsre : 0 < s.re)
    (hprincipal : chi = 1 → riemannZeta₁ s ≠ 0)
    (hnonprincipal : chi ≠ 1 → DirichletCharacter.LFunction chi s ≠ 0) :
    DifferentiableAt ℂ (analyticReciprocalL chi) s := by
  classical
  by_cases hchi : chi = 1
  · have hfun : analyticReciprocalL chi =
        fun z => regularizedReciprocalZeta z / inducingEulerProduct chi z := by
      funext z
      simp only [analyticReciprocalL, ite_eq_left hchi]
    rw [hfun]
    exact (differentiableAt_regularizedReciprocalZeta (hprincipal hchi)).div
      (differentiable_inducingEulerProduct chi s)
      (inducingEulerProduct_ne_zero_of_re_pos chi hsre)
  · have hfun : analyticReciprocalL chi =
        fun z => (DirichletCharacter.LFunction chi z)⁻¹ := by
      funext z
      simp only [analyticReciprocalL, ite_eq_right hchi]
    rw [hfun]
    exact (DirichletCharacter.differentiable_LFunction hchi s).inv (hnonprincipal hchi)

theorem exists_analyticReciprocalL_nearOne_bound {epsilon eta : ℝ}
    (hepsilon : 0 < epsilon) (heta : 0 < eta) :
    ∃ M : ℕ, 2 ≤ M ∧ ∃ c : ℝ, 0 < c ∧
      ∃ alpha : ℝ, 0 < alpha ∧ alpha ≤ 1 / 2 ∧
        ∀ (q : ℕ) [NeZero q] (chi : DirichletCharacter ℂ q),
          ∀ T : ℝ, 0 ≤ T → ∀ t sigma : ℝ, |t| ≤ T →
            1 - alpha * zeroFreeWidth M c epsilon q (T + 6) ≤ sigma →
              sigma ≤ 2 →
                DifferentiableAt ℂ (analyticReciprocalL chi) ((sigma : ℂ) + t * I) ∧
                ‖analyticReciprocalL chi ((sigma : ℂ) + t * I)‖ ≤
                  (q : ℝ) ^ 2 *
                    (3 / (alpha * zeroFreeWidth M c epsilon q (T + 6))) *
                    ((q : ℝ) * (T + 8)) ^ eta := by
  obtain ⟨Mn, hMn, c, hc, an, han, hanHalf, hn⟩ :=
    exists_nonprincipal_nearOne_reciprocal_bound hepsilon heta
  obtain ⟨Mz, hMz, az, haz, hazHalf, hz⟩ :=
    exists_regularizedZeta_nearOne_reciprocal_bound heta
  let M : ℕ := max Mn Mz
  let alpha : ℝ := min an az
  have hM : 2 ≤ M := hMn.trans (le_max_left _ _)
  have halpha : 0 < alpha := lt_min han haz
  have halphaN : alpha ≤ an := min_le_left _ _
  have halphaZ : alpha ≤ az := min_le_right _ _
  have halphaHalf : alpha ≤ 1 / 2 := halphaN.trans hanHalf
  refine ⟨M, hM, c, hc, alpha, halpha, halphaHalf, ?_⟩
  intro q _ chi T hT t sigma ht hsigma hupper
  let W : ℝ := zeroFreeWidth M c epsilon q (T + 6)
  let Wn : ℝ := zeroFreeWidth Mn c epsilon q (T + 6)
  let Wz : ℝ := zetaZeroFreeWidth Mz (T + 6)
  let s : ℂ := (sigma : ℂ) + t * I
  have hW : 0 < W := zeroFreeWidth_pos hM hc (by linarith)
  have hWn : 0 < Wn := zeroFreeWidth_pos hMn hc (by linarith)
  have hWz : 0 < Wz := zetaZeroFreeWidth_pos hMz (by linarith)
  have hWWn : W ≤ Wn := zeroFreeWidth_mono_constants hMn
    (le_max_left _ _) le_rfl (by linarith)
  have hWWz : W ≤ Wz := zeroFreeWidth_le_zetaZeroFreeWidth hMz
    (le_max_right _ _) (by linarith)
  have hprodN : alpha * W ≤ an * Wn :=
    mul_le_mul halphaN hWWn hW.le han.le
  have hprodZ : alpha * W ≤ az * Wz :=
    mul_le_mul halphaZ hWWz hW.le haz.le
  have hsigmaN : 1 - an * Wn ≤ sigma := by
    change 1 - alpha * W ≤ sigma at hsigma
    linarith
  have hsigmaZ : 1 - az * Wz ≤ sigma := by
    change 1 - alpha * W ≤ sigma at hsigma
    linarith
  have hsigmaHalf : (1 / 2 : ℝ) ≤ sigma := by
    have hWhalf : W ≤ 1 / 2 := min_le_left _ _
    have hprod := mul_le_mul halphaHalf hWhalf hW.le (by norm_num : (0 : ℝ) ≤ 1 / 2)
    change 1 - alpha * W ≤ sigma at hsigma
    nlinarith
  have hsre : 0 < s.re := by simp [s]; linarith
  have hquotN : 3 / (an * Wn) ≤ 3 / (alpha * W) :=
    div_le_div_of_nonneg_left (by norm_num) (mul_pos halpha hW) hprodN
  have hquotZ : 3 / (az * Wz) ≤ 3 / (alpha * W) :=
    div_le_div_of_nonneg_left (by norm_num) (mul_pos halpha hW) hprodZ
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q from NeZero.pos q)
  have hpower : (T + 8) ^ eta ≤ ((q : ℝ) * (T + 8)) ^ eta :=
    Real.rpow_le_rpow (by linarith) (by nlinarith) heta.le
  have hzeta := hz T hT t sigma ht hsigmaZ hupper
  have hdiff : DifferentiableAt ℂ (analyticReciprocalL chi) s :=
    differentiableAt_analyticReciprocalL chi hsre (fun _ => hzeta.1)
      (fun hchi => (hn q chi hchi T hT t sigma ht hsigmaN hupper).1)
  refine ⟨hdiff, ?_⟩
  change ‖analyticReciprocalL chi s‖ ≤
    (q : ℝ) ^ 2 * (3 / (alpha * W)) * ((q : ℝ) * (T + 8)) ^ eta
  classical
  by_cases hchi : chi = 1
  · have hreg : ‖regularizedReciprocalZeta s‖ ≤
        (3 / (alpha * W)) * ((q : ℝ) * (T + 8)) ^ eta := by
      apply hzeta.2.trans
      exact mul_le_mul hquotZ hpower (Real.rpow_nonneg (by linarith) _) (by positivity)
    rw [analyticReciprocalL, ite_eq_left hchi, div_eq_mul_inv, norm_mul]
    calc
      _ ≤ ((3 / (alpha * W)) * ((q : ℝ) * (T + 8)) ^ eta) * (q : ℝ) ^ 2 :=
        mul_le_mul hreg (norm_inv_inducingEulerProduct_le_sq chi (by simpa [s] using hsigmaHalf))
          (norm_nonneg _) (by positivity)
      _ = _ := by ring
  · rw [analyticReciprocalL, ite_eq_right hchi]
    apply (hn q chi hchi T hT t sigma ht hsigmaN hupper).2.trans
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hquotN (sq_nonneg _))
      (Real.rpow_nonneg (by positivity) _)

theorem dirichletPerronNearMass_of_bounded_le (a : ℕ → ℂ)
    (ha : ∀ n, ‖a n‖ ≤ 1) {x : ℕ} {U : ℝ} (hU : 0 < U) :
    dirichletPerronNearMass a x U ≤
      4 * (x : ℝ) * (1 + Real.log x) / U := by
  let reciprocalDistance : ℕ → ℝ := fun n =>
    if 0 < n ∧ (n : ℝ) < 2 * x ∧ n ≠ x then |(x : ℝ) - n|⁻¹ else 0
  let K : ℝ := 2 * (x : ℝ) / U
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hpoint (n : ℕ) : ‖a n‖ * dirichletPerronNearError x U n ≤
      K * reciprocalDistance n := by
    rw [dirichletPerronNearError]
    split_ifs with hn
    · have habs : 0 < |(x : ℝ) - n| := by
        apply abs_pos.mpr
        exact sub_ne_zero.mpr (by exact_mod_cast hn.2.2.2.symm)
      have hnearNonneg : 0 ≤ min 1 (2 * (x : ℝ) / (U * |(x : ℝ) - n|)) :=
        le_min (by norm_num) (by positivity)
      have hr : reciprocalDistance n = |(x : ℝ) - n|⁻¹ :=
        ite_eq_left ⟨hn.1, hn.2.2.1, hn.2.2.2⟩
      rw [hr]
      calc
        _ ≤ 1 * min 1 (2 * (x : ℝ) / (U * |(x : ℝ) - n|)) :=
          mul_le_mul_of_nonneg_right (ha n) hnearNonneg
        _ ≤ 2 * (x : ℝ) / (U * |(x : ℝ) - n|) := by
          rw [one_mul]
          exact min_le_right _ _
        _ = _ := by dsimp [K]; ring
    · simp only [mul_zero]
      exact mul_nonneg hK (by
        dsimp [reciprocalDistance]
        split_ifs <;> positivity)
  change (∑' n : ℕ, ‖a n‖ * dirichletPerronNearError x U n) ≤ _
  calc
    _ ≤ ∑' n : ℕ, K * reciprocalDistance n :=
      (summable_perron_nearMass a x U).tsum_le_tsum hpoint
        ((summable_inv_abs_sub_ne x).mul_left K)
    _ = K * ∑' n : ℕ, reciprocalDistance n := tsum_mul_left
    _ ≤ K * (2 * (harmonic x : ℝ)) :=
      mul_le_mul_of_nonneg_left (tsum_inv_abs_sub_ne_le x) hK
    _ ≤ K * (2 * (1 + Real.log x)) :=
      mul_le_mul_of_nonneg_left (by linarith [harmonic_le_one_add_log x]) hK
    _ = _ := by dsimp [K]; ring

theorem dirichletPerronCoefficientMass_of_bounded_le (a : ℕ → ℂ)
    (ha : ∀ n, ‖a n‖ ≤ 1) {sigma : ℝ} (hsigma : 1 < sigma)
    (hupper : sigma ≤ 2) :
    dirichletPerronCoefficientMass a sigma ≤ 3 / (sigma - 1) :=
  (tsum_norm_term_of_bounded_le_zeta a ha (by simpa using hsigma)).trans
    (norm_riemannZeta_real_le_three_div_sub hsigma hupper)

theorem norm_sum_Icc_sub_perronIntegral_le_of_bounded (a : ℕ → ℂ)
    (ha : ∀ n, ‖a n‖ ≤ 1) {x : ℕ} {sigma U : ℝ}
    (hx : 0 < x) (hsigma : 1 < sigma) (hupper : sigma ≤ 2) (hU : 0 < U) :
    ‖(∑ n ∈ Finset.Icc 1 x, a n) - dirichletPerronIntegral a x sigma U‖ ≤
      1 / 2 + 4 * (x : ℝ) * (1 + Real.log x) / U +
        96 * (x : ℝ) ^ sigma / (U * (sigma - 1)) := by
  have hsum : LSeriesSummable a (sigma : ℂ) :=
    LSeriesSummable_of_bounded_of_one_lt_re (fun n _ => ha n) (by simpa using hsigma)
  have hperron := norm_dirichletPerronStarredSum_sub_integral_le hsum hx
    (zero_lt_one.trans hsigma) hupper hU
  have hprefix : (∑ n ∈ Finset.Icc 1 x, a n) =
      dirichletPerronStarredSum a x + (1 / 2 : ℂ) * a x := by
    rw [dirichletPerronStarredSum, ← Finset.Ico_add_one_right_eq_Icc,
      Finset.sum_Ico_succ_top (Nat.one_le_iff_ne_zero.mpr hx.ne')]
    ring
  have hendpoint : ‖(1 / 2 : ℂ) * a x‖ ≤ (1 / 2 : ℝ) := by
    rw [norm_mul]
    norm_num
    linarith [ha x]
  rw [hprefix]
  calc
    _ ≤ ‖dirichletPerronStarredSum a x - dirichletPerronIntegral a x sigma U‖ +
        ‖(1 / 2 : ℂ) * a x‖ := by
      rw [show dirichletPerronStarredSum a x + (1 / 2 : ℂ) * a x -
          dirichletPerronIntegral a x sigma U =
          (dirichletPerronStarredSum a x - dirichletPerronIntegral a x sigma U) +
            (1 / 2 : ℂ) * a x by ring]
      exact norm_add_le _ _
    _ ≤ (dirichletPerronNearMass a x U +
        (32 * (x : ℝ) ^ sigma / U) * dirichletPerronCoefficientMass a sigma) + 1 / 2 :=
      (add_le_add) hperron hendpoint
    _ ≤ (4 * (x : ℝ) * (1 + Real.log x) / U +
        (32 * (x : ℝ) ^ sigma / U) * (3 / (sigma - 1))) + 1 / 2 := by
      have hnear := dirichletPerronNearMass_of_bounded_le a ha (x := x) hU
      have hmass := mul_le_mul_of_nonneg_left
        (dirichletPerronCoefficientMass_of_bounded_le a ha hsigma hupper)
        (by positivity : 0 ≤ 32 * (x : ℝ) ^ sigma / U)
      linarith
    _ = _ := by simp only [div_eq_mul_inv, mul_inv_rev]; ring

noncomputable def perronIntegrand (F : ℂ → ℂ) (x : ℝ) (s : ℂ) : ℂ := F s * (x : ℂ) ^ s / s

noncomputable def analyticPerronIntegral (F : ℂ → ℂ) (x sigma U : ℝ) : ℂ :=
  (((2 * Real.pi : ℝ) : ℂ)⁻¹) *
    ∫ t in -U..U, perronIntegrand F x ((sigma : ℂ) + t * I)

theorem moebius_perronIntegral_eq_analytic {q : ℕ} [NeZero q]
    (chi : DirichletCharacter ℂ q) (x : ℕ) {sigma : ℝ} (hsigma : 1 < sigma) (U : ℝ) :
    dirichletPerronIntegral
        (fun n => chi n * (ArithmeticFunction.moebius n : ℂ)) x sigma U =
      analyticPerronIntegral (analyticReciprocalL chi) x sigma U := by
  unfold dirichletPerronIntegral analyticPerronIntegral perronIntegrand
  apply congrArg (fun w : ℂ => (((2 * Real.pi : ℝ) : ℂ)⁻¹) * w)
  apply intervalIntegral.integral_congr
  intro t ht
  dsimp only
  rw [analyticReciprocalL_eq_moebiusSeries chi (by simpa using hsigma)]

theorem norm_moebiusCharacterSum_sub_analyticPerronIntegral_le
    {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q)
    {x : ℕ} {sigma U : ℝ} (hx : 0 < x) (hsigma : 1 < sigma)
    (hupper : sigma ≤ 2) (hU : 0 < U) :
    ‖(∑ n ∈ Finset.Icc 1 x, chi n * (ArithmeticFunction.moebius n : ℂ)) -
      analyticPerronIntegral (analyticReciprocalL chi) x sigma U‖ ≤
      1 / 2 + 4 * (x : ℝ) * (1 + Real.log x) / U +
        96 * (x : ℝ) ^ sigma / (U * (sigma - 1)) := by
  rw [← moebius_perronIntegral_eq_analytic chi x hsigma U]
  exact norm_sum_Icc_sub_perronIntegral_le_of_bounded _
    (norm_character_mul_moebius_le_one chi) hx hsigma hupper hU

theorem norm_perronIntegrand_le {F : ℂ → ℂ} {x K r delta : ℝ} {s : ℂ}
    (hx : 1 ≤ x) (hK : 0 ≤ K) (hF : ‖F s‖ ≤ K) (hr : s.re ≤ r)
    (hdelta : 0 < delta) (hden : delta ≤ ‖s‖) :
    ‖perronIntegrand F x s‖ ≤ K * x ^ r / delta := by
  have hxpos : 0 < x := zero_lt_one.trans_le hx
  have hpower : x ^ s.re ≤ x ^ r := Real.rpow_le_rpow_of_exponent_le hx hr
  rw [perronIntegrand, norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hxpos]
  calc
    _ ≤ K * x ^ r / ‖s‖ :=
      div_le_div_of_nonneg_right
        (mul_le_mul hF hpower (Real.rpow_nonneg hxpos.le _) hK) (norm_nonneg _)
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hdelta hden

theorem norm_analyticPerronIntegral_le_of_rectangle
    {F : ℂ → ℂ} {x beta sigma T K : ℝ}
    (hx : 1 ≤ x) (hbeta : 0 < beta) (hbetasigma : beta ≤ sigma)
    (hT : 0 < T) (hK : 0 ≤ K)
    (hdiff : ∀ s : ℂ, beta ≤ s.re → s.re ≤ sigma → |s.im| ≤ T →
      DifferentiableAt ℂ F s)
    (hbound : ∀ s : ℂ, beta ≤ s.re → s.re ≤ sigma → |s.im| ≤ T → ‖F s‖ ≤ K) :
    ‖analyticPerronIntegral F x sigma T‖ ≤
      2 * T * K * x ^ beta / beta +
        2 * (sigma - beta) * K * x ^ sigma / T := by
  let G : ℂ → ℂ := perronIntegrand F x
  let z : ℂ := (beta : ℂ) - T * I
  let w : ℂ := (sigma : ℂ) + T * I
  let lowerInt : ℂ := ∫ r in beta..sigma, G ((r : ℂ) - T * I)
  let upperInt : ℂ := ∫ r in beta..sigma, G ((r : ℂ) + T * I)
  let rightInt : ℂ := ∫ t in -T..T, G ((sigma : ℂ) + t * I)
  let leftInt : ℂ := ∫ t in -T..T, G ((beta : ℂ) + t * I)
  have hTorder : -T ≤ T := by linarith
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans_le hx).ne'
  have hrect (s : ℂ) (hs : s ∈ [[z.re, w.re]] ×ℂ [[z.im, w.im]]) :
      beta ≤ s.re ∧ s.re ≤ sigma ∧ |s.im| ≤ T := by
    have hs' : s.re ∈ Icc beta sigma ∧ s.im ∈ Icc (-T) T := by
      simpa [z, w, Complex.mem_reProdIm, uIcc_of_le hbetasigma,
        uIcc_of_le hTorder] using hs
    exact ⟨hs'.1.1, hs'.1.2, abs_le.mpr hs'.2⟩
  have hGdiff : DifferentiableOn ℂ G ([[z.re, w.re]] ×ℂ [[z.im, w.im]]) := by
    intro s hs
    obtain ⟨hslo, hshi, hsim⟩ := hrect s hs
    have hsne : s ≠ 0 := by
      intro h
      subst s
      simp only [Complex.zero_re] at hslo
      linarith
    exact (((hdiff s hslo hshi hsim).mul
      (differentiableAt_id.const_cpow (.inl hxC))).div
        differentiableAt_id hsne).differentiableWithinAt
  have hboundary : lowerInt - upperInt + I * rightInt - I * leftInt = 0 := by
    have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn G z w hGdiff
    simpa [lowerInt, upperInt, rightInt, leftInt, z, w, smul_eq_mul, sub_eq_add_neg] using h
  have hsolve : I * rightInt = I * leftInt + upperInt - lowerInt := by
    linear_combination hboundary
  have hleft : ‖leftInt‖ ≤ (K * x ^ beta / beta) * (2 * T) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := -T) (b := T) (C := K * x ^ beta / beta)
      (f := fun t : ℝ => G ((beta : ℂ) + t * I)) (by
        intro t ht
        have ht' : t ∈ Ioc (-T) T := by simpa only [uIoc_of_le hTorder] using ht
        have habs : |t| ≤ T := abs_le.mpr ⟨ht'.1.le, ht'.2⟩
        apply norm_perronIntegrand_le hx hK
          (hbound _ (by simp) (by simpa using hbetasigma) (by simpa using habs))
          (by simp) hbeta
        simpa using Complex.re_le_norm ((beta : ℂ) + t * I))
    have hlen : |T - -T| = 2 * T := by rw [abs_of_nonneg (by linarith)]; ring
    simpa only [hlen] using h
  have hhorizontal (v : ℝ) (hv : |v| = T) :
      ‖∫ r in beta..sigma, G ((r : ℂ) + v * I)‖ ≤
        (K * x ^ sigma / T) * (sigma - beta) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := beta) (b := sigma) (C := K * x ^ sigma / T)
      (f := fun r : ℝ => G ((r : ℂ) + v * I)) (by
        intro r hr
        have hr' : r ∈ Ioc beta sigma := by simpa only [uIoc_of_le hbetasigma] using hr
        apply norm_perronIntegrand_le hx hK
          (hbound _ (by simpa using hr'.1.le) (by simpa using hr'.2) (by simpa using hv.le))
          (by simpa using hr'.2) hT
        simpa only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add, hv] using
          Complex.abs_im_le_norm ((r : ℂ) + v * I))
    simpa only [abs_of_nonneg (sub_nonneg.mpr hbetasigma)] using h
  have hlower : ‖lowerInt‖ ≤ (K * x ^ sigma / T) * (sigma - beta) := by
    simpa [lowerInt, sub_eq_add_neg] using hhorizontal (-T) (by simp [abs_of_pos hT])
  have hupper : ‖upperInt‖ ≤ (K * x ^ sigma / T) * (sigma - beta) :=
    hhorizontal T (abs_of_pos hT)
  have hraw : ‖rightInt‖ ≤ (K * x ^ beta / beta) * (2 * T) +
      2 * ((K * x ^ sigma / T) * (sigma - beta)) := by
    calc
      _ = ‖I * rightInt‖ := by simp
      _ = ‖I * leftInt + upperInt - lowerInt‖ := by rw [hsolve]
      _ ≤ ‖I * leftInt + upperInt‖ + ‖lowerInt‖ := norm_sub_le _ _
      _ ≤ (‖leftInt‖ + ‖upperInt‖) + ‖lowerInt‖ := by
        have h := norm_add_le (I * leftInt) upperInt
        simp only [norm_mul, Complex.norm_I, one_mul] at h
        linarith
      _ ≤ _ := by linarith [hleft, hupper, hlower]
  have hconst : ‖(((2 * Real.pi : ℝ) : ℂ)⁻¹)‖ ≤ 1 := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (mul_pos (by norm_num) Real.pi_pos)]
    exact (inv_le_one₀ (mul_pos (by norm_num) Real.pi_pos)).mpr
      (by nlinarith [Real.pi_gt_three])
  change ‖(((2 * Real.pi : ℝ) : ℂ)⁻¹) * rightInt‖ ≤ _
  rw [norm_mul]
  calc
    _ ≤ 1 * ‖rightInt‖ := mul_le_mul_of_nonneg_right hconst (norm_nonneg _)
    _ ≤ (K * x ^ beta / beta) * (2 * T) +
        2 * ((K * x ^ sigma / T) * (sigma - beta)) := by simpa using hraw
    _ = _ := by ring

theorem exists_moebiusCharacterSum_rectangle_bound {epsilon eta : ℝ}
    (hepsilon : 0 < epsilon) (heta : 0 < eta) :
    ∃ M : ℕ, 2 ≤ M ∧ ∃ c : ℝ, 0 < c ∧
      ∃ alpha : ℝ, 0 < alpha ∧ alpha ≤ 1 / 2 ∧
        ∀ (q : ℕ) [NeZero q] (chi : DirichletCharacter ℂ q),
          ∀ x : ℕ, 0 < x → ∀ sigma T : ℝ, 1 < sigma → sigma ≤ 2 → 0 < T →
            let delta := alpha * zeroFreeWidth M c epsilon q (T + 6)
            let K := (q : ℝ) ^ 2 * (3 / delta) * ((q : ℝ) * (T + 8)) ^ eta
            ‖(∑ n ∈ Finset.Icc 1 x, chi n * (ArithmeticFunction.moebius n : ℂ))‖ ≤
              1 / 2 + 4 * (x : ℝ) * (1 + Real.log x) / T +
                96 * (x : ℝ) ^ sigma / (T * (sigma - 1)) +
                2 * T * K * (x : ℝ) ^ (1 - delta) / (1 - delta) +
                2 * (sigma - (1 - delta)) * K * (x : ℝ) ^ sigma / T := by
  obtain ⟨M, hM, c, hc, alpha, halpha, halphaHalf, hreciprocal⟩ :=
    exists_analyticReciprocalL_nearOne_bound hepsilon heta
  refine ⟨M, hM, c, hc, alpha, halpha, halphaHalf, ?_⟩
  intro q _ chi x hx sigma T hsigma hupper hT
  let W : ℝ := zeroFreeWidth M c epsilon q (T + 6)
  let delta : ℝ := alpha * W
  let beta : ℝ := 1 - delta
  let K : ℝ := (q : ℝ) ^ 2 * (3 / delta) * ((q : ℝ) * (T + 8)) ^ eta
  have hW : 0 < W := zeroFreeWidth_pos hM hc (by linarith)
  have hWhalf : W ≤ 1 / 2 := min_le_left _ _
  have hdelta : 0 < delta := mul_pos halpha hW
  have hdeltaQuarter : delta ≤ 1 / 4 := by
    have h := mul_le_mul halphaHalf hWhalf hW.le (by norm_num : (0 : ℝ) ≤ 1 / 2)
    dsimp [delta]
    nlinarith
  have hbeta : 0 < beta := by dsimp [beta]; linarith
  have hbetasigma : beta ≤ sigma := by dsimp [beta]; linarith
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hxone : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hrectangle (s : ℂ) (hslo : beta ≤ s.re) (hshi : s.re ≤ sigma)
      (hsim : |s.im| ≤ T) :
      DifferentiableAt ℂ (analyticReciprocalL chi) s ∧
        ‖analyticReciprocalL chi s‖ ≤ K := by
    have h := hreciprocal q chi T hT.le s.im s.re hsim hslo (hshi.trans hupper)
    simpa only [Complex.re_add_im] using h
  have hcontour := norm_analyticPerronIntegral_le_of_rectangle hxone hbeta hbetasigma hT hK
    (fun s hslo hshi hsim => (hrectangle s hslo hshi hsim).1)
    (fun s hslo hshi hsim => (hrectangle s hslo hshi hsim).2)
  have hperron := norm_moebiusCharacterSum_sub_analyticPerronIntegral_le
    chi hx hsigma hupper hT
  change ‖(∑ n ∈ Finset.Icc 1 x, chi n * (ArithmeticFunction.moebius n : ℂ))‖ ≤
    1 / 2 + 4 * (x : ℝ) * (1 + Real.log x) / T +
      96 * (x : ℝ) ^ sigma / (T * (sigma - 1)) +
      2 * T * K * (x : ℝ) ^ beta / beta +
      2 * (sigma - beta) * K * (x : ℝ) ^ sigma / T
  calc
    _ ≤ ‖(∑ n ∈ Finset.Icc 1 x, chi n * (ArithmeticFunction.moebius n : ℂ)) -
        analyticPerronIntegral (analyticReciprocalL chi) x sigma T‖ +
        ‖analyticPerronIntegral (analyticReciprocalL chi) x sigma T‖ :=
      norm_le_norm_sub_add _ _
    _ ≤ (1 / 2 + 4 * (x : ℝ) * (1 + Real.log x) / T +
        96 * (x : ℝ) ^ sigma / (T * (sigma - 1))) +
        (2 * T * K * (x : ℝ) ^ beta / beta +
          2 * (sigma - beta) * K * (x : ℝ) ^ sigma / T) :=
      (add_le_add) hperron hcontour
    _ = _ := by ring

noncomputable def rectangleError (x sigma T delta K : ℝ) : ℝ :=
  1 / 2 + 4 * x * (1 + Real.log x) / T +
    96 * x ^ sigma / (T * (sigma - 1)) +
    2 * T * K * x ^ (1 - delta) / (1 - delta) +
    2 * (sigma - (1 - delta)) * K * x ^ sigma / T

theorem contourWidth_envelope_bounds
    {E M q : ℕ} [NeZero q] (hE : 0 < E) (hM : 2 ≤ M)
    {c alpha k a u : ℝ} (hc : 0 < c) (halpha : 0 < alpha)
    (hk : 0 < k) (hkone : k ≤ 1) (hkc : k ≤ c) (ha : 0 < a)
    (hsmall : 4 * (M : ℝ) ^ 2 * a * k ≤ 1)
    (hu : 2 ≤ u) (hheight : 8 ≤ Real.exp (a * u))
    (hqpower : (q : ℝ) ≤ u ^ (2 * E)) (hqheight : (q : ℝ) ≤ Real.exp (a * u))
    (habsorb : (3 / (alpha * k)) * u ^ (4 * E + 1) ≤ Real.exp (a * u / 4)) :
    let T := Real.exp (a * u)
    let W := zeroFreeWidth M c (1 / (2 * (E : ℝ))) q (T + 6)
    k / u ≤ W ∧
      (q : ℝ) ^ 2 * (3 / (alpha * W)) *
        ((q : ℝ) * (T + 8)) ^ (1 / 16 : ℝ) ≤ Real.exp (a * u / 2) := by
  let T : ℝ := Real.exp (a * u)
  let epsilon : ℝ := 1 / (2 * (E : ℝ))
  let W : ℝ := zeroFreeWidth M c epsilon q (T + 6)
  have hEpos : (0 : ℝ) < E := by exact_mod_cast hE
  have hepsilon : 0 < epsilon := by dsimp [epsilon]; positivity
  have hupos : 0 < u := by linarith
  have hT : 8 ≤ T := hheight
  have hTpos : 0 < T := Real.exp_pos _
  have hqpos : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hqone : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hbasepos : 0 < (q : ℝ) * (T + 8) := by positivity
  have hbaseone : 1 < (q : ℝ) * (T + 8) := by nlinarith
  have hbasePow : (q : ℝ) * (T + 8) ≤ T ^ 4 := by
    calc
      _ ≤ T * (T + 8) := mul_le_mul_of_nonneg_right hqheight (by linarith)
      _ ≤ T * (2 * T) := mul_le_mul_of_nonneg_left (by linarith) hTpos.le
      _ = 2 * T ^ 2 := by ring
      _ ≤ T ^ 2 * T ^ 2 :=
        mul_le_mul_of_nonneg_right (by nlinarith : (2 : ℝ) ≤ T ^ 2) (sq_nonneg T)
      _ = _ := by ring
  have hlogpos : 0 < Real.log ((q : ℝ) * (T + 8)) := Real.log_pos hbaseone
  have hlog : Real.log ((q : ℝ) * (T + 8)) ≤ 4 * a * u := by
    have h := Real.log_le_log hbasepos hbasePow
    have hlogT : Real.log T = a * u := by simp [T]
    rw [Real.log_pow, hlogT] at h
    norm_num at h
    nlinarith
  have hqepsilon : (q : ℝ) ^ epsilon ≤ u := by
    calc
      _ ≤ (u ^ (2 * E)) ^ epsilon :=
        Real.rpow_le_rpow hqpos.le hqpower hepsilon.le
      _ = u := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hupos.le]
        have hexponent : ((2 * E : ℕ) : ℝ) * epsilon = 1 := by
          dsimp [epsilon]
          push_cast
          field_simp
        rw [hexponent, Real.rpow_one]
  have hW : 0 < W := zeroFreeWidth_pos hM hc (by linarith)
  have hWlower : k / u ≤ W := by
    apply le_min
    · exact (div_le_iff₀ hupos).mpr (by nlinarith)
    · apply le_min
      · have hMpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
        have hden : 0 < (M : ℝ) ^ 2 * Real.log ((q : ℝ) * (T + 8)) :=
          mul_pos (sq_pos_of_pos hMpos) hlogpos
        change k / u ≤ 1 / ((M : ℝ) ^ 2 * Real.log ((q : ℝ) * ((T + 6) + 2)))
        rw [show (T + 6) + 2 = T + 8 by ring]
        apply (le_div_iff₀ hden).mpr
        calc
          _ ≤ (k / u) * ((M : ℝ) ^ 2 * (4 * a * u)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hlog (sq_nonneg _)) (by positivity)
          _ = 4 * (M : ℝ) ^ 2 * a * k := by field_simp [hupos.ne']
          _ ≤ 1 := hsmall
      · change k / u ≤ c * (q : ℝ) ^ (-epsilon)
        calc
          _ ≤ c / u := div_le_div_of_nonneg_right hkc hupos.le
          _ ≤ c / (q : ℝ) ^ epsilon :=
            div_le_div_of_nonneg_left hc.le (Real.rpow_pos_of_pos hqpos _) hqepsilon
          _ = _ := by rw [Real.rpow_neg hqpos.le]; rfl
  have hqSquare : (q : ℝ) ^ 2 ≤ u ^ (4 * E) := by
    have h := pow_le_pow_left₀ hqpos.le hqpower 2
    simpa only [← pow_mul, show 2 * E * 2 = 4 * E by omega] using h
  have hquot : 3 / (alpha * W) ≤ (3 / (alpha * k)) * u := by
    calc
      _ ≤ 3 / (alpha * (k / u)) :=
        div_le_div_of_nonneg_left (by norm_num) (mul_pos halpha (div_pos hk hupos))
          (mul_le_mul_of_nonneg_left hWlower halpha.le)
      _ = _ := by field_simp [halpha.ne', hk.ne', hupos.ne']
  have hcoeff : (q : ℝ) ^ 2 * (3 / (alpha * W)) ≤
      (3 / (alpha * k)) * u ^ (4 * E + 1) := by
    calc
      _ ≤ u ^ (4 * E) * ((3 / (alpha * k)) * u) :=
        mul_le_mul hqSquare hquot (by positivity) (by positivity)
      _ = _ := by rw [pow_succ]; ring
  have hbaseRpow : ((q : ℝ) * (T + 8)) ^ (1 / 16 : ℝ) ≤ Real.exp (a * u / 4) := by
    rw [Real.rpow_def_of_pos hbasepos]
    apply Real.exp_le_exp.mpr
    nlinarith
  refine ⟨hWlower, ?_⟩
  change (q : ℝ) ^ 2 * (3 / (alpha * W)) *
    ((q : ℝ) * (T + 8)) ^ (1 / 16 : ℝ) ≤ _
  calc
    _ ≤ ((3 / (alpha * k)) * u ^ (4 * E + 1)) * Real.exp (a * u / 4) :=
      mul_le_mul hcoeff hbaseRpow (Real.rpow_nonneg hbasepos.le _) (by positivity)
    _ ≤ Real.exp (a * u / 4) * Real.exp (a * u / 4) :=
      mul_le_mul_of_nonneg_right habsorb (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem rectangleError_at_exp_height_le
    {x u a delta K : ℝ} (hx : 0 < x) (hu : 2 ≤ u)
    (hlog : Real.log x = u ^ 2) (_ha : 0 < a) (haone : a ≤ 1)
    (hdelta : 0 < delta) (hdeltaQuarter : delta ≤ 1 / 4)
    (hK : 0 ≤ K) (hKbound : K ≤ Real.exp (a * u / 2))
    (hvertical : 2 * a * u ≤ delta * Real.log x)
    (habsorb : (8 + 96 * Real.exp 1) * u ^ 2 ≤ Real.exp (a * u / 2)) :
    rectangleError x (1 + 1 / Real.log x) (Real.exp (a * u)) delta K ≤
      (6 + 4 * Real.exp 1) * x * Real.exp (-a * u / 2) := by
  let sigma : ℝ := 1 + 1 / Real.log x
  let T : ℝ := Real.exp (a * u)
  let R : ℝ := x * Real.exp (-a * u / 2)
  have hupos : 0 < u := by linarith
  have hLpos : 0 < Real.log x := by rw [hlog]; positivity
  have hLone : 1 ≤ Real.log x := by rw [hlog]; nlinarith
  have hTpos : 0 < T := Real.exp_pos _
  have hbetaHalf : (1 / 2 : ℝ) ≤ 1 - delta := by linarith
  have hbeta : 0 < 1 - delta := by linarith
  have hsigmasub : sigma - 1 = 1 / Real.log x := by dsimp [sigma]; ring
  have hsigmapow : x ^ sigma = x * Real.exp 1 := by
    dsimp [sigma]
    rw [Real.rpow_add hx, Real.rpow_one, Real.rpow_def_of_pos hx]
    have hcancel : Real.log x * (1 / Real.log x) = 1 := by field_simp
    rw [hcancel]
  have hbetapow : x ^ (1 - delta) ≤ x * Real.exp (-2 * a * u) := by
    rw [Real.rpow_def_of_pos hx]
    calc
      _ = x * Real.exp (-delta * Real.log x) := by
        rw [show Real.log x * (1 - delta) = Real.log x + (-delta * Real.log x) by ring,
          Real.exp_add, Real.exp_log hx]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hx.le
  have hexpdiv : Real.exp (a * u / 2) / T = Real.exp (-a * u / 2) := by
    dsimp [T]
    rw [← Real.exp_sub]
    congr 1
    ring
  have hRone : 1 ≤ R := by
    have hR : R = Real.exp (Real.log x - a * u / 2) := by
      calc
        R = Real.exp (Real.log x) * Real.exp (-a * u / 2) := by
          rw [Real.exp_log hx]
        _ = Real.exp (Real.log x + (-a * u / 2)) := (Real.exp_add _ _).symm
        _ = _ := by congr 1; ring
    rw [hR, Real.one_le_exp_iff, hlog]
    nlinarith
  have hendpoint : (1 / 2 : ℝ) ≤ R := by linarith
  have hperronIdentity :
      4 * x * (1 + Real.log x) / T + 96 * x ^ sigma / (T * (sigma - 1)) =
        x * (4 * (1 + Real.log x) + 96 * Real.exp 1 * Real.log x) / T := by
    rw [hsigmapow, hsigmasub]
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
    ring
  have hpoly : 4 * (1 + Real.log x) + 96 * Real.exp 1 * Real.log x ≤
      (8 + 96 * Real.exp 1) * u ^ 2 := by
    rw [hlog]
    nlinarith
  have hperron : 4 * x * (1 + Real.log x) / T +
      96 * x ^ sigma / (T * (sigma - 1)) ≤ R := by
    rw [hperronIdentity]
    calc
      _ ≤ x * Real.exp (a * u / 2) / T :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hpoly.trans habsorb) hx.le) hTpos.le
      _ = R := by rw [mul_div_assoc, hexpdiv]
  have hleftDen : 2 * T * K * x ^ (1 - delta) / (1 - delta) ≤
      4 * T * K * x ^ (1 - delta) := by
    apply (div_le_iff₀ hbeta).mpr
    calc
      _ = 2 * (T * K * x ^ (1 - delta)) := by ring
      _ ≤ (4 * (1 - delta)) * (T * K * x ^ (1 - delta)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring
  have hleft : 2 * T * K * x ^ (1 - delta) / (1 - delta) ≤ 4 * R := by
    apply hleftDen.trans
    calc
      _ ≤ 4 * T * Real.exp (a * u / 2) * (x * Real.exp (-2 * a * u)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hKbound (by positivity)) hbetapow
          (Real.rpow_nonneg hx.le _) (by positivity)
      _ = 4 * R := by
        dsimp [T, R]
        calc
          _ = 4 * x * (Real.exp (a * u) * Real.exp (a * u / 2) *
              Real.exp (-2 * a * u)) := by ring
          _ = _ := by
            rw [← Real.exp_add, ← Real.exp_add,
              show a * u + a * u / 2 + -2 * a * u = -a * u / 2 by ring]
            ring
  have hwidth : 0 ≤ sigma - (1 - delta) ∧ sigma - (1 - delta) ≤ 2 := by
    have hrecip : 0 < 1 / Real.log x := one_div_pos.mpr hLpos
    have hrecipUpper : 1 / Real.log x ≤ 1 := by
      simpa using one_div_le_one_div_of_le zero_lt_one hLone
    dsimp [sigma]
    constructor <;> linarith
  have hright : 2 * (sigma - (1 - delta)) * K * x ^ sigma / T ≤
      (4 * Real.exp 1) * R := by
    calc
      _ ≤ 4 * K * x ^ sigma / T := by
        apply div_le_div_of_nonneg_right _ hTpos.le
        have h := mul_le_mul_of_nonneg_right hwidth.2
          (by positivity : 0 ≤ K * x ^ sigma)
        nlinarith
      _ ≤ 4 * Real.exp (a * u / 2) * (x * Real.exp 1) / T := by
        rw [hsigmapow]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hKbound (by norm_num)) (by positivity)) hTpos.le
      _ = (4 * Real.exp 1) * R := by
        calc
          _ = (4 * Real.exp 1) * x * (Real.exp (a * u / 2) / T) := by ring
          _ = _ := by rw [hexpdiv]; dsimp [R]; ring
  change rectangleError x sigma T delta K ≤ _
  calc
    _ = (1 / 2 + (4 * x * (1 + Real.log x) / T +
        96 * x ^ sigma / (T * (sigma - 1)))) +
        2 * T * K * x ^ (1 - delta) / (1 - delta) +
        2 * (sigma - (1 - delta)) * K * x ^ sigma / T := by
      unfold rectangleError
      ring
    _ ≤ (R + R) + 4 * R + (4 * Real.exp 1) * R := by
      linarith [hendpoint, hperron, hleft, hright]
    _ = _ := by dsimp [R]; ring

theorem eventually_mobiusContour_conditions (E : ℕ)
    {alpha k a : ℝ} (halpha : 0 < alpha) (hk : 0 < k) (ha : 0 < a) :
    ∀ᶠ x : ℕ in atTop,
      4 ≤ x ∧ 1 ≤ Real.log (x : ℝ) ∧
        2 ≤ Real.sqrt (Real.log (x : ℝ)) ∧
        8 ≤ Real.exp (a * Real.sqrt (Real.log (x : ℝ))) ∧
        Real.sqrt (Real.log (x : ℝ)) ^ (2 * E) ≤
          Real.exp (a * Real.sqrt (Real.log (x : ℝ))) ∧
        (3 / (alpha * k)) * Real.sqrt (Real.log (x : ℝ)) ^ (4 * E + 1) ≤
          Real.exp (a * Real.sqrt (Real.log (x : ℝ)) / 4) ∧
        (8 + 96 * Real.exp 1) * Real.sqrt (Real.log (x : ℝ)) ^ 2 ≤
          Real.exp (a * Real.sqrt (Real.log (x : ℝ)) / 2) := by
  let u : ℕ → ℝ := fun x => Real.sqrt (Real.log (x : ℝ))
  have hLTop : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have huTop : Tendsto u atTop atTop := Real.tendsto_sqrt_atTop.comp hLTop
  have hheight : ∀ᶠ x : ℕ in atTop, 8 ≤ Real.exp (a * u x) :=
    (Real.tendsto_exp_atTop.comp (Filter.Tendsto.const_mul_atTop ha huTop)).eventually
      (eventually_ge_atTop 8)
  have hmodulus : ∀ᶠ x : ℕ in atTop, u x ^ (2 * E) ≤ Real.exp (a * u x) := by
    have hdom := ((isLittleO_pow_exp_pos_mul_atTop (2 * E) ha).comp_tendsto huTop).eventuallyLE
    filter_upwards [hdom] with x h
    have hu0 : 0 ≤ u x := by dsimp [u]; positivity
    simpa only [Function.comp_apply, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg hu0 _), abs_of_pos (Real.exp_pos _)] using h
  have hcoefficient : ∀ᶠ x : ℕ in atTop,
      (3 / (alpha * k)) * u x ^ (4 * E + 1) ≤ Real.exp (a * u x / 4) := by
    have hdom := (((isLittleO_pow_exp_pos_mul_atTop (4 * E + 1)
      (by positivity : 0 < a / 4)).const_mul_left (3 / (alpha * k))).comp_tendsto
        huTop).eventuallyLE
    filter_upwards [hdom] with x h
    have hleft : 0 ≤ (3 / (alpha * k)) * u x ^ (4 * E + 1) := by
      dsimp [u]
      positivity
    simp only [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg hleft,
      abs_of_pos (Real.exp_pos _)] at h
    rw [show (a / 4) * u x = a * u x / 4 by ring] at h
    exact h
  have hperron : ∀ᶠ x : ℕ in atTop,
      (8 + 96 * Real.exp 1) * u x ^ 2 ≤ Real.exp (a * u x / 2) := by
    have hdom := (((isLittleO_pow_exp_pos_mul_atTop 2
      (by positivity : 0 < a / 2)).const_mul_left (8 + 96 * Real.exp 1)).comp_tendsto
        huTop).eventuallyLE
    filter_upwards [hdom] with x h
    have hleft : 0 ≤ (8 + 96 * Real.exp 1) * u x ^ 2 := by positivity
    simp only [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg hleft,
      abs_of_pos (Real.exp_pos _)] at h
    rw [show (a / 2) * u x = a * u x / 2 by ring] at h
    exact h
  filter_upwards [eventually_ge_atTop (4 : ℕ), hLTop.eventually (eventually_ge_atTop 1),
    huTop.eventually (eventually_ge_atTop 2), hheight, hmodulus, hcoefficient, hperron]
    with x hx hL hu hheight hmodulus hcoefficient hperron
  exact ⟨hx, hL, hu, hheight, hmodulus, hcoefficient, hperron⟩

end PrimeGap186

section
open Complex Set
open scoped ComplexOrder Interval

theorem PrimeGap186.unconditional_moebiusCharacterSiegelWalfisz :
    ∀ D : ℝ, 0 < D → ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∃ X₀ : ℕ, 4 ≤ X₀ ∧ ∀ x : ℕ, X₀ ≤ x →
        ∀ (q : ℕ) [NeZero q] (chi : DirichletCharacter ℂ q),
          (q : ℝ) ≤ Real.rpow (Real.log (x : ℝ)) D →
            ‖∑ n ∈ Finset.Icc 1 x, chi n * (ArithmeticFunction.moebius n : ℂ)‖ ≤
              C * (x : ℝ) * Real.exp (-c * Real.sqrt (Real.log (x : ℝ))) := by
  intro D hD
  obtain ⟨E, hDE⟩ := exists_nat_gt D
  have hE : 0 < E := by exact_mod_cast (hD.trans hDE)
  have hEpos : (0 : ℝ) < E := by exact_mod_cast hE
  let epsilon : ℝ := 1 / (2 * (E : ℝ))
  have hepsilon : 0 < epsilon := by dsimp [epsilon]; positivity
  obtain ⟨M, hM, c, hc, alpha, halpha, halphaHalf, hfinite⟩ :=
    PrimeGap186.exists_moebiusCharacterSum_rectangle_bound hepsilon (by norm_num : (0 : ℝ) < 1 / 16)
  let k : ℝ := min 1 c
  have hk : 0 < k := lt_min zero_lt_one hc
  have hkone : k ≤ 1 := min_le_left _ _
  have hkc : k ≤ c := min_le_right _ _
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hden : 0 < 4 * (M : ℝ) ^ 2 * k := by positivity
  let a : ℝ := min 1 (min (alpha * k / 4) (1 / (4 * (M : ℝ) ^ 2 * k)))
  have ha : 0 < a := lt_min zero_lt_one
    (lt_min (by positivity) (one_div_pos.mpr hden))
  have haone : a ≤ 1 := min_le_left _ _
  have haAlpha : a ≤ alpha * k / 4 :=
    (min_le_right _ _).trans (min_le_left _ _)
  have haDen : a ≤ 1 / (4 * (M : ℝ) ^ 2 * k) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hsmall : 4 * (M : ℝ) ^ 2 * a * k ≤ 1 := by
    have h := (le_div_iff₀ hden).mp haDen
    nlinarith
  have htwosmall : 2 * a ≤ alpha * k := by
    have hpos : 0 < alpha * k := mul_pos halpha hk
    nlinarith
  obtain ⟨X0, hX0⟩ := Filter.eventually_atTop.mp
    (PrimeGap186.eventually_mobiusContour_conditions E halpha hk ha)
  refine ⟨6 + 4 * Real.exp 1, a / 2, by positivity, by positivity,
    X0, (hX0 X0 le_rfl).1, ?_⟩
  intro x hxX q _ chi hqlog
  obtain ⟨hxFour, hLone, huTwo, hheight, hmodulus, hcoefficient, hperronAbsorb⟩ := hX0 x hxX
  let u : ℝ := Real.sqrt (Real.log (x : ℝ))
  let T : ℝ := Real.exp (a * u)
  let W : ℝ := PrimeGap186.zeroFreeWidth M c epsilon q (T + 6)
  let delta : ℝ := alpha * W
  let K : ℝ := (q : ℝ) ^ 2 * (3 / delta) * ((q : ℝ) * (T + 8)) ^ (1 / 16 : ℝ)
  let sigma : ℝ := 1 + 1 / Real.log (x : ℝ)
  have hx : 0 < x := by omega
  have hxReal : (0 : ℝ) < x := by exact_mod_cast hx
  have hupos : 0 < u := by change 2 ≤ u at huTwo; linarith
  have hLpos : 0 < Real.log (x : ℝ) := zero_lt_one.trans_le hLone
  have husq : u ^ 2 = Real.log (x : ℝ) := Real.sq_sqrt hLpos.le
  have hT : 0 < T := Real.exp_pos _
  have hqL : (q : ℝ) ≤ Real.log (x : ℝ) ^ E := by
    calc
      _ ≤ Real.log (x : ℝ) ^ D := hqlog
      _ ≤ Real.log (x : ℝ) ^ (E : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hLone hDE.le
      _ = _ := Real.rpow_natCast _ _
  have hqpower : (q : ℝ) ≤ u ^ (2 * E) := by
    calc
      _ ≤ Real.log (x : ℝ) ^ E := hqL
      _ = (u ^ 2) ^ E := by rw [husq]
      _ = _ := (pow_mul u 2 E).symm
  have hqheight : (q : ℝ) ≤ Real.exp (a * u) := hqpower.trans hmodulus
  have hwidthEnvelope := PrimeGap186.contourWidth_envelope_bounds
    hE hM hc halpha hk hkone hkc ha hsmall huTwo hheight hqpower hqheight hcoefficient
  change k / u ≤ W ∧ K ≤ Real.exp (a * u / 2) at hwidthEnvelope
  have hW : 0 < W := PrimeGap186.zeroFreeWidth_pos hM hc (by linarith)
  have hdelta : 0 < delta := mul_pos halpha hW
  have hdeltaQuarter : delta ≤ 1 / 4 := by
    have hWhalf : W ≤ 1 / 2 := min_le_left _ _
    have h := mul_le_mul halphaHalf hWhalf hW.le (by norm_num : (0 : ℝ) ≤ 1 / 2)
    dsimp [delta]
    nlinarith
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hvertical : 2 * a * u ≤ delta * Real.log (x : ℝ) := by
    have hscaled : alpha * (k / u) ≤ delta :=
      mul_le_mul_of_nonneg_left hwidthEnvelope.1 halpha.le
    have hscale : alpha * (k / u) * Real.log (x : ℝ) = alpha * k * u := by
      rw [← husq]
      field_simp [hupos.ne']
    have h := mul_le_mul_of_nonneg_right hscaled hLpos.le
    rw [hscale] at h
    exact (mul_le_mul_of_nonneg_right htwosmall hupos.le).trans h
  have hsigma : 1 < sigma := by
    dsimp [sigma]
    linarith [one_div_pos.mpr hLpos]
  have hupper : sigma ≤ 2 := by
    have hrecip : 1 / Real.log (x : ℝ) ≤ 1 := by
      simpa using one_div_le_one_div_of_le zero_lt_one hLone
    dsimp [sigma]
    linarith
  have hraw := hfinite q chi x hx sigma T hsigma hupper hT
  change ‖(∑ n ∈ Finset.Icc 1 x, chi n * (ArithmeticFunction.moebius n : ℂ))‖ ≤
    PrimeGap186.rectangleError (x : ℝ) sigma T delta K at hraw
  have hscalar := PrimeGap186.rectangleError_at_exp_height_le hxReal huTwo husq.symm ha haone
    hdelta hdeltaQuarter hK hwidthEnvelope.2 hvertical hperronAbsorb
  have hexponent : -a * u / 2 = -(a / 2) * u := by ring
  rw [hexponent] at hscalar
  exact hraw.trans hscalar

end

namespace PrimeGap186

section
open Filter Asymptotics

theorem log_window_bound (R e : ℝ) (hR : 0 ≤ R) (he : 0 < e) :
    ∃ D : ℝ, 0 < D ∧ ∀ x : ℝ, 1 ≤ x → (1 + Real.log x) ^ R ≤ D * x ^ e := by
  have hev := (isLittleO_log_rpow_rpow_atTop R he).isBigOWith.bound
  obtain ⟨b, hb⟩ := (Filter.eventually_atTop.1 hev)
  let b' := max (Real.exp 1) b
  let D := max ((2 : ℝ) ^ R) ((1 + Real.log b') ^ R) + 1
  have hdp : 0 < D := by
    dsimp [D]
    have := Real.rpow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) R
    linarith [le_max_left ((2 : ℝ) ^ R) ((1 + Real.log b') ^ R)]
  refine ⟨D, hdp, fun x hx => ?_⟩
  have hxp : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hax : 0 ≤ Real.log x := Real.log_nonneg hx
  have hxp_e : 1 ≤ x ^ e := Real.one_le_rpow hx he.le
  by_cases hc : x ≤ b'
  · have hu : (1 + Real.log x) ^ R ≤ (1 + Real.log b') ^ R :=
      Real.rpow_le_rpow (by linarith) (add_le_add le_rfl (Real.log_le_log hxp hc)) hR
    calc
      (1 + Real.log x) ^ R ≤ (1 + Real.log b') ^ R := hu
      _ ≤ D := by dsimp [D]; linarith only [le_max_right ((2 : ℝ) ^ R) ((1 + Real.log b') ^ R)]
      _ ≤ D * x ^ e := by nlinarith only [hxp_e, hdp]
  · have hlarge : b ≤ x := (le_max_right _ _).trans (le_of_lt (lt_of_not_ge hc))
    have he1 : 1 ≤ Real.log x := by
      have ht : Real.exp 1 ≤ x := (le_max_left (Real.exp 1) b).trans
        (le_of_lt (lt_of_not_ge hc))
      simpa using (Real.log_le_log (Real.exp_pos 1) ht)
    have hrpo : Real.log x ^ R ≤ x ^ e := by
      have heval := hb x hlarge
      simpa only [Real.norm_of_nonneg (Real.rpow_nonneg hax R),
        Real.norm_of_nonneg (Real.rpow_nonneg hxp.le e), one_mul] using heval
    have hsmall : (1 + Real.log x) ^ R ≤ (2 * Real.log x) ^ R :=
      Real.rpow_le_rpow (show 0 ≤ 1 + Real.log x by linarith) (by linarith only [he1]) hR
    calc
      (1 + Real.log x) ^ R ≤ (2 * Real.log x) ^ R := hsmall
      _ = (2 : ℝ) ^ R * (Real.log x) ^ R := Real.mul_rpow (by norm_num) (by linarith)
      _ ≤ (2 : ℝ) ^ R * x ^ e := mul_le_mul_of_nonneg_left hrpo (by positivity)
      _ ≤ D * x ^ e := mul_le_mul_of_nonneg_right
        (by dsimp [D]; linarith only [le_max_left ((2 : ℝ) ^ R) ((1 + Real.log b') ^ R)])
        (by positivity)

theorem prime_factor_logarithmic_loss
    (a C E F ε : ℝ) (ha : 1 ≤ a) (hC : 0 < C)
    (hE : 0 ≤ E) (hF : 0 ≤ F) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 2 ≤ x → ∀ m : ℕ,
      m ≠ 0 → (m : ℝ) ≤ x ^ C →
      a ^ m.primeFactors.card * (1 + Real.log (m : ℝ)) ^ E *
        (Real.log x) ^ F ≤ K * x ^ ε := by
  have hβ : 0 < ε / (2 * C) := div_pos hε (mul_pos (by norm_num) hC)
  obtain ⟨Kp, hKp, hp⟩ := exists_primeFactors_power_bound ha hβ
  obtain ⟨Kl, hKl, hl⟩ := log_window_bound (E + F) (ε / 2)
    (add_nonneg hE hF) (half_pos hε)
  let K := (1 + C) ^ E * Kp * Kl
  refine ⟨K, mul_pos (mul_pos (Real.rpow_pos_of_pos (by linarith) E) hKp) hKl, ?_⟩
  intro x hx m hm hmx
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hm0 : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hlogm : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg hm1
  have hmpow : (m : ℝ) ^ (ε / (2 * C)) ≤ x ^ (ε / 2) := by
    calc
      _ ≤ (x ^ C) ^ (ε / (2 * C)) :=
        Real.rpow_le_rpow (Nat.cast_nonneg m) hmx hβ.le
      _ = x ^ (ε / 2) := by
        rw [← Real.rpow_mul hx0.le]
        congr 1
        field_simp
  have hmlog : Real.log (m : ℝ) ≤ C * Real.log x := by
    calc
      _ ≤ Real.log (x ^ C) := Real.log_le_log hm0 hmx
      _ = _ := Real.log_rpow hx0 C
  have hbase : 1 + Real.log (m : ℝ) ≤ (1 + C) * (1 + Real.log x) := by
    nlinarith
  have hlogs :
      (1 + Real.log (m : ℝ)) ^ E * (Real.log x) ^ F ≤
        (1 + C) ^ E * (Kl * x ^ (ε / 2)) := by
    calc
      _ ≤ ((1 + C) * (1 + Real.log x)) ^ E * (1 + Real.log x) ^ F :=
        mul_le_mul
          (Real.rpow_le_rpow (by linarith) hbase hE)
          (Real.rpow_le_rpow hlogx (by linarith) hF)
          (Real.rpow_nonneg hlogx F) (by positivity)
      _ = (1 + C) ^ E * (1 + Real.log x) ^ (E + F) := by
        rw [Real.mul_rpow (by linarith : 0 ≤ 1 + C) (by linarith : 0 ≤ 1 + Real.log x),
          Real.rpow_add (by linarith : 0 < 1 + Real.log x)]
        ring
      _ ≤ (1 + C) ^ E * (Kl * x ^ (ε / 2)) :=
        mul_le_mul_of_nonneg_left (hl x hx1) (by positivity)
  calc
    _ = a ^ m.primeFactors.card *
        ((1 + Real.log (m : ℝ)) ^ E * (Real.log x) ^ F) := by ring
    _ ≤ (Kp * x ^ (ε / 2)) * ((1 + C) ^ E * (Kl * x ^ (ε / 2))) :=
      mul_le_mul ((hp m hm).trans (mul_le_mul_of_nonneg_left hmpow hKp.le))
        hlogs (by positivity) (by positivity)
    _ = K * (x ^ (ε / 2) * x ^ (ε / 2)) := by dsimp [K]; ring
    _ = K * x ^ ε := by
      rw [← Real.rpow_add hx0, show ε / 2 + ε / 2 = ε by ring]

theorem prescribed_subpower_absorption
    (L₀ : ℝ → ℝ) (hL₀ : ∀ᶠ x : ℝ in atTop, 0 < L₀ x)
    (hsub : (fun x : ℝ => Real.log (L₀ x)) =o[atTop] Real.log)
    (η : ℝ) (hη : 0 < η) :
    ∀ᶠ x : ℝ in atTop, L₀ x ≤ x ^ η := by
  filter_upwards [hL₀, hsub.bound hη, eventually_ge_atTop (2 : ℝ)] with x hL hb hx
  have hx0 : 0 < x := by linarith
  have hlog : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hle : Real.log (L₀ x) ≤ Real.log x * η := by
    calc
      _ ≤ ‖Real.log (L₀ x)‖ := le_abs_self _
      _ ≤ η * ‖Real.log x‖ := hb
      _ = _ := by rw [Real.norm_of_nonneg hlog]; ring
  rw [Real.rpow_def_of_pos hx0 η]
  exact (Real.log_le_iff_le_exp hL).mp hle

theorem small_prime_density_scale_absorption
    (δ₀ δ : ℝ) (hδ : δ₀ < δ) :
    ∀ᶠ x : ℝ in atTop,
      x ^ δ₀ * Real.exp ((Real.log x) ^ (2 / 3 : ℝ)) ≤ x ^ δ := by
  have ht : Tendsto (fun x : ℝ => (Real.log x) ^ (-(1 / 3 : ℝ)))
      atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp Real.tendsto_log_atTop
  filter_upwards [ht.eventually_lt_const (sub_pos.mpr hδ),
    eventually_ge_atTop (2 : ℝ)] with x hb hx
  have hx0 : 0 < x := by linarith
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  have hpower : (Real.log x) ^ (2 / 3 : ℝ) ≤ (δ - δ₀) * Real.log x := by
    calc
      _ = (Real.log x) ^ (-(1 / 3 : ℝ) + 1) := by congr 1; norm_num
      _ = (Real.log x) ^ (-(1 / 3 : ℝ)) * Real.log x := by
        rw [Real.rpow_add hlog, Real.rpow_one]
      _ ≤ (δ - δ₀) * Real.log x := mul_le_mul_of_nonneg_right hb.le hlog.le
  rw [Real.rpow_def_of_pos hx0 δ₀, Real.rpow_def_of_pos hx0 δ, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith

end

section
open Polynomial

theorem squarefree_card_divisors (q : ℕ) (hq : Squarefree q) :
    q.divisors.card = 2 ^ q.primeFactors.card := by
  have h := Nat.sum_divisors_filter_squarefree (f := fun _ : ℕ => (1 : ℕ)) hq.ne_zero
  rw [Nat.divisors_filter_squarefree_of_squarefree hq] at h
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_powerset,
    Nat.factors_eq, List.toFinset_coe, Nat.toFinset_factors, Nat.cast_id] using h

theorem ambient_reciprocal_loss (E C₀ ε : ℝ) (hE : 0 ≤ E) (hC₀ : 0 < C₀) (hε : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ q : ℕ, Squarefree q → ∀ N : ℝ, 1 ≤ N → N ≤ (q : ℝ) ^ C₀ →
      (Real.log (2 * (q : ℝ) * N)) ^ E *
        ((12 : ℝ) ^ q.primeFactors.card * (q.divisors.card : ℝ) * (1 + Real.log q)) ≤
          D * (q : ℝ) ^ ε := by
  obtain ⟨D₁, hD₁, hlog⟩ := log_window_bound (E + 1) (ε / 2) (by linarith) (by linarith)
  obtain ⟨D₂, hD₂, hp⟩ := exists_primeFactors_power_bound
    (a := 24) (ε := ε / 2) (by norm_num) (by linarith)
  let R := Real.log 2 + 1 + C₀
  have hRp : 0 < R := by
    dsimp [R]
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    linarith
  let D := R ^ E * (D₁ * D₂)
  have hDp : 0 < D := mul_pos (Real.rpow_pos_of_pos hRp E) (mul_pos hD₁ hD₂)
  refine ⟨D, hDp, fun q hq N hNone hNmax => ?_⟩
  have hqone : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hq.ne_zero
  have hqp : (0 : ℝ) < q := lt_of_lt_of_le zero_lt_one hqone
  let H := 1 + Real.log q
  have hHp : 0 < H := by dsimp only [H]; linarith [Real.log_nonneg hqone]
  have hNpos : 0 < N := lt_of_lt_of_le zero_lt_one hNone
  have hLupper : Real.log (2 * (q : ℝ) * N) ≤ R * H := by
    rw [Real.log_mul (by positivity : (2 * (q : ℝ)) ≠ 0) hNpos.ne',
      Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hqp.ne']
    have hnle : Real.log N ≤ C₀ * Real.log q := by
      rw [← Real.log_rpow hqp]
      exact Real.log_le_log hNpos hNmax
    have hnon : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg hqone
    dsimp [H, R]
    nlinarith only [hnle, hnon, (le_of_lt (Real.log_pos (by norm_num : (1 : ℝ) < 2))),
      mul_nonneg (le_of_lt (Real.log_pos (by norm_num : (1 : ℝ) < 2))) hnon,
      mul_nonneg hC₀.le hnon, hC₀]
  have hLlo : 0 ≤ Real.log (2 * (q : ℝ) * N) := Real.log_nonneg (by nlinarith [hqp, hNpos])
  have hLE : (Real.log (2 * (q : ℝ) * N)) ^ E ≤ R ^ E * H ^ E := by
    calc
      _ ≤ (R * H) ^ E := Real.rpow_le_rpow hLlo hLupper hE
      _ = R ^ E * H ^ E := Real.mul_rpow hRp.le hHp.le
  have hτ : (q.divisors.card : ℝ) = (2 : ℝ) ^ q.primeFactors.card := by
    rw [squarefree_card_divisors q hq]; norm_cast
  have hmain := hlog (q : ℝ) hqone
  have hpf := hp q hq.ne_zero
  rw [hτ]
  calc
    (Real.log (2 * (q : ℝ) * N)) ^ E *
        ((12 : ℝ) ^ q.primeFactors.card * (2 : ℝ) ^ q.primeFactors.card * H) ≤
        R ^ E * ((24 : ℝ) ^ q.primeFactors.card * H ^ (E + 1)) := by
      have heqr : (24 : ℝ) ^ q.primeFactors.card =
          (12 : ℝ) ^ q.primeFactors.card * (2 : ℝ) ^ q.primeFactors.card := by
        rw [show (24 : ℝ) = 12 * 2 by norm_num, mul_pow]
      rw [heqr, Real.rpow_add hHp E 1, Real.rpow_one]
      have := mul_le_mul_of_nonneg_right hLE
        (mul_nonneg (mul_nonneg (show 0 ≤ (12 : ℝ) ^ q.primeFactors.card by positivity)
          (show 0 ≤ (2 : ℝ) ^ q.primeFactors.card by positivity)) hHp.le)
      nlinarith only [this]
    _ ≤ R ^ E * (D₂ * (q : ℝ) ^ (ε / 2) * (D₁ * (q : ℝ) ^ (ε / 2))) := by
      gcongr
    _ = D * (q : ℝ) ^ ε := by
      have heq : (q : ℝ) ^ (ε / 2) * (q : ℝ) ^ (ε / 2) = (q : ℝ) ^ ε := by
        rw [← Real.rpow_add hqp]; congr 1; ring
      dsimp only [D]
      calc
        _ = R ^ E * (D₁ * D₂) * ((q : ℝ) ^ (ε / 2) * (q : ℝ) ^ (ε / 2)) := by ring
        _ = _ := by rw [heq]

theorem profile_bound_enlargement (a e E L A : ℝ) (ha : 0 ≤ a) (hee : e ≤ E)
    (hL : Real.log 2 ≤ L) (hA : a * max 1 ((Real.log 2) ^ (e - E)) ≤ A) :
    a * L ^ e ≤ A * L ^ E := by
  have h2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hLp : 0 < L := h2.trans_le hL
  have hminus : L ^ (e - E) ≤ (Real.log 2) ^ (e - E) := by
    exact Real.rpow_le_rpow_of_nonpos h2 hL (by linarith)
  calc
    a * L ^ e = (a * L ^ (e - E)) * L ^ E := by
      rw [mul_assoc, ← Real.rpow_add hLp, sub_add_cancel]
    _ ≤ A * L ^ E := by
      gcongr
      exact (mul_le_mul_of_nonneg_left (hminus.trans (le_max_right _ _)) ha).trans hA

end

noncomputable def progressionMass (f : ℕ →₀ ℂ) (q a : ℕ) : ℂ :=
  ∑ n ∈ f.support, if n % q = a % q then f n else 0

noncomputable def reducedMass (f : ℕ →₀ ℂ) (q : ℕ) : ℂ :=
  ∑ n ∈ f.support, if Nat.Coprime n q then f n else 0

noncomputable def fullDiscrepancy (f : ℕ →₀ ℂ) (q a : ℕ) : ℂ :=
  progressionMass f q a - reducedMass f q / (q.totient : ℂ)

def smallPrimePart (B n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (fun p => p ≤ B), p

section
open Set

theorem dickmanRenewalPrefix_le_shifted_dickman (M : ℕ) (hM : 0 < M) (j : ℕ) :
    ((dickmanRenewalPrefix M j).getD j 1 : ℝ) ≤
      dickmanRho (((j : ℝ) + 1) / ((M : ℝ) + 1)) := by
  obtain ⟨_, hinit, _, _, _, _, hanti, hrenewal⟩ := dickmanRho_analytic
  have hden : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  induction j using Nat.strong_induction_on with
  | ind j ih =>
      by_cases hj : j ≤ M
      · rw [renewalPrefix_initial M j hj]
        rw [hinit _ ⟨by positivity, ?_⟩]
        · norm_num
        · apply (div_le_one hden).2
          exact_mod_cast Nat.add_le_add_right hj 1
      · have hMj : M < j := by omega
        have hjr : (0 : ℝ) < j := by exact_mod_cast (lt_trans hM hMj)
        let f : ℝ → ℝ := fun t => dickmanRho (t / ((M : ℝ) + 1))
        have hf : AntitoneOn f (Ici 0) := by
          intro x hx y hy hxy
          exact hanti (div_nonneg hx hden.le) (div_nonneg hy hden.le)
            (div_le_div_of_nonneg_right hxy hden.le)
        have hint (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
            IntervalIntegrable f volume a b := by
          apply AntitoneOn.intervalIntegrable
          exact hf.mono (fun _ ht => (le_min ha hb).trans ht.1)
        have hsum :
            (∑ a ∈ Finset.Ico (j - M) j,
              ((dickmanRenewalPrefix M a).getD a 1 : ℝ)) ≤
            ∫ t in ((j - M : ℕ) : ℝ)..(j : ℝ), f t := by
          calc
            _ ≤ ∑ a ∈ Finset.Ico (j - M) j, f ((a : ℝ) + 1) := by
              apply Finset.sum_le_sum
              intro a ha
              exact ih a (Finset.mem_Ico.mp ha).2
            _ ≤ ∫ t in ((j - M : ℕ) : ℝ)..(j : ℝ), f t := by
              simpa only [Nat.cast_add, Nat.cast_one] using
                AntitoneOn.sum_le_integral_Ico (Nat.sub_le j M)
                  (hf.mono (Icc_subset_Ici_self.trans
                    (Ici_subset_Ici.mpr (Nat.cast_nonneg (j - M)))))
        have hlast : f ((j : ℝ) + 1) ≤ ∫ t in (j : ℝ)..(j : ℝ) + 1, f t := by
          have hb := intervalIntegral.integral_mono_on (show (j : ℝ) ≤ (j : ℝ) + 1 by
            linarith) (intervalIntegrable_const (c := f ((j : ℝ) + 1)))
            (hint _ _ (Nat.cast_nonneg j) (by positivity))
            (fun t ht => hf ((Nat.cast_nonneg j).trans ht.1)
              (show 0 ≤ (j : ℝ) + 1 by positivity) ht.2)
          simpa only [intervalIntegral.integral_const, smul_eq_mul,
            (add_sub_cancel_left), one_mul] using hb
        have hunit : (1 : ℝ) ≤ ((j : ℝ) + 1) / ((M : ℝ) + 1) := by
          apply (le_div_iff₀ hden).2
          simpa using (show (M : ℝ) ≤ j by exact_mod_cast hMj.le)
        have hleft : ((j - M : ℕ) : ℝ) / ((M : ℝ) + 1) =
            ((j : ℝ) + 1) / ((M : ℝ) + 1) - 1 := by
          rw [Nat.cast_sub hMj.le]
          field_simp
          ring
        have htotal : (∫ t in ((j - M : ℕ) : ℝ)..(j : ℝ) + 1, f t) =
            ((j : ℝ) + 1) * f ((j : ℝ) + 1) := by
          have hr := hrenewal (((j : ℝ) + 1) / ((M : ℝ) + 1)) (by positivity)
          rw [max_eq_right (sub_nonneg.mpr hunit)] at hr
          dsimp only [f]
          rw [intervalIntegral.integral_comp_div dickmanRho hden.ne', smul_eq_mul,
            hleft, ← hr]
          field_simp
        have hadd := intervalIntegral.integral_add_adjacent_intervals
          (hint _ _ (Nat.cast_nonneg (j - M)) (Nat.cast_nonneg j))
          (hint (j : ℝ) ((j : ℝ) + 1) (Nat.cast_nonneg j) (by positivity))
        rw [htotal] at hadd
        rw [renewalPrefix_recurrence_at M j hM hMj]
        push_cast
        apply (div_le_iff₀ hjr).2
        change (∑ a ∈ Finset.Ico (j - M) j,
          ((dickmanRenewalPrefix M a).getD a 1 : ℝ)) ≤ f ((j : ℝ) + 1) * (j : ℝ)
        nlinarith

theorem dickmanRenewalPrefix_sandwich (M : ℕ) (hM : 2 ≤ M) (j : ℕ) :
    dickmanRho ((j : ℝ) / (M : ℝ)) ≤
        ((dickmanRenewalPrefix M j).getD j 1 : ℝ) ∧
      ((dickmanRenewalPrefix M j).getD j 1 : ℝ) ≤
        dickmanRho (((j : ℝ) + 1) / ((M : ℝ) + 1)) :=
  ⟨renewalPrefix_dickman_le M (by omega) j,
    dickmanRenewalPrefix_le_shifted_dickman M (by omega) j⟩

theorem dickmanRho_sub_le_sub {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    dickmanRho x - dickmanRho y ≤ y - x := by
  obtain ⟨_, _, hcont, _, hderiv, hrange, _, _⟩ := dickmanRho_analytic
  have hdiff : DifferentiableOn ℝ dickmanRho (interior (Ici 1)) := by
    intro t ht
    rw [interior_Ici] at ht
    exact (hderiv t ht).differentiableAt.differentiableWithinAt
  have hbound : ∀ t ∈ interior (Ici (1 : ℝ)), (-1 : ℝ) ≤ deriv dickmanRho t := by
    intro t ht
    rw [interior_Ici] at ht
    rw [(hderiv t ht).deriv]
    have hdiv : dickmanRho (t - 1) / t ≤ 1 :=
      (div_le_one (lt_trans zero_lt_one ht)).2 ((hrange (t - 1)).2.trans ht.le)
    linarith
  have hb := (convex_Ici (1 : ℝ)).mul_sub_le_image_sub_of_le_deriv
    (hcont.mono (Ici_subset_Ici.mpr zero_le_one)) hdiff hbound x hx y (hx.trans hxy) hxy
  linarith

theorem dickmanRenewalPrefix_bias_le (M : ℕ) (hM : 2 ≤ M) (j : ℕ) :
    0 ≤ ((dickmanRenewalPrefix M j).getD j 1 : ℝ) -
        dickmanRho ((j : ℝ) / (M : ℝ)) ∧
      ((dickmanRenewalPrefix M j).getD j 1 : ℝ) -
          dickmanRho ((j : ℝ) / (M : ℝ)) ≤
        max 0 (((j : ℝ) - (M : ℝ)) / ((M : ℝ) * ((M : ℝ) + 1))) := by
  have hs := dickmanRenewalPrefix_sandwich M hM j
  refine ⟨sub_nonneg.mpr hs.1, ?_⟩
  have hMr : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hden : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  by_cases hj : j ≤ M
  · rw [renewalPrefix_initial M j hj]
    have hrho := dickmanRho_analytic.2.1 ((j : ℝ) / (M : ℝ))
      ⟨by positivity, (div_le_one hMr).2 (by exact_mod_cast hj)⟩
    simpa only [Rat.cast_one, hrho, sub_self] using
      le_max_left (0 : ℝ) (((j : ℝ) - (M : ℝ)) / ((M : ℝ) * ((M : ℝ) + 1)))
  · have hMj : (M : ℝ) ≤ j := by exact_mod_cast (show M ≤ j by omega)
    have hshift : (1 : ℝ) ≤ ((j : ℝ) + 1) / ((M : ℝ) + 1) := by
      apply (le_div_iff₀ hden).2
      linarith
    have hxy : ((j : ℝ) + 1) / ((M : ℝ) + 1) ≤ (j : ℝ) / (M : ℝ) := by
      apply (div_le_div_iff₀ hden hMr).2
      nlinarith
    have hd := dickmanRho_sub_le_sub hshift hxy
    have heq : (j : ℝ) / (M : ℝ) - ((j : ℝ) + 1) / ((M : ℝ) + 1) =
        ((j : ℝ) - (M : ℝ)) / ((M : ℝ) * ((M : ℝ) + 1)) := by
      field_simp
      ring
    rw [heq] at hd
    exact (sub_le_sub_right hs.2 _).trans (hd.trans (le_max_right _ _))

end

section
open Set

theorem uniform_mixture_eq_withDensity_tail
    (κ : ℝ) (hκ : 0 < κ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ z ∂μ, 0 ≤ z) :
    Measure.map (fun p : ℝ × ℝ => p.1 * (κ + p.2))
      ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod μ) =
        (volume.restrict (Set.Ioi (0 : ℝ))).withDensity
          (fun t => ENNReal.ofReal (∫ z in Set.Ici (t - κ), (κ + z)⁻¹ ∂μ)) := by
  classical
  have hinv : Integrable (fun z : ℝ => (κ + z)⁻¹) μ := by
    apply Integrable.of_bound (by fun_prop) κ⁻¹
    filter_upwards [hμ] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (by linarith))]
    exact inv_anti₀ hκ (by linarith)
  have hnonneg : ∀ᵐ z ∂μ, 0 ≤ (κ + z)⁻¹ :=
    hμ.mono fun z hz => inv_nonneg.mpr (by linarith)
  let k : ℝ → ℝ → ℝ≥0∞ := fun t z =>
    if t - κ ≤ z then ENNReal.ofReal ((κ + z)⁻¹) else 0
  have hk : Measurable (Function.uncurry k) := by
    change Measurable (fun p : ℝ × ℝ =>
      if p.1 - κ ≤ p.2 then ENNReal.ofReal ((κ + p.2)⁻¹) else 0)
    exact Measurable.ite
      (measurableSet_le (measurable_fst.sub measurable_const) measurable_snd)
      ((measurable_const.add measurable_snd).inv.ennreal_ofReal) measurable_const
  have htail (t : ℝ) :
      ENNReal.ofReal (∫ z in Ici (t - κ), (κ + z)⁻¹ ∂μ) =
        ∫⁻ z, k t z ∂μ := by
    rw [ofReal_integral_eq_lintegral_ofReal hinv.integrableOn
      (ae_restrict_of_ae hnonneg)]
    change (∫⁻ z in Ici (t - κ), ENNReal.ofReal ((κ + z)⁻¹) ∂μ) =
      ∫⁻ z, (Ici (t - κ)).indicator
        (fun z => ENNReal.ofReal ((κ + z)⁻¹)) z ∂μ
    rw [lintegral_indicator measurableSet_Ici]
  have hF : Measurable (fun p : ℝ × ℝ => p.1 * (κ + p.2)) := by fun_prop
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply hF hs, Measure.prod_apply_symm (hF hs),
    withDensity_apply _ hs, Measure.restrict_restrict hs]
  change (∫⁻ z, (volume.restrict (Ioc (0 : ℝ) 1))
      ((fun u : ℝ => u * (κ + z)) ⁻¹' s) ∂μ) =
    ∫⁻ t in s ∩ Ioi (0 : ℝ),
      ENNReal.ofReal (∫ z in Ici (t - κ), (κ + z)⁻¹ ∂μ)
  simp_rw [htail]
  rw [lintegral_lintegral_swap hk.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [hμ] with z hz
  have ha : 0 < κ + z := by linarith
  have hpre :
      ((fun u : ℝ => u * (κ + z)) ⁻¹' s) ∩ Ioc (0 : ℝ) 1 =
        (fun u : ℝ => u * (κ + z)) ⁻¹' (s ∩ Ioc (0 : ℝ) (κ + z)) := by
    rw [Set.preimage_inter, Set.preimage_mul_const_Ioc₀ 0 (κ + z) ha]
    simp only [zero_div, div_self ha.ne']
  have hkernel (t : ℝ) :
      k t z = (Iic (κ + z)).indicator
        (fun _ => ENNReal.ofReal ((κ + z)⁻¹)) t := by
    simp only [k, Set.indicator_apply, Set.mem_Iic, sub_le_iff_le_add']
  have hslice : Iic (κ + z) ∩ (s ∩ Ioi (0 : ℝ)) =
      s ∩ Ioc (0 : ℝ) (κ + z) := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioi, Set.mem_Ioc]
    tauto
  rw [Measure.restrict_apply' measurableSet_Ioc, hpre,
    Real.volume_preimage_mul_right ha.ne', abs_of_pos (inv_pos.mpr ha)]
  simp_rw [hkernel]
  rw [lintegral_indicator measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic, hslice,
    lintegral_const, Measure.restrict_apply_univ]

end

section
open Set

theorem normalized_uniform_perpetuity_eq_dickman
    (κ c : ℝ) (hκ : 0 < κ) (hc : 0 < c)
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ z ∂μ, 0 ≤ z)
    (hfixed : μ = Measure.map (fun p : ℝ × ℝ => p.1 * (κ + p.2))
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod μ))
    (hbelow : ((ENNReal.ofReal c) • μ).restrict (Ioo 0 κ) =
      volume.restrict (Ioo 0 κ)) :
    (ENNReal.ofReal c) • μ =
      (volume.restrict (Ici (0 : ℝ))).withDensity
        (fun t => ENNReal.ofReal (dickmanRho (t / κ))) := by
  let f : ℝ → ℝ := fun t => ∫ z in Ici (t - κ), (κ + z)⁻¹ ∂μ
  let A : ℝ := ∫ z, (κ + z)⁻¹ ∂μ
  have hinv : Integrable (fun z : ℝ => (κ + z)⁻¹) μ := by
    apply Integrable.of_bound (by fun_prop) κ⁻¹
    filter_upwards [hμ] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (by linarith))]
    exact inv_anti₀ hκ (by linarith)
  have hnonneg : ∀ᵐ z ∂μ, 0 ≤ (κ + z)⁻¹ :=
    hμ.mono fun z hz => inv_nonneg.mpr (by linarith)
  have hA : 0 ≤ A := integral_nonneg_of_ae hnonneg
  have hfnonneg (t : ℝ) : 0 ≤ f t :=
    integral_nonneg_of_ae (ae_restrict_of_ae hnonneg)
  have hinit_tail (t : ℝ) (ht : t ≤ κ) : f t = A := by
    have hres : μ.restrict (Ici (t - κ)) = μ :=
      Measure.restrict_eq_self_of_ae_mem (hμ.mono fun z hz => by
        change t - κ ≤ z
        linarith)
    change (∫ z, (κ + z)⁻¹ ∂μ.restrict (Ici (t - κ))) = A
    rw [hres]
  have hμdensity : μ = (volume.restrict (Ioi (0 : ℝ))).withDensity
      (fun t => ENNReal.ofReal (f t)) :=
    hfixed.trans (uniform_mixture_eq_withDensity_tail κ hκ μ hμ)
  let : NullSingletonClass μ := by
    rw [hμdensity]
    infer_instance
  have hfcontinuous : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro t
    have htail : ContinuousOn
        (fun b : ℝ => ∫ z in Ici b, (κ + z)⁻¹ ∂μ) (Ici (t - κ - 1)) :=
      hinv.integrableOn.continuousOn_Ici_primitive_Ici
    have htailAt : ContinuousAt
        (fun b : ℝ => ∫ z in Ici b, (κ + z)⁻¹ ∂μ) (t - κ) :=
      htail.continuousAt (Ici_mem_nhds (by linarith))
    exact ContinuousAt.comp (f := fun y : ℝ => y - κ) (x := t)
      htailAt (continuousAt_id.sub continuousAt_const)
  have hlocal : μ.restrict (Ioo 0 κ) =
      ENNReal.ofReal A • volume.restrict (Ioo 0 κ) := by
    have h := (uniform_mixture_restrict_and_remainder κ hκ μ hμ).2.2.1
    rw [← hfixed] at h
    exact h
  have hnormalization : c * A = 1 := by
    have h := hbelow
    rw [Measure.restrict_smul, hlocal, smul_smul] at h
    have hv := congrArg (fun ν : Measure ℝ => ν (Ioo 0 κ)) h
    simp only [smul_apply, smul_eq_mul,
      Measure.restrict_apply measurableSet_Ioo, Set.inter_self,
      Real.volume_Ioo, sub_zero] at hv
    have hr := congrArg ENNReal.toReal hv
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le,
      ENNReal.toReal_ofReal hA, ENNReal.toReal_ofReal hκ.le] at hr
    apply mul_right_cancel₀ hκ.ne'
    simpa only [one_mul] using hr
  have hres (b : ℝ) : μ.restrict (Ioc 0 b) =
      (volume.restrict (Ioc 0 b)).withDensity (fun z => ENNReal.ofReal (f z)) := by
    rw [hμdensity, restrict_withDensity measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc]
    rw [inter_eq_left.mpr (show Ioc (0 : ℝ) b ⊆ Ioi 0 from fun _ hz => hz.1)]
  have htransport (b : ℝ) (hb : 0 ≤ b) :
      (∫ z in (0 : ℝ)..b, (κ + z)⁻¹ ∂μ) =
        ∫ z in (0 : ℝ)..b, f z / (κ + z) := by
    calc
      _ = ∫ z in Ioc (0 : ℝ) b, (κ + z)⁻¹ ∂μ :=
        intervalIntegral.integral_of_le hb
      _ = ∫ z in Ioc (0 : ℝ) b, f z * (κ + z)⁻¹ := by
        rw [hres b, integral_withDensity_eq_integral_toReal_smul
          hfcontinuous.measurable.ennreal_ofReal
          (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
        apply integral_congr_ae
        exact ae_of_all _ fun z => by
          simp only [ENNReal.toReal_ofReal (hfnonneg z), smul_eq_mul]
      _ = ∫ z in (0 : ℝ)..b, f z / (κ + z) := by
        rw [intervalIntegral.integral_of_le hb]
        simp only [div_eq_mul_inv]
  have hrenewal (t : ℝ) (ht : κ ≤ t) :
      f t = f κ - ∫ z in (0 : ℝ)..t - κ, f z / (κ + z) := by
    have htail : f κ - f t = ∫ z in (0 : ℝ)..t - κ, (κ + z)⁻¹ ∂μ := by
      simpa only [f, sub_self] using
        (intervalIntegral.integral_Ici_sub_Ici'
          (a := (0 : ℝ)) (b := t - κ) hinv.integrableOn hinv.integrableOn)
    rw [htransport (t - κ) (sub_nonneg.mpr ht)] at htail
    linarith only [htail]
  have hdelay (t : ℝ) (ht : κ < t) :
      HasDerivAt f (-(f (t - κ) / t)) t := by
    let k : ℝ → ℝ := fun z => f z / (κ + z)
    have hb : 0 ≤ t - κ := sub_nonneg.mpr ht.le
    have hki : IntervalIntegrable k volume 0 (t - κ) :=
      ((hfcontinuous.continuousOn (s := Icc 0 (t - κ))).div
        (continuous_const.add continuous_id).continuousOn
        (fun z hz => ne_of_gt (add_pos_of_pos_of_nonneg hκ hz.1))).intervalIntegrable_of_Icc hb
    have hkm : Measurable k :=
      hfcontinuous.measurable.div (measurable_const.add measurable_id)
    have hkc : ContinuousAt k (t - κ) :=
      hfcontinuous.continuousAt.div (continuousAt_const.add continuousAt_id)
        (ne_of_gt (by linarith))
    have hp := intervalIntegral.integral_hasDerivAt_right hki
      hkm.stronglyMeasurable.stronglyMeasurableAtFilter hkc
    have hd : HasDerivAt
        (fun y : ℝ => f κ - ∫ z in (0 : ℝ)..y - κ, k z)
        (-(f (t - κ) / t)) t := by
      convert! (hasDerivAt_const t (f κ)).sub
        (hp.comp t ((hasDerivAt_id t).sub_const κ)) using 1
      dsimp [k]
      rw [show κ + (t - κ) = t by ring]
      ring
    apply hd.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds ht] with y hy
    exact hrenewal y hy.le
  let q : ℝ → ℝ := fun x => c * f (κ * x)
  have hqcont : ContinuousOn q (Ici 0) :=
    (continuous_const.mul (hfcontinuous.comp (continuous_const.mul continuous_id))).continuousOn
  have hqinit (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : q x = 1 := by
    change c * f (κ * x) = 1
    rw [hinit_tail (κ * x) (by nlinarith [hx.2]), hnormalization]
  have hqdelay (x : ℝ) (hx : 1 < x) : HasDerivAt q (-(q (x - 1) / x)) x := by
    have ht : κ < κ * x := by nlinarith
    have hd := ((hdelay (κ * x) ht).comp x
      ((hasDerivAt_id x).const_mul κ)).const_mul c
    apply hd.congr_deriv
    dsimp [q]
    rw [show κ * x - κ = κ * (x - 1) by ring]
    field_simp [hκ.ne', (show x ≠ 0 by linarith)]
  have hq := dickmanRho_unique q hqcont hqinit hqdelay
  have hdensity (t : ℝ) (ht : 0 ≤ t) :
      c * f t = dickmanRho (t / κ) := by
    have h := hq (div_nonneg ht hκ.le)
    change c * f (κ * (t / κ)) = _ at h
    rw [show κ * (t / κ) = t by field_simp] at h
    exact h
  calc
    (ENNReal.ofReal c) • μ =
        (volume.restrict (Ioi (0 : ℝ))).withDensity
          (fun t => ENNReal.ofReal (c * f t)) := by
      rw [hμdensity, ← withDensity_smul (ENNReal.ofReal c)
        hfcontinuous.measurable.ennreal_ofReal]
      congr 1
      funext t
      simp only [Pi.smul_apply, smul_eq_mul, ENNReal.ofReal_mul hc.le]
    _ = _ := by
      rw [restrict_Ioi_eq_restrict_Ici]
      apply withDensity_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
      rw [hdensity t ht]

theorem normalized_fragmentLaw_mass_eq_dickman
    (κ : ℝ) (hκ : 0 < κ) :
    (ENNReal.ofReal (Real.exp Real.eulerMascheroniConstant * κ)) •
        Measure.map (fun c : FiniteMeasure ℝ => (c.mass : ℝ)) (fragmentLaw κ) =
      (volume.restrict (Set.Ici (0 : ℝ))).withDensity
        (fun t => ENNReal.ofReal (dickmanRho (t / κ))) := by
  let μ := Measure.map (fun c : FiniteMeasure ℝ => (c.mass : ℝ)) (fragmentLaw κ)
  have hm : Measurable (fun c : FiniteMeasure ℝ => (c.mass : ℝ)) := by
    have h : Measurable (fun c : FiniteMeasure ℝ => (c : Measure ℝ) Set.univ) :=
      (Measure.measurable_coe MeasurableSet.univ).comp measurable_subtype_coe
    simpa only [← FiniteMeasure.ennreal_mass, ENNReal.coe_toReal] using h.ennreal_toReal
  let : IsProbabilityMeasure (fragmentLaw κ) := fragmentLaw_isProbabilityMeasure κ
  let : IsProbabilityMeasure μ := inferInstance
  have hμ : ∀ᵐ z ∂μ, 0 ≤ z :=
    (ae_map_iff hm.aemeasurable measurableSet_Ici).2
      (ae_of_all _ fun c => c.mass.coe_nonneg)
  exact normalized_uniform_perpetuity_eq_dickman κ
    (Real.exp Real.eulerMascheroniConstant * κ) hκ (mul_pos (Real.exp_pos _) hκ) μ hμ
    (fragmentLaw_mass_perpetuity κ hκ) (fragmentLaw_mass_restrict_Ioo κ hκ)

end

noncomputable def arithmeticFunctionLowCutoff
    (U : ℝ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n ↦ if (n : ℝ) ≤ U then f n else 0, by simp⟩

noncomputable def arithmeticFunctionHighCutoff
    (U : ℝ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  f - arithmeticFunctionLowCutoff U f

theorem arithmeticFunctionLowCutoff_apply_of_le
    {U : ℝ} {f : ArithmeticFunction ℝ} {n : ℕ}
    (hn : (n : ℝ) ≤ U) :
    arithmeticFunctionLowCutoff U f n = f n := by
  simp [arithmeticFunctionLowCutoff, hn]

theorem arithmeticFunctionHighCutoff_apply_of_le
    {U : ℝ} {f : ArithmeticFunction ℝ} {n : ℕ}
    (hn : (n : ℝ) ≤ U) :
    arithmeticFunctionHighCutoff U f n = 0 := by
  change f n - arithmeticFunctionLowCutoff U f n = 0
  rw [arithmeticFunctionLowCutoff_apply_of_le hn, sub_self]

theorem primeFactors_prod_pow_factorization_dvd_and_coprime_div
    (m n : ℕ) (hm : m ≠ 0) (hn : n ≠ 0) :
    let W : ℕ := ∏ p ∈ m.primeFactors, p ^ (n.factorization p)
    0 < W ∧ W ∣ n ∧
      W.primeFactors = n.primeFactors ∩ m.primeFactors ∧
      Nat.Coprime (n / W) m ∧
      (∀ a : ℕ, a ≠ 0 → Nat.Coprime a m →
        (∏ p ∈ m.primeFactors, p ^ ((a * n).factorization p)) = W) := by
  intro W
  have hpow : ∀ p ∈ m.primeFactors, p ^ (n.factorization p) ≠ 0 :=
    fun p hp ↦ pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hW : W ≠ 0 := Finset.prod_ne_zero_iff.mpr hpow
  have hfac (p : ℕ) :
      W.factorization p = if p ∈ m.primeFactors then n.factorization p else 0 := by
    change (∏ q ∈ m.primeFactors, q ^ (n.factorization q)).factorization p = _
    rw [Nat.factorization_prod_apply hpow]
    calc
      (∑ q ∈ m.primeFactors, (q ^ (n.factorization q)).factorization p) =
          ∑ q ∈ m.primeFactors, if q = p then n.factorization q else 0 :=
        Finset.sum_congr rfl fun q hq ↦ by
          simp only [(Nat.prime_of_mem_primeFactors hq).factorization_pow, Finsupp.single_apply]
      _ = if p ∈ m.primeFactors then n.factorization p else 0 := by simp
  have hWdvd : W ∣ n := (Nat.factorization_le_iff_dvd hW hn).mp fun p ↦ by
    rw [hfac p]
    split <;> simp
  have hsupport : W.primeFactors = n.primeFactors ∩ m.primeFactors := by
    ext p
    rw [← Nat.support_factorization W, Finsupp.mem_support_iff, Finset.mem_inter,
      ← Nat.support_factorization n, Finsupp.mem_support_iff, hfac p, ite_ne_right_iff,
      and_comm]
  have hquot : Nat.Coprime (n / W) m := by
    apply Nat.coprime_of_dvd
    intro p hp hpquot hpm
    have hpS : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpm, hm⟩
    simpa [Nat.factorization_div hWdvd, Finsupp.tsub_apply, hfac p, hpS] using
      hp.factorization_pos_of_dvd
        ((Nat.div_ne_zero_iff_of_dvd hWdvd).mpr ⟨hn, hW⟩) hpquot
  refine ⟨Nat.pos_of_ne_zero hW, hWdvd, hsupport, hquot, ?_⟩
  intro a ha ham
  change (∏ p ∈ m.primeFactors, p ^ ((a * n).factorization p)) =
    ∏ p ∈ m.primeFactors, p ^ (n.factorization p)
  apply Finset.prod_congr rfl
  intro p hp
  have hpa := (Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd.mp
    (ham.of_dvd_right (Nat.dvd_of_mem_primeFactors hp)).symm
  rw [Nat.factorization_mul ha hn, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hpa, zero_add]

end PrimeGap186

section
open scoped ContDiff

theorem PrimeGap186.fragment_divisors_common_cap
    (W : ℕ) (x ρ ζ ζ_a : ℝ) (hx : 1 < x) (hρ : 0 < ρ) :
    let κ := max ζ (ζ_a / ρ)
    (∏ p ∈ PrimeGap186.fragmentPrimes W (x ^ ρ) ζ, p).divisors ⊆
        (∏ p ∈ PrimeGap186.fragmentPrimes W (x ^ ρ) κ, p).divisors ∧
      (∏ p ∈ PrimeGap186.fragmentPrimes W x ζ_a, p).divisors ⊆
        (∏ p ∈ PrimeGap186.fragmentPrimes W (x ^ ρ) κ, p).divisors := by
  intro κ
  have hdiv {R₁ R₂ α β : ℝ} (h : R₁ ^ α ≤ R₂ ^ β) :
      (∏ p ∈ PrimeGap186.fragmentPrimes W R₁ α, p).divisors ⊆
        (∏ p ∈ PrimeGap186.fragmentPrimes W R₂ β, p).divisors := by
    apply Nat.divisors_subset_of_dvd
    · exact Finset.prod_ne_zero_iff.mpr fun p hp =>
        (Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1).ne_zero
    · exact Finset.prod_dvd_prod_of_subset _ _ _
        (Finset.filter_subset_filter _
          (Nat.primesLE_mono (Nat.floor_mono h)))
  constructor
  · apply hdiv
    exact Real.rpow_le_rpow_of_exponent_le
      (Real.one_le_rpow hx.le hρ.le) (le_max_left _ _)
  · apply hdiv
    rw [← Real.rpow_mul (zero_lt_one.trans hx).le]
    exact Real.rpow_le_rpow_of_exponent_le hx.le
      ((div_le_iff₀' hρ).mp (le_max_right ζ (ζ_a / ρ)))

end

namespace PrimeGap186

open Real Finset Asymptotics

section
open Topology

open Classical in

noncomputable def markedPrimePairBin (x ξ a l u : ℝ) : Finset (ℕ × ℕ) :=
  ((Nat.primesLE ⌊x ^ a⌋₊) ×ˢ (Nat.primesLE ⌊x ^ a⌋₊)).filter
    (fun v => v.1 < v.2 ∧ x ^ ξ ≤ (v.1 : ℝ) ∧ x ^ ξ ≤ (v.2 : ℝ) ∧
      l < Real.logb x ((v.1 * v.2 : ℕ) : ℝ) ∧
      Real.logb x ((v.1 * v.2 : ℕ) : ℝ) ≤ u ∧
      ((v.1 * v.2 : ℕ) : ℝ) < x ^ a)

theorem markedPrimePairBin_product_injective (x ξ a l u : ℝ) :
    Set.InjOn (fun v : ℕ × ℕ => v.1 * v.2) (markedPrimePairBin x ξ a l u) := by
  intro v hv w hw he
  change v.1 * v.2 = w.1 * w.2 at he
  obtain ⟨hvbox, hvlt, _⟩ := Finset.mem_filter.mp hv
  obtain ⟨hwbox, hwlt, _⟩ := Finset.mem_filter.mp hw
  have hvp : Nat.Prime v.1 :=
    Nat.prime_of_mem_primesLE (Finset.mem_product.mp hvbox).1
  have hwq : Nat.Prime w.2 :=
    Nat.prime_of_mem_primesLE (Finset.mem_product.mp hwbox).2
  have hwp : Nat.Prime w.1 :=
    Nat.prime_of_mem_primesLE (Finset.mem_product.mp hwbox).1
  have hd : v.1 ∣ w.1 * w.2 := by
    rw [← he]
    exact dvd_mul_right _ _
  rcases hvp.dvd_or_dvd hd with hd | hd
  · have hp : v.1 = w.1 := (Nat.prime_dvd_prime_iff_eq hvp hwp).mp hd
    have hq : v.2 = w.2 := Nat.eq_of_mul_eq_mul_left hvp.pos (by simpa [← hp] using he)
    exact Prod.ext hp hq
  · have hp : v.1 = w.2 := (Nat.prime_dvd_prime_iff_eq hvp hwq).mp hd
    have hq : v.2 = w.1 := Nat.eq_of_mul_eq_mul_left hwq.pos (by
      simpa only [hp, mul_comm w.1 w.2] using he)
    have hvlt' : w.2 < w.1 := by simpa only [hp, hq] using hvlt
    exact False.elim ((not_lt_of_ge hwlt.le) hvlt')

theorem markedPrimePairBin_card_le (x ξ a l u : ℝ) (hx : 1 < x) :
    ((markedPrimePairBin x ξ a l u).card : ℝ) ≤ x ^ u := by
  have hmap : Set.MapsTo (fun v : ℕ × ℕ => v.1 * v.2)
      (markedPrimePairBin x ξ a l u) (Finset.Icc 1 ⌊x ^ u⌋₊) := by
    intro v hv
    obtain ⟨hbox, _, _, _, _, hupper, _⟩ := Finset.mem_filter.mp hv
    have hp := Nat.prime_of_mem_primesLE (Finset.mem_product.mp hbox).1
    have hq := Nat.prime_of_mem_primesLE (Finset.mem_product.mp hbox).2
    have hprod : 0 < v.1 * v.2 := Nat.mul_pos hp.pos hq.pos
    have hprodR : (0 : ℝ) < (v.1 * v.2 : ℕ) := Nat.cast_pos.mpr hprod
    have hbound : ((v.1 * v.2 : ℕ) : ℝ) ≤ x ^ u :=
      (Real.logb_le_iff_le_rpow hx hprodR).mp hupper
    exact Finset.mem_Icc.mpr ⟨hprod,
      (Nat.le_floor_iff (Real.rpow_nonneg (zero_lt_one.trans hx).le u)).mpr hbound⟩
  have hcard := Finset.card_le_card_of_injOn (fun v : ℕ × ℕ => v.1 * v.2)
    hmap (markedPrimePairBin_product_injective x ξ a l u)
  have hcard' : (markedPrimePairBin x ξ a l u).card ≤ ⌊x ^ u⌋₊ := by
    simpa using hcard
  exact (Nat.cast_le.mpr hcard').trans
    (Nat.floor_le (Real.rpow_nonneg (zero_lt_one.trans hx).le u))

theorem eventually_large_prime_coprime_presieving
    (H : Finset ℕ) (ξ : ℝ) (hξ : 0 < ξ) :
    ∀ᶠ x : ℝ in Filter.atTop, ∀ p : ℕ, Nat.Prime p → x ^ ξ ≤ (p : ℝ) →
      Nat.Coprime p (presievingModulus H x) := by
  filter_upwards [eventually_presieving_factor_lt_rpow H ξ hξ] with x hx
  intro p hp hlarge
  apply hp.coprime_iff_not_dvd.mpr
  intro hdiv
  have hmem : p ∈ (presievingModulus H x).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, hdiv, (presieving_pos H x).ne'⟩
  exact (not_lt_of_ge hlarge) (hx p hmem)

theorem fragmentPrimeProduct_coprime_of_large_prime
    (W p : ℕ) (R κ : ℝ) (hR : 0 ≤ R) (hp : Nat.Prime p)
    (hlarge : R ^ κ < (p : ℝ)) :
    Nat.Coprime p (∏ q ∈ fragmentPrimes W R κ, q) := by
  apply Nat.Coprime.prod_right
  intro q hq
  have hmem := (Finset.mem_filter.mp hq).1
  have hqprime := Nat.prime_of_mem_primesLE hmem
  have hqle : (q : ℝ) ≤ R ^ κ :=
    (Nat.cast_le.mpr (Nat.mem_primesLE.mp hmem).1).trans
      (Nat.floor_le (Real.rpow_nonneg hR κ))
  exact Nat.coprime_of_lt_prime hqprime.ne_zero
    (Nat.cast_lt.mp (hqle.trans_lt hlarge)) hp

theorem markedPrimePairBin_coprime_eventually
    (H : Finset ℕ) (ρ κ ξ a l u : ℝ)
    (hξ : 0 < ξ) (hcap : ρ * κ < ξ) :
    ∀ᶠ x : ℝ in Filter.atTop,
      1 < x ∧ ∀ v ∈ markedPrimePairBin x ξ a l u,
        Nat.Coprime (v.1 * v.2) (presievingModulus H x) ∧
        Nat.Coprime (v.1 * v.2)
          (∏ p ∈ fragmentPrimes (presievingModulus H x) (x ^ ρ) κ, p) := by
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    eventually_large_prime_coprime_presieving H ξ hξ] with x hx hW
  refine ⟨hx, ?_⟩
  intro v hv
  obtain ⟨hbox, _, hpbound, hqbound, _⟩ := Finset.mem_filter.mp hv
  have hp := Nat.prime_of_mem_primesLE (Finset.mem_product.mp hbox).1
  have hq := Nat.prime_of_mem_primesLE (Finset.mem_product.mp hbox).2
  have hsmall : (x ^ ρ) ^ κ < x ^ ξ := by
    rw [← Real.rpow_mul (zero_lt_one.trans hx).le]
    exact Real.rpow_lt_rpow_of_exponent_lt hx hcap
  have hpQ := fragmentPrimeProduct_coprime_of_large_prime
    (presievingModulus H x) v.1 (x ^ ρ) κ
      (Real.rpow_nonneg (zero_lt_one.trans hx).le ρ) hp (hsmall.trans_le hpbound)
  have hqQ := fragmentPrimeProduct_coprime_of_large_prime
    (presievingModulus H x) v.2 (x ^ ρ) κ
      (Real.rpow_nonneg (zero_lt_one.trans hx).le ρ) hq (hsmall.trans_le hqbound)
  exact ⟨(hW v.1 hp hpbound).mul_left (hW v.2 hq hqbound), hpQ.mul_left hqQ⟩

end

section
open Topology Real Finset Asymptotics.Filter

open Classical in
theorem markedPrimePairBin_reciprocal_le_square (x ξ a l u : ℝ) :
    (∑ v ∈ markedPrimePairBin x ξ a l u, 1 / ((v.1 * v.2 : ℕ) : ℝ)) ≤
      (∑ p ∈ (Nat.primesLE ⌊x ^ a⌋₊).filter
        (fun p : ℕ => x ^ ξ ≤ (p : ℝ)), 1 / (p : ℝ)) ^ 2 := by
  let P : Finset ℕ := (Nat.primesLE ⌊x ^ a⌋₊).filter
    (fun p : ℕ => x ^ ξ ≤ (p : ℝ))
  have hsubset : markedPrimePairBin x ξ a l u ⊆ P ×ˢ P := by
    intro v hv
    obtain ⟨hbox, _, hp, hq, _⟩ := Finset.mem_filter.mp hv
    exact Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hbox).1, hp⟩,
        Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hbox).2, hq⟩⟩
  calc
    _ ≤ ∑ v ∈ P ×ˢ P, 1 / ((v.1 * v.2 : ℕ) : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun _ _ _ => by positivity)
    _ = (∑ p ∈ P, 1 / (p : ℝ)) ^ 2 := by
      simp only [Finset.sum_product, Nat.cast_mul, one_div, mul_inv, pow_two,
        Finset.sum_mul_sum]

open Classical in
theorem markedPrimePairBin_reciprocal_eventually_bounded
    (ξ a : ℝ) (hξ : 0 < ξ) (hξa : ξ ≤ a) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ x : ℝ in atTop, ∀ l u : ℝ,
      0 ≤ (∑ v ∈ markedPrimePairBin x ξ a l u, 1 / ((v.1 * v.2 : ℕ) : ℝ)) ∧
      (∑ v ∈ markedPrimePairBin x ξ a l u, 1 / ((v.1 * v.2 : ℕ) : ℝ)) ≤ K := by
  obtain ⟨H, hH, hband⟩ := eventually_prime_reciprocal_band_bounded ξ a hξ hξa
  refine ⟨H ^ 2, sq_pos_of_pos hH, ?_⟩
  filter_upwards [hband] with x hx
  intro l u
  refine ⟨Finset.sum_nonneg (fun _ _ => by positivity), ?_⟩
  exact (markedPrimePairBin_reciprocal_le_square x ξ a l u).trans
    (pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => by positivity))
      (by simpa only [one_div] using hx) 2)

end

theorem unordered_prime_pair_sum_prefix
    (A T U : ℝ) (hT : 0 ≤ T) (hTU : T ^ 2 ≤ U) :
    (∑ v ∈ ((Nat.primesLE ⌊U⌋₊) ×ˢ (Nat.primesLE ⌊U⌋₊)).filter
        (fun v => v.1 < v.2 ∧ A ≤ (v.1 : ℝ) ∧ A ≤ (v.2 : ℝ) ∧
          ((v.1 * v.2 : ℕ) : ℝ) ≤ T ^ 2),
      (((v.1 * v.2 : ℕ) : ℝ))⁻¹) =
      ∑ p ∈ (Nat.primesBelow (Nat.ceil T)).filter (fun p : ℕ => A ≤ (p : ℝ)),
        (p : ℝ)⁻¹ *
          ((∑ q ∈ Nat.primesLE ⌊T ^ 2 / (p : ℝ)⌋₊, (q : ℝ)⁻¹) -
            ∑ q ∈ Nat.primesLE p, (q : ℝ)⁻¹) := by
  classical
  let S : Finset (ℕ × ℕ) :=
    ((Nat.primesLE ⌊U⌋₊) ×ˢ (Nat.primesLE ⌊U⌋₊)).filter
      (fun v => v.1 < v.2 ∧ A ≤ (v.1 : ℝ) ∧ A ≤ (v.2 : ℝ) ∧
        ((v.1 * v.2 : ℕ) : ℝ) ≤ T ^ 2)
  let P : Finset ℕ :=
    (Nat.primesBelow (Nat.ceil T)).filter (fun p : ℕ => A ≤ (p : ℝ))
  let Q : ℕ → Finset ℕ := fun p =>
    Nat.primesLE ⌊T ^ 2 / (p : ℝ)⌋₊ \ Nat.primesLE p
  have hmem : ∀ v : ℕ × ℕ, v ∈ S ↔ v.1 ∈ P ∧ v.2 ∈ Q v.1 := by
    rintro ⟨p, q⟩
    constructor
    · intro hv
      obtain ⟨hbox, hpq, hAp, _hAq, hprod⟩ := Finset.mem_filter.mp hv
      have hp : Nat.Prime p :=
        Nat.prime_of_mem_primesLE (Finset.mem_product.mp hbox).1
      have hq : Nat.Prime q :=
        Nat.prime_of_mem_primesLE (Finset.mem_product.mp hbox).2
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
      have hpqR : (p : ℝ) < q := by exact_mod_cast hpq
      have hprodR : (p : ℝ) * (q : ℝ) ≤ T ^ 2 := by
        simpa only [Nat.cast_mul] using hprod
      have hpsq : (p : ℝ) ^ 2 < T ^ 2 := by
        nlinarith [mul_pos hp0 (sub_pos.mpr hpqR)]
      have hpT : (p : ℝ) < T := (sq_lt_sq₀ hp0.le hT).mp hpsq
      have hqdiv : (q : ℝ) ≤ T ^ 2 / (p : ℝ) := (le_div_iff₀' hp0).mpr hprodR
      refine ⟨Finset.mem_filter.mpr
        ⟨Nat.mem_primesBelow.mpr ⟨Nat.lt_ceil.mpr hpT, hp⟩, hAp⟩, ?_⟩
      apply Finset.mem_sdiff.mpr
      refine ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor hqdiv, hq⟩, ?_⟩
      intro hqp
      exact (not_le_of_gt hpq) (Nat.mem_primesLE.mp hqp).1
    · rintro ⟨hpP, hqQ⟩
      obtain ⟨hpBelow, hAp⟩ := Finset.mem_filter.mp hpP
      have hp : Nat.Prime p := Nat.prime_of_mem_primesBelow hpBelow
      obtain ⟨hqUpper, hqNot⟩ := Finset.mem_sdiff.mp hqQ
      obtain ⟨hqFloor, hq⟩ := Nat.mem_primesLE.mp hqUpper
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
      have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
      have hpq : p < q := by
        apply lt_of_not_ge
        intro hqp
        exact hqNot (Nat.mem_primesLE.mpr ⟨hqp, hq⟩)
      have hpqR : (p : ℝ) < q := by exact_mod_cast hpq
      have hqdiv : (q : ℝ) ≤ T ^ 2 / (p : ℝ) := (Nat.le_floor_iff' hq.ne_zero).mp hqFloor
      have hprodR : (p : ℝ) * (q : ℝ) ≤ T ^ 2 := (le_div_iff₀' hp0).mp hqdiv
      have hqU : (q : ℝ) ≤ U :=
        (le_mul_of_one_le_left (Nat.cast_nonneg q) hp1).trans
          (hprodR.trans hTU)
      have hpU : (p : ℝ) ≤ U := hpqR.le.trans hqU
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr
          ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor hpU, hp⟩,
            Nat.mem_primesLE.mpr ⟨Nat.le_floor hqU, hq⟩⟩,
          hpq, hAp, hAp.trans hpqR.le, ?_⟩
      simpa only [Nat.cast_mul] using hprodR
  change (∑ v ∈ S, (((v.1 * v.2 : ℕ) : ℝ))⁻¹) =
    ∑ p ∈ P, (p : ℝ)⁻¹ *
      ((∑ q ∈ Nat.primesLE ⌊T ^ 2 / (p : ℝ)⌋₊, (q : ℝ)⁻¹) -
        ∑ q ∈ Nat.primesLE p, (q : ℝ)⁻¹)
  rw [Finset.sum_finset_product S P Q hmem]
  apply Finset.sum_congr rfl
  intro p hpP
  obtain ⟨hpBelow, _hAp⟩ := Finset.mem_filter.mp hpP
  have hp : Nat.Prime p := Nat.prime_of_mem_primesBelow hpBelow
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hpT : (p : ℝ) < T :=
    Nat.lt_ceil.mp (Nat.lt_of_mem_primesBelow hpBelow)
  have hpsq : (p : ℝ) ^ 2 ≤ T ^ 2 := (sq_le_sq₀ hp0.le hT).mpr hpT.le
  have hpdiv : (p : ℝ) ≤ T ^ 2 / (p : ℝ) :=
    (le_div_iff₀ hp0).mpr (by simpa only [pow_two] using hpsq)
  have hsubset : Nat.primesLE p ⊆ Nat.primesLE ⌊T ^ 2 / (p : ℝ)⌋₊ :=
    Nat.primesLE_mono (Nat.le_floor hpdiv)
  have hsplit : (∑ q ∈ Q p, (q : ℝ)⁻¹) =
      (∑ q ∈ Nat.primesLE ⌊T ^ 2 / (p : ℝ)⌋₊, (q : ℝ)⁻¹) -
        ∑ q ∈ Nat.primesLE p, (q : ℝ)⁻¹ :=
    Finset.sum_sdiff_eq_sub (f := fun q : ℕ => (q : ℝ)⁻¹) hsubset
  calc
    (∑ q ∈ Q p, (((p * q : ℕ) : ℝ))⁻¹) =
        (p : ℝ)⁻¹ * ∑ q ∈ Q p, (q : ℝ)⁻¹ := by
      simp only [Nat.cast_mul, mul_inv_rev, mul_comm, Finset.mul_sum]
    _ = (p : ℝ)⁻¹ *
        ((∑ q ∈ Nat.primesLE ⌊T ^ 2 / (p : ℝ)⌋₊, (q : ℝ)⁻¹) -
          ∑ q ∈ Nat.primesLE p, (q : ℝ)⁻¹) := by rw [hsplit]

theorem marked_pair_cdf_difference {ξ l u : ℝ}
    (hξ : 0 < ξ) (hl : 2 * ξ ≤ l) (hlu : l ≤ u) :
    (∫ t in ξ..(u / 2), Real.log ((u - t) / t) / t) -
        (∫ t in ξ..(l / 2), Real.log ((l - t) / t) / t) =
      ∫ s in l..u, Real.log ((s - ξ) / ξ) / s := by
  let f : ℝ → ℝ := fun v => Real.log ((1 - v) / v) / v
  have hl0 : 0 < l := by linarith
  have hu0 : 0 < u := hl0.trans_le hlu
  have hξul : ξ / u ≤ ξ / l := by
    apply (div_le_div_iff₀ hu0 hl0).2
    exact mul_le_mul_of_nonneg_left hlu hξ.le
  have hlhalf : ξ / l ≤ (1 / 2 : ℝ) := by
    apply (div_le_iff₀ hl0).2
    linarith
  have hf : ContinuousOn f (Set.Icc (ξ / u) (1 / 2 : ℝ)) := by
    have hv0 (v : ℝ) (hv : v ∈ Set.Icc (ξ / u) (1 / 2 : ℝ)) :
        0 < v := (div_pos hξ hu0).trans_le hv.1
    have hquot : ContinuousOn (fun v : ℝ => (1 - v) / v)
        (Set.Icc (ξ / u) (1 / 2 : ℝ)) :=
      (continuousOn_const.sub continuousOn_id).div continuousOn_id
        (fun v hv => (hv0 v hv).ne')
    exact (hquot.log (fun v hv =>
      (div_pos (by linarith [hv.2]) (hv0 v hv)).ne')).div continuousOn_id
        (fun v hv => (hv0 v hv).ne')
  have hscale (s : ℝ) (hs : 2 * ξ ≤ s) :
      (∫ t in ξ..(s / 2), Real.log ((s - t) / t) / t) =
        ∫ v in (ξ / s)..(1 / 2 : ℝ), f v := by
    have hs0 : 0 < s := by linarith
    have hbound : ξ / s ≤ (1 / 2 : ℝ) := by
      apply (div_le_iff₀ hs0).2
      linarith
    let g : ℝ → ℝ := fun t => Real.log ((s - t) / t) / t
    have hleft : s * (ξ / s) = ξ := mul_div_cancel₀ ξ hs0.ne'
    have hright : s * (1 / 2 : ℝ) = s / 2 := by ring
    have hsub := intervalIntegral.smul_integral_comp_mul_left g s
      (a := ξ / s) (b := (1 / 2 : ℝ))
    rw [hleft, hright] at hsub
    change (∫ t in ξ..(s / 2), g t) = _
    rw [← hsub, ← intervalIntegral.integral_smul]
    apply intervalIntegral.integral_congr
    intro v hv
    rw [Set.uIcc_of_le hbound] at hv
    have hv0 : 0 < v := (div_pos hξ hs0).trans_le hv.1
    change s * (Real.log ((s - s * v) / (s * v)) / (s * v)) =
      Real.log ((1 - v) / v) / v
    have hratio : (s - s * v) / (s * v) = (1 - v) / v := by
      field_simp [hs0.ne', hv0.ne']
    rw [hratio]
    field_simp [hs0.ne', hv0.ne']
  have hpoint (s : ℝ) (hs : s ∈ Set.uIcc l u) :
      0 < s ∧ ξ / u ≤ ξ / s ∧ ξ / s ≤ (1 / 2 : ℝ) := by
    rw [Set.uIcc_of_le hlu] at hs
    have hs0 : 0 < s := hl0.trans_le hs.1
    refine ⟨hs0, ?_, ?_⟩
    · apply (div_le_div_iff₀ hu0 hs0).2
      exact mul_le_mul_of_nonneg_left hs.2 hξ.le
    · apply (div_le_iff₀ hs0).2
      linarith [hs.1]
  have hder (s : ℝ) (hs : s ∈ Set.uIcc l u) :
      HasDerivAt (fun y : ℝ => ξ / y) (-ξ / s ^ 2) s := by
    simpa only [zero_mul, mul_one, zero_sub] using
      (hasDerivAt_const s ξ).fun_div (hasDerivAt_id' s) (hpoint s hs).1.ne'
  have hdercont : ContinuousOn (fun s : ℝ => -ξ / s ^ 2) (Set.uIcc l u) :=
    continuousOn_const.div (continuousOn_id.pow 2)
      (fun s hs => pow_ne_zero 2 (hpoint s hs).1.ne')
  have himage : ContinuousOn f ((fun s : ℝ => ξ / s) '' Set.uIcc l u) := by
    apply hf.mono
    rintro v ⟨s, hs, rfl⟩
    exact ⟨(hpoint s hs).2.1, (hpoint s hs).2.2⟩
  have hsub := intervalIntegral.integral_comp_mul_deriv' hder hdercont himage
  have hchange :
      (∫ s in l..u, -(Real.log ((s - ξ) / ξ) / s)) =
        ∫ v in (ξ / l)..(ξ / u), f v := by
    rw [← hsub]
    apply intervalIntegral.integral_congr
    intro s hs
    have hs0 := (hpoint s hs).1
    change -(Real.log ((s - ξ) / ξ) / s) =
      (Real.log ((1 - ξ / s) / (ξ / s)) / (ξ / s)) * (-ξ / s ^ 2)
    have hratio : (1 - ξ / s) / (ξ / s) = (s - ξ) / ξ := by
      field_simp [hξ.ne', hs0.ne']
    rw [hratio]
    field_simp [hξ.ne', hs0.ne']
  have hreverse : (∫ v in (ξ / u)..(ξ / l), f v) =
      ∫ s in l..u, Real.log ((s - ξ) / ξ) / s := by
    rw [intervalIntegral.integral_symm (ξ / l) (ξ / u), ← hchange,
      intervalIntegral.integral_neg, neg_neg]
  have hfl : IntervalIntegrable f MeasureTheory.volume (ξ / l) (1 / 2 : ℝ) :=
    ContinuousOn.intervalIntegrable_of_Icc hlhalf
      (hf.mono (Set.Icc_subset_Icc hξul le_rfl))
  have hful : IntervalIntegrable f MeasureTheory.volume (ξ / u) (ξ / l) :=
    ContinuousOn.intervalIntegrable_of_Icc hξul
      (hf.mono (Set.Icc_subset_Icc le_rfl hlhalf))
  rw [hscale u (hl.trans hlu), hscale l hl]
  calc
    _ = ∫ v in (ξ / u)..(ξ / l), f v :=
      sub_eq_iff_eq_add.mpr
        (intervalIntegral.integral_add_adjacent_intervals hful hfl).symm
    _ = _ := hreverse

theorem marked_pair_inner_prefix_error (ξ : ℝ) (hξ : 0 < ξ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x s p : ℝ,
      1 < x → 2 ≤ x ^ ξ → 2 * ξ ≤ s →
      x ^ ξ ≤ p → p ≤ x ^ (s / 2) →
      |((∑ q ∈ Nat.primesLE ⌊x ^ s / p⌋₊, (q : ℝ)⁻¹) -
          ∑ q ∈ Nat.primesLE ⌊p⌋₊, (q : ℝ)⁻¹) -
        Real.log ((s - Real.logb x p) / Real.logb x p)| ≤
        2 * C / (ξ * Real.log x) := by
  obtain ⟨M, C, hC, hbound⟩ := exists_prime_reciprocal_loglog_constant
  refine ⟨C, hC, fun x s p hx hA hs hpA hpB => ?_⟩
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hL : 0 < Real.log x := Real.log_pos hx
  have hAp : 0 < x ^ ξ := Real.rpow_pos_of_pos hx0 ξ
  have hp0 : 0 < p := hAp.trans_le hpA
  have hB0 : 0 < x ^ s / p := div_pos (Real.rpow_pos_of_pos hx0 s) hp0
  have hp2 : 2 ≤ p := hA.trans hpA
  have htlo : ξ ≤ Real.logb x p := (Real.le_logb_iff_rpow_le hx hp0).2 hpA
  have hthi : Real.logb x p ≤ s / 2 := (Real.logb_le_iff_le_rpow hx hp0).2 hpB
  have ht0 : 0 < Real.logb x p := hξ.trans_le htlo
  have hst : 0 < s - Real.logb x p := by linarith
  have hlogp : Real.log p = Real.logb x p * Real.log x := by
    simpa only [Real.logb] using (div_mul_cancel₀ (Real.log p) hL.ne').symm
  have hlogB : Real.log (x ^ s / p) = (s - Real.logb x p) * Real.log x := by
    rw [Real.log_div (Real.rpow_pos_of_pos hx0 s).ne' hp0.ne',
      Real.log_rpow hx0, hlogp]
    ring
  have hAB : x ^ ξ ≤ x ^ s / p := by
    apply (Real.log_le_log_iff hAp hB0).mp
    rw [Real.log_rpow hx0, hlogB]
    exact mul_le_mul_of_nonneg_right (by linarith) hL.le
  have hmain : Real.log (Real.log (x ^ s / p)) - Real.log (Real.log p) =
      Real.log ((s - Real.logb x p) / Real.logb x p) := by
    rw [hlogB, hlogp, Real.log_mul hst.ne' hL.ne',
      Real.log_mul ht0.ne' hL.ne', Real.log_div hst.ne' ht0.ne']
    ring
  have hscale (y : ℝ) (hy : x ^ ξ ≤ y) :
      C / Real.log y ≤ C / (ξ * Real.log x) := by
    apply div_le_div_of_nonneg_left hC.le (mul_pos hξ hL)
    simpa only [Real.log_rpow hx0] using Real.log_le_log hAp hy
  calc
    _ = |((∑ q ∈ Nat.primesLE ⌊x ^ s / p⌋₊, (q : ℝ)⁻¹) -
          Real.log (Real.log (x ^ s / p)) - M) -
        ((∑ q ∈ Nat.primesLE ⌊p⌋₊, (q : ℝ)⁻¹) - Real.log (Real.log p) - M)| := by
      rw [← hmain]
      congr 1
      ring
    _ ≤ C / Real.log (x ^ s / p) + C / Real.log p :=
      (abs_sub _ _).trans (add_le_add (hbound _ (hA.trans hAB)) (hbound _ hp2))
    _ ≤ C / (ξ * Real.log x) + C / (ξ * Real.log x) :=
      (add_le_add) (hscale _ hAB) (hscale _ hpA)
    _ = _ := by ring

theorem unordered_prime_pair_cumulative_tendsto
    (ξ a s : ℝ) (hξ : 0 < ξ) (hs : 2 * ξ ≤ s) (hsa : s ≤ a) :
    Tendsto
      (fun x : ℝ =>
        ∑ v ∈ ((Nat.primesLE ⌊x ^ a⌋₊) ×ˢ (Nat.primesLE ⌊x ^ a⌋₊)).filter
            (fun v => v.1 < v.2 ∧ x ^ ξ ≤ (v.1 : ℝ) ∧ x ^ ξ ≤ (v.2 : ℝ) ∧
              ((v.1 * v.2 : ℕ) : ℝ) ≤ x ^ s),
          (((v.1 * v.2 : ℕ) : ℝ))⁻¹)
      atTop (nhds (∫ t in ξ..(s / 2), Real.log ((s - t) / t) / t)) := by
  classical
  let P : ℝ → Finset ℕ := fun x =>
    (Nat.primesBelow (Nat.ceil (x ^ (s / 2)))).filter (fun p : ℕ => x ^ ξ ≤ (p : ℝ))
  let f : ℝ → ℝ := fun t => Real.log ((s - t) / t)
  let fp : ℝ → ℝ := fun t => -(s / (t * (s - t)))
  let S : ℝ → ℝ := fun x => ∑ p ∈ P x, (p : ℝ)⁻¹ *
    ((∑ q ∈ Nat.primesLE ⌊x ^ s / (p : ℝ)⌋₊, (q : ℝ)⁻¹) -
      ∑ q ∈ Nat.primesLE p, (q : ℝ)⁻¹)
  let V : ℝ → ℝ := fun x => ∑ p ∈ P x, f (Real.logb x (p : ℝ)) / (p : ℝ)
  have hξs : ξ ≤ s / 2 := by linarith
  have hden (t : ℝ) (ht : t ∈ Set.Icc ξ (s / 2)) : 0 < t ∧ 0 < s - t := by
    constructor <;> linarith [ht.1, ht.2]
  have hf : ∀ t ∈ Set.Icc ξ (s / 2), HasDerivAt f (fp t) t := by
    intro t ht
    obtain ⟨ht0, hst⟩ := hden t ht
    have hd := (((hasDerivAt_id t).const_sub s).div (hasDerivAt_id t) ht0.ne').log
      (div_ne_zero hst.ne' ht0.ne')
    simp only [Pi.div_apply, id_eq] at hd
    convert hd using 1
    dsimp only [fp]
    field_simp [ht0.ne', hst.ne']
    ring
  have hfp : ContinuousOn fp (Set.Icc ξ (s / 2)) := by
    apply ContinuousOn.neg
    apply continuousOn_const.div (continuousOn_id.mul (continuousOn_const.sub continuousOn_id))
    intro t ht
    exact mul_ne_zero (hden t ht).1.ne' (hden t ht).2.ne'
  have hV : Tendsto V atTop (nhds (∫ t in ξ..(s / 2), f t / t)) :=
    prime_band_logarithmic_weight_tendsto ξ (s / 2) hξ hξs f fp hf hfp
  obtain ⟨C, hC, hinner⟩ := marked_pair_inner_prefix_error ξ hξ
  obtain ⟨H, _, hband⟩ := eventually_prime_reciprocal_band_bounded ξ (s / 2) hξ hξs
  have herror : Tendsto (fun x : ℝ => S x - V x) atTop (nhds 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    apply squeeze_zero' (g := fun x : ℝ => (2 * C * H / ξ) / Real.log x)
      (Eventually.of_forall (fun _ => abs_nonneg _))
    · filter_upwards [eventually_gt_atTop (1 : ℝ),
        (tendsto_rpow_atTop hξ).eventually_ge_atTop 2, hband] with x hx hA hHx
      have hL : 0 < Real.log x := Real.log_pos hx
      have hP (p : ℕ) (hp : p ∈ P x) :
          p.Prime ∧ x ^ ξ ≤ (p : ℝ) ∧ (p : ℝ) < x ^ (s / 2) := by
        obtain ⟨hp', hpA⟩ := Finset.mem_filter.mp hp
        exact ⟨Nat.prime_of_mem_primesBelow hp', hpA,
          Nat.lt_ceil.mp (Nat.mem_primesBelow.mp hp').1⟩
      have hPH : (∑ p ∈ P x, (p : ℝ)⁻¹) ≤ H := by
        apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)) hHx
        intro p hp
        obtain ⟨hpp, hpA, hpB⟩ := hP p hp
        exact Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr
          ⟨Nat.le_floor hpB.le, hpp⟩, hpA⟩
      calc
        |S x - V x| = |∑ p ∈ P x,
            (p : ℝ)⁻¹ * (((∑ q ∈ Nat.primesLE ⌊x ^ s / (p : ℝ)⌋₊, (q : ℝ)⁻¹) -
              ∑ q ∈ Nat.primesLE p, (q : ℝ)⁻¹) - f (Real.logb x (p : ℝ)))| := by
          dsimp only [S, V]
          rw [← Finset.sum_sub_distrib]
          congr 1
          apply Finset.sum_congr rfl
          intro p _
          ring
        _ ≤ ∑ p ∈ P x, (p : ℝ)⁻¹ * (2 * C / (ξ * Real.log x)) := by
          apply (Finset.abs_sum_le_sum_abs _ _).trans
          apply Finset.sum_le_sum
          intro p hp
          obtain ⟨_, hpA, hpB⟩ := hP p hp
          rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg p))]
          apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg p))
          simpa only [Nat.floor_natCast, f] using
            hinner x s (p : ℝ) hx hA hs hpA hpB.le
        _ = (∑ p ∈ P x, (p : ℝ)⁻¹) * (2 * C / (ξ * Real.log x)) :=
          (Finset.sum_mul ..).symm
        _ ≤ H * (2 * C / (ξ * Real.log x)) :=
          mul_le_mul_of_nonneg_right hPH (by positivity)
        _ = _ := by ring
    · exact Real.tendsto_log_atTop.const_div_atTop _
  have hS : Tendsto S atTop (nhds (∫ t in ξ..(s / 2), f t / t)) := by
    simpa only [sub_add_cancel, zero_add] using herror.add hV
  apply hS.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hsq : (x ^ (s / 2)) ^ (2 : ℕ) = x ^ s := by
    rw [← Real.rpow_mul_natCast hx0.le]
    congr 1
    norm_num
  have heq := unordered_prime_pair_sum_prefix (x ^ ξ) (x ^ (s / 2)) (x ^ a)
    (Real.rpow_nonneg hx0.le _) (by rw [hsq]; exact Real.rpow_le_rpow_of_exponent_le hx.le hsa)
  simpa only [hsq, S, P] using heq.symm

theorem markedPrimePairBin_harmonic_tendsto
    (l u : ℝ)
    (hl : 2 * ((9519 : ℝ) / 50000) ≤ l)
    (hlu : l < u) (hu : u ≤ (40481 : ℝ) / 100000) :
    Tendsto
      (fun x : ℝ =>
        ∑ v ∈ markedPrimePairBin x ((9519 : ℝ) / 50000)
            ((40481 : ℝ) / 100000) l u,
          (((v.1 * v.2 : ℕ) : ℝ))⁻¹)
      atTop
      (nhds (∫ s in l..u,
        Real.log ((s - (9519 : ℝ) / 50000) / ((9519 : ℝ) / 50000)) / s)) := by
  classical
  let ξ : ℝ := 9519 / 50000
  let a : ℝ := 40481 / 100000
  let P : ℝ → Finset ℕ := fun x => Nat.primesLE ⌊x ^ a⌋₊
  let C : ℝ → ℝ → Finset (ℕ × ℕ) := fun x s =>
    ((P x) ×ˢ (P x)).filter (fun v =>
      v.1 < v.2 ∧ x ^ ξ ≤ (v.1 : ℝ) ∧ x ^ ξ ≤ (v.2 : ℝ) ∧
        ((v.1 * v.2 : ℕ) : ℝ) ≤ x ^ s)
  let w : ℕ × ℕ → ℝ := fun v => (((v.1 * v.2 : ℕ) : ℝ))⁻¹
  let B : ℝ → ℝ := fun x => ∑ v ∈ markedPrimePairBin x ξ a l u, w v
  let D : ℝ → ℝ := fun x => (∑ v ∈ C x u, w v) - ∑ v ∈ C x l, w v
  have hξ : 0 < ξ := by norm_num [ξ]
  have ha : 0 < a := by norm_num [a]
  have hCu := unordered_prime_pair_cumulative_tendsto ξ a u hξ (hl.trans hlu.le) hu
  have hCl := unordered_prime_pair_cumulative_tendsto ξ a l hξ hl (hlu.le.trans hu)
  have hD : Tendsto D atTop (nhds ((∫ t in ξ..(u / 2), Real.log ((u - t) / t) / t) -
      ∫ t in ξ..(l / 2), Real.log ((l - t) / t) / t)) := hCu.sub hCl
  have herror : Tendsto (fun x : ℝ => B x - D x) atTop (nhds 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    apply squeeze_zero' (g := fun x : ℝ => (x ^ a)⁻¹)
      (Eventually.of_forall (fun _ => abs_nonneg _))
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      have hx0 : 0 < x := zero_lt_one.trans hx
      have hsub : C x l ⊆ C x u := by
        intro v hv
        obtain ⟨hvP, hlt, hp, hq, hpq⟩ := Finset.mem_filter.mp hv
        exact Finset.mem_filter.mpr ⟨hvP, hlt, hp, hq,
          hpq.trans (Real.rpow_le_rpow_of_exponent_le hx.le hlu.le)⟩
      let Q : Finset (ℕ × ℕ) := C x u \ C x l
      let E : Finset (ℕ × ℕ) := Q.filter (fun v => ¬ ((v.1 * v.2 : ℕ) : ℝ) < x ^ a)
      have hQ (v : ℕ × ℕ) (hv : v ∈ Q) :
          v ∈ (P x) ×ˢ (P x) ∧ v.1 < v.2 ∧
            x ^ ξ ≤ (v.1 : ℝ) ∧ x ^ ξ ≤ (v.2 : ℝ) ∧
            x ^ l < ((v.1 * v.2 : ℕ) : ℝ) ∧
            ((v.1 * v.2 : ℕ) : ℝ) ≤ x ^ u := by
        obtain ⟨hvu, hvl⟩ := Finset.mem_sdiff.mp hv
        obtain ⟨hvP, hlt, hp, hq, hpq⟩ := Finset.mem_filter.mp hvu
        refine ⟨hvP, hlt, hp, hq, ?_, hpq⟩
        by_contra! he
        exact hvl (Finset.mem_filter.mpr ⟨hvP, hlt, hp, hq, he⟩)
      have hbin : markedPrimePairBin x ξ a l u =
          Q.filter (fun v => ((v.1 * v.2 : ℕ) : ℝ) < x ^ a) := by
        ext v
        by_cases hvP : v ∈ (P x) ×ˢ (P x)
        · have hp : v.1.Prime := Nat.prime_of_mem_primesLE (Finset.mem_product.mp hvP).1
          have hq : v.2.Prime := Nat.prime_of_mem_primesLE (Finset.mem_product.mp hvP).2
          have hpq0 : 0 < ((v.1 * v.2 : ℕ) : ℝ) := by
            exact_mod_cast mul_pos hp.pos hq.pos
          simp only [markedPrimePairBin, Q, C, P, Finset.mem_filter,
            Finset.mem_sdiff, ← Real.logb_le_iff_le_rpow hx hpq0, not_and, not_le]
          tauto
        · simp only [markedPrimePairBin, Q, C, P, Finset.mem_filter, Finset.mem_sdiff] at *
          tauto
      have hEvalue (v : ℕ × ℕ) (hv : v ∈ E) :
          ((v.1 * v.2 : ℕ) : ℝ) = x ^ a := by
        obtain ⟨hvQ, hvnot⟩ := Finset.mem_filter.mp hv
        exact le_antisymm ((hQ v hvQ).2.2.2.2.2.trans
          (Real.rpow_le_rpow_of_exponent_le hx.le hu)) (le_of_not_gt hvnot)
      have hEcard : E.card ≤ 1 := by
        apply Finset.card_le_one.mpr
        intro v hv z hz
        have hvQ := hQ v (Finset.mem_filter.mp hv).1
        have hzQ := hQ z (Finset.mem_filter.mp hz).1
        have hvp : v.1.Prime := Nat.prime_of_mem_primesLE (Finset.mem_product.mp hvQ.1).1
        have hzp : z.1.Prime := Nat.prime_of_mem_primesLE (Finset.mem_product.mp hzQ.1).1
        have hzq : z.2.Prime := Nat.prime_of_mem_primesLE (Finset.mem_product.mp hzQ.1).2
        have he : v.1 * v.2 = z.1 * z.2 := by
          exact_mod_cast (hEvalue v hv).trans (hEvalue z hz).symm
        have hvq : v.2.Prime := Nat.prime_of_mem_primesLE (Finset.mem_product.mp hvQ.1).2
        have hperm : List.Perm [v.1, v.2] [z.1, z.2] :=
          gap186PermOfProdEqProd (by simpa using he)
            (by simpa using And.intro hvp.prime hvq.prime)
            (by simpa using And.intro hzp.prime hzq.prime)
        have hlist : [v.1, v.2] = [z.1, z.2] :=
          List.Perm.eq_of_pairwise' (r := (· ≤ ·))
            (List.pairwise_pair.mpr hvQ.2.1.le) (List.pairwise_pair.mpr hzQ.2.1.le) hperm
        have hp : v.1 = z.1 ∧ v.2 = z.2 := by simpa using hlist
        exact Prod.ext hp.1 hp.2
      have hEsum : (∑ v ∈ E, w v) ≤ (x ^ a)⁻¹ := by
        apply (Finset.sum_le_card_nsmul E w ((x ^ a)⁻¹)
          (fun v hv => (congrArg Inv.inv (hEvalue v hv)).le)).trans
        simpa only [one_nsmul] using
          nsmul_le_nsmul_left (inv_nonneg.mpr (Real.rpow_nonneg hx0.le a)) hEcard
      have hsplit : B x + (∑ v ∈ E, w v) = D x := by
        dsimp only [B, D]
        rw [hbin]
        change (∑ v ∈ Q.filter (fun v => ((v.1 * v.2 : ℕ) : ℝ) < x ^ a), w v) +
          (∑ v ∈ Q.filter (fun v => ¬ ((v.1 * v.2 : ℕ) : ℝ) < x ^ a), w v) = _
        rw [Finset.sum_filter_add_sum_filter_not]
        exact Finset.sum_sdiff_eq_sub hsub
      have hnonneg : 0 ≤ ∑ v ∈ E, w v :=
        Finset.sum_nonneg (fun v _ => inv_nonneg.mpr (Nat.cast_nonneg _))
      have heq : B x - D x = -(∑ v ∈ E, w v) := by linarith
      rw [heq, abs_neg, abs_of_nonneg hnonneg]
      exact hEsum
    · exact (tendsto_rpow_atTop ha).inv_tendsto_atTop
  have hlim := herror.add hD
  rw [marked_pair_cdf_difference hξ hl hlu.le] at hlim
  simpa only [sub_add_cancel, zero_add, B, w, ξ, a] using hlim

end PrimeGap186

namespace MeasureTheory

theorem finiteMeasure_probability_ext_of_laplace_functional
    (P Q : Measure (FiniteMeasure ℝ))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hL : ∀ h : ℝ → ℝ≥0∞, Measurable h →
      (∫⁻ μ, EReal.exp (-((∫⁻ u, h u ∂(μ : Measure ℝ)) : EReal)) ∂P) =
        ∫⁻ μ, EReal.exp (-((∫⁻ u, h u ∂(μ : Measure ℝ)) : EReal)) ∂Q) :
    P = Q := by
  classical
  have heval (s : Set ℝ) (hs : MeasurableSet s) :
      Measurable (fun μ : FiniteMeasure ℝ => μ s) :=
    ((Measure.measurable_coe hs).comp measurable_subtype_coe).ennreal_toNNReal
  have hfinite (d : ℕ) (s : Fin d → Set ℝ) (hs : ∀ j, MeasurableSet (s j)) :
      Measure.map (fun μ : FiniteMeasure ℝ => fun j => μ (s j)) P =
        Measure.map (fun μ : FiniteMeasure ℝ => fun j => μ (s j)) Q := by
    let E := Fin d → ℝ≥0
    let f : FiniteMeasure ℝ → E := fun μ j => μ (s j)
    have hf : Measurable f := Measurable.of_eval fun j => heval (s j) (hs j)
    let P' : ProbabilityMeasure E :=
      ⟨Measure.map f P, inferInstance⟩
    let Q' : ProbabilityMeasure E :=
      ⟨Measure.map f Q, inferInstance⟩
    have htransform (t : Fin d → ℝ≥0) :
        (∫ v, Real.exp (-(∑ j, (t j : ℝ) * (v j : ℝ))) ∂(P' : Measure E)) =
          ∫ v, Real.exp (-(∑ j, (t j : ℝ) * (v j : ℝ))) ∂(Q' : Measure E) := by
      let h : ℝ → ℝ≥0∞ := fun u =>
        ∑ j, (s j).indicator (fun _ => (t j : ℝ≥0∞)) u
      have hh : Measurable h :=
        Finset.measurable_fun_sum _ fun j _ => measurable_const.indicator (hs j)
      have hnonneg (μ : FiniteMeasure ℝ) :
          0 ≤ ∑ j, (t j : ℝ) * (μ (s j) : ℝ) :=
        Finset.sum_nonneg fun j _ => mul_nonneg (t j).coe_nonneg (μ (s j)).coe_nonneg
      have hinner (μ : FiniteMeasure ℝ) :
          (∫⁻ u, h u ∂(μ : Measure ℝ)) =
            ENNReal.ofReal (∑ j, (t j : ℝ) * (μ (s j) : ℝ)) := by
        dsimp only [h]
        rw [lintegral_finsetSum _ (fun j _ => measurable_const.indicator (hs j)),
          ENNReal.ofReal_sum_of_nonneg
            (fun j _ => mul_nonneg (t j).coe_nonneg (μ (s j)).coe_nonneg)]
        apply Finset.sum_congr rfl
        intro j _
        rw [lintegral_indicator_const (hs j), ENNReal.ofReal_mul (t j).coe_nonneg,
          ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal,
          FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
      have hexp (μ : FiniteMeasure ℝ) :
          EReal.exp (-((∫⁻ u, h u ∂(μ : Measure ℝ)) : EReal)) =
            ENNReal.ofReal (Real.exp (-(∑ j, (t j : ℝ) * (μ (s j) : ℝ)))) := by
        rw [hinner, ← EReal.coe_ennreal_toReal ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal (hnonneg μ), ← EReal.coe_neg, EReal.exp_coe]
      have hLaplace := hL h hh
      simp only [hexp] at hLaplace
      have hc : Continuous (fun v : E =>
          Real.exp (-(∑ j, (t j : ℝ) * (v j : ℝ)))) := by fun_prop
      have hm : Measurable (fun μ : FiniteMeasure ℝ =>
          Real.exp (-(∑ j, (t j : ℝ) * (f μ j : ℝ)))) := hc.measurable.comp hf
      change (∫ v, Real.exp (-(∑ j, (t j : ℝ) * (v j : ℝ))) ∂Measure.map f P) =
        ∫ v, Real.exp (-(∑ j, (t j : ℝ) * (v j : ℝ))) ∂Measure.map f Q
      rw [integral_map hf.aemeasurable hc.aestronglyMeasurable,
        integral_map hf.aemeasurable hc.aestronglyMeasurable,
        integral_eq_lintegral_of_nonneg_ae
          (ae_of_all _ fun _ => (Real.exp_pos _).le) hm.aestronglyMeasurable,
        integral_eq_lintegral_of_nonneg_ae
          (ae_of_all _ fun _ => (Real.exp_pos _).le) hm.aestronglyMeasurable]
      exact congrArg ENNReal.toReal hLaplace
    have hlim : Tendsto (fun _ : ℕ => P') atTop (𝓝 Q') := by
      apply tendsto_of_tight_of_joint_nonnegative_laplace
      · simpa only [Set.range_const] using
          (isTightMeasureSet_singleton (μ := (P' : Measure E)))
      · intro t
        exact tendsto_const_nhds.congr (fun _ => (htransform t).symm)
    exact congrArg (fun η : ProbabilityMeasure E => (η : Measure E))
      (tendsto_nhds_unique tendsto_const_nhds hlim)
  let I := {s : Set ℝ // MeasurableSet s}
  let ev : FiniteMeasure ℝ → I → ℝ≥0 := fun μ s => μ s.val
  have hev : Measurable ev := Measurable.of_eval fun s => heval s.val s.property
  have hrestrict (J : Finset I) :
      (Measure.map ev P).map J.restrict = (Measure.map ev Q).map J.restrict := by
    let e : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
    let s : Fin (Fintype.card J) → Set ℝ := fun j => (e j).val.val
    have hs (j : Fin (Fintype.card J)) : MeasurableSet (s j) := (e j).val.property
    let f : FiniteMeasure ℝ → Fin (Fintype.card J) → ℝ≥0 := fun μ j => μ (s j)
    let g : (Fin (Fintype.card J) → ℝ≥0) → J → ℝ≥0 := fun v j => v (e.symm j)
    have hf : Measurable f := Measurable.of_eval fun j => heval (s j) (hs j)
    have hg : Measurable g := Measurable.of_eval fun j => measurable_pi_apply (e.symm j)
    have heq := congrArg (Measure.map g) (hfinite (Fintype.card J) s hs)
    change Measure.map g (Measure.map f P) = Measure.map g (Measure.map f Q) at heq
    rw [Measure.map_map hg hf, Measure.map_map hg hf] at heq
    have hcomp : g ∘ f = J.restrict ∘ ev := by
      funext μ j
      simp only [Function.comp_apply, g, f, s, ev, Finset.restrict_def,
        Equiv.apply_symm_apply]
    rw [hcomp] at heq
    simpa only [Measure.map_map
      (J.measurable_restrict (X := fun _ : I => ℝ≥0)) hev] using heq
  have hmap : Measure.map ev P = Measure.map ev Q :=
    IsProjectiveLimit.unique
      (P := fun J : Finset I => (Measure.map ev P).map J.restrict)
      (fun _ => rfl) (fun J => (hrestrict J).symm)
  let m : MeasurableSpace (FiniteMeasure ℝ) := inferInstance
  let mE : MeasurableSpace (I → ℝ≥0) := inferInstance
  have hgenerate : m = mE.comap ev := by
    apply le_antisymm
    · have hev' : @Measurable (FiniteMeasure ℝ) (I → ℝ≥0) (mE.comap ev) mE ev :=
        Measurable.of_comap_le le_rfl
      have hcoe : @Measurable (FiniteMeasure ℝ) (Measure ℝ) (mE.comap ev)
          inferInstance (fun μ => (μ : Measure ℝ)) := by
        apply Measure.measurable_of_measurable_coe
        intro s hs
        have ht := ((measurable_pi_apply (⟨s, hs⟩ : I)).comp hev').coe_nnreal_ennreal
        simpa only [Function.comp_apply, ev,
          FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure] using ht
      have hid : @Measurable (FiniteMeasure ℝ) (FiniteMeasure ℝ) (mE.comap ev) m id :=
        hcoe.subtype_mk
      simpa only [MeasurableSpace.comap_id] using hid.comap_le
    · exact hev.comap_le
  apply Measure.ext
  intro s hs
  have hs' : MeasurableSet[mE.comap ev] s := by
    rw [← hgenerate]
    exact hs
  obtain ⟨t, ht, hts⟩ := MeasurableSpace.measurableSet_comap.mp hs'
  rw [← hts, ← Measure.map_apply hev ht, ← Measure.map_apply hev ht]
  exact congrArg (fun η : Measure (I → ℝ≥0) => η t) hmap

end MeasureTheory

namespace PrimeGap186

theorem fragmentLaw_full_configuration_cap_restriction
    (κ c : ℝ) (hc : 0 < c) (hcκ : c ≤ κ) :
    MeasurableSet
      {μ : FiniteMeasure ℝ | (μ : Measure ℝ) (Set.Ioi c) = 0} ∧
      ((ENNReal.ofReal (Real.exp Real.eulerMascheroniConstant * κ) •
        fragmentLaw κ).restrict
          {μ : FiniteMeasure ℝ | (μ : Measure ℝ) (Set.Ioi c) = 0}) =
        ENNReal.ofReal (Real.exp Real.eulerMascheroniConstant * c) •
          fragmentLaw c := by
  have hκ : 0 < κ := hc.trans_le hcκ
  let C : Set (FiniteMeasure ℝ) :=
    {μ : FiniteMeasure ℝ | (μ : Measure ℝ) (Set.Ioi c) = 0}
  have hC : MeasurableSet C :=
    measurableSet_eq_fun
      ((Measure.measurable_coe measurableSet_Ioi).comp measurable_subtype_coe)
      measurable_const
  let P : Measure (FiniteMeasure ℝ) := (fragmentLaw κ).restrict C
  let a : ℝ≥0∞ := ENNReal.ofReal (c / κ)
  have ha0 : a ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr (div_pos hc hκ))
  have hatop : a ≠ ∞ := ENNReal.ofReal_ne_top
  have : IsProbabilityMeasure (fragmentLaw c) := ⟨by
    simpa using lintegral_exp_neg_fragmentLaw c (fun _ => 0) measurable_const⟩
  have hPmass : P Set.univ = a := by
    simpa [P, C, a] using
      lintegral_exp_neg_fragmentLaw_restrict_cap κ c hc hcκ
        (fun _ => 0) measurable_const
  let N : Measure (FiniteMeasure ℝ) := a⁻¹ • P
  have : IsProbabilityMeasure N := ⟨by
    change (a⁻¹ • P) Set.univ = 1
    rw [smul_apply, smul_eq_mul, hPmass,
      ENNReal.inv_mul_cancel ha0 hatop]⟩
  have heq : N = fragmentLaw c := by
    apply MeasureTheory.finiteMeasure_probability_ext_of_laplace_functional
    intro h hh
    have hL := lintegral_exp_neg_fragmentLaw_restrict_cap κ c hc hcκ h hh
    change _ = a * _ at hL
    simpa only [N, P, C, lintegral_smul_measure, smul_eq_mul,
      ENNReal.inv_mul_cancel_left ha0 hatop] using
      congrArg (fun t : ℝ≥0∞ => a⁻¹ * t) hL
  have hscaled : P = a • fragmentLaw c := by
    simpa only [N, smul_smul, ENNReal.mul_inv_cancel ha0 hatop, one_smul] using
      congrArg (fun η : Measure (FiniteMeasure ℝ) => a • η) heq
  have hcoefficient :
      ENNReal.ofReal (Real.exp Real.eulerMascheroniConstant * κ) * a =
        ENNReal.ofReal (Real.exp Real.eulerMascheroniConstant * c) := by
    dsimp only [a]
    rw [← ENNReal.ofReal_mul
      (mul_nonneg (Real.exp_pos Real.eulerMascheroniConstant).le hκ.le)]
    congr 1
    rw [mul_assoc, mul_div_cancel₀ _ hκ.ne']
  refine ⟨hC, ?_⟩
  rw [Measure.restrict_smul]
  change ENNReal.ofReal (Real.exp Real.eulerMascheroniConstant * κ) • P = _
  rw [hscaled, smul_smul, hcoefficient]

section
open Complex

theorem rpow_neg_half_le_modulus_rpow_neg
    {D L q : ℝ} (hD : 0 < D) (hL : 1 ≤ L)
    (hq : 1 ≤ q) (hqL : q ≤ L ^ D) :
    L ^ (-(1 / 2 : ℝ)) ≤ q ^ (-(2 * D)⁻¹) := by
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have hqpos : 0 < q := zero_lt_one.trans_le hq
  have hexponent : D * (-(2 * D)⁻¹) = -(1 / 2 : ℝ) := by
    field_simp
  calc
    L ^ (-(1 / 2 : ℝ)) = (L ^ D) ^ (-(2 * D)⁻¹) := by
      rw [← Real.rpow_mul hLpos.le, hexponent]
    _ ≤ q ^ (-(2 * D)⁻¹) := by
      apply Real.rpow_le_rpow_of_nonpos hqpos hqL
      exact neg_nonpos.mpr (inv_nonneg.mpr (mul_nonneg (by norm_num) hD.le))

theorem exceptionalZeroPower_lt_exp_neg_sqrtLog
    {D c x q beta : ℝ} (hD : 0 < D) (hc : 0 < c)
    (hx : 0 < x) (hxlog : 1 ≤ Real.log x)
    (hq : 1 ≤ q) (hqlog : q ≤ Real.log x ^ D)
    (hbeta : beta < 1 - c * q ^ (-(2 * D)⁻¹)) :
    x ^ beta < x * Real.exp (-c * Real.sqrt (Real.log x)) := by
  let L := Real.log x
  have hLpos : 0 < L := zero_lt_one.trans_le hxlog
  have hinvPower : L ^ (-(1 / 2 : ℝ)) ≤ q ^ (-(2 * D)⁻¹) :=
    rpow_neg_half_le_modulus_rpow_neg hD hxlog hq hqlog
  have hscaled : c * L ^ (-(1 / 2 : ℝ)) ≤ c * q ^ (-(2 * D)⁻¹) :=
    mul_le_mul_of_nonneg_left hinvPower hc.le
  have hgap : beta < 1 - c * L ^ (-(1 / 2 : ℝ)) := by
    linarith
  have hhalf : L * L ^ (-(1 / 2 : ℝ)) = Real.sqrt L := by
    rw [Real.sqrt_eq_rpow]
    nth_rw 1 [← Real.rpow_one L]
    rw [← Real.rpow_add hLpos]
    norm_num
  have hlogGap : L * beta < L - c * Real.sqrt L := by
    calc
      L * beta < L * (1 - c * L ^ (-(1 / 2 : ℝ))) :=
        mul_lt_mul_of_pos_left hgap hLpos
      _ = L - c * Real.sqrt L := by
        rw [mul_sub, mul_one, mul_left_comm L c, hhalf]
  rw [Real.rpow_def_of_pos hx, ← Real.exp_log hx, ← Real.exp_add]
  rw [Real.exp_lt_exp]
  simpa [L, sub_eq_add_neg] using hlogGap

theorem half_lt_re_of_near_one_scale
    {M q : ℕ} [NeZero q] {rho : ℂ} (hM : 2 ≤ M)
    (hnear : 1 - 1 / ((M : ℝ) ^ 2 *
      Real.log ((q : ℝ) * (|rho.im| + 2))) ≤ rho.re) :
    (1 / 2 : ℝ) < rho.re := by
  let L : ℝ := Real.log ((q : ℝ) * (|rho.im| + 2))
  have hlog : (1 / 2 : ℝ) < L := by
    have hhalf : (1 / 2 : ℝ) < Real.log 2 :=
      (by norm_num : (1 / 2 : ℝ) < 0.6931471803).trans
        Real.log_two_gt_d9
    exact hhalf.trans_le
      (Real.log_le_log zero_lt_two
        (by simpa [L] using two_le_level_height (q := q) rho.im))
  have hMcast : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hMsquare : (4 : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith
  have hMpos : (0 : ℝ) < M := zero_lt_two.trans_le hMcast
  have hden : (2 : ℝ) < (M : ℝ) ^ 2 * L := by
    calc
      (2 : ℝ) = 4 * (1 / 2 : ℝ) := by norm_num
      _ ≤ (M : ℝ) ^ 2 * (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right hMsquare (by norm_num)
      _ < (M : ℝ) ^ 2 * L :=
        mul_lt_mul_of_pos_left hlog (sq_pos_of_pos hMpos)
  have hinv : 1 / ((M : ℝ) ^ 2 * L) < (1 / 2 : ℝ) :=
    one_div_lt_one_div_of_lt (by norm_num) hden
  dsimp [L] at hinv
  linarith

theorem rpow_div_le_two_mul_rpow_of_half_le
    {x beta : ℝ} (hx : 0 ≤ x) (hbeta : (1 / 2 : ℝ) ≤ beta) :
    x ^ beta / beta ≤ 2 * x ^ beta := by
  calc
    x ^ beta / beta ≤ x ^ beta / (1 / 2 : ℝ) :=
      div_le_div_of_nonneg_left (Real.rpow_nonneg hx beta) one_half_pos hbeta
    _ = 2 * x ^ beta := by ring

theorem exceptionalZeroRpow_div_lt_two_mul_exp_neg_sqrtLog
    {D c x q beta : ℝ} (hD : 0 < D) (hc : 0 < c)
    (hx : 0 < x) (hxlog : 1 ≤ Real.log x)
    (hq : 1 ≤ q) (hqlog : q ≤ Real.log x ^ D)
    (hbetaHalf : (1 / 2 : ℝ) ≤ beta)
    (hbetaGap : beta < 1 - c * q ^ (-(2 * D)⁻¹)) :
    x ^ beta / beta <
      2 * (x * Real.exp (-c * Real.sqrt (Real.log x))) :=
  (rpow_div_le_two_mul_rpow_of_half_le hx.le hbetaHalf).trans_lt
    (mul_lt_mul_of_pos_left
      (exceptionalZeroPower_lt_exp_neg_sqrtLog
        hD hc hx hxlog hq hqlog hbetaGap) zero_lt_two)

theorem norm_dirichletExplicitFormulaKernel_ofReal_eq_rpow_sub_one_div
    {x beta : ℝ} (hx : 1 ≤ x) (hbeta : 0 < beta) :
    ‖dirichletExplicitFormulaKernel x (beta : ℂ)‖ =
      (x ^ beta - 1) / beta := by
  have hxpos : 0 < x := zero_lt_one.trans_le hx
  have hbetaNe : (beta : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hbeta.ne'
  have hquotientNonneg : 0 ≤ (x ^ beta - 1) / beta :=
    div_nonneg
      (sub_nonneg.mpr (Real.one_le_rpow hx hbeta.le)) hbeta.le
  rw [dirichletExplicitFormulaKernel_eq_cpow_sub_one_div hxpos hbetaNe,
    ← Complex.ofReal_cpow (zero_le_one.trans hx)]
  norm_cast
  exact abs_of_nonneg hquotientNonneg

theorem exists_norm_dirichletExceptionalZeroKernelSum_lt :
    ∀ D : ℝ, 0 < D →
      ∃ c : ℝ, 0 < c ∧
        ∀ M : ℕ, 2 ≤ M →
          ∀ (q : ℕ) [NeZero q]
            (chi : DirichletCharacter ℂ q) (x T : ℝ),
              0 < x → 1 ≤ Real.log x →
                (q : ℝ) ≤ Real.log x ^ D →
                  ‖dirichletExceptionalZeroKernelSum M chi x T‖ <
                    2 * (x * Real.exp
                      (-c * Real.sqrt (Real.log x))) := by
  intro D hD
  let epsilon : ℝ := (2 * D)⁻¹
  have hepsilon : 0 < epsilon := by
    dsimp [epsilon]
    positivity
  obtain ⟨c0, hc0, hzeroFree⟩ :=
    exists_siegelRealCharacterZeroFree epsilon hepsilon
  let c : ℝ := c0 / 2
  have hc : 0 < c := half_pos hc0
  refine ⟨c, hc, ?_⟩
  intro M hM q _ chi x T hx hxlog hqlog
  classical
  let S := dirichletExceptionalLFunctionZerosFinset M chi T
  have htargetPos :
      0 < 2 * (x * Real.exp (-c * Real.sqrt (Real.log x))) := by
    positivity
  rcases S.eq_empty_or_nonempty with hS | hS
  · rw [dirichletExceptionalZeroKernelSum]
    change ‖∑ rho ∈ S,
      (analyticOrderNatAt
        (DirichletCharacter.LFunction chi) rho : ℂ) *
          dirichletExplicitFormulaKernel x rho‖ < _
    rw [hS]
    simpa using htargetPos
  · obtain ⟨rho, hrhoS⟩ := hS
    have hcard : S.card ≤ 1 :=
      card_dirichletExceptionalLFunctionZerosFinset_le_one M chi T
    have hsingle : S = {rho} :=
      Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hrhoS, fun z hz =>
          Finset.card_le_one.mp hcard z hz rho hrhoS⟩
    obtain ⟨hzeroData, _, hnear, _, _, _, psi, hpsi, hchi, hsquare, him,
      horder, _⟩ := mem_dirichletExceptionalLFunctionZerosFinset_iff.mp hrhoS
    subst psi
    have hrhoReal : rho = (rho.re : ℂ) := by
      apply Complex.ext
      · simp
      · simpa using him
    have hzero : DirichletCharacter.LFunction chi (rho.re : ℂ) = 0 := by
      rw [← hrhoReal]
      exact hzeroData.1
    have hbetaGap : rho.re < 1 - c * (q : ℝ) ^ (-(2 * D)⁻¹) := by
      let weight : ℝ := (q : ℝ) ^ (-epsilon)
      have hqPos : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
      have hweightPos : 0 < weight := Real.rpow_pos_of_pos hqPos _
      have hcLt : c < c0 := half_lt_self hc0
      change rho.re < 1 - c * weight
      by_contra hgap
      have hthreshold : 1 - c0 * weight < 1 - c * weight := by
        nlinarith
      have hinput : 1 - c0 * weight < rho.re :=
        hthreshold.trans_le (le_of_not_gt hgap)
      exact (hzeroFree q chi hpsi.1 hsquare rho.re
        (by simpa [weight] using hinput)) hzero
    have hhalf : (1 / 2 : ℝ) < rho.re :=
      half_lt_re_of_near_one_scale hM hnear
    have hbetaPos : 0 < rho.re :=
      one_half_pos.trans hhalf
    have hxone : 1 ≤ x :=
      (Real.log_nonneg_iff hx).mp (zero_le_one.trans hxlog)
    have hkernel :
        ‖dirichletExplicitFormulaKernel x rho‖ ≤ x ^ rho.re / rho.re := by
      rw [hrhoReal,
        norm_dirichletExplicitFormulaKernel_ofReal_eq_rpow_sub_one_div
          hxone hbetaPos]
      exact div_le_div_of_nonneg_right
        (sub_le_self _ (by norm_num)) hbetaPos.le
    have hq : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr (NeZero.pos q)
    have hquotient :=
      exceptionalZeroRpow_div_lt_two_mul_exp_neg_sqrtLog
        hD hc hx hxlog hq hqlog hhalf.le hbetaGap
    rw [dirichletExceptionalZeroKernelSum]
    change ‖∑ z ∈ S,
      (analyticOrderNatAt
        (DirichletCharacter.LFunction chi) z : ℂ) *
          dirichletExplicitFormulaKernel x z‖ < _
    rw [hsingle]
    simp only [Finset.sum_singleton, horder, Nat.cast_one, one_mul]
    exact hkernel.trans_lt hquotient

theorem exists_siegelWalfisz_norm_twistedChebyshevSum_le :
    ∀ D : ℝ, 0 < D →
      ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
        ∃ X0 : ℕ, 4 ≤ X0 ∧
          ∀ x : ℕ, X0 ≤ x →
            ∀ (q : ℕ) [NeZero q]
              (chi : DirichletCharacter ℂ q), chi ≠ 1 →
                (q : ℝ) ≤ Real.log (x : ℝ) ^ D →
                  ‖twistedChebyshevSum x q chi‖ ≤
                    C * ((x : ℝ) * Real.exp
                      (-c * Real.sqrt (Real.log (x : ℝ)))) := by
  intro D hD
  obtain ⟨K, _hK, hformula⟩ :=
    exists_nat_norm_twistedChebyshevSum_sub_dirichletExplicitFormulaMainZeroTerms_le
  obtain ⟨M, A, hM, _hA, _hcard, hnonexceptional⟩ :=
    exists_nat_exceptional_card_le_one_and_norm_nonexceptionalZeroKernelSum_le
  obtain ⟨cE, hcE, hexceptional⟩ :=
    exists_norm_dirichletExceptionalZeroKernelSum_lt D hD
  let cN : ℝ := 1 / (8 * (M : ℝ) ^ 2)
  let c : ℝ := min cE (min cN (1 / 2 : ℝ))
  let C : ℝ := (K : ℝ) + 96 * (A : ℝ) + 2
  have hcN : 0 < cN := by
    dsimp [cN]
    have hMpos : (0 : ℝ) < M := by exact_mod_cast Nat.zero_lt_of_lt hM
    positivity
  have hc : 0 < c := by
    dsimp [c]
    exact lt_min hcE (lt_min hcN (by norm_num))
  have hC : 0 < C := by
    dsimp [C]
    positivity
  obtain ⟨X0, hX0⟩ := Filter.eventually_atTop.mp
    (eventually_siegelWalfiszHeight_conditions D hD M hM)
  have hX0four : 4 ≤ X0 := (hX0 X0 le_rfl).1
  refine ⟨C, c, hC, hc, X0, hX0four, ?_⟩
  intro x hxX q _ chi hchi hqlog
  obtain ⟨hx, hxlog, hheightTwo, hheightX, hlogHeight,
    habsorbFour, habsorbTwo⟩ := hX0 x hxX
  let T : ℝ := siegelWalfiszHeight x
  let u : ℝ := Real.sqrt (Real.log (x : ℝ))
  have hxReal : (4 : ℝ) ≤ x := by exact_mod_cast hx
  have hxpos : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hu0 : 0 ≤ u := by dsimp [u]; positivity
  have hqHeight : (q : ℝ) ≤ siegelWalfiszHeight x :=
    hqlog.trans hlogHeight
  have hformulaRaw := hformula q chi T hheightTwo x hx hheightX
  have hformulaHeight :
      ‖twistedChebyshevSum x q chi -
          dirichletExplicitFormulaMainZeroTerms chi (x : ℝ) T‖ ≤
        (K : ℝ) * ((x : ℝ) * Real.exp (-(1 / 2 : ℝ) * u)) := by
    exact hformulaRaw.trans
      (by
        simpa [T, u] using
          (mul_dirichletExplicitFormulaErrorScale_siegelWalfiszHeight_le
            (K : ℝ) (Nat.cast_nonneg K) hxlog hqHeight habsorbFour))
  have hnonexceptionalRaw :=
    hnonexceptional q chi (x : ℝ) T hxReal hheightTwo hheightX
  have hnonexceptionalHeight :
      ‖dirichletNonexceptionalZeroKernelSum M chi (x : ℝ) T‖ ≤
        96 * (A : ℝ) * ((x : ℝ) * Real.exp (-cN * u)) := by
    exact hnonexceptionalRaw.trans
      (by
        simpa [T, u, cN] using
          (dirichletNonexceptionalSiegelWalfiszEnvelope_le
            A M hM hxlog hqHeight habsorbTwo))
  have hexceptionalRaw :=
    hexceptional M hM q chi (x : ℝ) T hxpos hxlog hqlog
  have hcEbound : c ≤ cE := min_le_left _ _
  have hcNbound : c ≤ cN :=
    (min_le_right cE (min cN (1 / 2 : ℝ))).trans (min_le_left _ _)
  have hcHalf : c ≤ (1 / 2 : ℝ) :=
    (min_le_right cE (min cN (1 / 2 : ℝ))).trans (min_le_right _ _)
  have hformulaCommon :
      ‖twistedChebyshevSum x q chi -
          dirichletExplicitFormulaMainZeroTerms chi (x : ℝ) T‖ ≤
        (K : ℝ) * ((x : ℝ) * Real.exp (-c * u)) := by
    apply hformulaHeight.trans
    gcongr
  have hnonexceptionalCommon :
      ‖dirichletNonexceptionalZeroKernelSum M chi (x : ℝ) T‖ ≤
        96 * (A : ℝ) * ((x : ℝ) * Real.exp (-c * u)) := by
    apply hnonexceptionalHeight.trans
    gcongr
  have hexceptionalCommon :
      ‖dirichletExceptionalZeroKernelSum M chi (x : ℝ) T‖ ≤
        2 * ((x : ℝ) * Real.exp (-c * u)) := by
    apply (le_of_lt hexceptionalRaw).trans
    gcongr
  have hpartition :=
    dirichletNontrivialZeroKernelSum_eq_nonexceptional_add_exceptional
      M chi (x : ℝ) T
  have hmainZero :
      dirichletExplicitFormulaMainZeroTerms chi (x : ℝ) T =
        -(dirichletNonexceptionalZeroKernelSum M chi (x : ℝ) T +
          dirichletExceptionalZeroKernelSum M chi (x : ℝ) T) := by
    rw [dirichletExplicitFormulaMainZeroTerms, hpartition, ite_eq_right hchi, zero_sub]
  calc
    ‖twistedChebyshevSum x q chi‖ =
        ‖(twistedChebyshevSum x q chi -
            dirichletExplicitFormulaMainZeroTerms chi (x : ℝ) T) -
          (dirichletNonexceptionalZeroKernelSum M chi (x : ℝ) T +
            dirichletExceptionalZeroKernelSum M chi (x : ℝ) T)‖ := by
      rw [hmainZero, sub_neg_eq_add, add_sub_cancel_right]
    _ ≤ ‖twistedChebyshevSum x q chi -
            dirichletExplicitFormulaMainZeroTerms chi (x : ℝ) T‖ +
          ‖dirichletNonexceptionalZeroKernelSum M chi (x : ℝ) T +
            dirichletExceptionalZeroKernelSum M chi (x : ℝ) T‖ :=
      norm_sub_le _ _
    _ ≤ (K : ℝ) * ((x : ℝ) * Real.exp (-c * u)) +
          (96 * (A : ℝ) * ((x : ℝ) * Real.exp (-c * u)) +
            2 * ((x : ℝ) * Real.exp (-c * u))) := by
      apply add_le_add hformulaCommon
      exact (norm_add_le _ _).trans
        (add_le_add hnonexceptionalCommon hexceptionalCommon)
    _ = C * ((x : ℝ) * Real.exp
        (-c * Real.sqrt (Real.log (x : ℝ)))) := by
      dsimp [C, u]
      ring

end

section
open Set

theorem weightedDirac_sum_restricted_mass_gap
    {ι : Type*} (s : Finset ι) (x : ι → ℝ) (a b : ℝ) (ha : 0 < a) :
    let c : FiniteMeasure ℝ :=
      ∑ i ∈ s,
        let atom : FiniteMeasure ℝ := ⟨Measure.dirac (x i), inferInstance⟩
        (x i).toNNReal • atom
    ((c.restrict (Set.Ioc a b)).mass : ℝ) = 0 ∨
      a < ((c.restrict (Set.Ioc a b)).mass : ℝ) := by
  classical
  intro c
  have hc : (c : Measure ℝ) =
      ∑ i ∈ s, ENNReal.ofReal (x i) • Measure.dirac (x i) := by
    dsimp only [c]
    rw [FiniteMeasure.toMeasure_sum]
    rfl
  simp only [FiniteMeasure.restrict_mass]
  change ((c : Measure ℝ) (Set.Ioc a b)).toReal = 0 ∨
    a < ((c : Measure ℝ) (Set.Ioc a b)).toReal
  by_cases h : ∃ i ∈ s, x i ∈ Set.Ioc a b
  · obtain ⟨i, hi, hxi⟩ := h
    have hle : ENNReal.ofReal (x i) ≤ (c : Measure ℝ) (Set.Ioc a b) := by
      rw [hc, sum_apply]
      simpa only [smul_apply, smul_eq_mul,
        Measure.dirac_apply_of_mem hxi, mul_one] using
        (Finset.single_le_sum_of_canonicallyOrdered (s := s)
          (f := fun j => (ENNReal.ofReal (x j) • Measure.dirac (x j)) (Set.Ioc a b))
          hi)
    have hreal := ENNReal.toReal_mono
      (measure_ne_top (c : Measure ℝ) (Set.Ioc a b)) hle
    rw [ENNReal.toReal_ofReal (ha.trans hxi.1).le] at hreal
    exact Or.inr (hxi.1.trans_le hreal)
  · left
    have hz : (c : Measure ℝ) (Set.Ioc a b) = 0 := by
      rw [hc, sum_apply]
      apply Finset.sum_eq_zero
      intro i hi
      have hxi : x i ∉ Set.Ioc a b := fun hxi => h ⟨i, hi, hxi⟩
      simp only [smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ measurableSet_Ioc,
        Set.indicator_of_notMem hxi, mul_zero]
    rw [hz, ENNReal.toReal_zero]

theorem primeLogConfiguration_restricted_mass_gap
    (R : ℝ) (r : ℕ) (a b : ℝ) (ha : 0 < a) :
    (((primeLogConfiguration R r).restrict (Set.Ioc a b)).mass : ℝ) = 0 ∨
      a < (((primeLogConfiguration R r).restrict (Set.Ioc a b)).mass : ℝ) := by
  simpa only [primeLogConfiguration] using
    weightedDirac_sum_restricted_mass_gap r.primeFactors
      (fun p : ℕ => Real.log p / Real.log R) a b ha

theorem fragmentLaw_restricted_mass_gap
    (ζ a b : ℝ) (ha : 0 < a) :
    ∀ᵐ c ∂fragmentLaw ζ,
      ((c.restrict (Set.Ioc a b)).mass : ℝ) = 0 ∨
        a < ((c.restrict (Set.Ioc a b)).mass : ℝ) := by
  classical
  let m : FiniteMeasure ℝ → ℝ := fun c => ((c.restrict (Set.Ioc a b)).mass : ℝ)
  let G : Set (FiniteMeasure ℝ) := {c | m c = 0 ∨ a < m c}
  have hm : Measurable m := measurable_restricted_mass _ measurableSet_Ioc
  have hG : MeasurableSet G :=
    (measurableSet_eq_fun hm measurable_const).union
      (measurableSet_lt measurable_const hm)
  have hm_eval (c : FiniteMeasure ℝ) :
      m c = ((c : Measure ℝ) (Set.Ioc a b)).toReal :=
    congrArg (fun t : ℝ≥0 => (t : ℝ)) (FiniteMeasure.restrict_mass c (Set.Ioc a b))
  have hm_zero (c : FiniteMeasure ℝ) :
      m c = 0 ↔ (c : Measure ℝ) (Set.Ioc a b) = 0 := by
    rw [hm_eval, ENNReal.toReal_eq_zero_iff]
    exact or_iff_left (measure_ne_top (c : Measure ℝ) (Set.Ioc a b))
  have hemp (n : ℕ) (x : Fin n → ℝ) : weightedEmpirical n x ∈ G := by
    change (((weightedEmpirical n x).restrict (Set.Ioc a b)).mass : ℝ) = 0 ∨
      a < (((weightedEmpirical n x).restrict (Set.Ioc a b)).mass : ℝ)
    simpa only [weightedEmpirical] using
      weightedDirac_sum_restricted_mass_gap Finset.univ x a b ha
  have hpoisson (μ : FiniteMeasure ℝ) : ∀ᵐ c ∂finitePoissonLaw μ, c ∈ G := by
    unfold finitePoissonLaw
    exact (ae_map_iff measurable_weightedEmpirical_sample.aemeasurable hG).mpr
      (ae_of_all _ fun p => hemp p.1 (fun i : Fin p.1 => p.2 i.val))
  have hprobability (μ : FiniteMeasure ℝ) :
      IsProbabilityMeasure (finitePoissonLaw μ) := ⟨by
    simpa using lintegral_exp_neg_finitePoissonLaw μ (fun _ => 0) measurable_const⟩
  let μ : ℤ → Measure (FiniteMeasure ℝ) :=
    fun k => finitePoissonLaw (cappedDyadicIntensity ζ k)
  let : ∀ k : ℤ, IsProbabilityMeasure (μ k) :=
    fun k => hprobability (cappedDyadicIntensity ζ k)
  let Q : Measure (ℤ → FiniteMeasure ℝ) := Measure.infinitePi μ
  have hcomponents : ∀ᵐ ω ∂Q, ∀ k : ℤ, ω k ∈ G :=
    ae_all_iff.mpr fun k =>
      (measurePreserving_eval_infinitePi μ k).quasiMeasurePreserving.ae
        (hpoisson (cappedDyadicIntensity ζ k))
  have hsum (ω : ℤ → FiniteMeasure ℝ) (hω : ∀ k : ℤ, ω k ∈ G) :
      finiteFragments ω ∈ G := by
    by_cases hf : IsFiniteMeasure (Measure.sum (fun k : ℤ => (ω k : Measure ℝ)))
    · let c : FiniteMeasure ℝ :=
        ⟨Measure.sum (fun k : ℤ => (ω k : Measure ℝ)), hf⟩
      have hfc : finiteFragments ω = c := dite_eq_left hf
      rw [hfc]
      change m c = 0 ∨ a < m c
      by_cases hc : m c = 0
      · exact Or.inl hc
      · have hc0 : (c : Measure ℝ) (Set.Ioc a b) ≠ 0 :=
          fun hz => hc ((hm_zero c).mpr hz)
        obtain ⟨k, hk⟩ : ∃ k : ℤ, (ω k : Measure ℝ) (Set.Ioc a b) ≠ 0 :=
          not_forall.mp (fun hall => hc0 (Measure.sum_apply_eq_zero.mpr hall))
        have hk0 : m (ω k) ≠ 0 := fun hz => hk ((hm_zero (ω k)).mp hz)
        have hkGap := hω k
        change m (ω k) = 0 ∨ a < m (ω k) at hkGap
        have hle : m (ω k) ≤ m c := by
          simp only [hm_eval]
          exact ENNReal.toReal_mono
            (measure_ne_top (c : Measure ℝ) (Set.Ioc a b))
            ((Measure.le_sum (fun j : ℤ => (ω j : Measure ℝ)) k) (Set.Ioc a b))
        exact Or.inr ((hkGap.resolve_left hk0).trans_le hle)
    · have hfc : finiteFragments ω = 0 := dite_eq_right hf
      rw [hfc]
      change m 0 = 0 ∨ a < m 0
      left
      simp [hm_eval]
  change ∀ᵐ c ∂Measure.map finiteFragments Q, c ∈ G
  apply (ae_map_iff measurable_finiteFragments.aemeasurable hG).mpr
  filter_upwards [hcomponents] with ω hω
  exact hsum ω hω

end

theorem moebius_coprime_character_sum_eq_supported_convolution
    (r Y q : ℕ) (hr : 0 < r) (χ : DirichletCharacter ℂ q) :
    (∑ n ∈ Finset.Icc 1 Y,
      if Nat.Coprime n r then χ n * (ArithmeticFunction.moebius n : ℂ) else 0) =
      ∑ d ∈ (Finset.Icc 1 Y).filter
          (fun d : ℕ => d ∈ Nat.factoredNumbers r.primeFactors),
        χ d * ∑ n ∈ Finset.Icc 1 (Y / d),
          χ n * (ArithmeticFunction.moebius n : ℂ) := by
  classical
  let mu : ArithmeticFunction ℂ := ArithmeticFunction.moebius
  let supported : ArithmeticFunction ℂ :=
    ⟨fun n => if n ∈ Nat.factoredNumbers r.primeFactors then 1 else 0,
      by simp [Nat.mem_factoredNumbers]⟩
  let restricted : ArithmeticFunction ℂ :=
    ⟨fun n => if Nat.Coprime n r then mu n else 0, by simp⟩
  have hmu : mu.IsMultiplicative := ArithmeticFunction.isMultiplicative_moebius.intCast
  have hzeta : (ArithmeticFunction.zeta : ArithmeticFunction ℂ).IsMultiplicative :=
    ArithmeticFunction.isMultiplicative_zeta.natCast
  have honeSupported : 1 ∈ Nat.factoredNumbers r.primeFactors := by
    simp [Nat.mem_factoredNumbers]
  have hsupported : supported.IsMultiplicative := by
    refine ⟨?_, ?_⟩
    · change (if (1 : ℕ) ∈ Nat.factoredNumbers r.primeFactors then (1 : ℂ) else 0) = 1
      exact ite_eq_left honeSupported
    · intro m n _
      have hmem : m * n ∈ Nat.factoredNumbers r.primeFactors ↔
          m ∈ Nat.factoredNumbers r.primeFactors ∧ n ∈ Nat.factoredNumbers r.primeFactors :=
        ⟨fun h =>
          ⟨Nat.mem_factoredNumbers_of_dvd h (Nat.dvd_mul_right m n),
            Nat.mem_factoredNumbers_of_dvd h (Nat.dvd_mul_left n m)⟩,
          fun h => Nat.mul_mem_factoredNumbers h.1 h.2⟩
      change (if m * n ∈ Nat.factoredNumbers r.primeFactors then (1 : ℂ) else 0) = _
      simp only [supported, ArithmeticFunction.coe_mk, hmem,
        ite_zero_mul_ite_zero, one_mul]
  have hrestricted : restricted.IsMultiplicative := by
    refine ⟨by simp [restricted, hmu.map_one], ?_⟩
    intro m n hmn
    change (if Nat.Coprime (m * n) r then mu (m * n) else 0) =
      (if Nat.Coprime m r then mu m else 0) * (if Nat.Coprime n r then mu n else 0)
    rw [hmu.map_mul_of_coprime hmn]
    simp only [Nat.coprime_mul_iff_left, ite_zero_mul_ite_zero]
  have hrestricted_zeta :
      restricted * (ArithmeticFunction.zeta : ArithmeticFunction ℂ) = supported := by
    apply (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _
      (hrestricted.mul hzeta) supported hsupported).2
    intro p k hp
    rcases k with _ | k
    · simpa only [pow_zero] using
        (hrestricted.mul hzeta).map_one.trans hsupported.map_one.symm
    · by_cases hcop : Nat.Coprime p r
      · have hpdiv : p ∣ p ^ (k + 1) := dvd_pow_self p (Nat.succ_ne_zero k)
        have hneone : p ^ (k + 1) ≠ 1 :=
          (one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero k)).ne'
        have hnot : p ^ (k + 1) ∉ Nat.factoredNumbers r.primeFactors := by
          intro h
          have hpr := Nat.mem_factoredNumbers'.mp h p hp hpdiv
          exact (hp.coprime_iff_not_dvd.mp hcop) (Nat.dvd_of_mem_primeFactors hpr)
        have hsame :
            (restricted * (ArithmeticFunction.zeta : ArithmeticFunction ℂ)) (p ^ (k + 1)) =
              (mu * (ArithmeticFunction.zeta : ArithmeticFunction ℂ)) (p ^ (k + 1)) := by
          simp only [ArithmeticFunction.coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp]
          apply Finset.sum_congr rfl
          intro i _
          change (if Nat.Coprime (p ^ i) r then mu (p ^ i) else 0) = mu (p ^ i)
          exact ite_eq_left (hcop.pow_left i)
        have hcancel : mu * (ArithmeticFunction.zeta : ArithmeticFunction ℂ) = 1 :=
          ArithmeticFunction.coe_moebius_mul_coe_zeta
        rw [hcancel, ArithmeticFunction.one_apply_ne hneone] at hsame
        simpa only [supported, ArithmeticFunction.coe_mk, ite_eq_right hnot] using hsame
      · have hpdiv : p ∣ r := hp.dvd_iff_not_coprime.mpr hcop
        have hpFactor : p ∈ r.primeFactors := hp.mem_primeFactors hpdiv hr.ne'
        have hpowSupported (i : ℕ) : p ^ i ∈ Nat.factoredNumbers r.primeFactors := by
          simpa only [mul_one, Finset.insert_eq_of_mem hpFactor] using
            Nat.pow_mul_mem_factoredNumbers hp i honeSupported
        have hzero (i : ℕ) : restricted (p ^ (i + 1)) = 0 := by
          change (if Nat.Coprime (p ^ (i + 1)) r then mu (p ^ (i + 1)) else 0) = 0
          exact ite_eq_right (fun h => hcop ((Nat.coprime_pow_left_iff (Nat.succ_pos i) p r).mp h))
        calc
          (restricted * (ArithmeticFunction.zeta : ArithmeticFunction ℂ)) (p ^ (k + 1)) =
              ∑ i ∈ Finset.range (k + 1 + 1), restricted (p ^ i) := by
                rw [ArithmeticFunction.coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp]
          _ = 1 := by
            rw [Finset.sum_range_succ']
            simp only [hzero, Finset.sum_const_zero, pow_zero, hrestricted.map_one,
              zero_add]
          _ = supported (p ^ (k + 1)) := by
            simp only [supported, ArithmeticFunction.coe_mk, ite_eq_left (hpowSupported (k + 1))]
  have hconvolution : supported * mu = restricted := by
    rw [← hrestricted_zeta, mul_assoc]
    have hcancel : (ArithmeticFunction.zeta : ArithmeticFunction ℂ) * mu = 1 :=
      ArithmeticFunction.coe_zeta_mul_coe_moebius
    rw [hcancel, mul_one]
  let f : ArithmeticFunction ℂ := ⟨fun n => χ n * supported n, by simp⟩
  let g : ArithmeticFunction ℂ := ⟨fun n => χ n * mu n, by simp⟩
  have hcharacter (a b : ℕ) :
      χ ((a * b : ℕ) : ZMod q) = χ (a : ZMod q) * χ (b : ZMod q) := by
    rw [Nat.cast_mul, map_mul]
  have htwist (n : ℕ) :
      (f * g) n =
        if Nat.Coprime n r then χ n * (ArithmeticFunction.moebius n : ℂ) else 0 := by
    calc
      (f * g) n = χ n * (supported * mu) n := by
        simp only [ArithmeticFunction.mul_apply, Finset.mul_sum]
        apply Finset.sum_congr rfl
        rintro ⟨a, b⟩ hab
        have hab' : a * b = n := (Nat.mem_divisorsAntidiagonal.mp hab).1
        change (χ a * supported a) * (χ b * mu b) = χ n * (supported a * mu b)
        rw [mul_mul_mul_comm, ← hcharacter, hab']
      _ = χ n * restricted n := by rw [hconvolution]
      _ = _ := by simp [restricted, mu, mul_ite]
  have hinterval (Z : ℕ) : Finset.Ioc 0 Z = Finset.Icc 1 Z :=
    (Finset.Icc_succ_left_eq_Ioc 0 Z).symm
  calc
    (∑ n ∈ Finset.Icc 1 Y,
        if Nat.Coprime n r then χ n * (ArithmeticFunction.moebius n : ℂ) else 0) =
        ∑ n ∈ Finset.Icc 1 Y, (f * g) n :=
      Finset.sum_congr rfl (fun n _ => (htwist n).symm)
    _ = ∑ d ∈ Finset.Icc 1 Y, f d * ∑ n ∈ Finset.Icc 1 (Y / d), g n := by
      simpa only [hinterval] using ArithmeticFunction.sum_Ioc_mul_eq_sum_sum f g Y
    _ = _ := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro d _
      simp [f, g, supported, mu]

theorem supported_prime_reciprocal_mass_bounds
    (r Y : ℕ) (hr : 0 < r) (T : ℝ) (hT : 0 < T) :
    (∑ d ∈ (Finset.Icc 1 Y).filter
        (fun d : ℕ => d ∈ Nat.factoredNumbers r.primeFactors),
      (d : ℝ)⁻¹) ≤ (r.divisors.card : ℝ) ∧
    (∑ d ∈ (Finset.Icc 1 Y).filter
        (fun d : ℕ => d ∈ Nat.factoredNumbers r.primeFactors ∧ T < (d : ℝ)),
      (d : ℝ)⁻¹) ≤ T ^ (-(1 / 2 : ℝ)) * (r.divisors.card : ℝ) ^ 2 := by
  classical
  have hmass (σ : ℝ) (hσ : 0 < σ) :
      (∑ d ∈ (Finset.Icc 1 Y).filter
          (fun d : ℕ => d ∈ Nat.factoredNumbers r.primeFactors),
        (d : ℝ) ^ (-σ)) ≤
          ∏ p ∈ r.primeFactors, (1 - (p : ℝ) ^ (-σ))⁻¹ := by
    let f : ℕ →* ℝ :=
      { toFun := fun n => (n : ℝ) ^ (-σ)
        map_one' := by simp
        map_mul' := fun m n => by
          rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)] }
    have hf_nonneg (n : ℕ) : 0 ≤ f n := Real.rpow_nonneg (Nat.cast_nonneg n) _
    have hprimeNorm {p : ℕ} (hp : p.Prime) : ‖f p‖ < 1 := by
      change ‖(p : ℝ) ^ (-σ)‖ < 1
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg p) _)]
      exact Real.rpow_lt_one_of_one_lt_of_neg
        (by exact_mod_cast hp.one_lt) (neg_neg_of_pos hσ)
    have heuler :=
      (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
        hprimeNorm r.primeFactors).2
    have hfilter : r.primeFactors.filter Nat.Prime = r.primeFactors :=
      Finset.filter_true_of_mem (fun p hp => Nat.prime_of_mem_primeFactors hp)
    rw [hfilter] at heuler
    have hfinite := sum_le_hasSum
      ((Finset.Icc 1 Y).subtype (· ∈ Nat.factoredNumbers r.primeFactors))
      (fun n _ => hf_nonneg n) heuler
    rw [Finset.sum_subtype_eq_sum_filter] at hfinite
    exact hfinite
  have htwo : (2 : ℝ) ^ r.primeFactors.card ≤ (r.divisors.card : ℝ) := by
    suffices hnat : 2 ^ r.primeFactors.card ≤ r.divisors.card by
      exact_mod_cast hnat
    rw [Nat.card_divisors hr.ne']
    apply Finset.pow_card_le_prod
    intro p hp
    have hpos := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd
      hr.ne' (Nat.dvd_of_mem_primeFactors hp)
    omega
  have hfactor_nonneg (p : ℕ) (hp : p.Prime) (σ : ℝ) (hσ : 0 < σ) :
      0 ≤ (1 - (p : ℝ) ^ (-σ))⁻¹ := by
    apply inv_nonneg.mpr
    exact sub_nonneg.mpr
      (Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt)
        (neg_neg_of_pos hσ)).le
  have hfactor_one (p : ℕ) (hp : p.Prime) :
      (1 - (p : ℝ) ^ (-(1 : ℝ)))⁻¹ ≤ 2 := by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hinv : (p : ℝ)⁻¹ ≤ (1 / 2 : ℝ) := by
      simpa only [one_div] using
        one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hp2
    have hden : (1 / 2 : ℝ) ≤ 1 - (p : ℝ) ^ (-(1 : ℝ)) := by
      rw [Real.rpow_neg_one]
      linarith
    have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 2) hden
    norm_num [one_div] at h
    exact h
  have hfactor_half (p : ℕ) (hp : p.Prime) :
      (1 - (p : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ≤ 4 := by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hroot : (4 / 3 : ℝ) ≤ Real.sqrt (p : ℝ) := by
      nlinarith [Real.sq_sqrt (Nat.cast_nonneg p), Real.sqrt_nonneg (p : ℝ)]
    have hpow : (4 / 3 : ℝ) ≤ (p : ℝ) ^ (1 / 2 : ℝ) := by
      rwa [Real.sqrt_eq_rpow] at hroot
    have hinv : (p : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (3 / 4 : ℝ) := by
      rw [Real.rpow_neg (Nat.cast_nonneg p)]
      have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4 / 3) hpow
      norm_num [one_div] at h
      exact h
    have hden : (1 / 4 : ℝ) ≤ 1 - (p : ℝ) ^ (-(1 / 2 : ℝ)) := by linarith
    have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 4) hden
    norm_num [one_div] at h
    exact h
  have hfirst :
      (∑ d ∈ (Finset.Icc 1 Y).filter
          (fun d : ℕ => d ∈ Nat.factoredNumbers r.primeFactors),
        (d : ℝ)⁻¹) ≤ (r.divisors.card : ℝ) := by
    calc
      _ ≤ ∏ p ∈ r.primeFactors, (1 - (p : ℝ) ^ (-(1 : ℝ)))⁻¹ := by
        simpa only [Real.rpow_neg_one] using hmass 1 zero_lt_one
      _ ≤ ∏ _p ∈ r.primeFactors, (2 : ℝ) :=
        Finset.prod_le_prod₀
          (fun p hp => hfactor_nonneg p (Nat.prime_of_mem_primeFactors hp) 1 zero_lt_one)
          (fun p hp => hfactor_one p (Nat.prime_of_mem_primeFactors hp))
      _ = (2 : ℝ) ^ r.primeFactors.card := Finset.prod_const _
      _ ≤ _ := htwo
  have hhalf :
      (∑ d ∈ (Finset.Icc 1 Y).filter
          (fun d : ℕ => d ∈ Nat.factoredNumbers r.primeFactors),
        (d : ℝ) ^ (-(1 / 2 : ℝ))) ≤ (r.divisors.card : ℝ) ^ 2 := by
    calc
      _ ≤ ∏ p ∈ r.primeFactors, (1 - (p : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ :=
        hmass (1 / 2) (by norm_num)
      _ ≤ ∏ _p ∈ r.primeFactors, (4 : ℝ) :=
        Finset.prod_le_prod₀
          (fun p hp => hfactor_nonneg p (Nat.prime_of_mem_primeFactors hp) (1 / 2)
            (by norm_num))
          (fun p hp => hfactor_half p (Nat.prime_of_mem_primeFactors hp))
      _ = (4 : ℝ) ^ r.primeFactors.card := Finset.prod_const _
      _ = ((2 : ℝ) ^ r.primeFactors.card) ^ 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, pow_right_comm]
      _ ≤ _ := pow_le_pow_left₀ (pow_nonneg zero_le_two _) htwo 2
  refine ⟨hfirst, ?_⟩
  let S := (Finset.Icc 1 Y).filter
    (fun d : ℕ => d ∈ Nat.factoredNumbers r.primeFactors)
  let S' := (Finset.Icc 1 Y).filter
    (fun d : ℕ => d ∈ Nat.factoredNumbers r.primeFactors ∧ T < (d : ℝ))
  have hsubset : S' ⊆ S :=
    Finset.monotone_filter_right (Finset.Icc 1 Y) (fun _ _ hd => hd.1)
  have hTpower : 0 ≤ T ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hT.le _
  change (∑ d ∈ S', (d : ℝ)⁻¹) ≤ _
  calc
    (∑ d ∈ S', (d : ℝ)⁻¹) ≤
        ∑ d ∈ S', T ^ (-(1 / 2 : ℝ)) * (d : ℝ) ^ (-(1 / 2 : ℝ)) := by
      apply Finset.sum_le_sum
      intro d hd
      obtain ⟨hdY, _, hTd⟩ := Finset.mem_filter.mp hd
      have hdpos : (0 : ℝ) < d := by
        exact_mod_cast (Finset.mem_Icc.mp hdY).1
      have hcompare : (d : ℝ) ^ (-(1 / 2 : ℝ)) ≤ T ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hT hTd.le (by norm_num)
      calc
        (d : ℝ)⁻¹ = (d : ℝ) ^ (-(1 / 2 : ℝ)) * (d : ℝ) ^ (-(1 / 2 : ℝ)) := by
          rw [← Real.rpow_add hdpos]
          norm_num [Real.rpow_neg_one]
        _ ≤ _ := mul_le_mul_of_nonneg_right hcompare
          (Real.rpow_nonneg (Nat.cast_nonneg d) _)
    _ = T ^ (-(1 / 2 : ℝ)) * ∑ d ∈ S', (d : ℝ) ^ (-(1 / 2 : ℝ)) :=
      (Finset.mul_sum S' (fun d => (d : ℝ) ^ (-(1 / 2 : ℝ))) _).symm
    _ ≤ T ^ (-(1 / 2 : ℝ)) * ∑ d ∈ S, (d : ℝ) ^ (-(1 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg hsubset
          (fun d _ _ => Real.rpow_nonneg (Nat.cast_nonneg d) _)) hTpower
    _ ≤ _ := mul_le_mul_of_nonneg_left hhalf hTpower

theorem moebius_coprime_character_siegelWalfisz :
    ∀ D : ℝ, 0 < D → ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∃ Y₀ : ℕ, 4 ≤ Y₀ ∧ ∀ Y : ℕ, Y₀ ≤ Y →
        ∀ (q r : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
          0 < r → (q : ℝ) ≤ (Real.log (Y : ℝ)) ^ D →
            ‖∑ n ∈ Finset.Icc 1 Y,
              if Nat.Coprime n r then
                χ n * (ArithmeticFunction.moebius n : ℂ) else 0‖ ≤
              C * (r.divisors.card : ℝ) ^ 2 * (Y : ℝ) *
                Real.exp (-c * Real.sqrt (Real.log (Y : ℝ))) := by
  classical
  intro D hD
  obtain ⟨C₀, c₀, hC₀, hc₀, X₀, _, hsw⟩ :=
    unconditional_moebiusCharacterSiegelWalfisz (D + 1) (by linarith)
  have hlogTop : Tendsto (fun Y : ℕ => Real.log (Y : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsqrtTop : Tendsto (fun Y : ℕ => Real.sqrt (Y : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hconditions : ∀ᶠ Y : ℕ in atTop,
      4 ≤ Y ∧ 1 ≤ Real.log (Y : ℝ) ∧
        4 * Real.log 2 ≤ Real.log (Y : ℝ) ∧
        c₀ ^ 2 ≤ Real.log (Y : ℝ) ∧
        (4 : ℝ) ^ (D + 1) ≤ Real.log (Y : ℝ) ∧
        2 ≤ Real.sqrt (Y : ℝ) ∧
        2 * (X₀ : ℝ) ≤ Real.sqrt (Y : ℝ) := by
    filter_upwards [eventually_ge_atTop (4 : ℕ),
      hlogTop.eventually (eventually_ge_atTop 1),
      hlogTop.eventually (eventually_ge_atTop (4 * Real.log 2)),
      hlogTop.eventually (eventually_ge_atTop (c₀ ^ 2)),
      hlogTop.eventually (eventually_ge_atTop ((4 : ℝ) ^ (D + 1))),
      hsqrtTop.eventually (eventually_ge_atTop 2),
      hsqrtTop.eventually (eventually_ge_atTop (2 * (X₀ : ℝ)))]
      with Y hY hL hLtwo hLc hLD hroot hrootX
    exact ⟨hY, hL, hLtwo, hLc, hLD, hroot, hrootX⟩
  obtain ⟨Y₁, hY₁⟩ := Filter.eventually_atTop.mp hconditions
  refine ⟨C₀ + 1, c₀ / 4, by positivity, by positivity,
    max 4 Y₁, le_max_left _ _, ?_⟩
  intro Y hY q r _ χ hr hq
  obtain ⟨hYfour, hLone, hLtwo, hLc, hLD, hrootTwo, hrootX⟩ :=
    hY₁ Y ((le_max_right _ _).trans hY)
  have hYpos : (0 : ℝ) < Y := by exact_mod_cast (show 0 < Y by omega)
  have hLpos : 0 < Real.log (Y : ℝ) := by linarith
  have hrootpos : 0 < Real.sqrt (Y : ℝ) := Real.sqrt_pos.mpr hYpos
  have htau : (1 : ℝ) ≤ r.divisors.card := by
    exact_mod_cast Finset.one_le_card.mpr ⟨1, Nat.one_mem_divisors.mpr hr.ne'⟩
  have htauSq : (r.divisors.card : ℝ) ≤ (r.divisors.card : ℝ) ^ 2 :=
    le_self_pow₀ htau two_ne_zero
  let S := (Finset.Icc 1 Y).filter
    (fun d : ℕ => d ∈ Nat.factoredNumbers r.primeFactors)
  let F : ℕ → ℂ := fun d =>
    χ d * ∑ n ∈ Finset.Icc 1 (Y / d), χ n * (ArithmeticFunction.moebius n : ℂ)
  let E₀ : ℝ := Real.exp (-(c₀ / 2) * Real.sqrt (Real.log (Y : ℝ)))
  let E : ℝ := Real.exp (-(c₀ / 4) * Real.sqrt (Real.log (Y : ℝ)))
  have hEpos : 0 < E := Real.exp_pos _
  have hEcompare : E₀ ≤ E := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg hc₀.le (Real.sqrt_nonneg (Real.log (Y : ℝ)))]
  have htailDecay : Real.sqrt (Y : ℝ) ^ (-(1 / 2 : ℝ)) ≤ E := by
    rw [Real.rpow_def_of_pos hrootpos, Real.log_sqrt (Nat.cast_nonneg Y)]
    apply Real.exp_le_exp.mpr
    have hcu : c₀ ≤ Real.sqrt (Real.log (Y : ℝ)) :=
      Real.le_sqrt_of_sq_le hLc
    have hmul := mul_le_mul_of_nonneg_right hcu
      (Real.sqrt_nonneg (Real.log (Y : ℝ)))
    nlinarith [Real.sq_sqrt hLpos.le]
  obtain ⟨hmass, htail⟩ :=
    supported_prime_reciprocal_mass_bounds r Y hr (Real.sqrt (Y : ℝ)) hrootpos
  have hinner (d : ℕ) (hd : d ∈ S)
      (hcut : (d : ℝ) ≤ Real.sqrt (Y : ℝ)) :
      ‖F d‖ ≤ (C₀ * (Y : ℝ) * E₀) * (d : ℝ)⁻¹ := by
    have hdI := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
    have hdpos : 0 < d := by omega
    have hquot : (Y : ℝ) < (d : ℝ) * (((Y / d : ℕ) : ℝ) + 1) := by
      exact_mod_cast Nat.lt_mul_div_succ Y hdpos
    have hquotUpper := mul_le_mul_of_nonneg_right hcut
      (by positivity : 0 ≤ ((Y / d : ℕ) : ℝ) + 1)
    have hrootLt : Real.sqrt (Y : ℝ) < ((Y / d : ℕ) : ℝ) + 1 := by
      apply (mul_lt_mul_iff_right₀ hrootpos).mp
      calc
        Real.sqrt (Y : ℝ) * Real.sqrt (Y : ℝ) = (Y : ℝ) :=
          Real.mul_self_sqrt (Nat.cast_nonneg Y)
        _ < (d : ℝ) * (((Y / d : ℕ) : ℝ) + 1) := hquot
        _ ≤ _ := hquotUpper
    have hhalf : Real.sqrt (Y : ℝ) / 2 ≤ ((Y / d : ℕ) : ℝ) := by
      linarith
    have htX : X₀ ≤ Y / d := by
      exact_mod_cast (show (X₀ : ℝ) ≤ ((Y / d : ℕ) : ℝ) by linarith)
    have hlog : Real.log (Y : ℝ) / 4 ≤ Real.log ((Y / d : ℕ) : ℝ) := by
      have hmono := Real.log_le_log (half_pos hrootpos) hhalf
      rw [Real.log_div hrootpos.ne' (by norm_num),
        Real.log_sqrt (Nat.cast_nonneg Y)] at hmono
      linarith
    have hmodulus : (q : ℝ) ≤ Real.log ((Y / d : ℕ) : ℝ) ^ (D + 1) := by
      apply hq.trans
      calc
        Real.log (Y : ℝ) ^ D ≤ (Real.log (Y : ℝ) / 4) ^ (D + 1) := by
          rw [Real.div_rpow hLpos.le (by norm_num),
            Real.rpow_add_one hLpos.ne']
          apply (le_div_iff₀ (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 4) _)).mpr
          exact mul_le_mul_of_nonneg_left hLD (Real.rpow_nonneg hLpos.le D)
        _ ≤ _ := Real.rpow_le_rpow (by positivity) hlog (by linarith)
    have hrootLog : Real.sqrt (Real.log (Y : ℝ)) / 2 ≤
        Real.sqrt (Real.log ((Y / d : ℕ) : ℝ)) := by
      calc
        _ = Real.sqrt (Real.log (Y : ℝ) / 4) := by
          rw [Real.sqrt_div hLpos.le]
          norm_num
        _ ≤ _ := Real.sqrt_le_sqrt hlog
    have hexp : Real.exp (-c₀ * Real.sqrt (Real.log ((Y / d : ℕ) : ℝ))) ≤ E₀ := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_left hrootLog hc₀.le]
    calc
      ‖F d‖ ≤ C₀ * ((Y / d : ℕ) : ℝ) *
          Real.exp (-c₀ * Real.sqrt (Real.log ((Y / d : ℕ) : ℝ))) := by
        simpa only [F, one_mul] using norm_mul_le_of_le (χ.norm_le_one d)
          (hsw (Y / d) htX q χ hmodulus)
      _ ≤ (C₀ * ((Y : ℝ) / (d : ℝ))) * E₀ :=
        mul_le_mul (mul_le_mul_of_nonneg_left Nat.cast_div_le hC₀.le)
          hexp (Real.exp_pos _).le (by positivity)
      _ = _ := by rw [div_eq_mul_inv]; ring
  have htrivial (d : ℕ) : ‖F d‖ ≤ (Y : ℝ) * (d : ℝ)⁻¹ := by
    have hsum : ‖∑ n ∈ Finset.Icc 1 (Y / d),
        χ n * (ArithmeticFunction.moebius n : ℂ)‖ ≤ ((Y / d : ℕ) : ℝ) := by
      calc
        _ ≤ ∑ n ∈ Finset.Icc 1 (Y / d), (1 : ℝ) := by
          apply norm_sum_le_of_le
          intro n _
          rw [norm_mul]
          apply (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
        _ = _ := by simp
    calc
      ‖F d‖ ≤ ((Y / d : ℕ) : ℝ) := by
        simpa only [F, one_mul] using norm_mul_le_of_le (χ.norm_le_one d) hsum
      _ ≤ (Y : ℝ) / (d : ℝ) := Nat.cast_div_le
      _ = _ := div_eq_mul_inv _ _
  have hsmallMass :
      (∑ d ∈ S.filter (fun d : ℕ => (d : ℝ) ≤ Real.sqrt (Y : ℝ)),
        (d : ℝ)⁻¹) ≤ (r.divisors.card : ℝ) := by
    apply (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun d _ _ => inv_nonneg.mpr (Nat.cast_nonneg d))).trans
    exact hmass
  have hlargeMass :
      (∑ d ∈ S.filter (fun d : ℕ => ¬ (d : ℝ) ≤ Real.sqrt (Y : ℝ)),
        (d : ℝ)⁻¹) ≤ E * (r.divisors.card : ℝ) ^ 2 := by
    have htail' :
        (∑ d ∈ S.filter (fun d : ℕ => ¬ (d : ℝ) ≤ Real.sqrt (Y : ℝ)),
          (d : ℝ)⁻¹) ≤
            Real.sqrt (Y : ℝ) ^ (-(1 / 2 : ℝ)) * (r.divisors.card : ℝ) ^ 2 := by
      simpa only [S, Finset.filter_filter, not_le] using htail
    exact htail'.trans (mul_le_mul_of_nonneg_right htailDecay (sq_nonneg _))
  have hsmall :
      ‖∑ d ∈ S.filter (fun d : ℕ => (d : ℝ) ≤ Real.sqrt (Y : ℝ)), F d‖ ≤
        C₀ * (r.divisors.card : ℝ) ^ 2 * (Y : ℝ) * E := by
    calc
      _ ≤ ∑ d ∈ S.filter (fun d : ℕ => (d : ℝ) ≤ Real.sqrt (Y : ℝ)),
          (C₀ * (Y : ℝ) * E₀) * (d : ℝ)⁻¹ := by
        apply norm_sum_le_of_le
        intro d hd
        exact hinner d (Finset.mem_filter.mp hd).1 (Finset.mem_filter.mp hd).2
      _ = (C₀ * (Y : ℝ) * E₀) *
          ∑ d ∈ S.filter (fun d : ℕ => (d : ℝ) ≤ Real.sqrt (Y : ℝ)),
            (d : ℝ)⁻¹ := (Finset.mul_sum _ _ _).symm
      _ ≤ (C₀ * (Y : ℝ) * E₀) * (r.divisors.card : ℝ) :=
        mul_le_mul_of_nonneg_left hsmallMass (by positivity)
      _ ≤ (C₀ * (Y : ℝ)) * (E * (r.divisors.card : ℝ) ^ 2) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul hEcompare htauSq (Nat.cast_nonneg _) hEpos.le) (by positivity)
      _ = _ := by ring
  have hlarge :
      ‖∑ d ∈ S.filter (fun d : ℕ => ¬ (d : ℝ) ≤ Real.sqrt (Y : ℝ)), F d‖ ≤
        (r.divisors.card : ℝ) ^ 2 * (Y : ℝ) * E := by
    calc
      _ ≤ ∑ d ∈ S.filter (fun d : ℕ => ¬ (d : ℝ) ≤ Real.sqrt (Y : ℝ)),
          (Y : ℝ) * (d : ℝ)⁻¹ :=
        norm_sum_le_of_le _ (fun d _ => htrivial d)
      _ = (Y : ℝ) *
          ∑ d ∈ S.filter (fun d : ℕ => ¬ (d : ℝ) ≤ Real.sqrt (Y : ℝ)),
            (d : ℝ)⁻¹ := (Finset.mul_sum _ _ _).symm
      _ ≤ (Y : ℝ) * (E * (r.divisors.card : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hlargeMass (Nat.cast_nonneg Y)
      _ = _ := by ring
  rw [moebius_coprime_character_sum_eq_supported_convolution r Y q hr χ]
  change ‖∑ d ∈ S, F d‖ ≤ (C₀ + 1) * (r.divisors.card : ℝ) ^ 2 * (Y : ℝ) * E
  rw [← Finset.sum_filter_add_sum_filter_not S
    (fun d : ℕ => (d : ℝ) ≤ Real.sqrt (Y : ℝ)) F]
  calc
    _ ≤ C₀ * (r.divisors.card : ℝ) ^ 2 * (Y : ℝ) * E +
        (r.divisors.card : ℝ) ^ 2 * (Y : ℝ) * E :=
      norm_add_le_of_le hsmall hlarge
    _ = _ := by ring

theorem truncated_moebius_interval_coefficient_siegelWalfisz
    (δ H Cψ Eψ : ℝ)
    (hδ : 0 < δ) (hH : 0 < H) (hCψ : 0 < Cψ) (hEψ : 0 ≤ Eψ) :
    ∀ A : ℝ, 0 < A → ∃ C X₀ : ℝ, 0 < C ∧ Real.exp 1 ≤ X₀ ∧
      ∀ x : ℝ, X₀ ≤ x →
        ∀ N U : ℝ, x ^ δ ≤ N →
          ∀ L R : ℕ, (R : ℝ) ≤ H * N →
            ∀ ψ : ℝ → ℂ, ContDiff ℝ 1 ψ →
              (∀ t ∈ Set.Icc (0 : ℝ) H,
                ‖ψ t‖ ≤ Cψ * (Real.log x) ^ Eψ ∧
                ‖deriv ψ t‖ ≤ Cψ * (Real.log x) ^ Eψ) →
              ∀ q r a : ℕ, 0 < q → 0 < r → Nat.Coprime a q →
                let f : ℕ →₀ ℂ :=
                  ∑ n ∈ Finset.Icc L R,
                    Finsupp.single n
                      (if (n : ℝ) ≤ U then
                        (ArithmeticFunction.moebius n : ℂ) * ψ ((n : ℝ) / N)
                      else 0)
                ‖fullDiscrepancy
                    (f.filter (fun n => Nat.Coprime n r)) q a‖ ≤
                  C * ((q * r).divisors.card : ℝ) ^ 2 * N / (Real.log x) ^ A := by
  classical
  let v : ℕ → ℕ → ℂ := fun r n =>
    if Nat.Coprime n r then (ArithmeticFunction.moebius n : ℂ) else 0
  let z : ℕ → ℕ → ℕ → ℕ → ℂ := fun q r a n =>
    (if n % q = a % q then v r n else 0) -
      (if Nat.Coprime n q then v r n else 0) / (q.totient : ℂ)
  have hv (r n : ℕ) : ‖v r n‖ ≤ 1 := by
    dsimp [v]
    split_ifs
    · exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
    · simp
  have htauone (q : ℕ) (hq : q ≠ 0) : (1 : ℝ) ≤ q.divisors.card := by
    exact_mod_cast Finset.one_le_card.mpr ⟨1, Nat.one_mem_divisors.mpr hq⟩
  have htaumono (m n : ℕ) (hn : n ≠ 0) (hmn : m ∣ n) :
      (m.divisors.card : ℝ) ≤ n.divisors.card := by
    exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd hn hmn)
  have hmass (q r a T : ℕ) :
      (∑ n ∈ Finset.range T, z q r a n) =
        (∑ n ∈ Finset.range T with n % q = a % q, v r n) -
          (∑ n ∈ Finset.range T with Nat.Coprime n q, v r n) /
            (q.totient : ℂ) := by
    simp [z, Finset.sum_sub_distrib, Finset.sum_div, Finset.sum_filter]
  have hshort (q r a T : ℕ) (hq : 0 < q) :
      ‖∑ n ∈ Finset.range T, z q r a n‖ ≤ 2 * (T : ℝ) := by
    have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
    have hφone : (1 : ℝ) ≤ q.totient := by
      exact_mod_cast Nat.totient_pos.mpr hq
    have hterm (n : ℕ) : ‖z q r a n‖ ≤ 2 := by
      have hfirst : ‖if n % q = a % q then v r n else 0‖ ≤ 1 := by
        split_ifs
        · exact hv r n
        · simp
      have hsecond : ‖(if Nat.Coprime n q then v r n else 0) /
          (q.totient : ℂ)‖ ≤ 1 := by
        rw [norm_div, Complex.norm_natCast]
        apply (div_le_one hφ).mpr
        by_cases hn : Nat.Coprime n q
        · rw [ite_eq_left hn]
          exact (hv r n).trans hφone
        · rw [ite_eq_right hn, norm_zero]
          exact hφ.le
      simpa only [one_add_one_eq_two] using norm_sub_le_of_le hfirst hsecond
    calc
      _ ≤ ∑ _n ∈ Finset.range T, (2 : ℝ) := norm_sum_le_of_le _ (fun n _ => hterm n)
      _ = _ := by simp [mul_comm]
  have hlarge (q r a T : ℕ) (hq : 0 < q) :
      ‖∑ n ∈ Finset.range T, z q r a n‖ ≤
        2 * (q.divisors.card : ℝ) * T / q + 1 := by
    have hqR : (0 : ℝ) < q := by exact_mod_cast hq
    have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
    have htau := htauone q hq.ne'
    have hcard : (((Finset.range T).filter (fun n => n % q = a % q)).card : ℝ) ≤
        (T : ℝ) / q + 1 := by
      have hn : ((Finset.range T).filter (fun n => n % q = a % q)).card ≤ T / q + 1 := by
        have hcount := Nat.count_modEq_card T hq a
        rw [Nat.count_eq_card_filter_range] at hcount
        change ((Finset.range T).filter (fun n : ℕ => n % q = a % q)).card =
          T / q + (if a % q < T % q then 1 else 0) at hcount
        rw [hcount]
        split_ifs <;> omega
      calc
        _ ≤ ((T / q + 1 : ℕ) : ℝ) := by exact_mod_cast hn
        _ ≤ _ := by
          push_cast
          linarith only [Nat.cast_div_le (m := T) (n := q) (α := ℝ)]
    have hfirst : ‖∑ n ∈ Finset.range T with n % q = a % q, v r n‖ ≤
        (T : ℝ) / q + 1 := by
      calc
        _ ≤ ∑ _n ∈ (Finset.range T).filter (fun n => n % q = a % q), (1 : ℝ) :=
          norm_sum_le_of_le _ (fun n _ => hv r n)
        _ = (((Finset.range T).filter (fun n => n % q = a % q)).card : ℝ) := by simp
        _ ≤ _ := hcard
    have hsecond : ‖∑ n ∈ Finset.range T with Nat.Coprime n q, v r n‖ ≤ (T : ℝ) := by
      calc
        _ ≤ ∑ _n ∈ (Finset.range T).filter (fun n => Nat.Coprime n q), (1 : ℝ) :=
          norm_sum_le_of_le _ (fun n _ => hv r n)
        _ = (((Finset.range T).filter (fun n => Nat.Coprime n q)).card : ℝ) := by simp
        _ ≤ T := by
          exact_mod_cast (show ((Finset.range T).filter
            (fun n => Nat.Coprime n q)).card ≤ T by
              simpa using Finset.card_filter_le (Finset.range T) (fun n => Nat.Coprime n q))
    have hinv : (q.totient : ℝ)⁻¹ ≤ (q.divisors.card : ℝ) / q := by
      apply (le_div_iff₀ hqR).mpr
      simpa [div_eq_mul_inv, mul_comm] using
        div_totient_le_card_divisors q
    rw [hmass]
    calc
      _ ≤ (T : ℝ) / q + 1 + T / (q.totient : ℝ) := by
        apply norm_sub_le_of_le hfirst
        rw [norm_div, Complex.norm_natCast]
        exact div_le_div_of_nonneg_right hsecond hφ.le
      _ ≤ (q.divisors.card : ℝ) * T / q + 1 +
          (q.divisors.card : ℝ) * T / q := by
        apply add_le_add
        · apply add_le_add _ le_rfl
          apply div_le_div_of_nonneg_right _ hqR.le
          simpa using mul_le_mul_of_nonneg_right htau (Nat.cast_nonneg T)
        · simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
            mul_le_mul_of_nonneg_left hinv (Nat.cast_nonneg T)
      _ = _ := by ring
  have hcharacter (q r a T : ℕ) (hq : 0 < q) (ha : Nat.Coprime a q)
      (B : ℝ) (hB : 0 ≤ B)
      (hχ : ∀ χ : DirichletCharacter ℂ q,
        ‖∑ n ∈ Finset.range T, χ n * v r n‖ ≤ B) :
      ‖∑ n ∈ Finset.range T, z q r a n‖ ≤ 2 * B := by
    have : NeZero q := ⟨hq.ne'⟩
    have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
    have hφone : (1 : ℝ) ≤ q.totient := by
      exact_mod_cast Nat.totient_pos.mpr hq
    have hφC : (q.totient : ℂ) ≠ 0 := by exact_mod_cast hφ.ne'
    have haunit : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).mpr ha
    have horth (n : ℕ) :
        (∑ χ : DirichletCharacter ℂ q, χ ((a : ZMod q)⁻¹) * χ n) =
          if n % q = a % q then (q.totient : ℂ) else 0 := by
      simpa only [ZMod.natCast_eq_natCast_iff', eq_comm] using
        DirichletCharacter.sum_char_inv_mul_char_eq ℂ haunit (n : ZMod q)
    have havg :
        (∑ n ∈ Finset.range T with n % q = a % q, v r n) =
          (q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q,
            χ ((a : ZMod q)⁻¹) * ∑ n ∈ Finset.range T, χ n * v r n := by
      rw [Finset.mul_sum]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro n hn
      calc
        _ = (q.totient : ℂ)⁻¹ *
            ((∑ χ : DirichletCharacter ℂ q, χ ((a : ZMod q)⁻¹) * χ n) * v r n) := by
          rw [horth]
          split_ifs <;> simp [hφC]
        _ = _ := by
          rw [Finset.sum_mul, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro χ hχmem
          ring
    have hfirst : ‖∑ n ∈ Finset.range T with n % q = a % q, v r n‖ ≤ B := by
      have hcardNat : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
        simpa only [Nat.card_eq_fintype_card] using
          DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
      have hcard : (Fintype.card (DirichletCharacter ℂ q) : ℝ) = q.totient := by
        exact_mod_cast hcardNat
      rw [havg, norm_mul, norm_inv, Complex.norm_natCast]
      calc
        _ ≤ (q.totient : ℝ)⁻¹ * ∑ _χ : DirichletCharacter ℂ q, B := by
          apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hφ.le)
          apply norm_sum_le_of_le
          intro χ hχmem
          simpa only [one_mul] using norm_mul_le_of_le (χ.norm_le_one _) (hχ χ)
        _ = B := by simp [hcard, hφ.ne']
    have hprincipal : (∑ n ∈ Finset.range T with Nat.Coprime n q, v r n) =
        ∑ n ∈ Finset.range T, (1 : DirichletCharacter ℂ q) n * v r n := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro n hn
      by_cases hcop : Nat.Coprime n q
      · simp [hcop, MulChar.one_apply ((ZMod.isUnit_iff_coprime n q).mpr hcop)]
      · have hunit : ¬ IsUnit (n : ZMod q) := by
          simpa only [ZMod.isUnit_iff_coprime] using hcop
        simp [hcop, MulChar.map_nonunit _ hunit]
    rw [hmass]
    calc
      _ ≤ B + B := by
        apply norm_sub_le_of_le hfirst
        rw [norm_div, Complex.norm_natCast, hprincipal]
        exact (div_le_div_of_nonneg_right (hχ 1) hφ.le).trans (div_le_self hB hφone)
      _ = _ := by ring
  have hlogpow (P d : ℝ) (hd : 0 < d) :
      ∀ᶠ x : ℝ in Filter.atTop, (Real.log x) ^ P ≤ x ^ d := by
    have he := (isLittleO_log_rpow_rpow_atTop P hd).eventuallyLE
    filter_upwards [he, Filter.eventually_ge_atTop (1 : ℝ)] with x hx hxone
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg
      (Real.log_nonneg hxone) _), abs_of_nonneg
      (Real.rpow_nonneg (zero_le_one.trans hxone) _)] using hx
  have hall (P : ℝ) (hP : 0 < P) :
      ∃ C : ℝ, 0 < C ∧ ∃ Y : ℕ, 4 ≤ Y ∧
        ∀ y : ℕ, Y ≤ y → ∀ q r a : ℕ, 0 < q → 0 < r → Nat.Coprime a q →
          ‖∑ n ∈ Finset.range (y + 1), z q r a n‖ ≤
            C * ((q * r).divisors.card : ℝ) ^ 2 * (y : ℝ) /
              (Real.log (y : ℝ)) ^ P := by
    obtain ⟨C, c, hC, hc, X, hX, hsw⟩ :=
      moebius_coprime_character_siegelWalfisz P hP
    have hdecay : ∀ᶠ y : ℕ in Filter.atTop,
        Real.exp (-c * Real.sqrt (Real.log (y : ℝ))) ≤
          1 / (Real.log (y : ℝ)) ^ P := by
      have he := (tendsto_natCast_atTop_atTop :
        Filter.Tendsto (fun n : ℕ => (n : ℝ)) Filter.atTop Filter.atTop).eventually
          (eventually_exp_neg_sqrt_log_mul_rpow_le_rpow P 0 c hc)
      filter_upwards [he, Filter.eventually_ge_atTop (2 : ℕ)] with y hy hy2
      have hL : 0 ≤ Real.log (y : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ y by omega))
      simpa [Real.rpow_neg hL, one_div] using hy
    have habsorb : ∀ᶠ y : ℕ in Filter.atTop, (Real.log (y : ℝ)) ^ P ≤ (y : ℝ) := by
      simpa using (tendsto_natCast_atTop_atTop :
        Filter.Tendsto (fun n : ℕ => (n : ℝ)) Filter.atTop Filter.atTop).eventually
          (hlogpow P 1 zero_lt_one)
    obtain ⟨Y, hY⟩ := Filter.eventually_atTop.mp (hdecay.and habsorb)
    refine ⟨2 * C + 5, by positivity, max X Y, hX.trans (le_max_left _ _), ?_⟩
    intro y hy q r a hq hr ha
    have : NeZero q := ⟨hq.ne'⟩
    have hyX : X ≤ y := (le_max_left _ _).trans hy
    have hyY : Y ≤ y := (le_max_right _ _).trans hy
    have hy4 : 4 ≤ y := hX.trans hyX
    have hyone : (1 : ℝ) ≤ y := by exact_mod_cast (show 1 ≤ y by omega)
    have hypos : (0 : ℝ) < y := zero_lt_one.trans_le hyone
    have hL : 0 < Real.log (y : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < y by omega))
    have hpow : 0 < (Real.log (y : ℝ)) ^ P := Real.rpow_pos_of_pos hL P
    have hqr : q * r ≠ 0 := Nat.mul_ne_zero hq.ne' hr.ne'
    have htau := htauone (q * r) hqr
    have htaur := htaumono r (q * r) hqr (Nat.dvd_mul_left r q)
    have htauq := htaumono q (q * r) hqr (Nat.dvd_mul_right q r)
    have htau2 : (1 : ℝ) ≤ ((q * r).divisors.card : ℝ) ^ 2 := one_le_pow₀ htau
    have htauq2 : (q.divisors.card : ℝ) ≤ ((q * r).divisors.card : ℝ) ^ 2 :=
      htauq.trans (le_self_pow₀ htau two_ne_zero)
    obtain ⟨hdec, hlog⟩ := hY y hyY
    by_cases hsmall : (q : ℝ) ≤ (Real.log (y : ℝ)) ^ P
    · let B : ℝ := C * (r.divisors.card : ℝ) ^ 2 * (y : ℝ) *
        Real.exp (-c * Real.sqrt (Real.log (y : ℝ)))
      have hB : 0 ≤ B := by dsimp [B]; positivity
      have hchars (χ : DirichletCharacter ℂ q) :
          ‖∑ n ∈ Finset.range (y + 1), χ n * v r n‖ ≤ B := by
        have hid : (∑ n ∈ Finset.range (y + 1), χ n * v r n) =
            ∑ n ∈ Finset.Icc 1 y,
              if Nat.Coprime n r then χ n * (ArithmeticFunction.moebius n : ℂ) else 0 := by
          have hh := Finset.sum_range_add_sum_Ico
            (fun n : ℕ => χ n * v r n) (show 1 ≤ y + 1 by omega)
          simpa [v, mul_ite, Finset.Ico_add_one_right_eq_Icc] using hh.symm
        rw [hid]
        exact hsw y hyX q r χ hr hsmall
      apply (hcharacter q r a (y + 1) hq ha B hB hchars).trans
      calc
        2 * B ≤ 2 * C * ((q * r).divisors.card : ℝ) ^ 2 * (y : ℝ) *
            (1 / (Real.log (y : ℝ)) ^ P) := by
          dsimp [B]
          have htaupow := pow_le_pow_left₀ (Nat.cast_nonneg r.divisors.card) htaur 2
          have hh := mul_le_mul
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htaupow hC.le) hypos.le)
            hdec (Real.exp_pos _).le (by positivity :
              0 ≤ C * ((q * r).divisors.card : ℝ) ^ 2 * (y : ℝ))
          simpa only [mul_assoc] using
            mul_le_mul_of_nonneg_left hh (by norm_num : (0 : ℝ) ≤ 2)
        _ ≤ (2 * C + 5) * ((q * r).divisors.card : ℝ) ^ 2 * (y : ℝ) /
            (Real.log (y : ℝ)) ^ P := by
          rw [mul_one_div]
          gcongr
          linarith only [hC]
    · have hqR : (0 : ℝ) < q := by exact_mod_cast hq
      have hPq : (Real.log (y : ℝ)) ^ P ≤ q := (lt_of_not_ge hsmall).le
      have hsucc : ((y + 1 : ℕ) : ℝ) ≤ 2 * (y : ℝ) := by
        push_cast
        linarith only [hyone]
      have hdiv : (y : ℝ) / q ≤ (y : ℝ) / (Real.log (y : ℝ)) ^ P :=
        div_le_div_of_nonneg_left hypos.le hpow hPq
      have hunit : 1 ≤ ((q * r).divisors.card : ℝ) ^ 2 * (y : ℝ) /
          (Real.log (y : ℝ)) ^ P := by
        apply (one_le_div₀ hpow).mpr
        exact hlog.trans (by simpa using mul_le_mul_of_nonneg_right htau2 hypos.le)
      calc
        _ ≤ 2 * (q.divisors.card : ℝ) * ((y + 1 : ℕ) : ℝ) / q + 1 :=
          hlarge q r a (y + 1) hq
        _ ≤ 4 * (q.divisors.card : ℝ) * (y : ℝ) / q + 1 := by
          have hh := div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsucc
              (by positivity : 0 ≤ 2 * (q.divisors.card : ℝ))) hqR.le
          calc
            _ ≤ 2 * (q.divisors.card : ℝ) * (2 * (y : ℝ)) / q + 1 :=
              (add_le_add) hh le_rfl
            _ = _ := by ring
        _ ≤ 4 * ((q * r).divisors.card : ℝ) ^ 2 * (y : ℝ) /
            (Real.log (y : ℝ)) ^ P + 1 := by
          have hh := mul_le_mul
            (mul_le_mul_of_nonneg_left htauq2 (by norm_num : (0 : ℝ) ≤ 4))
            hdiv (div_nonneg hypos.le hqR.le) (by positivity)
          simpa [mul_div_assoc] using add_le_add hh (le_refl (1 : ℝ))
        _ ≤ 5 * ((q * r).divisors.card : ℝ) ^ 2 * (y : ℝ) /
            (Real.log (y : ℝ)) ^ P := by
          calc
            _ = 4 * (((q * r).divisors.card : ℝ) ^ 2 * (y : ℝ) /
                (Real.log (y : ℝ)) ^ P) + 1 := by ring
            _ ≤ 4 * (((q * r).divisors.card : ℝ) ^ 2 * (y : ℝ) /
                (Real.log (y : ℝ)) ^ P) +
                ((q * r).divisors.card : ℝ) ^ 2 * (y : ℝ) /
                  (Real.log (y : ℝ)) ^ P := add_le_add le_rfl hunit
            _ = _ := by ring
        _ ≤ (2 * C + 5) * ((q * r).divisors.card : ℝ) ^ 2 * (y : ℝ) /
            (Real.log (y : ℝ)) ^ P := by gcongr; linarith only [hC]
  intro A hA
  let P : ℝ := A + Eψ
  have hP : 0 < P := by dsimp [P]; linarith only [hA, hEψ]
  obtain ⟨C₀, hC₀, Y, hY, hbound⟩ := hall P hP
  let d : ℝ := δ / 2
  have hd : 0 < d := by dsimp [d]; positivity
  have hdP : 0 < d ^ P := Real.rpow_pos_of_pos hd P
  let K : ℝ := 4 + C₀ * H / d ^ P
  have hKfour : 4 ≤ K := by
    have hh : 0 ≤ C₀ * H / d ^ P := by positivity
    dsimp [K]
    linarith only [hh]
  have hK : 0 < K := by linarith only [hKfour]
  have hevent : ∀ᶠ x : ℝ in Filter.atTop,
      Real.exp 1 ≤ x ∧ (Y : ℝ) ≤ x ^ d ∧ (Real.log x) ^ P ≤ x ^ d := by
    filter_upwards [Filter.eventually_ge_atTop (Real.exp 1),
      (tendsto_rpow_atTop hd).eventually_ge_atTop (Y : ℝ), hlogpow P d hd]
      with x hx hy hl
    exact ⟨hx, hy, hl⟩
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp hevent
  refine ⟨2 * K * (1 + H) * Cψ, max X (Real.exp 1), by positivity,
    le_max_right _ _, ?_⟩
  intro x hx N U hN L R hR ψ hψ hψbound q r a hq hr ha
  have hxX : X ≤ x := (le_max_left _ _).trans hx
  obtain ⟨hxexp, hthreshold, habsorb⟩ := hX x hxX
  have hxone : 1 < x := (Real.one_lt_exp_iff.mpr zero_lt_one).trans_le hxexp
  have hxpos : 0 < x := zero_lt_one.trans hxone
  have hlog : 0 < Real.log x := Real.log_pos hxone
  have hPow : 0 < (Real.log x) ^ P := Real.rpow_pos_of_pos hlog P
  have hNpos : 0 < N := (Real.rpow_pos_of_pos hxpos δ).trans_le hN
  have hqr : q * r ≠ 0 := Nat.mul_ne_zero hq.ne' hr.ne'
  have htau := htauone (q * r) hqr
  have htau2 : (1 : ℝ) ≤ ((q * r).divisors.card : ℝ) ^ 2 := one_le_pow₀ htau
  have hYone : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast (show 1 ≤ Y by omega)
  have hpowerone : (1 : ℝ) ≤ x ^ d := hYone.trans hthreshold
  let B : ℝ := K * ((q * r).divisors.card : ℝ) ^ 2 * N / (Real.log x) ^ P
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hprefix (T : ℕ) (hT : (T : ℝ) ≤ H * N) :
      ‖∑ n ∈ Finset.range (T + 1), z q r a n‖ ≤ B := by
    have hcoeff : 4 ≤ K * ((q * r).divisors.card : ℝ) ^ 2 :=
      hKfour.trans (by simpa using mul_le_mul_of_nonneg_left htau2 hK.le)
    by_cases hsmall : (T : ℝ) < x ^ d
    · have hsucc : ((T + 1 : ℕ) : ℝ) ≤ 2 * x ^ d := by
        push_cast
        linarith only [hsmall, hpowerone]
      have hsquare : x ^ d * x ^ d = x ^ δ := by
        rw [← Real.rpow_add hxpos]
        congr 1
        dsimp [d]
        ring
      have hmasssmall : x ^ d ≤ N / (Real.log x) ^ P := by
        apply (le_div_iff₀ hPow).mpr
        calc
          _ ≤ x ^ d * x ^ d :=
            mul_le_mul_of_nonneg_left habsorb (Real.rpow_nonneg hxpos.le _)
          _ = x ^ δ := hsquare
          _ ≤ N := hN
      calc
        _ ≤ 2 * ((T + 1 : ℕ) : ℝ) := hshort q r a (T + 1) hq
        _ ≤ 4 * x ^ d := by
          calc
            _ ≤ 2 * (2 * x ^ d) :=
              mul_le_mul_of_nonneg_left hsucc (by norm_num : (0 : ℝ) ≤ 2)
            _ = _ := by ring
        _ ≤ 4 * (N / (Real.log x) ^ P) :=
          mul_le_mul_of_nonneg_left hmasssmall (by norm_num)
        _ ≤ (K * ((q * r).divisors.card : ℝ) ^ 2) * (N / (Real.log x) ^ P) :=
          mul_le_mul_of_nonneg_right hcoeff (div_nonneg hNpos.le hPow.le)
        _ = B := by dsimp [B]; ring
    · have hlargeT : x ^ d ≤ (T : ℝ) := le_of_not_gt hsmall
      have hTY : Y ≤ T := by exact_mod_cast hthreshold.trans hlargeT
      have hlogscale : d * Real.log x ≤ Real.log (T : ℝ) := by
        have hh := Real.log_le_log (Real.rpow_pos_of_pos hxpos d) hlargeT
        rwa [Real.log_rpow hxpos] at hh
      have hden : d ^ P * (Real.log x) ^ P ≤ (Real.log (T : ℝ)) ^ P := by
        rw [← Real.mul_rpow hd.le hlog.le]
        exact Real.rpow_le_rpow (mul_nonneg hd.le hlog.le) hlogscale hP.le
      have hdenpos : 0 < d ^ P * (Real.log x) ^ P := mul_pos hdP hPow
      calc
        _ ≤ C₀ * ((q * r).divisors.card : ℝ) ^ 2 * (T : ℝ) /
            (Real.log (T : ℝ)) ^ P := hbound T hTY q r a hq hr ha
        _ ≤ C₀ * ((q * r).divisors.card : ℝ) ^ 2 * (H * N) /
            (d ^ P * (Real.log x) ^ P) := by
          exact div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_left hT (by positivity)) hdenpos hden
        _ = (C₀ * H / d ^ P) * ((q * r).divisors.card : ℝ) ^ 2 * N /
            (Real.log x) ^ P := by ring
        _ ≤ B := by
          dsimp [B]
          apply div_le_div_of_nonneg_right _ hPow.le
          apply mul_le_mul_of_nonneg_right _ hNpos.le
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
          dsimp [K]
          linarith only
  have hintervalAbel (z : ℕ → ℂ) (B : ℝ) (hB : 0 ≤ B)
      (hprefix : ∀ T : ℕ, (T : ℝ) ≤ H * N →
        ‖∑ n ∈ Finset.range (T + 1), z n‖ ≤ B) :
      ‖∑ n ∈ Finset.Icc L R,
        if (n : ℝ) ≤ U then ψ ((n : ℝ) / N) * z n else 0‖ ≤
        2 * B * ((1 + H) * Cψ * (Real.log x) ^ Eψ) := by
    let W : ℝ := Cψ * (Real.log x) ^ Eψ
    have hW : 0 ≤ W :=
      (norm_nonneg (ψ 0)).trans (hψbound 0 ⟨le_rfl, hH.le⟩).1
    have hsample (i : ℕ) (hi : i ≤ R) : (i : ℝ) / N ∈ Set.Icc (0 : ℝ) H := by
      refine ⟨div_nonneg (Nat.cast_nonneg i) hNpos.le, (div_le_iff₀ hNpos).2 ?_⟩
      exact (show (i : ℝ) ≤ R by exact_mod_cast hi).trans hR
    have hweighted (K : ℕ) (hK : K ≤ R + 1) :
        ‖∑ n ∈ Finset.range K, ψ ((n : ℝ) / N) * z n‖ ≤
          B * ((1 + H) * W) := by
      cases K with
      | zero =>
          simp only [Finset.range_zero, Finset.sum_empty, norm_zero]
          positivity
      | succ K =>
          have hKR : K ≤ R := by omega
          have hKR' : (K : ℝ) ≤ H * N :=
            (show (K : ℝ) ≤ R by exact_mod_cast hKR).trans hR
          have hraw (j : ℕ) (hj : j ≤ K + 1) :
              ‖∑ n ∈ Finset.range j, z n‖ ≤ B := by
            cases j with
            | zero => simpa using hB
            | succ j =>
                have hjK : j ≤ K := by omega
                exact hprefix j
                  ((show (j : ℝ) ≤ K by exact_mod_cast hjK).trans hKR')
          have hstep (i : ℕ) (hi : i ∈ Finset.range K) :
              ‖ψ (((i + 1 : ℕ) : ℝ) / N) - ψ ((i : ℝ) / N)‖ ≤ W / N := by
            have hiK : i < K := Finset.mem_range.mp hi
            have hiR : i ≤ R := (Nat.le_of_lt hiK).trans hKR
            have hiR' : i + 1 ≤ R := (Nat.succ_le_of_lt hiK).trans hKR
            calc
              _ ≤ W * ‖(((i + 1 : ℕ) : ℝ) / N) - (i : ℝ) / N‖ :=
                Convex.norm_image_sub_le_of_norm_deriv_le
                  (fun t _ => hψ.differentiable_one t)
                  (fun t ht => (hψbound t ht).2) (convex_Icc 0 H)
                  (hsample i hiR) (hsample (i + 1) hiR')
              _ = W / N := by
                rw [Nat.cast_add, Nat.cast_one, add_div, add_sub_cancel_left,
                  Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hNpos)]
                ring
          have hvariation :
              (∑ i ∈ Finset.range K,
                ‖ψ (((i + 1 : ℕ) : ℝ) / N) - ψ ((i : ℝ) / N)‖) ≤ H * W := by
            calc
              _ ≤ ∑ _i ∈ Finset.range K, W / N :=
                Finset.sum_le_sum hstep
              _ = (K : ℝ) * (W / N) := by simp
              _ = W * ((K : ℝ) / N) := by ring
              _ ≤ W * H := mul_le_mul_of_nonneg_left (hsample K hKR).2 hW
              _ = H * W := mul_comm _ _
          have hAbel :
              ‖∑ n ∈ Finset.range (K + 1), ψ ((n : ℝ) / N) * z n‖ ≤
                B * (‖ψ ((K : ℝ) / N)‖ +
                  ∑ i ∈ Finset.range K,
                    ‖ψ (((i + 1 : ℕ) : ℝ) / N) - ψ ((i : ℝ) / N)‖) := by
            simpa only [Nat.add_sub_cancel, smul_eq_mul] using
              norm_sum_range_smul_le_of_partial_sum_bound
                (fun n : ℕ => ψ ((n : ℝ) / N)) z (K + 1) B hraw
          calc
            _ ≤ B * (‖ψ ((K : ℝ) / N)‖ +
                ∑ i ∈ Finset.range K,
                  ‖ψ (((i + 1 : ℕ) : ℝ) / N) - ψ ((i : ℝ) / N)‖) := hAbel
            _ ≤ B * (W + H * W) := mul_le_mul_of_nonneg_left
              (add_le_add (hψbound _ (hsample K hKR)).1 hvariation) hB
            _ = B * ((1 + H) * W) := by ring
    suffices h :
        ‖∑ n ∈ Finset.Icc L R,
          if (n : ℝ) ≤ U then ψ ((n : ℝ) / N) * z n else 0‖ ≤
          2 * B * ((1 + H) * W) by
      simpa only [W, mul_assoc] using h
    by_cases hU : 0 ≤ U
    · let T : ℕ := min R (Nat.floor U)
      have hTR : T ≤ R := min_le_left _ _
      have hcut :
          (∑ n ∈ Finset.Icc L R,
            if (n : ℝ) ≤ U then ψ ((n : ℝ) / N) * z n else 0) =
          ∑ n ∈ Finset.Icc L T, ψ ((n : ℝ) / N) * z n := by
        rw [← Finset.sum_filter]
        apply Finset.sum_congr
        · ext n
          simp [T, Nat.le_floor_iff hU, and_assoc]
        · intro n hn
          rfl
      rw [hcut]
      by_cases hLT : L ≤ T
      · calc
          _ = ‖(∑ n ∈ Finset.range (T + 1), ψ ((n : ℝ) / N) * z n) -
              ∑ n ∈ Finset.range L, ψ ((n : ℝ) / N) * z n‖ := by
            congr 1
            rw [← Finset.Ico_add_one_right_eq_Icc]
            exact Finset.sum_Ico_eq_sub
              (fun n : ℕ => ψ ((n : ℝ) / N) * z n)
              (show L ≤ T + 1 from Nat.le_succ_of_le hLT)
          _ ≤ B * ((1 + H) * W) + B * ((1 + H) * W) :=
            norm_sub_le_of_le
              (hweighted (T + 1) (Nat.succ_le_succ hTR))
              (hweighted L (hLT.trans (hTR.trans (Nat.le_succ R))))
          _ = 2 * B * ((1 + H) * W) := by ring
      · rw [Finset.Icc_eq_empty_of_lt (lt_of_not_ge hLT), Finset.sum_empty, norm_zero]
        positivity
    · have hzero :
          (∑ n ∈ Finset.Icc L R,
            if (n : ℝ) ≤ U then ψ ((n : ℝ) / N) * z n else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro n hn
        exact ite_eq_right (not_le.mpr ((lt_of_not_ge hU).trans_le (Nat.cast_nonneg n)))
      rw [hzero, norm_zero]
      positivity
  let f : ℕ →₀ ℂ :=
    ∑ n ∈ Finset.Icc L R,
      Finsupp.single n
        (if (n : ℝ) ≤ U then
          (ArithmeticFunction.moebius n : ℂ) * ψ ((n : ℝ) / N) else 0)
  have hMass (pred : ℕ → Prop) [DecidablePred pred] :
      (f.filter (fun n => Nat.Coprime n r)).sum
          (fun n c => if pred n then c else 0) =
        ∑ n ∈ Finset.Icc L R,
          if (n : ℝ) ≤ U then
            ψ ((n : ℝ) / N) * (if pred n then v r n else 0) else 0 := by
    dsimp only [f]
    rw [Finsupp.filter_sum,
      Finsupp.sum_finsetSum _ _ _ (fun n => by simp)
        (fun n b c => by by_cases hn : pred n <;> simp [hn])]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hrn : Nat.Coprime n r
    · rw [Finsupp.filter_single_of_pos (fun n => Nat.Coprime n r) hrn,
        Finsupp.sum_single_index (by simp)]
      by_cases hU : (n : ℝ) ≤ U <;> by_cases hpred : pred n <;>
        simp [hU, hpred, v, hrn, mul_comm]
    · rw [Finsupp.filter_single_of_neg (fun n => Nat.Coprime n r) hrn]
      simp [v, hrn]
  have hDiscrepancy :
      fullDiscrepancy
          (f.filter (fun n => Nat.Coprime n r)) q a =
        ∑ n ∈ Finset.Icc L R,
          if (n : ℝ) ≤ U then ψ ((n : ℝ) / N) * z q r a n else 0 := by
    change
      (f.filter (fun n => Nat.Coprime n r)).sum
          (fun n c => if n % q = a % q then c else 0) -
        (f.filter (fun n => Nat.Coprime n r)).sum
            (fun n c => if Nat.Coprime n q then c else 0) /
          (q.totient : ℂ) = _
    rw [hMass, hMass, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hU : (n : ℝ) ≤ U
    · simp only [hU, ite_eq_left, z]
      ring
    · simp [hU]
  have hfinite :
      ‖fullDiscrepancy
          (f.filter (fun n => Nat.Coprime n r)) q a‖ ≤
        2 * B * ((1 + H) * Cψ * (Real.log x) ^ Eψ) := by
    rw [hDiscrepancy]
    exact hintervalAbel (z q r a) B hB hprefix
  calc
    _ ≤ 2 * B * ((1 + H) * Cψ * (Real.log x) ^ Eψ) := hfinite
    _ = (2 * K * (1 + H) * Cψ) * ((q * r).divisors.card : ℝ) ^ 2 * N /
        (Real.log x) ^ A := by
      dsimp only [B, P]
      rw [Real.rpow_add hlog, div_mul_eq_div_div]
      calc
        _ = (((2 * K * (1 + H) * Cψ) *
              ((q * r).divisors.card : ℝ) ^ 2 * N /
              (Real.log x) ^ A) / (Real.log x) ^ Eψ) *
              (Real.log x) ^ Eψ := by
          simp only [div_eq_mul_inv]
          ac_rfl
        _ = _ := div_mul_cancel₀ _ (Real.rpow_pos_of_pos hlog Eψ).ne'

open Classical in
theorem exists_factoredNumbers_count_bound
    (σ ε : ℝ) (hσ : 0 < σ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ m X : ℕ, 0 < m →
      (((Finset.Icc 1 X).filter (fun n => n ∈ Nat.factoredNumbers m.primeFactors)).card : ℝ) ≤
        K * (m : ℝ) ^ ε * (X : ℝ) ^ σ := by
  let a : ℝ := (1 - (2 : ℝ) ^ (-σ))⁻¹
  have hden : 0 < 1 - (2 : ℝ) ^ (-σ) := sub_pos.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hσ))
  have ha : 1 ≤ a := (one_le_inv₀ hden).mpr
    (sub_le_self _ (Real.rpow_nonneg zero_le_two _))
  obtain ⟨K, hK, hbound⟩ :=
    exists_primeFactors_power_bound ha hε
  refine ⟨K, hK, ?_⟩
  intro m X hm
  have hcount :
      (∑ n ∈ Finset.Icc 1 X with n ∈ Nat.factoredNumbers m.primeFactors,
        (((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ 1) n : ℝ)) =
        (((Finset.Icc 1 X).filter
          (fun n => n ∈ Nat.factoredNumbers m.primeFactors)).card : ℝ) := by
    rw [Finset.sum_eq_card_nsmul (b := (1 : ℝ)), nsmul_eq_mul, mul_one]
    intro n hn
    simp only [pow_one, ArithmeticFunction.zeta_apply_ne
      (Nat.ne_zero_of_mem_factoredNumbers (Finset.mem_filter.mp hn).2),
      Nat.cast_one]
  have hpr : m.primeFactors.filter Nat.Prime = m.primeFactors :=
    Finset.filter_true_of_mem fun _ => Nat.prime_of_mem_primeFactors
  have hrankin := sum_zeta_pow_factoredNumbers_le_rankin 1 X m.primeFactors σ
    (by decide) hσ
  rw [hcount, hpr] at hrankin
  simp only [pow_one] at hrankin
  have hfactor (p : ℕ) (hp : p ∈ m.primeFactors) :
      0 ≤ (1 - (p : ℝ) ^ (-σ))⁻¹ ∧ (1 - (p : ℝ) ^ (-σ))⁻¹ ≤ a := by
    have hp2 : (2 : ℝ) ≤ p := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have hpow := Real.rpow_le_rpow_of_nonpos zero_lt_two hp2
      (neg_nonpos.mpr hσ.le)
    have hdenp : 0 < 1 - (p : ℝ) ^ (-σ) :=
      hden.trans_le (sub_le_sub_left hpow 1)
    exact ⟨inv_nonneg.mpr hdenp.le, inv_anti₀ hden (sub_le_sub_left hpow 1)⟩
  have hprod : (∏ p ∈ m.primeFactors, (1 - (p : ℝ) ^ (-σ))⁻¹) ≤
      a ^ m.primeFactors.card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun p hp => (hfactor p hp).1)
      (fun p hp => (hfactor p hp).2)
  calc
    _ ≤ (X : ℝ) ^ σ * ∏ p ∈ m.primeFactors, (1 - (p : ℝ) ^ (-σ))⁻¹ := hrankin
    _ ≤ (X : ℝ) ^ σ * (K * (m : ℝ) ^ ε) :=
      mul_le_mul_of_nonneg_left (hprod.trans (hbound m hm.ne'))
        (Real.rpow_nonneg (Nat.cast_nonneg X) σ)
    _ = _ := by ring

open Classical in
theorem eventually_factoredNumbers_card_subpower
    (C ε : ℝ) (hC : 0 < C) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in Filter.atTop, ∀ m X : ℕ,
      0 < m → (m : ℝ) ≤ x ^ C → (X : ℝ) ≤ x ^ C →
        (((Finset.Icc 1 X).filter (fun n => n ∈ Nat.factoredNumbers m.primeFactors)).card : ℝ) ≤
          x ^ ε := by
  let σ : ℝ := ε / (4 * C)
  have hσ : 0 < σ := div_pos hε (mul_pos zero_lt_four hC)
  obtain ⟨K, hK, hbound⟩ := exists_factoredNumbers_count_bound σ σ hσ hσ
  have hexp : C * σ + C * σ = ε / 2 := by
    dsimp only [σ]
    field_simp
    ring
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ),
    (tendsto_rpow_atTop (half_pos hε)).eventually_ge_atTop K] with x hx0 hxK
  intro m X hm hmx hXx
  have hmPow := Real.rpow_le_rpow (Nat.cast_nonneg m) hmx hσ.le
  have hXPow := Real.rpow_le_rpow (Nat.cast_nonneg X) hXx hσ.le
  rw [← Real.rpow_mul hx0.le] at hmPow hXPow
  calc
    _ ≤ K * (m : ℝ) ^ σ * (X : ℝ) ^ σ := hbound m X hm
    _ ≤ K * x ^ (C * σ) * x ^ (C * σ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hmPow hK.le) hXPow
        (Real.rpow_nonneg (Nat.cast_nonneg X) σ)
        (mul_nonneg hK.le (Real.rpow_nonneg hx0.le _))
    _ = K * x ^ (ε / 2) := by rw [mul_assoc, ← Real.rpow_add hx0, hexp]
    _ ≤ x ^ (ε / 2) * x ^ (ε / 2) :=
      mul_le_mul_of_nonneg_right hxK (Real.rpow_nonneg hx0.le _)
    _ = x ^ ε := by rw [← Real.rpow_add hx0, add_halves]

open Classical in
theorem eventually_full_supported_parts_card_subpower
    (C ε : ℝ) (hC : 0 < C) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in Filter.atTop, ∀ m : ℕ,
      0 < m → (m : ℝ) ≤ x ^ C → ∀ S : Finset ℤ,
        (∀ u ∈ S, u ≠ 0 ∧ (u.natAbs : ℝ) ≤ x ^ C) →
          ((S.image (fun u =>
            ∏ p ∈ m.primeFactors, p ^ (u.natAbs.factorization p))).card : ℝ) ≤ x ^ ε := by
  filter_upwards [eventually_factoredNumbers_card_subpower C ε hC hε] with x hxbound
  intro m hm hmx S hS
  let T : Finset ℕ := (Finset.Icc 1 ⌊x ^ C⌋₊).filter
    (fun n => n ∈ Nat.factoredNumbers m.primeFactors)
  have hsubset :
      S.image (fun u => ∏ p ∈ m.primeFactors, p ^ (u.natAbs.factorization p)) ⊆ T := by
    apply Finset.image_subset_iff.mpr
    intro u hu
    obtain ⟨hWpos, hWdvd, hWprimes, _, _⟩ :=
      primeFactors_prod_pow_factorization_dvd_and_coprime_div m u.natAbs hm.ne'
        (Int.natAbs_ne_zero.mpr (hS u hu).1)
    apply Finset.mem_filter.mpr
    constructor
    · refine Finset.mem_Icc.mpr ⟨hWpos, Nat.le_floor ?_⟩
      exact (Nat.cast_le.mpr (Nat.le_of_dvd
        (Int.natAbs_pos.mpr (hS u hu).1) hWdvd)).trans (hS u hu).2
    · apply Nat.mem_factoredNumbers_of_primeFactors_subset hWpos.ne'
      rw [hWprimes]
      exact Finset.inter_subset_right
  calc
    _ ≤ (T.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsubset)
    _ ≤ x ^ ε := hxbound m ⌊x ^ C⌋₊ hm hmx
      (Nat.floor_le ((Nat.cast_nonneg m).trans hmx))

theorem exists_finiteFragments_eq_small_add_weightedEmpirical
    (κ δ : ℝ) (hκ : 0 < κ) (hδ : 0 < δ)
    (ω : ℤ → ℕ × (ℕ → ℝ))
    (hω : ∀ (k : ℤ) (a : Fin (ω k).1),
      (2 : ℝ) ^ k < (ω k).2 a.val ∧
        (ω k).2 a.val ≤ κ ∧ (ω k).2 a.val ≤ (2 : ℝ) ^ (k + 1)) :
    let X := finiteFragments
      (fun k => weightedEmpirical (ω k).1 (fun a => (ω k).2 a.val))
    ∃ (Y : FiniteMeasure ℝ) (n : ℕ) (x : Fin n → ℝ),
      Y.restrict (Set.Ioc (0 : ℝ) δ) = Y ∧
        (∀ a, δ < x a ∧ x a ≤ κ) ∧ X = Y + weightedEmpirical n x := by
  classical
  let ξ : ℤ → FiniteMeasure ℝ := fun k =>
    weightedEmpirical (ω k).1 (fun a => (ω k).2 a.val)
  let M : Measure ℝ := Measure.sum (fun k => (ξ k : Measure ℝ))
  change ∃ (Y : FiniteMeasure ℝ) (n : ℕ) (x : Fin n → ℝ),
    Y.restrict (Set.Ioc (0 : ℝ) δ) = Y ∧
      (∀ a, δ < x a ∧ x a ≤ κ) ∧ finiteFragments ξ = Y + weightedEmpirical n x
  by_cases hM : IsFiniteMeasure M
  · let X : FiniteMeasure ℝ := ⟨M, hM⟩
    have hX : finiteFragments ξ = X := by
      change (if h : IsFiniteMeasure M then (⟨M, h⟩ : FiniteMeasure ℝ)
        else (0 : FiniteMeasure ℝ)) = X
      exact dite_eq_left hM
    rw [hX]
    obtain ⟨a, ha⟩ := exists_mem_Ioc_zpow hδ (by norm_num : (1 : ℝ) < 2)
    obtain ⟨b, hb⟩ := exists_mem_Ioc_zpow hκ (by norm_num : (1 : ℝ) < 2)
    let S : Finset ℤ := Finset.Icc a b
    let atom : ℝ → Measure ℝ := fun u => ENNReal.ofReal u • Measure.dirac u
    have hband (k : ℤ) (j : Fin (ω k).1) (hj : δ < (ω k).2 j.val) : k ∈ S := by
      apply Finset.mem_Icc.mpr
      constructor
      · by_contra hka
        have hk : k + 1 ≤ a := by omega
        have hle : (ω k).2 j.val ≤ (2 : ℝ) ^ a :=
          (hω k j).2.2.trans (zpow_le_zpow_right₀ (by norm_num) hk)
        exact (lt_trans ha.1 hj).not_ge hle
      · by_contra hbk
        have hk : b + 1 ≤ k := by omega
        have hle : κ ≤ (2 : ℝ) ^ k :=
          hb.2.trans (zpow_le_zpow_right₀ (by norm_num) hk)
        exact (lt_of_le_of_lt hle (hω k j).1).not_ge (hω k j).2.1
    have hrestrict (k : ℤ) :
        (ξ k : Measure ℝ).restrict (Set.Ioi δ) =
          ∑ j : Fin (ω k).1,
            if δ < (ω k).2 j.val then atom ((ω k).2 j.val) else 0 := by
      change (weightedEmpirical (ω k).1 (fun j => (ω k).2 j.val) : Measure ℝ).restrict
        (Set.Ioi δ) = _
      rw [coe_weightedEmpirical]
      conv_lhs =>
        rw [← Measure.sum_fintype, Measure.restrict_sum _ measurableSet_Ioi,
          Measure.sum_fintype]
      apply Finset.sum_congr rfl
      intro j _
      rw [Measure.restrict_smul, restrict_dirac]
      by_cases hj : δ < (ω k).2 j.val <;> simp [Set.mem_Ioi, hj, atom]
    have houtside (k : ℤ) (hk : k ∉ S) :
        (ξ k : Measure ℝ).restrict (Set.Ioi δ) = 0 := by
      rw [hrestrict]
      apply Finset.sum_eq_zero
      intro j _
      have hj : ¬δ < (ω k).2 j.val := fun hj => hk (hband k j hj)
      exact ite_eq_right hj
    have hcut : M.restrict (Set.Ioi δ) =
        ∑ k ∈ S, (ξ k : Measure ℝ).restrict (Set.Ioi δ) := by
      apply Measure.ext
      intro s hs
      change (Measure.sum (fun k => (ξ k : Measure ℝ))).restrict (Set.Ioi δ) s = _
      rw [Measure.restrict_sum _ measurableSet_Ioi, Measure.sum_apply _ hs,
        sum_apply]
      exact tsum_eq_sum (s := S) (fun k hk => by rw [houtside k hk]; rfl)
    let I := (k : S) × Fin (ω (k : ℤ)).1
    let mark : I → ℝ := fun v => (ω (v.1 : ℤ)).2 v.2.val
    let J := {v : I // δ < mark v}
    let n := Fintype.card J
    let e : J ≃ Fin n := Fintype.equivFin J
    let x : Fin n → ℝ := fun j => mark (e.symm j).val
    have htail : M.restrict (Set.Ioi δ) = (weightedEmpirical n x : Measure ℝ) := by
      calc
        M.restrict (Set.Ioi δ) =
            ∑ k ∈ S, (ξ k : Measure ℝ).restrict (Set.Ioi δ) := hcut
        _ = ∑ k : S, ∑ j : Fin (ω (k : ℤ)).1,
            if δ < (ω (k : ℤ)).2 j.val then atom ((ω (k : ℤ)).2 j.val) else 0 := by
          rw [← Finset.sum_coe_sort (s := S)
            (f := fun k => (ξ k : Measure ℝ).restrict (Set.Ioi δ))]
          exact Finset.sum_congr rfl fun k _ => hrestrict (k : ℤ)
        _ = ∑ v : I, if δ < mark v then atom (mark v) else 0 :=
          (Fintype.sum_sigma
            (fun v : I => if δ < mark v then atom (mark v) else 0)).symm
        _ = ∑ v : J, atom (mark v.val) := by
          rw [← Finset.sum_filter]
          exact Finset.sum_subtype
            (Finset.univ.filter (fun v : I => δ < mark v))
            (fun v => by simp) (fun v => atom (mark v))
        _ = (weightedEmpirical n x : Measure ℝ) := by
          rw [coe_weightedEmpirical]
          exact Fintype.sum_equiv e (fun v => atom (mark v.val))
            (fun j => atom (x j)) (fun v => by simp [x])
    have hpositive : M.restrict (Set.Ioi (0 : ℝ)) = M := by
      change (Measure.sum (fun k => (ξ k : Measure ℝ))).restrict (Set.Ioi (0 : ℝ)) =
        Measure.sum (fun k => (ξ k : Measure ℝ))
      rw [Measure.restrict_sum _ measurableSet_Ioi]
      apply congrArg Measure.sum
      funext k
      change (weightedEmpirical (ω k).1 (fun j => (ω k).2 j.val) : Measure ℝ).restrict
        (Set.Ioi (0 : ℝ)) = _
      simp only [ξ, coe_weightedEmpirical]
      conv_lhs =>
        rw [← Measure.sum_fintype, Measure.restrict_sum _ measurableSet_Ioi,
          Measure.sum_fintype]
      apply Finset.sum_congr rfl
      intro j _
      have hj : 0 < (ω k).2 j.val :=
        (zpow_pos (by norm_num : (0 : ℝ) < 2) k).trans (hω k j).1
      simp [Measure.restrict_smul, restrict_dirac, Set.mem_Ioi, hj]
    let Y := X.restrict (Set.Ioc (0 : ℝ) δ)
    refine ⟨Y, n, x, ?_, ?_, ?_⟩
    · apply FiniteMeasure.toMeasure_injective
      change (M.restrict (Set.Ioc (0 : ℝ) δ)).restrict (Set.Ioc (0 : ℝ) δ) =
        M.restrict (Set.Ioc (0 : ℝ) δ)
      rw [Measure.restrict_restrict measurableSet_Ioc, Set.inter_self]
    · intro j
      change δ < mark (e.symm j).val ∧ mark (e.symm j).val ≤ κ
      exact ⟨(e.symm j).property,
        (hω ((e.symm j).val.1 : ℤ) (e.symm j).val.2).2.1⟩
    · apply FiniteMeasure.toMeasure_injective
      change M = M.restrict (Set.Ioc (0 : ℝ) δ) + (weightedEmpirical n x : Measure ℝ)
      rw [← htail]
      have hdis : Disjoint (Set.Ioc (0 : ℝ) δ) (Set.Ioi δ) := by
        apply Set.disjoint_left.mpr
        intro u hu hv
        exact (not_lt_of_ge hu.2) hv
      have hunion : Set.Ioc (0 : ℝ) δ ∪ Set.Ioi δ = Set.Ioi (0 : ℝ) := by
        ext u
        constructor
        · rintro (hu | hu)
          · exact hu.1
          · exact hδ.trans hu
        · intro hu
          by_cases hud : u ≤ δ
          · exact Or.inl ⟨hu, hud⟩
          · exact Or.inr (lt_of_not_ge hud)
      calc
        M = M.restrict (Set.Ioi (0 : ℝ)) := hpositive.symm
        _ = M.restrict (Set.Ioc (0 : ℝ) δ) + M.restrict (Set.Ioi δ) := by
          rw [← hunion, Measure.restrict_union hdis measurableSet_Ioi]
  · have hX : finiteFragments ξ = 0 := by
      change (if h : IsFiniteMeasure M then (⟨M, h⟩ : FiniteMeasure ℝ)
        else (0 : FiniteMeasure ℝ)) = (0 : FiniteMeasure ℝ)
      exact dite_eq_right hM
    rw [hX]
    refine ⟨0, 0, (fun a => Fin.elim0 a), ?_, ?_, ?_⟩
    · apply FiniteMeasure.toMeasure_injective
      simp
    · intro a
      exact Fin.elim0 a
    · simp [weightedEmpirical]

theorem fragmentLaw_ae_finite_tail_elim
    (κ δ : ℝ) (hκ : 0 < κ) (hδ : 0 < δ) (d : ℕ)
    (P : (Fin d → FiniteMeasure ℝ) → Prop)
    (hP : MeasurableSet {X | P X})
    (hfinite : ∀ (Y : Fin d → FiniteMeasure ℝ) (n : Fin d → ℕ)
      (x : (i : Fin d) → Fin (n i) → ℝ),
      (∀ i, (Y i).restrict (Set.Ioc (0 : ℝ) δ) = Y i) →
      (∀ i a, δ < x i a ∧ x i a ≤ κ) →
      P (fun i => Y i + weightedEmpirical (n i) (x i))) :
    ∀ᵐ X ∂Measure.pi (fun _ : Fin d => fragmentLaw κ), P X := by
  classical
  let μ : ℤ → FiniteMeasure ℝ := cappedDyadicIntensity κ
  let ν : ℤ → Measure (ℕ × (ℕ → ℝ)) := fun k =>
    (ProbabilityTheory.poissonMeasure (μ k).mass).prod
      (Measure.infinitePi (fun _ : ℕ => ((μ k).normalize : Measure ℝ)))
  let : ∀ k : ℤ, IsProbabilityMeasure (ν k) := fun k => by
    dsimp [ν]
    infer_instance
  let ρ := Measure.infinitePi ν
  let : IsProbabilityMeasure ρ := by dsimp [ρ]; infer_instance
  let : IsProbabilityMeasure (fragmentLaw κ) := fragmentLaw_isProbabilityMeasure κ
  let sample : (ℕ × (ℕ → ℝ)) → FiniteMeasure ℝ := fun p =>
    weightedEmpirical p.1 (fun a => p.2 a.val)
  have hsample : Measurable sample := measurable_weightedEmpirical_sample
  let f : (ℤ → ℕ × (ℕ → ℝ)) → FiniteMeasure ℝ := fun ω =>
    finiteFragments (fun k => sample (ω k))
  have hf : Measurable f := measurable_finiteFragments.comp
    (Measurable.of_eval fun k => hsample.comp (measurable_pi_apply k))
  have hlaw : ρ.map f = fragmentLaw κ := by
    calc
      ρ.map f = (ρ.map (fun ω k => sample (ω k))).map finiteFragments :=
        (Measure.map_map (μ := ρ)
          (f := fun ω : ℤ → ℕ × (ℕ → ℝ) => fun k => sample (ω k))
          (g := finiteFragments) measurable_finiteFragments
          (Measurable.of_eval fun k =>
            hsample.comp (measurable_pi_apply k))).symm
      _ = (Measure.infinitePi (fun k => (ν k).map sample)).map finiteFragments := by
        rw [Measure.infinitePi_map_pi ν (fun _ => hsample)]
      _ = fragmentLaw κ := rfl
  have hused (k : ℤ) : ∀ᵐ p ∂ν k, ∀ a : Fin p.1,
      (2 : ℝ) ^ k < p.2 a.val ∧
        p.2 a.val ≤ κ ∧ p.2 a.val ≤ (2 : ℝ) ^ (k + 1) := by
    let B := Set.Ioc ((2 : ℝ) ^ k) (min κ ((2 : ℝ) ^ (k + 1)))
    have hB : MeasurableSet B := measurableSet_Ioc
    have hcap : (μ k : Measure ℝ) Bᶜ = 0 :=
      (cappedDyadicIntensity_measure κ k).2
    have hmeas : MeasurableSet {p : ℕ × (ℕ → ℝ) |
        ∀ a : ℕ, a < p.1 → p.2 a ∈ B} := by
      have hs (a : ℕ) : MeasurableSet {p : ℕ × (ℕ → ℝ) |
          a < p.1 → p.2 a ∈ B} := by
        have hleft : MeasurableSet {p : ℕ × (ℕ → ℝ) | a < p.1} :=
          measurableSet_lt measurable_const measurable_fst
        have hright : MeasurableSet {p : ℕ × (ℕ → ℝ) | p.2 a ∈ B} :=
          ((measurable_pi_apply a).comp measurable_snd) hB
        convert hleft.compl.union hright using 1
        ext p
        simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff, imp_iff_not_or]
      simpa only [Set.ofPred_forall] using MeasurableSet.iInter hs
    have husedNat : ∀ᵐ p ∂ν k, ∀ a : ℕ, a < p.1 → p.2 a ∈ B := by
      change ∀ᵐ p ∂(ProbabilityTheory.poissonMeasure (μ k).mass).prod
        (Measure.infinitePi (fun _ : ℕ => ((μ k).normalize : Measure ℝ))),
          ∀ a : ℕ, a < p.1 → p.2 a ∈ B
      rw [Measure.ae_prod_iff_ae_ae hmeas]
      by_cases hzero : μ k = 0
      · have hmass : (μ k).mass = 0 := congrArg FiniteMeasure.mass hzero
        have hcount : ∀ᵐ n ∂ProbabilityTheory.poissonMeasure (μ k).mass, n = 0 := by
          rw [ae_iff]
          change ProbabilityTheory.poissonMeasure (μ k).mass ({0} : Set ℕ)ᶜ = 0
          rw [measure_compl (measurableSet_singleton 0) (measure_ne_top _ _), measure_univ]
          simp [hmass, ProbabilityTheory.poissonMeasure_singleton]
        filter_upwards [hcount] with n hn
        subst n
        filter_upwards [] with z
        intro a ha
        exact False.elim (Nat.not_lt_zero a ha)
      · have hmark : ∀ᵐ u ∂((μ k).normalize : Measure ℝ), u ∈ B := by
          rw [ae_iff]
          change ((μ k).normalize : Measure ℝ) Bᶜ = 0
          rw [(μ k).toMeasure_normalize_eq_of_ne_zero hzero,
            smul_apply, hcap, smul_zero]
        have hmarks : ∀ᵐ z ∂Measure.infinitePi
            (fun _ : ℕ => ((μ k).normalize : Measure ℝ)), ∀ a : ℕ, z a ∈ B := by
          rw [ae_all_iff]
          intro a
          exact (measurePreserving_eval_infinitePi
            (fun _ : ℕ => ((μ k).normalize : Measure ℝ)) a).quasiMeasurePreserving.ae hmark
        filter_upwards [] with n
        filter_upwards [hmarks] with z hz
        intro a _
        exact hz a
    filter_upwards [husedNat] with p hp
    intro a
    have ha := hp a.val a.isLt
    change (2 : ℝ) ^ k < p.2 a.val ∧
      p.2 a.val ≤ min κ ((2 : ℝ) ^ (k + 1)) at ha
    exact ⟨ha.1, (le_min_iff.mp ha.2).1, (le_min_iff.mp ha.2).2⟩
  have hraw : ∀ᵐ ω ∂ρ, ∀ (k : ℤ) (a : Fin (ω k).1),
      (2 : ℝ) ^ k < (ω k).2 a.val ∧
        (ω k).2 a.val ≤ κ ∧ (ω k).2 a.val ≤ (2 : ℝ) ^ (k + 1) := by
    rw [ae_all_iff]
    intro k
    exact (measurePreserving_eval_infinitePi ν k).quasiMeasurePreserving.ae (hused k)
  let F : (Fin d → ℤ → ℕ × (ℕ → ℝ)) → (Fin d → FiniteMeasure ℝ) :=
    fun Ω i => f (Ω i)
  have hF : Measurable F :=
    Measurable.of_eval fun i => hf.comp (measurable_pi_apply i)
  let : IsProbabilityMeasure (ρ.map f) := inferInstance
  have hpi : (Measure.pi (fun _ : Fin d => ρ)).map F =
      Measure.pi (fun _ : Fin d => fragmentLaw κ) := by
    rw [Measure.pi_map_pi (fun _ => hf.aemeasurable)]
    simp only [hlaw]
  rw [← hpi, ae_map_iff hF.aemeasurable hP]
  have hall : ∀ᵐ Ω ∂Measure.pi (fun _ : Fin d => ρ),
      ∀ (i : Fin d) (k : ℤ) (a : Fin (Ω i k).1),
        (2 : ℝ) ^ k < (Ω i k).2 a.val ∧
          (Ω i k).2 a.val ≤ κ ∧ (Ω i k).2 a.val ≤ (2 : ℝ) ^ (k + 1) := by
    rw [ae_all_iff]
    intro i
    exact (measurePreserving_eval (fun _ : Fin d => ρ) i).quasiMeasurePreserving.ae hraw
  filter_upwards [hall] with Ω hΩ
  have hex (i : Fin d) : ∃ (Y : FiniteMeasure ℝ) (n : ℕ) (x : Fin n → ℝ),
      Y.restrict (Set.Ioc (0 : ℝ) δ) = Y ∧
        (∀ a, δ < x a ∧ x a ≤ κ) ∧ f (Ω i) = Y + weightedEmpirical n x :=
    exists_finiteFragments_eq_small_add_weightedEmpirical κ δ hκ hδ (Ω i) (hΩ i)
  choose Y n x hY hx hX using hex
  have heq : F Ω = fun i => Y i + weightedEmpirical (n i) (x i) := funext hX
  rw [heq]
  exact hfinite Y n x hY hx

section
open scoped ContDiff

theorem sum_card_divisors_pow_div_le_log_pow (e Z : ℕ) :
    (∑ d ∈ Finset.Icc 1 Z, (d.divisors.card : ℝ) ^ e / (d : ℝ)) ≤
      (1 + Real.log (Z : ℝ)) ^ (2 ^ e) := by
  calc
    _ ≤ ∑ d ∈ Finset.Icc 1 Z,
        (((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ (2 ^ e)) d : ℝ) /
          (d : ℝ) := by
      apply Finset.sum_le_sum
      intro d hd
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg d)
      exact_mod_cast card_divisors_pow_le_zeta_pow e d
        (Finset.mem_Icc.mp hd).1
    _ ≤ (harmonic Z : ℝ) ^ (2 ^ e) := sum_zeta_pow_div_le_harmonic_pow _ _
    _ ≤ _ := pow_le_pow_left₀ (by unfold harmonic; positivity)
      (harmonic_le_one_add_log Z) _

theorem sum_Ico_card_divisors_pow_modEq_le
    (Y K k X : ℕ) (hY : 2 ≤ Y) (hX : X ≤ Y ^ K)
    (b c q a : ℕ) (hb : 1 ≤ b) (hbc : b ≤ c) (hc : c ≤ X + 1)
    (hq : 0 < q) (ha : Nat.Coprime a q) :
    (∑ n ∈ (Finset.Ico b c).filter (fun n : ℕ => n % q = a % q),
      (n.divisors.card : ℝ) ^ k) ≤
      (2 : ℝ) ^ (K * k) * (1 + Real.log (Y ^ 2 : ℕ)) ^ (2 ^ (K * k)) *
        (((c - b : ℕ) : ℝ) / q + (Y ^ 2 : ℕ)) := by
  classical
  have hsmall (n : ℕ) (hYn : Y ≤ n) :
      ∃ d : ℕ, d ∣ n ∧ Y ≤ d ∧ (d ≤ Y ^ 2 ∨ d.Prime) := by
    have hex : ∃ d : ℕ, d ∣ n ∧ Y ≤ d := ⟨n, dvd_rfl, hYn⟩
    let d := Nat.find hex
    have hd : d ∣ n ∧ Y ≤ d := Nat.find_spec hex
    have hdpos : 0 < d := by omega
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (show d ≠ 1 by omega)
    have hpdle : p ≤ d := Nat.le_of_dvd hdpos hpd
    have hquotdvd : d / p ∣ n := (Nat.div_dvd_of_dvd hpd).trans hd.1
    have hquotlt : d / p < d := Nat.div_lt_self hdpos hp.one_lt
    have hquotY : d / p < Y := Nat.lt_of_not_ge
      (fun h => Nat.find_min hex hquotlt ⟨hquotdvd, h⟩)
    refine ⟨d, hd.1, hd.2, ?_⟩
    by_cases hYp : Y ≤ p
    · have hdp : d ≤ p := Nat.find_min' hex ⟨hpd.trans hd.1, hYp⟩
      have heq : d = p := Nat.le_antisymm hdp hpdle
      exact Or.inr (heq ▸ hp)
    · apply Or.inl
      calc
        d = p * (d / p) := (Nat.mul_div_cancel' hpd).symm
        _ ≤ Y * Y := Nat.mul_le_mul (by omega) (by omega)
        _ = Y ^ 2 := (pow_two Y).symm
  have hgroup (s m n : ℕ) (hm : 2 ≤ m) (hn : 0 < n) (hnY : n ≤ Y ^ s)
      (hbound : ∀ d : ℕ, d ∣ n → d ≤ Y ^ 2 → d.divisors.card ≤ m) :
      n.divisors.card ≤ m ^ s := by
    induction s generalizing n with
    | zero =>
      have hn1 : n = 1 := by
        simpa only [pow_zero] using Nat.le_antisymm hnY hn
      simp [hn1]
    | succ s ih =>
      by_cases hnsmall : n < Y
      · have hnY2 : n ≤ Y ^ 2 := by nlinarith
        exact (hbound n dvd_rfl hnY2).trans
          (le_self_pow₀ (show 1 ≤ m by omega) (Nat.succ_ne_zero s))
      · obtain ⟨d, hdn, hYd, hdcase⟩ := hsmall n (by omega)
        have hdpos : 0 < d := by omega
        have hquotpos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn hdn) hdpos
        have hprod : d * (n / d) = n := Nat.mul_div_cancel' hdn
        have hquotpow : n / d ≤ Y ^ s := Nat.div_le_of_le_mul (by
          calc
            n ≤ Y * Y ^ s := by simpa only [pow_succ, Nat.mul_comm] using hnY
            _ ≤ d * Y ^ s := Nat.mul_le_mul_right _ hYd)
        have hquot : (n / d).divisors.card ≤ m ^ s :=
          ih (n / d) hquotpos hquotpow (fun e he heY =>
            hbound e (he.trans (Nat.div_dvd_of_dvd hdn)) heY)
        have hdcard : d.divisors.card ≤ m := by
          rcases hdcase with hdsmall | hdprime
          · exact hbound d hdn hdsmall
          · simpa only [hdprime.divisors, Finset.card_pair hdprime.ne_one.symm] using hm
        calc
          n.divisors.card = (d * (n / d)).divisors.card := by rw [hprod]
          _ ≤ d.divisors.card * (n / d).divisors.card := by
            rw [Nat.divisors_mul]
            exact Finset.card_mul_le
          _ ≤ m * m ^ s := Nat.mul_le_mul hdcard hquot
          _ = m ^ (s + 1) := by rw [pow_succ, Nat.mul_comm]
  have hmajorant (n : ℕ) (hn : 0 < n) (hnY : n ≤ Y ^ K) :
      n.divisors.card ^ k ≤
        2 ^ (K * k) * ∑ d ∈ n.divisors.filter (fun d => d ≤ Y ^ 2),
          d.divisors.card ^ (K * k) := by
    let V := n.divisors.filter (fun d => d ≤ Y ^ 2)
    have hone : 1 ∈ V := Finset.mem_filter.mpr
      ⟨Nat.one_mem_divisors.mpr hn.ne', by nlinarith⟩
    let m := V.sup (fun d : ℕ => d.divisors.card)
    have hm : 1 ≤ m := Finset.le_sup_of_le hone (by simp)
    have hfull : n.divisors.card ≤ (2 * m) ^ K :=
      hgroup K (2 * m) n (by omega) hn hnY (by
        intro d hdn hdY
        have hdV : d ∈ V := Finset.mem_filter.mpr
          ⟨Nat.mem_divisors.mpr ⟨hdn, hn.ne'⟩, hdY⟩
        exact (Finset.le_sup (f := fun d : ℕ => d.divisors.card) hdV).trans (by omega))
    obtain ⟨d, hd, hmax⟩ := Finset.exists_mem_eq_sup V ⟨1, hone⟩
      (fun d : ℕ => d.divisors.card)
    have hmaxsum : m ^ (K * k) ≤ ∑ e ∈ V, e.divisors.card ^ (K * k) := by
      rw [show m = d.divisors.card from hmax]
      exact Finset.single_le_sum (f := fun e : ℕ => e.divisors.card ^ (K * k))
        (fun _ _ => Nat.zero_le _) hd
    calc
      n.divisors.card ^ k ≤ ((2 * m) ^ K) ^ k := Nat.pow_le_pow_left hfull k
      _ = 2 ^ (K * k) * m ^ (K * k) := by rw [← pow_mul, mul_pow]
      _ ≤ _ := Nat.mul_le_mul_left _ hmaxsum
  have hfilter (n : ℕ) (hn : 0 < n) :
      n.divisors.filter (fun d => d ≤ Y ^ 2) =
        (Finset.Icc 1 (Y ^ 2)).filter (fun d => d ∣ n) := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hd, _⟩, hdY⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd hn, hdY⟩, hd⟩
    · rintro ⟨⟨_, hdY⟩, hd⟩
      exact ⟨⟨hd, hn.ne'⟩, hdY⟩
  have hcount (b c q v : ℕ) (hbc : b ≤ c) (hq : 0 < q) :
      |({n ∈ Finset.Ico b c | Nat.ModEq q n v}.card : ℝ) -
        ((c : ℝ) - b) / q| ≤ 1 := by
    let s : ℚ := ((c : ℚ) - v) / q
    let t : ℚ := ((b : ℚ) - v) / q
    have hqQ : (0 : ℚ) < q := Nat.cast_pos.mpr hq
    have hts : t ≤ s := by
      dsimp [s, t]
      exact div_le_div_of_nonneg_right
        (sub_le_sub_right (by exact_mod_cast hbc) _) hqQ.le
    have hdiff : 0 ≤ (⌈s⌉ : ℤ) - ⌈t⌉ := sub_nonneg.mpr (Int.ceil_mono hts)
    have hcardZ :
        ({n ∈ Finset.Ico b c | Nat.ModEq q n v}.card : ℤ) =
          (⌈s⌉ : ℤ) - ⌈t⌉ := by
      simpa [s, t, max_eq_left hdiff] using Nat.Ico_filter_modEq_card b c hq v
    have hcardR :
        ({n ∈ Finset.Ico b c | Nat.ModEq q n v}.card : ℝ) =
          (((⌈s⌉ : ℤ) - ⌈t⌉ : ℤ) : ℝ) := by exact_mod_cast hcardZ
    have herr : |((⌈s⌉ : ℚ) - ⌈t⌉) - (s - t)| ≤ 1 := by
      rw [abs_le]
      constructor <;>
        linarith [Int.le_ceil s, Int.ceil_lt_add_one s, Int.le_ceil t, Int.ceil_lt_add_one t]
    have herrR :
        |(((⌈s⌉ : ℤ) - ⌈t⌉ : ℤ) : ℝ) - ((s - t : ℚ) : ℝ)| ≤ 1 := by
      exact_mod_cast herr
    have hst : ((s - t : ℚ) : ℝ) = ((c : ℝ) - b) / q := by
      dsimp [s, t]
      push_cast
      ring
    rw [hcardR, ← hst]
    exact herrR
  have hcrt (b c d q v : ℕ) (hbc : b ≤ c) (hd : 0 < d)
      (hq : 0 < q) (hv : Nat.Coprime v q) :
      (((Finset.Ico b c).filter (fun n => n % q = v % q ∧ d ∣ n)).card : ℝ) ≤
        ((c - b : ℕ) : ℝ) / (d * q : ℕ) + 1 := by
    by_cases hdq : Nat.Coprime d q
    · have hset :
          (Finset.Ico b c).filter (fun n => n % q = v % q ∧ d ∣ n) =
          (Finset.Ico b c).filter (fun n =>
            Nat.ModEq (d * q) n (Nat.chineseRemainder hdq 0 v).val) := by
        ext n
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hn, hmod, hdiv⟩
          exact ⟨hn, Nat.chineseRemainder_modEq_unique hdq
            (Nat.modEq_zero_iff_dvd.mpr hdiv) hmod⟩
        · rintro ⟨hn, hmod⟩
          obtain ⟨hd', hq'⟩ := (Nat.modEq_and_modEq_iff_modEq_mul hdq).mpr hmod
          have hc := (Nat.chineseRemainder hdq 0 v).property
          exact ⟨hn, hq'.trans hc.2, Nat.modEq_zero_iff_dvd.mp (hd'.trans hc.1)⟩
      have herr := (abs_le.mp (hcount b c (d * q)
        (Nat.chineseRemainder hdq 0 v).val hbc (Nat.mul_pos hd hq))).2
      rw [hset, Nat.cast_sub hbc]
      linarith
    · have hempty :
          (Finset.Ico b c).filter (fun n => n % q = v % q ∧ d ∣ n) = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        intro n _ hjoint
        have hncop : Nat.Coprime n q :=
          (show Nat.ModEq q n v from hjoint.1).gcd_eq.trans hv
        exact hdq (Nat.Coprime.of_dvd_left hjoint.2 hncop)
      simp only [hempty, Finset.card_empty, Nat.cast_zero]
      positivity
  let Z := Y ^ 2
  have hZ : 1 ≤ Z := one_le_pow₀ (by omega : 1 ≤ Y)
  let e := K * k
  let T := (1 + Real.log (Z : ℝ)) ^ (2 ^ e)
  have hT : 0 ≤ ((c - b : ℕ) : ℝ) / q := by positivity
  have hdouble :
      (∑ d ∈ Finset.Icc 1 Z, (d.divisors.card : ℝ) ^ e *
        (((Finset.Ico b c).filter (fun n => n % q = a % q ∧ d ∣ n)).card : ℝ)) ≤
        (((c - b : ℕ) : ℝ) / q + Z) * T := by
    calc
      _ ≤ ∑ d ∈ Finset.Icc 1 Z, (d.divisors.card : ℝ) ^ e *
          (((c - b : ℕ) : ℝ) / (d * q : ℕ) + 1) := by
        apply Finset.sum_le_sum
        intro d hd
        exact mul_le_mul_of_nonneg_left
          (hcrt b c d q a hbc (Finset.mem_Icc.mp hd).1 hq ha) (by positivity)
      _ = (((c - b : ℕ) : ℝ) / q) *
          (∑ d ∈ Finset.Icc 1 Z, (d.divisors.card : ℝ) ^ e / d) +
            ∑ d ∈ Finset.Icc 1 Z, (d.divisors.card : ℝ) ^ e := by
        simp only [mul_add, mul_one, Finset.sum_add_distrib, Finset.mul_sum, Nat.cast_mul]
        congr 1
        apply Finset.sum_congr rfl
        intro d _
        ring
      _ ≤ (((c - b : ℕ) : ℝ) / q) * T + (Z : ℝ) * T := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left
            (sum_card_divisors_pow_div_le_log_pow e Z) hT
        · refine (sum_card_divisors_pow_le_mul_log_pow e Z).trans ?_
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg Z)
          apply pow_le_pow_right₀
          · exact le_add_of_nonneg_right (Real.log_nonneg (by exact_mod_cast hZ))
          · exact Nat.sub_le _ _
      _ = _ := by ring
  have hswap :
      (∑ n ∈ (Finset.Ico b c).filter (fun n => n % q = a % q),
        ∑ d ∈ n.divisors.filter (fun d => d ≤ Y ^ 2), (d.divisors.card : ℝ) ^ e) =
        ∑ d ∈ Finset.Icc 1 Z, (d.divisors.card : ℝ) ^ e *
          (((Finset.Ico b c).filter (fun n => n % q = a % q ∧ d ∣ n)).card : ℝ) := by
    calc
      _ = ∑ n ∈ (Finset.Ico b c).filter (fun n => n % q = a % q),
          ∑ d ∈ Finset.Icc 1 Z, if d ∣ n then (d.divisors.card : ℝ) ^ e else 0 := by
        apply Finset.sum_congr rfl
        intro n hn
        have hnpos : 0 < n := hb.trans
          (Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1).1
        rw [hfilter n hnpos, Finset.sum_filter]
      _ = ∑ d ∈ Finset.Icc 1 Z,
          ∑ n ∈ (Finset.Ico b c).filter (fun n => n % q = a % q),
            if d ∣ n then (d.divisors.card : ℝ) ^ e else 0 := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro d _
        rw [← Finset.sum_filter]
        simp only [Finset.filter_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  calc
    _ ≤ (2 : ℝ) ^ e *
        ∑ n ∈ (Finset.Ico b c).filter (fun n => n % q = a % q),
          ∑ d ∈ n.divisors.filter (fun d => d ≤ Y ^ 2), (d.divisors.card : ℝ) ^ e := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro n hn
      obtain ⟨hbn, hnc⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1
      have hnpos : 0 < n := hb.trans hbn
      have hnX : n ≤ X := by omega
      exact_mod_cast hmajorant n hnpos (hnX.trans hX)
    _ = (2 : ℝ) ^ e * ∑ d ∈ Finset.Icc 1 Z, (d.divisors.card : ℝ) ^ e *
        (((Finset.Ico b c).filter (fun n => n % q = a % q ∧ d ∣ n)).card : ℝ) := by
      rw [hswap]
    _ ≤ (2 : ℝ) ^ e * ((((c - b : ℕ) : ℝ) / q + Z) * T) :=
      mul_le_mul_of_nonneg_left hdouble (by positivity)
    _ = _ := by dsimp [T, e, Z]; ring

theorem long_progression_card_divisors_pow_bound
    (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (k : ℕ) (Cscale : ℝ) (hCscale : 1 ≤ Cscale) :
    ∃ P : ℕ, ∃ K : ℝ, 0 < K ∧
      ∀ x : ℝ, Real.exp 1 ≤ x →
      ∀ q a : ℕ, 0 < q → (q : ℝ) ≤ x ^ θ → Nat.Coprime a q →
        (∑ n ∈ (Finset.Icc 1 ⌈Cscale * x⌉₊).filter
            (fun n : ℕ => n % q = a % q), (n.divisors.card : ℝ) ^ k) ≤
          K * x / q * (Real.log x) ^ P := by
  obtain ⟨κ, hκ⟩ := exists_nat_gt (max (3 : ℝ) (2 / (1 - θ)))
  have hκpos : (0 : ℝ) < κ := lt_of_lt_of_le (by positivity) hκ.le
  let α : ℝ := 2 / (κ : ℝ)
  have hαpos : 0 < α := div_pos (by norm_num) hκpos
  have hαgap : α < 1 - θ :=
    (div_lt_comm₀ hκpos (sub_pos.mpr hθ1)).mpr ((le_max_right _ _).trans_lt hκ)
  have hα1 : α ≤ 1 := hαgap.le.trans (sub_le_self 1 hθ0.le)
  let P : ℕ := 2 ^ (κ * k)
  have hCscale0 : 0 < Cscale := zero_lt_one.trans_le hCscale
  let cY : ℝ := 32 * Cscale
  have hcY1 : 1 ≤ cY := by dsimp only [cY]; linarith only [hCscale]
  have hcYpos : 0 < cY := zero_lt_one.trans_le hcY1
  have hlogcY : 0 ≤ Real.log cY := Real.log_nonneg hcY1
  let dY : ℝ := 2 + Real.log cY
  have hdYpos : 0 < dY := add_pos_of_pos_of_nonneg (by norm_num) hlogcY
  let Kraw : ℝ := 34 * Cscale * (2 : ℝ) ^ (κ * k) * dY ^ P
  have hKraw : 0 < Kraw := by dsimp only [Kraw]; positivity
  refine ⟨P, Kraw, hKraw, ?_⟩
  intro x hxexp q a hq hqx ha
  have hxpos : 0 < x := (Real.exp_pos 1).trans_le hxexp
  have hx1 : 1 ≤ x := (Real.one_le_exp zero_le_one).trans hxexp
  have hlog1 : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hxpos).mpr hxexp
  have hlogpos : 0 < Real.log x := zero_lt_one.trans_le hlog1
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  let X : ℕ := ⌈Cscale * x⌉₊
  let t : ℝ := (X : ℝ) ^ (1 / (κ : ℝ))
  let Y : ℕ := 2 + ⌈t⌉₊
  have hCx1 : 1 ≤ Cscale * x := one_le_mul_of_one_le_of_one_le hCscale hx1
  have hX1r : (1 : ℝ) ≤ X := hCx1.trans (Nat.le_ceil _)
  have hX0 : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  have hXupper : (X : ℝ) ≤ 2 * Cscale * x := by
    have h := (Nat.ceil_lt_add_one (zero_le_one.trans hCx1)).le
    change (X : ℝ) ≤ Cscale * x + 1 at h
    nlinarith only [h, hCx1]
  have ht1 : 1 ≤ t := Real.one_le_rpow hX1r (by positivity)
  have ht0 : 0 ≤ t := zero_le_one.trans ht1
  have hY : 2 ≤ Y := by dsimp only [Y]; omega
  have htY : t ≤ (Y : ℝ) := by
    simpa only [Y, Nat.cast_add, Nat.cast_ofNat] using
      (Nat.le_ceil t).trans (le_add_of_nonneg_left zero_le_two)
  have hYupper : (Y : ℝ) ≤ 4 * t := by
    have h := (Nat.ceil_lt_add_one ht0).le
    change ((2 + ⌈t⌉₊ : ℕ) : ℝ) ≤ 4 * t
    push_cast
    linarith only [h, ht1]
  have ht2 : t ^ 2 = (X : ℝ) ^ α := by
    dsimp only [t, α]
    rw [← Real.rpow_mul_natCast hX0]
    congr 1
    ring
  have hXscale : X ≤ Y ^ κ := by
    have h := (Real.rpow_inv_le_iff_of_pos hX0 (Nat.cast_nonneg Y) hκpos).mp
      (by simpa only [t, one_div] using htY)
    rw [Real.rpow_natCast] at h
    exact_mod_cast h
  have hCpow : (2 * Cscale) ^ α ≤ 2 * Cscale := Real.rpow_le_self_of_one_le
    (show (1 : ℝ) ≤ 2 * Cscale by linarith only [hCscale]) hα1
  have hY2 : ((Y ^ 2 : ℕ) : ℝ) ≤ 32 * Cscale * x ^ α := by
    calc
      _ = (Y : ℝ) ^ 2 := by simp only [Nat.cast_pow]
      _ ≤ (4 * t) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hYupper 2
      _ = 16 * (X : ℝ) ^ α := by
        rw [show (4 * t) ^ 2 = 16 * t ^ 2 by ring, ht2]
      _ ≤ 16 * (2 * Cscale * x) ^ α :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hX0 hXupper hαpos.le)
          (by norm_num)
      _ = 16 * (2 * Cscale) ^ α * x ^ α := by
        rw [Real.mul_rpow (by positivity) hxpos.le]
        ring
      _ ≤ 16 * (2 * Cscale) * x ^ α :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hCpow (by norm_num))
          (Real.rpow_nonneg hxpos.le _)
      _ = _ := by ring
  have hYsq1 : (1 : ℝ) ≤ (Y ^ 2 : ℕ) := by
    exact_mod_cast (one_le_pow₀ (show 1 ≤ Y by omega) : 1 ≤ Y ^ 2)
  have hYsqpos : (0 : ℝ) < (Y ^ 2 : ℕ) := zero_lt_one.trans_le hYsq1
  have hxα : x ^ α ≤ x := Real.rpow_le_self_of_one_le hx1 hα1
  have hYsmall : ((Y ^ 2 : ℕ) : ℝ) ≤ cY * x :=
    hY2.trans (mul_le_mul_of_nonneg_left hxα hcYpos.le)
  have hlogY0 : 0 ≤ 1 + Real.log (Y ^ 2 : ℕ) :=
    (add_nonneg) zero_le_one (Real.log_nonneg hYsq1)
  have hlogY : 1 + Real.log (Y ^ 2 : ℕ) ≤ dY * Real.log x := by
    have h := Real.log_le_log hYsqpos hYsmall
    rw [Real.log_mul hcYpos.ne' hxpos.ne'] at h
    dsimp only [dY]
    nlinarith only [h, hlog1, hlogcY,
      mul_nonneg hlogcY (sub_nonneg.mpr hlog1)]
  have hxαq : x ^ α * (q : ℝ) ≤ x := by
    calc
      _ ≤ x ^ α * x ^ θ :=
        mul_le_mul_of_nonneg_left hqx (Real.rpow_nonneg hxpos.le _)
      _ = x ^ (α + θ) := (Real.rpow_add hxpos α θ).symm
      _ ≤ x := Real.rpow_le_self_of_one_le hx1 (by linarith only [hαgap])
  have hxαdiv : x ^ α ≤ x / q := (le_div_iff₀ hqpos).mpr hxαq
  have hYq : ((Y ^ 2 : ℕ) : ℝ) ≤ 32 * Cscale * x / q := by
    calc
      _ ≤ 32 * Cscale * x ^ α := hY2
      _ ≤ 32 * Cscale * (x / q) :=
        mul_le_mul_of_nonneg_left hxαdiv (by positivity)
      _ = _ := by ring
  have hXq : (X : ℝ) / q ≤ 2 * Cscale * x / q :=
    div_le_div_of_nonneg_right hXupper hqpos.le
  have hsize : (X : ℝ) / q + (Y ^ 2 : ℕ) ≤ 34 * Cscale * x / q := by
    calc
      _ ≤ 2 * Cscale * x / q + 32 * Cscale * x / q := add_le_add hXq hYq
      _ = _ := by ring
  have hI : Finset.Ico 1 (X + 1) = Finset.Icc 1 X := by
    ext n
    simp only [Finset.mem_Ico, Finset.mem_Icc]
    omega
  have hraw :
      (∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => n % q = a % q),
        (n.divisors.card : ℝ) ^ k) ≤
        (2 : ℝ) ^ (κ * k) * (1 + Real.log (Y ^ 2 : ℕ)) ^ P *
          ((X : ℝ) / q + (Y ^ 2 : ℕ)) := by
    simpa only [hI, Nat.add_sub_cancel] using
      sum_Ico_card_divisors_pow_modEq_le Y κ k X hY hXscale
        1 (X + 1) q a le_rfl (by omega) le_rfl hq ha
  calc
    _ ≤ (2 : ℝ) ^ (κ * k) * (1 + Real.log (Y ^ 2 : ℕ)) ^ P *
        ((X : ℝ) / q + (Y ^ 2 : ℕ)) := hraw
    _ ≤ (2 : ℝ) ^ (κ * k) * (dY * Real.log x) ^ P *
        (34 * Cscale * x / q) :=
      mul_le_mul
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlogY0 hlogY P)
          (by positivity)) hsize (by positivity) (by positivity)
    _ = Kraw * x / q * (Real.log x) ^ P := by
      dsimp only [Kraw]
      rw [mul_pow]
      ring

theorem exceptional_smallPrimePart_reciprocal_moment_bound
    (x : ℝ) (hx : Real.exp 1 ≤ x) (J Q : ℕ) :
    (∑ q ∈ (Finset.Icc 1 Q).filter (fun q : ℕ =>
        Real.exp ((Real.log x) ^ (2 / 3 : ℝ)) <
          (smallPrimePart
            ⌊Real.exp ((Real.log x) ^ (1 / 3 : ℝ))⌋₊ q : ℝ)),
      (q.divisors.card : ℝ) ^ J / q) ≤
        Real.exp (-(Real.log 2 * (Real.log x) ^ (1 / 3 : ℝ))) *
          (1 + Real.log (Q : ℝ)) ^ (2 ^ (J + 1)) := by
  classical
  have hx0 : 0 < x := (Real.exp_pos 1).trans_le hx
  have hlog : 0 < Real.log x :=
    zero_lt_one.trans_le ((Real.le_log_iff_exp_le hx0).2 hx)
  let t : ℝ := (Real.log x) ^ (1 / 3 : ℝ)
  have ht : 0 < t := Real.rpow_pos_of_pos hlog _
  have ht2 : t ^ 2 = (Real.log x) ^ (2 / 3 : ℝ) := by
    calc
      t ^ 2 = (Real.log x) ^ ((1 / 3 : ℝ) * (2 : ℕ)) :=
        (Real.rpow_mul_natCast hlog.le _ 2).symm
      _ = (Real.log x) ^ (2 / 3 : ℝ) := by norm_num
  let T : Finset ℕ := (Finset.Icc 1 Q).filter (fun q : ℕ =>
    Real.exp ((Real.log x) ^ (2 / 3 : ℝ)) <
      (smallPrimePart ⌊Real.exp t⌋₊ q : ℝ))
  have hweight (q : ℕ) (hq : q ∈ T) :
      (q.divisors.card : ℝ) ^ J / q ≤
        Real.exp (-(Real.log 2 * t)) * ((q.divisors.card : ℝ) ^ (J + 1) / q) := by
    obtain ⟨hqI, hqex⟩ := Finset.mem_filter.mp hq
    have hq0 : q ≠ 0 := by
      have := (Finset.mem_Icc.mp hqI).1
      omega
    let F : Finset ℕ := q.primeFactors.filter (fun p : ℕ => p ≤ ⌊Real.exp t⌋₊)
    have hprod : (smallPrimePart ⌊Real.exp t⌋₊ q : ℝ) ≤
        Real.exp (t * (F.card : ℝ)) := by
      calc
        (smallPrimePart ⌊Real.exp t⌋₊ q : ℝ) =
            ∏ p ∈ F, (p : ℝ) := by
          simp only [smallPrimePart, F, Nat.cast_prod]
        _ ≤ ∏ _p ∈ F, Real.exp t := by
          apply Finset.prod_le_prod₀ (fun p _ => Nat.cast_nonneg p)
          intro p hp
          exact (Nat.le_floor_iff (Real.exp_pos t).le).mp (Finset.mem_filter.mp hp).2
        _ = Real.exp t ^ F.card := by simp only [Finset.prod_const]
        _ = Real.exp ((F.card : ℝ) * t) := (Real.exp_nat_mul t F.card).symm
        _ = Real.exp (t * (F.card : ℝ)) := by rw [mul_comm (F.card : ℝ) t]
    have hsq : t ^ 2 < t * (F.card : ℝ) := by
      rw [ht2]
      exact Real.exp_lt_exp.mp (hqex.trans_le hprod)
    have htF : t < (F.card : ℝ) :=
      (mul_lt_mul_iff_right₀ ht).mp (by simpa only [pow_two] using hsq)
    have hF : F.card ≤ q.primeFactors.card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    have hdivisorCount : 2 ^ q.primeFactors.card ≤ q.divisors.card := by
      rw [Nat.card_divisors hq0, ← Finset.prod_const]
      apply Finset.prod_le_prod
      intro p hp
      exact Nat.succ_le_succ
        ((Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hq0
          (Nat.dvd_of_mem_primeFactors hp))
    have htau : Real.exp (Real.log 2 * t) < (q.divisors.card : ℝ) := by
      calc
        Real.exp (Real.log 2 * t) < Real.exp (Real.log 2 * (F.card : ℝ)) :=
          Real.exp_lt_exp.mpr
            (mul_lt_mul_of_pos_left htF (Real.log_pos (by norm_num : (1 : ℝ) < 2)))
        _ = (2 : ℝ) ^ F.card := by
          rw [mul_comm (Real.log 2) (F.card : ℝ), Real.exp_nat_mul,
            Real.exp_log (by norm_num : (0 : ℝ) < 2)]
        _ ≤ (2 : ℝ) ^ q.primeFactors.card :=
          pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hF
        _ ≤ (q.divisors.card : ℝ) := by exact_mod_cast hdivisorCount
    have hcancel : Real.exp (-(Real.log 2 * t)) * Real.exp (Real.log 2 * t) = 1 := by
      rw [Real.exp_neg]
      exact inv_mul_cancel₀ (Real.exp_ne_zero _)
    have hone : 1 ≤ Real.exp (-(Real.log 2 * t)) * (q.divisors.card : ℝ) := by
      calc
        1 = Real.exp (-(Real.log 2 * t)) * Real.exp (Real.log 2 * t) := hcancel.symm
        _ ≤ Real.exp (-(Real.log 2 * t)) * (q.divisors.card : ℝ) :=
          mul_le_mul_of_nonneg_left htau.le (Real.exp_pos _).le
    have hpow : (q.divisors.card : ℝ) ^ J ≤
        Real.exp (-(Real.log 2 * t)) * (q.divisors.card : ℝ) ^ (J + 1) := by
      calc
        (q.divisors.card : ℝ) ^ J = 1 * (q.divisors.card : ℝ) ^ J := by rw [one_mul]
        _ ≤ (Real.exp (-(Real.log 2 * t)) * (q.divisors.card : ℝ)) *
            (q.divisors.card : ℝ) ^ J :=
          mul_le_mul_of_nonneg_right hone (pow_nonneg (Nat.cast_nonneg _) _)
        _ = Real.exp (-(Real.log 2 * t)) * (q.divisors.card : ℝ) ^ (J + 1) := by
          rw [pow_succ]
          ring
    simpa only [mul_div_assoc] using
      div_le_div_of_nonneg_right hpow (Nat.cast_nonneg q)
  change (∑ q ∈ T, (q.divisors.card : ℝ) ^ J / q) ≤
    Real.exp (-(Real.log 2 * t)) * (1 + Real.log (Q : ℝ)) ^ (2 ^ (J + 1))
  calc
    (∑ q ∈ T, (q.divisors.card : ℝ) ^ J / q) ≤
        ∑ q ∈ T, Real.exp (-(Real.log 2 * t)) *
          ((q.divisors.card : ℝ) ^ (J + 1) / q) := Finset.sum_le_sum hweight
    _ = Real.exp (-(Real.log 2 * t)) *
        ∑ q ∈ T, (q.divisors.card : ℝ) ^ (J + 1) / q :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ Real.exp (-(Real.log 2 * t)) *
        ∑ q ∈ Finset.Icc 1 Q, (q.divisors.card : ℝ) ^ (J + 1) / q := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro q _hq _hqT
      exact div_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg q)
    _ ≤ Real.exp (-(Real.log 2 * t)) *
        (1 + Real.log (Q : ℝ)) ^ (2 ^ (J + 1)) :=
      mul_le_mul_of_nonneg_left (sum_card_divisors_pow_div_le_log_pow (J + 1) Q)
        (Real.exp_pos _).le

end

abbrev primitiveCharacters (d : ℕ) :=
  {ψ : DirichletCharacter ℂ d // ψ.IsPrimitive}

noncomputable instance primitiveCharactersFintype (d : ℕ) :
    Fintype (primitiveCharacters d) := Fintype.ofFinite _

noncomputable def dirichletCharacterUnitTransform
    {q : ℕ} [NeZero q] (b : (ZMod q)ˣ → ℂ)
    (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ a : (ZMod q)ˣ, χ⁻¹ (a : ZMod q) * b a

theorem sum_norm_sq_dirichletCharacterUnitTransform
    {q : ℕ} [NeZero q] (b : (ZMod q)ˣ → ℂ) :
    (∑ χ : DirichletCharacter ℂ q,
      ‖dirichletCharacterUnitTransform b χ‖ ^ 2) =
      (q.totient : ℝ) * ∑ a : (ZMod q)ˣ, ‖b a‖ ^ 2 := by
  have hcomplex :
      (∑ χ : DirichletCharacter ℂ q,
        star (dirichletCharacterUnitTransform b χ) *
          dirichletCharacterUnitTransform b χ) =
        (q.totient : ℂ) * ∑ a : (ZMod q)ˣ, star (b a) * b a := by
    simp_rw [dirichletCharacterUnitTransform, star_sum, star_mul]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    calc
      (∑ χ : DirichletCharacter ℂ q,
          ∑ a : (ZMod q)ˣ,
            ∑ c : (ZMod q)ˣ,
              (star (b a) * star (χ⁻¹ (a : ZMod q))) *
                (χ⁻¹ (c : ZMod q) * b c)) =
          ∑ a : (ZMod q)ˣ,
            ∑ c : (ZMod q)ˣ,
              ∑ χ : DirichletCharacter ℂ q,
                (star (b a) * star (χ⁻¹ (a : ZMod q))) *
                  (χ⁻¹ (c : ZMod q) * b c) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro a _ha
        rw [Finset.sum_comm]
      _ = ∑ a : (ZMod q)ˣ,
          ∑ c : (ZMod q)ˣ,
            (star (b a) * b c) *
              ∑ χ : DirichletCharacter ℂ q,
                star (χ⁻¹ (a : ZMod q)) * χ⁻¹ (c : ZMod q) := by
        apply Finset.sum_congr rfl
        intro a _ha
        apply Finset.sum_congr rfl
        intro c _hc
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro χ _hχ
        ring
      _ = ∑ a : (ZMod q)ˣ,
          ∑ c : (ZMod q)ˣ,
            (star (b a) * b c) *
              (if a = c then (q.totient : ℂ) else 0) := by
        apply Finset.sum_congr rfl
        intro a _ha
        apply Finset.sum_congr rfl
        intro c _hc
        congr 1
        simp_rw [MulChar.star_apply', inv_inv]
        simp_rw [MulChar.inv_apply_eq_inv']
        simpa only [ZMod.inv_coe_unit, map_units_inv, mul_comm, Units.val_inj, eq_comm] using
          (DirichletCharacter.sum_char_inv_mul_char_eq ℂ c.isUnit (a : ZMod q))
      _ = ∑ a : (ZMod q)ˣ,
          (q.totient : ℂ) * (star (b a) * b a) := by
        apply Finset.sum_congr rfl
        intro a _ha
        simp
        ring
  rw [Complex.star_def] at hcomplex
  simp_rw [← Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_norm_sq] at hcomplex
  exact_mod_cast hcomplex

theorem sum_norm_sq_primitiveCharacterUnitTransform_le
    {q : ℕ} [NeZero q] (b : (ZMod q)ˣ → ℂ) :
    (∑ ψ : primitiveCharacters q,
      ‖dirichletCharacterUnitTransform b ψ.1‖ ^ 2) ≤
      (q.totient : ℝ) * ∑ a : (ZMod q)ˣ, ‖b a‖ ^ 2 := by
  classical
  rw [← sum_norm_sq_dirichletCharacterUnitTransform]
  exact Finset.sum_le_sum_of_injOn Subtype.val Subtype.val_injective.injOn
    (Finset.subset_univ _) (fun _ _ => le_rfl) (by intros; positivity)

theorem sum_units_invCharacter_mul_stdAddChar_eq_sum_zmod
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (n : ZMod q) :
    (∑ u : (ZMod q)ˣ,
      χ⁻¹ (u : ZMod q) * ZMod.stdAddChar ((u : ZMod q) * n)) =
      ∑ a : ZMod q, χ⁻¹ a * ZMod.stdAddChar (a * n) := by
  refine Fintype.sum_of_injective ((↑) : (ZMod q)ˣ → ZMod q)
    Units.val_injective _ _ ?_ (fun _ ↦ rfl)
  intro a ha
  simp [MulChar.map_nonunit χ⁻¹ (show ¬ IsUnit a from ha)]

theorem dirichletCharacterUnitTransform_additive_eq_gaussSum_mul_twist
    {q : ℕ} [NeZero q] (s : Finset ℕ) (c : ℕ → ℂ)
    (ψ : primitiveCharacters q) :
    dirichletCharacterUnitTransform
        (fun u ↦ ∑ n ∈ s,
          c n * ZMod.stdAddChar ((u : ZMod q) * (n : ZMod q))) ψ.1 =
      gaussSum ψ.1⁻¹ ZMod.stdAddChar *
        ∑ n ∈ s, c n * ψ.1 n := by
  unfold dirichletCharacterUnitTransform
  calc
    (∑ u : (ZMod q)ˣ,
        ψ.1⁻¹ (u : ZMod q) *
          ∑ n ∈ s,
            c n * ZMod.stdAddChar ((u : ZMod q) * (n : ZMod q))) =
        ∑ u : (ZMod q)ˣ,
          ∑ n ∈ s,
            ψ.1⁻¹ (u : ZMod q) *
              (c n * ZMod.stdAddChar ((u : ZMod q) * (n : ZMod q))) := by
      apply Finset.sum_congr rfl
      intro u _hu
      rw [Finset.mul_sum]
    _ = ∑ n ∈ s,
        ∑ u : (ZMod q)ˣ,
          ψ.1⁻¹ (u : ZMod q) *
            (c n * ZMod.stdAddChar ((u : ZMod q) * (n : ZMod q))) := by
      rw [Finset.sum_comm]
    _ = ∑ n ∈ s, c n *
        ∑ u : (ZMod q)ˣ,
          ψ.1⁻¹ (u : ZMod q) *
            ZMod.stdAddChar ((u : ZMod q) * (n : ZMod q)) := by
      apply Finset.sum_congr rfl
      intro n _hn
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _hu
      ring
    _ = ∑ n ∈ s, c n *
        (ψ.1 (n : ZMod q) * gaussSum ψ.1⁻¹ ZMod.stdAddChar) := by
      apply Finset.sum_congr rfl
      intro n _hn
      rw [sum_units_invCharacter_mul_stdAddChar_eq_sum_zmod]
      rw [primitive_fourier_expansion (χ := ψ.1) ψ.2 (n : ZMod q)]
    _ = gaussSum ψ.1⁻¹ ZMod.stdAddChar *
        ∑ n ∈ s, c n * ψ.1 n := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n _hn
      ring

theorem weighted_sum_norm_sq_primitiveTwists_le_unitAdditiveSums
    {q : ℕ} [NeZero q] (s : Finset ℕ) (c : ℕ → ℂ) :
    (q : ℝ) / (q.totient : ℝ) *
        ∑ ψ : primitiveCharacters q,
          ‖∑ n ∈ s, c n * ψ.1 n‖ ^ 2 ≤
      ∑ u : (ZMod q)ˣ,
        ‖∑ n ∈ s,
          c n * ZMod.stdAddChar ((u : ZMod q) * (n : ZMod q))‖ ^ 2 := by
  let b : (ZMod q)ˣ → ℂ := fun u ↦
    ∑ n ∈ s, c n * ZMod.stdAddChar ((u : ZMod q) * (n : ZMod q))
  have hphi : (0 : ℝ) < q.totient := by
    exact_mod_cast Nat.totient_pos.mpr q.pos_of_neZero
  have htransform (ψ : primitiveCharacters q) :
      ‖dirichletCharacterUnitTransform b ψ.1‖ ^ 2 =
        (q : ℝ) * ‖∑ n ∈ s, c n * ψ.1 n‖ ^ 2 := by
    have hψinv : ψ.1⁻¹.IsPrimitive := by
      rw [DirichletCharacter.IsPrimitive, DirichletCharacter.conductor_inv]
      exact ψ.2
    rw [dirichletCharacterUnitTransform_additive_eq_gaussSum_mul_twist]
    rw [norm_mul, mul_pow,
      norm_gaussSum_stdAddChar_of_isPrimitive ψ.1⁻¹ hψinv]
    rw [Real.sq_sqrt (Nat.cast_nonneg q)]
  have hsum :
      (∑ ψ : primitiveCharacters q,
        ‖dirichletCharacterUnitTransform b ψ.1‖ ^ 2) =
        (q : ℝ) *
          ∑ ψ : primitiveCharacters q,
            ‖∑ n ∈ s, c n * ψ.1 n‖ ^ 2 := by
    simp_rw [htransform, Finset.mul_sum]
  have hparseval := sum_norm_sq_primitiveCharacterUnitTransform_le b
  rw [div_mul_eq_mul_div, div_le_iff₀ hphi]
  calc
    (q : ℝ) *
        ∑ ψ : primitiveCharacters q,
          ‖∑ n ∈ s, c n * ψ.1 n‖ ^ 2 =
        ∑ ψ : primitiveCharacters q,
          ‖dirichletCharacterUnitTransform b ψ.1‖ ^ 2 := hsum.symm
    _ ≤ (q.totient : ℝ) * ∑ u : (ZMod q)ˣ, ‖b u‖ ^ 2 := hparseval
    _ = (∑ u : (ZMod q)ˣ, ‖b u‖ ^ 2) * (q.totient : ℝ) := by ring

abbrev positiveModuliUpTo (Q : ℕ) :=
  {q : ℕ // q ∈ Finset.Icc 1 Q}

abbrev reducedFractionIndices (Q : ℕ) :=
  Σ q : positiveModuliUpTo Q, (ZMod q.1)ˣ

noncomputable instance reducedFractionIndicesFintype (Q : ℕ) :
    Fintype (reducedFractionIndices Q) := Fintype.ofFinite _

instance positiveModulusNeZero {Q : ℕ}
    (q : positiveModuliUpTo Q) : NeZero q.1 :=
  ⟨by
    have hq := q.2
    simp only [Finset.mem_Icc] at hq
    omega⟩

noncomputable def reducedFractionPoint {Q : ℕ}
    (x : reducedFractionIndices Q) : UnitAddCircle :=
  ZMod.toAddCircle (x.2 : ZMod x.1.1)

noncomputable def unitAddCircleAddChar : AddChar UnitAddCircle ℂ :=
  Circle.coeHom.compAddChar AddCircle.toCircle_addChar

theorem unitAddCircleAddChar_nsmul_reducedFractionPoint
    {Q : ℕ} (x : reducedFractionIndices Q) (n : ℕ) :
    unitAddCircleAddChar (n • reducedFractionPoint x) =
      ZMod.stdAddChar ((x.2 : ZMod x.1.1) * (n : ZMod x.1.1)) := by
  calc
    unitAddCircleAddChar (n • reducedFractionPoint x) =
        unitAddCircleAddChar (reducedFractionPoint x) ^ n :=
      AddChar.map_nsmul_eq_pow _ _ _
    _ = ZMod.stdAddChar (x.2 : ZMod x.1.1) ^ n := by
      rfl
    _ = ZMod.stdAddChar (n • (x.2 : ZMod x.1.1)) := by
      rw [AddChar.map_nsmul_eq_pow]
    _ = ZMod.stdAddChar
        ((x.2 : ZMod x.1.1) * (n : ZMod x.1.1)) := by
      congr 1
      simp [nsmul_eq_mul, mul_comm]

theorem addOrderOf_coe_unit {q : ℕ} [NeZero q]
    (u : (ZMod q)ˣ) :
    addOrderOf (u : ZMod q) = q := by
  rw [← ZMod.natCast_zmod_val (u : ZMod q)]
  rw [ZMod.addOrderOf_coe (u : ZMod q).val (NeZero.ne q)]
  have hu := ZMod.val_coe_unit_coprime u
  rw [Nat.gcd_comm, hu.gcd_eq_one, Nat.div_one]

theorem addOrderOf_reducedFractionPoint {Q : ℕ}
    (x : reducedFractionIndices Q) :
    addOrderOf (reducedFractionPoint x) = x.1.1 := by
  rw [reducedFractionPoint,
    addOrderOf_injective _ (ZMod.toAddCircle_injective _),
    addOrderOf_coe_unit]

theorem reducedFractionPoint_injective {Q : ℕ} :
    Function.Injective
      (reducedFractionPoint : reducedFractionIndices Q → UnitAddCircle) := by
  intro x y hxy
  have hq : x.1.1 = y.1.1 := by
    rw [← addOrderOf_reducedFractionPoint x,
      ← addOrderOf_reducedFractionPoint y, hxy]
  rcases x with ⟨q, u⟩
  rcases y with ⟨r, v⟩
  have hqr : q = r := Subtype.ext hq
  subst r
  have huv : u = v := by
    apply Units.ext
    apply ZMod.toAddCircle_injective q.1
    exact hxy
  subst v
  exact Sigma.ext_iff.mpr ⟨rfl, HEq.rfl⟩

theorem one_div_sq_le_dist_reducedFractionPoint
    {Q : ℕ} {x y : reducedFractionIndices Q} (hxy : x ≠ y) :
    (1 : ℝ) / (Q : ℝ) ^ 2 ≤
      dist (reducedFractionPoint x) (reducedFractionPoint y) := by
  have hxq := x.1.2
  have hyq := y.1.2
  simp only [Finset.mem_Icc] at hxq hyq
  have hQ : 0 < Q := by omega
  have hxzero : x.1.1 • reducedFractionPoint x = 0 := by
    rw [← addOrderOf_reducedFractionPoint x, addOrderOf_nsmul_eq_zero]
  have hyzero : y.1.1 • reducedFractionPoint y = 0 := by
    rw [← addOrderOf_reducedFractionPoint y, addOrderOf_nsmul_eq_zero]
  have hproduct :
      (x.1.1 * y.1.1) •
          (reducedFractionPoint x - reducedFractionPoint y) = 0 := by
    rw [nsmul_sub]
    rw [mul_nsmul, hxzero, nsmul_zero]
    rw [mul_comm, mul_nsmul, hyzero, nsmul_zero, sub_zero]
  have hproduct_pos : 0 < x.1.1 * y.1.1 := Nat.mul_pos hxq.1 hyq.1
  have hfinite :
      IsOfFinAddOrder (reducedFractionPoint x - reducedFractionPoint y) :=
    isOfFinAddOrder_iff_nsmul_eq_zero.mpr
      ⟨x.1.1 * y.1.1, hproduct_pos, hproduct⟩
  have hdiff : reducedFractionPoint x - reducedFractionPoint y ≠ 0 :=
    sub_ne_zero.mpr (reducedFractionPoint_injective.ne hxy)
  have horder :
      addOrderOf (reducedFractionPoint x - reducedFractionPoint y) ≤
        x.1.1 * y.1.1 :=
    addOrderOf_le_of_nsmul_eq_zero hproduct_pos hproduct
  have hunit :
      (1 : ℝ) ≤
        (addOrderOf
          (reducedFractionPoint x - reducedFractionPoint y) : ℝ) *
          ‖reducedFractionPoint x - reducedFractionPoint y‖ := by
    simpa [nsmul_eq_mul] using
      AddCircle.le_add_order_smul_norm_of_isOfFinAddOrder hfinite hdiff
  rw [dist_eq_norm]
  rw [div_le_iff₀ (sq_pos_of_pos (Nat.cast_pos.mpr hQ))]
  calc
    (1 : ℝ) ≤
        (addOrderOf
          (reducedFractionPoint x - reducedFractionPoint y) : ℝ) *
          ‖reducedFractionPoint x - reducedFractionPoint y‖ := hunit
    _ ≤ ((x.1.1 * y.1.1 : ℕ) : ℝ) *
          ‖reducedFractionPoint x - reducedFractionPoint y‖ := by
      gcongr
    _ ≤ (Q : ℝ) ^ 2 *
          ‖reducedFractionPoint x - reducedFractionPoint y‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      norm_cast
      nlinarith
    _ = ‖reducedFractionPoint x - reducedFractionPoint y‖ *
          (Q : ℝ) ^ 2 := by ring

theorem sum_weighted_norm_mul_primitiveTwists_le
    (Q : ℕ)
    (A B : (q : ℕ) → primitiveCharacters q → ℂ) :
    (∑ q ∈ Finset.Ioc 0 Q,
      (q : ℝ) / (q.totient : ℝ) *
        ∑ psi : primitiveCharacters q, ‖A q psi * B q psi‖) ≤
      Real.sqrt
          (∑ q ∈ Finset.Ioc 0 Q,
            (q : ℝ) / (q.totient : ℝ) *
              ∑ psi : primitiveCharacters q, ‖A q psi‖ ^ 2) *
        Real.sqrt
          (∑ q ∈ Finset.Ioc 0 Q,
            (q : ℝ) / (q.totient : ℝ) *
              ∑ psi : primitiveCharacters q, ‖B q psi‖ ^ 2) := by
  classical
  let indices : Finset (Σ q : ℕ, primitiveCharacters q) :=
    (Finset.Ioc 0 Q).sigma fun q => (Finset.univ : Finset (primitiveCharacters q))
  have hw (q : ℕ) : 0 ≤ (q : ℝ) / (q.totient : ℝ) := by positivity
  have hprod (q : ℕ) (a b : ℝ) :
      (Real.sqrt ((q : ℝ) / (q.totient : ℝ)) * a) *
        (Real.sqrt ((q : ℝ) / (q.totient : ℝ)) * b) =
      ((q : ℝ) / (q.totient : ℝ)) * (a * b) := by
    rw [mul_mul_mul_comm, Real.mul_self_sqrt (hw q)]
  simpa only [indices, Finset.sum_sigma, Finset.mul_sum, norm_mul, mul_pow,
    hprod, Real.sq_sqrt, hw] using
    Real.sum_mul_le_sqrt_mul_sqrt indices
      (fun z => Real.sqrt ((z.1 : ℝ) / (z.1.totient : ℝ)) * ‖A z.1 z.2‖)
      (fun z => Real.sqrt ((z.1 : ℝ) / (z.1.totient : ℝ)) * ‖B z.1 z.2‖)

end PrimeGap186

section
open Set

noncomputable def PrimeGap186.centeredRepresentative (z : UnitAddCircle) : ℝ :=
  AddCircle.equivIco 1 (-(1 / 2 : ℝ)) z

theorem PrimeGap186.norm_eq_abs_centeredRepresentative (z : UnitAddCircle) :
    ‖z‖ = |PrimeGap186.centeredRepresentative z| := by
  have hmem : PrimeGap186.centeredRepresentative z ∈ Set.Ico (-(1 / 2 : ℝ)) (1 / 2) := by
    have hz := (AddCircle.equivIco 1 (-(1 / 2 : ℝ)) z).property
    constructor
    · exact hz.1
    · dsimp [PrimeGap186.centeredRepresentative]
      linarith [hz.2]
  have habs : |PrimeGap186.centeredRepresentative z| ≤ (1 / 2 : ℝ) :=
    abs_le.mpr ⟨hmem.1, hmem.2.le⟩
  simpa only [PrimeGap186.centeredRepresentative, AddCircle.coe_equivIco] using
    (AddCircle.norm_coe_eq_abs_iff 1
      (x := PrimeGap186.centeredRepresentative z) one_ne_zero).2
      (by simpa using habs)

theorem PrimeGap186.dist_le_abs_centeredRepresentative_sub_sub
    (a b base : UnitAddCircle) :
    dist a b ≤
      |PrimeGap186.centeredRepresentative (a - base) -
        PrimeGap186.centeredRepresentative (b - base)| := by
  rw [dist_eq_norm]
  have hcoe :
      ((PrimeGap186.centeredRepresentative (a - base) -
        PrimeGap186.centeredRepresentative (b - base) : ℝ) : UnitAddCircle) = a - b := by
    change (PrimeGap186.centeredRepresentative (a - base) : UnitAddCircle) -
      (PrimeGap186.centeredRepresentative (b - base) : UnitAddCircle) = a - b
    simp only [PrimeGap186.centeredRepresentative, AddCircle.coe_equivIco]
    abel
  calc
    ‖a - b‖ =
        ‖((PrimeGap186.centeredRepresentative (a - base) -
          PrimeGap186.centeredRepresentative (b - base) : ℝ) : UnitAddCircle)‖ := by rw [hcoe]
    _ ≤ |PrimeGap186.centeredRepresentative (a - base) -
        PrimeGap186.centeredRepresentative (b - base)| :=
      QuotientAddGroup.norm_mk_le_norm

noncomputable def PrimeGap186.packingBin {ι : Type*}
    (y : ι → UnitAddCircle) (i j : ι) (δ : ℝ) : ℕ :=
  ⌊|PrimeGap186.centeredRepresentative (y j - y i)| / δ⌋₊

noncomputable def PrimeGap186.packingKey {ι : Type*} (y : ι → UnitAddCircle) (i : ι) (δ : ℝ)
    (j : {j // j ≠ i}) : ℕ ⊕ ℕ :=
  if 0 ≤ PrimeGap186.centeredRepresentative (y j - y i) then
    Sum.inl (PrimeGap186.packingBin y i j δ)
  else
    Sum.inr (PrimeGap186.packingBin y i j δ)

theorem PrimeGap186.packingKey_injective {ι : Type*}
    (y : ι → UnitAddCircle) (i : ι) {δ : ℝ} (hδ : 0 < δ)
    (hsep : Pairwise fun j k => δ ≤ dist (y j) (y k)) :
    Function.Injective (PrimeGap186.packingKey y i δ) := by
  intro a b hab
  by_contra hab'
  have hab_val : (a : ι) ≠ b := fun h => hab' (Subtype.ext h)
  have hsep_ab : δ ≤ dist (y a) (y b) := hsep hab_val
  let ca := PrimeGap186.centeredRepresentative (y a - y i)
  let cb := PrimeGap186.centeredRepresentative (y b - y i)
  have hmetric : dist (y a) (y b) ≤ |ca - cb| := by
    simpa [ca, cb] using PrimeGap186.dist_le_abs_centeredRepresentative_sub_sub (y a) (y b) (y i)
  have hfloor_bounds (c : ℝ) :
      ((⌊|c| / δ⌋₊ : ℕ) : ℝ) * δ ≤ |c| ∧
        |c| < (((⌊|c| / δ⌋₊ : ℕ) : ℝ) + 1) * δ := by
    constructor
    · exact (le_div_iff₀ hδ).mp (Nat.floor_le (div_nonneg (abs_nonneg c) hδ.le))
    · exact (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one (|c| / δ))
  have hba := hfloor_bounds ca
  have hbb := hfloor_bounds cb
  by_cases ha : 0 ≤ ca <;> by_cases hb : 0 ≤ cb
  · have hn : PrimeGap186.packingBin y i a δ = PrimeGap186.packingBin y i b δ := by
      simpa [PrimeGap186.packingKey, ca, cb, ha, hb] using hab
    have hca : |ca| = ca := abs_of_nonneg ha
    have hcb : |cb| = cb := abs_of_nonneg hb
    rw [hca] at hba
    rw [hcb] at hbb
    have hbin : (⌊|ca| / δ⌋₊ : ℝ) = (⌊|cb| / δ⌋₊ : ℝ) := by
      exact_mod_cast (show ⌊|ca| / δ⌋₊ = ⌊|cb| / δ⌋₊ by
        simpa [PrimeGap186.packingBin, ca, cb] using hn)
    rw [hca, hcb] at hbin
    rw [← hbin] at hbb
    have : |ca - cb| < δ := by rw [abs_lt]; constructor <;> nlinarith
    linarith
  · exfalso
    simp [PrimeGap186.packingKey, ca, cb, ha, hb] at hab
  · exfalso
    simp [PrimeGap186.packingKey, ca, cb, ha, hb] at hab
  · have hn : PrimeGap186.packingBin y i a δ = PrimeGap186.packingBin y i b δ := by
      simpa [PrimeGap186.packingKey, ca, cb, ha, hb] using hab
    have hca : |ca| = -ca := abs_of_nonpos (le_of_not_ge ha)
    have hcb : |cb| = -cb := abs_of_nonpos (le_of_not_ge hb)
    rw [hca] at hba
    rw [hcb] at hbb
    have hbin : (⌊|ca| / δ⌋₊ : ℝ) = (⌊|cb| / δ⌋₊ : ℝ) := by
      exact_mod_cast (show ⌊|ca| / δ⌋₊ = ⌊|cb| / δ⌋₊ by
        simpa [PrimeGap186.packingBin, ca, cb] using hn)
    rw [hca, hcb] at hbin
    rw [← hbin] at hbb
    have : |ca - cb| < δ := by rw [abs_lt]; constructor <;> nlinarith
    linarith

noncomputable def PrimeGap186.packingMajorant (δ : ℝ) : ℕ ⊕ ℕ → ℝ :=
  Sum.elim (fun n => (1 / (n : ℝ) ^ 2) / δ ^ 2)
    (fun n => (1 / (n : ℝ) ^ 2) / δ ^ 2)

theorem PrimeGap186.hasSum_packingMajorant (δ : ℝ) :
    HasSum (PrimeGap186.packingMajorant δ) (Real.pi ^ 2 / (3 * δ ^ 2)) := by
  have hnat :
      HasSum (fun n : ℕ => (1 / (n : ℝ) ^ 2) / δ ^ 2)
        ((Real.pi ^ 2 / 6) / δ ^ 2) :=
    hasSum_zeta_two.div_const (δ ^ 2)
  convert HasSum.sum (f := PrimeGap186.packingMajorant δ) hnat hnat using 1
  ring

theorem PrimeGap186.packingTerm_le_majorant {ι : Type*}
    (y : ι → UnitAddCircle) (i : ι) {δ : ℝ} (hδ : 0 < δ)
    (hsep : Pairwise fun j k => δ ≤ dist (y j) (y k)) (j : {j // j ≠ i}) :
    (dist (y i) (y j) ^ 2)⁻¹ ≤ PrimeGap186.packingMajorant δ (PrimeGap186.packingKey y i δ j) := by
  let c := PrimeGap186.centeredRepresentative (y j - y i)
  let n := PrimeGap186.packingBin y i j δ
  have hsep_ij : δ ≤ dist (y i) (y j) := hsep (Ne.symm j.property)
  have hdist : dist (y i) (y j) = |c| := by
    rw [dist_comm, dist_eq_norm, PrimeGap186.norm_eq_abs_centeredRepresentative]
  have hn_le : (n : ℝ) * δ ≤ dist (y i) (y j) := by
    rw [hdist]
    exact (le_div_iff₀ hδ).mp
      (Nat.floor_le (div_nonneg (abs_nonneg c) hδ.le) :
        (n : ℝ) ≤ |c| / δ)
  have hratio : 1 ≤ |c| / δ := by
    apply (le_div_iff₀ hδ).2
    simpa [← hdist] using hsep_ij
  have hn_pos : 0 < n :=
    Nat.floor_pos.mpr hratio
  have hnδ_pos : 0 < (n : ℝ) * δ := mul_pos (by exact_mod_cast hn_pos) hδ
  have hsquare : ((n : ℝ) * δ) ^ 2 ≤ dist (y i) (y j) ^ 2 :=
    (sq_le_sq₀ hnδ_pos.le (dist_nonneg : 0 ≤ dist (y i) (y j))).2 hn_le
  have hinv : (dist (y i) (y j) ^ 2)⁻¹ ≤ (((n : ℝ) * δ) ^ 2)⁻¹ :=
    inv_anti₀ (sq_pos_of_pos hnδ_pos) hsquare
  by_cases hc : 0 ≤ c <;>
    simpa [PrimeGap186.packingMajorant, PrimeGap186.packingKey, PrimeGap186.packingBin, c, n, hc,
      mul_pow, mul_inv_rev, div_eq_mul_inv, mul_comm] using hinv

end
