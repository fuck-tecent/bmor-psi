import Mathlib
import Conjectures.Goldbach.ExplicitPsiSubTheta
import Conjectures.Goldbach.QuarticSquareSlice
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P013
import Conjectures.Goldbach.VaughanCutoffIdentity
import Conjectures.Goldbach.ChowlaHadicFiberEquidistribution

/- Original component Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.Lhs.
Source SHA256 f5a5b529f343db36fe91072fbd489c4ae33e6d76964fe3f63c2c02c79a12403f; Git blob f9248e6461627484e068517b528e037b16255fce.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart001

/-!
# The left side of (I.8.1) against the left side of Proposition 7.1 (H1)

`KcShiftP71.lhs : LhsStmt`.  Write `g(n) = Σ_(a ∈ A) Σ_q 1[q prime, a q = n - N, n ∈ J_a] W(q)`,
so that `V F71(n) = g(n)`.

* The primes `n` give exactly `lhs71`: for `n ∈ J_a` we have `n ≥ 4 x^(3/4) > z`, so `R_z(n) = 1`.
* For the other `n`, `0 ≤ g(n) ≤ τ(|n - N|) ≤ C (2x)^ε`, and `Σ_(n ≤ x, n not prime) Λ(n) = ψ(x) - θ(x)`
  is at most `log 4 √x + 2 x^(1/3) log x` (ExplicitPsiSubTheta).  With `ε = 1/24` the total is
  `O(x^(13/24)) ≤ x^(2/3)`.
* If `V = 0`, some mark set is empty, so `A` is empty and both sides vanish.
-/

namespace KcShiftP71

open Finset

section Lhs

open Classical

/-- At most one `q` for given `a` and `m`, and then `a ∣ m`, `m ≠ 0`. -/
theorem g_bound (a : ℕ) (ha : 1 ≤ a) (m : ℤ) (R : Prop) [Decidable R] (W : ℝ → ℝ)
    (hW : ∀ t, 0 ≤ W t ∧ W t ≤ 1) (s : Finset ℕ) :
    0 ≤ ∑ q ∈ s, (if (Nat.Prime q ∧ ((a : ℤ) * (q : ℤ) = m) ∧ R) then W (q : ℝ) else 0) ∧
    ∑ q ∈ s, (if (Nat.Prime q ∧ ((a : ℤ) * (q : ℤ) = m) ∧ R) then W (q : ℝ) else 0) ≤
      (if ((a : ℤ) ∣ m ∧ m ≠ 0) then 1 else 0) := by
  refine ⟨sum_nonneg fun q _ => by split_ifs; exacts [(hW _).1, le_rfl], ?_⟩
  rw [← sum_filter]
  set F := s.filter (fun q => Nat.Prime q ∧ ((a : ℤ) * (q : ℤ) = m) ∧ R) with hF
  rcases F.eq_empty_or_nonempty with hE | ⟨q0, hq0⟩
  · rw [hE, sum_empty]; split_ifs <;> norm_num
  · obtain ⟨hq0p, hq0e, _⟩ := (mem_filter.mp hq0).2
    have hcond : (a : ℤ) ∣ m ∧ m ≠ 0 := by
      refine ⟨⟨q0, hq0e.symm⟩, ?_⟩
      rw [← hq0e]
      have h1 : (0 : ℤ) < a := by exact_mod_cast ha
      have h2 : (0 : ℤ) < q0 := by exact_mod_cast hq0p.pos
      positivity
    rw [if_pos hcond]
    have hone : F.card ≤ 1 := by
      rw [card_le_one]
      intro q hq q' hq'
      have e1 := (mem_filter.mp hq).2.2.1
      have e2 := (mem_filter.mp hq').2.2.1
      have ha0 : (a : ℤ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
      have : (q : ℤ) = (q' : ℤ) := mul_left_cancel₀ ha0 (e1.trans e2.symm)
      exact_mod_cast this
    calc ∑ q ∈ F, W (q : ℝ) ≤ F.card • (1 : ℝ) := sum_le_card_nsmul _ _ _ fun q _ => (hW _).2
      _ ≤ 1 := by rw [nsmul_eq_mul, mul_one]; exact_mod_cast hone

/-- Summing over `a`: `g(n) ≤ τ(|m|)`. -/
theorem sum_g_le (A : Finset ℕ) (hA : ∀ a ∈ A, 1 ≤ a) (m : ℤ) (R : ℕ → Prop) [DecidablePred R] (W : ℝ → ℝ)
    (hW : ∀ t, 0 ≤ W t ∧ W t ≤ 1) (s : Finset ℕ) :
    0 ≤ ∑ a ∈ A, ∑ q ∈ s, (if (Nat.Prime q ∧ ((a : ℤ) * (q : ℤ) = m) ∧ R a) then W (q : ℝ) else 0) ∧
    ∑ a ∈ A, ∑ q ∈ s, (if (Nat.Prime q ∧ ((a : ℤ) * (q : ℤ) = m) ∧ R a) then W (q : ℝ) else 0) ≤
      (m.natAbs.divisors.card : ℝ) := by
  refine ⟨sum_nonneg fun a ha => (g_bound a (hA a ha) m (R a) W hW s).1, ?_⟩
  calc ∑ a ∈ A, ∑ q ∈ s, (if (Nat.Prime q ∧ ((a : ℤ) * (q : ℤ) = m) ∧ R a) then W (q : ℝ) else 0)
      ≤ ∑ a ∈ A, (if ((a : ℤ) ∣ m ∧ m ≠ 0) then (1 : ℝ) else 0) :=
        sum_le_sum fun a ha => (g_bound a (hA a ha) m (R a) W hW s).2
    _ = ((A.filter (fun a : ℕ => ((a : ℕ) : ℤ) ∣ m ∧ m ≠ 0)).card : ℝ) := by rw [sum_boole]
    _ ≤ (m.natAbs.divisors.card : ℝ) := by
        apply Nat.cast_le.mpr
        apply card_le_card
        intro a ha
        obtain ⟨_, hd, hm⟩ := mem_filter.mp ha
        rw [Nat.mem_divisors]
        exact ⟨Int.natCast_dvd.mp hd, by omega⟩

/-- `Σ_(n ≤ x, n not prime) Λ(n) = ψ(x) - θ(x)`. -/
theorem sum_nonprime_vonMangoldt (x : ℝ) :
    ∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n => ¬ Nat.Prime n), ArithmeticFunction.vonMangoldt n =
      Chebyshev.psi x - Chebyshev.theta x := by
  rw [← Conjectures.Goldbach.ExplicitPsiSubTheta_aux.psi_sum_eq_chebyshev,
    ← Conjectures.Goldbach.ExplicitPsiSubTheta_aux.theta_sum_eq_chebyshev,
    ← sum_filter_add_sum_filter_not (Icc 1 ⌊x⌋₊) Nat.Prime]
  have : ∑ n ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, ArithmeticFunction.vonMangoldt n =
      ∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, Real.log (p : ℝ) :=
    sum_congr rfl fun p hp => ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.mp hp).2
  rw [this]; ring

/-- If `V = 0` then `A` is empty. -/
theorem Aset_empty_of_V_zero (k : ℕ) (lam : ℕ → ℝ) (hV : Vmass71 k lam = 0) :
    Aset71 k lam = ∅ := by
  unfold Vmass71 at hV
  obtain ⟨i, _, hi⟩ := prod_eq_zero_iff.mp hV
  have hemp : markSet71 k lam i = ∅ := by
    rw [sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity)] at hi
    apply eq_empty_of_forall_notMem
    intro ℓ hℓ
    have h1 := hi ℓ hℓ
    have hp : Nat.Prime ℓ := (mem_filter.mp hℓ).2.1
    have : (0 : ℝ) < 1 / (ℓ : ℝ) := by
      have : (0 : ℝ) < ℓ := by exact_mod_cast hp.pos
      positivity
    linarith
  apply eq_empty_of_forall_notMem
  intro a ha
  have h := ((mem_filter.mp ha).2).2.2 i
  rw [hemp] at h
  simp at h

/-- `z = exp (L^ζ') < 4 x^(3/4)` once `L ≥ (4/3)^(1/(1-ζ'))`. -/
theorem z_lt (ζ' : ℝ) (hζ1 : ζ' < 1) (x : ℝ) (hx : 1 < x)
    (hL : (4 / 3 : ℝ) ^ ((1 - ζ')⁻¹) ≤ Real.log x) :
    Real.exp (Real.log x ^ ζ') < 4 * x ^ (3 / 4 : ℝ) := by
  have hx0 : 0 < x := by linarith
  set L := Real.log x with hLdef
  have hL0 : 0 < L := Real.log_pos hx
  have h1 : (4 / 3 : ℝ) ≤ L ^ (1 - ζ') := by
    have := Real.rpow_le_rpow (by positivity) hL (by linarith : (0 : ℝ) ≤ 1 - ζ')
    rwa [Real.rpow_inv_rpow (by norm_num) (by linarith)] at this
  have h2 : L = L ^ ζ' * L ^ (1 - ζ') := by
    rw [← Real.rpow_add hL0]; simp
  have h3 : L ^ ζ' ≤ (3 / 4) * L := by
    have hpos : 0 ≤ L ^ ζ' := Real.rpow_nonneg hL0.le _
    nlinarith
  have h4 : x ^ (3 / 4 : ℝ) = Real.exp ((3 / 4) * L) := by
    rw [Real.rpow_def_of_pos hx0, hLdef]; ring_nf
  rw [h4]
  have h5 := Real.exp_le_exp.mpr h3
  have h6 : 0 < Real.exp ((3 / 4) * L) := Real.exp_pos _
  linarith

theorem lhs : LhsStmt := by
  intro θ₂ ζ' k _ _ hζ1 _ B₀ _ N _ _
  obtain ⟨Cτ, hCτ, hτ⟩ :=
    Conjectures.Goldbach.QuarticSquareSlice_aux.divisor_bound (1 / 24) (by norm_num)
  set M : ℝ := (4 / 3 : ℝ) ^ ((1 - ζ')⁻¹) with hM
  refine ⟨max (max (Real.exp M) (N.natAbs : ℝ)) (max 3 ((100 * Cτ + 1) ^ 24)),
    le_trans (le_max_left _ _) (le_max_right _ _), ?_⟩
  intro x hx lam _ W u v hWJ
  obtain ⟨hWb, _, hJ⟩ := hWJ
  have hx3 : (3 : ℝ) ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hxN : (N.natAbs : ℝ) ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxM : Real.exp M ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxC : (100 * Cτ + 1) ^ 24 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hx0 : 0 < x := by linarith
  have hLM : M ≤ Real.log x := by rw [Real.le_log_iff_exp_le hx0]; exact hxM
  have hz := z_lt ζ' hζ1 x (by linarith) hLM
  set z := Real.exp (Real.log x ^ ζ') with hzdef
  set A := Aset71 k lam with hAdef
  have hA1 : ∀ a ∈ A, 1 ≤ a := fun a ha => (mem_Icc.mp (mem_filter.mp ha).1).1
  -- g(n)
  set g : ℕ → ℝ := fun n => ∑ a ∈ A, ∑ q ∈ rng x N,
    (if (Nat.Prime q ∧ ((a : ℤ) * (q : ℤ) = (n : ℤ) - N) ∧ u a ≤ (n : ℝ) ∧ (n : ℝ) ≤ v a)
      then W (q : ℝ) else 0) with hgdef
  have hg : ∀ n : ℕ, 0 ≤ g n ∧ g n ≤ ((((n : ℤ) - N).natAbs.divisors.card : ℕ) : ℝ) := fun n => sum_g_le A hA1 ((n : ℤ) - N) (fun a => u a ≤ (n : ℝ) ∧ (n : ℝ) ≤ v a) W hWb (rng x N)
  -- V F71 = g
  by_cases hV : Vmass71 k lam = 0
  · have hAe : A = ∅ := Aset_empty_of_V_zero k lam hV
    have hl : lhs71 x N k lam W u v = 0 := by
      unfold lhs71; rw [← hAdef, hAe, sum_empty]
    rw [hV, hl]
    simp only [zero_mul, sub_self, abs_zero]
    exact Real.rpow_nonneg hx0.le _
  have hVF : Vmass71 k lam * (∑ n ∈ Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n * Rz z n *
      F71 x N k lam W u v n) = ∑ n ∈ Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n * Rz z n * g n := by
    rw [mul_sum]
    refine sum_congr rfl fun n _ => ?_
    simp only [F71, hgdef, ← hAdef]
    field_simp
  rw [hVF]
  -- the prime part equals lhs71
  have hprime : ∑ n ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, ArithmeticFunction.vonMangoldt n * Rz z n * g n =
      lhs71 x N k lam W u v := by
    unfold lhs71
    rw [← hAdef]
    simp only [hgdef, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun a ha => ?_
    rw [Finset.sum_comm (s := (Icc 1 ⌊x⌋₊).filter Nat.Prime) (t := rng x N),
      Finset.sum_comm (s := rng x N) (t := rng x N)]
    refine sum_congr rfl fun q _ => ?_
    -- both sides: sums over n (resp. p) with at most the term n = a q + N
    have hsub : (Icc 1 ⌊x⌋₊).filter Nat.Prime ⊆ rng x N := by
      intro n hn
      have hn' := mem_Icc.mp (mem_filter.mp hn).1
      rw [rng, mem_range]
      have : ⌊x⌋₊ ≤ ⌊x + (N.natAbs : ℝ)⌋₊ := Nat.floor_le_floor (by have : (0 : ℝ) ≤ (N.natAbs : ℝ) := Nat.cast_nonneg _; linarith)
      omega
    rw [← sum_subset hsub]
    · refine sum_congr rfl fun n hn => ?_
      have hnp : Nat.Prime n := (mem_filter.mp hn).2
      by_cases hc : (Nat.Prime q ∧ ((a : ℤ) * (q : ℤ) = (n : ℤ) - N) ∧ u a ≤ (n : ℝ) ∧ (n : ℝ) ≤ v a)
      · have hRz : Rz z n = 1 := by
          unfold Rz
          rw [if_pos]
          right
          rw [Nat.Prime.minFac_eq hnp]
          have := (hJ a ha).1
          linarith [hc.2.2.1]
        rw [if_pos hc, if_pos ⟨hnp, hc.1, hc.2.2.1, hc.2.2.2, by linarith [hc.2.1]⟩, hRz,
          ArithmeticFunction.vonMangoldt_apply_prime hnp]
        ring
      · rw [if_neg hc, if_neg]
        · ring
        · rintro ⟨_, hq, h1, h2, h3⟩
          exact hc ⟨hq, by linarith, h1, h2⟩
    · intro p hp hpn
      rw [if_neg]
      rintro ⟨hpp, _, h1, h2, _⟩
      apply hpn
      rw [mem_filter, mem_Icc]
      refine ⟨⟨hpp.one_lt.le, Nat.le_floor ?_⟩, hpp⟩
      exact le_trans h2 (hJ a ha).2.2
  rw [← sum_filter_add_sum_filter_not (Icc 1 ⌊x⌋₊) Nat.Prime, hprime, add_sub_cancel_left]
  -- the non-prime part
  set D := ∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n => ¬ Nat.Prime n),
    ArithmeticFunction.vonMangoldt n * Rz z n * g n with hD
  have hτx : ∀ n ∈ Icc 1 ⌊x⌋₊, g n ≤ Cτ * (2 * x) ^ (1 / 24 : ℝ) := by
    intro n hn
    have hn' := mem_Icc.mp hn
    refine le_trans (hg n).2 (le_trans (hτ _) ?_)
    apply mul_le_mul_of_nonneg_left _ hCτ.le
    apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
    have hnx : (n : ℝ) ≤ x := le_trans (by exact_mod_cast hn'.2) (Nat.floor_le hx0.le)
    have : (((n : ℤ) - N).natAbs : ℝ) = |(n : ℝ) - (N : ℝ)| := by
      rw [Nat.cast_natAbs, Int.cast_abs]; push_cast; ring_nf
    rw [this]
    have hNabs : |(N : ℝ)| = (N.natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
    calc |(n : ℝ) - (N : ℝ)| ≤ |(n : ℝ)| + |(N : ℝ)| := abs_sub _ _
      _ ≤ 2 * x := by
          rw [abs_of_nonneg (Nat.cast_nonneg n), hNabs]; linarith
  have hD0 : 0 ≤ D := by
    refine sum_nonneg fun n _ => mul_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ?_) (hg n).1
    unfold Rz; split_ifs <;> norm_num
  have hDle : D ≤ Cτ * (2 * x) ^ (1 / 24 : ℝ) * (Chebyshev.psi x - Chebyshev.theta x) := by
    rw [← sum_nonprime_vonMangoldt, mul_sum]
    refine sum_le_sum fun n hn => ?_
    have hΛ : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
    have hR : 0 ≤ Rz z n ∧ Rz z n ≤ 1 := by unfold Rz; split_ifs <;> norm_num
    have hgn := hτx n (mem_filter.mp hn).1
    have hg0 := (hg n).1
    calc ArithmeticFunction.vonMangoldt n * Rz z n * g n ≤ ArithmeticFunction.vonMangoldt n * 1 * g n := by
          apply mul_le_mul_of_nonneg_right _ hg0
          exact mul_le_mul_of_nonneg_left hR.2 hΛ
      _ ≤ Cτ * (2 * x) ^ (1 / 24 : ℝ) * ArithmeticFunction.vonMangoldt n := by
          rw [mul_one, mul_comm]; exact mul_le_mul_of_nonneg_right hgn hΛ
  obtain ⟨_, hψθ⟩ := Conjectures.Goldbach.ExplicitPsiSubTheta_aux.bound (by linarith : (2 : ℝ) ≤ x)
  -- arithmetic with y = x^(1/24)
  set y := x ^ (1 / 24 : ℝ) with hydef
  have hy0 : 0 < y := Real.rpow_pos_of_pos hx0 _
  have hpow : ∀ r : ℕ, x ^ ((r : ℝ) / 24) = y ^ r := by
    intro r
    rw [hydef, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; congr 1; ring
  have hsq : Real.sqrt x = y ^ 12 := by
    rw [Real.sqrt_eq_rpow, ← hpow 12]; norm_num
  have h13 : x ^ (1 / 3 : ℝ) = y ^ 8 := by rw [← hpow 8]; norm_num
  have h23 : x ^ (2 / 3 : ℝ) = y ^ 16 := by rw [← hpow 16]; norm_num
  have hlog : Real.log x ≤ 24 * y := by
    have := Real.log_le_rpow_div hx0.le (by norm_num : (0 : ℝ) < 1 / 24)
    rw [← hydef] at this; linarith
  have h2x : (2 * x) ^ (1 / 24 : ℝ) ≤ 2 * y := by
    rw [Real.mul_rpow (by norm_num) hx0.le, ← hydef]
    apply mul_le_mul_of_nonneg_right _ hy0.le
    have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 / 24 : ℝ) ≤ 1)
    simpa using this
  have hyC : 100 * Cτ + 1 ≤ y := by
    have := Real.rpow_le_rpow (by positivity) hxC (by norm_num : (0 : ℝ) ≤ 1 / 24)
    rw [← hydef] at this
    have e : ((100 * Cτ + 1) ^ 24) ^ (1 / 24 : ℝ) = 100 * Cτ + 1 := by
      have := Real.pow_rpow_inv_natCast (by positivity : (0 : ℝ) ≤ 100 * Cτ + 1) (by norm_num : (24 : ℕ) ≠ 0)
      rw [show ((24 : ℕ) : ℝ)⁻¹ = 1 / 24 by norm_num] at this
      exact this
    rw [e] at this; exact this
  have hy1 : 1 ≤ y := by linarith
  have hlog4 : Real.log 4 ≤ 2 := by
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_lt_d9; linarith
  rw [abs_of_nonneg hD0, h23]
  rw [hsq, h13] at hψθ
  have hψθ' : Chebyshev.psi x - Chebyshev.theta x ≤ 50 * y ^ 13 := by
    have hlog0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    have e1 : Real.log 4 * y ^ 12 ≤ 2 * y ^ 13 := by
      have : y ^ 12 ≤ y ^ 13 := pow_le_pow_right₀ hy1 (by norm_num)
      have : 0 ≤ y ^ 12 := by positivity
      nlinarith
    have e2 : 2 * y ^ 8 * Real.log x ≤ 48 * y ^ 13 := by
      have : y ^ 9 ≤ y ^ 13 := pow_le_pow_right₀ hy1 (by norm_num)
      have : 0 ≤ y ^ 8 := by positivity
      calc 2 * y ^ 8 * Real.log x ≤ 2 * y ^ 8 * (24 * y) := by gcongr
        _ = 48 * y ^ 9 := by ring
        _ ≤ 48 * y ^ 13 := by linarith
    linarith
  have hpt : 0 ≤ Chebyshev.psi x - Chebyshev.theta x := by
    rw [← sum_nonprime_vonMangoldt]
    exact sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
  calc D ≤ Cτ * (2 * x) ^ (1 / 24 : ℝ) * (Chebyshev.psi x - Chebyshev.theta x) := hDle
    _ ≤ Cτ * (2 * y) * (50 * y ^ 13) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left h2x hCτ.le) hψθ' hpt (by positivity)
    _ = (100 * Cτ) * y ^ 14 := by ring
    _ ≤ y * y ^ 14 := by
        apply mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ ≤ y ^ 16 := by
        have : y ^ 15 ≤ y ^ 16 := pow_le_pow_right₀ hy1 (by norm_num)
        calc y * y ^ 14 = y ^ 15 := by ring
          _ ≤ y ^ 16 := this

/- Uniform prime-power removal with its actual geometric shift bound exposed. -/
theorem lhs_uniform_geometric : (∀ (θ₂ ζ' : ℝ) (k : ℕ), 0 < θ₂ → θ₂ < ζ' → ζ' < 1 → 1 ≤ k → ∀ B₀ : ℝ, 2 ≤ B₀ →
  ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ N : ℤ, N ≠ 0 → Even N → (N.natAbs : ℝ) ≤ x →
  ∀ lam : ℕ → ℝ, Fam71 x k lam B₀ θ₂ → ∀ W : ℝ → ℝ, ∀ u v : ℕ → ℝ, WJ71 x k lam W u v →
    |Vmass71 k lam * (∑ n ∈ Finset.Icc 1 (Nat.floor x),
        ArithmeticFunction.vonMangoldt n * Rz (Real.exp (Real.log x ^ ζ')) n *
          F71 x N k lam W u v n) - lhs71 x N k lam W u v| ≤ x ^ (2 / 3 : ℝ)) := by
  intro θ₂ ζ' k _ _ hζ1 _ B₀ _
  obtain ⟨Cτ, hCτ, hτ⟩ :=
    Conjectures.Goldbach.QuarticSquareSlice_aux.divisor_bound (1 / 24) (by norm_num)
  set M : ℝ := (4 / 3 : ℝ) ^ ((1 - ζ')⁻¹) with hM
  refine ⟨max (max (Real.exp M) 1) (max 3 ((100 * Cτ + 1) ^ 24)),
    le_trans (le_max_left _ _) (le_max_right _ _), ?_⟩
  intro x hx N _ _ hxN lam _ W u v hWJ
  obtain ⟨hWb, _, hJ⟩ := hWJ
  have hx3 : (3 : ℝ) ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hxM : Real.exp M ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxC : (100 * Cτ + 1) ^ 24 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hx0 : 0 < x := by linarith
  have hLM : M ≤ Real.log x := by rw [Real.le_log_iff_exp_le hx0]; exact hxM
  have hz := z_lt ζ' hζ1 x (by linarith) hLM
  set z := Real.exp (Real.log x ^ ζ') with hzdef
  set A := Aset71 k lam with hAdef
  have hA1 : ∀ a ∈ A, 1 ≤ a := fun a ha => (mem_Icc.mp (mem_filter.mp ha).1).1
  -- g(n)
  set g : ℕ → ℝ := fun n => ∑ a ∈ A, ∑ q ∈ rng x N,
    (if (Nat.Prime q ∧ ((a : ℤ) * (q : ℤ) = (n : ℤ) - N) ∧ u a ≤ (n : ℝ) ∧ (n : ℝ) ≤ v a)
      then W (q : ℝ) else 0) with hgdef
  have hg : ∀ n : ℕ, 0 ≤ g n ∧ g n ≤ ((((n : ℤ) - N).natAbs.divisors.card : ℕ) : ℝ) := fun n => sum_g_le A hA1 ((n : ℤ) - N) (fun a => u a ≤ (n : ℝ) ∧ (n : ℝ) ≤ v a) W hWb (rng x N)
  -- V F71 = g
  by_cases hV : Vmass71 k lam = 0
  · have hAe : A = ∅ := Aset_empty_of_V_zero k lam hV
    have hl : lhs71 x N k lam W u v = 0 := by
      unfold lhs71; rw [← hAdef, hAe, sum_empty]
    rw [hV, hl]
    simp only [zero_mul, sub_self, abs_zero]
    exact Real.rpow_nonneg hx0.le _
  have hVF : Vmass71 k lam * (∑ n ∈ Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n * Rz z n *
      F71 x N k lam W u v n) = ∑ n ∈ Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n * Rz z n * g n := by
    rw [mul_sum]
    refine sum_congr rfl fun n _ => ?_
    simp only [F71, hgdef, ← hAdef]
    field_simp
  rw [hVF]
  -- the prime part equals lhs71
  have hprime : ∑ n ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, ArithmeticFunction.vonMangoldt n * Rz z n * g n =
      lhs71 x N k lam W u v := by
    unfold lhs71
    rw [← hAdef]
    simp only [hgdef, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun a ha => ?_
    rw [Finset.sum_comm (s := (Icc 1 ⌊x⌋₊).filter Nat.Prime) (t := rng x N),
      Finset.sum_comm (s := rng x N) (t := rng x N)]
    refine sum_congr rfl fun q _ => ?_
    -- both sides: sums over n (resp. p) with at most the term n = a q + N
    have hsub : (Icc 1 ⌊x⌋₊).filter Nat.Prime ⊆ rng x N := by
      intro n hn
      have hn' := mem_Icc.mp (mem_filter.mp hn).1
      rw [rng, mem_range]
      have : ⌊x⌋₊ ≤ ⌊x + (N.natAbs : ℝ)⌋₊ := Nat.floor_le_floor (by have : (0 : ℝ) ≤ (N.natAbs : ℝ) := Nat.cast_nonneg _; linarith)
      omega
    rw [← sum_subset hsub]
    · refine sum_congr rfl fun n hn => ?_
      have hnp : Nat.Prime n := (mem_filter.mp hn).2
      by_cases hc : (Nat.Prime q ∧ ((a : ℤ) * (q : ℤ) = (n : ℤ) - N) ∧ u a ≤ (n : ℝ) ∧ (n : ℝ) ≤ v a)
      · have hRz : Rz z n = 1 := by
          unfold Rz
          rw [if_pos]
          right
          rw [Nat.Prime.minFac_eq hnp]
          have := (hJ a ha).1
          linarith [hc.2.2.1]
        rw [if_pos hc, if_pos ⟨hnp, hc.1, hc.2.2.1, hc.2.2.2, by linarith [hc.2.1]⟩, hRz,
          ArithmeticFunction.vonMangoldt_apply_prime hnp]
        ring
      · rw [if_neg hc, if_neg]
        · ring
        · rintro ⟨_, hq, h1, h2, h3⟩
          exact hc ⟨hq, by linarith, h1, h2⟩
    · intro p hp hpn
      rw [if_neg]
      rintro ⟨hpp, _, h1, h2, _⟩
      apply hpn
      rw [mem_filter, mem_Icc]
      refine ⟨⟨hpp.one_lt.le, Nat.le_floor ?_⟩, hpp⟩
      exact le_trans h2 (hJ a ha).2.2
  rw [← sum_filter_add_sum_filter_not (Icc 1 ⌊x⌋₊) Nat.Prime, hprime, add_sub_cancel_left]
  -- the non-prime part
  set D := ∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n => ¬ Nat.Prime n),
    ArithmeticFunction.vonMangoldt n * Rz z n * g n with hD
  have hτx : ∀ n ∈ Icc 1 ⌊x⌋₊, g n ≤ Cτ * (2 * x) ^ (1 / 24 : ℝ) := by
    intro n hn
    have hn' := mem_Icc.mp hn
    refine le_trans (hg n).2 (le_trans (hτ _) ?_)
    apply mul_le_mul_of_nonneg_left _ hCτ.le
    apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
    have hnx : (n : ℝ) ≤ x := le_trans (by exact_mod_cast hn'.2) (Nat.floor_le hx0.le)
    have : (((n : ℤ) - N).natAbs : ℝ) = |(n : ℝ) - (N : ℝ)| := by
      rw [Nat.cast_natAbs, Int.cast_abs]; push_cast; ring_nf
    rw [this]
    have hNabs : |(N : ℝ)| = (N.natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
    calc |(n : ℝ) - (N : ℝ)| ≤ |(n : ℝ)| + |(N : ℝ)| := abs_sub _ _
      _ ≤ 2 * x := by
          rw [abs_of_nonneg (Nat.cast_nonneg n), hNabs]; linarith
  have hD0 : 0 ≤ D := by
    refine sum_nonneg fun n _ => mul_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ?_) (hg n).1
    unfold Rz; split_ifs <;> norm_num
  have hDle : D ≤ Cτ * (2 * x) ^ (1 / 24 : ℝ) * (Chebyshev.psi x - Chebyshev.theta x) := by
    rw [← sum_nonprime_vonMangoldt, mul_sum]
    refine sum_le_sum fun n hn => ?_
    have hΛ : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
    have hR : 0 ≤ Rz z n ∧ Rz z n ≤ 1 := by unfold Rz; split_ifs <;> norm_num
    have hgn := hτx n (mem_filter.mp hn).1
    have hg0 := (hg n).1
    calc ArithmeticFunction.vonMangoldt n * Rz z n * g n ≤ ArithmeticFunction.vonMangoldt n * 1 * g n := by
          apply mul_le_mul_of_nonneg_right _ hg0
          exact mul_le_mul_of_nonneg_left hR.2 hΛ
      _ ≤ Cτ * (2 * x) ^ (1 / 24 : ℝ) * ArithmeticFunction.vonMangoldt n := by
          rw [mul_one, mul_comm]; exact mul_le_mul_of_nonneg_right hgn hΛ
  obtain ⟨_, hψθ⟩ := Conjectures.Goldbach.ExplicitPsiSubTheta_aux.bound (by linarith : (2 : ℝ) ≤ x)
  -- arithmetic with y = x^(1/24)
  set y := x ^ (1 / 24 : ℝ) with hydef
  have hy0 : 0 < y := Real.rpow_pos_of_pos hx0 _
  have hpow : ∀ r : ℕ, x ^ ((r : ℝ) / 24) = y ^ r := by
    intro r
    rw [hydef, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; congr 1; ring
  have hsq : Real.sqrt x = y ^ 12 := by
    rw [Real.sqrt_eq_rpow, ← hpow 12]; norm_num
  have h13 : x ^ (1 / 3 : ℝ) = y ^ 8 := by rw [← hpow 8]; norm_num
  have h23 : x ^ (2 / 3 : ℝ) = y ^ 16 := by rw [← hpow 16]; norm_num
  have hlog : Real.log x ≤ 24 * y := by
    have := Real.log_le_rpow_div hx0.le (by norm_num : (0 : ℝ) < 1 / 24)
    rw [← hydef] at this; linarith
  have h2x : (2 * x) ^ (1 / 24 : ℝ) ≤ 2 * y := by
    rw [Real.mul_rpow (by norm_num) hx0.le, ← hydef]
    apply mul_le_mul_of_nonneg_right _ hy0.le
    have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 / 24 : ℝ) ≤ 1)
    simpa using this
  have hyC : 100 * Cτ + 1 ≤ y := by
    have := Real.rpow_le_rpow (by positivity) hxC (by norm_num : (0 : ℝ) ≤ 1 / 24)
    rw [← hydef] at this
    have e : ((100 * Cτ + 1) ^ 24) ^ (1 / 24 : ℝ) = 100 * Cτ + 1 := by
      have := Real.pow_rpow_inv_natCast (by positivity : (0 : ℝ) ≤ 100 * Cτ + 1) (by norm_num : (24 : ℕ) ≠ 0)
      rw [show ((24 : ℕ) : ℝ)⁻¹ = 1 / 24 by norm_num] at this
      exact this
    rw [e] at this; exact this
  have hy1 : 1 ≤ y := by linarith
  have hlog4 : Real.log 4 ≤ 2 := by
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_lt_d9; linarith
  rw [abs_of_nonneg hD0, h23]
  rw [hsq, h13] at hψθ
  have hψθ' : Chebyshev.psi x - Chebyshev.theta x ≤ 50 * y ^ 13 := by
    have hlog0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    have e1 : Real.log 4 * y ^ 12 ≤ 2 * y ^ 13 := by
      have : y ^ 12 ≤ y ^ 13 := pow_le_pow_right₀ hy1 (by norm_num)
      have : 0 ≤ y ^ 12 := by positivity
      nlinarith
    have e2 : 2 * y ^ 8 * Real.log x ≤ 48 * y ^ 13 := by
      have : y ^ 9 ≤ y ^ 13 := pow_le_pow_right₀ hy1 (by norm_num)
      have : 0 ≤ y ^ 8 := by positivity
      calc 2 * y ^ 8 * Real.log x ≤ 2 * y ^ 8 * (24 * y) := by gcongr
        _ = 48 * y ^ 9 := by ring
        _ ≤ 48 * y ^ 13 := by linarith
    linarith
  have hpt : 0 ≤ Chebyshev.psi x - Chebyshev.theta x := by
    rw [← sum_nonprime_vonMangoldt]
    exact sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
  calc D ≤ Cτ * (2 * x) ^ (1 / 24 : ℝ) * (Chebyshev.psi x - Chebyshev.theta x) := hDle
    _ ≤ Cτ * (2 * y) * (50 * y ^ 13) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left h2x hCτ.le) hψθ' hpt (by positivity)
    _ = (100 * Cτ) * y ^ 14 := by ring
    _ ≤ y * y ^ 14 := by
        apply mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ ≤ y ^ 16 := by
        have : y ^ 15 ≤ y ^ 16 := pow_le_pow_right₀ hy1 (by norm_num)
        calc y * y ^ 14 = y ^ 15 := by ring
          _ ≤ y ^ 16 := this

end Lhs

end KcShiftP71

end SourcePart001

/- Original component Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.TypeI.EulerId.
Source SHA256 2a5ed0d22ab2c900af1be3bd802a7b756a49e7d654d7d379e100ccd7e57b73ed; Git blob d716e2a463b4ce858ff04a4bcee483d300f5662c.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart002

/-!
# `V_a E_z = S_a(N)` (end of Step 5 of Proposition I.8.3, at the shift)

`EzM z M` is the constant `E` of Lemma I.8.4 (the same formula as `Ez` of KTc2's Lem84),
`VaZ z N a = ∏_(p ≤ z, p ∤ a N) (1 - 1/(p - 1))` (the definition agreed with KTc and KTc2).
If every prime factor of `a N` is at most `z`, `N` is even and `(a, N) = 1`, then
`V_a E_z = S_a(N)`, because `(1 - 1/(p-1)) (1 - 1/p)⁻¹ = 1 - 1/(p-1)^2`.
-/

namespace KcShiftP71.TypeI

open Finset

open Classical in
/-- The constant `E` of Lemma I.8.4. -/
noncomputable def EzM (z : ℝ) (M : ℕ) : ℝ :=
  ∏' p : ℕ, if p.Prime then (if (p : ℝ) ≤ z ∨ p ∣ M then (1 - 1 / (p : ℝ))⁻¹
    else 1 - 1 / ((p : ℝ) - 1) ^ 2) else 1

open Classical in
/-- `V_a = ∏_(p ≤ z, p ∤ a N) (1 - 1/(p-1))`. -/
noncomputable def VaZ (z : ℝ) (N : ℤ) (a : ℕ) : ℝ :=
  ∏ p ∈ (Icc 1 (Nat.floor z)).filter (fun p => p.Prime ∧ ¬ p ∣ a * N.natAbs),
    (1 - 1 / ((p : ℝ) - 1))

/-- The factor of the twin prime constant. -/
noncomputable def hfac (p : ℕ) : ℝ := if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1

theorem hfac_pos (p : ℕ) : 0 < hfac p := by
  unfold hfac
  split_ifs with h
  · have hp : (3 : ℝ) ≤ p := by exact_mod_cast h.2
    have h1 : (4 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
    have h2 : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 4 := by
      apply one_div_le_one_div_of_le (by norm_num) h1
    linarith
  · norm_num

theorem multipliable_hfac : Multipliable hfac := by
  have he : hfac = fun p : ℕ => 1 + (if p.Prime ∧ 2 < p then -(1 / ((p : ℝ) - 1) ^ 2) else 0) := by
    funext p
    unfold hfac
    split_ifs <;> ring
  rw [he]
  apply Real.multipliable_one_add_of_summable
  apply Summable.of_norm_bounded (g := fun n : ℕ => 4 * (1 / (n : ℝ) ^ 2))
  · exact (Real.summable_one_div_nat_pow.mpr (by norm_num)).mul_left 4
  · intro p
    split_ifs with h
    · have hp : (3 : ℝ) ≤ p := by exact_mod_cast h.2
      have h1 : (p : ℝ) ^ 2 ≤ 4 * ((p : ℝ) - 1) ^ 2 := by nlinarith
      have hq : 0 < ((p : ℝ) - 1) ^ 2 := by nlinarith
      rw [norm_neg, Real.norm_eq_abs, abs_of_pos (by positivity)]
      calc 1 / ((p : ℝ) - 1) ^ 2 = 4 / (4 * ((p : ℝ) - 1) ^ 2) := by field_simp
        _ ≤ 4 / (p : ℝ) ^ 2 := div_le_div_of_nonneg_left (by norm_num) (by positivity) h1
        _ = 4 * (1 / (p : ℝ) ^ 2) := by ring
    · simp

/-- `V_a E_z = S_a(N)`. -/
theorem VaZ_mul_EzM (z : ℝ) (hz : 2 ≤ z) (N : ℤ) (hN : N ≠ 0) (hNe : Even N) (a : ℕ)
    (ha : a ≠ 0) (hcop : Nat.Coprime a N.natAbs)
    (hsmall : ∀ p ∈ (a * N.natAbs).primeFactors, (p : ℝ) ≤ z) :
    VaZ z N a * EzM z N.natAbs = Sa N a := by
  classical
  set M := N.natAbs with hM
  have hM0 : M ≠ 0 := Int.natAbs_ne_zero.mpr hN
  have h2M : 2 ∣ M := by
    have := (even_iff_two_dvd.mp hNe)
    exact Int.natAbs_dvd_natAbs.mpr this
  set S := (Icc 1 (Nat.floor z)).filter (fun p => p.Prime) with hS
  -- the factor of `E`
  set f : ℕ → ℝ := fun p => if p.Prime then (if (p : ℝ) ≤ z ∨ p ∣ M then (1 - 1 / (p : ℝ))⁻¹
    else 1 - 1 / ((p : ℝ) - 1) ^ 2) else 1 with hf
  have hmemS : ∀ p, p ∈ S ↔ p.Prime ∧ (p : ℝ) ≤ z := by
    intro p
    rw [hS, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨_, h2⟩, h3⟩
      exact ⟨h3, (Nat.le_floor_iff (by linarith)).mp h2⟩
    · rintro ⟨h3, h2⟩
      exact ⟨⟨h3.one_lt.le, Nat.le_floor h2⟩, h3⟩
  set r : ℕ → ℝ := fun p => if p ∈ S then f p / hfac p else 1 with hr
  have hfr : ∀ p, f p = hfac p * r p := by
    intro p
    by_cases hp : p ∈ S
    · simp only [hr, if_pos hp]
      field_simp [(hfac_pos p).ne']
    · simp only [hr, if_neg hp, mul_one]
      rw [hmemS] at hp
      by_cases hpp : p.Prime
      · have hpz : ¬ (p : ℝ) ≤ z := fun h => hp ⟨hpp, h⟩
        have hpM : ¬ p ∣ M := by
          intro hd
          have : p ∈ (a * M).primeFactors :=
            Nat.mem_primeFactors.mpr ⟨hpp, Dvd.dvd.mul_left hd a, Nat.mul_ne_zero ha hM0⟩
          exact hpz (hsmall p this)
        have h2p : 2 < p := by
          have : (2 : ℝ) < p := by push_neg at hpz; linarith
          exact_mod_cast this
        simp only [hf, hfac, if_pos hpp, if_pos (And.intro hpp h2p)]
        rw [if_neg (by tauto)]
      · simp only [hf, hfac, if_neg hpp]
        rw [if_neg (by tauto)]
  have hE : EzM z M = (∏' p, hfac p) * ∏ p ∈ S, r p := by
    unfold EzM
    have h1 : (fun p : ℕ => if p.Prime then (if (p : ℝ) ≤ z ∨ p ∣ M then (1 - 1 / (p : ℝ))⁻¹
        else 1 - 1 / ((p : ℝ) - 1) ^ 2) else 1) = fun p => hfac p * r p := by
      funext p
      exact hfr p
    rw [h1, multipliable_hfac.tprod_mul (multipliable_of_ne_finset_one (s := S)
      (fun p hp => by simp only [hr, if_neg hp]))]
    rw [tprod_eq_prod (f := r) (s := S) (fun p hp => by simp only [hr, if_neg hp])]
  -- the local factors
  set g : ℕ → ℝ := fun p => if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1 with hg
  have hloc : ∀ p ∈ S, (if ¬ p ∣ a * M then 1 - 1 / ((p : ℝ) - 1) else 1) * r p =
      if p ∣ a * M then (if p = 2 then 2 else g p) else 1 := by
    intro p hp
    have hp' := (hmemS p).mp hp
    simp only [hr, if_pos hp, hf, if_pos hp'.1]
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp'.1.two_le
    by_cases hd : p ∣ a * M
    · rw [if_neg (not_not.mpr hd), if_pos hd, if_pos (Or.inl hp'.2), one_mul]
      by_cases h2 : p = 2
      · subst h2
        simp [hfac]
        norm_num
      · have h2p : 2 < p := lt_of_le_of_ne hp'.1.two_le (Ne.symm h2)
        have h3 : (3 : ℝ) ≤ p := by exact_mod_cast h2p
        simp only [hfac, if_pos (And.intro hp'.1 h2p), if_neg h2, hg, if_pos h2p]
        have ha1 : (p : ℝ) - 1 ≠ 0 := by linarith
        have ha2 : (p : ℝ) - 2 ≠ 0 := by linarith
        have hp0 : (p : ℝ) ≠ 0 := by linarith
        rw [show (1 : ℝ) - 1 / ((p : ℝ) - 1) ^ 2 = (p : ℝ) * ((p : ℝ) - 2) / ((p : ℝ) - 1) ^ 2 by
          field_simp; ring]
        rw [show (1 : ℝ) - 1 / (p : ℝ) = ((p : ℝ) - 1) / (p : ℝ) by field_simp]
        field_simp
    · rw [if_pos hd, if_neg hd, if_pos (Or.inl hp'.2)]
      have h2 : p ≠ 2 := by
        rintro rfl
        exact hd (Dvd.dvd.mul_left h2M a)
      have h2p : 2 < p := lt_of_le_of_ne hp'.1.two_le (Ne.symm h2)
      have h3 : (3 : ℝ) ≤ p := by exact_mod_cast h2p
      simp only [hfac, if_pos (And.intro hp'.1 h2p)]
      have ha1 : (p : ℝ) - 1 ≠ 0 := by linarith
      have ha2 : (p : ℝ) - 2 ≠ 0 := by linarith
      have hp0 : (p : ℝ) ≠ 0 := by linarith
      rw [show (1 : ℝ) - 1 / ((p : ℝ) - 1) ^ 2 = (p : ℝ) * ((p : ℝ) - 2) / ((p : ℝ) - 1) ^ 2 by
        field_simp; ring]
      rw [show (1 : ℝ) - 1 / (p : ℝ) = ((p : ℝ) - 1) / (p : ℝ) by field_simp]
      rw [show (1 : ℝ) - 1 / ((p : ℝ) - 1) = ((p : ℝ) - 2) / ((p : ℝ) - 1) by field_simp; ring]
      field_simp
  have hVa : VaZ z N a = ∏ p ∈ S, (if ¬ p ∣ a * M then 1 - 1 / ((p : ℝ) - 1) else 1) := by
    unfold VaZ
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.filter_filter]
  rw [hVa, hE, mul_comm, mul_assoc, ← Finset.prod_mul_distrib]
  have hprod : ∏ p ∈ S, (r p * if ¬ p ∣ a * M then 1 - 1 / ((p : ℝ) - 1) else 1) =
      ∏ p ∈ (a * M).primeFactors, (if p = 2 then 2 else g p) := by
    rw [Finset.prod_congr rfl (fun p hp => (mul_comm _ _).trans (hloc p hp))]
    rw [← Finset.prod_filter]
    apply Finset.prod_congr
    · ext p
      rw [Finset.mem_filter, hmemS, Nat.mem_primeFactors]
      constructor
      · rintro ⟨⟨hp, _⟩, hd⟩
        exact ⟨hp, hd, Nat.mul_ne_zero ha hM0⟩
      · rintro ⟨hp, hd, hne⟩
        refine ⟨⟨hp, hsmall p ?_⟩, hd⟩
        exact Nat.mem_primeFactors.mpr ⟨hp, hd, hne⟩
    · intro p _
      rfl
  rw [hprod]
  -- split off `p = 2` and the prime factors of `a` and of `M`
  have h2mem : 2 ∈ (a * M).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, Dvd.dvd.mul_left h2M a, Nat.mul_ne_zero ha hM0⟩
  have hsplit : ∏ p ∈ (a * M).primeFactors, (if p = 2 then (2 : ℝ) else g p) =
      2 * ∏ p ∈ (a * M).primeFactors, g p := by
    rw [← Finset.mul_prod_erase _ (fun p => if p = 2 then (2 : ℝ) else g p) h2mem,
      ← Finset.mul_prod_erase _ g h2mem]
    have hg2 : g 2 = 1 := by simp [hg]
    rw [if_pos rfl, hg2, one_mul]
    congr 1
    apply Finset.prod_congr rfl
    intro p hp
    rw [if_neg (Finset.ne_of_mem_erase hp)]
  rw [hsplit, Nat.primeFactors_mul ha hM0,
    Finset.prod_union (Nat.Coprime.disjoint_primeFactors hcop)]
  unfold Sa Ser
  have hh : (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) =
      ∏' p, hfac p := rfl
  rw [hh]
  simp only [hg, hM]
  ring

end KcShiftP71.TypeI

end SourcePart002

/- Original component Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.TypeI.Rough.
Source SHA256 54a107afa22686eed32381665bf91caba7164f4822c70defa2e10d0dc9b0333b; Git blob 61eb3ea0a2f3114bd9215613c260e26164293886.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart003

/-!
# Roughness of `v / h` (remark (7.1) and Step 2 of Proposition I.8.3)

If `v = a q + N` with `q` a prime exceeding `|N|` and `(a, N) = 1`, then no prime dividing `a N`
divides `v` (7.1).  Hence for a rough divisor `h` of `v`, `R_z(v / h) = 1` exactly when
`v` is prime to `Π_a = ∏_(p ≤ z, p ∤ a N) p`.
-/

namespace KcShiftP71.TypeI

open Finset

open Classical in
/-- `Π_a = ∏_(p ≤ z, p ∤ a N) p`. -/
noncomputable def Pia (z : ℝ) (N : ℤ) (a : ℕ) : ℕ :=
  ∏ p ∈ (Icc 1 (Nat.floor z)).filter (fun p => p.Prime ∧ ¬ p ∣ a * N.natAbs), p

theorem squarefree_Pia (z : ℝ) (N : ℤ) (a : ℕ) : Squarefree (Pia z N a) := by
  classical
  have h := Nat.squarefree_prod_primeFactors (Pia z N a)
  unfold Pia at h ⊢
  rw [Nat.primeFactors_prod (fun p hp => (Finset.mem_filter.mp hp).2.1)] at h
  exact h

theorem prime_dvd_Pia_iff (z : ℝ) (hz : 0 ≤ z) (N : ℤ) (a p : ℕ) (hp : p.Prime) :
    p ∣ Pia z N a ↔ (p : ℝ) ≤ z ∧ ¬ p ∣ a * N.natAbs := by
  classical
  unfold Pia
  rw [hp.prime.dvd_finsetProd_iff]
  constructor
  · rintro ⟨q, hq, hpq⟩
    rw [Finset.mem_filter, Finset.mem_Icc] at hq
    have : p = q := (Nat.prime_dvd_prime_iff_eq hp hq.2.1).mp hpq
    subst this
    exact ⟨(Nat.le_floor_iff hz).mp hq.1.2, hq.2.2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨p, ?_, dvd_rfl⟩
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hp.one_lt.le, Nat.le_floor h1⟩, hp, h2⟩

/-- (7.1): no prime dividing `a N` divides `a q + N`. -/
theorem not_dvd_of_dvd_aN {a q : ℕ} {N : ℤ} (hN : N ≠ 0) (hcop : Nat.Coprime a N.natAbs)
    (hq : q.Prime) (hqN : N.natAbs < q) {p : ℕ} (hp : p.Prime)
    (hpv : (p : ℤ) ∣ (a : ℤ) * (q : ℤ) + N) (hpaN : p ∣ a * N.natAbs) : False := by
  rcases (Nat.Prime.dvd_mul hp).mp hpaN with hpa | hpN
  · -- `p ∣ a` and `p ∣ v` give `p ∣ N`
    have h1 : (p : ℤ) ∣ N := by
      have : (p : ℤ) ∣ (a : ℤ) * (q : ℤ) := Dvd.dvd.mul_right (Int.natCast_dvd_natCast.mpr hpa) _
      have := (Int.dvd_add_right this).mp hpv
      exact this
    have h2 : p ∣ N.natAbs := Int.natCast_dvd.mp h1
    have hg := Nat.dvd_gcd hpa h2
    rw [Nat.Coprime.gcd_eq_one hcop] at hg
    exact hp.one_lt.ne' (Nat.dvd_one.mp hg)
  · -- `p ∣ N` and `p ∣ v` give `p ∣ a q`
    have h1 : (p : ℤ) ∣ N := Int.natCast_dvd.mpr hpN
    have h2 : (p : ℤ) ∣ (a : ℤ) * (q : ℤ) := (Int.dvd_add_left h1).mp hpv
    have h3 : p ∣ a * q := by exact_mod_cast h2
    rcases (Nat.Prime.dvd_mul hp).mp h3 with hpa | hpq
    · have hg := Nat.dvd_gcd hpa hpN
      rw [Nat.Coprime.gcd_eq_one hcop] at hg
      exact hp.one_lt.ne' (Nat.dvd_one.mp hg)
    · have : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp hpq
      subst this
      have := Nat.le_of_dvd (Int.natAbs_pos.mpr hN) hpN
      omega

/-- `R_z(m) = 1` exactly when no prime `p ≤ z` divides `m` (for `m ≥ 1`). -/
theorem Rz_eq_one_iff (z : ℝ) {m : ℕ} (hm : m ≠ 0) :
    Rz z m = 1 ↔ ∀ p : ℕ, p.Prime → p ∣ m → z < (p : ℝ) := by
  unfold Rz
  constructor
  · intro h p hp hpm
    by_cases hc : m = 1 ∨ z < (m.minFac : ℝ)
    · rcases hc with h1 | h1
      · subst h1
        exact absurd (Nat.le_of_dvd one_pos hpm) (by have := hp.two_le; omega)
      · have : m.minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le hpm
        have : (m.minFac : ℝ) ≤ p := by exact_mod_cast this
        linarith
    · rw [if_neg hc] at h
      norm_num at h
  · intro h
    rw [if_pos]
    by_cases h1 : m = 1
    · exact Or.inl h1
    · exact Or.inr (h _ (Nat.minFac_prime h1) (Nat.minFac_dvd m))

theorem Rz_eq_zero_or_one (z : ℝ) (m : ℕ) : Rz z m = 0 ∨ Rz z m = 1 := by
  unfold Rz
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- Step 2: for a rough divisor `h` of `v = a q + N`, `R_z(v / h) = 1_((v, Π_a) = 1)`. -/
theorem Rz_quot_eq (z : ℝ) (hz : 0 ≤ z) {a q : ℕ} {N : ℤ} (hN : N ≠ 0)
    (hcop : Nat.Coprime a N.natAbs) (hq : q.Prime) (hqN : N.natAbs < q)
    {v h : ℕ} (hv : (v : ℤ) = (a : ℤ) * (q : ℤ) + N) (hv0 : v ≠ 0) (hhv : h ∣ v)
    (hh : Rz z h = 1) :
    Rz z (v / h) = if Nat.Coprime v (Pia z N a) then 1 else 0 := by
  have hh0 : h ≠ 0 := by rintro rfl; simp at hhv; exact hv0 hhv
  have hq0 : v / h ≠ 0 := by
    intro h0
    rw [Nat.div_eq_zero_iff] at h0
    rcases h0 with h0 | h0
    · exact hh0 h0
    · exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hv0) hhv) (by omega)
  have hhr := (Rz_eq_one_iff z hh0).mp hh
  -- the primes `p ≤ z` dividing `v / h` are those dividing `v`
  have key : (∀ p : ℕ, p.Prime → p ∣ v / h → z < (p : ℝ)) ↔ Nat.Coprime v (Pia z N a) := by
    constructor
    · intro H
      apply Nat.coprime_of_dvd
      intro p hp hpv hpP
      rw [prime_dvd_Pia_iff z hz N a p hp] at hpP
      have hph : ¬ p ∣ h := fun hd => by have := hhr p hp hd; linarith [hpP.1]
      have : p ∣ h * (v / h) := by rw [Nat.mul_div_cancel' hhv]; exact hpv
      rcases (Nat.Prime.dvd_mul hp).mp this with h1 | h1
      · exact hph h1
      · have := H p hp h1; linarith [hpP.1]
    · intro H p hp hpd
      by_contra hpz
      push_neg at hpz
      have hpv : p ∣ v := hpd.trans (Nat.div_dvd_of_dvd hhv)
      have hpaN : ¬ p ∣ a * N.natAbs := by
        intro hd
        apply not_dvd_of_dvd_aN hN hcop hq hqN hp _ hd
        rw [← hv]
        exact_mod_cast hpv
      have hpP : p ∣ Pia z N a := (prime_dvd_Pia_iff z hz N a p hp).mpr ⟨hpz, hpaN⟩
      have hg := Nat.dvd_gcd hpv hpP
      rw [Nat.Coprime.gcd_eq_one H] at hg
      exact hp.one_lt.ne' (Nat.dvd_one.mp hg)
  by_cases hc : Nat.Coprime v (Pia z N a)
  · rw [if_pos hc]
    exact (Rz_eq_one_iff z hq0).mpr (key.mpr hc)
  · rw [if_neg hc]
    rcases Rz_eq_zero_or_one z (v / h) with h0 | h1
    · exact h0
    · exact absurd (key.mp ((Rz_eq_one_iff z hq0).mp h1)) hc

end KcShiftP71.TypeI

end SourcePart003

/- Original component Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.TypeI.Struct.
Source SHA256 eb189782b4e448891fad3aa835b9656f8cc6c4b83db1824e93bb41324ce5fcc8; Git blob 1c7f4674c6a6549d54f0079eef0d16c3a3867c3d.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart004

/-! Structure of the set `A` of Main/Defs (copied from TypeII/F/Struct.lean, which was adapted
from KTb, KcTargetThm114SupShortIntervals/Sec10/Bilinear/Struct.lean; here for `markSet71`).
For `lam 1 > 0` and `7 lam i ≤ lam (i+1)` the mark sets are pairwise disjoint, every `a ∈ A`
is the product of its marks, `∑_{a ∈ S} 1/a ≤ V` for `S ⊆ A`, every prime factor of `a` is at
most `exp (2 lam k)`, and `a ≤ exp (2 ∑ lam)`. -/

namespace KcShiftP71.TypeI

open Finset
open Classical

variable {k : ℕ} {lam : ℕ → ℝ}

/-- The mark of `a` in the `i`-th interval. -/
noncomputable def pr71 (k : ℕ) (lam : ℕ → ℝ) (a : ℕ) (i : Fin k) : ℕ :=
  ∑ p ∈ a.primeFactors.filter (fun p => p ∈ markSet71 k lam i), p

/-- `lam 1 > 0` and the growth `7 lam i ≤ lam (i+1)`. -/
def Adm (k : ℕ) (lam : ℕ → ℝ) : Prop :=
  0 < lam 1 ∧ ∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1)

theorem lam_pos (h : Adm k lam) : ∀ i : ℕ, 1 ≤ i → i ≤ k → 0 < lam i := by
  intro i hi hik
  induction i, hi using Nat.le_induction with
  | base => exact h.1
  | succ j hj ih =>
    have h1 := ih (by omega)
    have h2 := h.2 j hj (by omega)
    linarith

theorem lam_mono (h : Adm k lam) : ∀ i j : ℕ, 1 ≤ i → i < j → j ≤ k → 7 * lam i ≤ lam j := by
  intro i j hi hij hjk
  induction j, hij using Nat.le_induction with
  | base => exact h.2 i hi (by omega)
  | succ j hj ih =>
    have h1 := ih (by omega)
    have h2 := h.2 j (by omega) (by omega)
    have h3 := lam_pos h j (by omega) (by omega)
    linarith

theorem lam_le_top (h : Adm k lam) : ∀ i : ℕ, 1 ≤ i → i ≤ k → lam i ≤ lam k := by
  intro i hi hik
  rcases lt_or_eq_of_le hik with hlt | heq
  · have h1 := lam_mono h i k hi hlt le_rfl
    have h2 := lam_pos h i hi hik
    linarith
  · rw [heq]

theorem markSet_disjoint (h : Adm k lam) {i j : Fin k} (hij : i ≠ j) :
    Disjoint (markSet71 k lam i) (markSet71 k lam j) := by
  rw [Finset.disjoint_left]
  intro p hpi hpj
  have key : ∀ i j : Fin k, (i : ℕ) < j → p ∈ markSet71 k lam i →
      p ∈ markSet71 k lam j → False := by
    intro i j hlt hi hj
    simp only [markSet71, Finset.mem_filter] at hi hj
    have hm := lam_mono h ((i : ℕ) + 1) ((j : ℕ) + 1) (by omega) (by omega) (by omega)
    have hp := lam_pos h ((i : ℕ) + 1) (by omega) (by omega)
    have h1 : Real.exp (2 * lam ((i : ℕ) + 1)) < Real.exp (lam ((j : ℕ) + 1)) :=
      Real.exp_lt_exp.mpr (by linarith)
    linarith [hi.2.2.2, hj.2.2.1]
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
  · exact key i j hlt hpi hpj
  · exact key j i hlt hpj hpi

theorem filter_eq_singleton {a : ℕ} (ha : InA71 k lam a) (i : Fin k) :
    a.primeFactors.filter (fun p => p ∈ markSet71 k lam i) = {pr71 k lam a i} := by
  obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (ha.2.2 i)
  rw [hy]
  simp [pr71, hy]

theorem pr_mem_primeFactors {a : ℕ} (ha : InA71 k lam a) (i : Fin k) :
    pr71 k lam a i ∈ a.primeFactors := by
  have h := filter_eq_singleton ha i
  have : pr71 k lam a i ∈ a.primeFactors.filter (fun p => p ∈ markSet71 k lam i) := by
    rw [h]; exact Finset.mem_singleton_self _
  exact (Finset.mem_filter.mp this).1

theorem pr_mem_markSet {a : ℕ} (ha : InA71 k lam a) (i : Fin k) :
    pr71 k lam a i ∈ markSet71 k lam i := by
  have h := filter_eq_singleton ha i
  have : pr71 k lam a i ∈ a.primeFactors.filter (fun p => p ∈ markSet71 k lam i) := by
    rw [h]; exact Finset.mem_singleton_self _
  exact (Finset.mem_filter.mp this).2

theorem pr_injective (h : Adm k lam) {a : ℕ} (ha : InA71 k lam a) :
    Function.Injective (pr71 k lam a) := by
  intro i j hij
  by_contra hne
  have h1 := pr_mem_markSet ha i
  have h2 := pr_mem_markSet ha j
  rw [hij] at h1
  exact Finset.disjoint_left.mp (markSet_disjoint h hne) h1 h2

theorem primeFactors_eq_image (h : Adm k lam) {a : ℕ} (ha : InA71 k lam a) :
    a.primeFactors = Finset.univ.image (pr71 k lam a) := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro p hp
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
    exact pr_mem_primeFactors ha i
  · rw [ha.2.1, Finset.card_image_of_injective _ (pr_injective h ha), Finset.card_univ,
      Fintype.card_fin]

theorem eq_prod_pr (h : Adm k lam) {a : ℕ} (ha : InA71 k lam a) :
    a = ∏ i : Fin k, pr71 k lam a i := by
  have h1 := Nat.prod_primeFactors_of_squarefree ha.1
  rw [primeFactors_eq_image h ha,
    Finset.prod_image (fun i _ j _ hij => pr_injective h ha hij)] at h1
  exact h1.symm

theorem prVec_injOn (h : Adm k lam) :
    Set.InjOn (fun a => fun i : Fin k => pr71 k lam a i) {a | InA71 k lam a} := by
  intro a ha b hb hab
  have hab' : ∀ i, pr71 k lam a i = pr71 k lam b i := fun i => congrFun hab i
  rw [eq_prod_pr h ha, eq_prod_pr h hb]
  exact Finset.prod_congr rfl (fun i _ => hab' i)

theorem sum_prod_le (h : Adm k lam) (S : Finset ℕ) (hS : ∀ a ∈ S, InA71 k lam a)
    (g : Fin k → ℕ → ℝ) (hg : ∀ i p, 0 ≤ g i p) :
    ∑ a ∈ S, ∏ i : Fin k, g i (pr71 k lam a i) ≤
      ∏ i : Fin k, ∑ p ∈ markSet71 k lam i, g i p := by
  rw [Finset.prod_univ_sum]
  have hinj : Set.InjOn (fun a => fun i : Fin k => pr71 k lam a i) (S : Set ℕ) :=
    fun a ha b hb hab => prVec_injOn h (hS a ha) (hS b hb) hab
  rw [← Finset.sum_image (f := fun y : Fin k → ℕ => ∏ i : Fin k, g i (y i)) hinj]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro y hy
    obtain ⟨a, haS, rfl⟩ := Finset.mem_image.mp hy
    rw [Fintype.mem_piFinset]
    intro i
    exact pr_mem_markSet (hS a haS) i
  · intro y _ _
    exact Finset.prod_nonneg (fun i _ => hg i (y i))

/-- `∑_{a ∈ S} 1/a ≤ V`. -/
theorem sum_inv_le_V (h : Adm k lam) (S : Finset ℕ) (hS : ∀ a ∈ S, InA71 k lam a) :
    ∑ a ∈ S, (1 : ℝ) / (a : ℝ) ≤ Vmass71 k lam := by
  have e : ∀ a ∈ S, (1 : ℝ) / (a : ℝ) = ∏ i : Fin k, (1 : ℝ) / (pr71 k lam a i : ℝ) := by
    intro a ha
    conv_lhs => rw [eq_prod_pr h (hS a ha)]
    push_cast
    rw [Finset.prod_div_distrib, Finset.prod_const_one]
  rw [Finset.sum_congr rfl e]
  exact sum_prod_le h S hS (fun _ p => (1 : ℝ) / (p : ℝ)) (fun _ p => by positivity)

/-- Every prime factor of `a ∈ A` is at most `exp (2 lam k)`. -/
theorem primeFactor_le (h : Adm k lam) {a : ℕ} (ha : InA71 k lam a) {p : ℕ}
    (hp : p ∈ a.primeFactors) : (p : ℝ) ≤ Real.exp (2 * lam k) := by
  rw [primeFactors_eq_image h ha] at hp
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
  have hm := pr_mem_markSet ha i
  simp only [markSet71, Finset.mem_filter] at hm
  refine le_trans hm.2.2.2 (Real.exp_le_exp.mpr ?_)
  have := lam_le_top h ((i : ℕ) + 1) (by omega) (by omega)
  linarith

/-- `a ≤ exp (2 ∑_i lam (i+1))`. -/
theorem le_exp_Lam (h : Adm k lam) {a : ℕ} (ha : InA71 k lam a) :
    (a : ℝ) ≤ Real.exp (2 * ∑ i : Fin k, lam ((i : ℕ) + 1)) := by
  conv_lhs => rw [eq_prod_pr h ha]
  push_cast
  rw [Finset.mul_sum, Real.exp_sum]
  apply Finset.prod_le_prod₀ (fun i _ => by positivity)
  intro i _
  have hm := pr_mem_markSet ha i
  simp only [markSet71, Finset.mem_filter] at hm
  exact hm.2.2.2

/-- `a ≤ exp (2 k lam k)`. -/
theorem le_exp_top (h : Adm k lam) {a : ℕ} (ha : InA71 k lam a) :
    (a : ℝ) ≤ Real.exp (2 * (k : ℝ) * lam k) := by
  refine le_trans (le_exp_Lam h ha) (Real.exp_le_exp.mpr ?_)
  have hs : ∑ i : Fin k, lam ((i : ℕ) + 1) ≤ ∑ _i : Fin k, lam k :=
    Finset.sum_le_sum (fun i _ => lam_le_top h ((i : ℕ) + 1) (by omega) (by omega))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  linarith

/-- Coprimality of a rough `m` with `a ∈ A`, when `exp (2 lam k) < minFac m`. -/
theorem coprime_of_rough (h : Adm k lam) {a : ℕ} (ha : InA71 k lam a) {m : ℕ}
    (hm : Real.exp (2 * lam k) < (m.minFac : ℝ)) : Nat.Coprime m a := by
  apply Nat.coprime_of_dvd
  intro p hp hpm hpa
  have hpf : p ∈ a.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpa, ha.1.ne_zero⟩
  have h1 := primeFactor_le h ha hpf
  have h2 : m.minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le hpm
  have h3 : (m.minFac : ℝ) ≤ p := by exact_mod_cast h2
  linarith

end KcShiftP71.TypeI

end SourcePart004

/- Original component Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.Vaughan.
Source SHA256 64b91ffec8e4ed9527867de51b4a031e3f016f41a42aa0be1951a2f05dcdeefe; Git blob e3f94ffb03ae3b2d7dd4f0cfe7df4b117f32e7b0.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart005

/-!
# Vaughan's identity on rough integers (I.8.1) (KSH)

`VaughanRoughStmt`: for `F` supported on `(V, X]`,
`Σ Λ(n) R_z(n) F(n) = T₁(F) - T₂(F) + T₃(F)`.
-/

namespace KcShiftP71

open Finset

/-! ## The rough indicator -/

theorem rz_char (z : ℝ) {v : ℕ} (hv : v ≠ 0) :
    Rz z v = if (∀ p ∈ v.primeFactors, z < (p : ℝ)) then 1 else 0 := by
  unfold Rz
  by_cases h1 : v = 1
  · subst h1; simp
  · have hmp : v.minFac.Prime := Nat.minFac_prime h1
    have hmem : v.minFac ∈ v.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hmp, Nat.minFac_dvd v, hv⟩
    have hiff : z < (v.minFac : ℝ) ↔ ∀ p ∈ v.primeFactors, z < (p : ℝ) := by
      constructor
      · intro h p hp
        have hp' := Nat.mem_primeFactors.mp hp
        have hle : v.minFac ≤ p := Nat.minFac_le_of_dvd hp'.1.two_le hp'.2.1
        exact lt_of_lt_of_le h (by exact_mod_cast hle)
      · intro h
        exact h _ hmem
    by_cases hz : z < (v.minFac : ℝ)
    · rw [if_pos (Or.inr hz), if_pos (hiff.mp hz)]
    · rw [if_neg (by tauto), if_neg (fun h => hz (hiff.mpr h))]

theorem rz_mul (z : ℝ) {d g : ℕ} (hd : d ≠ 0) (hg : g ≠ 0) :
    Rz z (d * g) = Rz z d * Rz z g := by
  rw [rz_char z (Nat.mul_ne_zero hd hg), rz_char z hd, rz_char z hg,
    Nat.primeFactors_mul hd hg]
  by_cases h1 : ∀ p ∈ d.primeFactors, z < (p : ℝ)
  · by_cases h2 : ∀ p ∈ g.primeFactors, z < (p : ℝ)
    · rw [if_pos h1, if_pos h2, if_pos, mul_one]
      intro p hp
      rcases Finset.mem_union.mp hp with h | h
      · exact h1 p h
      · exact h2 p h
    · rw [if_pos h1, if_neg h2, if_neg, mul_zero]
      intro h
      exact h2 (fun p hp => h p (Finset.mem_union_right _ hp))
  · rw [if_neg h1, zero_mul, if_neg]
    intro h
    exact h1 (fun p hp => h p (Finset.mem_union_left _ hp))

theorem rz_nonneg (z : ℝ) (v : ℕ) : 0 ≤ Rz z v := by
  unfold Rz; split_ifs <;> norm_num

theorem rz_mul_self (z : ℝ) (v : ℕ) : Rz z v * Rz z v = Rz z v := by
  unfold Rz; split_ifs <;> norm_num

/-! ## The pointwise identity -/

theorem rz_split (z : ℝ) {n : ℕ} (hn : n ≠ 0) {p : ℕ × ℕ} (hp : p ∈ n.divisorsAntidiagonal) :
    Rz z n = Rz z p.1 * Rz z p.2 := by
  have h := Nat.mem_divisorsAntidiagonal.mp hp
  have h1 : p.1 ≠ 0 := by rintro h0; rw [h0, zero_mul] at h; exact hn h.1.symm
  have h2 : p.2 ≠ 0 := by rintro h0; rw [h0, mul_zero] at h; exact hn h.1.symm
  rw [← h.1, rz_mul z h1 h2]

theorem cV_eq (V : ℝ) (hV : 0 ≤ V) (r : ℕ) :
    cV V r = ∑ q ∈ r.divisorsAntidiagonal,
      (if q.1 ≤ ⌊V⌋₊ then 0 else ArithmeticFunction.vonMangoldt q.1) := by
  unfold cV
  rw [Nat.sum_divisorsAntidiagonal (fun a _ => if a ≤ ⌊V⌋₊ then 0 else ArithmeticFunction.vonMangoldt a),
    Finset.sum_filter]
  refine Finset.sum_congr rfl (fun ℓ _ => ?_)
  by_cases h : ℓ ≤ ⌊V⌋₊
  · rw [if_pos h, if_neg]
    intro hlt
    have := (Nat.floor_lt hV).mpr hlt
    omega
  · rw [if_neg h, if_pos]
    exact (Nat.floor_lt hV).mp (by omega)

/-- Truncation of an arithmetic function to `[1, h]`. -/
def cutAF (h : ℕ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun k => if k ≤ h then f k else 0, by simp⟩

theorem cutAF_apply (h : ℕ) (f : ArithmeticFunction ℝ) (k : ℕ) :
    cutAF h f k = if k ≤ h then f k else 0 := rfl

/-- Vaughan's identity, with the proof of `VaughanCutoffIdentity` (verified on main). -/
theorem vaughan_af (U V : ℕ) :
    (ArithmeticFunction.vonMangoldt : ArithmeticFunction ℝ) =
      cutAF V ArithmeticFunction.vonMangoldt +
        cutAF U (↑ArithmeticFunction.moebius : ArithmeticFunction ℝ) * ArithmeticFunction.log -
        cutAF U (↑ArithmeticFunction.moebius : ArithmeticFunction ℝ) *
          cutAF V ArithmeticFunction.vonMangoldt * (↑ArithmeticFunction.zeta : ArithmeticFunction ℝ) +
        ((↑ArithmeticFunction.moebius : ArithmeticFunction ℝ) -
            cutAF U (↑ArithmeticFunction.moebius : ArithmeticFunction ℝ)) *
          ((ArithmeticFunction.vonMangoldt - cutAF V ArithmeticFunction.vonMangoldt) *
            (↑ArithmeticFunction.zeta : ArithmeticFunction ℝ)) := by
  set L : ArithmeticFunction ℝ := ArithmeticFunction.vonMangoldt
  set m : ArithmeticFunction ℝ := ↑ArithmeticFunction.moebius
  set z : ArithmeticFunction ℝ := ↑ArithmeticFunction.zeta
  set a := cutAF U m
  set b := cutAF V L
  have hinv : m * z = 1 := ArithmeticFunction.coe_moebius_mul_coe_zeta
  have hlog : L * z = ArithmeticFunction.log := ArithmeticFunction.vonMangoldt_mul_zeta
  calc
    L = b + (m * z) * (L - b) := by rw [hinv, one_mul]; abel
    _ = b + a * ArithmeticFunction.log - a * b * z + (m - a) * ((L - b) * z) := by
      rw [← hlog]
      ring

/-- Vaughan's identity (the verified `VaughanCutoffIdentity`) evaluated at `n > V'`. -/
theorem vaughan_at (U' V' n : ℕ) (hn : V' < n) :
    ArithmeticFunction.vonMangoldt n =
      (∑ p ∈ n.divisorsAntidiagonal,
          (if p.1 ≤ U' then (ArithmeticFunction.moebius p.1 : ℝ) else 0) * Real.log p.2) -
      (∑ p ∈ n.divisorsAntidiagonal,
          (∑ q ∈ p.1.divisorsAntidiagonal,
            (if q.1 ≤ U' then (ArithmeticFunction.moebius q.1 : ℝ) else 0) *
              (if q.2 ≤ V' then ArithmeticFunction.vonMangoldt q.2 else 0)) *
            (if p.2 = 0 then 0 else 1)) +
      (∑ p ∈ n.divisorsAntidiagonal,
          ((ArithmeticFunction.moebius p.1 : ℝ) -
              (if p.1 ≤ U' then (ArithmeticFunction.moebius p.1 : ℝ) else 0)) *
            (∑ q ∈ p.2.divisorsAntidiagonal,
              (ArithmeticFunction.vonMangoldt q.1 -
                  (if q.1 ≤ V' then ArithmeticFunction.vonMangoldt q.1 else 0)) *
                (if q.2 = 0 then 0 else 1))) := by
  have h := vaughan_af U' V'
  have h2 := congrArg (fun f : ArithmeticFunction ℝ => f n) h
  simp only [sub_eq_add_neg, ArithmeticFunction.add_apply, ArithmeticFunction.neg_apply,
    ArithmeticFunction.mul_apply, cutAF_apply, ArithmeticFunction.log_apply,
    ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply,
    ArithmeticFunction.intCoe_apply, if_neg (show ¬ n ≤ V' by omega)] at h2
  refine h2.trans ?_
  push_cast
  simp only [sub_eq_add_neg, Finset.sum_neg_distrib, Finset.sum_add_distrib, add_mul, mul_add,
    neg_mul, mul_neg, Finset.mul_sum, Finset.sum_mul]
  ring_nf

/-! ## The sums `T₁, T₂, T₃` as sums over `n` -/

theorem mem_ad_props {n : ℕ} {p : ℕ × ℕ} (hp : p ∈ n.divisorsAntidiagonal) :
    p.1 * p.2 = n ∧ 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 ≤ n ∧ p.2 ≤ n := by
  obtain ⟨h, hn⟩ := Nat.mem_divisorsAntidiagonal.mp hp
  have h1 : 1 ≤ p.1 := by
    rcases Nat.eq_zero_or_pos p.1 with h0 | h0
    · rw [h0, zero_mul] at h; exact absurd h.symm hn
    · exact h0
  have h2 : 1 ≤ p.2 := by
    rcases Nat.eq_zero_or_pos p.2 with h0 | h0
    · rw [h0, mul_zero] at h; exact absurd h.symm hn
    · exact h0
  refine ⟨h, h1, h2, ?_, ?_⟩
  · rw [← h]; exact Nat.le_mul_of_pos_right _ h2
  · rw [← h]; exact Nat.le_mul_of_pos_left _ h1

theorem T1_eq (X : ℕ) (z U : ℝ) (F : ℕ → ℝ) (hF : ∀ n, F n ≠ 0 → 1 ≤ n ∧ n ≤ X) :
    T1 X z U F = ∑ n ∈ Finset.Icc 1 X, F n * ∑ p ∈ n.divisorsAntidiagonal,
      (if p.1 ≤ ⌊U⌋₊ then nuz z p.1 * (Rz z p.2 * Real.log (p.2 : ℝ)) else 0) := by
  unfold T1
  have e : ∀ d ∈ Finset.Icc 1 ⌊U⌋₊, nuz z d * ∑ g ∈ Finset.Icc 1 X, Rz z g * Real.log (g : ℝ) * F (d * g)
      = ∑ g ∈ Finset.Icc 1 X, (nuz z d * (Rz z g * Real.log (g : ℝ))) * F (d * g) := by
    intro d _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun g _ => by ring)
  rw [Finset.sum_congr rfl e, sum_sum_mul_eq_sum_antidiag _ _ X _ F hF]
  refine Finset.sum_congr rfl (fun n hn => ?_)
  have hnX := (Finset.mem_Icc.mp hn).2
  congr 1
  refine Finset.sum_congr rfl (fun p hp => ?_)
  have hp' := mem_ad_props hp
  by_cases h : p.1 ≤ ⌊U⌋₊
  · rw [if_pos ⟨h, by omega⟩, if_pos h]
  · rw [if_neg (fun hh => h hh.1), if_neg h]

theorem T3_eq (X : ℕ) (z U V : ℝ) (F : ℕ → ℝ) (hF : ∀ n, F n ≠ 0 → 1 ≤ n ∧ n ≤ X) :
    T3 X z U V F = ∑ n ∈ Finset.Icc 1 X, F n * ∑ p ∈ n.divisorsAntidiagonal,
      (if U < (p.1 : ℝ) ∧ V < (p.2 : ℝ) then nuz z p.1 * (cV V p.2 * Rz z p.2) else 0) := by
  unfold T3
  rw [Finset.sum_filter]
  have e : ∀ d ∈ Finset.Icc 1 X, (if U < (d : ℝ) then ∑ r ∈ (Finset.Icc 1 X).filter
        (fun r : ℕ => V < (r : ℝ)), nuz z d * cV V r * Rz z r * F (d * r) else 0) =
      ∑ r ∈ Finset.Icc 1 X, (if U < (d : ℝ) ∧ V < (r : ℝ) then nuz z d * (cV V r * Rz z r) else 0) *
        F (d * r) := by
    intro d _
    rw [Finset.sum_filter]
    by_cases hd : U < (d : ℝ)
    · rw [if_pos hd]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      by_cases hr : V < (r : ℝ)
      · rw [if_pos hr, if_pos ⟨hd, hr⟩]; ring
      · rw [if_neg hr, if_neg (fun hh => hr hh.2), zero_mul]
    · rw [if_neg hd]
      symm
      refine Finset.sum_eq_zero (fun r _ => ?_)
      rw [if_neg (fun hh => hd hh.1), zero_mul]
  rw [Finset.sum_congr rfl e, sum_sum_mul_eq_sum_antidiag _ _ X _ F hF]
  refine Finset.sum_congr rfl (fun n hn => ?_)
  have hnX := (Finset.mem_Icc.mp hn).2
  congr 1
  refine Finset.sum_congr rfl (fun p hp => ?_)
  have hp' := mem_ad_props hp
  rw [if_pos ⟨by omega, by omega⟩]

theorem T2_eq (X : ℕ) (z U V : ℝ) (F : ℕ → ℝ) (hF : ∀ n, F n ≠ 0 → 1 ≤ n ∧ n ≤ X) :
    T2 X z U V F = ∑ n ∈ Finset.Icc 1 X, F n * ∑ p ∈ n.divisorsAntidiagonal,
      (∑ q ∈ p.1.divisorsAntidiagonal,
        (if q.1 ≤ ⌊U⌋₊ ∧ q.2 ≤ ⌊V⌋₊ then
          (ArithmeticFunction.moebius q.1 : ℝ) * ArithmeticFunction.vonMangoldt q.2 * Rz z (q.1 * q.2)
          else 0)) * Rz z p.2 := by
  unfold T2
  set G : ℕ → ℝ := fun m => ∑ g ∈ Finset.Icc 1 X, Rz z g * F (m * g) with hGdef
  have hG : ∀ m, G m ≠ 0 → 1 ≤ m ∧ m ≤ X := by
    intro m hm
    obtain ⟨g, hg, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
    have hFg : F (m * g) ≠ 0 := fun h => hne (by rw [h, mul_zero])
    obtain ⟨h1, h2⟩ := hF _ hFg
    have hg1 := (Finset.mem_Icc.mp hg).1
    refine ⟨?_, ?_⟩
    · rcases Nat.eq_zero_or_pos m with h0 | h0
      · rw [h0, zero_mul] at h1; omega
      · exact h0
    · exact le_trans (Nat.le_mul_of_pos_right _ hg1) h2
  have e1 : ∀ d ∈ Finset.Icc 1 ⌊U⌋₊, ∑ ℓ ∈ Finset.Icc 1 ⌊V⌋₊,
      (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt ℓ * Rz z (d * ℓ) *
        ∑ g ∈ Finset.Icc 1 X, Rz z g * F (d * ℓ * g) =
      ∑ ℓ ∈ Finset.Icc 1 ⌊V⌋₊,
        ((ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt ℓ * Rz z (d * ℓ)) *
          G (d * ℓ) := fun d _ => rfl
  rw [Finset.sum_congr rfl e1, sum_sum_mul_eq_sum_antidiag _ _ X _ G hG]
  set c : ℕ → ℝ := fun m => ∑ q ∈ m.divisorsAntidiagonal,
    (if q.1 ≤ ⌊U⌋₊ ∧ q.2 ≤ ⌊V⌋₊ then
      (ArithmeticFunction.moebius q.1 : ℝ) * ArithmeticFunction.vonMangoldt q.2 * Rz z (q.1 * q.2)
      else 0) with hcdef
  have e2 : ∀ m ∈ Finset.Icc 1 X, G m * c m =
      ∑ g ∈ Finset.Icc 1 X, (c m * Rz z g) * F (m * g) := by
    intro m _
    rw [hGdef, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun g _ => by ring)
  rw [Finset.sum_congr rfl e2, sum_sum_mul_eq_sum_antidiag _ _ X _ F hF]
  refine Finset.sum_congr rfl (fun n hn => ?_)
  have hnX := (Finset.mem_Icc.mp hn).2
  congr 1
  refine Finset.sum_congr rfl (fun p hp => ?_)
  have hp' := mem_ad_props hp
  rw [if_pos ⟨by omega, by omega⟩]

theorem cV_zero_of_le (V : ℝ) {r : ℕ} (hr : (r : ℝ) ≤ V) : cV V r = 0 := by
  unfold cV
  refine Finset.sum_eq_zero (fun ℓ hℓ => ?_)
  exfalso
  obtain ⟨hdiv, hlt⟩ := Finset.mem_filter.mp hℓ
  have hr0 : r ≠ 0 := (Nat.mem_divisors.mp hdiv).2
  have hle : ℓ ≤ r := Nat.le_of_dvd (Nat.pos_of_ne_zero hr0) (Nat.mem_divisors.mp hdiv).1
  have : (ℓ : ℝ) ≤ r := by exact_mod_cast hle
  linarith

/-! ## (I.8.1) -/

theorem vaughanRough : VaughanRoughStmt := by
  intro X z U V hU hV F hF
  have hF' : ∀ n, F n ≠ 0 → 1 ≤ n ∧ n ≤ X := fun n h => ⟨(hF n h).2.1, (hF n h).2.2⟩
  have hU0 : (0 : ℝ) ≤ U := by linarith
  have hV0 : (0 : ℝ) ≤ V := by linarith
  rw [T1_eq X z U F hF', T2_eq X z U V F hF', T3_eq X z U V F hF', ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun n hn => ?_)
  by_cases hFn : F n = 0
  · simp [hFn]
  obtain ⟨hVn, hn1, _⟩ := hF n hFn
  have hn0 : n ≠ 0 := by omega
  have hV'n : ⌊V⌋₊ < n := (Nat.floor_lt hV0).mpr hVn
  rw [vaughan_at ⌊U⌋₊ ⌊V⌋₊ n hV'n]
  have h1 : ∑ p ∈ n.divisorsAntidiagonal,
      (if p.1 ≤ ⌊U⌋₊ then nuz z p.1 * (Rz z p.2 * Real.log (p.2 : ℝ)) else 0) =
      Rz z n * ∑ p ∈ n.divisorsAntidiagonal,
        (if p.1 ≤ ⌊U⌋₊ then (ArithmeticFunction.moebius p.1 : ℝ) else 0) * Real.log (p.2 : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun p hp => ?_)
    rw [rz_split z hn0 hp]
    unfold nuz
    split_ifs <;> ring
  have h2 : ∑ p ∈ n.divisorsAntidiagonal,
      (∑ q ∈ p.1.divisorsAntidiagonal,
        (if q.1 ≤ ⌊U⌋₊ ∧ q.2 ≤ ⌊V⌋₊ then
          (ArithmeticFunction.moebius q.1 : ℝ) * ArithmeticFunction.vonMangoldt q.2 * Rz z (q.1 * q.2)
          else 0)) * Rz z p.2 =
      Rz z n * ∑ p ∈ n.divisorsAntidiagonal,
        (∑ q ∈ p.1.divisorsAntidiagonal,
          (if q.1 ≤ ⌊U⌋₊ then (ArithmeticFunction.moebius q.1 : ℝ) else 0) *
            (if q.2 ≤ ⌊V⌋₊ then ArithmeticFunction.vonMangoldt q.2 else 0)) *
          (if p.2 = 0 then 0 else 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun p hp => ?_)
    have hp' := mem_ad_props hp
    rw [if_neg (show ¬ (p.2 = 0) by omega), mul_one, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun q hq => ?_)
    have hq' := mem_ad_props hq
    rw [rz_split z hn0 hp, hq'.1]
    split_ifs <;> first | ring1 | (exfalso; tauto)
  have h3 : ∑ p ∈ n.divisorsAntidiagonal,
      (if U < (p.1 : ℝ) ∧ V < (p.2 : ℝ) then nuz z p.1 * (cV V p.2 * Rz z p.2) else 0) =
      Rz z n * ∑ p ∈ n.divisorsAntidiagonal,
        ((ArithmeticFunction.moebius p.1 : ℝ) -
            (if p.1 ≤ ⌊U⌋₊ then (ArithmeticFunction.moebius p.1 : ℝ) else 0)) *
          (∑ q ∈ p.2.divisorsAntidiagonal,
            (ArithmeticFunction.vonMangoldt q.1 -
                (if q.1 ≤ ⌊V⌋₊ then ArithmeticFunction.vonMangoldt q.1 else 0)) *
              (if q.2 = 0 then 0 else 1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun p hp => ?_)
    have hcv : ∑ q ∈ p.2.divisorsAntidiagonal,
        (ArithmeticFunction.vonMangoldt q.1 -
            (if q.1 ≤ ⌊V⌋₊ then ArithmeticFunction.vonMangoldt q.1 else 0)) *
          (if q.2 = 0 then 0 else 1) = cV V p.2 := by
      rw [cV_eq V hV0]
      refine Finset.sum_congr rfl (fun q hq => ?_)
      have hq' := mem_ad_props hq
      rw [if_neg (show ¬ (q.2 = 0) by omega), mul_one]
      split_ifs <;> ring
    rw [hcv, rz_split z hn0 hp]
    unfold nuz
    have hu : U < (p.1 : ℝ) ↔ ⌊U⌋₊ < p.1 := (Nat.floor_lt hU0).symm
    by_cases hpv : V < (p.2 : ℝ)
    · by_cases hpu : U < (p.1 : ℝ)
      · rw [if_pos ⟨hpu, hpv⟩, if_neg (by have := hu.mp hpu; omega)]
        ring
      · rw [if_neg (fun hh => hpu hh.1), if_pos (by have := mt hu.mpr hpu; omega)]
        ring
    · rw [if_neg (fun hh => hpv hh.2), cV_zero_of_le V (not_lt.mp hpv)]
      ring
  rw [h1, h2, h3]
  ring

end KcShiftP71

end SourcePart005

/- Original component Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.TypeI.Esymm.
Source SHA256 0677226653e494fc6cc4a5da35ae730f457c3e12e8289e043b243b03e310f99c; Git blob 9ab9dfd269fea3ef0f4c8598625ad3fdb98766b5.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart006

/-!
# Elementary symmetric sums (Step 2 of Proposition I.8.3)

The `k`-th elementary symmetric sum of nonnegative numbers is at most `S^k / k!`, where `S` is
their sum.  For a squarefree `g` and a function that is multiplicative on the divisors of `g`, this
bounds the sum over the divisors `e ∣ g` with `ω(e) = k`.
-/

namespace KcShiftP71.TypeI

open Finset

theorem pow_add_mul_le_add_pow {S x : ℝ} (hS : 0 ≤ S) (hx : 0 ≤ x) (n : ℕ) :
    S ^ (n + 1) + ((n : ℝ) + 1) * x * S ^ n ≤ (S + x) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : 0 ≤ S ^ n := pow_nonneg hS n
    have h2 : 0 ≤ (S + x) ^ (n + 1) := pow_nonneg (by linarith) _
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    calc S ^ (n + 1 + 1) + (((n + 1 : ℕ) : ℝ) + 1) * x * S ^ (n + 1)
        ≤ (S + x) * (S ^ (n + 1) + ((n : ℝ) + 1) * x * S ^ n) := by
          push_cast
          rw [pow_succ S (n + 1), pow_succ S n]
          nlinarith [mul_nonneg (mul_nonneg hx hx) h1, mul_nonneg (mul_nonneg hx hS) h1,
            mul_nonneg hn (mul_nonneg (mul_nonneg hx hx) h1)]
      _ ≤ (S + x) * (S + x) ^ (n + 1) :=
          mul_le_mul_of_nonneg_left ih (by linarith)
      _ = (S + x) ^ (n + 1 + 1) := by rw [pow_succ (S + x) (n + 1), mul_comm]

/-- `e_k ≤ S^k / k!`. -/
theorem esymm_le {α : Type*} [DecidableEq α] (P : Finset α) (g : α → ℝ)
    (hg : ∀ p ∈ P, 0 ≤ g p) (k : ℕ) :
    ∑ T ∈ P.powersetCard k, ∏ p ∈ T, g p ≤ (∑ p ∈ P, g p) ^ k / (k.factorial : ℝ) := by
  induction P using Finset.induction_on generalizing k with
  | empty =>
    cases k with
    | zero => simp
    | succ k =>
      rw [Finset.powersetCard_eq_empty.mpr (by simp)]
      simp
  | insert a P ha ih =>
    have hgP : ∀ p ∈ P, 0 ≤ g p := fun p hp => hg p (Finset.mem_insert_of_mem hp)
    have hga : 0 ≤ g a := hg a (Finset.mem_insert_self a P)
    have hS : 0 ≤ ∑ p ∈ P, g p := Finset.sum_nonneg hgP
    cases k with
    | zero => simp
    | succ k =>
      rw [Finset.powersetCard_succ_insert ha, Finset.sum_union]
      · rw [Finset.sum_image]
        · have h2 : ∑ T ∈ P.powersetCard k, ∏ p ∈ insert a T, g p =
              g a * ∑ T ∈ P.powersetCard k, ∏ p ∈ T, g p := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro T hT
            have haT : a ∉ T := fun h => ha ((Finset.mem_powersetCard.mp hT).1 h)
            rw [Finset.prod_insert haT]
          rw [h2, Finset.sum_insert ha]
          have i1 := ih hgP (k + 1)
          have i2 := ih hgP k
          have hk : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
          have hfac : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
            push_cast [Nat.factorial_succ]
            ring
          have key := pow_add_mul_le_add_pow hS hga k
          calc ∑ T ∈ P.powersetCard (k + 1), ∏ p ∈ T, g p +
                g a * ∑ T ∈ P.powersetCard k, ∏ p ∈ T, g p
              ≤ (∑ p ∈ P, g p) ^ (k + 1) / ((k + 1).factorial : ℝ) +
                g a * ((∑ p ∈ P, g p) ^ k / (k.factorial : ℝ)) := by
                exact add_le_add i1 (mul_le_mul_of_nonneg_left i2 hga)
            _ = ((∑ p ∈ P, g p) ^ (k + 1) + ((k : ℝ) + 1) * g a * (∑ p ∈ P, g p) ^ k) /
                ((k + 1).factorial : ℝ) := by
                rw [hfac]
                field_simp
            _ ≤ (g a + ∑ p ∈ P, g p) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
                apply div_le_div_of_nonneg_right _ (by positivity)
                rw [add_comm (g a)]
                exact key
        · intro T hT U hU hTU
          have haT : a ∉ T := fun h => ha ((Finset.mem_powersetCard.mp (Finset.mem_coe.mp hT)).1 h)
          have haU : a ∉ U := fun h => ha ((Finset.mem_powersetCard.mp (Finset.mem_coe.mp hU)).1 h)
          have := congrArg (fun X => Finset.erase X a) hTU
          simpa [Finset.erase_insert haT, Finset.erase_insert haU] using this
      · rw [Finset.disjoint_left]
        intro T hT hT'
        rw [Finset.mem_image] at hT'
        obtain ⟨U, _, rfl⟩ := hT'
        exact ha ((Finset.mem_powersetCard.mp hT).1 (Finset.mem_insert_self a U))

/-- For a squarefree `g` and `F` multiplicative on the divisors of `g`, the sum of `F` over the
divisors with exactly `k` prime factors is at most `(Σ_(p ∣ g) F p)^k / k!`. -/
theorem sum_divisors_omega_le {g : ℕ} (hg : Squarefree g) (F : ℕ → ℝ)
    (hF : ∀ s ⊆ g.primeFactors, F (∏ p ∈ s, p) = ∏ p ∈ s, F p)
    (hF0 : ∀ p ∈ g.primeFactors, 0 ≤ F p) (k : ℕ) :
    ∑ e ∈ g.divisors.filter (fun e => e.primeFactors.card = k), F e ≤
      (∑ p ∈ g.primeFactors, F p) ^ k / (k.factorial : ℝ) := by
  rw [Finset.sum_filter, sum_divisors_eq_sum_powerset hg]
  have h : ∀ s ∈ g.primeFactors.powerset,
      (if (∏ p ∈ s, p).primeFactors.card = k then F (∏ p ∈ s, p) else 0) =
        if s ∈ g.primeFactors.powersetCard k then ∏ p ∈ s, F p else 0 := by
    intro s hs
    have hs' := Finset.mem_powerset.mp hs
    rw [card_primeFactors_prod_of_subset hs', hF s hs']
    simp only [Finset.mem_powersetCard, hs', true_and]
  rw [Finset.sum_congr rfl h, ← Finset.sum_filter]
  have hsub : g.primeFactors.powerset.filter (fun s => s ∈ g.primeFactors.powersetCard k) =
      g.primeFactors.powersetCard k := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
    tauto
  rw [hsub]
  exact esymm_le _ F hF0 k

end KcShiftP71.TypeI

end SourcePart006

/- Original component Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.B.Basic.
Source SHA256 1ec3e7d1f1e435ed53ad7599b2c5eff5cea990050b5f2662b52179ef0af75106; Git blob 942c0651d1ffe7bc056d067af800f32861add8af.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart007

/-! Block H-B (Section 4 of the fixed-shift paper, the major arcs), generic facts:
the functions `w ↦ w^(iτ)` for positive real `w`, the additive character `ee`, the expansion
of a bounded function on the units modulo `Q` into Dirichlet characters, the number of
characters, and the weight `(1 + |τ - σ|/T)^(-4)`. -/

noncomputable section

open Finset MeasureTheory

namespace KcShiftTII.HB

open KcShiftTII

/-! ## Imaginary powers of positive reals -/

lemma cpowI_eq_exp {w : ℝ} (hw : 0 < w) (τ : ℝ) :
    (w : ℂ) ^ (Complex.I * (τ : ℂ)) =
      Complex.exp (Complex.I * ((Real.log w * τ : ℝ) : ℂ)) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hw.ne'), ← Complex.ofReal_log hw.le]
  push_cast
  ring_nf

lemma norm_cpowI {w : ℝ} (hw : 0 < w) (τ : ℝ) : ‖(w : ℂ) ^ (Complex.I * (τ : ℂ))‖ = 1 := by
  rw [cpowI_eq_exp hw, Complex.norm_exp]
  simp

lemma norm_natCpowI {n : ℕ} (hn : 0 < n) (τ : ℝ) :
    ‖(n : ℂ) ^ (Complex.I * (τ : ℂ))‖ = 1 := by
  have := norm_cpowI (w := (n : ℝ)) (by exact_mod_cast hn) τ
  simpa using this

lemma cpowI_mul {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (τ : ℝ) :
    ((u * v : ℝ) : ℂ) ^ (Complex.I * (τ : ℂ)) =
      (u : ℂ) ^ (Complex.I * (τ : ℂ)) * (v : ℂ) ^ (Complex.I * (τ : ℂ)) := by
  rw [cpowI_eq_exp (mul_pos hu hv), cpowI_eq_exp hu, cpowI_eq_exp hv, ← Complex.exp_add,
    Real.log_mul hu.ne' hv.ne']
  congr 1
  push_cast
  ring

lemma star_cpowI {w : ℝ} (hw : 0 < w) (τ : ℝ) :
    star ((w : ℂ) ^ (Complex.I * (τ : ℂ))) = (w : ℂ) ^ (Complex.I * ((-τ : ℝ) : ℂ)) := by
  rw [cpowI_eq_exp hw, cpowI_eq_exp hw, Complex.star_def, ← Complex.exp_conj]
  congr 1
  rw [map_mul, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  ring

lemma continuous_cpowI {w : ℝ} (hw : 0 < w) :
    Continuous fun τ : ℝ => (w : ℂ) ^ (Complex.I * (τ : ℂ)) := by
  have h : (fun τ : ℝ => (w : ℂ) ^ (Complex.I * (τ : ℂ))) =
      fun τ : ℝ => Complex.exp (Complex.I * ((Real.log w * τ : ℝ) : ℂ)) := by
    funext τ
    exact cpowI_eq_exp hw τ
  rw [h]
  fun_prop

/-! ## The additive character -/

lemma ee_add (u v : ℝ) : ee (u + v) = ee u * ee v := by
  unfold ee
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma norm_ee (u : ℝ) : ‖ee u‖ = 1 := by
  unfold ee
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (u : ℂ) = ((2 * Real.pi * u : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma ee_int (n : ℤ) : ee (n : ℝ) = 1 := by
  unfold ee
  rw [show 2 * (Real.pi : ℂ) * Complex.I * ((n : ℝ) : ℂ) = (n : ℂ) * (2 * Real.pi * Complex.I) by
    push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I n

lemma continuous_ee : Continuous ee := by
  unfold ee
  fun_prop

/-! ## Characters -/

lemma card_chars_le (Q : ℕ) [NeZero Q] :
    ((univ : Finset (DirichletCharacter ℂ Q)).card : ℝ) ≤ Q := by
  have h2 : (univ : Finset (DirichletCharacter ℂ Q)).card = Q.totient := by
    rw [card_univ, ← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ Q
  rw [h2]
  exact_mod_cast Nat.totient_le Q

/-- A bounded function on the units modulo `Q` is a combination of characters with
coefficients of modulus at most one. -/
lemma unit_expand (Q : ℕ) [NeZero Q] (f : ZMod Q → ℂ) (hf : ∀ z, ‖f z‖ ≤ 1) :
    ∃ c : DirichletCharacter ℂ Q → ℂ, (∀ χ, ‖c χ‖ ≤ 1) ∧
      ∀ u : ZMod Q, IsUnit u → f u = ∑ χ : DirichletCharacter ℂ Q, c χ * χ u := by
  classical
  have hφ : (0 : ℝ) < Q.totient := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne Q))
  have hφC : (Q.totient : ℂ) ≠ 0 := by exact_mod_cast hφ.ne'
  refine ⟨fun χ => ((Q.totient : ℂ))⁻¹ * ∑ v : (ZMod Q)ˣ, f v * χ ((v : ZMod Q)⁻¹), ?_, ?_⟩
  · intro χ
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    have hs : ‖∑ v : (ZMod Q)ˣ, f v * χ ((v : ZMod Q)⁻¹)‖ ≤ Q.totient := by
      calc _ ≤ ∑ _v : (ZMod Q)ˣ, (1 : ℝ) := by
            refine (norm_sum_le _ _).trans (sum_le_sum fun v _ => ?_)
            rw [norm_mul]
            exact mul_le_one₀ (hf _) (norm_nonneg _) (DirichletCharacter.norm_le_one χ _)
        _ = Q.totient := by
            rw [sum_const, card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul, mul_one]
    calc _ ≤ (Q.totient : ℝ)⁻¹ * Q.totient := by gcongr
      _ = 1 := inv_mul_cancel₀ hφ.ne'
  · intro u hu
    have key : ∀ v : (ZMod Q)ˣ, ∑ χ : DirichletCharacter ℂ Q, χ ((v : ZMod Q)⁻¹) * χ u =
        if (v : ZMod Q) = u then (Q.totient : ℂ) else 0 :=
      fun v => DirichletCharacter.sum_char_inv_mul_char_eq ℂ v.isUnit u
    have h1 : ∑ χ : DirichletCharacter ℂ Q,
        ((Q.totient : ℂ))⁻¹ * (∑ v : (ZMod Q)ˣ, f v * χ ((v : ZMod Q)⁻¹)) * χ u =
        ((Q.totient : ℂ))⁻¹ * ∑ v : (ZMod Q)ˣ, f v *
          ∑ χ : DirichletCharacter ℂ Q, χ ((v : ZMod Q)⁻¹) * χ u := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine sum_congr rfl fun v _ => sum_congr rfl fun χ _ => by ring
    rw [h1]
    simp only [key]
    rw [Finset.sum_eq_single hu.unit]
    · rw [if_pos (by simp)]
      have : f (hu.unit : ZMod Q) = f u := by simp
      rw [this]
      field_simp
    · intro v _ hv
      rw [if_neg]
      · ring
      · intro h
        apply hv
        ext
        simp [h]
    · intro h
      exact absurd (mem_univ _) h

/-! ## The weight -/

/-- `(1 + |τ - σ| / T)^(-4)`. -/
def wt (T σ τ : ℝ) : ℝ := (1 + |τ - σ| / T) ^ (-(4 : ℝ))

lemma wt_nonneg {T : ℝ} (hT : 0 < T) (σ τ : ℝ) : 0 ≤ wt T σ τ := by
  unfold wt
  exact Real.rpow_nonneg (by positivity) _

lemma wt_le_one {T : ℝ} (hT : 0 < T) (σ τ : ℝ) : wt T σ τ ≤ 1 := by
  unfold wt
  exact Real.rpow_le_one_of_one_le_of_nonpos (by have := div_nonneg (abs_nonneg (τ - σ)) hT.le; linarith)
    (by norm_num)

lemma continuous_wt {T : ℝ} (hT : 0 < T) (σ : ℝ) : Continuous (wt T σ) := by
  unfold wt
  refine Continuous.rpow_const (by fun_prop) (fun τ => Or.inl ?_)
  have := div_nonneg (abs_nonneg (τ - σ)) hT.le
  linarith

lemma integrable_wt {T : ℝ} (hT : 0 < T) (σ : ℝ) : Integrable (wt T σ) := by
  have h1 : Integrable (fun y : ℝ => (1 + ‖y‖) ^ (-(4 : ℝ))) :=
    integrable_one_add_norm (by norm_num)
  have h2 : Integrable (fun y : ℝ => (1 + ‖y / T‖) ^ (-(4 : ℝ))) :=
    h1.comp_div hT.ne'
  have h3 := h2.comp_sub_right σ
  refine h3.congr (Filter.Eventually.of_forall fun τ => ?_)
  simp only [wt, Real.norm_eq_abs, abs_div, abs_of_pos hT]

/-- A weight times the square of a bounded continuous function is integrable. -/
lemma integrable_wt_mul {T : ℝ} (hT : 0 < T) (σ : ℝ) (P : ℝ → ℂ) (hP : Continuous P)
    (C : ℝ) (hC : ∀ τ, ‖P τ‖ ≤ C) : Integrable (fun τ => wt T σ τ * ‖P τ‖ ^ 2) := by
  have hb : ∀ τ, ‖‖P τ‖ ^ 2‖ ≤ C ^ 2 := by
    intro τ
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hC τ) 2
  have := (integrable_wt hT σ).mul_bdd (c := C ^ 2)
    (by fun_prop : Continuous fun τ => ‖P τ‖ ^ 2).aestronglyMeasurable
    (Filter.Eventually.of_forall hb)
  simpa using this

end KcShiftTII.HB

end
end SourcePart007

/- Original component Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C1.FiberEquiShift.
Source SHA256 cc248df4f08b185a009caa4ae52e792620a86270eefd7d3a4782714e64866f9c; Git blob 8bb49a5c5821542ece67008722b3f23ed5d2a96b.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart008

/-! H-C1, part 1: FiberEquiShiftStmt (Proposition I.6.1 at the shift).

For a negative determinant the region is the one of ChowlaFiber.primitive_matrix_estimate.
For a positive determinant the involution `((x, c), (y, d)) ↦ ((x, x - c), (y, y - d))`
changes the sign of the determinant, replaces the window `[c₁, c₂]` by `[1 - c₂, 1 - c₁]`
and the line data `(ap, bp)` by `(ap + bp, -bp)`. -/

namespace KcShiftTII.C1

open Finset ChowlaFiber

/-- Membership in the region of ChowlaFiber.primitiveLineRegion, unfolded. -/
theorem mem_prim {D : ℤ} {A B a₁ a₂ b₁ b₂ c₁ c₂ : ℝ} {S : ℕ} {ap bp : ℕ → ℤ} {x c y d : ℤ} :
    ((x, c), (y, d)) ∈ primitiveLineRegion D A B a₁ a₂ b₁ b₂ c₁ c₂ S ap bp ↔
      (A * a₁ ≤ (x : ℝ) ∧ (x : ℝ) ≤ A * a₂ ∧ B * b₁ ≤ (y : ℝ) ∧ (y : ℝ) ≤ B * b₂ ∧ x ≠ 0 ∧
        c₁ * (x : ℝ) ≤ (c : ℝ) ∧ (c : ℝ) ≤ c₂ * (x : ℝ) ∧ x * d - c * y = D) ∧
      (∀ p ∈ S.primeFactors, (p : ℤ) ∣ ap p * x + bp p * c) ∧ IsCoprime x c := by
  classical
  unfold primitiveLineRegion lineRegion
  rw [Finset.mem_filter, Finset.mem_filter, region_iff]
  simp only [lineCondition, determinant]
  tauto

/-- Membership in fiberRegion, unfolded. -/
theorem mem_fiber {D : ℤ} {A B a₁ a₂ b₁ b₂ c₁ c₂ : ℝ} {S : ℕ} {ap bp : ℕ → ℤ} {W : ℤ}
    {x c y d : ℤ} :
    ((x, c), (y, d)) ∈ fiberRegion D A B a₁ a₂ b₁ b₂ c₁ c₂ S ap bp W ↔
      (A * a₁ ≤ (x : ℝ) ∧ (x : ℝ) ≤ A * a₂ ∧ -W ≤ c ∧ c ≤ W ∧
        B * b₁ ≤ (y : ℝ) ∧ (y : ℝ) ≤ B * b₂ ∧ -W ≤ d ∧ d ≤ W) ∧
      x ≠ 0 ∧ c₁ * (x : ℝ) ≤ (c : ℝ) ∧ (c : ℝ) ≤ c₂ * (x : ℝ) ∧ x * d - c * y = D ∧
      IsCoprime x c ∧ ∀ p ∈ S.primeFactors, (p : ℤ) ∣ ap p * x + bp p * c := by
  classical
  unfold fiberRegion
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Int.ceil_le, Int.le_floor]
  tauto

/-- The entries `c, d` of a matrix of the region are bounded by `32 (A+1)(B+1)`. -/
theorem entries_le {D : ℤ} {A B a₁ a₂ b₁ b₂ c₁ c₂ : ℝ} {x c y d : ℤ}
    (hA : 0 < A) (hB : 0 < B) (hDAB : (D.natAbs : ℝ) ≤ A * B)
    (ha₁ : 1 ≤ a₁) (ha₂ : a₂ ≤ 16) (hb₁ : 1 ≤ b₁) (hb₂ : b₂ ≤ 16)
    (hc₁ : 0 ≤ c₁) (hc₂ : c₂ ≤ 1)
    (hx1 : A * a₁ ≤ (x : ℝ)) (hx2 : (x : ℝ) ≤ A * a₂) (hy1 : B * b₁ ≤ (y : ℝ))
    (hy2 : (y : ℝ) ≤ B * b₂) (hcx1 : c₁ * (x : ℝ) ≤ (c : ℝ)) (hcx2 : (c : ℝ) ≤ c₂ * (x : ℝ))
    (hdet : x * d - c * y = D) :
    |(c : ℝ)| ≤ 32 * (A + 1) * (B + 1) ∧ |(d : ℝ)| ≤ 32 * (A + 1) * (B + 1) := by
  have hxA : A ≤ (x : ℝ) := by nlinarith
  have hx0 : (0 : ℝ) < x := lt_of_lt_of_le hA hxA
  have hc0 : (0 : ℝ) ≤ c := le_trans (mul_nonneg hc₁ hx0.le) hcx1
  have hcx : (c : ℝ) ≤ x := le_trans hcx2 (by nlinarith)
  have hy0 : (0 : ℝ) ≤ y := le_trans (by nlinarith) hy1
  have hdetR : (x : ℝ) * d = (D : ℝ) + c * y := by
    have := congrArg (fun z : ℤ => (z : ℝ)) hdet
    push_cast at this
    linarith
  have hDabs : |(D : ℝ)| ≤ A * B := by
    have e : (D.natAbs : ℝ) = |(D : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
    rw [← e]
    exact hDAB
  constructor
  · rw [abs_of_nonneg hc0]
    nlinarith
  · have hxd : |(x : ℝ) * d| ≤ A * B + x * y := by
      rw [hdetR]
      calc |(D : ℝ) + c * y| ≤ |(D : ℝ)| + |(c : ℝ) * y| := abs_add_le _ _
        _ ≤ A * B + x * y := by
          rw [abs_of_nonneg (mul_nonneg hc0 hy0)]
          gcongr
    rw [abs_mul, abs_of_pos hx0] at hxd
    have hAB : A * B ≤ (x : ℝ) * B := by nlinarith
    have hd : (x : ℝ) * |(d : ℝ)| ≤ (x : ℝ) * (B + y) := by nlinarith
    have hd' : |(d : ℝ)| ≤ B + y := le_of_mul_le_mul_left hd hx0
    nlinarith

/-- With a large window the two regions coincide. -/
theorem fiber_eq_prim {D : ℤ} {A B a₁ a₂ b₁ b₂ c₁ c₂ : ℝ} {S : ℕ} {ap bp : ℕ → ℤ} {W : ℤ}
    (hA : 0 < A) (hB : 0 < B) (hDAB : (D.natAbs : ℝ) ≤ A * B)
    (ha₁ : 1 ≤ a₁) (ha₂ : a₂ ≤ 16) (hb₁ : 1 ≤ b₁) (hb₂ : b₂ ≤ 16)
    (hc₁ : 0 ≤ c₁) (hc₂ : c₂ ≤ 1) (hW : 32 * (A + 1) * (B + 1) ≤ (W : ℝ)) :
    fiberRegion D A B a₁ a₂ b₁ b₂ c₁ c₂ S ap bp W =
      primitiveLineRegion D A B a₁ a₂ b₁ b₂ c₁ c₂ S ap bp := by
  ext ⟨⟨x, c⟩, y, d⟩
  rw [mem_fiber, mem_prim]
  constructor
  · rintro ⟨⟨h1, h2, -, -, h3, h4, -, -⟩, h5, h6, h7, h8, h9, h10⟩
    exact ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, h10, h9⟩
  · rintro ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, h10, h9⟩
    obtain ⟨hcb, hdb⟩ := entries_le hA hB hDAB ha₁ ha₂ hb₁ hb₂ hc₁ hc₂ h1 h2 h3 h4 h6 h7 h8
    have hc' := abs_le.mp (le_trans hcb hW)
    have hd' := abs_le.mp (le_trans hdb hW)
    refine ⟨⟨h1, h2, ?_, ?_, h3, h4, ?_, ?_⟩, h5, h6, h7, h8, h9, h10⟩
    · have : ((-W : ℤ) : ℝ) ≤ (c : ℝ) := by push_cast; linarith
      exact_mod_cast this
    · exact_mod_cast hc'.2
    · have : ((-W : ℤ) : ℝ) ≤ (d : ℝ) := by push_cast; linarith
      exact_mod_cast this
    · exact_mod_cast hd'.2

/-- The involution changing the sign of the determinant. -/
def flip (M : (ℤ × ℤ) × (ℤ × ℤ)) : (ℤ × ℤ) × (ℤ × ℤ) :=
  ((M.1.1, M.1.1 - M.1.2), (M.2.1, M.2.1 - M.2.2))

theorem flip_flip (M : (ℤ × ℤ) × (ℤ × ℤ)) : flip (flip M) = M := by
  rcases M with ⟨⟨x, c⟩, y, d⟩
  simp [flip]

theorem isCoprime_sub_iff {x c : ℤ} : IsCoprime x (x - c) ↔ IsCoprime x c := by
  constructor
  · rintro ⟨u, v, h⟩
    exact ⟨u + v, -v, by linear_combination h⟩
  · rintro ⟨u, v, h⟩
    exact ⟨u + v, -v, by linear_combination h⟩

theorem flip_mem {D : ℤ} {A B a₁ a₂ b₁ b₂ c₁ c₂ : ℝ} {S : ℕ} {ap bp : ℕ → ℤ}
    {M : (ℤ × ℤ) × (ℤ × ℤ)}
    (hM : M ∈ primitiveLineRegion D A B a₁ a₂ b₁ b₂ c₁ c₂ S ap bp) :
    flip M ∈ primitiveLineRegion (-D) A B a₁ a₂ b₁ b₂ (1 - c₂) (1 - c₁) S
      (fun p => ap p + bp p) (fun p => -bp p) := by
  rcases M with ⟨⟨x, c⟩, y, d⟩
  rw [mem_prim] at hM
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, h10, h9⟩ := hM
  show ((x, x - c), (y, y - d)) ∈ _
  rw [mem_prim]
  refine ⟨⟨h1, h2, h3, h4, h5, ?_, ?_, ?_⟩, ?_, isCoprime_sub_iff.mpr h9⟩
  · push_cast; linarith
  · push_cast; linarith
  · rw [← h8]; ring
  · intro p hp
    have := h10 p hp
    rwa [show (ap p + bp p) * x + -bp p * (x - c) = ap p * x + bp p * c by ring]

theorem flip_mem' {D : ℤ} {A B a₁ a₂ b₁ b₂ c₁ c₂ : ℝ} {S : ℕ} {ap bp : ℕ → ℤ}
    {M : (ℤ × ℤ) × (ℤ × ℤ)}
    (hM : M ∈ primitiveLineRegion (-D) A B a₁ a₂ b₁ b₂ (1 - c₂) (1 - c₁) S
      (fun p => ap p + bp p) (fun p => -bp p)) :
    flip M ∈ primitiveLineRegion D A B a₁ a₂ b₁ b₂ c₁ c₂ S ap bp := by
  have h := flip_mem hM
  have e1 : (1 : ℝ) - (1 - c₁) = c₁ := by ring
  have e2 : (1 : ℝ) - (1 - c₂) = c₂ := by ring
  rw [e1, e2, neg_neg] at h
  have e3 : (fun p => (ap p + bp p) + -bp p) = ap := by funext p; ring
  have e4 : (fun p => -(-bp p)) = bp := by funext p; ring
  rw [e3, e4] at h
  exact h

theorem card_flip (D : ℤ) (A B a₁ a₂ b₁ b₂ c₁ c₂ : ℝ) (S : ℕ) (ap bp : ℕ → ℤ) :
    (primitiveLineRegion D A B a₁ a₂ b₁ b₂ c₁ c₂ S ap bp).card =
      (primitiveLineRegion (-D) A B a₁ a₂ b₁ b₂ (1 - c₂) (1 - c₁) S
        (fun p => ap p + bp p) (fun p => -bp p)).card := by
  refine Finset.card_bij' (fun M _ => flip M) (fun M _ => flip M)
    (fun M hM => flip_mem hM) (fun M hM => flip_mem' hM)
    (fun M _ => flip_flip M) (fun M _ => flip_flip M)

/-- The estimate for a negative determinant, from ChowlaFiber.primitive_matrix_estimate. -/
theorem neg_case :
    ∃ C : ℝ, 0 < C ∧ ∀ (Dt : ℤ) (S : ℕ) (A B a₁ a₂ b₁ b₂ c₁ c₂ : ℝ) (ap bp : ℕ → ℤ),
      Dt < 0 → 0 < S → 0 < A → 0 < B → (Dt.natAbs : ℝ) ≤ A * B →
      Squarefree S → S.Coprime Dt.natAbs →
      (∀ p ∈ S.primeFactors, ¬ ((p : ℤ) ∣ ap p ∧ (p : ℤ) ∣ bp p)) →
      1 ≤ a₁ → a₁ ≤ a₂ → a₂ ≤ 16 → 1 ≤ b₁ → b₁ ≤ b₂ → b₂ ≤ 16 →
      0 ≤ c₁ → c₁ ≤ c₂ → c₂ ≤ 1 →
      |((primitiveLineRegion Dt A B a₁ a₂ b₁ b₂ c₁ c₂ S ap bp).card : ℝ) -
        A * B * ((6 / Real.pi ^ 2) * (a₂ - a₁) * (b₂ - b₁) * (c₂ - c₁) *
          (∏ p ∈ S.primeFactors, (1 : ℝ) / ((p : ℝ) + 1)))| ≤
        C * (S : ℝ) ^ 4 * A * B * (Dt.natAbs.divisors.card : ℝ) ^ 3 * min A B ^ (-1 / 8 : ℝ) := by
  obtain ⟨C, hC, h⟩ := primitive_matrix_estimate
  refine ⟨C, hC, ?_⟩
  intro Dt S A B a₁ a₂ b₁ b₂ c₁ c₂ ap bp hD hS hA hB hDAB hsq hcop hline
    ha₁ ha ha₂ hb₁ hb hb₂ hc₁ hc hc₂
  have hH : 0 < Dt.natAbs := Int.natAbs_pos.mpr hD.ne
  have hDe : Dt = -((Dt.natAbs : ℕ) : ℤ) := by omega
  have := h Dt.natAbs S A B a₁ a₂ b₁ b₂ c₁ c₂ ap bp hH hS hA hB hDAB hsq hcop hline
    ha₁ ha ha₂ hb₁ hb hb₂ hc₁ hc hc₂
  rw [← hDe] at this
  exact this

theorem fiberEquiShift : FiberEquiShiftStmt := by
  obtain ⟨C, hC, h⟩ := neg_case
  refine ⟨C, hC, ?_⟩
  intro Dt S A B a₁ a₂ b₁ b₂ c₁ c₂ ap bp Wd hD0 hS hA hB hDAB hsq hcop _hSsmall hline
    ha₁ ha ha₂ hb₁ hb hb₂ hc₁ hc hc₂ hW
  rw [fiber_eq_prim hA hB hDAB ha₁ ha₂ hb₁ hb₂ hc₁ hc₂ hW]
  rcases lt_or_gt_of_ne hD0 with hneg | hpos
  · exact h Dt S A B a₁ a₂ b₁ b₂ c₁ c₂ ap bp hneg hS hA hB hDAB hsq hcop hline
      ha₁ ha ha₂ hb₁ hb hb₂ hc₁ hc hc₂
  · rw [card_flip]
    have hline' : ∀ p ∈ S.primeFactors,
        ¬ ((p : ℤ) ∣ (fun p => ap p + bp p) p ∧ (p : ℤ) ∣ (fun p => -bp p) p) := by
      intro p hp ⟨h1, h2⟩
      apply hline p hp
      have h2' : (p : ℤ) ∣ bp p := (dvd_neg).mp h2
      refine ⟨?_, h2'⟩
      have := dvd_sub h1 h2'
      simpa using this
    have hna : (-Dt).natAbs = Dt.natAbs := Int.natAbs_neg Dt
    have key := h (-Dt) S A B a₁ a₂ b₁ b₂ (1 - c₂) (1 - c₁) (fun p => ap p + bp p)
      (fun p => -bp p) (by omega) hS hA hB (by rw [hna]; exact hDAB) hsq (by rw [hna]; exact hcop)
      hline' ha₁ ha ha₂ hb₁ hb hb₂ (by linarith) (by linarith) (by linarith)
    rw [hna] at key
    have e : (1 - c₁) - (1 - c₂) = c₂ - c₁ := by ring
    rw [e] at key
    exact key

end KcShiftTII.C1

end SourcePart008

