import Mathlib
import Conjectures.Goldbach.ExplicitPsiSubTheta
import Conjectures.Goldbach.QuarticSquareSlice
import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.Defs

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

end Lhs

end KcShiftP71
