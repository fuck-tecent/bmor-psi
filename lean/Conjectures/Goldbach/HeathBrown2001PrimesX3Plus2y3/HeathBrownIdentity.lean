import Mathlib

/-!
# Module 5B: Heath-Brown's Combinatorial Identity for the von Mangoldt Function

Formalizes Heath-Brown's (1982 / 2001) combinatorial decomposition of the von Mangoldt
function Lambda(n) into Type I and Type II multilinear sums:

1. Truncated Moebius function truncMoebius z and logarithmic arithmetic function logArith.
2. Fundamental identity (zeta * vonMangoldt = logArith) in ArithmeticFunction R.
3. Exact Heath-Brown identity for every K >= 1, z >= 1, and n <= z^K:
     Lambda(n) = sum_{j=1}^K (-1)^(j-1) * choose(K, j) * (zeta^(j-1) * logArith * M_z^j)(n).
4. Explicit K = 3 specialization (used in Heath-Brown 2001 for x^3 + 2*y^3 with z ~ N):
     Lambda(n) = 3*(logArith * M_z)(n) - 3*(zeta * logArith * M_z^2)(n)
                 + (zeta^2 * logArith * M_z^3)(n)   for all n <= z^3.
5. Explicit Type I divisor-sum expansion for j = 1 and weighted sum identity.
6. Dyadic interval partition of [1, X] and the greedy Type I / Type II combinatorial
   dichotomy for factorizations a_1 * ... * a_m = X.
-/

namespace HeathBrown2001

open Finset ArithmeticFunction

/-! ## Section 1: Truncated Moebius, logArith, and Heath-Brown's Identity -/

/-- The truncated Moebius function M_z(n) = mu(n) for n <= z and 0 for n > z. -/
def truncMoebius (z : ℕ) : ArithmeticFunction ℝ where
  toFun n := if n ≤ z then ((ArithmeticFunction.moebius n : ℤ) : ℝ) else 0
  map_zero' := by simp

/-- The real logarithm viewed as an arithmetic function (0 at 0). -/
noncomputable def logArith : ArithmeticFunction ℝ where
  toFun n := if n = 0 then 0 else Real.log (n : ℝ)
  map_zero' := by simp

/-- The constant-1 zeta arithmetic function with values in R. -/
def zetaR : ArithmeticFunction ℝ where
  toFun n := if n = 0 then 0 else 1
  map_zero' := by simp

@[simp] lemma zetaR_apply {n : ℕ} (hn : n ≠ 0) : zetaR n = 1 := by
  simp [zetaR, hn]

@[simp] lemma logArith_apply {n : ℕ} (hn : n ≠ 0) : logArith n = Real.log (n : ℝ) := by
  simp [logArith, hn]

/-- Fundamental identity: zetaR * vonMangoldt = logArith. -/
theorem zetaR_mul_vonMangoldt : zetaR * ArithmeticFunction.vonMangoldt = logArith := by
  ext n
  by_cases hn : n = 0
  · subst hn; simp
  · rw [ArithmeticFunction.mul_apply, logArith_apply hn,
        Nat.sum_divisorsAntidiagonal' (f := fun a b => zetaR a * ArithmeticFunction.vonMangoldt b)]
    have hsum : ∑ d ∈ n.divisors, zetaR (n / d) * ArithmeticFunction.vonMangoldt d =
        ∑ d ∈ n.divisors, ArithmeticFunction.vonMangoldt d := by
      refine Finset.sum_congr rfl (fun d hd => ?_)
      have hd_ne : d ≠ 0 := ne_of_gt (Nat.pos_of_mem_divisors hd)
      have hdiv_ne : n / d ≠ 0 := by
        have hd_le : d ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.dvd_of_mem_divisors hd)
        exact Nat.div_ne_zero_iff.mpr ⟨hd_ne, hd_le⟩
      rw [zetaR_apply hdiv_ne, one_mul]
    rw [hsum, ArithmeticFunction.vonMangoldt_sum]

/-- For every 1 <= n <= z, (zetaR * truncMoebius z) n = (1 : ArithmeticFunction R) n. -/
lemma zetaR_mul_truncMoebius_eq_one_of_le {z n : ℕ} (hn : n ≤ z) :
    (zetaR * truncMoebius z) n = (1 : ArithmeticFunction ℝ) n := by
  by_cases hn0 : n = 0
  · subst hn0; simp
  · rw [ArithmeticFunction.mul_apply,
        Nat.sum_divisorsAntidiagonal' (f := fun a b => zetaR a * truncMoebius z b)]
    have hsimp : ∑ d ∈ n.divisors, zetaR (n / d) * truncMoebius z d =
        ∑ d ∈ n.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ) := by
      refine Finset.sum_congr rfl (fun d hd => ?_)
      have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
      have hd_le : d ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) (Nat.dvd_of_mem_divisors hd)
      have hdiv_ne : n / d ≠ 0 := Nat.div_ne_zero_iff.mpr ⟨hd_pos.ne', hd_le⟩
      have hd_z : d ≤ z := le_trans hd_le hn
      rw [zetaR_apply hdiv_ne, one_mul]
      simp [truncMoebius, hd_z]
    rw [hsimp]
    have hmob : (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℤ)) =
        if n = 1 then 1 else 0 := by
      have h := ArithmeticFunction.moebius_mul_coe_zeta
      have hn_eq := congrArg (fun f : ArithmeticFunction ℤ => f n) h
      rw [ArithmeticFunction.mul_apply,
          Nat.sum_divisorsAntidiagonal (f := fun a b => ArithmeticFunction.moebius a * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) b)] at hn_eq
      have hlhs : ∑ d ∈ n.divisors, ArithmeticFunction.moebius d * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) (n / d) =
          ∑ d ∈ n.divisors, ArithmeticFunction.moebius d := by
        refine Finset.sum_congr rfl (fun d hd => ?_)
        have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
        have hd_le : d ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) (Nat.dvd_of_mem_divisors hd)
        have hq : n / d ≠ 0 := Nat.div_ne_zero_iff.mpr ⟨hd_pos.ne', hd_le⟩
        simp [hq]
      rw [hlhs] at hn_eq
      simpa [ArithmeticFunction.one_apply] using hn_eq
    have hmobR : (∑ d ∈ n.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ)) =
        if n = 1 then 1 else 0 := by
      rw [← Int.cast_sum, hmob]
      split_ifs <;> simp
    rw [hmobR, ArithmeticFunction.one_apply]

/-- Therefore (zetaR * truncMoebius z - 1) vanishes on all n <= z. -/
lemma zetaR_mul_truncMoebius_sub_one_eq_zero {z n : ℕ} (hn : n ≤ z) :
    (zetaR * truncMoebius z - 1) n = 0 := by
  simp [zetaR_mul_truncMoebius_eq_one_of_le hn]

/-- Key vanishing lemma: if f(n) = 0 for all n <= z, then (f ^ K)(n) = 0 for all n <= z ^ K. -/
lemma arith_pow_eq_zero_of_le_pow {f : ArithmeticFunction ℝ} {z : ℕ}
    (hf : ∀ n, n ≤ z → f n = 0) :
    ∀ K : ℕ, 1 ≤ K → ∀ n : ℕ, n ≤ z ^ K → (f ^ K) n = 0 := by
  intro K hK
  induction K with
  | zero => omega
  | succ k ih =>
    intro n hn
    by_cases hk : k = 0
    · subst hk
      simpa using hf n (by simpa using hn)
    · rw [pow_succ, ArithmeticFunction.mul_apply]
      refine Finset.sum_eq_zero (fun x hx => ?_)
      have hmul : x.1 * x.2 = n := (Nat.mem_divisorsAntidiagonal.mp hx).1
      by_cases h1 : x.1 ≤ z ^ k
      · rw [ih (by omega) x.1 h1, zero_mul]
      · by_cases h2 : x.2 ≤ z
        · rw [hf x.2 h2, mul_zero]
        · push Not at h1 h2
          have hbig : z ^ k * z < x.1 * x.2 := Nat.mul_lt_mul_of_lt_of_lt h1 h2
          rw [← pow_succ, hmul] at hbig
          omega

/-- Exact Heath-Brown combinatorial identity for the von Mangoldt function:
    for all K >= 1, z >= 1, and n <= z^K,
      Lambda(n) = sum_{j=1}^K (-1)^(j-1) * choose(K, j) * (zetaR^(j-1) * logArith * M_z^j)(n). -/
theorem heathBrown_identity {K z n : ℕ} (hK : 1 ≤ K) (hn : n ≤ z ^ K) :
    ArithmeticFunction.vonMangoldt n =
      ∑ j ∈ Finset.Icc 1 K,
        ((-1 : ℝ) ^ (j - 1) * (Nat.choose K j : ℝ)) *
          (zetaR ^ (j - 1) * logArith * truncMoebius z ^ j) n := by
  let F : ArithmeticFunction ℝ := zetaR * truncMoebius z
  have hvanish : ((F - 1) ^ K * ArithmeticFunction.vonMangoldt) n = 0 := by
    rw [ArithmeticFunction.mul_apply]
    refine Finset.sum_eq_zero (fun x hx => ?_)
    have hmul : x.1 * x.2 = n := (Nat.mem_divisorsAntidiagonal.mp hx).1
    have hne : n ≠ 0 := (Nat.mem_divisorsAntidiagonal.mp hx).2
    have hx2_pos : 1 ≤ x.2 := Nat.pos_of_ne_zero (fun h => hne (by rw [← hmul, h, mul_zero]))
    have hx1_le : x.1 ≤ n := by
      calc x.1 = x.1 * 1 := (mul_one x.1).symm
        _ ≤ x.1 * x.2 := Nat.mul_le_mul_left x.1 hx2_pos
        _ = n := hmul
    have hpow0 : ((F - 1) ^ K) x.1 = 0 :=
      arith_pow_eq_zero_of_le_pow (fun m hm => zetaR_mul_truncMoebius_sub_one_eq_zero hm)
        K hK x.1 (le_trans hx1_le hn)
    rw [hpow0, zero_mul]
  let sc : ℝ → ArithmeticFunction ℝ := fun c =>
    { toFun := fun m => if m = 1 then c else 0
      map_zero' := by simp }
  have hsc_mul : ∀ (c : ℝ) (f : ArithmeticFunction ℝ) (m : ℕ), (sc c * f) m = c * f m := by
    intro c f m
    by_cases hm : m = 0
    · subst hm; simp
    · rw [ArithmeticFunction.mul_apply,
          Nat.sum_divisorsAntidiagonal (f := fun a b => sc c a * f b)]
      rw [Finset.sum_eq_single 1]
      · simp [sc]
      · intro d _ hd1; simp [sc, hd1]
      · intro h1; exfalso; exact h1 (Nat.one_mem_divisors.mpr hm)
  have hsc_apply : ∀ (c : ℝ) (m : ℕ), sc c m = if m = 1 then c else 0 := fun _ _ => rfl
  have hsc_mul_sc : ∀ c₁ c₂ : ℝ, sc c₁ * sc c₂ = sc (c₁ * c₂) := by
    intro c₁ c₂; ext m; rw [hsc_mul, hsc_apply, hsc_apply]; split_ifs <;> ring
  have hsc_one : sc 1 = 1 := by
    ext m; rw [hsc_apply, ArithmeticFunction.one_apply]
  have hsc_neg_one : sc (-1) = -1 := by
    ext m
    rw [hsc_apply, neg_apply, ArithmeticFunction.one_apply]
    split_ifs <;> ring
  have hsc_nat : ∀ c : ℕ, (c : ArithmeticFunction ℝ) = sc (c : ℝ) := by
    intro c
    induction c with
    | zero => ext m; rw [hsc_apply]; simp
    | succ k ihk =>
      rw [Nat.cast_succ, ihk]
      ext m
      rw [add_apply, hsc_apply, ArithmeticFunction.one_apply, hsc_apply, Nat.cast_succ]
      split_ifs <;> ring
  have hsc_neg_pow : ∀ m : ℕ, (-1 : ArithmeticFunction ℝ) ^ m = sc ((-1 : ℝ) ^ m) := by
    intro m
    induction m with
    | zero => rw [pow_zero, pow_zero, hsc_one]
    | succ k ihk => rw [pow_succ, pow_succ, ihk, ← hsc_neg_one, hsc_mul_sc]
  -- Expand (F - 1)^K via binomial theorem in the CommRing ArithmeticFunction R.
  have hbinom : (F - 1) ^ K =
      ∑ j ∈ Finset.range (K + 1),
        sc ((Nat.choose K j : ℝ) * (-1 : ℝ) ^ (K - j)) * F ^ j := by
    rw [sub_eq_add_neg, add_pow]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [hsc_neg_pow (K - j), hsc_nat (Nat.choose K j)]
    calc F ^ j * sc ((-1 : ℝ) ^ (K - j)) * sc (Nat.choose K j : ℝ)
        = (sc (Nat.choose K j : ℝ) * sc ((-1 : ℝ) ^ (K - j))) * F ^ j := by ring
      _ = sc ((Nat.choose K j : ℝ) * (-1 : ℝ) ^ (K - j)) * F ^ j := by rw [hsc_mul_sc]
  -- Multiply by vonMangoldt and evaluate at n.
  have hexp : ((F - 1) ^ K * ArithmeticFunction.vonMangoldt) n =
      ∑ j ∈ Finset.range (K + 1),
        ((Nat.choose K j : ℝ) * (-1 : ℝ) ^ (K - j)) *
          (F ^ j * ArithmeticFunction.vonMangoldt) n := by
    rw [hbinom, Finset.sum_mul]
    have heval : ∀ (s : Finset ℕ) (g : ℕ → ArithmeticFunction ℝ),
        (∑ j ∈ s, g j) n = ∑ j ∈ s, g j n := by
      intro s g
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a t hat ih => simp [Finset.sum_insert hat, ih]
    rw [heval]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [mul_assoc, hsc_mul]
  rw [hvanish] at hexp
  -- Split off the j = 0 term: (-1)^K * Lambda(n).
  have hrange : Finset.range (K + 1) = insert 0 (Finset.Icc 1 K) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have h0not : (0 : ℕ) ∉ Finset.Icc 1 K := by simp
  rw [hrange, Finset.sum_insert h0not] at hexp
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, pow_zero] at hexp
  -- For j >= 1, F^j * vonMangoldt = zetaR^(j-1) * logArith * truncMoebius z ^ j.
  have hterm : ∀ j ∈ Finset.Icc 1 K,
      F ^ j * ArithmeticFunction.vonMangoldt =
        zetaR ^ (j - 1) * logArith * truncMoebius z ^ j := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hFj : F ^ j = zetaR ^ j * truncMoebius z ^ j := mul_pow zetaR (truncMoebius z) j
    have hzj : zetaR ^ j = zetaR ^ (j - 1) * zetaR := by
      conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ]
    rw [hFj, hzj]
    calc zetaR ^ (j - 1) * zetaR * truncMoebius z ^ j * ArithmeticFunction.vonMangoldt
        = zetaR ^ (j - 1) * (zetaR * ArithmeticFunction.vonMangoldt) * truncMoebius z ^ j := by
          ring
      _ = zetaR ^ (j - 1) * logArith * truncMoebius z ^ j := by rw [zetaR_mul_vonMangoldt]
  -- Multiply hexp by (-1)^(K-1) to isolate Lambda(n).
  have hsign0 : (-1 : ℝ) ^ (K - 1) * (-1 : ℝ) ^ K = -1 := by
    rw [← pow_add, show (K - 1) + K = 2 * (K - 1) + 1 by omega, pow_succ, pow_mul]
    norm_num
  have hmul_eq : 0 = (-1 : ℝ) ^ (K - 1) *
      ((-1 : ℝ) ^ K * ArithmeticFunction.vonMangoldt n +
        ∑ j ∈ Finset.Icc 1 K,
          ((Nat.choose K j : ℝ) * (-1 : ℝ) ^ (K - j)) *
            (F ^ j * ArithmeticFunction.vonMangoldt) n) := by
    rw [← hexp, mul_zero]
  rw [mul_add, ← mul_assoc, hsign0, neg_one_mul, Finset.mul_sum] at hmul_eq
  have hsum_eq :
      ∑ j ∈ Finset.Icc 1 K,
        (-1 : ℝ) ^ (K - 1) *
          (((Nat.choose K j : ℝ) * (-1 : ℝ) ^ (K - j)) *
            (F ^ j * ArithmeticFunction.vonMangoldt) n) =
      ∑ j ∈ Finset.Icc 1 K,
        ((-1 : ℝ) ^ (j - 1) * (Nat.choose K j : ℝ)) *
          (zetaR ^ (j - 1) * logArith * truncMoebius z ^ j) n := by
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjK : j ≤ K := (Finset.mem_Icc.mp hj).2
    rw [hterm j hj]
    have hsignj : (-1 : ℝ) ^ (K - 1) * (-1 : ℝ) ^ (K - j) = (-1 : ℝ) ^ (j - 1) := by
      rw [← pow_add]
      have heven : (K - 1) + (K - j) = 2 * (K - j) + (j - 1) := by omega
      rw [heven, pow_add, pow_mul]
      norm_num
    calc (-1 : ℝ) ^ (K - 1) *
          ((Nat.choose K j : ℝ) * (-1 : ℝ) ^ (K - j) *
            (zetaR ^ (j - 1) * logArith * truncMoebius z ^ j) n)
        = ((-1 : ℝ) ^ (K - 1) * (-1 : ℝ) ^ (K - j)) * (Nat.choose K j : ℝ) *
            (zetaR ^ (j - 1) * logArith * truncMoebius z ^ j) n := by ring
      _ = ((-1 : ℝ) ^ (j - 1) * (Nat.choose K j : ℝ)) *
            (zetaR ^ (j - 1) * logArith * truncMoebius z ^ j) n := by rw [hsignj]
  linarith [hmul_eq, hsum_eq]

/-- Weighted sum version of Heath-Brown's identity over any finite set S subset [0, z^K]. -/
theorem sum_weight_mul_vonMangoldt_eq {K z : ℕ} (hK : 1 ≤ K)
    (S : Finset ℕ) (hS : ∀ n ∈ S, n ≤ z ^ K) (w : ℕ → ℝ) :
    ∑ n ∈ S, w n * ArithmeticFunction.vonMangoldt n =
      ∑ j ∈ Finset.Icc 1 K,
        ((-1 : ℝ) ^ (j - 1) * (Nat.choose K j : ℝ)) *
          ∑ n ∈ S, w n * (zetaR ^ (j - 1) * logArith * truncMoebius z ^ j) n := by
  have h1 : ∑ n ∈ S, w n * ArithmeticFunction.vonMangoldt n =
      ∑ n ∈ S, ∑ j ∈ Finset.Icc 1 K,
        w n * (((-1 : ℝ) ^ (j - 1) * (Nat.choose K j : ℝ)) *
          (zetaR ^ (j - 1) * logArith * truncMoebius z ^ j) n) := by
    refine Finset.sum_congr rfl (fun n hn => ?_)
    rw [heathBrown_identity hK (hS n hn), Finset.mul_sum]
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun n _ => by ring)

/-! ## Section 2: Explicit K = 3 Heath-Brown Identity and Type I Expansion -/

/-- Explicit K = 3 Heath-Brown identity (used in Heath-Brown 2001 with z ~ N for x^3 + 2*y^3):
    for all n <= z^3,
      Lambda(n) = 3*(logArith * M_z)(n) - 3*(zetaR * logArith * M_z^2)(n)
                  + (zetaR^2 * logArith * M_z^3)(n). -/
theorem heathBrown_identity_three {z n : ℕ} (hn : n ≤ z ^ 3) :
    ArithmeticFunction.vonMangoldt n =
      3 * (logArith * truncMoebius z) n
      - 3 * (zetaR * logArith * truncMoebius z ^ 2) n
      + (zetaR ^ 2 * logArith * truncMoebius z ^ 3) n := by
  have h := heathBrown_identity (K := 3) (z := z) (n := n) (by norm_num) hn
  have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by decide
  rw [hIcc] at h
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton] at h
  rw [show Nat.choose 3 1 = 3 by decide, show Nat.choose 3 2 = 3 by decide,
      show Nat.choose 3 3 = 1 by decide] at h
  simp only [Nat.sub_self, pow_zero, one_mul, Nat.reduceSub, pow_one, Nat.cast_ofNat,
    Nat.cast_one, mul_one] at h
  have hsq : (-1 : ℝ) ^ (2 : ℕ) = 1 := by norm_num
  rw [hsq, one_mul] at h
  linarith

/-- Explicit Type I divisor-sum formula for the j = 1 term (logArith * truncMoebius z)(n). -/
lemma logArith_mul_truncMoebius_apply {z n : ℕ} (hn : n ≠ 0) :
    (logArith * truncMoebius z) n =
      ∑ d ∈ n.divisors.filter (fun d => d ≤ z),
        ((ArithmeticFunction.moebius d : ℤ) : ℝ) * Real.log ((n / d : ℕ) : ℝ) := by
  rw [ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal' (f := fun a b => logArith a * truncMoebius z b)]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun d hd => ?_)
  have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
  have hd_le : d ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.dvd_of_mem_divisors hd)
  have hq_ne : n / d ≠ 0 := Nat.div_ne_zero_iff.mpr ⟨hd_pos.ne', hd_le⟩
  rw [logArith_apply hq_ne]
  dsimp [truncMoebius]
  split_ifs <;> ring

/-! ## Section 3: Dyadic Partition & Combinatorial Type I / Type II Dichotomy -/

/-- Greedy Type I / Type II combinatorial dichotomy for any finite product of factors >= 1:
    given positive reals a_0, ..., a_{m-1} >= 1 with product >= U and thresholds 1 <= U <= V,
    EITHER some single factor exceeds V / U (Type I: complementary product is small),
    OR there exists a leading subset whose product lies in [U, V] (Type II bilinear range). -/
theorem greedy_typeI_typeII_dichotomy {m : ℕ} {a : ℕ → ℝ} {U V : ℝ}
    (hU : 1 ≤ U) (hUV : U ≤ V)
    (ha : ∀ i < m, 1 ≤ a i)
    (hprod : U ≤ ∏ i ∈ Finset.range m, a i) :
    (∃ i < m, V / U < a i) ∨
    (∃ k ≤ m, U ≤ (∏ i ∈ Finset.range k, a i) ∧ (∏ i ∈ Finset.range k, a i) ≤ V) := by
  by_cases hbig : ∃ i < m, V / U < a i
  · exact Or.inl hbig
  · right
    push Not at hbig
    -- Inductively find the first k <= m with prod_{i < k} a_i >= U.
    have hex : ∃ k, k ≤ m ∧ U ≤ ∏ i ∈ Finset.range k, a i := ⟨m, le_rfl, hprod⟩
    classical
    let k := Nat.find hex
    have hk_spec : k ≤ m ∧ U ≤ ∏ i ∈ Finset.range k, a i := Nat.find_spec hex
    refine ⟨k, hk_spec.1, hk_spec.2, ?_⟩
    by_cases hk0 : k = 0
    · rw [hk0, Finset.range_zero, Finset.prod_empty]
      linarith
    · have hkm1_lt : k - 1 < k := by omega
      have hkm1_le : k - 1 ≤ m := by omega
      have hnot : ¬ (k - 1 ≤ m ∧ U ≤ ∏ i ∈ Finset.range (k - 1), a i) :=
        Nat.find_min hex hkm1_lt
      have hprev_lt : (∏ i ∈ Finset.range (k - 1), a i) < U := by
        by_contra hge
        push Not at hge
        exact hnot ⟨hkm1_le, hge⟩
      have hsplit : (∏ i ∈ Finset.range k, a i) =
          (∏ i ∈ Finset.range (k - 1), a i) * a (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, Finset.prod_range_succ]
      have ha_le : a (k - 1) ≤ V / U := hbig (k - 1) (by omega)
      have ha_nn : 0 ≤ a (k - 1) := by linarith [ha (k - 1) (by omega)]
      have hprev_nn : 0 ≤ ∏ i ∈ Finset.range (k - 1), a i :=
        Finset.prod_nonneg (fun i hi => by linarith [ha i (by rw [Finset.mem_range] at hi; omega)])
      have hU_pos : 0 < U := by linarith
      calc (∏ i ∈ Finset.range k, a i)
          = (∏ i ∈ Finset.range (k - 1), a i) * a (k - 1) := hsplit
        _ ≤ U * (V / U) := mul_le_mul hprev_lt.le ha_le ha_nn hU_pos.le
        _ = V := mul_div_cancel₀ V hU_pos.ne'

/-- Dyadic interval partition of [1, X]: every integer n in [1, X] lies in a unique
    dyadic block [2^k, min(2^(k+1) - 1, X)] for k in [0, Nat.log 2 X]. -/
def dyadicBlock (X k : ℕ) : Finset ℕ :=
  Finset.Icc (2 ^ k) (min (2 ^ (k + 1) - 1) X)

lemma dyadicBlock_pairwiseDisjoint (X : ℕ) :
    Set.PairwiseDisjoint (Finset.Icc 0 (Nat.log 2 X) : Set ℕ) (dyadicBlock X) := by
  intro k₁ _ k₂ _ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro n hn₁ hn₂
  simp only [dyadicBlock, Finset.mem_Icc] at hn₁ hn₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hpow : 2 ^ (k₁ + 1) ≤ 2 ^ k₂ := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hpos : 1 ≤ 2 ^ (k₁ + 1) := Nat.one_le_pow _ 2 (by norm_num)
    have h1 : n ≤ 2 ^ (k₁ + 1) - 1 := le_trans hn₁.2 (min_le_left _ _)
    have h2 : 2 ^ (k₁ + 1) ≤ n := le_trans hpow hn₂.1
    omega
  · have hpow : 2 ^ (k₂ + 1) ≤ 2 ^ k₁ := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hpos : 1 ≤ 2 ^ (k₂ + 1) := Nat.one_le_pow _ 2 (by norm_num)
    have h1 : n ≤ 2 ^ (k₂ + 1) - 1 := le_trans hn₂.2 (min_le_left _ _)
    have h2 : 2 ^ (k₂ + 1) ≤ n := le_trans hpow hn₁.1
    omega

theorem Icc_eq_biUnion_dyadicBlock (X : ℕ) :
    Finset.Icc 1 X = (Finset.Icc 0 (Nat.log 2 X)).biUnion (dyadicBlock X) := by
  ext n
  simp only [Finset.mem_biUnion, Finset.mem_Icc, dyadicBlock]
  constructor
  · rintro ⟨hn1, hnX⟩
    refine ⟨Nat.log 2 n, ⟨Nat.zero_le _, Nat.log_mono_right hnX⟩, ?_, ?_⟩
    · exact Nat.pow_log_le_self 2 (by omega)
    · refine le_min ?_ hnX
      have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
      omega
  · rintro ⟨k, _, hlow, hhigh⟩
    have hpow_pos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
    exact ⟨le_trans hpow_pos hlow, le_trans hhigh (min_le_right _ _)⟩

/-- Dyadic summation identity: sum over [1, X] equals sum over at most log_2(X) + 1 dyadic blocks. -/
theorem sum_Icc_eq_sum_dyadicBlock (X : ℕ) (f : ℕ → ℝ) :
    ∑ n ∈ Finset.Icc 1 X, f n =
      ∑ k ∈ Finset.Icc 0 (Nat.log 2 X), ∑ n ∈ dyadicBlock X k, f n := by
  rw [Icc_eq_biUnion_dyadicBlock X, Finset.sum_biUnion (dyadicBlock_pairwiseDisjoint X)]

end HeathBrown2001
