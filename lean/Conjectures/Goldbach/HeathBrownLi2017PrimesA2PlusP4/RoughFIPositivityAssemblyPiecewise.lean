import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.BoxPiecewiseRough
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.PrimeAPBounds
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.FundamentalLemmaSieve
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFIPositivityMertens

/-!
# Piecewise-to-Global Reduction for `boxRoughSeqPiecewise`

This module eliminates the piecewise partition parameter `H = floor(X^(delta/100))` and `delta`
from the sifted lower bound for `boxRoughSeqPiecewise X z0 H`:
1. `liMain_sub_bounds`: exact telescoping `liMain R - liMain L = sum_{n=L+1}^R 1/log n`, giving
   `(R - L) / log R <= liMain R - liMain L <= (R - L) / log L`.
2. `roughInterval_card_brun_bounds`: Brun pure sieve upper and lower bounds for the number of
   `z0`-rough integers in any interval `(A, B]`, with elementary tail `(1/2)^(2k)`.
3. `piecewiseWeight_ge_global_ratio`: for all sufficiently large `X` (depending on `delta`),
   every subinterval `j < H` satisfies
   `piecewiseWeight X z0 H j >= (999/1000) * (|boxPrimes X| / |boxRoughs X z0|)`.
4. `boxRoughSeqPiecewise_sift_lower_of_roughCount`: reduces
   `(88/100) * sieveProd (sqrt X + 1) * boxMainTerm X <= S(boxRoughSeqPiecewise, sqrt X + 1)`
   to the parameter-free lower bound on `S(boxRoughCount X z0, sqrt X + 1)`.
-/

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

open scoped BigOperators

section LiMainTelescoping

/-- One-step increment of the discrete logarithmic integral: `liMain (N + 1) - liMain N = 1 / log (N + 1)`. -/
lemma liMain_succ_sub {N : ℕ} (hN : 2 ≤ N) :
    liMain (N + 1) - liMain N = 1 / Real.log ((N + 1 : ℕ) : ℝ) := by
  unfold liMain
  rw [ite_eq_right (by omega : ¬ N + 1 < 2), ite_eq_right (by omega : ¬ N < 2)]
  have hsub : N + 1 - 1 = N := Nat.add_sub_cancel N 1
  rw [hsub]
  have hIcc : Finset.Icc 2 N = insert N (Finset.Icc 2 (N - 1)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnotmem : N ∉ Finset.Icc 2 (N - 1) := by simp only [Finset.mem_Icc]; omega
  rw [hIcc, Finset.sum_insert hnotmem]
  push_cast
  ring

/-- Exact telescoping identity: `liMain R - liMain L = sum_{n in (L, R]} 1 / log n` for `2 <= L <= R`. -/
lemma liMain_sub_eq_sum {L R : ℕ} (hL : 2 ≤ L) (hLR : L ≤ R) :
    liMain R - liMain L = ∑ n ∈ Finset.Icc (L + 1) R, 1 / Real.log (n : ℝ) := by
  induction R, hLR using Nat.le_induction with
  | base =>
    have hempty : Finset.Icc (L + 1) L = ∅ := by
      ext k; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [hempty, Finset.sum_empty, sub_self]
  | succ m hm ih =>
    have hIcc : Finset.Icc (L + 1) (m + 1) = insert (m + 1) (Finset.Icc (L + 1) m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : m + 1 ∉ Finset.Icc (L + 1) m := by simp only [Finset.mem_Icc]; omega
    rw [hIcc, Finset.sum_insert hnotmem, ← ih]
    have hstep := liMain_succ_sub (by omega : 2 ≤ m)
    linarith

/-- Two-sided bounds on `liMain R - liMain L` in terms of `(R - L) / log R` and `(R - L) / log L`. -/
lemma liMain_sub_bounds {L R : ℕ} (hL : 2 ≤ L) (hLR : L ≤ R) :
    ((R - L : ℕ) : ℝ) / Real.log (R : ℝ) ≤ liMain R - liMain L ∧
    liMain R - liMain L ≤ ((R - L : ℕ) : ℝ) / Real.log (L : ℝ) := by
  rw [liMain_sub_eq_sum hL hLR]
  have hcard : (Finset.Icc (L + 1) R).card = R - L := by rw [Nat.card_Icc]; omega
  have hlogL_pos : 0 < Real.log (L : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < L))
  constructor
  · calc ((R - L : ℕ) : ℝ) / Real.log (R : ℝ)
        = ∑ _n ∈ Finset.Icc (L + 1) R, (1 / Real.log (R : ℝ)) := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_one_div]
      _ ≤ ∑ n ∈ Finset.Icc (L + 1) R, (1 / Real.log (n : ℝ)) := by
            apply Finset.sum_le_sum
            intro n hn
            simp only [Finset.mem_Icc] at hn
            have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
            have hlog_n : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
            exact one_div_le_one_div_of_le hlog_n (Real.log_le_log hn_pos (by exact_mod_cast hn.2))
  · calc ∑ n ∈ Finset.Icc (L + 1) R, (1 / Real.log (n : ℝ))
        ≤ ∑ _n ∈ Finset.Icc (L + 1) R, (1 / Real.log (L : ℝ)) := by
            apply Finset.sum_le_sum
            intro n hn
            simp only [Finset.mem_Icc] at hn
            have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
            exact one_div_le_one_div_of_le hlogL_pos
              (Real.log_le_log hL_pos (by exact_mod_cast (by omega : L ≤ n)))
      _ = ((R - L : ℕ) : ℝ) / Real.log (L : ℝ) := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_one_div]

/-- Express the number of primes in `(L, R]` as `primeCountAP 1 1 R - primeCountAP 1 1 L`. -/
lemma card_primes_Icc_eq_primeCountAP_sub {L R : ℕ} (hLR : L ≤ R) :
    (((Finset.Icc (L + 1) R).filter Nat.Prime).card : ℝ) =
      (primeCountAP 1 1 (R : ℝ) : ℝ) - (primeCountAP 1 1 (L : ℝ) : ℝ) := by
  have h1 : ∀ N : ℕ, primeCountAP 1 1 (N : ℝ) = ((Finset.Icc 1 N).filter Nat.Prime).card := by
    intro N
    unfold primeCountAP
    rw [Nat.floor_natCast]
    congr 1; ext p; simp only [Finset.mem_filter, Nat.mod_one, and_true]
  rw [h1 R, h1 L]
  have hsplit : (Finset.Icc 1 R).filter Nat.Prime =
      (Finset.Icc 1 L).filter Nat.Prime ∪ (Finset.Icc (L + 1) R).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1p, h2p⟩, hp⟩
      by_cases hpL : p ≤ L
      · exact Or.inl ⟨⟨h1p, hpL⟩, hp⟩
      · exact Or.inr ⟨⟨by omega, h2p⟩, hp⟩
    · rintro (⟨⟨h1p, h2p⟩, hp⟩ | ⟨⟨h1p, h2p⟩, hp⟩)
      · exact ⟨⟨h1p, by omega⟩, hp⟩
      · exact ⟨⟨by omega, h2p⟩, hp⟩
  have hdisj : Disjoint ((Finset.Icc 1 L).filter Nat.Prime) ((Finset.Icc (L + 1) R).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp1 hp2
    omega
  have hcard : ((Finset.Icc 1 R).filter Nat.Prime).card =
      ((Finset.Icc 1 L).filter Nat.Prime).card + ((Finset.Icc (L + 1) R).filter Nat.Prime).card := by
    rw [hsplit, Finset.card_union_of_disjoint hdisj]
  have hcast : (((Finset.Icc 1 R).filter Nat.Prime).card : ℝ) =
      (((Finset.Icc 1 L).filter Nat.Prime).card : ℝ) +
        (((Finset.Icc (L + 1) R).filter Nat.Prime).card : ℝ) := by exact_mod_cast hcard
  linarith

end LiMainTelescoping

section BrunRoughInterval

/-- Set of all primes strictly less than `z`. -/
def allPrimesLt (z : ℕ) : Finset ℕ :=
  (Finset.range z).filter Nat.Prime

/-- Euler product `prod_{p < z} (1 - 1/p)` over all primes `< z`. -/
noncomputable def allPrimesProd (z : ℕ) : ℝ :=
  ∏ p ∈ allPrimesLt z, (1 - 1 / (p : ℝ))

lemma allPrimesProd_pos (z : ℕ) : 0 < allPrimesProd z := by
  unfold allPrimesProd
  apply Finset.prod_pos
  intro p hp
  unfold allPrimesLt at hp
  simp only [Finset.mem_filter] at hp
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.2.two_le
  have hlt : 1 / (p : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
  linarith

private lemma prod_real_le_one {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ x ∈ s, 0 ≤ f x) (h1 : ∀ x ∈ s, f x ≤ 1) :
    ∏ x ∈ s, f x ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := h0 a (Finset.mem_insert_self a t)
    have ha1 : f a ≤ 1 := h1 a (Finset.mem_insert_self a t)
    have ht0 : 0 ≤ ∏ x ∈ t, f x := Finset.prod_nonneg (fun x hx => h0 x (Finset.mem_insert_of_mem hx))
    have ht1 : ∏ x ∈ t, f x ≤ 1 :=
      ih (fun x hx => h0 x (Finset.mem_insert_of_mem hx)) (fun x hx => h1 x (Finset.mem_insert_of_mem hx))
    nlinarith

private lemma prod_one_sub_inv_Icc (z : ℕ) (hz : 2 ≤ z) :
    ∏ n ∈ Finset.Icc 2 z, (1 - 1 / (n : ℝ)) = 1 / (z : ℝ) := by
  induction z, hz using Nat.le_induction with
  | base => simp; norm_num
  | succ m hm ih =>
    have hIcc : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : m + 1 ∉ Finset.Icc 2 m := by simp only [Finset.mem_Icc]; omega
    rw [hIcc, Finset.prod_insert hnotmem, ih]
    have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    have hm1_ne : (m : ℝ) + 1 ≠ 0 := by
      have : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      exact ne_of_gt this
    push_cast
    field_simp
    ring

/-- Elementary telescoping lower bound: `allPrimesProd z >= 1 / z` for `z >= 2`. -/
lemma allPrimesProd_ge_inv {z : ℕ} (hz : 2 ≤ z) :
    1 / (z : ℝ) ≤ allPrimesProd z := by
  have hsub : allPrimesLt z ⊆ Finset.Icc 2 z := by
    intro p hp
    unfold allPrimesLt at hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp
    exact Finset.mem_Icc.mpr ⟨hp.2.two_le, by omega⟩
  have hle_prod : ∏ n ∈ Finset.Icc 2 z, (1 - 1 / (n : ℝ)) ≤ allPrimesProd z := by
    unfold allPrimesProd
    rw [← Finset.prod_sdiff hsub]
    have hprod_le1 : ∏ n ∈ (Finset.Icc 2 z) \ allPrimesLt z, (1 - 1 / (n : ℝ)) ≤ 1 := by
      apply prod_real_le_one
      · intro n hn
        have hnI := (Finset.mem_sdiff.mp hn).1
        simp only [Finset.mem_Icc] at hnI
        have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnI.1
        have h1 : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
        linarith
      · intro n hn
        have hnI := (Finset.mem_sdiff.mp hn).1
        simp only [Finset.mem_Icc] at hnI
        have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnI.1
        have : 0 ≤ 1 / (n : ℝ) := by positivity
        linarith
    have hnn : 0 ≤ ∏ p ∈ allPrimesLt z, (1 - 1 / (p : ℝ)) := (allPrimesProd_pos z).le
    calc (∏ n ∈ (Finset.Icc 2 z) \ allPrimesLt z, (1 - 1 / (n : ℝ))) *
            (∏ p ∈ allPrimesLt z, (1 - 1 / (p : ℝ)))
        ≤ 1 * (∏ p ∈ allPrimesLt z, (1 - 1 / (p : ℝ))) :=
          mul_le_mul_of_nonneg_right hprod_le1 hnn
      _ = ∏ p ∈ allPrimesLt z, (1 - 1 / (p : ℝ)) := one_mul _
  rw [prod_one_sub_inv_Icc z hz] at hle_prod
  exact hle_prod

/-- Product expansion of `allPrimesProd z` over subsets of `allPrimesLt z`. -/
lemma allPrimesProd_eq_sum_powerset (z : ℕ) :
    allPrimesProd z = ∑ T ∈ (allPrimesLt z).powerset, (-1 : ℝ) ^ T.card / ((∏ p ∈ T, p : ℕ) : ℝ) := by
  unfold allPrimesProd
  have hrew : ∏ p ∈ allPrimesLt z, (1 - 1 / (p : ℝ)) =
      ∏ p ∈ allPrimesLt z, (1 + (-(1 / (p : ℝ)))) := by
    apply Finset.prod_congr rfl; intro p _; ring
  rw [hrew, Finset.prod_one_add]
  apply Finset.sum_congr rfl
  intro T _
  have hprod : ∏ p ∈ T, -(1 / (p : ℝ)) = (-1 : ℝ) ^ T.card * ∏ p ∈ T, (1 / (p : ℝ)) := by
    have : ∀ p ∈ T, -(1 / (p : ℝ)) = (-1 : ℝ) * (1 / (p : ℝ)) := fun p _ => by ring
    rw [Finset.prod_congr rfl this, Finset.prod_mul_distrib, Finset.prod_const]
  rw [hprod, Finset.prod_div_distrib, Finset.prod_const_one, Nat.cast_prod, mul_one_div]

/-- Divisibility by a product of distinct primes is equivalent to divisibility by each prime. -/
private lemma prod_primes_dvd_iff {P T : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p)
    (hT : T ⊆ P) {b : ℕ} :
    (∏ p ∈ T, p) ∣ b ↔ ∀ p ∈ T, p ∣ b := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hsub : s ⊆ P := Finset.Subset.trans (Finset.subset_insert a s) hT
    have haP : a ∈ P := hT (Finset.mem_insert_self a s)
    have hap : Nat.Prime a := hP a haP
    rw [Finset.prod_insert ha]
    have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
      apply Nat.Coprime.prod_right
      intro q hq
      have hqp : Nat.Prime q := hP q (hsub hq)
      have hne : a ≠ q := fun heq => ha (heq ▸ hq)
      exact (Nat.coprime_primes hap hqp).mpr hne
    constructor
    · intro hdvd p hp
      rcases Finset.mem_insert.mp hp with rfl | hps
      · exact dvd_of_mul_right_dvd hdvd
      · exact (ih hsub).mp (dvd_of_mul_left_dvd hdvd) p hps
    · intro h
      exact hcop.mul_dvd_of_dvd_of_dvd (h a (Finset.mem_insert_self a s))
        ((ih hsub).mpr fun p hp => h p (Finset.mem_insert_of_mem hp))

private lemma nat_choose_le_pow (n m : ℕ) : Nat.choose n m ≤ n ^ m := by
  rw [Nat.choose_eq_descFactorial_div_factorial]
  exact (Nat.div_le_self _ _).trans (Nat.descFactorial_le_pow n m)

/-- Elementary factorial tail: `A^m / m! <= (1/2)^m` whenever `0 <= A` and `6 * A <= m`. -/
private lemma pow_div_factorial_le_half_pow {A : ℝ} {m : ℕ} (hA : 0 ≤ A) (hm : 6 * A ≤ (m : ℝ)) :
    A ^ m / (m.factorial : ℝ) ≤ ((1 : ℝ) / 2) ^ m := by
  by_cases hm0 : m = 0
  · subst hm0; simp
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hm0)
  have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hexp : (m : ℝ) ^ m / (m.factorial : ℝ) ≤ Real.exp (m : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg hm_pos.le (m + 1)
    have hle : (m : ℝ) ^ m / (m.factorial : ℝ) ≤
        ∑ i ∈ Finset.range (m + 1), (m : ℝ) ^ i / (i.factorial : ℝ) :=
      Finset.single_le_sum (f := fun i => (m : ℝ) ^ i / (i.factorial : ℝ))
        (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self m))
    exact hle.trans hsum
  have hexp_le : Real.exp (m : ℝ) ≤ (3 : ℝ) ^ m := by
    have he1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    calc Real.exp (m : ℝ) = Real.exp ((m : ℝ) * 1) := by ring_nf
      _ = (Real.exp 1) ^ m := by rw [Real.exp_nat_mul]
      _ ≤ (3 : ℝ) ^ m := pow_le_pow_left₀ (Real.exp_pos 1).le he1 m
  have hA_le : A ≤ (m : ℝ) / 6 := by linarith
  calc A ^ m / (m.factorial : ℝ)
      ≤ ((m : ℝ) / 6) ^ m / (m.factorial : ℝ) :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ hA hA_le m) hfac_pos.le
    _ = ((1 : ℝ) / 6) ^ m * ((m : ℝ) ^ m / (m.factorial : ℝ)) := by
        rw [div_pow, mul_div_assoc', one_div, inv_pow, ← div_eq_inv_mul]
    _ ≤ ((1 : ℝ) / 6) ^ m * (3 : ℝ) ^ m :=
        mul_le_mul_of_nonneg_left (hexp.trans hexp_le) (by positivity)
    _ = ((1 : ℝ) / 2) ^ m := by rw [← mul_pow]; norm_num

/-- Geometric tail sum: `sum_{m in [r+1, N]} (1/2)^m <= (1/2)^r`. -/
private lemma sum_half_pow_Icc_le (r N : ℕ) :
    ∑ m ∈ Finset.Icc (r + 1) N, ((1 : ℝ) / 2) ^ m ≤ ((1 : ℝ) / 2) ^ r := by
  by_cases h : N < r + 1
  · have hempty : Finset.Icc (r + 1) N = ∅ := by
      ext m; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [hempty, Finset.sum_empty]; positivity
  push Not at h
  have hshift : ∑ m ∈ Finset.Icc (r + 1) N, ((1 : ℝ) / 2) ^ m =
      ((1 : ℝ) / 2) ^ (r + 1) * ∑ j ∈ Finset.range (N - r), ((1 : ℝ) / 2) ^ j := by
    rw [Finset.mul_sum]
    apply Finset.sum_bij (fun m _ => m - (r + 1))
    · intro m hm; simp only [Finset.mem_Icc] at hm; exact Finset.mem_range.mpr (by omega)
    · intro m₁ hm₁ m₂ hm₂ heq
      simp only [Finset.mem_Icc] at hm₁ hm₂; omega
    · intro j hj
      simp only [Finset.mem_range] at hj
      refine ⟨j + (r + 1), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro m hm
      simp only [Finset.mem_Icc] at hm
      rw [← pow_add]
      congr 1; omega
  rw [hshift, geom_sum_eq (by norm_num : (1 : ℝ) / 2 ≠ 1)]
  have h1 : 0 ≤ ((1 : ℝ) / 2) ^ (N - r) := by positivity
  have hgeom : ((((1 : ℝ) / 2) ^ (N - r) - 1) / ((1 : ℝ) / 2 - 1)) ≤ 2 := by
    have : (((1 : ℝ) / 2) ^ (N - r) - 1) / ((1 : ℝ) / 2 - 1) = 2 * (1 - ((1 : ℝ) / 2) ^ (N - r)) := by
      ring
    rw [this]; linarith
  calc ((1 : ℝ) / 2) ^ (r + 1) * ((((1 : ℝ) / 2) ^ (N - r) - 1) / ((1 : ℝ) / 2 - 1))
      ≤ ((1 : ℝ) / 2) ^ (r + 1) * 2 := mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = ((1 : ℝ) / 2) ^ r := by rw [pow_succ]; ring

/-- Brun pure sieve upper and lower bounds for `roughInterval A B z` with parameter `k`. -/
theorem roughInterval_card_brun_bounds {A B z k : ℕ}
    (hAB : A ≤ B) (hz : 2 ≤ z) (hk : 6 * (Real.log (z : ℝ) + 1) ≤ (2 * k : ℝ)) :
    ((B - A : ℕ) : ℝ) * (allPrimesProd z - ((1 : ℝ) / 2) ^ (2 * k)) -
        ((2 * k + 2 : ℕ) : ℝ) * (z : ℝ) ^ (2 * k + 1) ≤
      ((roughInterval A B z).card : ℝ) ∧
    ((roughInterval A B z).card : ℝ) ≤
      ((B - A : ℕ) : ℝ) * (allPrimesProd z + ((1 : ℝ) / 2) ^ (2 * k)) +
        ((2 * k + 1 : ℕ) : ℝ) * (z : ℝ) ^ (2 * k) := by
  set P := allPrimesLt z
  have hP_prime : ∀ p ∈ P, Nat.Prime p := fun p hp => (Finset.mem_filter.mp hp).2
  have hP_card_le : P.card ≤ z := by
    have hsub : P ⊆ Finset.range z := Finset.filter_subset _ _
    exact (Finset.card_le_card hsub).trans (by rw [Finset.card_range])
  have hsum_inv_P : ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ≤ Real.log (z : ℝ) + 1 := by
    have hsub : P ⊆ Finset.Icc 1 z := by
      intro p hp
      simp only [P, allPrimesLt, Finset.mem_filter, Finset.mem_range] at hp
      exact Finset.mem_Icc.mpr ⟨hp.2.one_le, by omega⟩
    calc ∑ p ∈ P, (1 : ℝ) / (p : ℝ)
        ≤ ∑ n ∈ Finset.Icc 1 z, (1 : ℝ) / (n : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ Real.log (z : ℝ) + 1 := harmonic_sum_le_log_add_one (by omega : 1 ≤ z)
  have htail : ∀ r : ℕ, 2 * k ≤ r →
      |∑ T ∈ P.powerset.filter (fun T => T.card ≤ r),
          (-1 : ℝ) ^ T.card / ((∏ p ∈ T, p : ℕ) : ℝ) - allPrimesProd z| ≤
        ((1 : ℝ) / 2) ^ r := by
    intro r hr
    rw [allPrimesProd_eq_sum_powerset z]
    have hsplit : ∑ T ∈ P.powerset, (-1 : ℝ) ^ T.card / ((∏ p ∈ T, p : ℕ) : ℝ) =
        ∑ T ∈ P.powerset.filter (fun T => T.card ≤ r), (-1 : ℝ) ^ T.card / ((∏ p ∈ T, p : ℕ) : ℝ) +
        ∑ T ∈ P.powerset.filter (fun T => ¬ T.card ≤ r), (-1 : ℝ) ^ T.card / ((∏ p ∈ T, p : ℕ) : ℝ) :=
      (Finset.sum_filter_add_sum_filter_not P.powerset (fun T => T.card ≤ r) _).symm
    have hdiff : ∑ T ∈ P.powerset.filter (fun T => T.card ≤ r),
        (-1 : ℝ) ^ T.card / ((∏ p ∈ T, p : ℕ) : ℝ) -
        ∑ T ∈ P.powerset, (-1 : ℝ) ^ T.card / ((∏ p ∈ T, p : ℕ) : ℝ) =
      -(∑ T ∈ P.powerset.filter (fun T => ¬ T.card ≤ r),
        (-1 : ℝ) ^ T.card / ((∏ p ∈ T, p : ℕ) : ℝ)) := by linarith
    rw [hdiff, abs_neg]
    have habs_le : |∑ T ∈ P.powerset.filter (fun T => ¬ T.card ≤ r),
          (-1 : ℝ) ^ T.card / ((∏ p ∈ T, p : ℕ) : ℝ)| ≤
        ∑ T ∈ P.powerset.filter (fun T => ¬ T.card ≤ r),
          ∏ p ∈ T, (1 : ℝ) / (p : ℝ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun T _ => ?_)
      rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_nonneg (Nat.cast_nonneg _),
        Nat.cast_prod, Finset.prod_div_distrib, Finset.prod_const_one]
    have hfib : ∑ T ∈ P.powerset.filter (fun T => ¬ T.card ≤ r), ∏ p ∈ T, (1 : ℝ) / (p : ℝ) =
        ∑ m ∈ Finset.Icc (r + 1) P.card, ∑ T ∈ P.powersetCard m, ∏ p ∈ T, (1 : ℝ) / (p : ℝ) := by
      have hmap : ∀ T ∈ P.powerset.filter (fun T => ¬ T.card ≤ r),
          T.card ∈ Finset.Icc (r + 1) P.card := by
        intro T hT
        simp only [Finset.mem_filter, Finset.mem_powerset] at hT
        exact Finset.mem_Icc.mpr ⟨by omega, Finset.card_le_card hT.1⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmap]
      apply Finset.sum_congr rfl
      intro m hm
      congr 1; ext T
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard, Finset.mem_Icc] at hm ⊢
      constructor
      · rintro ⟨⟨hsub, _⟩, hcard⟩; exact ⟨hsub, hcard⟩
      · rintro ⟨hsub, hcard⟩; exact ⟨⟨hsub, by omega⟩, hcard⟩
    refine habs_le.trans ?_
    rw [hfib]
    calc ∑ m ∈ Finset.Icc (r + 1) P.card, ∑ T ∈ P.powersetCard m, ∏ p ∈ T, (1 : ℝ) / (p : ℝ)
        ≤ ∑ m ∈ Finset.Icc (r + 1) P.card,
            (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) ^ m / (m.factorial : ℝ) := by
          apply Finset.sum_le_sum; intro m _
          exact sum_powersetCard_prod_le P (fun p => (1 : ℝ) / (p : ℝ)) (fun _ _ => by positivity) m
      _ ≤ ∑ m ∈ Finset.Icc (r + 1) P.card, ((1 : ℝ) / 2) ^ m := by
          apply Finset.sum_le_sum; intro m hm
          simp only [Finset.mem_Icc] at hm
          have hnn : 0 ≤ ∑ p ∈ P, (1 : ℝ) / (p : ℝ) := Finset.sum_nonneg (fun _ _ => by positivity)
          have h6 : 6 * (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) ≤ (m : ℝ) := by
            have hrm : (2 * k : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 2 * k ≤ m)
            linarith
          exact pow_div_factorial_le_half_pow hnn h6
      _ ≤ ((1 : ℝ) / 2) ^ r := sum_half_pow_Icc_le r P.card
  have hcard_powerset : ∀ r : ℕ,
      ((P.powerset.filter (fun T => T.card ≤ r)).card : ℝ) ≤
        ((r + 1 : ℕ) : ℝ) * (z : ℝ) ^ r := by
    intro r
    have hmap : ∀ T ∈ P.powerset.filter (fun T => T.card ≤ r), T.card ∈ Finset.range (r + 1) := by
      intro T hT; simp only [Finset.mem_filter] at hT; exact Finset.mem_range.mpr (by omega)
    have hnat : (P.powerset.filter (fun T => T.card ≤ r)).card ≤ (r + 1) * z ^ r := by
      calc (P.powerset.filter (fun T => T.card ≤ r)).card
          = ∑ m ∈ Finset.range (r + 1),
              ((P.powerset.filter (fun T => T.card ≤ r)).filter (fun T => T.card = m)).card := by
              rw [Finset.card_eq_sum_card_fiberwise hmap]
        _ = ∑ m ∈ Finset.range (r + 1), (P.powersetCard m).card := by
              apply Finset.sum_congr rfl; intro m hm
              congr 1; ext T
              simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard,
                Finset.mem_range] at hm ⊢
              constructor
              · rintro ⟨⟨hsub, _⟩, hcard⟩; exact ⟨hsub, hcard⟩
              · rintro ⟨hsub, hcard⟩; exact ⟨⟨hsub, by omega⟩, hcard⟩
        _ ≤ ∑ _m ∈ Finset.range (r + 1), z ^ r := by
              apply Finset.sum_le_sum; intro m hm
              simp only [Finset.mem_range] at hm
              rw [Finset.card_powersetCard]
              calc Nat.choose P.card m ≤ P.card ^ m := nat_choose_le_pow P.card m
                _ ≤ z ^ m := Nat.pow_le_pow_left hP_card_le m
                _ ≤ z ^ r := Nat.pow_le_pow_right (by omega : 0 < z) (by omega : m ≤ r)
        _ = (r + 1) * z ^ r := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    exact_mod_cast hnat
  have hinterchange : ∀ r : ℕ,
      ∑ b ∈ Finset.Icc (A + 1) B,
        ∑ T ∈ (P.filter (fun p => p ∣ b)).powerset.filter (fun T => T.card ≤ r), (-1 : ℝ) ^ T.card =
      ∑ T ∈ P.powerset.filter (fun T => T.card ≤ r),
        (-1 : ℝ) ^ T.card * (((Finset.Icc (A + 1) B).filter (fun b => (∏ p ∈ T, p) ∣ b)).card : ℝ) := by
    intro r
    have hlhs : ∀ b ∈ Finset.Icc (A + 1) B,
        ∑ T ∈ (P.filter (fun p => p ∣ b)).powerset.filter (fun T => T.card ≤ r), (-1 : ℝ) ^ T.card =
        ∑ T ∈ P.powerset.filter (fun T => T.card ≤ r),
          if (∏ p ∈ T, p) ∣ b then (-1 : ℝ) ^ T.card else 0 := by
      intro b _
      rw [← Finset.sum_filter]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext T
      simp only [Finset.mem_filter, Finset.mem_powerset]
      constructor
      · rintro ⟨hsub, hcard⟩
        have hTP : T ⊆ P := fun p hp => (Finset.mem_filter.mp (hsub hp)).1
        refine ⟨⟨hTP, hcard⟩, (prod_primes_dvd_iff hP_prime hTP).mpr fun p hp =>
          (Finset.mem_filter.mp (hsub hp)).2⟩
      · rintro ⟨⟨hTP, hcard⟩, hdvd⟩
        refine ⟨fun p hp => Finset.mem_filter.mpr ⟨hTP hp,
          (prod_primes_dvd_iff hP_prime hTP).mp hdvd p hp⟩, hcard⟩
    rw [Finset.sum_congr rfl hlhs, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro T _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hmult : ∀ d : ℕ, 1 ≤ d →
      |(((Finset.Icc (A + 1) B).filter (fun b => d ∣ b)).card : ℝ) -
        ((B - A : ℕ) : ℝ) / (d : ℝ)| ≤ 1 := by
    intro d hd
    have hcount_eq : ((Finset.Icc (A + 1) B).filter (fun b => d ∣ b)).card = B / d - A / d := by
      have h1 : ∀ N : ℕ, ((Finset.Icc 1 N).filter (fun b => d ∣ b)).card = N / d := by
        intro N
        have hbij : ((Finset.Icc 1 N).filter (fun b => d ∣ b)).card = (Finset.Icc 1 (N / d)).card := by
          apply Finset.card_bij (fun b _ => b / d)
          · intro b hb
            simp only [Finset.mem_filter, Finset.mem_Icc] at hb
            rcases hb.2 with ⟨k, rfl⟩
            have hk1 : 1 ≤ k := by
              by_contra hk0; push Not at hk0; interval_cases k; simp at hb
            have hkle : k ≤ N / d := (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr (by linarith)
            rw [Nat.mul_div_cancel_left k (by omega : 0 < d)]
            exact Finset.mem_Icc.mpr ⟨hk1, hkle⟩
          · intro b₁ hb₁ b₂ hb₂ heq
            simp only [Finset.mem_filter] at hb₁ hb₂
            rcases hb₁.2 with ⟨k₁, rfl⟩; rcases hb₂.2 with ⟨k₂, rfl⟩
            rw [Nat.mul_div_cancel_left k₁ (by omega : 0 < d),
              Nat.mul_div_cancel_left k₂ (by omega : 0 < d)] at heq
            rw [heq]
          · intro k hk
            simp only [Finset.mem_Icc] at hk
            have hkd : k * d ≤ N := (Nat.le_div_iff_mul_le (by omega : 0 < d)).mp hk.2
            refine ⟨d * k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
              ⟨by nlinarith, by linarith⟩, ⟨k, rfl⟩⟩, Nat.mul_div_cancel_left k (by omega : 0 < d)⟩
        rw [hbij, Nat.card_Icc]; exact Nat.add_sub_cancel (N / d) 1
      have hsplit : (Finset.Icc 1 B).filter (fun b => d ∣ b) =
          (Finset.Icc 1 A).filter (fun b => d ∣ b) ∪ (Finset.Icc (A + 1) B).filter (fun b => d ∣ b) := by
        ext b
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨h1b, h2b⟩, hdb⟩
          by_cases hbA : b ≤ A
          · exact Or.inl ⟨⟨h1b, hbA⟩, hdb⟩
          · exact Or.inr ⟨⟨by omega, h2b⟩, hdb⟩
        · rintro (⟨⟨h1b, h2b⟩, hdb⟩ | ⟨⟨h1b, h2b⟩, hdb⟩)
          · exact ⟨⟨h1b, by omega⟩, hdb⟩
          · exact ⟨⟨by omega, h2b⟩, hdb⟩
      have hdisj : Disjoint ((Finset.Icc 1 A).filter (fun b => d ∣ b))
          ((Finset.Icc (A + 1) B).filter (fun b => d ∣ b)) := by
        rw [Finset.disjoint_left]
        intro b hb1 hb2; simp only [Finset.mem_filter, Finset.mem_Icc] at hb1 hb2; omega
      have hc := Finset.card_union_of_disjoint hdisj
      rw [← hsplit, h1 B, h1 A] at hc
      omega
    rw [hcount_eq]
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have hA_le : A / d ≤ B / d := Nat.div_le_div_right hAB
    have hcast_sub : ((B / d - A / d : ℕ) : ℝ) = ((B / d : ℕ) : ℝ) - ((A / d : ℕ) : ℝ) :=
      Nat.cast_sub hA_le
    have hBA_cast : ((B - A : ℕ) : ℝ) = (B : ℝ) - (A : ℝ) := Nat.cast_sub hAB
    rw [hcast_sub, hBA_cast]
    have hB1 : (B : ℝ) / (d : ℝ) - 1 < ((B / d : ℕ) : ℝ) := by
      have hmod : ((B % d : ℕ) : ℝ) < (d : ℝ) := by exact_mod_cast Nat.mod_lt B (by omega : 0 < d)
      have hcast : (d : ℝ) * ((B / d : ℕ) : ℝ) + ((B % d : ℕ) : ℝ) = (B : ℝ) := by
        exact_mod_cast Nat.div_add_mod B d
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hd_pos]; linarith
    have hB2 : ((B / d : ℕ) : ℝ) ≤ (B : ℝ) / (d : ℝ) := by
      rw [le_div_iff₀ hd_pos]
      exact_mod_cast Nat.div_mul_le_self B d
    have hA1 : (A : ℝ) / (d : ℝ) - 1 < ((A / d : ℕ) : ℝ) := by
      have hmod : ((A % d : ℕ) : ℝ) < (d : ℝ) := by exact_mod_cast Nat.mod_lt A (by omega : 0 < d)
      have hcast : (d : ℝ) * ((A / d : ℕ) : ℝ) + ((A % d : ℕ) : ℝ) = (A : ℝ) := by
        exact_mod_cast Nat.div_add_mod A d
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hd_pos]; linarith
    have hA2 : ((A / d : ℕ) : ℝ) ≤ (A : ℝ) / (d : ℝ) := by
      rw [le_div_iff₀ hd_pos]
      exact_mod_cast Nat.div_mul_le_self A d
    rw [abs_le]
    have hdiv_sub : ((B : ℝ) - (A : ℝ)) / (d : ℝ) = (B : ℝ) / (d : ℝ) - (A : ℝ) / (d : ℝ) := sub_div _ _ _
    rw [hdiv_sub]
    constructor <;> linarith
  have hrough_eq : ((roughInterval A B z).card : ℝ) =
      ∑ b ∈ Finset.Icc (A + 1) B, if P.filter (fun p => p ∣ b) = ∅ then (1 : ℝ) else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    norm_cast
    congr 1; ext b
    simp only [mem_roughInterval_iff, Finset.mem_filter, Finset.mem_Icc, Finset.eq_empty_iff_forall_notMem]
    constructor
    · rintro ⟨h1, h2, hr⟩
      refine ⟨⟨h1, h2⟩, fun p hp => ?_⟩
      simp only [P, allPrimesLt, Finset.mem_filter, Finset.mem_range] at hp
      exact hr p hp.1.2 hp.1.1 hp.2
    · rintro ⟨⟨h1, h2⟩, hempty⟩
      refine ⟨h1, h2, fun p hp hpz hdvd => ?_⟩
      exact hempty p ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpz, hp⟩, hdvd⟩
  have happrox : ∀ r : ℕ, 2 * k ≤ r →
      |∑ T ∈ P.powerset.filter (fun T => T.card ≤ r),
          (-1 : ℝ) ^ T.card * (((Finset.Icc (A + 1) B).filter (fun b => (∏ p ∈ T, p) ∣ b)).card : ℝ) -
        ((B - A : ℕ) : ℝ) * allPrimesProd z| ≤
      ((B - A : ℕ) : ℝ) * ((1 : ℝ) / 2) ^ r + ((r + 1 : ℕ) : ℝ) * (z : ℝ) ^ r := by
    intro r hr
    set S_r := P.powerset.filter (fun T => T.card ≤ r)
    have hsplit : ∑ T ∈ S_r, (-1 : ℝ) ^ T.card *
          (((Finset.Icc (A + 1) B).filter (fun b => (∏ p ∈ T, p) ∣ b)).card : ℝ) -
        ((B - A : ℕ) : ℝ) * allPrimesProd z =
      ((B - A : ℕ) : ℝ) *
        (∑ T ∈ S_r, (-1 : ℝ) ^ T.card / ((∏ p ∈ T, p : ℕ) : ℝ) - allPrimesProd z) +
      ∑ T ∈ S_r, (-1 : ℝ) ^ T.card *
        ((((Finset.Icc (A + 1) B).filter (fun b => (∏ p ∈ T, p) ∣ b)).card : ℝ) -
          ((B - A : ℕ) : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ)) := by
      rw [mul_sub, Finset.mul_sum]
      have hterm : ∑ T ∈ S_r, ((B - A : ℕ) : ℝ) * ((-1 : ℝ) ^ T.card / ((∏ p ∈ T, p : ℕ) : ℝ)) +
          ∑ T ∈ S_r, (-1 : ℝ) ^ T.card *
            ((((Finset.Icc (A + 1) B).filter (fun b => (∏ p ∈ T, p) ∣ b)).card : ℝ) -
              ((B - A : ℕ) : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ)) =
          ∑ T ∈ S_r, (-1 : ℝ) ^ T.card *
            (((Finset.Icc (A + 1) B).filter (fun b => (∏ p ∈ T, p) ∣ b)).card : ℝ) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro T _; ring
      linarith
    rw [hsplit]
    have h1 := htail r hr
    have h2 : |∑ T ∈ S_r, (-1 : ℝ) ^ T.card *
          ((((Finset.Icc (A + 1) B).filter (fun b => (∏ p ∈ T, p) ∣ b)).card : ℝ) -
            ((B - A : ℕ) : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ))| ≤
        ((r + 1 : ℕ) : ℝ) * (z : ℝ) ^ r := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ T ∈ S_r, |(-1 : ℝ) ^ T.card *
              ((((Finset.Icc (A + 1) B).filter (fun b => (∏ p ∈ T, p) ∣ b)).card : ℝ) -
                ((B - A : ℕ) : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ))|
          ≤ ∑ _T ∈ S_r, (1 : ℝ) := by
            apply Finset.sum_le_sum; intro T hT
            rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
            have hTsub : T ⊆ P := (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1)
            have hd1 : 1 ≤ ∏ p ∈ T, p := Finset.one_le_prod fun p hp => (hP_prime p (hTsub hp)).one_le
            exact hmult (∏ p ∈ T, p) hd1
        _ = (S_r.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        _ ≤ ((r + 1 : ℕ) : ℝ) * (z : ℝ) ^ r := hcard_powerset r
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have hmul : ((B - A : ℕ) : ℝ) * |∑ T ∈ S_r, (-1 : ℝ) ^ T.card / ((∏ p ∈ T, p : ℕ) : ℝ) -
        allPrimesProd z| ≤ ((B - A : ℕ) : ℝ) * ((1 : ℝ) / 2) ^ r :=
      mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    linarith
  rw [hrough_eq]
  constructor
  · have hlo : ∑ b ∈ Finset.Icc (A + 1) B,
          ∑ T ∈ (P.filter (fun p => p ∣ b)).powerset.filter (fun T => T.card ≤ 2 * k + 1),
            (-1 : ℝ) ^ T.card ≤
        ∑ b ∈ Finset.Icc (A + 1) B, (if P.filter (fun p => p ∣ b) = ∅ then (1 : ℝ) else 0) :=
      Finset.sum_le_sum fun b _ => (brun_pure_sieve_subset_bounds (P.filter (fun p => p ∣ b)) k).1
    rw [hinterchange (2 * k + 1)] at hlo
    have hap := (abs_le.mp (happrox (2 * k + 1) (by omega))).1
    have hpow_le : ((1 : ℝ) / 2) ^ (2 * k + 1) ≤ ((1 : ℝ) / 2) ^ (2 * k) := by
      rw [pow_succ]
      have hnn : 0 ≤ ((1 : ℝ) / 2) ^ (2 * k) := by positivity
      linarith
    have hBA_nn : (0 : ℝ) ≤ ((B - A : ℕ) : ℝ) := Nat.cast_nonneg _
    have hmul_pow : ((B - A : ℕ) : ℝ) * ((1 : ℝ) / 2) ^ (2 * k + 1) ≤
        ((B - A : ℕ) : ℝ) * ((1 : ℝ) / 2) ^ (2 * k) :=
      mul_le_mul_of_nonneg_left hpow_le hBA_nn
    have hcast2 : ((2 * k + 1 + 1 : ℕ) : ℝ) = ((2 * k + 2 : ℕ) : ℝ) := by push_cast; ring
    rw [hcast2] at hap
    linarith
  · have hhi : ∑ b ∈ Finset.Icc (A + 1) B, (if P.filter (fun p => p ∣ b) = ∅ then (1 : ℝ) else 0) ≤
        ∑ b ∈ Finset.Icc (A + 1) B,
          ∑ T ∈ (P.filter (fun p => p ∣ b)).powerset.filter (fun T => T.card ≤ 2 * k),
            (-1 : ℝ) ^ T.card :=
      Finset.sum_le_sum fun b _ => (brun_pure_sieve_subset_bounds (P.filter (fun p => p ∣ b)) k).2
    rw [hinterchange (2 * k)] at hhi
    have hap := (abs_le.mp (happrox (2 * k) le_rfl)).2
    linarith

end BrunRoughInterval

section PiecewiseWeightLowerBound

/-- Lower bound on subinterval length: `L / H <= subRight X H j - subLeft X H j`. -/
lemma div_le_subRight_sub_subLeft {X H j : ℕ} :
    (boxP2 X - (boxP1 X - 1)) / H ≤ subRight X H j - subLeft X H j := by
  unfold subLeft subRight
  set L := boxP2 X - (boxP1 X - 1)
  have h1 : (j + 1) * L = j * L + L := by ring
  have h2 : j * L / H + L / H ≤ (j * L + L) / H := Nat.div_add_div_le_add_div
  rw [h1, Nat.add_sub_add_left]
  omega

/-- Partition identity: summing `boxRoughCountOn` over `j < H` recovers `boxRoughCount`. -/
lemma sum_boxRoughCountOn_eq_boxRoughCount {X z₀ H n : ℕ} (hX : 100000 ≤ X) (hH : 1 ≤ H) :
    ∑ j ∈ Finset.range H, boxRoughCountOn X z₀ H j n = boxRoughCount X z₀ n := by
  unfold boxRoughCountOn boxRoughCount
  have hdisj : Set.PairwiseDisjoint ((Finset.range H) : Set ℕ)
      (fun j => (Finset.Icc 1 (boxK X) ×ˢ subRoughs X z₀ H j).filter
        (fun kb => (2 * kb.1) ^ 2 + kb.2 ^ 4 = n)) := by
    intro j₁ hj₁ j₂ hj₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro kb h1 h2
    simp only [Finset.mem_filter, Finset.mem_product] at h1 h2
    exact Finset.disjoint_left.mp (subRoughs_pairwiseDisjoint X z₀ H hj₁ hj₂ hne) h1.1.2 h2.1.2
  rw [← Finset.card_biUnion hdisj]
  congr 1; ext kb
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_product]
  constructor
  · rintro ⟨j, hj, ⟨hk, hb⟩, heq⟩
    have hb' : kb.2 ∈ boxRoughs X z₀ := by
      rw [← biUnion_subRoughs_eq (z₀ := z₀) hX hH]
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj, hb⟩
    exact ⟨⟨hk, hb'⟩, heq⟩
  · rintro ⟨⟨hk, hb⟩, heq⟩
    rw [← biUnion_subRoughs_eq (z₀ := z₀) hX hH] at hb
    rcases Finset.mem_biUnion.mp hb with ⟨j, hj, hbj⟩
    exact ⟨j, Finset.mem_range.mp hj, ⟨hk, hbj⟩, heq⟩

/-- Asymptotic threshold helper for `piecewiseWeight_ge_global_ratio`. -/
private lemma piecewise_asymptotic_thresholds (δ C_pi : ℝ) (hδ_pos : 0 < δ) (hCpi_pos : 0 < C_pi) :
    ∃ X_r : ℝ, ∀ x : ℝ, X_r ≤ x →
      (100000 : ℝ) ≤ x ∧
      (200000 : ℝ) ≤ Real.log x ∧
      (10 : ℝ) ≤ Real.log (Real.log x) ∧
      (2 : ℝ) ≤ x ^ (δ / 100) ∧
      6 * (30 * Real.log (Real.log x) + 1) + 2 ≤ Real.log x / (500 * Real.log (Real.log x)) ∧
      (31 : ℝ) * Real.log (Real.log x) + 20 ≤
        Real.log 2 * (Real.log x / (500 * Real.log (Real.log x)) - 2) ∧
      2 * C_pi * x ^ ((25 : ℝ) / 128) ≤
        ((1 : ℝ) / 100000) * (x ^ ((1 : ℝ) / 4 - (1 : ℝ) / 100000) / (16 * Real.log x)) ∧
      (Real.log x + 3) * x ^ ((3 : ℝ) / 50) * (Real.log x) ^ 60 ≤
        ((1 : ℝ) / 100000) * (x ^ ((1 : ℝ) / 4 - (1 : ℝ) / 100000) / 16) ∧
      (2000000 : ℝ) ≤ x ^ ((1 : ℝ) / 4 - (1 : ℝ) / 100000) := by
  have h1 : ∀ᶠ x : ℝ in Filter.atTop, (100000 : ℝ) ≤ x := Filter.eventually_ge_atTop _
  have h2 : ∀ᶠ x : ℝ in Filter.atTop, (200000 : ℝ) ≤ Real.log x :=
    Real.tendsto_log_atTop.eventually_ge_atTop 200000
  have h3 : ∀ᶠ x : ℝ in Filter.atTop, (10 : ℝ) ≤ Real.log (Real.log x) :=
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 10
  have h4 : ∀ᶠ x : ℝ in Filter.atTop, (2 : ℝ) ≤ x ^ (δ / 100) :=
    (tendsto_rpow_atTop (by linarith)).eventually_ge_atTop 2
  have hll_sq : ∀ᶠ x : ℝ in Filter.atTop,
      Real.log (Real.log x) ^ 2 ≤ (1 / 1000000 : ℝ) * Real.log x := by
    have hlim := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < (1 : ℝ) / 4)).comp_tendsto
      Real.tendsto_log_atTop
    have hbd := hlim.bound (by norm_num : (0 : ℝ) < (1 : ℝ) / 1000)
    filter_upwards [hbd, h2, h3] with x hx hlog hll
    have hll_pos : 0 < Real.log (Real.log x) := by linarith
    have hlog_pos : 0 < Real.log x := by linarith
    simp only [Function.comp_apply, Real.norm_eq_abs, abs_of_pos hll_pos,
      abs_of_pos (Real.rpow_pos_of_pos hlog_pos _)] at hx
    have hsq1 : Real.log (Real.log x) ^ 2 ≤ ((1 / 1000 : ℝ) * Real.log x ^ ((1 : ℝ) / 4)) ^ 2 :=
      pow_le_pow_left₀ hll_pos.le hx 2
    have hsq2 : ((1 / 1000 : ℝ) * Real.log x ^ ((1 : ℝ) / 4)) ^ 2 =
        (1 / 1000000 : ℝ) * Real.log x ^ ((1 : ℝ) / 2) := by
      rw [mul_pow, ← Real.rpow_natCast (Real.log x ^ ((1 : ℝ) / 4)) 2, ← Real.rpow_mul hlog_pos.le]
      norm_num
    have hsqrt_le : Real.log x ^ ((1 : ℝ) / 2) ≤ Real.log x := by
      calc Real.log x ^ ((1 : ℝ) / 2) ≤ Real.log x ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = Real.log x := Real.rpow_one _
    linarith
  have h5 : ∀ᶠ x : ℝ in Filter.atTop,
      6 * (30 * Real.log (Real.log x) + 1) + 2 ≤ Real.log x / (500 * Real.log (Real.log x)) := by
    filter_upwards [hll_sq, h2, h3] with x hsq _ hll
    rw [le_div_iff₀ (by positivity : 0 < 500 * Real.log (Real.log x))]
    nlinarith
  have h6 : ∀ᶠ x : ℝ in Filter.atTop,
      (31 : ℝ) * Real.log (Real.log x) + 20 ≤
        Real.log 2 * (Real.log x / (500 * Real.log (Real.log x)) - 2) := by
    filter_upwards [hll_sq, h2, h3] with x hsq _ hll
    have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hdiv : (1000 : ℝ) * Real.log (Real.log x) ≤ Real.log x / (500 * Real.log (Real.log x)) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    nlinarith
  have h7 : ∀ᶠ x : ℝ in Filter.atTop,
      2 * C_pi * x ^ ((25 : ℝ) / 128) ≤
        ((1 : ℝ) / 100000) * (x ^ ((1 : ℝ) / 4 - (1 : ℝ) / 100000) / (16 * Real.log x)) := by
    have hlim := isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < (1 : ℝ) / 100)
    have hbd := hlim.bound (by positivity : 0 < (1 : ℝ) / (3200000 * C_pi))
    filter_upwards [hbd, h1, h2] with x hx hx100k hlog
    have hx_pos : 0 < x := by linarith
    have hlog_pos : 0 < Real.log x := by linarith
    simp only [Real.norm_eq_abs, abs_of_pos hlog_pos,
      abs_of_pos (Real.rpow_pos_of_pos hx_pos _)] at hx
    rw [← mul_div_assoc, le_div_iff₀ (by positivity : 0 < 16 * Real.log x)]
    have hpow_le : x ^ ((25 : ℝ) / 128) * x ^ ((1 : ℝ) / 100) ≤
        x ^ ((1 : ℝ) / 4 - (1 : ℝ) / 100000) := by
      rw [← Real.rpow_add hx_pos]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hmul_c : (3200000 * C_pi) * Real.log x ≤ x ^ ((1 : ℝ) / 100) := by
      have htmp := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 3200000 * C_pi)
      have hcan : (3200000 * C_pi) * (1 / (3200000 * C_pi) * x ^ ((1 : ℝ) / 100)) =
          x ^ ((1 : ℝ) / 100) := by field_simp
      linarith
    have hmul : 2 * C_pi * x ^ ((25 : ℝ) / 128) * (16 * Real.log x) ≤
        ((1 : ℝ) / 100000) * (x ^ ((25 : ℝ) / 128) * x ^ ((1 : ℝ) / 100)) := by
      have hrew : 2 * C_pi * x ^ ((25 : ℝ) / 128) * (16 * Real.log x) =
          ((1 : ℝ) / 100000) * (x ^ ((25 : ℝ) / 128) * ((3200000 * C_pi) * Real.log x)) := by ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hmul_c (Real.rpow_pos_of_pos hx_pos _).le) (by norm_num)
    exact hmul.trans (mul_le_mul_of_nonneg_left hpow_le (by norm_num))
  have h8 : ∀ᶠ x : ℝ in Filter.atTop,
      (Real.log x + 3) * x ^ ((3 : ℝ) / 50) * (Real.log x) ^ 60 ≤
        ((1 : ℝ) / 100000) * (x ^ ((1 : ℝ) / 4 - (1 : ℝ) / 100000) / 16) := by
    have hlim := isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < (1 : ℝ) / 1000)
    have hbd := hlim.bound (by norm_num : (0 : ℝ) < (1 : ℝ) / 10)
    filter_upwards [hbd, h1, h2] with x hx hx100k hlog
    have hx_pos : 0 < x := by linarith
    have hlog_pos : 0 < Real.log x := by linarith
    simp only [Real.norm_eq_abs, abs_of_pos hlog_pos,
      abs_of_pos (Real.rpow_pos_of_pos hx_pos _)] at hx
    have hpow61 : (Real.log x) ^ 61 ≤ ((1 / 10 : ℝ) * x ^ ((1 : ℝ) / 1000)) ^ 61 :=
      pow_le_pow_left₀ hlog_pos.le hx 61
    have hpow61_eq : ((1 / 10 : ℝ) * x ^ ((1 : ℝ) / 1000)) ^ 61 =
        (1 / 10 : ℝ) ^ 61 * x ^ ((61 : ℝ) / 1000) := by
      rw [mul_pow, ← Real.rpow_natCast (x ^ ((1 : ℝ) / 1000)) 61, ← Real.rpow_mul hx_pos.le]
      norm_num
    rw [hpow61_eq] at hpow61
    have hcomb : x ^ ((3 : ℝ) / 50) * x ^ ((61 : ℝ) / 1000) ≤
        x ^ ((1 : ℝ) / 4 - (1 : ℝ) / 100000) := by
      rw [← Real.rpow_add hx_pos]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have h1r : (Real.log x + 3) * (Real.log x) ^ 60 ≤ 2 * (Real.log x) ^ 61 := by
      have : Real.log x + 3 ≤ 2 * Real.log x := by linarith
      calc (Real.log x + 3) * (Real.log x) ^ 60 ≤ (2 * Real.log x) * (Real.log x) ^ 60 :=
            mul_le_mul_of_nonneg_right this (by positivity)
        _ = 2 * (Real.log x) ^ 61 := by ring
    calc (Real.log x + 3) * x ^ ((3 : ℝ) / 50) * (Real.log x) ^ 60
        = x ^ ((3 : ℝ) / 50) * ((Real.log x + 3) * (Real.log x) ^ 60) := by ring
      _ ≤ x ^ ((3 : ℝ) / 50) * (2 * ((1 / 10 : ℝ) ^ 61 * x ^ ((61 : ℝ) / 1000))) :=
          mul_le_mul_of_nonneg_left (h1r.trans (mul_le_mul_of_nonneg_left hpow61 (by norm_num)))
            (by positivity)
      _ = (2 * (1 / 10 : ℝ) ^ 61) * (x ^ ((3 : ℝ) / 50) * x ^ ((61 : ℝ) / 1000)) := by ring
      _ ≤ (1 / 1600000 : ℝ) * x ^ ((1 : ℝ) / 4 - (1 : ℝ) / 100000) :=
          mul_le_mul (by norm_num) hcomb (by positivity) (by norm_num)
      _ = ((1 : ℝ) / 100000) * (x ^ ((1 : ℝ) / 4 - (1 : ℝ) / 100000) / 16) := by ring
  have h9 : ∀ᶠ x : ℝ in Filter.atTop, (2000000 : ℝ) ≤ x ^ ((1 : ℝ) / 4 - (1 : ℝ) / 100000) :=
    (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop 2000000
  have hall := h1.and (h2.and (h3.and (h4.and (h5.and (h6.and (h7.and (h8.and h9)))))))
  exact Filter.eventually_atTop.mp hall

/-- Pure arithmetic helper for the final ratio comparison in `piecewiseWeight_ge_global_ratio`. -/
private lemma piecewise_ratio_arith {lp1 lp2 W : ℝ}
    (hlp1 : 0 < lp1) (hlp2 : 0 < lp2) (hW : 0 < W)
    (hlog : lp2 ≤ ((10001 : ℝ) / 10000) * lp1) :
    ((999 : ℝ) / 1000) * (((10001 : ℝ) / 10000) / (((9999 : ℝ) / 10000) * lp1 * W)) ≤
      ((9999 : ℝ) / 10000) / (((10002 : ℝ) / 10000) * lp2 * W) := by
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  have hfac_nn : 0 ≤ ((999 : ℝ) / 1000) * ((10001 : ℝ) / 10000) * ((10002 : ℝ) / 10000) * W := by
    positivity
  have hstep1 : ((999 : ℝ) / 1000) * ((10001 : ℝ) / 10000) * (((10002 : ℝ) / 10000) * lp2 * W) ≤
      (((999 : ℝ) / 1000) * ((10001 : ℝ) / 10000) * ((10002 : ℝ) / 10000) * ((10001 : ℝ) / 10000)) *
        (lp1 * W) := by
    have hmul := mul_le_mul_of_nonneg_left hlog hfac_nn
    linarith
  have hnum : ((999 : ℝ) / 1000) * ((10001 : ℝ) / 10000) * ((10002 : ℝ) / 10000) *
      ((10001 : ℝ) / 10000) ≤ ((9999 : ℝ) / 10000) * ((9999 : ℝ) / 10000) := by norm_num
  have hstep2 : (((999 : ℝ) / 1000) * ((10001 : ℝ) / 10000) * ((10002 : ℝ) / 10000) *
        ((10001 : ℝ) / 10000)) * (lp1 * W) ≤
      ((9999 : ℝ) / 10000) * (((9999 : ℝ) / 10000) * lp1 * W) := by
    have hmul := mul_le_mul_of_nonneg_right hnum (mul_pos hlp1 hW).le
    linarith
  exact hstep1.trans hstep2

set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
/-- Uniform lower bound on `piecewiseWeight X z0 H j` relative to the global ratio
    `|boxPrimes X| / |boxRoughs X z0|` for all sufficiently large `X` and all `j < H`. -/
theorem piecewiseWeight_ge_global_ratio :
    ∀ δ : ℝ, 0 < δ → δ ≤ (1 : ℝ) / 1000 →
      ∃ X₀ : ℕ, 100000 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
        let z₀ := Nat.floor ((Real.log (X : ℝ)) ^ 30)
        let H := Nat.floor ((X : ℝ) ^ (δ / 100))
        0 < (boxRoughs X z₀).card ∧
        ∀ j ∈ Finset.range H,
          ((999 : ℝ) / 1000) * (((boxPrimes X).card : ℝ) / ((boxRoughs X z₀).card : ℝ)) ≤
            piecewiseWeight X z₀ H j := by
  intro δ hδ_pos hδ_le
  obtain ⟨C_pi, hCpi_pos, hpi⟩ := primeCountAP_grh_bound
  obtain ⟨X_r, hX_r⟩ := piecewise_asymptotic_thresholds δ C_pi hδ_pos hCpi_pos
  set X₀ : ℕ := max 100000 (Nat.ceil X_r)
  refine ⟨X₀, le_max_left _ _, fun X hX => ?_⟩
  have hX100k : 100000 ≤ X := le_trans (le_max_left _ _) hX
  have hXr : X_r ≤ (X : ℝ) :=
    (Nat.le_ceil X_r).trans (by exact_mod_cast le_trans (le_max_right 100000 _) hX)
  rcases hX_r (X : ℝ) hXr with
    ⟨_, hlog_big, hll_ge, hH_r, hk_cond, htail_cond, hpi_err_r, hbrun_err_r, hbig_pow⟩
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith
  have hll_pos : 0 < Real.log (Real.log (X : ℝ)) := by linarith
  set z₀ := Nat.floor ((Real.log (X : ℝ)) ^ 30)
  set H := Nat.floor ((X : ℝ) ^ (δ / 100))
  set L := boxP2 X - (boxP1 X - 1)
  have hH_ge2 : 2 ≤ H := Nat.le_floor hH_r
  have hH_ge1 : 1 ≤ H := by omega
  have hH_le : (H : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 100000) := by
    calc (H : ℝ) ≤ (X : ℝ) ^ (δ / 100) := Nat.floor_le (by positivity)
      _ ≤ (X : ℝ) ^ ((1 : ℝ) / 100000) :=
          Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith)
  have hz0_le : (z₀ : ℝ) ≤ (Real.log (X : ℝ)) ^ 30 := Nat.floor_le (by positivity)
  have hz0_ge2 : 2 ≤ z₀ := by
    apply Nat.le_floor
    have : (2 : ℝ) ≤ Real.log (X : ℝ) := by linarith
    calc (2 : ℝ) ≤ (2 : ℝ) ^ 30 := by norm_num
      _ ≤ (Real.log (X : ℝ)) ^ 30 := pow_le_pow_left₀ (by norm_num) this 30
  have hpar := box_params_ge hX100k
  have hX14_ge : (2000000 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) :=
    hbig_pow.trans (Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num))
  have hfl_lt : (X : ℝ) ^ ((1 : ℝ) / 4) - 1 < (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) : ℝ) := by
    linarith [Nat.lt_floor_add_one ((X : ℝ) ^ ((1 : ℝ) / 4))]
  have hfl_le : (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) :=
    Nat.floor_le (by positivity)
  have hP1_ge : (X : ℝ) ^ ((1 : ℝ) / 4) / 8 ≤ ((boxP1 X - 1 : ℕ) : ℝ) := by
    have hnat : Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) ≤ 4 * (boxP1 X) + 3 := by unfold boxP1; omega
    have hcast : (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) : ℝ) ≤ 4 * (boxP1 X : ℝ) + 3 := by
      exact_mod_cast hnat
    have hsub : ((boxP1 X - 1 : ℕ) : ℝ) = (boxP1 X : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ boxP1 X)]; simp
    rw [hsub]; linarith
  have hP2_le : (boxP2 X : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) / 2 := by
    have hnat : 2 * boxP2 X ≤ Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) := by unfold boxP2; omega
    have hcast : 2 * (boxP2 X : ℝ) ≤ (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) : ℝ) := by
      exact_mod_cast hnat
    linarith
  have hL_ge : (X : ℝ) ^ ((1 : ℝ) / 4) / 8 ≤ (L : ℝ) := by
    have hnat : Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) / 4 ≤ L := by
      unfold L boxP1 boxP2; omega
    have hnat2 : Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) ≤
        4 * (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) / 4) + 3 := by omega
    have hc1 : ((Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) / 4 : ℕ) : ℝ) ≤ (L : ℝ) := by
      exact_mod_cast hnat
    have hc2 : (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) : ℝ) ≤
        4 * ((Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) / 4 : ℕ) : ℝ) + 3 := by exact_mod_cast hnat2
    linarith
  have hLH_ge : (X : ℝ) ^ ((1 : ℝ) / 4 - (1 : ℝ) / 100000) / 16 ≤ ((L / H : ℕ) : ℝ) := by
    have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
    have hdiv_ge : (L : ℝ) / (H : ℝ) - 1 ≤ ((L / H : ℕ) : ℝ) := by
      have hmod : ((L % H : ℕ) : ℝ) < (H : ℝ) := by exact_mod_cast Nat.mod_lt L (by omega : 0 < H)
      have hcast : (H : ℝ) * ((L / H : ℕ) : ℝ) + ((L % H : ℕ) : ℝ) = (L : ℝ) := by
        exact_mod_cast Nat.div_add_mod L H
      rw [sub_le_iff_le_add, div_le_iff₀ hHpos]; linarith
    have hpow_div : (X : ℝ) ^ ((1 : ℝ) / 4) / (X : ℝ) ^ ((1 : ℝ) / 100000) =
        (X : ℝ) ^ ((1 : ℝ) / 4 - (1 : ℝ) / 100000) := (Real.rpow_sub hX_pos _ _).symm
    have hratio : (X : ℝ) ^ ((1 : ℝ) / 4 - (1 : ℝ) / 100000) / 8 ≤ (L : ℝ) / (H : ℝ) := by
      calc (X : ℝ) ^ ((1 : ℝ) / 4 - (1 : ℝ) / 100000) / 8
          = ((X : ℝ) ^ ((1 : ℝ) / 4) / 8) / (X : ℝ) ^ ((1 : ℝ) / 100000) := by
              rw [← hpow_div]; ring
        _ ≤ (L : ℝ) / (X : ℝ) ^ ((1 : ℝ) / 100000) :=
            div_le_div_of_nonneg_right hL_ge (by positivity)
        _ ≤ (L : ℝ) / (H : ℝ) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg L) hHpos hH_le
    linarith
  set k : ℕ := Nat.floor (Real.log (X : ℝ) / (1000 * Real.log (Real.log (X : ℝ))))
  have h2k_ge : Real.log (X : ℝ) / (500 * Real.log (Real.log (X : ℝ))) - 2 ≤ (2 * k : ℝ) := by
    have hk_gt : Real.log (X : ℝ) / (1000 * Real.log (Real.log (X : ℝ))) - 1 < (k : ℝ) := by
      linarith [Nat.lt_floor_add_one (Real.log (X : ℝ) / (1000 * Real.log (Real.log (X : ℝ))))]
    have hmul : Real.log (X : ℝ) / (500 * Real.log (Real.log (X : ℝ))) =
        2 * (Real.log (X : ℝ) / (1000 * Real.log (Real.log (X : ℝ)))) := by ring
    linarith
  have h2k_le : (2 * k : ℝ) ≤ Real.log (X : ℝ) / (500 * Real.log (Real.log (X : ℝ))) := by
    have hk_le : (k : ℝ) ≤ Real.log (X : ℝ) / (1000 * Real.log (Real.log (X : ℝ))) :=
      Nat.floor_le (by positivity)
    have hmul : Real.log (X : ℝ) / (500 * Real.log (Real.log (X : ℝ))) =
        2 * (Real.log (X : ℝ) / (1000 * Real.log (Real.log (X : ℝ)))) := by ring
    linarith
  have hlogz0_le : Real.log (z₀ : ℝ) ≤ 30 * Real.log (Real.log (X : ℝ)) := by
    calc Real.log (z₀ : ℝ) ≤ Real.log ((Real.log (X : ℝ)) ^ 30) :=
          Real.log_le_log (by exact_mod_cast (by omega : 0 < z₀)) hz0_le
      _ = 30 * Real.log (Real.log (X : ℝ)) := by rw [Real.log_pow]; push_cast; ring
  have hk_brun : 6 * (Real.log (z₀ : ℝ) + 1) ≤ (2 * k : ℝ) := by linarith
  have hW_ge : 1 / ((Real.log (X : ℝ)) ^ 30) ≤ allPrimesProd z₀ := by
    calc 1 / ((Real.log (X : ℝ)) ^ 30) ≤ 1 / (z₀ : ℝ) :=
          one_div_le_one_div_of_le (by exact_mod_cast (by omega : 0 < z₀)) hz0_le
      _ ≤ allPrimesProd z₀ := allPrimesProd_ge_inv hz0_ge2
  have htail_le : ((1 : ℝ) / 2) ^ (2 * k) ≤ ((1 : ℝ) / 100000) * allPrimesProd z₀ := by
    have hexp_bound : ((1 : ℝ) / 2) ^ (2 * k) ≤ ((1 : ℝ) / 100000) * (1 / ((Real.log (X : ℝ)) ^ 30)) := by
      rw [← Real.log_le_log_iff (by positivity) (by positivity)]
      rw [Real.log_pow, Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub,
        Real.log_mul (by norm_num) (by positivity), Real.log_div (by norm_num) (by norm_num),
        Real.log_one, zero_sub, Real.log_div (by norm_num) (by positivity), Real.log_one, zero_sub,
        Real.log_pow]
      have hlog100k : Real.log (100000 : ℝ) ≤ 20 := by
        have h1 : (100000 : ℝ) ≤ (2 : ℝ) ^ 20 := by norm_num
        calc Real.log (100000 : ℝ) ≤ Real.log ((2 : ℝ) ^ 20) := Real.log_le_log (by norm_num) h1
          _ = 20 * Real.log 2 := by rw [Real.log_pow]; push_cast; ring
          _ ≤ 20 * 1 := by linarith [Real.log_two_lt_d9]
          _ = 20 := mul_one 20
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have h2k_cast : ((2 * k : ℕ) : ℝ) = (2 * k : ℝ) := by push_cast; ring
      rw [h2k_cast]
      have hmul_log2 : Real.log 2 * (Real.log (X : ℝ) / (500 * Real.log (Real.log (X : ℝ))) - 2) ≤
          (2 * k : ℝ) * Real.log 2 := by
        have := mul_le_mul_of_nonneg_left h2k_ge hlog2_pos.le
        linarith
      push_cast
      linarith
    exact hexp_bound.trans (mul_le_mul_of_nonneg_left hW_ge (by norm_num))
  have hrem_le : ((2 * k + 2 : ℕ) : ℝ) * (z₀ : ℝ) ^ (2 * k + 1) ≤
      ((1 : ℝ) / 100000) * ((L / H : ℕ) : ℝ) * allPrimesProd z₀ := by
    have hz0_pow : (z₀ : ℝ) ^ (2 * k + 1) ≤ (X : ℝ) ^ ((3 : ℝ) / 50) * (Real.log (X : ℝ)) ^ 30 := by
      rw [pow_succ]
      have h1 : (z₀ : ℝ) ^ (2 * k) ≤ (X : ℝ) ^ ((3 : ℝ) / 50) := by
        rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow,
          Real.log_rpow hX_pos]
        have h2k_cast : ((2 * k : ℕ) : ℝ) ≤ Real.log (X : ℝ) / (500 * Real.log (Real.log (X : ℝ))) := by
          push_cast; exact h2k_le
        have hmul : ((2 * k : ℕ) : ℝ) * Real.log (z₀ : ℝ) ≤
            (Real.log (X : ℝ) / (500 * Real.log (Real.log (X : ℝ)))) *
              (30 * Real.log (Real.log (X : ℝ))) :=
          mul_le_mul h2k_cast hlogz0_le
            (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ z₀))) (by positivity)
        have hsimp : (Real.log (X : ℝ) / (500 * Real.log (Real.log (X : ℝ)))) *
            (30 * Real.log (Real.log (X : ℝ))) = (3 / 50 : ℝ) * Real.log (X : ℝ) := by
          field_simp; ring
        linarith
      exact mul_le_mul h1 hz0_le (by positivity) (by positivity)
    have h2k2_le : ((2 * k + 2 : ℕ) : ℝ) ≤ Real.log (X : ℝ) + 3 := by
      have hdiv_le : Real.log (X : ℝ) / (500 * Real.log (Real.log (X : ℝ))) ≤ Real.log (X : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      push_cast; linarith
    have h1 : ((2 * k + 2 : ℕ) : ℝ) * (z₀ : ℝ) ^ (2 * k + 1) * (Real.log (X : ℝ)) ^ 30 ≤
        (Real.log (X : ℝ) + 3) * (X : ℝ) ^ ((3 : ℝ) / 50) * (Real.log (X : ℝ)) ^ 60 := by
      have hprod := mul_le_mul h2k2_le hz0_pow (by positivity) (by positivity)
      calc ((2 * k + 2 : ℕ) : ℝ) * (z₀ : ℝ) ^ (2 * k + 1) * (Real.log (X : ℝ)) ^ 30
          ≤ ((Real.log (X : ℝ) + 3) * ((X : ℝ) ^ ((3 : ℝ) / 50) * (Real.log (X : ℝ)) ^ 30)) *
              (Real.log (X : ℝ)) ^ 30 :=
            mul_le_mul_of_nonneg_right hprod (by positivity)
        _ = (Real.log (X : ℝ) + 3) * (X : ℝ) ^ ((3 : ℝ) / 50) * (Real.log (X : ℝ)) ^ 60 := by ring
    have h2 : ((2 * k + 2 : ℕ) : ℝ) * (z₀ : ℝ) ^ (2 * k + 1) ≤
        ((1 : ℝ) / 100000) * ((L / H : ℕ) : ℝ) * (1 / ((Real.log (X : ℝ)) ^ 30)) := by
      rw [mul_one_div, le_div_iff₀ (by positivity : 0 < (Real.log (X : ℝ)) ^ 30)]
      have h3 : ((1 : ℝ) / 100000) * ((X : ℝ) ^ ((1 : ℝ) / 4 - (1 : ℝ) / 100000) / 16) ≤
          ((1 : ℝ) / 100000) * ((L / H : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hLH_ge (by norm_num)
      exact (h1.trans hbrun_err_r).trans h3
    exact h2.trans (mul_le_mul_of_nonneg_left hW_ge (by positivity))
  have hboxRoughs_eq : boxRoughs X z₀ = roughInterval (boxP1 X - 1) (boxP2 X) z₀ := by
    ext b
    simp only [mem_boxRoughs_iff, mem_roughInterval_iff, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hr⟩; exact ⟨by omega, h2, hr⟩
    · rintro ⟨h1, h2, hr⟩; exact ⟨⟨by omega, h2⟩, hr⟩
  have hboxRoughs_lo : ((9999 : ℝ) / 10000) * (L : ℝ) * allPrimesProd z₀ ≤ ((boxRoughs X z₀).card : ℝ) := by
    rw [hboxRoughs_eq]
    have hbr := (roughInterval_card_brun_bounds (A := boxP1 X - 1) (B := boxP2 X)
      (by omega : boxP1 X - 1 ≤ boxP2 X) hz0_ge2 hk_brun).1
    have hLH_le_L : ((L / H : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast Nat.div_le_self L H
    have hrem_L : ((2 * k + 2 : ℕ) : ℝ) * (z₀ : ℝ) ^ (2 * k + 1) ≤
        ((1 : ℝ) / 100000) * (L : ℝ) * allPrimesProd z₀ :=
      hrem_le.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hLH_le_L (by norm_num)) (allPrimesProd_pos z₀).le)
    have hmul_tail : (L : ℝ) * ((1 : ℝ) / 2) ^ (2 * k) ≤
        (L : ℝ) * (((1 : ℝ) / 100000) * allPrimesProd z₀) :=
      mul_le_mul_of_nonneg_left htail_le (Nat.cast_nonneg L)
    have hL_eq : ((boxP2 X - (boxP1 X - 1) : ℕ) : ℝ) = (L : ℝ) := rfl
    rw [hL_eq] at hbr
    linarith
  have hboxRoughs_pos : 0 < (boxRoughs X z₀).card := by
    have hpos_r : (0 : ℝ) < ((boxRoughs X z₀).card : ℝ) := by
      have hW_pos := allPrimesProd_pos z₀
      have hL_pos : (0 : ℝ) < (L : ℝ) := by linarith
      have hprod_pos : 0 < ((9999 : ℝ) / 10000) * (L : ℝ) * allPrimesProd z₀ := by positivity
      linarith
    exact_mod_cast hpos_r
  have hlogP1_pos : 0 < Real.log ((boxP1 X - 1 : ℕ) : ℝ) := by
    have hge2 : (2 : ℝ) ≤ ((boxP1 X - 1 : ℕ) : ℝ) := by linarith
    exact Real.log_pos (by linarith)
  have hlogP2_pos : 0 < Real.log (boxP2 X : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < boxP2 X))
  have hlog_ratio : Real.log (boxP2 X : ℝ) ≤ ((10001 : ℝ) / 10000) * Real.log ((boxP1 X - 1 : ℕ) : ℝ) := by
    have hP1_lo_log : (1 / 4 : ℝ) * Real.log (X : ℝ) - Real.log 8 ≤ Real.log ((boxP1 X - 1 : ℕ) : ℝ) := by
      calc (1 / 4 : ℝ) * Real.log (X : ℝ) - Real.log 8
          = Real.log ((X : ℝ) ^ ((1 : ℝ) / 4) / 8) := by
              rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hX_pos]
        _ ≤ Real.log ((boxP1 X - 1 : ℕ) : ℝ) := Real.log_le_log (by positivity) hP1_ge
    have hP2_hi_log : Real.log (boxP2 X : ℝ) ≤ (1 / 4 : ℝ) * Real.log (X : ℝ) := by
      calc Real.log (boxP2 X : ℝ) ≤ Real.log ((X : ℝ) ^ ((1 : ℝ) / 4)) :=
            Real.log_le_log (by exact_mod_cast (by omega : 0 < boxP2 X)) (by linarith)
        _ = (1 / 4 : ℝ) * Real.log (X : ℝ) := Real.log_rpow hX_pos ((1 : ℝ) / 4)
    have hlog8 : Real.log (8 : ℝ) ≤ 3 := by
      have : (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
      rw [this, Real.log_pow]; push_cast; linarith [Real.log_two_lt_d9]
    linarith
  have hlogP2_le_logX : Real.log (boxP2 X : ℝ) ≤ Real.log (X : ℝ) :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < boxP2 X)) (by
      have h1 : (boxP2 X : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) := by linarith
      have h2 : (X : ℝ) ^ ((1 : ℝ) / 4) ≤ (X : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
      rw [Real.rpow_one] at h2; linarith)
  have hboxPrimes_hi : ((boxPrimes X).card : ℝ) ≤
      ((10001 : ℝ) / 10000) * (L : ℝ) / Real.log ((boxP1 X - 1 : ℕ) : ℝ) := by
    have hbp_eq : boxPrimes X = (Finset.Icc ((boxP1 X - 1) + 1) (boxP2 X)).filter Nat.Prime := by
      unfold boxPrimes; congr 1; ext p; simp only [Finset.mem_Icc]; omega
    rw [hbp_eq, card_primes_Icc_eq_primeCountAP_sub (by omega : boxP1 X - 1 ≤ boxP2 X)]
    have h1 := hpi 1 1 (boxP2 X) le_rfl (Nat.coprime_one_right 1) (by omega)
    have h2 := hpi 1 1 (boxP1 X - 1) le_rfl (Nat.coprime_one_right 1) (by omega)
    simp only [Nat.totient_one, Nat.cast_one, div_one, Real.log_one, zero_add, mul_one] at h1 h2
    have hli := (liMain_sub_bounds (by omega : 2 ≤ boxP1 X - 1) (by omega : boxP1 X - 1 ≤ boxP2 X)).2
    have hpow1 : (boxP2 X : ℝ) ^ ((25 : ℝ) / 32) ≤ (X : ℝ) ^ ((25 : ℝ) / 128) := by
      calc (boxP2 X : ℝ) ^ ((25 : ℝ) / 32) ≤ ((X : ℝ) ^ ((1 : ℝ) / 4)) ^ ((25 : ℝ) / 32) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) (by linarith) (by norm_num)
        _ = (X : ℝ) ^ ((25 : ℝ) / 128) := by rw [← Real.rpow_mul hX_pos.le]; norm_num
    have hpow2 : ((boxP1 X - 1 : ℕ) : ℝ) ^ ((25 : ℝ) / 32) ≤ (X : ℝ) ^ ((25 : ℝ) / 128) := by
      have hle : ((boxP1 X - 1 : ℕ) : ℝ) ≤ (boxP2 X : ℝ) := by exact_mod_cast (by omega : boxP1 X - 1 ≤ boxP2 X)
      exact (Real.rpow_le_rpow (Nat.cast_nonneg _) hle (by norm_num)).trans hpow1
    have herr_le : 2 * C_pi * (X : ℝ) ^ ((25 : ℝ) / 128) ≤
        ((1 : ℝ) / 100000) * ((L : ℝ) / Real.log ((boxP1 X - 1 : ℕ) : ℝ)) := by
      have hlog_le : Real.log ((boxP1 X - 1 : ℕ) : ℝ) ≤ Real.log (X : ℝ) :=
        (Real.log_le_log (by exact_mod_cast (by omega : 0 < boxP1 X - 1))
          (by exact_mod_cast (by omega : boxP1 X - 1 ≤ boxP2 X))).trans hlogP2_le_logX
      have hdiv1 : (X : ℝ) ^ ((1 : ℝ) / 4 - (1 : ℝ) / 100000) / (16 * Real.log (X : ℝ)) ≤
          (L : ℝ) / Real.log ((boxP1 X - 1 : ℕ) : ℝ) := by
        have hLH_le_L : ((L / H : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast Nat.div_le_self L H
        calc (X : ℝ) ^ ((1 : ℝ) / 4 - (1 : ℝ) / 100000) / (16 * Real.log (X : ℝ))
            = ((X : ℝ) ^ ((1 : ℝ) / 4 - (1 : ℝ) / 100000) / 16) / Real.log (X : ℝ) := by ring
          _ ≤ (L : ℝ) / Real.log (X : ℝ) :=
              div_le_div_of_nonneg_right (hLH_ge.trans hLH_le_L) hlogX_pos.le
          _ ≤ (L : ℝ) / Real.log ((boxP1 X - 1 : ℕ) : ℝ) :=
              div_le_div_of_nonneg_left (Nat.cast_nonneg L) hlogP1_pos hlog_le
      exact hpi_err_r.trans (mul_le_mul_of_nonneg_left hdiv1 (by norm_num))
    have hdiff_le : (primeCountAP 1 1 (boxP2 X : ℝ) : ℝ) - (primeCountAP 1 1 ((boxP1 X - 1 : ℕ) : ℝ) : ℝ) ≤
        (liMain (boxP2 X) - liMain (boxP1 X - 1)) + 2 * C_pi * (X : ℝ) ^ ((25 : ℝ) / 128) := by
      have ha1 := (abs_le.mp h1).2
      have ha2 := (abs_le.mp h2).1
      have hc1 := mul_le_mul_of_nonneg_left hpow1 hCpi_pos.le
      have hc2 := mul_le_mul_of_nonneg_left hpow2 hCpi_pos.le
      linarith
    have hL_eq : ((boxP2 X - (boxP1 X - 1) : ℕ) : ℝ) = (L : ℝ) := rfl
    rw [hL_eq] at hli
    have hgoal_eq : ((10001 : ℝ) / 10000) * (L : ℝ) / Real.log ((boxP1 X - 1 : ℕ) : ℝ) =
        ((10001 : ℝ) / 10000) * ((L : ℝ) / Real.log ((boxP1 X - 1 : ℕ) : ℝ)) := by ring
    have hnn : 0 ≤ (L : ℝ) / Real.log ((boxP1 X - 1 : ℕ) : ℝ) := by positivity
    linarith only [hdiff_le, hli, herr_le, hgoal_eq, hnn]
  refine ⟨hboxRoughs_pos, fun j hj => ?_⟩
  have hj_lt : j < H := Finset.mem_range.mp hj
  set Lj := subLeft X H j
  set Rj := subRight X H j
  have hLj_ge : boxP1 X - 1 ≤ Lj := by unfold Lj subLeft; exact Nat.le_add_right _ _
  have hLj_le_Rj : Lj ≤ Rj := subLeft_le_subRight X H j
  have hRj_le : Rj ≤ boxP2 X := subRight_le_boxP2 hX100k hH_ge1 hj_lt
  have hlen_lo : L / H ≤ Rj - Lj := div_le_subRight_sub_subLeft
  have hlen_hi : Rj - Lj ≤ L / H + 1 := subRight_sub_subLeft_le hH_ge1
  have hsubRough_hi : ((subRoughs X z₀ H j).card : ℝ) ≤
      ((10002 : ℝ) / 10000) * ((L / H : ℕ) : ℝ) * allPrimesProd z₀ := by
    unfold subRoughs
    have hbr := (roughInterval_card_brun_bounds (A := Lj) (B := Rj) hLj_le_Rj hz0_ge2 hk_brun).2
    have hlen_cast : ((Rj - Lj : ℕ) : ℝ) ≤ ((L / H : ℕ) : ℝ) + 1 := by exact_mod_cast hlen_hi
    have h1_le : (1 : ℝ) ≤ ((1 : ℝ) / 100000) * ((L / H : ℕ) : ℝ) := by linarith
    have hlen_ratio : ((Rj - Lj : ℕ) : ℝ) ≤ ((100001 : ℝ) / 100000) * ((L / H : ℕ) : ℝ) := by linarith
    have hrem2 : ((2 * k + 1 : ℕ) : ℝ) * (z₀ : ℝ) ^ (2 * k) ≤
        ((2 * k + 2 : ℕ) : ℝ) * (z₀ : ℝ) ^ (2 * k + 1) := by
      have hz1 : (1 : ℝ) ≤ (z₀ : ℝ) := by exact_mod_cast (by omega : 1 ≤ z₀)
      have hpow : (z₀ : ℝ) ^ (2 * k) ≤ (z₀ : ℝ) ^ (2 * k + 1) := by
        rw [pow_succ]; nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) z₀) (2 * k)]
      exact mul_le_mul (by exact_mod_cast (by omega : 2 * k + 1 ≤ 2 * k + 2)) hpow
        (by positivity) (by positivity)
    have hW_pos := allPrimesProd_pos z₀
    have h1 : ((Rj - Lj : ℕ) : ℝ) * (allPrimesProd z₀ + ((1 : ℝ) / 2) ^ (2 * k)) ≤
        (((100001 : ℝ) / 100000) * ((L / H : ℕ) : ℝ)) * (((100001 : ℝ) / 100000) * allPrimesProd z₀) :=
      mul_le_mul hlen_ratio (by linarith) (by positivity) (by positivity)
    have hcomb : ((100001 : ℝ) / 100000) * ((100001 : ℝ) / 100000) + (1 : ℝ) / 100000 ≤
        (10002 : ℝ) / 10000 := by norm_num
    have hprod_nn : 0 ≤ ((L / H : ℕ) : ℝ) * allPrimesProd z₀ :=
      mul_nonneg (Nat.cast_nonneg _) (allPrimesProd_pos z₀).le
    have hstep := mul_le_mul_of_nonneg_right hcomb hprod_nn
    linarith [hrem2.trans hrem_le]
  have hsubPrime_lo : ((9999 : ℝ) / 10000) * ((L / H : ℕ) : ℝ) / Real.log (boxP2 X : ℝ) ≤
      ((subPrimes X H j).card : ℝ) := by
    have hsub_eq : ((subPrimes X H j).card : ℝ) =
        (primeCountAP 1 1 (Rj : ℝ) : ℝ) - (primeCountAP 1 1 (Lj : ℝ) : ℝ) := by
      rw [← card_primes_Icc_eq_primeCountAP_sub hLj_le_Rj]
      unfold subPrimes
      congr 2; ext p; simp [Lj, Rj]
    rw [hsub_eq]
    have h1 := hpi 1 1 Rj le_rfl (Nat.coprime_one_right 1) (by omega)
    have h2 := hpi 1 1 Lj le_rfl (Nat.coprime_one_right 1) (by omega)
    simp only [Nat.totient_one, Nat.cast_one, div_one, Real.log_one, zero_add, mul_one] at h1 h2
    have hli := (liMain_sub_bounds (by omega : 2 ≤ Lj) hLj_le_Rj).1
    have hlogRj_le : Real.log (Rj : ℝ) ≤ Real.log (boxP2 X : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < Rj)) (by exact_mod_cast hRj_le)
    have hli_ge : ((L / H : ℕ) : ℝ) / Real.log (boxP2 X : ℝ) ≤ liMain Rj - liMain Lj := by
      calc ((L / H : ℕ) : ℝ) / Real.log (boxP2 X : ℝ)
          ≤ ((Rj - Lj : ℕ) : ℝ) / Real.log (boxP2 X : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast hlen_lo) hlogP2_pos.le
        _ ≤ ((Rj - Lj : ℕ) : ℝ) / Real.log (Rj : ℝ) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg _)
              (Real.log_pos (by exact_mod_cast (by omega : 1 < Rj))) hlogRj_le
        _ ≤ liMain Rj - liMain Lj := hli
    have hpow1 : (Rj : ℝ) ^ ((25 : ℝ) / 32) ≤ (X : ℝ) ^ ((25 : ℝ) / 128) := by
      calc (Rj : ℝ) ^ ((25 : ℝ) / 32) ≤ ((X : ℝ) ^ ((1 : ℝ) / 4)) ^ ((25 : ℝ) / 32) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _)
              ((by exact_mod_cast hRj_le : (Rj : ℝ) ≤ (boxP2 X : ℝ)).trans (by linarith))
              (by norm_num)
        _ = (X : ℝ) ^ ((25 : ℝ) / 128) := by rw [← Real.rpow_mul hX_pos.le]; norm_num
    have hpow2 : (Lj : ℝ) ^ ((25 : ℝ) / 32) ≤ (X : ℝ) ^ ((25 : ℝ) / 128) :=
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hLj_le_Rj) (by norm_num)).trans hpow1
    have herr_le : 2 * C_pi * (X : ℝ) ^ ((25 : ℝ) / 128) ≤
        ((1 : ℝ) / 100000) * (((L / H : ℕ) : ℝ) / Real.log (boxP2 X : ℝ)) := by
      have hdiv1 : (X : ℝ) ^ ((1 : ℝ) / 4 - (1 : ℝ) / 100000) / (16 * Real.log (X : ℝ)) ≤
          ((L / H : ℕ) : ℝ) / Real.log (boxP2 X : ℝ) := by
        calc (X : ℝ) ^ ((1 : ℝ) / 4 - (1 : ℝ) / 100000) / (16 * Real.log (X : ℝ))
            = ((X : ℝ) ^ ((1 : ℝ) / 4 - (1 : ℝ) / 100000) / 16) / Real.log (X : ℝ) := by ring
          _ ≤ ((L / H : ℕ) : ℝ) / Real.log (X : ℝ) :=
              div_le_div_of_nonneg_right hLH_ge hlogX_pos.le
          _ ≤ ((L / H : ℕ) : ℝ) / Real.log (boxP2 X : ℝ) :=
              div_le_div_of_nonneg_left (Nat.cast_nonneg _) hlogP2_pos hlogP2_le_logX
      exact hpi_err_r.trans (mul_le_mul_of_nonneg_left hdiv1 (by norm_num))
    have hdiff_ge : (liMain Rj - liMain Lj) - 2 * C_pi * (X : ℝ) ^ ((25 : ℝ) / 128) ≤
        (primeCountAP 1 1 (Rj : ℝ) : ℝ) - (primeCountAP 1 1 (Lj : ℝ) : ℝ) := by
      have ha1 := (abs_le.mp h1).1
      have ha2 := (abs_le.mp h2).2
      have hc1 := mul_le_mul_of_nonneg_left hpow1 hCpi_pos.le
      have hc2 := mul_le_mul_of_nonneg_left hpow2 hCpi_pos.le
      linarith
    have hgoal_eq : ((9999 : ℝ) / 10000) * ((L / H : ℕ) : ℝ) / Real.log (boxP2 X : ℝ) =
        ((9999 : ℝ) / 10000) * (((L / H : ℕ) : ℝ) / Real.log (boxP2 X : ℝ)) := by ring
    have hnn : 0 ≤ ((L / H : ℕ) : ℝ) / Real.log (boxP2 X : ℝ) := by positivity
    linarith only [hli_ge, herr_le, hdiff_ge, hgoal_eq, hnn]
  have hz0_le_P1 : z₀ ≤ boxP1 X := by
    have hz_lt : (z₀ : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) / 8 := by
      have hX350 : (1 : ℝ) ≤ (X : ℝ) ^ ((3 : ℝ) / 50) := Real.one_le_rpow hX_ge1 (by norm_num)
      have hlogX_ge1 : (1 : ℝ) ≤ Real.log (X : ℝ) := by
        rw [Real.le_log_iff_exp_le hX_pos]
        have hX10 : (10 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 10 ≤ X)
        linarith only [Real.exp_one_lt_d9, hX10]
      have hlog30 : (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ 30 := one_le_pow₀ hlogX_ge1
      have h1 : (Real.log (X : ℝ)) ^ 30 ≤ (Real.log (X : ℝ) + 3) * (X : ℝ) ^ ((3 : ℝ) / 50) *
          (Real.log (X : ℝ)) ^ 60 := by
        have h60 : (Real.log (X : ℝ)) ^ 60 = (Real.log (X : ℝ)) ^ 30 * (Real.log (X : ℝ)) ^ 30 := by ring
        rw [h60]
        have ha : (1 : ℝ) ≤ (Real.log (X : ℝ) + 3) * (X : ℝ) ^ ((3 : ℝ) / 50) := by
          have : (1 : ℝ) ≤ Real.log (X : ℝ) + 3 := by linarith only [hlogX_ge1]
          nlinarith only [this, hX350]
        have hb : (Real.log (X : ℝ)) ^ 30 ≤ (Real.log (X : ℝ)) ^ 30 * (Real.log (X : ℝ)) ^ 30 := by
          nlinarith only [hlog30]
        nlinarith only [ha, hb, hlog30]
      have h2 : (X : ℝ) ^ ((1 : ℝ) / 4 - (1 : ℝ) / 100000) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) :=
        Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
      linarith only [hz0_le, h1, hbrun_err_r, h2]
    have hcast : (z₀ : ℝ) ≤ (boxP1 X : ℝ) := by
      have hle : ((boxP1 X - 1 : ℕ) : ℝ) ≤ (boxP1 X : ℝ) := by exact_mod_cast Nat.sub_le (boxP1 X) 1
      linarith only [hz_lt, hP1_ge, hle]
    exact_mod_cast hcast
  have hLH_pos : (0 : ℝ) < ((L / H : ℕ) : ℝ) := by
    have hpos : (0 : ℝ) < (X : ℝ) ^ ((1 : ℝ) / 4 - (1 : ℝ) / 100000) / 16 := by positivity
    linarith only [hpos, hLH_ge]
  have hL_pos : (0 : ℝ) < (L : ℝ) := by
    have hpos : (0 : ℝ) < (X : ℝ) ^ ((1 : ℝ) / 4) / 8 := by positivity
    linarith only [hpos, hL_ge]
  have hsubPrime_pos : (0 : ℝ) < ((subPrimes X H j).card : ℝ) := by
    have hlo_pos : 0 < ((9999 : ℝ) / 10000) * ((L / H : ℕ) : ℝ) / Real.log (boxP2 X : ℝ) := by
      positivity
    linarith only [hlo_pos, hsubPrime_lo]
  have hsubRough_pos : 0 < (subRoughs X z₀ H j).card := by
    have hsub := subPrimes_subset_subRoughs (H := H) (j := j) hX100k hz0_le_P1
    have h1 : 0 < (subPrimes X H j).card := by exact_mod_cast hsubPrime_pos
    exact lt_of_lt_of_le h1 (Finset.card_le_card hsub)
  unfold piecewiseWeight
  rw [ite_eq_right (by omega : (subRoughs X z₀ H j).card ≠ 0)]
  have hW_pos : 0 < allPrimesProd z₀ := allPrimesProd_pos z₀
  have h1 : ((9999 : ℝ) / 10000) / (((10002 : ℝ) / 10000) * Real.log (boxP2 X : ℝ) * allPrimesProd z₀) ≤
      ((subPrimes X H j).card : ℝ) / ((subRoughs X z₀ H j).card : ℝ) := by
    have hden_pos : 0 < ((10002 : ℝ) / 10000) * ((L / H : ℕ) : ℝ) * allPrimesProd z₀ := by positivity
    calc ((9999 : ℝ) / 10000) / (((10002 : ℝ) / 10000) * Real.log (boxP2 X : ℝ) * allPrimesProd z₀)
        = (((9999 : ℝ) / 10000) * ((L / H : ℕ) : ℝ) / Real.log (boxP2 X : ℝ)) /
            (((10002 : ℝ) / 10000) * ((L / H : ℕ) : ℝ) * allPrimesProd z₀) := by
          field_simp
      _ ≤ ((subPrimes X H j).card : ℝ) /
            (((10002 : ℝ) / 10000) * ((L / H : ℕ) : ℝ) * allPrimesProd z₀) :=
          div_le_div_of_nonneg_right hsubPrime_lo hden_pos.le
      _ ≤ ((subPrimes X H j).card : ℝ) / ((subRoughs X z₀ H j).card : ℝ) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by exact_mod_cast hsubRough_pos) hsubRough_hi
  have h2 : ((boxPrimes X).card : ℝ) / ((boxRoughs X z₀).card : ℝ) ≤
      ((10001 : ℝ) / 10000) / (((9999 : ℝ) / 10000) * Real.log ((boxP1 X - 1 : ℕ) : ℝ) * allPrimesProd z₀) := by
    have hden_pos : 0 < ((9999 : ℝ) / 10000) * (L : ℝ) * allPrimesProd z₀ := by positivity
    calc ((boxPrimes X).card : ℝ) / ((boxRoughs X z₀).card : ℝ)
        ≤ (((10001 : ℝ) / 10000) * (L : ℝ) / Real.log ((boxP1 X - 1 : ℕ) : ℝ)) /
            ((boxRoughs X z₀).card : ℝ) :=
          div_le_div_of_nonneg_right hboxPrimes_hi (Nat.cast_nonneg _)
      _ ≤ (((10001 : ℝ) / 10000) * (L : ℝ) / Real.log ((boxP1 X - 1 : ℕ) : ℝ)) /
            (((9999 : ℝ) / 10000) * (L : ℝ) * allPrimesProd z₀) :=
          div_le_div_of_nonneg_left (by positivity) hden_pos hboxRoughs_lo
      _ = ((10001 : ℝ) / 10000) /
            (((9999 : ℝ) / 10000) * Real.log ((boxP1 X - 1 : ℕ) : ℝ) * allPrimesProd z₀) := by
          field_simp
  have h3 := piecewise_ratio_arith hlogP1_pos hlogP2_pos hW_pos hlog_ratio
  exact (mul_le_mul_of_nonneg_left h2 (by norm_num)).trans (h3.trans h1)

/-- Reduction of the piecewise rough sequence sifted lower bound to the parameter-free
    lower bound on `boxRoughCount X z0`. -/
theorem boxRoughSeqPiecewise_sift_lower_of_roughCount
    (hrough : ∃ X₀ : ℕ, 100000 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      let z₀ := Nat.floor ((Real.log (X : ℝ)) ^ 30)
      ((881 : ℝ) / 1000) * sieveProd (Nat.sqrt X + 1) *
        ((boxK X : ℝ) * ((boxRoughs X z₀).card : ℝ)) ≤
        ∑ n ∈ siftSet X (Nat.sqrt X + 1), (boxRoughCount X z₀ n : ℝ)) :
    ∀ δ : ℝ, 0 < δ → δ ≤ (1 : ℝ) / 1000 →
      ∃ X₀ : ℕ, 100000 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
        let z₀ := Nat.floor ((Real.log (X : ℝ)) ^ 30)
        let H := Nat.floor ((X : ℝ) ^ (δ / 100))
        ((88 : ℝ) / 100) * sieveProd (Nat.sqrt X + 1) * boxMainTerm X ≤
          ∑ n ∈ siftSet X (Nat.sqrt X + 1), boxRoughSeqPiecewise X z₀ H n := by
  intro δ hδ_pos hδ_le
  obtain ⟨X_r, hX_r, hrough_bd⟩ := hrough
  obtain ⟨X_pw, hX_pw, hpw_bd⟩ := piecewiseWeight_ge_global_ratio δ hδ_pos hδ_le
  have hH_ev : ∀ᶠ x : ℝ in Filter.atTop, (1 : ℝ) ≤ x ^ (δ / 100) :=
    (tendsto_rpow_atTop (by linarith)).eventually_ge_atTop 1
  rcases Filter.eventually_atTop.mp hH_ev with ⟨X_h, hX_h⟩
  set X₀ := max (max X_r X_pw) (Nat.ceil X_h)
  refine ⟨X₀, le_trans hX_r (le_trans (le_max_left _ _) (le_max_left _ _)), fun X hX => ?_⟩
  have hX_ge_r : X_r ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hX_ge_pw : X_pw ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hX100k : 100000 ≤ X := le_trans hX_r hX_ge_r
  have hH1 : 1 ≤ Nat.floor ((X : ℝ) ^ (δ / 100)) :=
    Nat.le_floor (hX_h (X : ℝ) ((Nat.le_ceil X_h).trans (by exact_mod_cast le_trans (le_max_right _ _) hX)))
  dsimp only
  set z₀ := Nat.floor ((Real.log (X : ℝ)) ^ 30)
  set H := Nat.floor ((X : ℝ) ^ (δ / 100))
  obtain ⟨hrough_pos, hpw_j⟩ := hpw_bd X hX_ge_pw
  have hrc := hrough_bd X hX_ge_r
  dsimp only at hrc
  have hpt : ∀ n ∈ siftSet X (Nat.sqrt X + 1),
      ((999 : ℝ) / 1000) * (((boxPrimes X).card : ℝ) / ((boxRoughs X z₀).card : ℝ)) *
        (boxRoughCount X z₀ n : ℝ) ≤
      boxRoughSeqPiecewise X z₀ H n := by
    intro n _
    unfold boxRoughSeqPiecewise
    have hsum_eq : (boxRoughCount X z₀ n : ℝ) =
        ∑ j ∈ Finset.range H, (boxRoughCountOn X z₀ H j n : ℝ) := by
      exact_mod_cast (sum_boxRoughCountOn_eq_boxRoughCount (z₀ := z₀) (n := n) hX100k hH1).symm
    rw [hsum_eq, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    exact mul_le_mul_of_nonneg_right (hpw_j j hj) (Nat.cast_nonneg _)
  have hsum_ge : ((999 : ℝ) / 1000) * (((boxPrimes X).card : ℝ) / ((boxRoughs X z₀).card : ℝ)) *
      (∑ n ∈ siftSet X (Nat.sqrt X + 1), (boxRoughCount X z₀ n : ℝ)) ≤
      ∑ n ∈ siftSet X (Nat.sqrt X + 1), boxRoughSeqPiecewise X z₀ H n := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hpt
  have hrough_ne : ((boxRoughs X z₀).card : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hrough_pos)
  have hW_nn : 0 ≤ sieveProd (Nat.sqrt X + 1) := (sieveProd_pos _).le
  have hM_nn : 0 ≤ boxMainTerm X := by unfold boxMainTerm; positivity
  calc ((88 : ℝ) / 100) * sieveProd (Nat.sqrt X + 1) * boxMainTerm X
      ≤ ((999 : ℝ) / 1000) * ((881 : ℝ) / 1000) * sieveProd (Nat.sqrt X + 1) * boxMainTerm X := by
        have hconst : ((88 : ℝ) / 100) ≤ ((999 : ℝ) / 1000) * ((881 : ℝ) / 1000) := by norm_num
        nlinarith [mul_nonneg hW_nn hM_nn]
    _ = ((999 : ℝ) / 1000) * (((boxPrimes X).card : ℝ) / ((boxRoughs X z₀).card : ℝ)) *
          (((881 : ℝ) / 1000) * sieveProd (Nat.sqrt X + 1) *
            ((boxK X : ℝ) * ((boxRoughs X z₀).card : ℝ))) := by
        unfold boxMainTerm
        field_simp
    _ ≤ ((999 : ℝ) / 1000) * (((boxPrimes X).card : ℝ) / ((boxRoughs X z₀).card : ℝ)) *
          (∑ n ∈ siftSet X (Nat.sqrt X + 1), (boxRoughCount X z₀ n : ℝ)) :=
        mul_le_mul_of_nonneg_left hrc (by positivity)
    _ ≤ ∑ n ∈ siftSet X (Nat.sqrt X + 1), boxRoughSeqPiecewise X z₀ H n := hsum_ge

end PiecewiseWeightLowerBound

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4
