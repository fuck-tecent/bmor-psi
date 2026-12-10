import Mathlib
import Conjectures.Goldbach.CentralSieveUpper
import Conjectures.Goldbach.KcDeviationMultiplierSmallPrimeGrh.SieveBounds

-- Mean value bounds for powers of F_t and equation (181) for residue classes mod a.
-- Adapted from Karalis and Cleveland, Zenodo record 24943007 (CC BY 4.0),
-- Appendix O (equation 151) and Appendix S Part 2 (equation 181).

namespace KcMultSmallPrime

open Finset OAI.Problem337
open scoped BigOperators

noncomputable section

-- Elementary bound: (1 + x)^k <= 1 + (2^k - 1) * x for 0 <= x <= 1.
lemma one_add_pow_le (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (k : ℕ) :
    (1 + x) ^ k ≤ 1 + ((2 : ℝ) ^ k - 1) * x := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_succ]
    have h1x : 0 ≤ 1 + x := by linarith
    have hmul := mul_le_mul_of_nonneg_right ih h1x
    have hx2 : x ^ 2 ≤ x := by nlinarith
    have h2m : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    nlinarith

-- For prime p and k : N, (1 - 1/p)^(-k) <= 1 + 2^(k + 1) / p.
lemma inv_one_sub_pow_le_one_add {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ((1 - (p : ℝ)⁻¹)⁻¹) ^ k ≤ 1 + ((2 ^ (k + 1) : ℕ) : ℝ) / (p : ℝ) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have h1 : (1 - (p : ℝ)⁻¹)⁻¹ ≤ 1 + 2 / (p : ℝ) := by
    have hsub_pos : 0 < 1 - (p : ℝ)⁻¹ := by
      have : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      linarith
    have hinv : (1 - (p : ℝ)⁻¹)⁻¹ = (p : ℝ) / ((p : ℝ) - 1) := by
      field_simp [hp_pos.ne', (show (p : ℝ) - 1 ≠ 0 by linarith)]
    rw [hinv, div_le_iff₀ (by linarith : 0 < (p : ℝ) - 1)]
    have hmul : (1 + 2 / (p : ℝ)) * ((p : ℝ) - 1) = (p : ℝ) + 1 - 2 / (p : ℝ) := by
      field_simp [hp_pos.ne']
      ring
    have h2p : 2 / (p : ℝ) ≤ 1 := by
      rw [div_le_one hp_pos]
      linarith
    linarith
  have h0 : 0 ≤ (1 - (p : ℝ)⁻¹)⁻¹ := by
    have : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    positivity
  have h2 : ((1 - (p : ℝ)⁻¹)⁻¹) ^ k ≤ (1 + 2 / (p : ℝ)) ^ k :=
    pow_le_pow_left₀ h0 h1 k
  have h2p_le1 : 2 / (p : ℝ) ≤ 1 := by
    rw [div_le_one hp_pos]
    linarith
  have h3 := one_add_pow_le (2 / (p : ℝ)) (by positivity) h2p_le1 k
  have h4 : 1 + ((2 : ℝ) ^ k - 1) * (2 / (p : ℝ)) ≤ 1 + ((2 ^ (k + 1) : ℕ) : ℝ) / (p : ℝ) := by
    push_cast
    rw [pow_succ]
    have hdiv_nn : 0 ≤ 2 / (p : ℝ) := by positivity
    have heq : (2 : ℝ) ^ k * 2 / (p : ℝ) = (2 : ℝ) ^ k * (2 / (p : ℝ)) := by ring
    rw [heq]
    nlinarith
  exact h2.trans (h3.trans h4)

-- Divisor expansion: F_t(u)^sigma <= sum_{e | u, Squarefree e} C^(omega(e)) / e, C = 2^(t*sigma + 1).
theorem F_t_pow_le_sum_squarefree (t σ u : ℕ) (hu : 1 ≤ u) :
    (F_t t u) ^ σ ≤
      ∑ e ∈ u.divisors.filter Squarefree,
        (((2 ^ (t * σ + 1) : ℕ) : ℝ) ^ e.primeFactors.card) / (e : ℝ) := by
  classical
  let C : ℝ := ((2 ^ (t * σ + 1) : ℕ) : ℝ)
  have h1 : (F_t t u) ^ σ = ∏ p ∈ u.primeFactors, ((1 - (p : ℝ)⁻¹)⁻¹) ^ (t * σ) := by
    unfold F_t
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [← pow_mul]
  have h2 : (F_t t u) ^ σ ≤ ∏ p ∈ u.primeFactors, (1 + C / (p : ℝ)) := by
    rw [h1]
    apply Finset.prod_le_prod₀
    · intro p hp
      have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
      have : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
      positivity
    · intro p hp
      exact inv_one_sub_pow_le_one_add (Nat.prime_of_mem_primeFactors hp) (t * σ)
  rw [Finset.prod_one_add] at h2
  have hmap : u.divisors.filter Squarefree = u.primeFactors.powerset.image (fun s => ∏ p ∈ s, p) := by
    ext e
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_image, Finset.mem_powerset]
    constructor
    · rintro ⟨⟨heu, hu0⟩, hesq⟩
      exact ⟨e.primeFactors, Nat.primeFactors_mono heu hu0, Nat.prod_primeFactors_of_squarefree hesq⟩
    · rintro ⟨s, hs, rfl⟩
      have hsp : ∀ p ∈ s, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hs hp)
      have hdvd : (∏ p ∈ s, p) ∣ u := by
        have h1 : (∏ p ∈ s, p) ∣ (∏ p ∈ u.primeFactors, p) :=
          Finset.prod_dvd_prod_of_subset _ _ _ hs
        exact h1.trans (Nat.prod_primeFactors_dvd u)
      exact ⟨⟨hdvd, by omega⟩, squarefree_prod_primes s hsp⟩
  have hinj : Set.InjOn (fun s : Finset ℕ => ∏ p ∈ s, p) (u.primeFactors.powerset : Set (Finset ℕ)) := by
    intro s1 hs1 s2 hs2 heq
    have h1 : ∀ p ∈ s1, p.Prime := fun p hp =>
      Nat.prime_of_mem_primeFactors ((Finset.mem_powerset.mp hs1) hp)
    have h2 : ∀ p ∈ s2, p.Prime := fun p hp =>
      Nat.prime_of_mem_primeFactors ((Finset.mem_powerset.mp hs2) hp)
    exact (Nat.primeFactors_prod h1).symm.trans ((congrArg Nat.primeFactors heq).trans (Nat.primeFactors_prod h2))
  have hsum_eq : ∑ e ∈ u.divisors.filter Squarefree, C ^ e.primeFactors.card / (e : ℝ) =
      ∑ s ∈ u.primeFactors.powerset, ∏ p ∈ s, (C / (p : ℝ)) := by
    rw [hmap, Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hsp : ∀ p ∈ s, p.Prime := fun p hp =>
      Nat.prime_of_mem_primeFactors ((Finset.mem_powerset.mp hs) hp)
    rw [Nat.primeFactors_prod hsp, Nat.cast_prod, Finset.prod_div_distrib, Finset.prod_const]
  rw [hsum_eq]
  exact h2

-- General finite squarefree Euler product bound:
-- sum_{e in [1, N], Squarefree e} prod_{p | e} f(p) <= exp(sum_{p <= N, prime} f(p)).
theorem sum_squarefree_prod_le_exp (N : ℕ) (f : ℕ → ℝ) (hf : ∀ p, 0 ≤ f p) :
    ∑ e ∈ (Finset.Icc 1 N).filter Squarefree, (∏ p ∈ e.primeFactors, f p) ≤
      Real.exp (∑ p ∈ N.primesLE, f p) := by
  classical
  have hsub : (Finset.Icc 1 N).filter Squarefree ⊆
      N.primesLE.powerset.image (fun s => ∏ p ∈ s, p) := by
    intro e he
    rcases Finset.mem_filter.mp he with ⟨heI, hesq⟩
    rcases Finset.mem_Icc.mp heI with ⟨he1, heN⟩
    refine Finset.mem_image.mpr ⟨e.primeFactors, Finset.mem_powerset.mpr ?_,
      Nat.prod_primeFactors_of_squarefree hesq⟩
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpe : p ∣ e := Nat.dvd_of_mem_primeFactors hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd (by omega) hpe).trans heN, hpp⟩
  have hinj : Set.InjOn (fun s : Finset ℕ => ∏ p ∈ s, p) (N.primesLE.powerset : Set (Finset ℕ)) := by
    intro s1 hs1 s2 hs2 heq
    have h1 : ∀ p ∈ s1, p.Prime := fun p hp =>
      Nat.prime_of_mem_primesLE ((Finset.mem_powerset.mp hs1) hp)
    have h2 : ∀ p ∈ s2, p.Prime := fun p hp =>
      Nat.prime_of_mem_primesLE ((Finset.mem_powerset.mp hs2) hp)
    exact (Nat.primeFactors_prod h1).symm.trans ((congrArg Nat.primeFactors heq).trans (Nat.primeFactors_prod h2))
  have h1 : ∑ e ∈ (Finset.Icc 1 N).filter Squarefree, (∏ p ∈ e.primeFactors, f p) ≤
      ∑ e ∈ N.primesLE.powerset.image (fun s => ∏ p ∈ s, p), (∏ p ∈ e.primeFactors, f p) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ =>
      Finset.prod_nonneg fun p _ => hf p
  have h2 : ∑ e ∈ N.primesLE.powerset.image (fun s => ∏ p ∈ s, p), (∏ p ∈ e.primeFactors, f p) =
      ∏ p ∈ N.primesLE, (1 + f p) := by
    rw [Finset.sum_image hinj, Finset.prod_one_add]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hsp : ∀ p ∈ s, p.Prime := fun p hp =>
      Nat.prime_of_mem_primesLE ((Finset.mem_powerset.mp hs) hp)
    rw [Nat.primeFactors_prod hsp]
  have h3 : ∏ p ∈ N.primesLE, (1 + f p) ≤ Real.exp (∑ p ∈ N.primesLE, f p) := by
    rw [Real.exp_sum]
    apply Finset.prod_le_prod₀
    · intro p _
      linarith [hf p]
    · intro p _
      linarith [Real.add_one_le_exp (f p)]
  exact h1.trans (h2.le.trans h3)

-- Telescoping bound: sum_{k in Icc 2 N} 1 / (k * (k - 1)) <= 1.
lemma sum_inv_mul_pred_le_one (N : ℕ) :
    ∑ k ∈ Finset.Icc 2 N, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) ≤ 1 := by
  induction N with
  | zero => simp
  | succ m ih =>
    by_cases hm : m < 1
    · have : Finset.Icc 2 (m + 1) = ∅ := by
        ext k; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
      rw [this]; simp
    · have hrec : ∀ n : ℕ, 1 ≤ n →
          ∑ k ∈ Finset.Icc 2 n, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) = 1 - 1 / (n : ℝ) := by
        intro n hn
        induction n with
        | zero => omega
        | succ r ihr =>
          by_cases hr : r = 0
          · subst hr; simp
          · have hr1 : 1 ≤ r := by omega
            have hsplit : Finset.Icc 2 (r + 1) = insert (r + 1) (Finset.Icc 2 r) := by
              ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            have hnot : r + 1 ∉ Finset.Icc 2 r := by simp
            rw [hsplit, Finset.sum_insert hnot, ihr hr1]
            have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
            push_cast
            field_simp [hrR.ne', (show (r : ℝ) + 1 ≠ 0 by linarith)]
            ring
      rw [hrec (m + 1) (by omega)]
      have hpos : (0 : ℝ) ≤ 1 / ((m + 1 : ℕ) : ℝ) := by positivity
      linarith

lemma sum_primes_inv_mul_pred_le_one (N : ℕ) :
    ∑ p ∈ N.primesLE, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 1 := by
  have hsub : N.primesLE ⊆ Finset.Icc 2 N := by
    intro p hp
    rcases Nat.mem_primesLE.mp hp with ⟨hpN, hpp⟩
    exact Finset.mem_Icc.mpr ⟨hpp.two_le, hpN⟩
  have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun k hk _ => by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hden : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) := by nlinarith
    exact div_nonneg zero_le_one hden
  exact h1.trans (sum_inv_mul_pred_le_one N)

lemma sum_primes_inv_sq_le_one (N : ℕ) :
    ∑ p ∈ N.primesLE, (1 : ℝ) / ((p : ℝ) ^ 2) ≤ 1 := by
  have h1 : ∑ p ∈ N.primesLE, (1 : ℝ) / ((p : ℝ) ^ 2) ≤
      ∑ p ∈ N.primesLE, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
    refine Finset.sum_le_sum fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le
    exact one_div_le_one_div_of_le (by nlinarith) (by nlinarith)
  exact h1.trans (sum_primes_inv_mul_pred_le_one N)

-- Telescoping bound: sum_{p in N.primesLE} 1 / (p * sqrt p) <= 2.
lemma sum_primes_inv_three_halves_le_two (N : ℕ) :
    ∑ p ∈ N.primesLE, (1 : ℝ) / ((p : ℝ) * Real.sqrt (p : ℝ)) ≤ 2 := by
  have hsub : N.primesLE ⊆ Finset.Icc 2 N := by
    intro p hp
    rcases Nat.mem_primesLE.mp hp with ⟨hpN, hpp⟩
    exact Finset.mem_Icc.mpr ⟨hpp.two_le, hpN⟩
  have h1 : ∑ p ∈ N.primesLE, (1 : ℝ) / ((p : ℝ) * Real.sqrt (p : ℝ)) ≤
      ∑ k ∈ Finset.Icc 2 N, (1 : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ)) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => by positivity
  have h2 : ∑ k ∈ Finset.Icc 2 N, (1 : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ)) ≤
      ∑ k ∈ Finset.Icc 2 N, (2 / Real.sqrt ((k : ℝ) - 1) - 2 / Real.sqrt (k : ℝ)) := by
    refine Finset.sum_le_sum fun k hk => ?_
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hsk : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr (by linarith)
    have hsk1 : 0 < Real.sqrt ((k : ℝ) - 1) := Real.sqrt_pos.mpr (by linarith)
    have hsk1_le : Real.sqrt ((k : ℝ) - 1) ≤ Real.sqrt (k : ℝ) := Real.sqrt_le_sqrt (by linarith)
    have hdiff : Real.sqrt (k : ℝ) ^ 2 - Real.sqrt ((k : ℝ) - 1) ^ 2 = 1 := by
      rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
      ring
    have hrhs : 2 / Real.sqrt ((k : ℝ) - 1) - 2 / Real.sqrt (k : ℝ) =
        2 / (Real.sqrt ((k : ℝ) - 1) * Real.sqrt (k : ℝ) * (Real.sqrt (k : ℝ) + Real.sqrt ((k : ℝ) - 1))) := by
      have hsum_pos : 0 < Real.sqrt (k : ℝ) + Real.sqrt ((k : ℝ) - 1) := by linarith
      field_simp [hsk.ne', hsk1.ne', hsum_pos.ne']
      nlinarith [hdiff]
    rw [hrhs]
    have hden_le : Real.sqrt ((k : ℝ) - 1) * Real.sqrt (k : ℝ) *
        (Real.sqrt (k : ℝ) + Real.sqrt ((k : ℝ) - 1)) ≤ 2 * ((k : ℝ) * Real.sqrt (k : ℝ)) := by
      have hsq : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) := Real.mul_self_sqrt (by linarith)
      have hprod1 : Real.sqrt ((k : ℝ) - 1) * Real.sqrt (k : ℝ) ≤ (k : ℝ) := by
        nlinarith [mul_le_mul_of_nonneg_right hsk1_le hsk.le]
      have hsum_le : Real.sqrt (k : ℝ) + Real.sqrt ((k : ℝ) - 1) ≤ 2 * Real.sqrt (k : ℝ) := by linarith
      nlinarith [mul_le_mul hprod1 hsum_le (by positivity) (by positivity)]
    have hden_pos : 0 < Real.sqrt ((k : ℝ) - 1) * Real.sqrt (k : ℝ) *
        (Real.sqrt (k : ℝ) + Real.sqrt ((k : ℝ) - 1)) := by positivity
    rw [div_le_div_iff₀ (by positivity) hden_pos]
    linarith
  have h3 : ∑ k ∈ Finset.Icc 2 N, (2 / Real.sqrt ((k : ℝ) - 1) - 2 / Real.sqrt (k : ℝ)) ≤ 2 := by
    by_cases hN : N < 1
    · have : Finset.Icc 2 N = ∅ := by
        ext k; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
      rw [this]; simp
    · have htel : ∀ n : ℕ, 1 ≤ n →
          ∑ k ∈ Finset.Icc 2 n, (2 / Real.sqrt ((k : ℝ) - 1) - 2 / Real.sqrt (k : ℝ)) =
            2 - 2 / Real.sqrt (n : ℝ) := by
        intro n hn
        induction n with
        | zero => omega
        | succ r ihr =>
          by_cases hr : r = 0
          · subst hr; simp
          · have hr1 : 1 ≤ r := by omega
            have hsplit : Finset.Icc 2 (r + 1) = insert (r + 1) (Finset.Icc 2 r) := by
              ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            have hnot : r + 1 ∉ Finset.Icc 2 r := by simp
            rw [hsplit, Finset.sum_insert hnot, ihr hr1]
            push_cast
            rw [add_sub_cancel_right]
            ring
      rw [htel N (by omega)]
      have hnn : 0 ≤ 2 / Real.sqrt (N : ℝ) := by positivity
      linarith
  exact h1.trans (h2.trans h3)

-- Four squarefree sum corollaries from sum_squarefree_prod_le_exp.
lemma sum_squarefree_div_sq_le (N : ℕ) (C : ℝ) (hC : 0 ≤ C) :
    ∑ e ∈ (Finset.Icc 1 N).filter Squarefree, (C ^ e.primeFactors.card) / ((e : ℝ) ^ 2) ≤
      Real.exp C := by
  have heq : ∑ e ∈ (Finset.Icc 1 N).filter Squarefree, (C ^ e.primeFactors.card) / ((e : ℝ) ^ 2) =
      ∑ e ∈ (Finset.Icc 1 N).filter Squarefree, ∏ p ∈ e.primeFactors, (C / ((p : ℝ) ^ 2)) := by
    refine Finset.sum_congr rfl fun e he => ?_
    have hsq : Squarefree e := (Finset.mem_filter.mp he).2
    have hprod : (e : ℝ) = ∏ p ∈ e.primeFactors, (p : ℝ) := by
      conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsq]
      rw [Nat.cast_prod]
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.prod_pow, ← hprod]
  rw [heq]
  have h1 := sum_squarefree_prod_le_exp N (fun p => C / ((p : ℝ) ^ 2)) (fun _ => by positivity)
  have h2 : ∑ p ∈ N.primesLE, C / ((p : ℝ) ^ 2) ≤ C := by
    have hrew : ∑ p ∈ N.primesLE, C / ((p : ℝ) ^ 2) =
        C * ∑ p ∈ N.primesLE, (1 : ℝ) / ((p : ℝ) ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => by ring
    rw [hrew]
    nlinarith [sum_primes_inv_sq_le_one N]
  exact h1.trans (Real.exp_le_exp.mpr h2)

lemma sum_squarefree_div_mul_totient_le (N : ℕ) (C : ℝ) (hC : 0 ≤ C) :
    ∑ e ∈ (Finset.Icc 1 N).filter Squarefree,
        (C ^ e.primeFactors.card) / ((e : ℝ) * (Nat.totient e : ℝ)) ≤
      Real.exp C := by
  have heq : ∑ e ∈ (Finset.Icc 1 N).filter Squarefree,
        (C ^ e.primeFactors.card) / ((e : ℝ) * (Nat.totient e : ℝ)) =
      ∑ e ∈ (Finset.Icc 1 N).filter Squarefree,
        ∏ p ∈ e.primeFactors, (C / ((p : ℝ) * ((p : ℝ) - 1))) := by
    refine Finset.sum_congr rfl fun e he => ?_
    rcases Finset.mem_filter.mp he with ⟨heI, hsq⟩
    have he1 : 1 ≤ e := (Finset.mem_Icc.mp heI).1
    have hprod : (e : ℝ) = ∏ p ∈ e.primeFactors, (p : ℝ) := by
      conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsq]
      rw [Nat.cast_prod]
    have hphi : (Nat.totient e : ℝ) = ∏ p ∈ e.primeFactors, ((p : ℝ) - 1) := by
      have htd := totient_div_eq_prod he1
      have hene : (e : ℝ) ≠ 0 := by exact_mod_cast (show e ≠ 0 by omega)
      have h1 : (Nat.totient e : ℝ) = (e : ℝ) * ∏ p ∈ e.primeFactors, (1 - (p : ℝ)⁻¹) := by
        rw [← htd, mul_div_cancel₀ _ hene]
      rw [h1, hprod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
      field_simp [hp0]
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.prod_mul_distrib, ← hprod, ← hphi]
  rw [heq]
  have h1 := sum_squarefree_prod_le_exp N (fun p => C / ((p : ℝ) * ((p : ℝ) - 1))) (fun p => by
    by_cases hp : p = 0
    · simp [hp]
    · have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 1 ≤ p by omega)
      have hden : 0 ≤ (p : ℝ) * ((p : ℝ) - 1) := by nlinarith
      exact div_nonneg hC hden)
  have h2 : ∑ p ∈ N.primesLE, C / ((p : ℝ) * ((p : ℝ) - 1)) ≤ C := by
    have hrew : ∑ p ∈ N.primesLE, C / ((p : ℝ) * ((p : ℝ) - 1)) =
        C * ∑ p ∈ N.primesLE, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => by ring
    rw [hrew]
    nlinarith [sum_primes_inv_mul_pred_le_one N]
  exact h1.trans (Real.exp_le_exp.mpr h2)

lemma sum_squarefree_div_three_halves_le (N : ℕ) (C : ℝ) (hC : 0 ≤ C) :
    ∑ e ∈ (Finset.Icc 1 N).filter Squarefree,
        (C ^ e.primeFactors.card) / ((e : ℝ) * Real.sqrt (e : ℝ)) ≤
      Real.exp (2 * C) := by
  have heq : ∑ e ∈ (Finset.Icc 1 N).filter Squarefree,
        (C ^ e.primeFactors.card) / ((e : ℝ) * Real.sqrt (e : ℝ)) =
      ∑ e ∈ (Finset.Icc 1 N).filter Squarefree,
        ∏ p ∈ e.primeFactors, (C / ((p : ℝ) * Real.sqrt (p : ℝ))) := by
    refine Finset.sum_congr rfl fun e he => ?_
    have hsq : Squarefree e := (Finset.mem_filter.mp he).2
    have hprod : (e : ℝ) = ∏ p ∈ e.primeFactors, (p : ℝ) := by
      conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsq]
      rw [Nat.cast_prod]
    have hsqrt_prod : Real.sqrt (e : ℝ) = ∏ p ∈ e.primeFactors, Real.sqrt (p : ℝ) := by
      rw [hprod]
      exact Real.sqrt_prod _ fun p _ => Nat.cast_nonneg p
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.prod_mul_distrib, ← hprod, ← hsqrt_prod]
  rw [heq]
  have h1 := sum_squarefree_prod_le_exp N (fun p => C / ((p : ℝ) * Real.sqrt (p : ℝ)))
    (fun _ => by positivity)
  have h2 : ∑ p ∈ N.primesLE, C / ((p : ℝ) * Real.sqrt (p : ℝ)) ≤ 2 * C := by
    have hrew : ∑ p ∈ N.primesLE, C / ((p : ℝ) * Real.sqrt (p : ℝ)) =
        C * ∑ p ∈ N.primesLE, (1 : ℝ) / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => by ring
    rw [hrew]
    nlinarith [sum_primes_inv_three_halves_le_two N]
  exact h1.trans (Real.exp_le_exp.mpr h2)

lemma real_sum_biUnion_le {α β : Type*} [DecidableEq β] (s : Finset α) (t : α → Finset β)
    (f : β → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert has]
    have hu := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    have hnn : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, f x := Finset.sum_nonneg fun x _ => hf x
    linarith

-- Double-exponential dyadic Mertens upper bound from CentralSelberg.weighted_harmonic:
-- sum_{p <= M, prime} 1/p <= 8 * log(log M) + 15 for M >= 3.
lemma sum_primes_inv_le_loglog (M : ℕ) (hM : 3 ≤ M) :
    ∑ p ∈ M.primesLE, (1 : ℝ) / (p : ℝ) ≤ 8 * Real.log (Real.log (M : ℝ)) + 15 := by
  -- Double-exponential blocks B k = 2 ^ (2 ^ k).
  let B : ℕ → ℕ := fun k => 2 ^ (2 ^ k)
  -- Each block (B k, B (k + 1)] contributes at most 4.
  have hblock : ∀ k : ℕ,
      ∑ p ∈ (B (k + 1)).primesLE.filter (fun p => B k < p), (1 : ℝ) / (p : ℝ) ≤ 4 := by
    intro k
    have hBk_pos : (0 : ℝ) < (B k : ℝ) := by dsimp [B]; positivity
    have hlogBk : Real.log (B k : ℝ) = ((2 ^ k : ℕ) : ℝ) * Real.log 2 := by
      dsimp [B]; rw [Nat.cast_pow, Real.log_pow]; norm_num
    have hlogBk1 : Real.log (B (k + 1) : ℝ) = 2 * Real.log (B k : ℝ) := by
      rw [hlogBk]
      dsimp [B]
      rw [Nat.cast_pow, Real.log_pow, pow_succ, Nat.cast_mul]
      push_cast
      ring
    have hlogBk_pos : 0 < Real.log (B k : ℝ) := by
      rw [hlogBk]
      exact mul_pos (by positivity) (Real.log_pos (by norm_num))
    have hterm : ∀ p ∈ (B (k + 1)).primesLE.filter (fun p => B k < p),
        (1 : ℝ) / (p : ℝ) ≤ (Real.log (p : ℝ) / (p : ℝ)) / Real.log (B k : ℝ) := by
      intro p hp
      have hgt : B k < p := (Finset.mem_filter.mp hp).2
      have hlogp : Real.log (B k : ℝ) ≤ Real.log (p : ℝ) :=
        Real.log_le_log hBk_pos (by exact_mod_cast hgt.le)
      rw [le_div_iff₀ hlogBk_pos]
      have hmul : (1 : ℝ) / (p : ℝ) * Real.log (B k : ℝ) ≤ (1 : ℝ) / (p : ℝ) * Real.log (p : ℝ) :=
        mul_le_mul_of_nonneg_left hlogp (by positivity)
      linarith [show (1 : ℝ) / (p : ℝ) * Real.log (p : ℝ) = Real.log (p : ℝ) / (p : ℝ) by ring]
    have hsum1 := Finset.sum_le_sum hterm
    rw [← Finset.sum_div] at hsum1
    have hsub : ∑ p ∈ (B (k + 1)).primesLE.filter (fun p => B k < p), Real.log (p : ℝ) / (p : ℝ) ≤
        ∑ p ∈ (B (k + 1)).primesLE, Real.log (p : ℝ) / (p : ℝ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro p hp _
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le))
        (Nat.cast_nonneg p)
    have hwh := CentralSelberg.weighted_harmonic (B (k + 1)) (by dsimp [B]; exact Nat.one_le_pow _ _ (by omega))
    have hcomb : (∑ p ∈ (B (k + 1)).primesLE.filter (fun p => B k < p), Real.log (p : ℝ) / (p : ℝ)) /
        Real.log (B k : ℝ) ≤ (2 * Real.log (B (k + 1) : ℝ)) / Real.log (B k : ℝ) :=
      div_le_div_of_nonneg_right (hsub.trans hwh) hlogBk_pos.le
    rw [hlogBk1] at hcomb
    have hfour : (2 * (2 * Real.log (B k : ℝ))) / Real.log (B k : ℝ) = 4 := by
      field_simp [hlogBk_pos.ne']
      ring
    linarith
  -- Choose K = Nat.log 2 (Nat.log 2 M + 1) + 1 so M <= B K.
  let K : ℕ := Nat.log 2 (Nat.log 2 M + 1) + 1
  have hM_le_BK : M ≤ B K := by
    dsimp [B, K]
    have h1 : Nat.log 2 M + 1 < 2 ^ (Nat.log 2 (Nat.log 2 M + 1) + 1) :=
      Nat.lt_pow_succ_log_self (by norm_num) (Nat.log 2 M + 1)
    have h2 : M < 2 ^ (Nat.log 2 M + 1) := Nat.lt_pow_succ_log_self (by norm_num) M
    exact h2.le.trans (Nat.pow_le_pow_right (by norm_num) h1.le)
  -- Cover M.primesLE by {2} and the K blocks (B k, B (k+1)] for k < K.
  have hcov : M.primesLE ⊆
      ({2} : Finset ℕ) ∪ (Finset.range K).biUnion (fun k => (B (k + 1)).primesLE.filter (fun p => B k < p)) := by
    intro p hp
    rcases Nat.mem_primesLE.mp hp with ⟨hpM, hpp⟩
    by_cases hp2 : p ≤ 2
    · have : p = 2 := le_antisymm hp2 hpp.two_le
      subst this
      exact Finset.mem_union_left _ (Finset.mem_singleton_self 2)
    · apply Finset.mem_union_right
      have hgt2 : B 0 < p := by dsimp [B]; omega
      have hleBK : p ≤ B K := hpM.trans hM_le_BK
      -- Find largest k < K with B k < p (i.e. least k < K with p <= B (k + 1)).
      have hex : ∃ k, k < K ∧ B k < p ∧ p ≤ B (k + 1) := by
        have hstep : ∀ n : ℕ, B 0 < p → p ≤ B n → ∃ k < n, B k < p ∧ p ≤ B (k + 1) := by
          intro n
          induction n with
          | zero => intro h1 h2; omega
          | succ r ih =>
            intro h1 h2
            by_cases hpr : p ≤ B r
            · obtain ⟨k, hkr, hk1, hk2⟩ := ih h1 hpr
              exact ⟨k, by omega, hk1, hk2⟩
            · exact ⟨r, Nat.lt_succ_self r, by omega, h2⟩
        exact hstep K hgt2 hleBK
      obtain ⟨k, hkK, hk1, hk2⟩ := hex
      refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hkK, ?_⟩
      exact Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hk2, hpp⟩, hk1⟩
  have hsum_cov : ∑ p ∈ M.primesLE, (1 : ℝ) / (p : ℝ) ≤ 1 / 2 + 4 * (K : ℝ) := by
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hcov (f := fun p : ℕ => (1 : ℝ) / (p : ℝ))
      (fun _ _ _ => by positivity)
    have h2 : ∑ p ∈ ({2} : Finset ℕ) ∪
          (Finset.range K).biUnion (fun k => (B (k + 1)).primesLE.filter (fun p => B k < p)),
          (1 : ℝ) / (p : ℝ) ≤
        (1 : ℝ) / 2 +
          ∑ k ∈ Finset.range K,
            ∑ p ∈ (B (k + 1)).primesLE.filter (fun p => B k < p), (1 : ℝ) / (p : ℝ) := by
      have hu_eq := Finset.sum_union_inter (s₁ := ({2} : Finset ℕ))
        (s₂ := (Finset.range K).biUnion (fun k => (B (k + 1)).primesLE.filter (fun p => B k < p)))
        (f := fun p => (1 : ℝ) / (p : ℝ))
      have hinter_nn : 0 ≤ ∑ p ∈ ({2} : Finset ℕ) ∩
          (Finset.range K).biUnion (fun k => (B (k + 1)).primesLE.filter (fun p => B k < p)),
          (1 : ℝ) / (p : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
      have hb := real_sum_biUnion_le (Finset.range K)
        (fun k => (B (k + 1)).primesLE.filter (fun p => B k < p))
        (fun p => (1 : ℝ) / (p : ℝ)) (fun _ => by positivity)
      simp only [Finset.sum_singleton, Nat.cast_ofNat] at hu_eq
      linarith
    have h3 : ∑ k ∈ Finset.range K,
          ∑ p ∈ (B (k + 1)).primesLE.filter (fun p => B k < p), (1 : ℝ) / (p : ℝ) ≤ 4 * (K : ℝ) := by
      calc _ ≤ ∑ _k ∈ Finset.range K, (4 : ℝ) := Finset.sum_le_sum fun k _ => hblock k
        _ = 4 * (K : ℝ) := by simp [mul_comm]
    linarith
  -- Bound K <= 2 * log(log M) + 3.5.
  have hK_bound : (K : ℝ) ≤ 2 * Real.log (Real.log (M : ℝ)) + 3.5 := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have := Real.log_two_gt_d9
      linarith
    have hM_ge3 : (3 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hlogM_gt1 : 1 < Real.log (M : ℝ) := by
      have hexp : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      have := Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le hexp hM_ge3)
      rwa [Real.log_exp] at this
    -- 2^(Nat.log 2 M) <= M => (Nat.log 2 M) * log 2 <= log M => Nat.log 2 M <= 2 * log M.
    have hlogM_nat : (Nat.log 2 M : ℝ) ≤ 2 * Real.log (M : ℝ) := by
      have hpow : (2 : ℕ) ^ (Nat.log 2 M) ≤ M := Nat.pow_log_le_self 2 (by omega)
      have hpowR : ((2 : ℝ) ^ (Nat.log 2 M)) ≤ (M : ℝ) := by exact_mod_cast hpow
      have hlg := Real.log_le_log (by positivity) hpowR
      rw [Real.log_pow] at hlg
      nlinarith
    have harg_le : ((Nat.log 2 M + 1 : ℕ) : ℝ) ≤ 3 * Real.log (M : ℝ) := by
      push_cast
      linarith
    -- 2^(K - 1) <= Nat.log 2 M + 1 <= 3 * log M.
    have hK_pow : (2 : ℝ) ^ (K - 1) ≤ 3 * Real.log (M : ℝ) := by
      have h1 : (2 : ℕ) ^ (Nat.log 2 (Nat.log 2 M + 1)) ≤ Nat.log 2 M + 1 :=
        Nat.pow_log_le_self 2 (by omega)
      have h2 : K - 1 = Nat.log 2 (Nat.log 2 M + 1) := rfl
      rw [h2]
      exact (by exact_mod_cast h1 : (2 : ℝ) ^ (Nat.log 2 (Nat.log 2 M + 1)) ≤
        ((Nat.log 2 M + 1 : ℕ) : ℝ)).trans harg_le
    have hlg2 := Real.log_le_log (by positivity) hK_pow
    rw [Real.log_pow, Real.log_mul (by norm_num) (by linarith)] at hlg2
    have hlog3 : Real.log 3 ≤ 1.2 := by
      have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)
      have h2 : Real.log 2 ≤ 0.7 := Real.log_two_lt_d9.le.trans (by norm_num)
      have h3 : Real.log 3 = Real.log (3 / 2) + Real.log 2 := by
        rw [← Real.log_mul (by norm_num) (by norm_num)]
        norm_num
      linarith
    have hK_sub : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
      dsimp [K]; push_cast; ring
    rw [hK_sub] at hlg2
    have hloglog_nn : 0 ≤ Real.log (Real.log (M : ℝ)) := Real.log_nonneg hlogM_gt1.le
    -- ((K : R) - 1) * (1/2) <= ((K : R) - 1) * log 2 <= log 3 + log(log M) <= 1.2 + log(log M)
    have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by dsimp [K]; push_cast; linarith
    have hhalf : ((K : ℝ) - 1) * (1 / 2) ≤ ((K : ℝ) - 1) * Real.log 2 :=
      mul_le_mul_of_nonneg_left hlog2_ge (by linarith)
    linarith
  linarith

lemma sum_squarefree_div_le (M : ℕ) (hM : 3 ≤ M) (C : ℕ) :
    ∑ e ∈ (Finset.Icc 1 M).filter Squarefree, (((C : ℝ) ^ e.primeFactors.card) / (e : ℝ)) ≤
      Real.exp (15 * (C : ℝ)) * (Real.log (M : ℝ)) ^ (8 * C) := by
  have heq : ∑ e ∈ (Finset.Icc 1 M).filter Squarefree, (((C : ℝ) ^ e.primeFactors.card) / (e : ℝ)) =
      ∑ e ∈ (Finset.Icc 1 M).filter Squarefree, ∏ p ∈ e.primeFactors, ((C : ℝ) / (p : ℝ)) := by
    refine Finset.sum_congr rfl fun e he => ?_
    have hsq : Squarefree e := (Finset.mem_filter.mp he).2
    have hprod : (e : ℝ) = ∏ p ∈ e.primeFactors, (p : ℝ) := by
      conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsq]
      rw [Nat.cast_prod]
    rw [Finset.prod_div_distrib, Finset.prod_const, ← hprod]
  rw [heq]
  have h1 := sum_squarefree_prod_le_exp M (fun p => (C : ℝ) / (p : ℝ)) (fun _ => by positivity)
  have h2 : ∑ p ∈ M.primesLE, (C : ℝ) / (p : ℝ) ≤
      (C : ℝ) * (8 * Real.log (Real.log (M : ℝ)) + 15) := by
    have hrew : ∑ p ∈ M.primesLE, (C : ℝ) / (p : ℝ) =
        (C : ℝ) * ∑ p ∈ M.primesLE, (1 : ℝ) / (p : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => by ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_left (sum_primes_inv_le_loglog M hM) (Nat.cast_nonneg C)
  have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < M by omega))
  have h3 : Real.exp ((C : ℝ) * (8 * Real.log (Real.log (M : ℝ)) + 15)) =
      Real.exp (15 * (C : ℝ)) * (Real.log (M : ℝ)) ^ (8 * C) := by
    have hex : (C : ℝ) * (8 * Real.log (Real.log (M : ℝ)) + 15) =
        15 * (C : ℝ) + ((8 * C : ℕ) : ℝ) * Real.log (Real.log (M : ℝ)) := by
      push_cast; ring
    rw [hex, Real.exp_add, Real.exp_nat_mul, Real.exp_log hlogM_pos]
  exact h1.trans ((Real.exp_le_exp.mpr h2).trans h3.le)

-- Mean value of F_t(d)^sigma over 1 <= d <= N (equation 151 second part).
theorem sum_F_t_pow_le (t σ N : ℕ) :
    ∑ d ∈ Finset.Icc 1 N, (F_t t d) ^ σ ≤
      Real.exp ((2 ^ (t * σ + 1) : ℕ) : ℝ) * (N : ℝ) := by
  classical
  let C : ℝ := ((2 ^ (t * σ + 1) : ℕ) : ℝ)
  have hstep1 : ∑ d ∈ Finset.Icc 1 N, (F_t t d) ^ σ ≤
      ∑ d ∈ Finset.Icc 1 N,
        ∑ e ∈ (Finset.Icc 1 N).filter Squarefree,
          if e ∣ d then C ^ e.primeFactors.card / (e : ℝ) else 0 := by
    refine Finset.sum_le_sum fun d hd => ?_
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hdN : d ≤ N := (Finset.mem_Icc.mp hd).2
    refine (F_t_pow_le_sum_squarefree t σ d hd1).trans ?_
    rw [← Finset.sum_filter]
    have heq : ((Finset.Icc 1 N).filter Squarefree).filter (fun e => e ∣ d) =
        d.divisors.filter Squarefree := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨⟨_, _⟩, hsq⟩, hed⟩
        exact ⟨⟨hed, by omega⟩, hsq⟩
      · rintro ⟨⟨hed, _⟩, hsq⟩
        have he1 : 1 ≤ e := Nat.pos_of_dvd_of_pos hed (by omega)
        have heN : e ≤ N := (Nat.le_of_dvd (by omega) hed).trans hdN
        exact ⟨⟨⟨he1, heN⟩, hsq⟩, hed⟩
    rw [heq]
  rw [Finset.sum_comm] at hstep1
  have hstep2 : ∑ e ∈ (Finset.Icc 1 N).filter Squarefree,
        ∑ d ∈ Finset.Icc 1 N, (if e ∣ d then C ^ e.primeFactors.card / (e : ℝ) else 0) ≤
      (N : ℝ) * ∑ e ∈ (Finset.Icc 1 N).filter Squarefree, C ^ e.primeFactors.card / ((e : ℝ) ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun e he => ?_
    have he1 : 1 ≤ e := (Finset.mem_Icc.mp (Finset.mem_filter.mp he).1).1
    have heR : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he1
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hIcc_eq : Finset.Icc 1 N = Finset.Ioc 0 N := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
    rw [hIcc_eq, Nat.Ioc_filter_dvd_card_eq_div]
    have hdiv : ((N / e : ℕ) : ℝ) ≤ (N : ℝ) / (e : ℝ) := Nat.cast_div_le
    have hnn : 0 ≤ C ^ e.primeFactors.card / (e : ℝ) := by positivity
    calc ((N / e : ℕ) : ℝ) * (C ^ e.primeFactors.card / (e : ℝ))
        ≤ ((N : ℝ) / (e : ℝ)) * (C ^ e.primeFactors.card / (e : ℝ)) :=
          mul_le_mul_of_nonneg_right hdiv hnn
      _ = (N : ℝ) * (C ^ e.primeFactors.card / ((e : ℝ) ^ 2)) := by ring
  have hstep3 := sum_squarefree_div_sq_le N C (by positivity)
  have hstep4 : (N : ℝ) * ∑ e ∈ (Finset.Icc 1 N).filter Squarefree,
        C ^ e.primeFactors.card / ((e : ℝ) ^ 2) ≤ (N : ℝ) * Real.exp C :=
    mul_le_mul_of_nonneg_left hstep3 (Nat.cast_nonneg N)
  linarith [hstep1.trans (hstep2.trans hstep4)]

-- Supermultiplicativity of Euler totient: phi(a) * phi(e) <= phi(a * e).
lemma totient_mul_ge (a e : ℕ) (ha : 1 ≤ a) (he : 1 ≤ e) :
    Nat.totient a * Nat.totient e ≤ Nat.totient (a * e) := by
  have hae : 1 ≤ a * e := Nat.mul_pos ha he
  have h1 := totient_div_eq_prod ha
  have h2 := totient_div_eq_prod he
  have h3 := totient_div_eq_prod hae
  have hpf : (a * e).primeFactors = a.primeFactors ∪ e.primeFactors :=
    Nat.primeFactors_mul (by omega) (by omega)
  have hprod_le : (∏ p ∈ a.primeFactors, (1 - (p : ℝ)⁻¹)) *
      (∏ p ∈ e.primeFactors, (1 - (p : ℝ)⁻¹)) ≤
      ∏ p ∈ (a * e).primeFactors, (1 - (p : ℝ)⁻¹) := by
    rw [hpf, ← Finset.prod_union_inter]
    have hinter_le1 : ∏ p ∈ a.primeFactors ∩ e.primeFactors, (1 - (p : ℝ)⁻¹) ≤ 1 := by
      apply real_prod_le_one
      · intro p hp
        have hp1 : (1 : ℝ) < (p : ℝ) := by
          exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1).one_lt
        have : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
        linarith
      · intro p _
        have : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
        linarith
    have hunion_nn : 0 ≤ ∏ p ∈ a.primeFactors ∪ e.primeFactors, (1 - (p : ℝ)⁻¹) := by
      apply Finset.prod_nonneg
      intro p hp
      have hp1 : (1 : ℝ) < (p : ℝ) := by
        rcases Finset.mem_union.mp hp with h | h
        · exact_mod_cast (Nat.prime_of_mem_primeFactors h).one_lt
        · exact_mod_cast (Nat.prime_of_mem_primeFactors h).one_lt
      have : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
      linarith
    nlinarith
  rw [← h1, ← h2, ← h3] at hprod_le
  have haeR : (0 : ℝ) < ((a * e : ℕ) : ℝ) := by exact_mod_cast hae
  have hmul : ((Nat.totient a : ℝ) * (Nat.totient e : ℝ)) / ((a * e : ℕ) : ℝ) ≤
      (Nat.totient (a * e) : ℝ) / ((a * e : ℕ) : ℝ) := by
    have heq : ((Nat.totient a : ℝ) / (a : ℝ)) * ((Nat.totient e : ℝ) / (e : ℝ)) =
        ((Nat.totient a : ℝ) * (Nat.totient e : ℝ)) / ((a * e : ℕ) : ℝ) := by
      rw [Nat.cast_mul]; ring
    linarith
  have hR : (Nat.totient a : ℝ) * (Nat.totient e : ℝ) ≤ (Nat.totient (a * e) : ℝ) :=
    (div_le_div_iff_of_pos_right haeR).mp hmul
  exact_mod_cast hR

-- The set A_a of signed odd primes p <= h not dividing a.
def primeSetA (a : ℕ) (h : ℝ) : Finset ℕ :=
  (Finset.Icc 3 (Nat.floor h)).filter (fun p => Nat.Prime p ∧ ¬ (p ∣ a))

def signedA (a : ℕ) (h : ℝ) : Finset ℤ :=
  (primeSetA a h).image (fun p : ℕ => (p : ℤ)) ∪ (primeSetA a h).image (fun p : ℕ => -(p : ℤ))

-- Counting bound for b in signedA a h with m | (b - b0), when m <= h / 2.
lemma count_signedA_congr_small (a e : ℕ) (h D : ℝ) (b0 : ℤ)
    (ha : 1 ≤ a) (he : 1 ≤ e) (hD : 1 < D) (hh : 3 ≤ h)
    (he_le : (e : ℝ) ≤ Real.sqrt (h / (a : ℝ)))
    (hha16 : 16 ≤ h / (a : ℝ))
    (hlog_ha : Real.log h / (2 * D) ≤ Real.log (h / (a : ℝ))) :
    (((signedA a h).filter (fun b => b ≠ b0 ∧ ((a * e : ℕ) : ℤ) ∣ (b - b0))).card : ℝ) ≤
      720 * D * h / ((Nat.totient a : ℝ) * (Nat.totient e : ℝ) * Real.log h) + 2 := by
  classical
  let m := a * e
  have hm1 : 1 ≤ m := Nat.mul_pos ha he
  have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have heR : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hlogh_pos : 0 < Real.log h := Real.log_pos (by linarith)
  -- Check h / m >= sqrt(h / a) >= 4 >= 2.
  have hhm_ge : Real.sqrt (h / (a : ℝ)) ≤ h / (m : ℝ) := by
    have hsq : Real.sqrt (h / (a : ℝ)) * Real.sqrt (h / (a : ℝ)) = h / (a : ℝ) :=
      Real.mul_self_sqrt (by positivity)
    rw [le_div_iff₀ hmR]
    have h1 : Real.sqrt (h / (a : ℝ)) * (m : ℝ) =
        (Real.sqrt (h / (a : ℝ)) * (e : ℝ)) * (a : ℝ) := by
      dsimp [m]; push_cast; ring
    rw [h1]
    have h2 : Real.sqrt (h / (a : ℝ)) * (e : ℝ) ≤ h / (a : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left he_le (Real.sqrt_nonneg (h / (a : ℝ)))
      linarith
    have h3 := mul_le_mul_of_nonneg_right h2 haR.le
    rw [div_mul_cancel₀ _ haR.ne'] at h3
    exact h3
  have hsqrt_ge4 : (4 : ℝ) ≤ Real.sqrt (h / (a : ℝ)) := by
    rw [show (4 : ℝ) = Real.sqrt 16 by norm_num]
    exact Real.sqrt_le_sqrt hha16
  have h2m_le : 2 * (m : ℝ) ≤ h := by
    have h4 : (4 : ℝ) ≤ h / (m : ℝ) := hsqrt_ge4.trans hhm_ge
    rw [le_div_iff₀ hmR] at h4
    linarith
  have hlog_hm : Real.log h / (4 * D) ≤ Real.log (h / (m : ℝ)) := by
    have h1 : Real.log (Real.sqrt (h / (a : ℝ))) ≤ Real.log (h / (m : ℝ)) :=
      Real.log_le_log (by linarith) hhm_ge
    rw [Real.log_sqrt (by positivity)] at h1
    have hD0 : 0 < D := by linarith
    have hdiv : (Real.log h / (2 * D)) / 2 = Real.log h / (4 * D) := by ring
    linarith
  -- Split into positive sign (b = +p) and negative sign (b = -p).
  let Spos := (primeSetA a h).filter (fun p : ℕ => (m : ℤ) ∣ ((p : ℤ) - b0))
  let Sneg := (primeSetA a h).filter (fun p : ℕ => (m : ℤ) ∣ (-(p : ℤ) - b0))
  have hsub : (signedA a h).filter (fun b => b ≠ b0 ∧ (m : ℤ) ∣ (b - b0)) ⊆
      Spos.image (fun p : ℕ => (p : ℤ)) ∪ Sneg.image (fun p : ℕ => -(p : ℤ)) := by
    intro b hb
    rcases Finset.mem_filter.mp hb with ⟨hbA, _, hbdvd⟩
    rcases Finset.mem_union.mp hbA with hpos | hneg
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hpos
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hbdvd⟩, rfl⟩)
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hneg
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hbdvd⟩, rfl⟩)
  -- Each sign gives <= 360 * D * h / (phi(a) * phi(e) * log h) + 1.
  have hsign_bound : ∀ (r : ℤ),
      (((primeSetA a h).filter (fun p : ℕ => (m : ℤ) ∣ ((p : ℤ) - r))).card : ℝ) ≤
        360 * D * h / ((Nat.totient a : ℝ) * (Nat.totient e : ℝ) * Real.log h) + 1 := by
    intro r
    have hsub1 : (primeSetA a h).filter (fun p : ℕ => (m : ℤ) ∣ ((p : ℤ) - r)) ⊆
        (Finset.Icc 1 (Nat.floor h)).filter (fun p : ℕ => Nat.Prime p ∧ (m : ℤ) ∣ ((p : ℤ) - r)) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpA, hpd⟩
      rcases Finset.mem_filter.mp hpA with ⟨hpI, hpp, _⟩
      rcases Finset.mem_Icc.mp hpI with ⟨hp3, hph⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hph⟩, hpp, hpd⟩
    have hbt := (Nat.cast_le (α := ℝ).mpr (Finset.card_le_card hsub1)).trans
      (primes_ap_le h m r hm1 h2m_le)
    have hphi_mul : (Nat.totient a : ℝ) * (Nat.totient e : ℝ) ≤ (Nat.totient m : ℝ) := by
      exact_mod_cast totient_mul_ge a e ha he
    have hphi_a_pos : (0 : ℝ) < (Nat.totient a : ℝ) := by exact_mod_cast Nat.totient_pos.mpr ha
    have hphi_e_pos : (0 : ℝ) < (Nat.totient e : ℝ) := by exact_mod_cast Nat.totient_pos.mpr he
    have hden_le : ((Nat.totient a : ℝ) * (Nat.totient e : ℝ)) * (Real.log h / (4 * D)) ≤
        (Nat.totient m : ℝ) * Real.log (h / (m : ℝ)) :=
      mul_le_mul hphi_mul hlog_hm (by positivity) (by exact_mod_cast (Nat.totient_pos.mpr hm1).le)
    have hdiv : 90 * h / ((Nat.totient m : ℝ) * Real.log (h / (m : ℝ))) ≤
        360 * D * h / ((Nat.totient a : ℝ) * (Nat.totient e : ℝ) * Real.log h) := by
      have h1 := div_le_div_of_nonneg_left (by positivity : 0 ≤ 90 * h) (by positivity) hden_le
      have h2 : 90 * h / (((Nat.totient a : ℝ) * (Nat.totient e : ℝ)) * (Real.log h / (4 * D))) =
          360 * D * h / ((Nat.totient a : ℝ) * (Nat.totient e : ℝ) * Real.log h) := by
        field_simp [hphi_a_pos.ne', hphi_e_pos.ne', hlogh_pos.ne', (show D ≠ 0 by linarith)]
        ring
      linarith
    linarith
  have hSneg_eq : Sneg = (primeSetA a h).filter (fun p : ℕ => (m : ℤ) ∣ ((p : ℤ) - (-b0))) := by
    ext p
    simp only [Sneg, Finset.mem_filter]
    refine and_congr_right fun _ => ?_
    constructor
    · rintro ⟨c, hc⟩; exact ⟨-c, by linarith⟩
    · rintro ⟨c, hc⟩; exact ⟨-c, by linarith⟩
  have hcard_le : (((signedA a h).filter (fun b => b ≠ b0 ∧ (m : ℤ) ∣ (b - b0))).card : ℝ) ≤
      (Spos.card : ℝ) + (Sneg.card : ℝ) := by
    have hc1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hc2 := Finset.card_image_le (s := Spos) (f := fun p : ℕ => (p : ℤ))
    have hc3 := Finset.card_image_le (s := Sneg) (f := fun p : ℕ => -(p : ℤ))
    have hc4 : ((signedA a h).filter (fun b => b ≠ b0 ∧ (m : ℤ) ∣ (b - b0))).card ≤
        Spos.card + Sneg.card := by omega
    exact_mod_cast hc4
  have hp1 := hsign_bound b0
  have hp2 := hsign_bound (-b0)
  rw [← hSneg_eq] at hp2
  have h720 : 720 * D * h / ((Nat.totient a : ℝ) * (Nat.totient e : ℝ) * Real.log h) =
      2 * (360 * D * h / ((Nat.totient a : ℝ) * (Nat.totient e : ℝ) * Real.log h)) := by ring
  change (((signedA a h).filter (fun b => b ≠ b0 ∧ (m : ℤ) ∣ (b - b0))).card : ℝ) ≤ _
  linarith

-- Counting bound for b in signedA a h with b != b0 and (a * e) | (b - b0) for large e: <= 4h / (a*e).
lemma count_signedA_congr_large (a e : ℕ) (h : ℝ) (b0 : ℤ)
    (ha : 1 ≤ a) (he : 1 ≤ e) (hh : 0 ≤ h) (hb0 : |b0| ≤ Nat.floor h) :
    (((signedA a h).filter (fun b => b ≠ b0 ∧ ((a * e : ℕ) : ℤ) ∣ (b - b0))).card : ℝ) ≤
      4 * h / ((a : ℝ) * (e : ℝ)) := by
  classical
  let m : ℕ := a * e
  have hm1 : 1 ≤ m := Nat.mul_pos ha he
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  let K : ℕ := Nat.floor (2 * h / (m : ℝ))
  let S := (signedA a h).filter (fun b => b ≠ b0 ∧ (m : ℤ) ∣ (b - b0))
  -- Map each b in S to k = (b - b0) / m, which satisfies 1 <= |k| <= K.
  have hsub : S ⊆
      ((Finset.Icc 1 K).image (fun k : ℕ => b0 + (m : ℤ) * (k : ℤ))) ∪
      ((Finset.Icc 1 K).image (fun k : ℕ => b0 - (m : ℤ) * (k : ℤ))) := by
    intro b hb
    rcases Finset.mem_filter.mp hb with ⟨hbA, hne, ⟨k, hk⟩⟩
    have hb_abs : |b| ≤ (Nat.floor h : ℤ) := by
      rcases Finset.mem_union.mp hbA with hp | hn
      · obtain ⟨p, hpA, rfl⟩ := Finset.mem_image.mp hp
        have hp_le : p ≤ Nat.floor h := (Finset.mem_Icc.mp (Finset.mem_filter.mp hpA).1).2
        rw [abs_of_nonneg (Nat.cast_nonneg p)]
        exact_mod_cast hp_le
      · obtain ⟨p, hpA, rfl⟩ := Finset.mem_image.mp hn
        have hp_le : p ≤ Nat.floor h := (Finset.mem_Icc.mp (Finset.mem_filter.mp hpA).1).2
        rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg p)]
        exact_mod_cast hp_le
    have hdiff_abs : |b - b0| ≤ 2 * (Nat.floor h : ℤ) := by
      have h1 : |b - b0| ≤ |b| + |b0| := abs_sub b b0
      linarith
    have hk_ne : k ≠ 0 := by
      intro hk0; subst hk0; simp at hk; exact hne (sub_eq_zero.mp hk)
    have hkm_abs : (m : ℤ) * |k| ≤ 2 * (Nat.floor h : ℤ) := by
      rw [← abs_of_pos (show (0 : ℤ) < (m : ℤ) by exact_mod_cast hm1), ← abs_mul, ← hk]
      exact hdiff_abs
    have hnat_abs_le : k.natAbs ≤ K := by
      apply Nat.le_floor
      rw [le_div_iff₀ hmR]
      have h1 : ((k.natAbs : ℕ) : ℝ) * (m : ℝ) ≤ 2 * (Nat.floor h : ℝ) := by
        have hZ : (m : ℤ) * (k.natAbs : ℤ) ≤ 2 * (Nat.floor h : ℤ) := by
          simpa only [Int.natCast_natAbs] using hkm_abs
        have hR : (m : ℝ) * (k.natAbs : ℝ) ≤ 2 * (Nat.floor h : ℝ) := by exact_mod_cast hZ
        linarith
      have hfl : (Nat.floor h : ℝ) ≤ h := Nat.floor_le hh
      linarith
    have hnat_pos : 1 ≤ k.natAbs := Int.natAbs_pos.mpr hk_ne
    by_cases hkpos : 0 < k
    · apply Finset.mem_union_left
      refine Finset.mem_image.mpr ⟨k.natAbs, Finset.mem_Icc.mpr ⟨hnat_pos, hnat_abs_le⟩, ?_⟩
      have hk_eq : (k.natAbs : ℤ) = k := Int.natAbs_of_nonneg hkpos.le
      rw [hk_eq]
      linarith
    · apply Finset.mem_union_right
      refine Finset.mem_image.mpr ⟨k.natAbs, Finset.mem_Icc.mpr ⟨hnat_pos, hnat_abs_le⟩, ?_⟩
      have hk_neg : k < 0 := lt_of_le_of_ne (not_lt.mp hkpos) hk_ne
      have hk_eq : (k.natAbs : ℤ) = -k := Int.ofNat_natAbs_of_nonpos hk_neg.le
      rw [hk_eq]
      linarith
  have hcard : S.card ≤ 2 * K := by
    have hc1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hc2 := Finset.card_image_le (s := Finset.Icc 1 K) (f := fun k : ℕ => b0 + (m : ℤ) * (k : ℤ))
    have hc3 := Finset.card_image_le (s := Finset.Icc 1 K) (f := fun k : ℕ => b0 - (m : ℤ) * (k : ℤ))
    have hc4 : (Finset.Icc 1 K).card = K := by simp
    omega
  have hKR : (K : ℝ) ≤ 2 * h / (m : ℝ) := Nat.floor_le (by positivity)
  have hcast : (S.card : ℝ) ≤ 2 * (K : ℝ) := by exact_mod_cast hcard
  have heq : 2 * (2 * h / (m : ℝ)) = 4 * h / ((a : ℝ) * (e : ℝ)) := by
    dsimp [m]; push_cast; ring
  linarith

-- Equation (181) in explicit unconditional form.
theorem sum_F_t_residue_class_le (t σ a : ℕ) (h D : ℝ) (b0 : ℤ)
    (ht : 1 ≤ t) (hσ : 1 ≤ σ) (ha : 1 ≤ a) (hD : 1 < D) (hh : 3 ≤ h)
    (hb0 : b0 ∈ signedA a h)
    (hha16 : 16 ≤ h / (a : ℝ))
    (hlog_ha : Real.log h / (2 * D) ≤ Real.log (h / (a : ℝ))) :
    let C : ℕ := 2 ^ (t * σ + 1)
    ∑ b ∈ (signedA a h).filter (fun b => b ≠ b0 ∧ (a : ℤ) ∣ (b - b0)),
        (F_t t ((b - b0).natAbs / a)) ^ σ ≤
      720 * D * Real.exp (C : ℝ) * (h / ((Nat.totient a : ℝ) * Real.log h)) +
      2 * Real.exp (15 * (C : ℝ)) * (Real.log h) ^ (8 * C) +
      8 * Real.exp (2 * (C : ℝ)) * (h / (a : ℝ)) ^ (3 / 4 : ℝ) := by
  classical
  intro C
  have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hlogh_pos : 0 < Real.log h := Real.log_pos (by linarith)
  have hb0_abs : |b0| ≤ (Nat.floor h : ℤ) := by
    rcases Finset.mem_union.mp hb0 with hp | hn
    · obtain ⟨p, hpA, rfl⟩ := Finset.mem_image.mp hp
      rw [abs_of_nonneg (Nat.cast_nonneg p)]
      exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hpA).1).2
    · obtain ⟨p, hpA, rfl⟩ := Finset.mem_image.mp hn
      rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg p)]
      exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hpA).1).2
  let Nmax : ℕ := Nat.floor (2 * h / (a : ℝ))
  let M : ℕ := Nat.floor (Real.sqrt (h / (a : ℝ)))
  have hM_ge4 : 4 ≤ M := by
    apply Nat.le_floor
    push_cast
    rw [show (4 : ℝ) = Real.sqrt 16 by norm_num]
    exact Real.sqrt_le_sqrt hha16
  have hM_le_Nmax : M ≤ Nmax := by
    apply Nat.floor_mono
    have hsqrt_le : Real.sqrt (h / (a : ℝ)) ≤ h / (a : ℝ) := by
      have hsq : Real.sqrt (h / (a : ℝ)) * Real.sqrt (h / (a : ℝ)) = h / (a : ℝ) :=
        Real.mul_self_sqrt (by positivity)
      have hge1 : 1 ≤ Real.sqrt (h / (a : ℝ)) := by
        rw [show (1 : ℝ) = Real.sqrt 1 by norm_num]
        exact Real.sqrt_le_sqrt (by linarith)
      nlinarith
    linarith [show 2 * h / (a : ℝ) = 2 * (h / (a : ℝ)) by ring]
  let Bset := (signedA a h).filter (fun b => b ≠ b0 ∧ (a : ℤ) ∣ (b - b0))
  -- Expand F_t(|b - b0| / a)^sigma via F_t_pow_le_sum_squarefree and swap sums.
  have hstep1 : ∑ b ∈ Bset, (F_t t ((b - b0).natAbs / a)) ^ σ ≤
      ∑ b ∈ Bset,
        ∑ e ∈ (Finset.Icc 1 Nmax).filter Squarefree,
          if ((a * e : ℕ) : ℤ) ∣ (b - b0) then ((C : ℝ) ^ e.primeFactors.card) / (e : ℝ) else 0 := by
    refine Finset.sum_le_sum fun b hb => ?_
    rcases Finset.mem_filter.mp hb with ⟨hbA, hne, hdvd⟩
    have hb_abs : |b| ≤ (Nat.floor h : ℤ) := by
      rcases Finset.mem_union.mp hbA with hp | hn
      · obtain ⟨p, hpA, rfl⟩ := Finset.mem_image.mp hp
        rw [abs_of_nonneg (Nat.cast_nonneg p)]
        exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hpA).1).2
      · obtain ⟨p, hpA, rfl⟩ := Finset.mem_image.mp hn
        rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg p)]
        exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hpA).1).2
    let u := (b - b0).natAbs / a
    have ha_dvd_nat : a ∣ (b - b0).natAbs := by
      have := Int.natCast_dvd.mp hdvd
      exact this
    have hu_pos : 1 ≤ u := by
      have hne0 : (b - b0).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr hne)
      have ha_le : a ≤ (b - b0).natAbs := Nat.le_of_dvd (Nat.pos_of_ne_zero hne0) ha_dvd_nat
      exact Nat.div_pos ha_le ha
    have hu_le : u ≤ Nmax := by
      apply Nat.le_floor
      rw [le_div_iff₀ haR]
      have hdiff_le : ((b - b0).natAbs : ℝ) ≤ 2 * h := by
        have hZ : ((b - b0).natAbs : ℤ) ≤ 2 * (Nat.floor h : ℤ) := by
          rw [Int.natCast_natAbs]
          linarith [abs_sub b b0]
        have hR : ((b - b0).natAbs : ℝ) ≤ 2 * (Nat.floor h : ℝ) := by exact_mod_cast hZ
        linarith [Nat.floor_le (by linarith : 0 ≤ h)]
      have hmul : (u : ℝ) * (a : ℝ) = ((b - b0).natAbs : ℝ) := by
        exact_mod_cast Nat.div_mul_cancel ha_dvd_nat
      linarith
    refine (F_t_pow_le_sum_squarefree t σ u hu_pos).trans ?_
    rw [← Finset.sum_filter]
    have hfilt_eq : ((Finset.Icc 1 Nmax).filter Squarefree).filter (fun e => ((a * e : ℕ) : ℤ) ∣ (b - b0)) =
        u.divisors.filter Squarefree := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
      have he_iff : ((a * e : ℕ) : ℤ) ∣ (b - b0) ↔ e ∣ u := by
        rw [Int.natCast_dvd]
        have hmul : a * u = (b - b0).natAbs := Nat.mul_div_cancel' ha_dvd_nat
        rw [← hmul]
        exact mul_dvd_mul_iff_left (by omega)
      rw [he_iff]
      constructor
      · rintro ⟨⟨⟨_, _⟩, hsq⟩, heu⟩
        exact ⟨⟨heu, by omega⟩, hsq⟩
      · rintro ⟨⟨heu, _⟩, hsq⟩
        have he1 : 1 ≤ e := Nat.pos_of_dvd_of_pos heu (by omega)
        have heN : e ≤ Nmax := (Nat.le_of_dvd (by omega) heu).trans hu_le
        exact ⟨⟨⟨he1, heN⟩, hsq⟩, heu⟩
    rw [hfilt_eq]
  rw [Finset.sum_comm] at hstep1
  -- Split squarefree e in [1, Nmax] into e <= M and M < e <= Nmax.
  let Eall := (Finset.Icc 1 Nmax).filter Squarefree
  let Esmall := (Finset.Icc 1 M).filter Squarefree
  let Elarge := (Finset.Ioc M Nmax).filter Squarefree
  have hE_eq : Eall = Esmall ∪ Elarge := by
    ext e
    simp only [Eall, Esmall, Elarge, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hsq⟩
      by_cases heM : e ≤ M
      · exact Or.inl ⟨⟨h1, heM⟩, hsq⟩
      · exact Or.inr ⟨⟨by omega, h2⟩, hsq⟩
    · rintro (⟨⟨h1, h2⟩, hsq⟩ | ⟨⟨h1, h2⟩, hsq⟩)
      · exact ⟨⟨h1, h2.trans hM_le_Nmax⟩, hsq⟩
      · exact ⟨⟨by omega, h2⟩, hsq⟩
  have hE_disj : Disjoint Esmall Elarge := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp he1).1).2
    have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp he2).1).1
    omega
  -- Evaluate inner sum for each e.
  have hinner : ∀ e : ℕ, 1 ≤ e →
      (∑ b ∈ Bset, if ((a * e : ℕ) : ℤ) ∣ (b - b0) then ((C : ℝ) ^ e.primeFactors.card) / (e : ℝ) else 0) =
      (((signedA a h).filter (fun b => b ≠ b0 ∧ ((a * e : ℕ) : ℤ) ∣ (b - b0))).card : ℝ) *
        (((C : ℝ) ^ e.primeFactors.card) / (e : ℝ)) := by
    intro e _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 3
    ext b
    simp only [Bset, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hbA, hne, _⟩, haed⟩
      exact ⟨hbA, hne, haed⟩
    · rintro ⟨hbA, hne, haed⟩
      refine ⟨⟨hbA, hne, ?_⟩, haed⟩
      exact (show (a : ℤ) ∣ ((a * e : ℕ) : ℤ) by push_cast; exact dvd_mul_right _ _).trans haed
  -- Bound Esmall contribution.
  have hsmall_bound : ∑ e ∈ Esmall,
        (∑ b ∈ Bset, if ((a * e : ℕ) : ℤ) ∣ (b - b0) then ((C : ℝ) ^ e.primeFactors.card) / (e : ℝ) else 0) ≤
      720 * D * Real.exp (C : ℝ) * (h / ((Nat.totient a : ℝ) * Real.log h)) +
      2 * Real.exp (15 * (C : ℝ)) * (Real.log h) ^ (8 * C) := by
    have h1 : ∑ e ∈ Esmall,
          (∑ b ∈ Bset, if ((a * e : ℕ) : ℤ) ∣ (b - b0) then ((C : ℝ) ^ e.primeFactors.card) / (e : ℝ) else 0) ≤
        ∑ e ∈ Esmall,
          (720 * D * h / ((Nat.totient a : ℝ) * Real.log h) *
            (((C : ℝ) ^ e.primeFactors.card) / ((e : ℝ) * (Nat.totient e : ℝ))) +
          2 * (((C : ℝ) ^ e.primeFactors.card) / (e : ℝ))) := by
      refine Finset.sum_le_sum fun e he => ?_
      have heI := Finset.mem_Icc.mp (Finset.mem_filter.mp he).1
      rw [hinner e heI.1]
      have he_le : (e : ℝ) ≤ Real.sqrt (h / (a : ℝ)) :=
        (Nat.cast_le.mpr heI.2).trans (Nat.floor_le (Real.sqrt_nonneg _))
      have hc := count_signedA_congr_small a e h D b0 ha heI.1 hD hh he_le hha16 hlog_ha
      have hnn : 0 ≤ ((C : ℝ) ^ e.primeFactors.card) / (e : ℝ) := by positivity
      have hmul := mul_le_mul_of_nonneg_right hc hnn
      refine hmul.trans_eq ?_
      ring
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h1
    have hsum_phi := sum_squarefree_div_mul_totient_le M (C : ℝ) (Nat.cast_nonneg C)
    have hsum_inv := sum_squarefree_div_le M (by omega) C
    have hM_le_h : (M : ℝ) ≤ h := by
      have h1 : (M : ℝ) ≤ Real.sqrt (h / (a : ℝ)) := Nat.floor_le (Real.sqrt_nonneg _)
      have h2 : Real.sqrt (h / (a : ℝ)) ≤ h / (a : ℝ) := by
        have hsq : Real.sqrt (h / (a : ℝ)) * Real.sqrt (h / (a : ℝ)) = h / (a : ℝ) :=
          Real.mul_self_sqrt (by positivity)
        have hge1 : 1 ≤ Real.sqrt (h / (a : ℝ)) := by
          rw [show (1 : ℝ) = Real.sqrt 1 by norm_num]
          exact Real.sqrt_le_sqrt (by linarith)
        nlinarith
      have h3 : h / (a : ℝ) ≤ h := div_le_self (by linarith) (by exact_mod_cast ha)
      linarith
    have hlogM_le_logh : Real.log (M : ℝ) ≤ Real.log h :=
      Real.log_le_log (by exact_mod_cast (show 0 < M by omega)) hM_le_h
    have hlogM_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ M by omega))
    have hpow_le : (Real.log (M : ℝ)) ^ (8 * C) ≤ (Real.log h) ^ (8 * C) :=
      pow_le_pow_left₀ hlogM_nn hlogM_le_logh (8 * C)
    have hpart1 : (720 * D * h / ((Nat.totient a : ℝ) * Real.log h)) *
          ∑ e ∈ Esmall, ((C : ℝ) ^ e.primeFactors.card) / ((e : ℝ) * (Nat.totient e : ℝ)) ≤
        720 * D * Real.exp (C : ℝ) * (h / ((Nat.totient a : ℝ) * Real.log h)) := by
      have hcoeff_nn : 0 ≤ 720 * D * h / ((Nat.totient a : ℝ) * Real.log h) := by
        have hpa : (0 : ℝ) < (Nat.totient a : ℝ) := by exact_mod_cast Nat.totient_pos.mpr ha
        positivity
      have hm := mul_le_mul_of_nonneg_left hsum_phi hcoeff_nn
      linarith [show 720 * D * h / ((Nat.totient a : ℝ) * Real.log h) * Real.exp (C : ℝ) =
        720 * D * Real.exp (C : ℝ) * (h / ((Nat.totient a : ℝ) * Real.log h)) by ring]
    have hpart2 : 2 * ∑ e ∈ Esmall, ((C : ℝ) ^ e.primeFactors.card) / (e : ℝ) ≤
        2 * Real.exp (15 * (C : ℝ)) * (Real.log h) ^ (8 * C) := by
      have h2a := mul_le_mul_of_nonneg_left hpow_le (Real.exp_pos (15 * (C : ℝ))).le
      nlinarith [hsum_inv]
    linarith
  -- Bound Elarge contribution via Rankin trick with exponent 1/2.
  have hlarge_bound : ∑ e ∈ Elarge,
        (∑ b ∈ Bset, if ((a * e : ℕ) : ℤ) ∣ (b - b0) then ((C : ℝ) ^ e.primeFactors.card) / (e : ℝ) else 0) ≤
      8 * Real.exp (2 * (C : ℝ)) * (h / (a : ℝ)) ^ (3 / 4 : ℝ) := by
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
    have hsqrtM_pos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hM_pos
    have h1 : ∑ e ∈ Elarge,
          (∑ b ∈ Bset, if ((a * e : ℕ) : ℤ) ∣ (b - b0) then ((C : ℝ) ^ e.primeFactors.card) / (e : ℝ) else 0) ≤
        (4 * (h / (a : ℝ)) / Real.sqrt (M : ℝ)) *
          ∑ e ∈ Elarge, ((C : ℝ) ^ e.primeFactors.card) / ((e : ℝ) * Real.sqrt (e : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun e he => ?_
      have heI := Finset.mem_Ioc.mp (Finset.mem_filter.mp he).1
      have he1 : 1 ≤ e := by omega
      rw [hinner e he1]
      have hc := count_signedA_congr_large a e h b0 ha he1 (by linarith) hb0_abs
      have he_gt_M : (M : ℝ) < (e : ℝ) := by exact_mod_cast heI.1
      have hsqrt_le : Real.sqrt (M : ℝ) ≤ Real.sqrt (e : ℝ) := Real.sqrt_le_sqrt he_gt_M.le
      have hsq_e : Real.sqrt (e : ℝ) * Real.sqrt (e : ℝ) = (e : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg e)
      have hinv_e : 1 / ((e : ℝ) ^ 2) ≤ (1 / Real.sqrt (M : ℝ)) * (1 / ((e : ℝ) * Real.sqrt (e : ℝ))) := by
        have hepos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he1
        have hsepos : 0 < Real.sqrt (e : ℝ) := Real.sqrt_pos.mpr hepos
        rw [one_div_mul_one_div]
        apply one_div_le_one_div_of_le (by positivity)
        have hmul : Real.sqrt (M : ℝ) * ((e : ℝ) * Real.sqrt (e : ℝ)) ≤
            Real.sqrt (e : ℝ) * ((e : ℝ) * Real.sqrt (e : ℝ)) :=
          mul_le_mul_of_nonneg_right hsqrt_le (by positivity)
        nlinarith [show Real.sqrt (e : ℝ) * ((e : ℝ) * Real.sqrt (e : ℝ)) =
          (e : ℝ) * (Real.sqrt (e : ℝ) * Real.sqrt (e : ℝ)) by ring]
      have hnn : 0 ≤ ((C : ℝ) ^ e.primeFactors.card) / (e : ℝ) := by positivity
      have hmul1 := mul_le_mul_of_nonneg_right hc hnn
      have hrew1 : (4 * h / ((a : ℝ) * (e : ℝ))) * (((C : ℝ) ^ e.primeFactors.card) / (e : ℝ)) =
          4 * (h / (a : ℝ)) * ((C : ℝ) ^ e.primeFactors.card) * (1 / ((e : ℝ) ^ 2)) := by
        field_simp [haR.ne', (show (e : ℝ) ≠ 0 by exact_mod_cast (show e ≠ 0 by omega))]
      have hrew2 : 4 * (h / (a : ℝ)) * ((C : ℝ) ^ e.primeFactors.card) *
            ((1 / Real.sqrt (M : ℝ)) * (1 / ((e : ℝ) * Real.sqrt (e : ℝ)))) =
          (4 * (h / (a : ℝ)) / Real.sqrt (M : ℝ)) *
            (((C : ℝ) ^ e.primeFactors.card) / ((e : ℝ) * Real.sqrt (e : ℝ))) := by
        ring
      rw [hrew1] at hmul1
      have hmul2 := mul_le_mul_of_nonneg_left hinv_e
        (show 0 ≤ 4 * (h / (a : ℝ)) * ((C : ℝ) ^ e.primeFactors.card) by positivity)
      linarith
    have hElarge_sub : Elarge ⊆ Eall := by
      rw [hE_eq]; exact Finset.subset_union_right
    have hsum_sub : ∑ e ∈ Elarge, ((C : ℝ) ^ e.primeFactors.card) / ((e : ℝ) * Real.sqrt (e : ℝ)) ≤
        Real.exp (2 * (C : ℝ)) :=
      (Finset.sum_le_sum_of_subset_of_nonneg hElarge_sub fun _ _ _ => by positivity).trans
        (sum_squarefree_div_three_halves_le Nmax (C : ℝ) (Nat.cast_nonneg C))
    -- Show 1 / sqrt M <= 2 / (h / a)^(1/4) since M >= (1/2) * sqrt(h/a).
    have hM_ge_half : Real.sqrt (h / (a : ℝ)) / 2 ≤ (M : ℝ) := by
      have hlt : Real.sqrt (h / (a : ℝ)) < (M : ℝ) + 1 := Nat.lt_floor_add_one _
      have hM4 : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge4
      linarith
    have hsqrtM_ge : (h / (a : ℝ)) ^ (1 / 4 : ℝ) / 2 ≤ Real.sqrt (M : ℝ) := by
      have h1 : Real.sqrt (Real.sqrt (h / (a : ℝ)) / 2) ≤ Real.sqrt (M : ℝ) :=
        Real.sqrt_le_sqrt hM_ge_half
      have h2 : (h / (a : ℝ)) ^ (1 / 4 : ℝ) / 2 ≤ Real.sqrt (Real.sqrt (h / (a : ℝ)) / 2) := by
        have hpos : 0 < h / (a : ℝ) := by linarith
        have hr1 : Real.sqrt (Real.sqrt (h / (a : ℝ))) = (h / (a : ℝ)) ^ (1 / 4 : ℝ) := by
          rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hpos.le]
          norm_num
        rw [Real.sqrt_div (Real.sqrt_nonneg _), hr1]
        have hsq2 : Real.sqrt 2 ≤ 2 := by
          rw [show (2 : ℝ) = Real.sqrt 4 by norm_num]
          exact Real.sqrt_le_sqrt (by norm_num)
        exact div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr (by norm_num)) hsq2
      exact h2.trans h1
    have hcoeff : 4 * (h / (a : ℝ)) / Real.sqrt (M : ℝ) ≤ 8 * (h / (a : ℝ)) ^ (3 / 4 : ℝ) := by
      have hpos : 0 < h / (a : ℝ) := by linarith
      have h1 := div_le_div_of_nonneg_left (show 0 ≤ 4 * (h / (a : ℝ)) by positivity)
        (by positivity : 0 < (h / (a : ℝ)) ^ (1 / 4 : ℝ) / 2) hsqrtM_ge
      have h2 : 4 * (h / (a : ℝ)) / ((h / (a : ℝ)) ^ (1 / 4 : ℝ) / 2) =
          8 * (h / (a : ℝ)) ^ (3 / 4 : ℝ) := by
        have hpow : (h / (a : ℝ)) ^ (3 / 4 : ℝ) * (h / (a : ℝ)) ^ (1 / 4 : ℝ) = h / (a : ℝ) := by
          rw [← Real.rpow_add hpos]; norm_num
        rw [div_div_eq_mul_div, div_eq_iff (Real.rpow_pos_of_pos hpos (1 / 4 : ℝ)).ne']
        linarith [hpow]
      linarith
    have h2 : (4 * (h / (a : ℝ)) / Real.sqrt (M : ℝ)) *
          ∑ e ∈ Elarge, ((C : ℝ) ^ e.primeFactors.card) / ((e : ℝ) * Real.sqrt (e : ℝ)) ≤
        (8 * (h / (a : ℝ)) ^ (3 / 4 : ℝ)) * Real.exp (2 * (C : ℝ)) :=
      mul_le_mul hcoeff hsum_sub (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
    linarith [h1.trans h2]
  have hstep1' : ∑ b ∈ Bset, (F_t t ((b - b0).natAbs / a)) ^ σ ≤
      ∑ e ∈ Eall, ∑ b ∈ Bset, if ((a * e : ℕ) : ℤ) ∣ (b - b0) then ((C : ℝ) ^ e.primeFactors.card) / (e : ℝ) else 0 :=
    hstep1
  rw [hE_eq, Finset.sum_union hE_disj] at hstep1'
  change ∑ b ∈ Bset, (F_t t ((b - b0).natAbs / a)) ^ σ ≤ _
  linarith

end

end KcMultSmallPrime
