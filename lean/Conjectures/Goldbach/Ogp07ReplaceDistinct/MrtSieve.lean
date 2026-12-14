import Mathlib
import Conjectures.Goldbach.AnalyticLargeSieve
import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.PrimeDistributionChebyshev

namespace Conjectures.Goldbach.Ogp07.Mrt

open Finset Real Complex
open scoped Classical BigOperators
open AnalyticNumberTheory.PrimeDistribution
open Conjectures.Goldbach.AnalyticLargeSieve_aux

noncomputable section

/-!
# MrtSieve: Elementary Harmonic, Mertens, Large-Sieve Sifting, Brun–Titchmarsh & Shifted Prime Pairs

Provides self-contained sieve and prime-sum infrastructure for Track B (`Ogp07.Mrt`):
1. Harmonic sum bounds `log (N + 1) ≤ ∑_{n=1}^N 1/n ≤ 1 + log N`.
2. Exact totient expansion `h / φ(h) = ∑_{d ∣ h, Squarefree d} 1 / φ(d)` and lower bounds on
   1-residue and 2-residue sieve denominators `∑_{d ≤ z, Squarefree d} ∏_{p ∣ d} ω(p)/(p - ω(p))`.
3. Montgomery's Large Sieve Sifting Theorem derived directly from
   `Conjectures.Goldbach.AnalyticLargeSieve`.
4. Short-interval Brun–Titchmarsh (`count of primes in (P, P + H] ≤ 20 H / log H` for `H ≥ 4`)
   and Shifted Prime-Pair Upper Bound (`count of p ∈ (P, 2 P] with p, p+h prime ≤ 200 (P / log² P) (h / φ(h))`).
5. Clean wrappers for Mertens 1/2 and Chebyshev upper bounds on `(Finset.Icc 2 N).filter Nat.Prime`.
-/

/-! ## Section 1: Harmonic Sums, Totient Identities, and Sieve Denominators -/

lemma sum_inv_Icc_ge (N : ℕ) :
    Real.log ((N : ℝ) + 1) ≤ ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) := by
  induction N with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hstep : Real.log (((k + 1 : ℕ) : ℝ) + 1) - Real.log ((k : ℝ) + 1) ≤
        (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
      rw [← Real.log_div (by positivity) hk1.ne']
      have harg : (((k + 1 : ℕ) : ℝ) + 1) / ((k : ℝ) + 1) = 1 + 1 / ((k + 1 : ℕ) : ℝ) := by
        push_cast; field_simp
      rw [harg]
      exact (Real.log_le_sub_one_of_pos (by positivity)).trans_eq (by ring)
    linarith

lemma sum_inv_Icc_le {N : ℕ} (hN : 1 ≤ N) :
    (∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ)) ≤ 1 + Real.log (N : ℝ) := by
  induction N with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0; simp
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
      have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
        rw [← Real.log_div (by positivity) hkR.ne']
        have hinv := Real.log_le_sub_one_of_pos (show 0 < (k : ℝ) / ((k + 1 : ℕ) : ℝ) by positivity)
        rw [Real.log_div hkR.ne' (by positivity)] at hinv
        rw [Real.log_div (by positivity) hkR.ne']
        have hsub : 1 - (k : ℝ) / ((k + 1 : ℕ) : ℝ) = 1 / ((k + 1 : ℕ) : ℝ) := by
          push_cast; field_simp; ring
        linarith
      linarith [ih hk1]

/-- For a squarefree `d`, `φ(d) = ∏ p ∈ d.primeFactors, (p - 1)`. -/
lemma totient_eq_prod_primeFactors_of_squarefree {d : ℕ} (hd : Squarefree d) :
    Nat.totient d = ∏ p ∈ d.primeFactors, (p - 1) := by
  have hd0 : d ≠ 0 := hd.ne_zero
  have hprod : ∏ p ∈ d.primeFactors, p = d := Nat.prod_primeFactors_of_squarefree hd
  have h1 := Nat.totient_eq_mul_prod_factors d
  have h2 : (d : ℚ) * ∏ p ∈ d.primeFactors, (1 - (p : ℚ)⁻¹) =
      ∏ p ∈ d.primeFactors, ((p - 1 : ℕ) : ℚ) := by
    calc
      (d : ℚ) * ∏ p ∈ d.primeFactors, (1 - (p : ℚ)⁻¹)
        = (∏ p ∈ d.primeFactors, (p : ℚ)) * ∏ p ∈ d.primeFactors, (1 - (p : ℚ)⁻¹) := by
          rw [← Nat.cast_prod, hprod]
      _ = ∏ p ∈ d.primeFactors, ((p : ℚ) * (1 - (p : ℚ)⁻¹)) := by rw [← Finset.prod_mul_distrib]
      _ = ∏ p ∈ d.primeFactors, ((p - 1 : ℕ) : ℚ) := by
          refine Finset.prod_congr rfl fun p hp => ?_
          have hp_prime := Nat.prime_of_mem_primeFactors hp
          have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
          rw [Nat.cast_sub hp_prime.one_lt.le, Nat.cast_one]
          field_simp [hp0]
  have hq : (Nat.totient d : ℚ) = ((∏ p ∈ d.primeFactors, (p - 1) : ℕ) : ℚ) := by
    rw [h1, h2, Nat.cast_prod]
  exact_mod_cast hq

lemma totient_eq_mul_prod_factors_real (n : ℕ) :
    (Nat.totient n : ℝ) = (n : ℝ) * ∏ p ∈ n.primeFactors, (1 - ((p : ℝ))⁻¹) := by
  have hq := congrArg (Rat.cast (K := ℝ)) (Nat.totient_eq_mul_prod_factors n)
  push_cast at hq
  exact hq

lemma primeFactors_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) :
    (∏ p ∈ S, p).primeFactors = S := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_p : Nat.Prime a := hS a (Finset.mem_insert_self a s)
    have hs_p : ∀ p ∈ s, Nat.Prime p := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    have hprod_ne : ∏ p ∈ s, p ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hs_p p hp).ne_zero
    rw [Finset.prod_insert ha, Nat.primeFactors_mul ha_p.ne_zero hprod_ne,
      ha_p.primeFactors, ih hs_p]
    ext x; simp

lemma squarefree_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) :
    Squarefree (∏ p ∈ S, p) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_p : Nat.Prime a := hS a (Finset.mem_insert_self a s)
    have hs_p : ∀ p ∈ s, Nat.Prime p := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    rw [Finset.prod_insert ha]
    have hcop : Nat.Coprime a (∏ p ∈ s, p) :=
      Nat.Coprime.prod_right fun p hp =>
        (ha_p.coprime_iff_not_dvd).mpr fun hdvd =>
          ha (((Nat.prime_dvd_prime_iff_eq ha_p (hs_p p hp)).mp hdvd) ▸ hp)
    exact (Nat.squarefree_mul hcop).mpr ⟨ha_p.squarefree, ih hs_p⟩

/-- Exact identity `h / φ(h) = ∑_{d ∣ h, Squarefree d} 1 / φ(d)` for every `h ≥ 1`. -/
lemma div_totient_eq_sum_squarefree_divisors {h : ℕ} (hh : 0 < h) :
    (h : ℝ) / (Nat.totient h : ℝ) =
      ∑ d ∈ h.divisors.filter Squarefree, (1 : ℝ) / (Nat.totient d : ℝ) := by
  have hphi_pos : (0 : ℝ) < (Nat.totient h : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hh
  have hlhs : (h : ℝ) / (Nat.totient h : ℝ) =
      ∏ p ∈ h.primeFactors, (1 + (1 : ℝ) / ((p : ℝ) - 1)) := by
    have hr : (Nat.totient h : ℝ) = (h : ℝ) * ∏ p ∈ h.primeFactors, (1 - ((p : ℝ))⁻¹) :=
      totient_eq_mul_prod_factors_real h
    rw [hr]
    have hprod_ne : (∏ p ∈ h.primeFactors, (1 - ((p : ℝ))⁻¹)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun p hp => ?_
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      have : (p : ℝ)⁻¹ ≤ 1 / 2 := inv_le_of_inv_le₀ (by norm_num) (by linarith)
      linarith
    have hh_ne : (h : ℝ) ≠ 0 := by exact_mod_cast hh.ne'
    rw [div_mul_eq_div_div, div_self hh_ne, one_div, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]
    ring
  rw [hlhs, Finset.prod_one_add]
  refine Finset.sum_bij (fun S _ => ∏ p ∈ S, p) ?_ ?_ ?_ ?_
  · intro S hS
    have hsub : S ⊆ h.primeFactors := Finset.mem_powerset.mp hS
    have hSp : ∀ p ∈ S, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors (hsub hp)
    refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, hh.ne'⟩, squarefree_prod_primes hSp⟩
    have hrad : (∏ p ∈ S, p) ∣ (∏ p ∈ h.primeFactors, p) := Finset.prod_dvd_prod_of_subset _ _ _ hsub
    exact hrad.trans (Nat.prod_primeFactors_dvd h)
  · intro S₁ hS₁ S₂ hS₂ heq
    have h1 := primeFactors_prod_primes (fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hS₁ hp))
    have h2 := primeFactors_prod_primes (fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hS₂ hp))
    rw [← h1, ← h2, heq]
  · intro d hd
    obtain ⟨hd_div, hd_sqf⟩ := Finset.mem_filter.mp hd
    have hd_sub : d.primeFactors ⊆ h.primeFactors :=
      Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd_div) hh.ne'
    exact ⟨d.primeFactors, Finset.mem_powerset.mpr hd_sub, Nat.prod_primeFactors_of_squarefree hd_sqf⟩
  · intro S hS
    have hSp : ∀ p ∈ S, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hS hp)
    have hsqf := squarefree_prod_primes hSp
    rw [totient_eq_prod_primeFactors_of_squarefree hsqf, primeFactors_prod_primes hSp,
      Nat.cast_prod, one_div, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [Nat.cast_sub (hSp p hp).one_lt.le, Nat.cast_one, one_div]

/-- Finite geometric bound for `S`-smooth numbers:
`∑_{n ≤ W, n.primeFactors ⊆ S} 1/n ≤ ∏_{p ∈ S} (1 - 1/p)⁻¹`. -/
lemma sum_inv_smooth_le (W : ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
    (∑ n ∈ (Finset.Icc 1 W).filter (fun n => n.primeFactors ⊆ S), (1 : ℝ) / (n : ℝ)) ≤
      ∏ p ∈ S, (1 - (1 : ℝ) / (p : ℝ))⁻¹ := by
  induction S using Finset.induction_on generalizing W with
  | empty =>
    rw [Finset.prod_empty]
    have hsub : (Finset.Icc 1 W).filter (fun n => n.primeFactors ⊆ ∅) ⊆ {1} := by
      intro n hn
      obtain ⟨hI, hpf⟩ := Finset.mem_filter.mp hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hI).1
      have hpf0 : n.primeFactors = ∅ := Finset.subset_empty.mp hpf
      have : n = 1 := by
        by_contra hne
        have hgt : 1 < n := by omega
        obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
        have : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd, by omega⟩
        rw [hpf0] at this; simp at this
      simp [this]
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans ?_
    simp
  | insert q s hq ih =>
    have hqp : Nat.Prime q := hS q (Finset.mem_insert_self q s)
    have hsp : ∀ p ∈ s, Nat.Prime p := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    rw [Finset.prod_insert hq]
    let A := (Finset.Icc 1 W).filter (fun n => n.primeFactors ⊆ insert q s)
    let B := (Finset.Icc 1 W).filter (fun n => n.primeFactors ⊆ s)
    have hmap : ∀ n ∈ A, (n.factorization q, n / q ^ (n.factorization q)) ∈
        Finset.range (W + 1) ×ˢ B := by
      intro n hn
      obtain ⟨hI, hpf⟩ := Finset.mem_filter.mp hn
      obtain ⟨hn1, hnW⟩ := Finset.mem_Icc.mp hI
      have hn0 : n ≠ 0 := by omega
      have hpow_dvd : q ^ n.factorization q ∣ n := Nat.ordProj_dvd n q
      have hm_mul : q ^ n.factorization q * (n / q ^ n.factorization q) = n :=
        Nat.mul_div_cancel' hpow_dvd
      have hq_pow_le : q ^ n.factorization q ≤ n := Nat.le_of_dvd (by omega) hpow_dvd
      have hlt_pow : n.factorization q < q ^ n.factorization q :=
        Nat.lt_pow_self hqp.one_lt
      have hfac_lt : n.factorization q < W + 1 := by omega
      have hm_pos : 0 < n / q ^ n.factorization q := by
        rcases Nat.eq_zero_or_pos (n / q ^ n.factorization q) with h0 | hpos
        · rw [h0, mul_zero] at hm_mul; omega
        · exact hpos
      have hm_le : n / q ^ n.factorization q ≤ W := (Nat.div_le_self n _).trans hnW
      have hm_pf : (n / q ^ n.factorization q).primeFactors ⊆ s := by
        intro p hp
        have hpp := Nat.prime_of_mem_primeFactors hp
        have hpd : p ∣ n / q ^ n.factorization q := Nat.dvd_of_mem_primeFactors hp
        have hpn : p ∣ n := hpd.trans (Nat.div_dvd_of_dvd hpow_dvd)
        have hpmem : p ∈ insert q s := hpf (Nat.mem_primeFactors.mpr ⟨hpp, hpn, hn0⟩)
        rcases Finset.mem_insert.mp hpmem with rfl | hps
        · exfalso
          exact Nat.not_dvd_ordCompl hqp hn0 hpd
        · exact hps
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hfac_lt,
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm_pos, hm_le⟩, hm_pf⟩⟩
    have hinj : Set.InjOn (fun n : ℕ => (n.factorization q, n / q ^ n.factorization q)) (↑A : Set ℕ) := by
      intro n₁ h1 n₂ h2 heq
      have h1_0 : n₁ ≠ 0 := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).1; omega
      have h2_0 : n₂ ≠ 0 := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h2).1).1; omega
      have ha : n₁.factorization q = n₂.factorization q := congrArg Prod.fst heq
      have hb : n₁ / q ^ n₁.factorization q = n₂ / q ^ n₂.factorization q := congrArg Prod.snd heq
      calc
        n₁ = q ^ n₁.factorization q * (n₁ / q ^ n₁.factorization q) := (Nat.mul_div_cancel' (Nat.ordProj_dvd n₁ q)).symm
        _ = q ^ n₂.factorization q * (n₂ / q ^ n₂.factorization q) := by rw [hb, ha]
        _ = n₂ := Nat.mul_div_cancel' (Nat.ordProj_dvd n₂ q)
    have hstep1 : (∑ n ∈ A, (1 : ℝ) / (n : ℝ)) ≤
        ∑ x ∈ Finset.range (W + 1) ×ˢ B, ((1 : ℝ) / ((q : ℝ) ^ x.1)) * ((1 : ℝ) / (x.2 : ℝ)) := by
      let g : ℕ → ℕ × ℕ := fun n => (n.factorization q, n / q ^ n.factorization q)
      have heq_sum : (∑ n ∈ A, (1 : ℝ) / (n : ℝ)) =
          ∑ x ∈ A.image g,
            ((1 : ℝ) / ((q : ℝ) ^ x.1)) * ((1 : ℝ) / (x.2 : ℝ)) := by
        rw [Finset.sum_image hinj]
        refine Finset.sum_congr rfl fun n hn => ?_
        dsimp only [g]
        have hmul : (q ^ n.factorization q : ℕ) * (n / q ^ n.factorization q) = n :=
          Nat.mul_div_cancel' (Nat.ordProj_dvd n q)
        have hcast : ((q : ℝ) ^ n.factorization q) * ((n / q ^ n.factorization q : ℕ) : ℝ) = (n : ℝ) := by
          exact_mod_cast hmul
        rw [← hcast]; field_simp
      rw [heq_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmap)
        (fun _ _ _ => by positivity)
    refine hstep1.trans ?_
    rw [Finset.sum_product]
    dsimp only
    rw [← Finset.sum_mul_sum]
    have hgeom : (∑ k ∈ Finset.range (W + 1), (1 : ℝ) / ((q : ℝ) ^ k)) ≤ (1 - (1 : ℝ) / (q : ℝ))⁻¹ := by
      have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hqp.one_lt
      have hr : (1 : ℝ) / (q : ℝ) < 1 := by rw [div_lt_one (by positivity)]; exact hq1
      have hr_nn : 0 ≤ (1 : ℝ) / (q : ℝ) := by positivity
      have hrew : (∑ k ∈ Finset.range (W + 1), (1 : ℝ) / ((q : ℝ) ^ k)) =
          ∑ k ∈ Finset.range (W + 1), ((1 : ℝ) / (q : ℝ)) ^ k :=
        Finset.sum_congr rfl fun k _ => by rw [one_div_pow]
      rw [hrew, geom_sum_eq hr.ne]
      have hnum : ((1 : ℝ) / (q : ℝ)) ^ (W + 1) - 1 ≥ -1 := by linarith [pow_nonneg hr_nn (W + 1)]
      have hden_neg : (1 : ℝ) / (q : ℝ) - 1 < 0 := by linarith
      have hrew2 : (((1 : ℝ) / (q : ℝ)) ^ (W + 1) - 1) / ((1 : ℝ) / (q : ℝ) - 1) =
          (1 - ((1 : ℝ) / (q : ℝ)) ^ (W + 1)) / (1 - (1 : ℝ) / (q : ℝ)) := by
        rw [← neg_div_neg_eq]; congr 1 <;> ring
      rw [hrew2]
      exact (div_le_div_of_nonneg_right (by linarith [pow_nonneg hr_nn (W + 1)]) (by linarith)).trans_eq
        (one_div (1 - (1 : ℝ) / (q : ℝ)))
    exact mul_le_mul hgeom (ih W hsp) (Finset.sum_nonneg fun _ _ => by positivity) (by
      have : (1 : ℝ) / (q : ℝ) < 1 := by
        rw [div_lt_one (by exact_mod_cast hqp.pos)]; exact_mod_cast hqp.one_lt
      positivity)

/-- For any `W ≥ 1` and `m ≥ 1`, `∑_{d ≤ W, Squarefree d, Coprime d m} 1 / φ(d) ≥ (φ(m) / m) log (W + 1)`. -/
lemma sum_squarefree_coprime_inv_totient_ge (W : ℕ) {m : ℕ} (hm : 0 < m) :
    ((Nat.totient m : ℝ) / (m : ℝ)) * Real.log ((W : ℝ) + 1) ≤
      ∑ d ∈ (Finset.Icc 1 W).filter (fun d => Squarefree d ∧ Nat.Coprime d m),
        (1 : ℝ) / (Nat.totient d : ℝ) := by
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hphiR : (0 : ℝ) < (Nat.totient m : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hm
  -- Step 1: ∑_{n ≤ W, Coprime n m} 1/n ≤ ∑_{d ≤ W, sqf, Coprime d m} 1/φ(d)
  have h1 : (∑ n ∈ (Finset.Icc 1 W).filter (fun n => Nat.Coprime n m), (1 : ℝ) / (n : ℝ)) ≤
      ∑ d ∈ (Finset.Icc 1 W).filter (fun d => Squarefree d ∧ Nat.Coprime d m),
        (1 : ℝ) / (Nat.totient d : ℝ) := by
    let rad : ℕ → ℕ := fun n => ∏ p ∈ n.primeFactors, p
    have hmaps : ∀ n ∈ (Finset.Icc 1 W).filter (fun n => Nat.Coprime n m),
        rad n ∈ (Finset.Icc 1 W).filter (fun d => Squarefree d ∧ Nat.Coprime d m) := by
      intro n hn
      obtain ⟨hI, hcop⟩ := Finset.mem_filter.mp hn
      obtain ⟨hn1, hnW⟩ := Finset.mem_Icc.mp hI
      have hsp : ∀ p ∈ n.primeFactors, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors hp
      have hrad_dvd : rad n ∣ n := Nat.prod_primeFactors_dvd n
      have hrad_pos : 0 < rad n := Finset.prod_pos fun p hp => (hsp p hp).pos
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hrad_pos, (Nat.le_of_dvd (by omega) hrad_dvd).trans hnW⟩,
        squarefree_prod_primes hsp, hcop.coprime_dvd_left hrad_dvd⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_le_sum fun d hd => ?_
    obtain ⟨hdI, hd_sqf, _⟩ := Finset.mem_filter.mp hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hdI).1
    have hfib : (∑ n ∈ ((Finset.Icc 1 W).filter (fun n => Nat.Coprime n m)).filter (fun n => rad n = d),
        (1 : ℝ) / (n : ℝ)) ≤
        ((1 : ℝ) / (d : ℝ)) *
          ∑ k ∈ (Finset.Icc 1 W).filter (fun k => k.primeFactors ⊆ d.primeFactors), (1 : ℝ) / (k : ℝ) := by
      have hinj : Set.InjOn (fun n => n / d)
          (↑(((Finset.Icc 1 W).filter (fun n => Nat.Coprime n m)).filter (fun n => rad n = d)) : Set ℕ) := by
        intro n₁ h1 n₂ h2 heq
        have hd1' : d ∣ n₁ := (Finset.mem_filter.mp h1).2 ▸ Nat.prod_primeFactors_dvd n₁
        have hd2' : d ∣ n₂ := (Finset.mem_filter.mp h2).2 ▸ Nat.prod_primeFactors_dvd n₂
        calc
          n₁ = d * (n₁ / d) := (Nat.mul_div_cancel' hd1').symm
          _ = d * (n₂ / d) := by dsimp only at heq; rw [heq]
          _ = n₂ := Nat.mul_div_cancel' hd2'
      rw [Finset.mul_sum]
      have hsub : (((Finset.Icc 1 W).filter (fun n => Nat.Coprime n m)).filter (fun n => rad n = d)).image (fun n => n / d) ⊆
          (Finset.Icc 1 W).filter (fun k => k.primeFactors ⊆ d.primeFactors) := by
        intro k hk
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk
        obtain ⟨hn', hrad_eq⟩ := Finset.mem_filter.mp hn
        obtain ⟨hnI, _⟩ := Finset.mem_filter.mp hn'
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hnI).1
        have hnW : n ≤ W := (Finset.mem_Icc.mp hnI).2
        have hdn : d ∣ n := hrad_eq ▸ Nat.prod_primeFactors_dvd n
        have hk_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdn) (by omega)
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk_pos, (Nat.div_le_self n d).trans hnW⟩, ?_⟩
        intro p hp
        have hpp := Nat.prime_of_mem_primeFactors hp
        have hpn : p ∣ n := (Nat.dvd_of_mem_primeFactors hp).trans (Nat.div_dvd_of_dvd hdn)
        have hpm : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hpp, hpn, by omega⟩
        rw [← hrad_eq]
        have hsp : ∀ q ∈ n.primeFactors, Nat.Prime q := fun q hq => Nat.prime_of_mem_primeFactors hq
        rw [primeFactors_prod_primes hsp]; exact hpm
      have heq_s : (∑ n ∈ ((Finset.Icc 1 W).filter (fun n => Nat.Coprime n m)).filter (fun n => rad n = d),
            (1 : ℝ) / (n : ℝ)) =
          ∑ k ∈ (((Finset.Icc 1 W).filter (fun n => Nat.Coprime n m)).filter (fun n => rad n = d)).image (fun n => n / d),
            ((1 : ℝ) / (d : ℝ)) * ((1 : ℝ) / (k : ℝ)) := by
        rw [Finset.sum_image hinj]
        refine Finset.sum_congr rfl fun n hn => ?_
        have hdn : d ∣ n := (Finset.mem_filter.mp hn).2 ▸ Nat.prod_primeFactors_dvd n
        have hmul : (d : ℝ) * ((n / d : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast Nat.mul_div_cancel' hdn
        rw [← hmul]; field_simp
      rw [heq_s]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    refine hfib.trans ?_
    have hsm := sum_inv_smooth_le W d.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)
    have hprod_eq : ((1 : ℝ) / (d : ℝ)) * ∏ p ∈ d.primeFactors, (1 - (1 : ℝ) / (p : ℝ))⁻¹ =
        (1 : ℝ) / (Nat.totient d : ℝ) := by
      rw [totient_eq_mul_prod_factors_real d]
      simp only [one_div, mul_inv, Finset.prod_inv_distrib]
    calc
      ((1 : ℝ) / (d : ℝ)) * ∑ k ∈ (Finset.Icc 1 W).filter (fun k => k.primeFactors ⊆ d.primeFactors), (1 : ℝ) / (k : ℝ)
        ≤ ((1 : ℝ) / (d : ℝ)) * ∏ p ∈ d.primeFactors, (1 - (1 : ℝ) / (p : ℝ))⁻¹ :=
          mul_le_mul_of_nonneg_left hsm (by positivity)
      _ = (1 : ℝ) / (Nat.totient d : ℝ) := hprod_eq
  -- Step 2: log(W+1) ≤ ∑_{n ≤ W} 1/n ≤ (m / φ(m)) * ∑_{b ≤ W, Coprime b m} 1/b
  have h2 : Real.log ((W : ℝ) + 1) ≤
      ((m : ℝ) / (Nat.totient m : ℝ)) *
        ∑ b ∈ (Finset.Icc 1 W).filter (fun b => Nat.Coprime b m), (1 : ℝ) / (b : ℝ) := by
    refine (sum_inv_Icc_ge W).trans ?_
    -- Split each n ∈ Icc 1 W as n = a * b where a is m-smooth and Coprime b m
    let smoothPart : ℕ → ℕ := fun n => ∏ p ∈ m.primeFactors, p ^ (n.factorization p)
    have hsmooth_dvd : ∀ n : ℕ, smoothPart n ∣ n := by
      intro n
      have hgen : ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) → (∏ p ∈ S, p ^ n.factorization p) ∣ n := by
        intro S hS
        induction S using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          have hap : Nat.Prime a := hS a (Finset.mem_insert_self a s)
          have hsp : ∀ p ∈ s, Nat.Prime p := fun p hp => hS p (Finset.mem_insert_of_mem hp)
          rw [Finset.prod_insert ha]
          have hcop : Nat.Coprime (a ^ n.factorization a) (∏ p ∈ s, p ^ n.factorization p) :=
            Nat.Coprime.prod_right fun p hp =>
              ((hap.coprime_iff_not_dvd.mpr fun hd =>
                ha (((Nat.prime_dvd_prime_iff_eq hap (hsp p hp)).mp hd) ▸ hp)).pow _ _)
          exact hcop.mul_dvd_of_dvd_of_dvd (Nat.ordProj_dvd n a) (ih hsp)
      exact hgen m.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)
    let A_sm := (Finset.Icc 1 W).filter (fun a => a.primeFactors ⊆ m.primeFactors)
    let B_cop := (Finset.Icc 1 W).filter (fun b => Nat.Coprime b m)
    have hsplit_map : ∀ n ∈ Finset.Icc 1 W, (smoothPart n, n / smoothPart n) ∈ A_sm ×ˢ B_cop := by
      intro n hn
      obtain ⟨hn1, hnW⟩ := Finset.mem_Icc.mp hn
      have hn0 : n ≠ 0 := by omega
      have hsp_dvd : smoothPart n ∣ n := hsmooth_dvd n
      have hsp_pos : 0 < smoothPart n :=
        Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
      have hsp_le : smoothPart n ≤ W := (Nat.le_of_dvd (by omega) hsp_dvd).trans hnW
      have hsp_pf : (smoothPart n).primeFactors ⊆ m.primeFactors := by
        intro p hp
        have hpp := Nat.prime_of_mem_primeFactors hp
        have hpd : p ∣ ∏ q ∈ m.primeFactors, q ^ n.factorization q := Nat.dvd_of_mem_primeFactors hp
        obtain ⟨q, hqm, hpq⟩ := hpp.prime.exists_mem_finset_dvd hpd
        have hqp := Nat.prime_of_mem_primeFactors hqm
        have hpeq : p = q := (Nat.prime_dvd_prime_iff_eq hpp hqp).mp (hpp.dvd_of_dvd_pow hpq)
        rwa [hpeq]
      have hb_pos : 0 < n / smoothPart n := Nat.div_pos (Nat.le_of_dvd (by omega) hsp_dvd) hsp_pos
      have hb_le : n / smoothPart n ≤ W := (Nat.div_le_self n _).trans hnW
      have hb_cop : Nat.Coprime (n / smoothPart n) m := by
        refine Nat.coprime_of_dvd fun p hpp hpb hpm => ?_
        have hpm_mem : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hpp, hpm, hm.ne'⟩
        have hpow_dvd_sp : p ^ n.factorization p ∣ smoothPart n :=
          Finset.dvd_prod_of_mem (fun q => q ^ n.factorization q) hpm_mem
        have h1 : p ^ (n.factorization p + 1) ∣ n := by
          rw [pow_succ]
          have := mul_dvd_mul hpow_dvd_sp hpb
          rwa [Nat.mul_div_cancel' hsp_dvd] at this
        have := (Nat.Prime.pow_dvd_iff_le_factorization hpp hn0).mp h1
        omega
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hsp_pos, hsp_le⟩, hsp_pf⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hb_pos, hb_le⟩, hb_cop⟩⟩
    have hinj : Set.InjOn (fun n => (smoothPart n, n / smoothPart n)) (↑(Finset.Icc 1 W) : Set ℕ) := by
      intro n₁ h1 n₂ h2 heq
      have hd1 : smoothPart n₁ ∣ n₁ := hsmooth_dvd n₁
      have hd2 : smoothPart n₂ ∣ n₂ := hsmooth_dvd n₂
      have ha : smoothPart n₁ = smoothPart n₂ := congrArg Prod.fst heq
      have hb : n₁ / smoothPart n₁ = n₂ / smoothPart n₂ := congrArg Prod.snd heq
      calc
        n₁ = smoothPart n₁ * (n₁ / smoothPart n₁) := (Nat.mul_div_cancel' hd1).symm
        _ = smoothPart n₂ * (n₂ / smoothPart n₂) := by rw [hb, ha]
        _ = n₂ := Nat.mul_div_cancel' hd2
    have hprod_le : (∑ n ∈ Finset.Icc 1 W, (1 : ℝ) / (n : ℝ)) ≤
        (∑ a ∈ A_sm, (1 : ℝ) / (a : ℝ)) * (∑ b ∈ B_cop, (1 : ℝ) / (b : ℝ)) := by
      rw [Finset.sum_mul_sum, ← Finset.sum_product']
      let g : ℕ → ℕ × ℕ := fun n => (smoothPart n, n / smoothPart n)
      have heq_s : (∑ n ∈ Finset.Icc 1 W, (1 : ℝ) / (n : ℝ)) =
          ∑ x ∈ (Finset.Icc 1 W).image g,
            ((1 : ℝ) / (x.1 : ℝ)) * ((1 : ℝ) / (x.2 : ℝ)) := by
        rw [Finset.sum_image hinj]
        refine Finset.sum_congr rfl fun n hn => ?_
        dsimp only [g]
        have hd : smoothPart n ∣ n := hsmooth_dvd n
        have hmul : (smoothPart n : ℝ) * ((n / smoothPart n : ℕ) : ℝ) = (n : ℝ) := by
          exact_mod_cast Nat.mul_div_cancel' hd
        rw [← hmul]; field_simp
      rw [heq_s]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hsplit_map)
        (fun _ _ _ => by positivity)
    refine hprod_le.trans ?_
    have hsm_le : (∑ a ∈ A_sm, (1 : ℝ) / (a : ℝ)) ≤ (m : ℝ) / (Nat.totient m : ℝ) := by
      refine (sum_inv_smooth_le W m.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)).trans_eq ?_
      have hr : (Nat.totient m : ℝ) = (m : ℝ) * ∏ p ∈ m.primeFactors, (1 - (1 : ℝ) / (p : ℝ)) := by
        simpa [one_div] using totient_eq_mul_prod_factors_real m
      rw [hr, div_mul_eq_div_div, div_self hmR.ne', one_div, Finset.prod_inv_distrib]
    exact mul_le_mul_of_nonneg_right hsm_le (Finset.sum_nonneg fun _ _ => by positivity)
  have h3 := (div_le_iff₀' (div_pos hmR hphiR)).mpr h2
  have hinv_eq : ((m : ℝ) / (Nat.totient m : ℝ))⁻¹ * Real.log ((W : ℝ) + 1) =
      ((Nat.totient m : ℝ) / (m : ℝ)) * Real.log ((W : ℝ) + 1) := by
    rw [inv_div]
  rw [← hinv_eq]
  exact ((div_eq_inv_mul _ _).symm.trans_le h3).trans h1

/-- 1-residue sieve denominator lower bound: `log (z + 1) ≤ ∑_{d ≤ z, Squarefree d} 1 / φ(d)`. -/
lemma sum_squarefree_inv_totient_ge (z : ℕ) :
    Real.log ((z : ℝ) + 1) ≤
      ∑ d ∈ (Finset.Icc 1 z).filter Squarefree, (1 : ℝ) / (Nat.totient d : ℝ) := by
  have h := sum_squarefree_coprime_inv_totient_ge z (m := 1) one_pos
  simpa using h

/-- 2-residue sieve denominator lower bound for shifted primes `p, p + h`:
`ω_h(p) = 1` if `p ∣ 2h`, else `2`. -/
def twoSieveWeight (h p : ℕ) : ℕ := if p ∣ 2 * h then 1 else 2

lemma sum_twoSieve_denom_ge {h z : ℕ} (hh : 0 < h) :
    ((Nat.totient h : ℝ) / (2 * (h : ℝ))) * (Real.log ((Nat.sqrt z : ℝ) + 1)) ^ 2 ≤
      ∑ d ∈ (Finset.Icc 1 z).filter Squarefree,
        ∏ p ∈ d.primeFactors,
          ((twoSieveWeight h p : ℝ) / ((p : ℝ) - (twoSieveWeight h p : ℝ))) := by
  set W : ℕ := Nat.sqrt z
  have hS1 := sum_squarefree_inv_totient_ge W
  have hS2 := sum_squarefree_coprime_inv_totient_ge W (m := 2 * h) (by omega)
  have hphi2h : (Nat.totient h : ℝ) / (2 * (h : ℝ)) ≤ (Nat.totient (2 * h) : ℝ) / ((2 * h : ℕ) : ℝ) := by
    have hhR : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
    by_cases h2d : 2 ∣ h
    · have hpf : (2 * h).primeFactors = h.primeFactors := by
        rw [Nat.primeFactors_mul (by norm_num) hh.ne', Nat.prime_two.primeFactors]
        ext p; simp only [Finset.mem_union, Finset.mem_singleton]
        exact ⟨fun hp => hp.elim (fun h => h ▸ Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2d, hh.ne'⟩) id,
          Or.inr⟩
      have h1 := totient_eq_mul_prod_factors_real (2 * h)
      have h2 := totient_eq_mul_prod_factors_real h
      rw [hpf] at h1
      have hdiv1 : (Nat.totient (2 * h) : ℝ) / ((2 * h : ℕ) : ℝ) =
          ∏ p ∈ h.primeFactors, (1 - ((p : ℝ))⁻¹) := by
        rw [h1, mul_div_cancel_left₀ _ (by positivity)]
      have hdiv2 : (Nat.totient h : ℝ) / (h : ℝ) = ∏ p ∈ h.primeFactors, (1 - ((p : ℝ))⁻¹) := by
        rw [h2, mul_div_cancel_left₀ _ hhR.ne']
      rw [hdiv1, ← hdiv2]
      have hphi_nn : (0 : ℝ) ≤ (Nat.totient h : ℝ) := Nat.cast_nonneg _
      rw [div_le_div_iff₀ (by positivity) hhR]
      nlinarith
    · have hcop : Nat.Coprime 2 h := Nat.prime_two.coprime_iff_not_dvd.mpr h2d
      rw [Nat.totient_mul hcop, Nat.totient_two, one_mul]
      push_cast; exact le_rfl
  have hlog_nn : 0 ≤ Real.log ((W : ℝ) + 1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) W])
  have hprod_ge : ((Nat.totient h : ℝ) / (2 * (h : ℝ))) * (Real.log ((W : ℝ) + 1)) ^ 2 ≤
      (∑ d₁ ∈ (Finset.Icc 1 W).filter Squarefree, (1 : ℝ) / (Nat.totient d₁ : ℝ)) *
      (∑ d₂ ∈ (Finset.Icc 1 W).filter (fun d => Squarefree d ∧ Nat.Coprime d (2 * h)),
        (1 : ℝ) / (Nat.totient d₂ : ℝ)) := by
    have h2' : ((Nat.totient h : ℝ) / (2 * (h : ℝ))) * Real.log ((W : ℝ) + 1) ≤
        ∑ d₂ ∈ (Finset.Icc 1 W).filter (fun d => Squarefree d ∧ Nat.Coprime d (2 * h)),
          (1 : ℝ) / (Nat.totient d₂ : ℝ) :=
      (mul_le_mul_of_nonneg_right hphi2h hlog_nn).trans hS2
    calc
      ((Nat.totient h : ℝ) / (2 * (h : ℝ))) * (Real.log ((W : ℝ) + 1)) ^ 2
        = Real.log ((W : ℝ) + 1) * (((Nat.totient h : ℝ) / (2 * (h : ℝ))) * Real.log ((W : ℝ) + 1)) := by ring
      _ ≤ _ := mul_le_mul hS1 h2' (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
  refine hprod_ge.trans ?_
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  let S₁ := (Finset.Icc 1 W).filter Squarefree
  let S₂ := (Finset.Icc 1 W).filter (fun d => Squarefree d ∧ Nat.Coprime d (2 * h))
  let D := (Finset.Icc 1 z).filter Squarefree
  have hmaps : ∀ x ∈ S₁ ×ˢ S₂, Nat.lcm x.1 x.2 ∈ D := by
    intro x hx
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hx
    obtain ⟨h1I, h1sq⟩ := Finset.mem_filter.mp h1
    obtain ⟨h2I, h2sq, _⟩ := Finset.mem_filter.mp h2
    have h1_pos : 0 < x.1 := (Finset.mem_Icc.mp h1I).1
    have h2_pos : 0 < x.2 := (Finset.mem_Icc.mp h2I).1
    have hlcm_pos : 0 < Nat.lcm x.1 x.2 := Nat.lcm_pos h1_pos h2_pos
    have hlcm_le : Nat.lcm x.1 x.2 ≤ z := by
      have hle_mul : Nat.lcm x.1 x.2 ≤ x.1 * x.2 :=
        Nat.le_of_dvd (Nat.mul_pos h1_pos h2_pos) (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
      have hW2 : W * W ≤ z := Nat.sqrt_le z
      exact hle_mul.trans ((Nat.mul_le_mul (Finset.mem_Icc.mp h1I).2 (Finset.mem_Icc.mp h2I).2).trans hW2)
    have hlcm_sq : Squarefree (Nat.lcm x.1 x.2) := by
      intro r hr
      by_contra hnu
      have hr1 : r ≠ 1 := fun h => hnu (h ▸ isUnit_one)
      obtain ⟨p, hpp, hpr⟩ := Nat.exists_prime_and_dvd hr1
      have hsq : p * p ∣ Nat.lcm x.1 x.2 := (mul_dvd_mul hpr hpr).trans hr
      have hfac := Nat.factorization_lcm h1_pos.ne' h2_pos.ne'
      have h2le : 2 ≤ (Nat.lcm x.1 x.2).factorization p := by
        rw [← pow_two] at hsq
        exact (hpp.pow_dvd_iff_le_factorization hlcm_pos.ne').mp hsq
      rw [hfac, Finsupp.sup_apply] at h2le
      rcases le_max_iff.mp h2le with hle1 | hle2
      · have h1d : p * p ∣ x.1 := by rw [← pow_two]; exact (hpp.pow_dvd_iff_le_factorization h1_pos.ne').mpr hle1
        exact hpp.ne_one (Nat.isUnit_iff.mp (h1sq p h1d))
      · have h2d : p * p ∣ x.2 := by rw [← pow_two]; exact (hpp.pow_dvd_iff_le_factorization h2_pos.ne').mpr hle2
        exact hpp.ne_one (Nat.isUnit_iff.mp (h2sq p h2d))
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hlcm_pos, hlcm_le⟩, hlcm_sq⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_le_sum fun d hd => ?_
  obtain ⟨hdI, hdsq⟩ := Finset.mem_filter.mp hd
  have hd_pos : 0 < d := (Finset.mem_Icc.mp hdI).1
  -- Biject fiber {(d₁, d₂) : lcm d₁ d₂ = d, Coprime d₂ (2h)} into subsets of d.primeFactors
  let P_d := d.primeFactors
  let P_cop := P_d.filter (fun p => ¬ p ∣ 2 * h)
  -- Every (d₁, d₂) in the fiber has d₁ = ∏_{p ∈ A} p, d₂ = ∏_{p ∈ B} p with A ∪ B = P_d and B ⊆ P_cop
  let fpair : ℕ × ℕ → Finset ℕ × Finset ℕ := fun x => (x.1.primeFactors, x.2.primeFactors)
  have hf_inj : Set.InjOn fpair (↑((S₁ ×ˢ S₂).filter (fun x => Nat.lcm x.1 x.2 = d)) : Set (ℕ × ℕ)) := by
    intro x₁ hx₁ x₂ hx₂ heq
    have h1 := (Finset.mem_product.mp (Finset.mem_filter.mp hx₁).1)
    have h2 := (Finset.mem_product.mp (Finset.mem_filter.mp hx₂).1)
    have h11 := (Finset.mem_filter.mp h1.1).2
    have h12 := (Finset.mem_filter.mp h1.2).2.1
    have h21 := (Finset.mem_filter.mp h2.1).2
    have h22 := (Finset.mem_filter.mp h2.2).2.1
    have hpf1 : x₁.1.primeFactors = x₂.1.primeFactors := congrArg Prod.fst heq
    have hpf2 : x₁.2.primeFactors = x₂.2.primeFactors := congrArg Prod.snd heq
    ext
    · rw [← Nat.prod_primeFactors_of_squarefree h11, ← Nat.prod_primeFactors_of_squarefree h21, hpf1]
    · rw [← Nat.prod_primeFactors_of_squarefree h12, ← Nat.prod_primeFactors_of_squarefree h22, hpf2]
  -- Define the product of local factors over p ∈ P_d
  let loc : ℕ → ℝ := fun p =>
    if p ∣ 2 * h then (1 : ℝ) / ((p : ℝ) - 1)
    else (2 * (p : ℝ) - 1) / (((p : ℝ) - 1) ^ 2)
  have hloc_eq : (∏ p ∈ P_d, loc p) =
      ∑ AB ∈ (P_d.powerset ×ˢ P_cop.powerset).filter (fun AB => AB.1 ∪ AB.2 = P_d),
        (∏ p ∈ AB.1, (1 : ℝ) / ((p : ℝ) - 1)) * (∏ p ∈ AB.2, (1 : ℝ) / ((p : ℝ) - 1)) := by
    -- Expand ∏_{p ∈ P_d} (sum over choices of whether p ∈ A and/or p ∈ B)
    have hchoice : ∀ p ∈ P_d, loc p =
        ∑ c ∈ (if p ∣ 2 * h then ({(true, false)} : Finset (Bool × Bool))
          else {(true, false), (false, true), (true, true)}),
          (if c.1 then (1 : ℝ) / ((p : ℝ) - 1) else 1) *
          (if c.2 then (1 : ℝ) / ((p : ℝ) - 1) else 1) := by
      intro p hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      dsimp only [loc]
      split_ifs with hdiv
      · simp
      · rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
        simp only [Bool.false_eq_true, ↓reduceIte, mul_one, one_mul]
        field_simp [show (p : ℝ) - 1 ≠ 0 by linarith]
        ring
    rw [Finset.prod_congr rfl hchoice, Finset.prod_sum]
    refine Finset.sum_bij
      (fun f _ => (P_d.filter (fun p => ∃ hp : p ∈ P_d, (f p hp).1 = true),
        P_d.filter (fun p => ∃ hp : p ∈ P_d, (f p hp).2 = true)))
      ?_ ?_ ?_ ?_
    · intro f hf
      have hf_mem := Finset.mem_pi.mp hf
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),
        Finset.mem_powerset.mpr ?_⟩, ?_⟩
      · intro p hp
        obtain ⟨hpP, _, hp2⟩ := Finset.mem_filter.mp hp
        refine Finset.mem_filter.mpr ⟨hpP, fun hdiv => ?_⟩
        have hfc := hf_mem p hpP
        simp only [hdiv, ↓reduceIte, Finset.mem_singleton] at hfc
        rw [hfc] at hp2; simp at hp2
      · ext p; simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro hpP
          have hfc := hf_mem p hpP
          split_ifs at hfc with hdiv
          · simp only [Finset.mem_singleton] at hfc; left; exact ⟨hpP, hpP, by rw [hfc]⟩
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hfc
            rcases hfc with h | h | h
            · left; exact ⟨hpP, hpP, by rw [h]⟩
            · right; exact ⟨hpP, hpP, by rw [h]⟩
            · left; exact ⟨hpP, hpP, by rw [h]⟩
    · intro f₁ hf₁ f₂ hf₂ heq
      ext p hp
      · have h1 := congrArg (fun S => p ∈ S.1) heq
        simp only [Finset.mem_filter, hp, true_and, eq_iff_iff] at h1
        cases hf1v : (f₁ p hp).1 <;> cases hf2v : (f₂ p hp).1 <;> simp_all
      · have h2 := congrArg (fun S => p ∈ S.2) heq
        simp only [Finset.mem_filter, hp, true_and, eq_iff_iff] at h2
        cases hf1v : (f₁ p hp).2 <;> cases hf2v : (f₂ p hp).2 <;> simp_all
    · intro AB hAB
      obtain ⟨hprod_m, hunion⟩ := Finset.mem_filter.mp hAB
      obtain ⟨hA_sub, hB_sub⟩ := Finset.mem_product.mp hprod_m
      have hA := Finset.mem_powerset.mp hA_sub
      have hB := Finset.mem_powerset.mp hB_sub
      refine ⟨fun p _ => (decide (p ∈ AB.1), decide (p ∈ AB.2)), ?_, ?_⟩
      · refine Finset.mem_pi.mpr fun p hp => ?_
        have hmem_u : p ∈ AB.1 ∨ p ∈ AB.2 := Finset.mem_union.mp (hunion.symm ▸ hp)
        split_ifs with hdiv
        · have hpnotB : p ∉ AB.2 := fun hpB => (Finset.mem_filter.mp (hB hpB)).2 hdiv
          have hpA : p ∈ AB.1 := hmem_u.resolve_right hpnotB
          simp [hpA, hpnotB]
        · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, decide_eq_true_eq,
            decide_eq_false_iff_not]
          by_cases h1 : p ∈ AB.1 <;> by_cases h2 : p ∈ AB.2
          · exact Or.inr (Or.inr ⟨h1, h2⟩)
          · exact Or.inl ⟨h1, h2⟩
          · exact Or.inr (Or.inl ⟨h1, h2⟩)
          · exact (hmem_u.elim h1 h2).elim
      · ext p
        · simp only [Finset.mem_filter, decide_eq_true_eq]
          exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨hA h, hA h, h⟩⟩
        · simp only [Finset.mem_filter, decide_eq_true_eq]
          exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨(Finset.mem_filter.mp (hB h)).1, (Finset.mem_filter.mp (hB h)).1, h⟩⟩
    · intro f _
      rw [Finset.prod_mul_distrib]
      congr 1
      · rw [Finset.prod_filter, ← Finset.prod_attach (s := P_d)]
        exact Finset.prod_congr rfl fun x _ => by simp [x.2]
      · rw [Finset.prod_filter, ← Finset.prod_attach (s := P_d)]
        exact Finset.prod_congr rfl fun x _ => by simp [x.2]
  have hfib_le_loc : (∑ x ∈ (S₁ ×ˢ S₂).filter (fun x => Nat.lcm x.1 x.2 = d),
      ((1 : ℝ) / (Nat.totient x.1 : ℝ)) * ((1 : ℝ) / (Nat.totient x.2 : ℝ))) ≤ ∏ p ∈ P_d, loc p := by
    rw [hloc_eq]
    have hsub : ((S₁ ×ˢ S₂).filter (fun x => Nat.lcm x.1 x.2 = d)).image fpair ⊆
        (P_d.powerset ×ˢ P_cop.powerset).filter (fun AB => AB.1 ∪ AB.2 = P_d) := by
      intro AB hAB
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hAB
      obtain ⟨hxP, hlcm⟩ := Finset.mem_filter.mp hx
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hxP
      obtain ⟨h1I, _⟩ := Finset.mem_filter.mp h1
      obtain ⟨h2I, _, h2cop⟩ := Finset.mem_filter.mp h2
      have h10 : x.1 ≠ 0 := by have := (Finset.mem_Icc.mp h1I).1; omega
      have h20 : x.2 ≠ 0 := by have := (Finset.mem_Icc.mp h2I).1; omega
      have hunion : x.1.primeFactors ∪ x.2.primeFactors = P_d := by
        dsimp only [P_d]; rw [← hlcm]
        ext p; simp only [Finset.mem_union, Nat.mem_primeFactors, ne_eq, Nat.lcm_pos (Nat.pos_of_ne_zero h10) (Nat.pos_of_ne_zero h20) |>.ne',
          not_false_eq_true, and_true, h10, h20]
        constructor
        · rintro (⟨hp, hd1⟩ | ⟨hp, hd2⟩)
          · exact ⟨hp, hd1.trans (Nat.dvd_lcm_left _ _)⟩
          · exact ⟨hp, hd2.trans (Nat.dvd_lcm_right _ _)⟩
        · rintro ⟨hp, hdl⟩
          have hfac := Nat.factorization_lcm h10 h20
          have h1le : 1 ≤ (Nat.lcm x.1 x.2).factorization p := by
            have hdl' : p ^ 1 ∣ Nat.lcm x.1 x.2 := by simpa only [pow_one] using hdl
            exact (hp.pow_dvd_iff_le_factorization (Nat.lcm_pos (Nat.pos_of_ne_zero h10) (Nat.pos_of_ne_zero h20)).ne').mp hdl'
          rw [hfac, Finsupp.sup_apply] at h1le
          rcases le_max_iff.mp h1le with hle1 | hle2
          · left; exact ⟨hp, by simpa using (hp.pow_dvd_iff_le_factorization h10).mpr hle1⟩
          · right; exact ⟨hp, by simpa using (hp.pow_dvd_iff_le_factorization h20).mpr hle2⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr (hunion ▸ Finset.subset_union_left),
        Finset.mem_powerset.mpr ?_⟩, hunion⟩
      intro p hp
      refine Finset.mem_filter.mpr ⟨hunion ▸ Finset.mem_union_right _ hp, fun hdiv => ?_⟩
      have hpp := Nat.prime_of_mem_primeFactors hp
      exact hpp.not_dvd_one (h2cop.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) hdiv)
    have heq_img : (∑ x ∈ (S₁ ×ˢ S₂).filter (fun x => Nat.lcm x.1 x.2 = d),
        ((1 : ℝ) / (Nat.totient x.1 : ℝ)) * ((1 : ℝ) / (Nat.totient x.2 : ℝ))) =
        ∑ AB ∈ ((S₁ ×ˢ S₂).filter (fun x => Nat.lcm x.1 x.2 = d)).image fpair,
          (∏ p ∈ AB.1, (1 : ℝ) / ((p : ℝ) - 1)) * (∏ p ∈ AB.2, (1 : ℝ) / ((p : ℝ) - 1)) := by
      rw [Finset.sum_image hf_inj]
      refine Finset.sum_congr rfl fun x hx => ?_
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hx).1
      have h1sq := (Finset.mem_filter.mp h1).2
      have h2sq := (Finset.mem_filter.mp h2).2.1
      rw [totient_eq_prod_primeFactors_of_squarefree h1sq, totient_eq_prod_primeFactors_of_squarefree h2sq,
        Nat.cast_prod, Nat.cast_prod, one_div, one_div, ← Finset.prod_inv_distrib, ← Finset.prod_inv_distrib]
      congr 1
      · refine Finset.prod_congr rfl fun p hp => ?_
        rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_lt.le, Nat.cast_one, one_div]
      · refine Finset.prod_congr rfl fun p hp => ?_
        rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_lt.le, Nat.cast_one, one_div]
    rw [heq_img]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun AB hAB _ => by
      obtain ⟨hA, hB⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hAB).1
      refine mul_nonneg (Finset.prod_nonneg fun p hp => ?_) (Finset.prod_nonneg fun p hp => ?_)
      · have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hA hp)).two_le
        have : 0 ≤ (p : ℝ) - 1 := by linarith
        positivity
      · have : (2 : ℝ) ≤ (p : ℝ) := by
          exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_powerset.mp hB hp)).1).two_le
        have : 0 ≤ (p : ℝ) - 1 := by linarith
        positivity
  refine hfib_le_loc.trans ?_
  have hprod_mono : ∀ (S : Finset ℕ) (f g : ℕ → ℝ),
      (∀ p ∈ S, 0 ≤ f p) → (∀ p ∈ S, f p ≤ g p) → ∏ p ∈ S, f p ≤ ∏ p ∈ S, g p := by
    intro S f g hf hfg
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
        (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))
  refine hprod_mono P_d _ _ (fun p hp => ?_) (fun p hp => ?_)
  · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have h1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have h2 : (0 : ℝ) < 2 * (p : ℝ) - 1 := by linarith
    dsimp only [loc]; split_ifs <;> positivity
  · have hpp := Nat.prime_of_mem_primeFactors hp
    dsimp only [loc, twoSieveWeight]
    split_ifs with hdiv
    · simp
    · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
        have hne2 : p ≠ 2 := fun h2 => hdiv (h2 ▸ dvd_mul_right 2 h)
        have := hpp.two_le
        exact_mod_cast (show 3 ≤ p by omega)
      push_cast
      rw [div_le_div_iff₀ (by nlinarith) (by linarith)]
      nlinarith

/-! ## Section 2: Montgomery's Large Sieve Sifting Theorem -/

/-- Orthogonality of `Ex (n * a / p)` on `a ∈ range p` for a prime `p`. -/
private lemma sum_Ex_mod_prime {p : ℕ} [NeZero p] (hp : Nat.Prime p) (w : ℕ → ℂ) (A : Finset ℕ) :
    (∑ a ∈ Finset.range p, ‖∑ n ∈ A, w n * Ex ((n : ℝ) * (a : ℝ) / (p : ℝ))‖ ^ 2) =
      (p : ℝ) * ∑ r : ZMod p, ‖∑ n ∈ A.filter (fun (n : ℕ) => (n : ZMod p) = r), w n‖ ^ 2 := by
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hex_orth : ∀ (m : ℤ), (∑ a ∈ Finset.range p, Ex ((m : ℝ) * (a : ℝ) / (p : ℝ))) =
      if ((m : ℤ) : ZMod p) = 0 then (p : ℂ) else 0 := by
    intro m
    let ζ : ℂ := Ex ((m : ℝ) / (p : ℝ))
    have hrew : (∑ a ∈ Finset.range p, Ex ((m : ℝ) * (a : ℝ) / (p : ℝ))) =
        ∑ a ∈ Finset.range p, ζ ^ a := by
      refine Finset.sum_congr rfl fun a _ => ?_
      dsimp only [ζ, Ex]
      rw [← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    rw [hrew]
    by_cases h0 : ((m : ℤ) : ZMod p) = 0
    · simp only [h0, ↓reduceIte]
      obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd m p).mp h0
      have hζ1 : ζ = 1 := by
        dsimp only [ζ, Ex]
        have hm : (m : ℝ) / (p : ℝ) = (k : ℝ) := by
          have : (m : ℝ) = (p : ℝ) * (k : ℝ) := by exact_mod_cast hk
          rw [this]; field_simp [hp0.ne']
        rw [hm]
        simpa [mul_comm, mul_left_comm, mul_assoc] using Complex.exp_int_mul_two_pi_mul_I k
      simp [hζ1]
    · simp only [h0, ↓reduceIte]
      have hζ_ne1 : ζ ≠ 1 := by
        intro h1
        dsimp only [ζ, Ex] at h1
        rw [Complex.exp_eq_one_iff] at h1
        obtain ⟨k, hk⟩ := h1
        have hpi : (2 * Real.pi : ℂ) * Complex.I ≠ 0 :=
          mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
        have hm : ((m : ℝ) / (p : ℝ) : ℂ) = (k : ℂ) := by
          apply mul_right_cancel₀ hpi
          calc
            ((m : ℝ) / (p : ℝ) : ℂ) * ((2 * Real.pi : ℂ) * Complex.I)
              = (((2 * Real.pi * ((m : ℝ) / (p : ℝ)) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
            _ = (k : ℂ) * ((2 * Real.pi : ℂ) * Complex.I) := hk
        have hmR : (m : ℝ) / (p : ℝ) = (k : ℝ) := by exact_mod_cast hm
        have hmk : m = (p : ℤ) * k := by
          have : (m : ℝ) = (p : ℝ) * (k : ℝ) := by
            have := congrArg (· * (p : ℝ)) hmR
            field_simp [hp0.ne'] at this; linarith
          exact_mod_cast this
        exact h0 ((ZMod.intCast_zmod_eq_zero_iff_dvd m p).mpr ⟨k, hmk⟩)
      rw [geom_sum_eq hζ_ne1]
      have hζp : ζ ^ p = 1 := by
        dsimp only [ζ, Ex]
        rw [← Complex.exp_nat_mul]
        have harg : (p : ℂ) * (((2 * Real.pi * ((m : ℝ) / (p : ℝ)) : ℝ) : ℂ) * Complex.I) =
            (m : ℂ) * (2 * Real.pi * Complex.I) := by
          push_cast; field_simp [hpC]
        rw [harg]; exact Complex.exp_int_mul_two_pi_mul_I m
      rw [hζp, sub_self, zero_div]
  -- Expand ‖∑‖^2 = (∑ * conj ∑).re on both sides
  have hnorm_sq : ∀ z : ℂ, (‖z‖ ^ 2 : ℝ) = (z * star z).re := fun z => by
    rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hLHS : (∑ a ∈ Finset.range p, ‖∑ n ∈ A, w n * Ex ((n : ℝ) * (a : ℝ) / (p : ℝ))‖ ^ 2) =
      (∑ n₁ ∈ A, ∑ n₂ ∈ A, w n₁ * star (w n₂) *
        (if (((n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ZMod p) = 0 then (p : ℂ) else 0)).re := by
    simp_rw [hnorm_sq, ← Complex.re_sum]
    congr 1
    have hstep : ∀ a ∈ Finset.range p,
        (∑ n ∈ A, w n * Ex ((n : ℝ) * (a : ℝ) / (p : ℝ))) *
          star (∑ n ∈ A, w n * Ex ((n : ℝ) * (a : ℝ) / (p : ℝ))) =
        ∑ n₁ ∈ A, ∑ n₂ ∈ A, w n₁ * star (w n₂) * Ex ((((n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ℝ) * (a : ℝ) / (p : ℝ)) := by
      intro a _
      rw [star_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun n₁ _ => Finset.sum_congr rfl fun n₂ _ => ?_
      have hconj : star (Ex ((n₂ : ℝ) * (a : ℝ) / (p : ℝ))) = Ex (-((n₂ : ℝ) * (a : ℝ) / (p : ℝ))) := by
        dsimp only [Ex]; rw [Complex.star_def, ← Complex.exp_conj]
        congr 1; simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
      rw [star_mul, hconj]
      calc
        w n₁ * Ex ((n₁ : ℝ) * (a : ℝ) / (p : ℝ)) * (Ex (-((n₂ : ℝ) * (a : ℝ) / (p : ℝ))) * star (w n₂))
          = w n₁ * star (w n₂) * (Ex ((n₁ : ℝ) * (a : ℝ) / (p : ℝ)) * Ex (-((n₂ : ℝ) * (a : ℝ) / (p : ℝ)))) := by ring
        _ = w n₁ * star (w n₂) * Ex ((((n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ℝ) * (a : ℝ) / (p : ℝ)) := by
            rw [← Ex_add]; congr 2; push_cast; ring
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
    refine Finset.sum_congr rfl fun n₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n₂ _ => ?_
    rw [← Finset.mul_sum, hex_orth]
  have hRHS : (p : ℝ) * (∑ r : ZMod p, ‖∑ n ∈ A.filter (fun (n : ℕ) => (n : ZMod p) = r), w n‖ ^ 2) =
      (∑ n₁ ∈ A, ∑ n₂ ∈ A, w n₁ * star (w n₂) *
        (if (((n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ZMod p) = 0 then (p : ℂ) else 0)).re := by
    simp_rw [hnorm_sq, ← Complex.re_sum]
    rw [show (p : ℝ) * (∑ r : ZMod p, (∑ n ∈ A.filter (fun (n : ℕ) => (n : ZMod p) = r), w n) *
          star (∑ n ∈ A.filter (fun (n : ℕ) => (n : ZMod p) = r), w n)).re =
        ((p : ℂ) * ∑ r : ZMod p, (∑ n ∈ A.filter (fun (n : ℕ) => (n : ZMod p) = r), w n) *
          star (∑ n ∈ A.filter (fun (n : ℕ) => (n : ZMod p) = r), w n)).re by simp]
    congr 1
    rw [Finset.mul_sum]
    have hstep : ∀ r : ZMod p,
        (p : ℂ) * ((∑ n ∈ A.filter (fun (n : ℕ) => (n : ZMod p) = r), w n) *
          star (∑ n ∈ A.filter (fun (n : ℕ) => (n : ZMod p) = r), w n)) =
        ∑ n₁ ∈ A, ∑ n₂ ∈ A, if (n₁ : ZMod p) = r ∧ (n₂ : ZMod p) = r then w n₁ * star (w n₂) * (p : ℂ) else 0 := by
      intro r
      rw [star_sum, Finset.sum_mul_sum, Finset.mul_sum]
      simp_rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun n₁ _ => ?_
      by_cases h1 : (n₁ : ZMod p) = r
      · simp only [h1, true_and, ↓reduceIte]
        refine Finset.sum_congr rfl fun n₂ _ => ?_
        split_ifs <;> ring
      · simp only [h1, false_and, ↓reduceIte, Finset.sum_const_zero]
    rw [Finset.sum_congr rfl (fun r _ => hstep r), Finset.sum_comm]
    refine Finset.sum_congr rfl fun n₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n₂ _ => ?_
    by_cases heq : (n₁ : ZMod p) = (n₂ : ZMod p)
    · have hz : (((n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ZMod p) = 0 := by
        push_cast; exact sub_eq_zero.mpr heq
      simp only [hz, ↓reduceIte]
      rw [Finset.sum_eq_single (n₁ : ZMod p)]
      · simp [heq]
      · intro r _ hr; simp [Ne.symm hr]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hnz : (((n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ZMod p) ≠ 0 := by
        push_cast; exact sub_ne_zero.mpr heq
      simp only [hnz, ↓reduceIte, mul_zero]
      refine Finset.sum_eq_zero fun r _ => ?_
      split_ifs with h
      · exact absurd (h.1.trans h.2.symm) heq
      · rfl
  rw [hLHS, hRHS]

/-- Single-prime sifting inequality for complex-weighted sums avoiding `Ω ⊆ ZMod p`. -/
private lemma prime_sift_step {p : ℕ} (hp : Nat.Prime p) (A : Finset ℕ) (w : ℕ → ℂ)
    (Ω : Finset (ZMod p)) (hΩ_lt : Ω.card < p)
    (havoid : ∀ n ∈ A, (n : ZMod p) ∉ Ω) :
    ((Ω.card : ℝ) / ((p : ℝ) - (Ω.card : ℝ))) * ‖∑ n ∈ A, w n‖ ^ 2 ≤
      ∑ a ∈ Finset.Ico 1 p, ‖∑ n ∈ A, w n * Ex ((n : ℝ) * (a : ℝ) / (p : ℝ))‖ ^ 2 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hsplit : Finset.range p = insert 0 (Finset.Ico 1 p) := by
    ext a; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; have := hp.pos; omega
  have horth := sum_Ex_mod_prime hp w A
  rw [hsplit, Finset.sum_insert (by simp)] at horth
  have h0 : ‖∑ n ∈ A, w n * Ex ((n : ℝ) * ((0 : ℕ) : ℝ) / (p : ℝ))‖ ^ 2 = ‖∑ n ∈ A, w n‖ ^ 2 := by
    congr 2; refine Finset.sum_congr rfl fun n _ => ?_; simp [Ex]
  rw [h0] at horth
  let Z : ZMod p → ℂ := fun r => ∑ n ∈ A.filter (fun (n : ℕ) => (n : ZMod p) = r), w n
  change ‖∑ n ∈ A, w n‖ ^ 2 + ∑ a ∈ Finset.Ico 1 p, ‖∑ n ∈ A, w n * Ex ((n : ℝ) * (a : ℝ) / (p : ℝ))‖ ^ 2 =
      (p : ℝ) * ∑ r : ZMod p, ‖Z r‖ ^ 2 at horth
  have hZ_zero : ∀ r ∈ Ω, Z r = 0 := fun r hr => by
    dsimp only [Z]
    refine Finset.sum_eq_zero fun n hn => ?_
    obtain ⟨hnA, hnr⟩ := Finset.mem_filter.mp hn
    exact absurd (hnr ▸ hr) (havoid n hnA)
  have hsum_Z : ∑ r ∈ Ωᶜ, Z r = ∑ n ∈ A, w n := by
    have h1 : ∑ r : ZMod p, Z r = ∑ n ∈ A, w n := by
      dsimp only [Z]
      exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) w
    rw [← h1]
    refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr => ?_
    exact hZ_zero r (by simpa using hr)
  have hcs : ‖∑ n ∈ A, w n‖ ^ 2 ≤ ((Ωᶜ).card : ℝ) * ∑ r ∈ Ωᶜ, ‖Z r‖ ^ 2 := by
    rw [← hsum_Z]
    have h1 := (norm_sum_le Ωᶜ Z).trans_eq rfl
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    refine h2.trans ?_
    have h3 := sq_sum_le_card_mul_sum_sq (s := Ωᶜ) (f := fun r => ‖Z r‖)
    exact h3
  have hcard_c : ((Ωᶜ).card : ℝ) = (p : ℝ) - (Ω.card : ℝ) := by
    have hnat : (Ωᶜ).card + Ω.card = p := by
      rw [Finset.card_compl, Nat.sub_add_cancel (hΩ_lt.le.trans_eq (ZMod.card p).symm), ZMod.card]
    have : ((Ωᶜ).card : ℝ) + (Ω.card : ℝ) = (p : ℝ) := by exact_mod_cast hnat
    linarith
  have hden_pos : (0 : ℝ) < (p : ℝ) - (Ω.card : ℝ) := by
    have : (Ω.card : ℝ) < (p : ℝ) := by exact_mod_cast hΩ_lt
    linarith
  have hsum_le : ∑ r ∈ Ωᶜ, ‖Z r‖ ^ 2 ≤ ∑ r : ZMod p, ‖Z r‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
  have hstep : (p : ℝ) / ((p : ℝ) - (Ω.card : ℝ)) * ‖∑ n ∈ A, w n‖ ^ 2 ≤
      (p : ℝ) * ∑ r : ZMod p, ‖Z r‖ ^ 2 := by
    rw [hcard_c] at hcs
    have hdiv : ‖∑ n ∈ A, w n‖ ^ 2 / ((p : ℝ) - (Ω.card : ℝ)) ≤ ∑ r : ZMod p, ‖Z r‖ ^ 2 :=
      ((div_le_iff₀' hden_pos).mpr hcs).trans hsum_le
    calc
      (p : ℝ) / ((p : ℝ) - (Ω.card : ℝ)) * ‖∑ n ∈ A, w n‖ ^ 2
        = (p : ℝ) * (‖∑ n ∈ A, w n‖ ^ 2 / ((p : ℝ) - (Ω.card : ℝ))) := by ring
      _ ≤ (p : ℝ) * ∑ r : ZMod p, ‖Z r‖ ^ 2 := mul_le_mul_of_nonneg_left hdiv (by positivity)
  have hdiff : (p : ℝ) / ((p : ℝ) - (Ω.card : ℝ)) - 1 = (Ω.card : ℝ) / ((p : ℝ) - (Ω.card : ℝ)) := by
    field_simp [hden_pos.ne']; ring
  linarith [hstep, horth, show ((Ω.card : ℝ) / ((p : ℝ) - (Ω.card : ℝ))) * ‖∑ n ∈ A, w n‖ ^ 2 =
      ((p : ℝ) / ((p : ℝ) - (Ω.card : ℝ))) * ‖∑ n ∈ A, w n‖ ^ 2 - ‖∑ n ∈ A, w n‖ ^ 2 by
    rw [← sub_one_mul, hdiff]]

/-- Inductive squarefree lower bound on `∑_{a coprime q} ‖∑_{n ∈ A} Ex(n a / q)‖^2`. -/
private lemma squarefree_sift_lower (A : Finset ℕ) (Ω : ∀ p : ℕ, Finset (ZMod p))
    {q : ℕ} (hq : Squarefree q)
    (hΩ_lt : ∀ p ∈ q.primeFactors, (Ω p).card < p)
    (havoid : ∀ p ∈ q.primeFactors, ∀ n ∈ A, (n : ZMod p) ∉ Ω p) :
    ((A.card : ℝ) ^ 2) *
        (∏ p ∈ q.primeFactors, ((Ω p).card : ℝ) / ((p : ℝ) - ((Ω p).card : ℝ))) ≤
      ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
        ‖∑ n ∈ A, Ex ((n : ℝ) * (a : ℝ) / (q : ℝ))‖ ^ 2 := by
  -- Induct on q.primeFactors.card
  suffices hgen : ∀ k : ℕ, ∀ q : ℕ, q.primeFactors.card = k → Squarefree q →
      (∀ p ∈ q.primeFactors, (Ω p).card < p) →
      (∀ p ∈ q.primeFactors, ∀ n ∈ A, (n : ZMod p) ∉ Ω p) →
      ((A.card : ℝ) ^ 2) *
          (∏ p ∈ q.primeFactors, ((Ω p).card : ℝ) / ((p : ℝ) - ((Ω p).card : ℝ))) ≤
        ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          ‖∑ n ∈ A, Ex ((n : ℝ) * (a : ℝ) / (q : ℝ))‖ ^ 2 from
    hgen q.primeFactors.card q rfl hq hΩ_lt havoid
  intro k
  induction k with
  | zero =>
    intro q hcard hsq _ _
    have hq1 : q = 1 := by
      have hpf0 : q.primeFactors = ∅ := Finset.card_eq_zero.mp hcard
      rw [← Nat.prod_primeFactors_of_squarefree hsq, hpf0, Finset.prod_empty]
    subst hq1
    simp only [Nat.primeFactors_one, Finset.prod_empty, mul_one, Finset.range_one, Nat.cast_one]
    have hEx0 : Ex 0 = 1 := by simp [Ex]
    simp [hEx0]
  | succ m ih =>
    intro q hcard hsq hlt hav
    have hne : q.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨p, hp⟩ := hne
    have hpp : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have hpd : p ∣ q := Nat.dvd_of_mem_primeFactors hp
    let q' : ℕ := q / p
    have hq_eq : p * q' = q := Nat.mul_div_cancel' hpd
    have hq'0 : q' ≠ 0 := fun h0 => hsq.ne_zero (by rw [← hq_eq, h0, mul_zero])
    have hcop : Nat.Coprime p q' := by
      refine hpp.coprime_iff_not_dvd.mpr fun hdiv => ?_
      have hsqp : p * p ∣ q := by
        rw [← hq_eq]; exact mul_dvd_mul_left p hdiv
      exact hpp.ne_one (Nat.isUnit_iff.mp (hsq p hsqp))
    have hsq' : Squarefree q' := ((Nat.squarefree_mul hcop).mp (hq_eq.symm ▸ hsq)).2
    have hpf_q : q.primeFactors = insert p q'.primeFactors := by
      rw [← hq_eq, Nat.primeFactors_mul hpp.ne_zero hq'0, hpp.primeFactors]
      ext x; simp
    have hp_not : p ∉ q'.primeFactors := fun h =>
      hpp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl (Nat.dvd_of_mem_primeFactors h))
    have hcard' : q'.primeFactors.card = m := by
      rw [hpf_q, Finset.card_insert_of_notMem hp_not] at hcard; omega
    have hlt' : ∀ r ∈ q'.primeFactors, (Ω r).card < r := fun r hr => hlt r (hpf_q ▸ Finset.mem_insert_of_mem hr)
    have hav' : ∀ r ∈ q'.primeFactors, ∀ n ∈ A, (n : ZMod r) ∉ Ω r :=
      fun r hr => hav r (hpf_q ▸ Finset.mem_insert_of_mem hr)
    have hih := ih q' hcard' hsq' hlt' hav'
    rw [hpf_q, Finset.prod_insert hp_not]
    have hstep_p : ∀ c ∈ (Finset.range q').filter (fun c => Nat.Coprime c q'),
        (((Ω p).card : ℝ) / ((p : ℝ) - ((Ω p).card : ℝ))) *
          ‖∑ n ∈ A, Ex ((n : ℝ) * (c : ℝ) / (q' : ℝ))‖ ^ 2 ≤
        ∑ b ∈ Finset.Ico 1 p,
          ‖∑ n ∈ A, Ex ((n : ℝ) * (c : ℝ) / (q' : ℝ)) * Ex ((n : ℝ) * (b : ℝ) / (p : ℝ))‖ ^ 2 :=
      fun c _ => prime_sift_step hpp A (fun n => Ex ((n : ℝ) * (c : ℝ) / (q' : ℝ)))
        (Ω p) (hlt p hp) (hav p hp)
    have hsum_step :
        (((Ω p).card : ℝ) / ((p : ℝ) - ((Ω p).card : ℝ))) *
          (∑ c ∈ (Finset.range q').filter (fun c => Nat.Coprime c q'),
            ‖∑ n ∈ A, Ex ((n : ℝ) * (c : ℝ) / (q' : ℝ))‖ ^ 2) ≤
        ∑ c ∈ (Finset.range q').filter (fun c => Nat.Coprime c q'),
          ∑ b ∈ Finset.Ico 1 p,
            ‖∑ n ∈ A, Ex ((n : ℝ) * (c : ℝ) / (q' : ℝ)) * Ex ((n : ℝ) * (b : ℝ) / (p : ℝ))‖ ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum hstep_p
    -- Biject (c, b) ↦ (c * p + b * q') % q onto {a < q : Coprime a q}
    have hbij :
        (∑ c ∈ (Finset.range q').filter (fun c => Nat.Coprime c q'),
          ∑ b ∈ Finset.Ico 1 p,
            ‖∑ n ∈ A, Ex ((n : ℝ) * (c : ℝ) / (q' : ℝ)) * Ex ((n : ℝ) * (b : ℝ) / (p : ℝ))‖ ^ 2) =
        ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          ‖∑ n ∈ A, Ex ((n : ℝ) * (a : ℝ) / (q : ℝ))‖ ^ 2 := by
      rw [← Finset.sum_product']
      have hq_pos : 0 < q := Nat.pos_of_ne_zero hsq.ne_zero
      refine Finset.sum_bij (fun cb _ => (cb.1 * p + cb.2 * q') % q) ?_ ?_ ?_ ?_
      · intro cb hcb
        obtain ⟨hc, hb⟩ := Finset.mem_product.mp hcb
        have hc_cop : Nat.Coprime cb.1 q' := (Finset.mem_filter.mp hc).2
        have hb_rng := Finset.mem_Ico.mp hb
        have hb_cop : Nat.Coprime cb.2 p :=
          (hpp.coprime_iff_not_dvd.mpr fun hd => by have := Nat.le_of_dvd (by omega) hd; omega).symm
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hq_pos), ?_⟩
        have hcop_mod : Nat.Coprime ((cb.1 * p + cb.2 * q') % q) q ↔ Nat.Coprime (cb.1 * p + cb.2 * q') q := by
          show Nat.gcd ((cb.1 * p + cb.2 * q') % q) q = 1 ↔ Nat.gcd (cb.1 * p + cb.2 * q') q = 1
          rw [← Nat.gcd_rec, Nat.gcd_comm]
        rw [hcop_mod, ← hq_eq, Nat.coprime_mul_iff_right]
        constructor
        · have h1 : Nat.Coprime (cb.2 * q') p := hb_cop.mul_left hcop.symm
          have h2 : Nat.Coprime (cb.2 * q' + cb.1 * p) p := by
            rw [Nat.coprime_add_mul_right_left]; exact h1
          rwa [add_comm] at h2
        · have h1 : Nat.Coprime (cb.1 * p) q' := hc_cop.mul_left hcop
          rw [Nat.coprime_add_mul_right_left]; exact h1
      · intro cb₁ h1 cb₂ h2 heq
        obtain ⟨hc₁, hb₁⟩ := Finset.mem_product.mp h1
        obtain ⟨hc₂, hb₂⟩ := Finset.mem_product.mp h2
        have hmodeq : cb₁.1 * p + cb₁.2 * q' ≡ cb₂.1 * p + cb₂.2 * q' [MOD q] := heq
        have hmod_p : cb₁.2 * q' ≡ cb₂.2 * q' [MOD p] := by
          have h1p := hmodeq.of_dvd hpd
          rwa [Nat.ModEq, Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right] at h1p
        have hmod_q' : cb₁.1 * p ≡ cb₂.1 * p [MOD q'] := by
          have h1q := hmodeq.of_dvd (hq_eq ▸ dvd_mul_left q' p)
          have hrew : ∀ u v, (u * p + v * q') % q' = (u * p) % q' := fun u v => by
            rw [Nat.add_mul_mod_self_right]
          change (cb₁.1 * p + cb₁.2 * q') % q' = (cb₂.1 * p + cb₂.2 * q') % q' at h1q
          rw [hrew, hrew] at h1q; exact h1q
        have hb_eq : cb₁.2 = cb₂.2 := by
          have h := Nat.ModEq.cancel_right_of_coprime hcop hmod_p
          change cb₁.2 % p = cb₂.2 % p at h
          rw [Nat.mod_eq_of_lt (Finset.mem_Ico.mp hb₁).2, Nat.mod_eq_of_lt (Finset.mem_Ico.mp hb₂).2] at h
          exact h
        have hc_eq : cb₁.1 = cb₂.1 := by
          have h := Nat.ModEq.cancel_right_of_coprime hcop.symm hmod_q'
          change cb₁.1 % q' = cb₂.1 % q' at h
          rw [Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hc₁).1),
            Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hc₂).1)] at h
          exact h
        exact Prod.ext hc_eq hb_eq
      · intro a ha
        obtain ⟨ha_lt, ha_cop⟩ := Finset.mem_filter.mp ha
        have : NeZero p := ⟨hpp.ne_zero⟩
        have : NeZero q' := ⟨hq'0⟩
        -- Use ZMod units cleanly!
        obtain ⟨up, hup⟩ := (ZMod.isUnit_iff_coprime p q').mpr hcop
        obtain ⟨uq', huq'⟩ := (ZMod.isUnit_iff_coprime q' p).mpr hcop.symm
        have hp_inv : ((up⁻¹ : (ZMod q')ˣ) : ZMod q') * (p : ZMod q') = 1 := by
          rw [← hup, Units.inv_mul]
        have hq'_inv : ((uq'⁻¹ : (ZMod p)ˣ) : ZMod p) * (q' : ZMod p) = 1 := by
          rw [← huq', Units.inv_mul]
        let cZ : ZMod q' := (a : ZMod q') * ((up⁻¹ : (ZMod q')ˣ) : ZMod q')
        let bZ : ZMod p := (a : ZMod p) * ((uq'⁻¹ : (ZMod p)ˣ) : ZMod p)
        have hbZ_ne : bZ ≠ 0 := by
          intro h0
          have ha0 : (a : ZMod p) = 0 := by
            have := congrArg (· * (q' : ZMod p)) h0
            simp only [bZ, mul_assoc, hq'_inv, mul_one, zero_mul] at this
            exact this
          have hpa : p ∣ a := (ZMod.natCast_eq_zero_iff a p).mp ha0
          exact hpp.not_dvd_one (ha_cop.gcd_eq_one ▸ Nat.dvd_gcd hpa hpd)
        have hcZ_cop : Nat.Coprime cZ.val q' := by
          rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
          have ha_u : IsUnit (a : ZMod q') :=
            (ZMod.isUnit_iff_coprime a q').mpr (ha_cop.coprime_dvd_right (hq_eq ▸ dvd_mul_left q' p))
          exact ha_u.mul ⟨up⁻¹, rfl⟩
        refine ⟨(cZ.val, bZ.val), ?_, ?_⟩
        · refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt cZ), hcZ_cop⟩,
            Finset.mem_Ico.mpr ⟨?_, ZMod.val_lt bZ⟩⟩
          have : bZ.val ≠ 0 := fun h => hbZ_ne ((ZMod.val_eq_zero bZ).mp h)
          omega
        · have hmod_q' : (cZ.val * p + bZ.val * q') ≡ a [MOD q'] := by
            rw [← ZMod.natCast_eq_natCast_iff]
            push_cast
            simp only [ZMod.natCast_zmod_val, ZMod.natCast_self, mul_zero, add_zero, cZ, mul_assoc, hp_inv, mul_one]
          have hmod_p : (cZ.val * p + bZ.val * q') ≡ a [MOD p] := by
            rw [← ZMod.natCast_eq_natCast_iff]
            push_cast
            simp only [ZMod.natCast_zmod_val, ZMod.natCast_self, mul_zero, zero_add, bZ, mul_assoc, hq'_inv, mul_one]
          have hmod_q : (cZ.val * p + bZ.val * q') ≡ a [MOD q] := by
            rw [← hq_eq]; exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hmod_p, hmod_q'⟩
          change (cZ.val * p + bZ.val * q') % q = a % q at hmod_q
          rwa [Nat.mod_eq_of_lt (Finset.mem_range.mp ha_lt)] at hmod_q
      · intro cb _
        congr 2
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [← Ex_add]
        have hqR : (p : ℝ) * (q' : ℝ) = (q : ℝ) := by exact_mod_cast hq_eq
        have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hpp.ne_zero
        have hq'_ne : (q' : ℝ) ≠ 0 := by exact_mod_cast hq'0
        have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast hsq.ne_zero
        set k_div : ℕ := (cb.1 * p + cb.2 * q') / q
        set k_mod : ℕ := (cb.1 * p + cb.2 * q') % q
        have hdiv_mod : (cb.1 * p + cb.2 * q' : ℕ) = q * k_div + k_mod :=
          (Nat.div_add_mod _ q).symm
        have hdiff_int : (n : ℝ) * (cb.1 : ℝ) / (q' : ℝ) + (n : ℝ) * (cb.2 : ℝ) / (p : ℝ) =
            (n : ℝ) * (k_mod : ℝ) / (q : ℝ) + (((n * k_div : ℕ) : ℤ) : ℝ) := by
          have hcast : ((cb.1 : ℝ) * (p : ℝ) + (cb.2 : ℝ) * (q' : ℝ)) =
              (q : ℝ) * (k_div : ℝ) + (k_mod : ℝ) := by
            exact_mod_cast hdiv_mod
          have hl : (n : ℝ) * (cb.1 : ℝ) / (q' : ℝ) + (n : ℝ) * (cb.2 : ℝ) / (p : ℝ) =
              (n : ℝ) * ((cb.1 : ℝ) * (p : ℝ) + (cb.2 : ℝ) * (q' : ℝ)) / (q : ℝ) := by
            rw [← hqR]; field_simp [hp_ne, hq'_ne]
          rw [hl, hcast, Int.cast_natCast, Nat.cast_mul]; field_simp [hq_ne]; ring
        rw [hdiff_int, Ex_add]
        have hEx_int : Ex ((((n * k_div : ℕ) : ℤ) : ℝ)) = 1 := by
          dsimp only [Ex]
          simpa [mul_comm, mul_left_comm, mul_assoc] using
            Complex.exp_int_mul_two_pi_mul_I (n * k_div : ℕ)
        rw [hEx_int, mul_one]
    have hfac_nn : 0 ≤ ((Ω p).card : ℝ) / ((p : ℝ) - ((Ω p).card : ℝ)) := by
      have : ((Ω p).card : ℝ) < (p : ℝ) := by exact_mod_cast hlt p hp
      have : 0 < (p : ℝ) - ((Ω p).card : ℝ) := by linarith
      positivity
    calc
      (A.card : ℝ) ^ 2 * (((Ω p).card : ℝ) / ((p : ℝ) - ((Ω p).card : ℝ)) *
          ∏ r ∈ q'.primeFactors, ((Ω r).card : ℝ) / ((r : ℝ) - ((Ω r).card : ℝ)))
        = (((Ω p).card : ℝ) / ((p : ℝ) - ((Ω p).card : ℝ))) *
            ((A.card : ℝ) ^ 2 * ∏ r ∈ q'.primeFactors, ((Ω r).card : ℝ) / ((r : ℝ) - ((Ω r).card : ℝ))) := by ring
      _ ≤ (((Ω p).card : ℝ) / ((p : ℝ) - ((Ω p).card : ℝ))) *
            (∑ c ∈ (Finset.range q').filter (fun c => Nat.Coprime c q'),
              ‖∑ n ∈ A, Ex ((n : ℝ) * (c : ℝ) / (q' : ℝ))‖ ^ 2) := mul_le_mul_of_nonneg_left hih hfac_nn
      _ ≤ _ := hsum_step.trans_eq hbij

/-- **Montgomery's Large Sieve Sifting Theorem** (from `Conjectures.Goldbach.AnalyticLargeSieve`):
If `A ⊆ Ico M (M + N)` avoids `Ω p ⊆ ZMod p` (`(Ω p).card < p`) for all primes `p ≤ z`, then
`|A| * ∑_{q ≤ z, Squarefree q} ∏_{p ∣ q} |Ω p| / (p - |Ω p|) ≤ π N + z^2`. -/
theorem large_sieve_sift {M N z : ℕ} (A : Finset ℕ) (hA : A ⊆ Finset.Ico M (M + N))
    (Ω : ∀ p : ℕ, Finset (ZMod p))
    (hΩ_lt : ∀ p : ℕ, Nat.Prime p → p ≤ z → (Ω p).card < p)
    (havoid : ∀ p : ℕ, Nat.Prime p → p ≤ z → ∀ n ∈ A, (n : ZMod p) ∉ Ω p) :
    (A.card : ℝ) * (∑ q ∈ (Finset.Icc 1 z).filter Squarefree,
        ∏ p ∈ q.primeFactors, ((Ω p).card : ℝ) / ((p : ℝ) - ((Ω p).card : ℝ))) ≤
      Real.pi * (N : ℝ) + (z : ℝ) ^ 2 := by
  by_cases hA0 : A.card = 0
  · simp only [hA0, Nat.cast_zero, zero_mul]; positivity
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hA0
  let c : ℕ → ℂ := fun n => if n ∈ A then 1 else 0
  have hLS := Conjectures.Goldbach.AnalyticLargeSieve M N z c
  have hinter : (Finset.Ico M (M + N)).filter (· ∈ A) = A := by
    rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hA]
  have hsum_c : (∑ k ∈ Finset.Ico M (M + N), ‖c k‖ ^ 2) = (A.card : ℝ) := by
    have : ∀ k, ‖c k‖ ^ 2 = if k ∈ A then (1 : ℝ) else 0 := fun k => by
      dsimp only [c]; split_ifs <;> simp
    simp_rw [this, ← Finset.sum_filter, hinter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hsum_c] at hLS
  have hS_eq : ∀ t : ℝ, (∑ k ∈ Finset.Ico M (M + N), c k * Ex ((k : ℝ) * t)) =
      ∑ n ∈ A, Ex ((n : ℝ) * t) := fun t => by
    have : ∀ k, c k * Ex ((k : ℝ) * t) = if k ∈ A then Ex ((k : ℝ) * t) else 0 := fun k => by
      dsimp only [c]; split_ifs <;> simp
    simp_rw [this, ← Finset.sum_filter, hinter]
  have hLS' : (∑ q ∈ Finset.Icc 1 z,
        ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          ‖∑ n ∈ A, Ex ((n : ℝ) * (a : ℝ) / (q : ℝ))‖ ^ 2) ≤
      (Real.pi * (N : ℝ) + (z : ℝ) ^ 2) * (A.card : ℝ) := by
    refine le_trans (le_of_eq ?_) hLS
    refine Finset.sum_congr rfl fun q _ => ?_
    refine Finset.sum_congr (by ext a; simp) fun a _ => ?_
    have hinner : (∑ k ∈ Finset.Ico M (M + N),
          c k * Complex.exp (((2 * Real.pi * ((k : ℝ) * ((a : ℝ) / (q : ℝ))) : ℝ) : ℂ) * Complex.I)) =
        ∑ n ∈ A, Ex ((n : ℝ) * (a : ℝ) / (q : ℝ)) := by
      have h1 : (∑ k ∈ Finset.Ico M (M + N),
            c k * Complex.exp (((2 * Real.pi * ((k : ℝ) * ((a : ℝ) / (q : ℝ))) : ℝ) : ℂ) * Complex.I)) =
          ∑ k ∈ Finset.Ico M (M + N), c k * Ex ((k : ℝ) * ((a : ℝ) / (q : ℝ))) := rfl
      rw [h1, hS_eq ((a : ℝ) / (q : ℝ))]
      exact Finset.sum_congr rfl fun n _ => congrArg Ex (mul_div_assoc (n : ℝ) (a : ℝ) (q : ℝ)).symm
    exact congrArg (fun z : ℂ => ‖z‖ ^ 2) hinner.symm
  have hlow : (A.card : ℝ) ^ 2 * (∑ q ∈ (Finset.Icc 1 z).filter Squarefree,
        ∏ p ∈ q.primeFactors, ((Ω p).card : ℝ) / ((p : ℝ) - ((Ω p).card : ℝ))) ≤
      (Real.pi * (N : ℝ) + (z : ℝ) ^ 2) * (A.card : ℝ) := by
    rw [Finset.mul_sum]
    calc
      (∑ q ∈ (Finset.Icc 1 z).filter Squarefree,
          (A.card : ℝ) ^ 2 * ∏ p ∈ q.primeFactors, ((Ω p).card : ℝ) / ((p : ℝ) - ((Ω p).card : ℝ)))
        ≤ ∑ q ∈ (Finset.Icc 1 z).filter Squarefree,
            ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
              ‖∑ n ∈ A, Ex ((n : ℝ) * (a : ℝ) / (q : ℝ))‖ ^ 2 := by
          refine Finset.sum_le_sum fun q hq => ?_
          obtain ⟨hqI, hqsq⟩ := Finset.mem_filter.mp hq
          have hqz : q ≤ z := (Finset.mem_Icc.mp hqI).2
          have hq0 : 0 < q := (Finset.mem_Icc.mp hqI).1
          exact squarefree_sift_lower A Ω hqsq
            (fun p hp => hΩ_lt p (Nat.prime_of_mem_primeFactors hp)
              ((Nat.le_of_dvd hq0 (Nat.dvd_of_mem_primeFactors hp)).trans hqz))
            (fun p hp => havoid p (Nat.prime_of_mem_primeFactors hp)
              ((Nat.le_of_dvd hq0 (Nat.dvd_of_mem_primeFactors hp)).trans hqz))
      _ ≤ ∑ q ∈ Finset.Icc 1 z,
            ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
              ‖∑ n ∈ A, Ex ((n : ℝ) * (a : ℝ) / (q : ℝ))‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ ≤ (Real.pi * (N : ℝ) + (z : ℝ) ^ 2) * (A.card : ℝ) := hLS'
  nlinarith [hlow, hA_pos]

/-! ## Section 3: Short-Interval Brun–Titchmarsh and Shifted Prime-Pair Upper Bound -/

/-- **Short-interval Brun–Titchmarsh**: For EVERY `P : ℕ` and `H ≥ 4`,
the count of primes in `(P, P + H]` is `≤ 20 H / log H`. -/
theorem primes_in_Ioc_le_brun_titchmarsh (P : ℕ) {H : ℕ} (hH : 4 ≤ H) :
    (((Finset.Ioc P (P + H)).filter Nat.Prime).card : ℝ) ≤ 20 * (H : ℝ) / Real.log (H : ℝ) := by
  let z : ℕ := Nat.sqrt H
  have hz2 : 2 ≤ z := by
    have : 2 * 2 ≤ H := by omega
    exact (Nat.le_sqrt.mpr this)
  have hz_sq : z * z ≤ H := Nat.sqrt_le H
  have hz_gt : H < (z + 1) * (z + 1) := Nat.lt_succ_sqrt H
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hlogH : 0 < Real.log (H : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < H))
  have hlog_z : Real.log (H : ℝ) / 2 ≤ Real.log ((z : ℝ) + 1) := by
    have h1 : (H : ℝ) ≤ ((z : ℝ) + 1) ^ 2 := by
      have : (H : ℝ) < (((z + 1) * (z + 1) : ℕ) : ℝ) := by exact_mod_cast hz_gt
      push_cast at this; nlinarith
    have h2 := Real.log_le_log hH_pos h1
    rw [Real.log_pow] at h2; push_cast at h2; linarith
  -- Split primes in (P, P+H] into p ≤ z and p > z
  let A := ((Finset.Ioc P (P + H)).filter Nat.Prime).filter (fun p => z < p)
  let B := ((Finset.Ioc P (P + H)).filter Nat.Prime).filter (fun p => ¬ z < p)
  have hcard_split : (((Finset.Ioc P (P + H)).filter Nat.Prime).card : ℝ) = (A.card : ℝ) + (B.card : ℝ) := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.Ioc P (P + H)).filter Nat.Prime) (p := fun p => z < p)
    exact_mod_cast this.symm
  rw [hcard_split]
  have hB_le : (B.card : ℝ) ≤ (z : ℝ) := by
    have hsub : B ⊆ Finset.Icc 1 z := by
      intro p hp
      obtain ⟨hp1, hle⟩ := Finset.mem_filter.mp hp
      have hpp := (Finset.mem_filter.mp hp1).2
      exact Finset.mem_Icc.mpr ⟨hpp.pos, by omega⟩
    have hle := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hle
    exact_mod_cast (by omega : B.card ≤ z)
  have hA_sub : A ⊆ Finset.Ico (P + 1) (P + 1 + H) := by
    intro p hp
    have hI := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hI
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  let Ω : ∀ p : ℕ, Finset (ZMod p) := fun _ => {0}
  have hLS := large_sieve_sift (M := P + 1) (N := H) (z := z) A hA_sub Ω
    (fun p hp _ => by simp only [Ω, Finset.card_singleton]; exact hp.one_lt)
    (fun p hp hpz n hn => by
      simp only [Ω, Finset.mem_singleton]
      intro h0
      have hpd : p ∣ n := (ZMod.natCast_eq_zero_iff n p).mp h0
      have hn_p : Nat.Prime n := (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).2
      have hn_gt : z < n := (Finset.mem_filter.mp hn).2
      have heq : p = n := (Nat.prime_dvd_prime_iff_eq hp hn_p).mp hpd
      omega)
  have hdenom : Real.log ((z : ℝ) + 1) ≤
      ∑ q ∈ (Finset.Icc 1 z).filter Squarefree,
        ∏ p ∈ q.primeFactors, ((Ω p).card : ℝ) / ((p : ℝ) - ((Ω p).card : ℝ)) := by
    refine (sum_squarefree_inv_totient_ge z).trans_eq ?_
    refine Finset.sum_congr rfl fun q hq => ?_
    have hsq := (Finset.mem_filter.mp hq).2
    rw [totient_eq_prod_primeFactors_of_squarefree hsq, Nat.cast_prod, one_div, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    simp only [Ω, Finset.card_singleton, Nat.cast_one]
    rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_lt.le, Nat.cast_one, one_div]
  have hA_bd : (A.card : ℝ) * (Real.log (H : ℝ) / 2) ≤ 5 * (H : ℝ) := by
    have hz2R : (z : ℝ) ^ 2 ≤ (H : ℝ) := by
      have : ((z * z : ℕ) : ℝ) ≤ (H : ℝ) := by exact_mod_cast hz_sq
      push_cast at this; nlinarith
    have hpi : Real.pi ≤ 4 := by linarith [Real.pi_lt_four]
    calc
      (A.card : ℝ) * (Real.log (H : ℝ) / 2)
        ≤ (A.card : ℝ) * Real.log ((z : ℝ) + 1) := mul_le_mul_of_nonneg_left hlog_z (Nat.cast_nonneg _)
      _ ≤ (A.card : ℝ) * _ := mul_le_mul_of_nonneg_left hdenom (Nat.cast_nonneg _)
      _ ≤ Real.pi * (H : ℝ) + (z : ℝ) ^ 2 := hLS
      _ ≤ 4 * (H : ℝ) + (H : ℝ) := by nlinarith
      _ = 5 * (H : ℝ) := by ring
  have hA_le : (A.card : ℝ) ≤ 10 * (H : ℝ) / Real.log (H : ℝ) := by
    rw [le_div_iff₀ hlogH]; linarith
  have hB_le' : (B.card : ℝ) ≤ 10 * (H : ℝ) / Real.log (H : ℝ) := by
    have hz_le_sqrt : (z : ℝ) ≤ Real.sqrt (H : ℝ) := by
      rw [Real.le_sqrt (Nat.cast_nonneg _) hH_pos.le]
      have : ((z * z : ℕ) : ℝ) ≤ (H : ℝ) := by exact_mod_cast hz_sq
      push_cast at this; nlinarith
    have hlog_le_sqrt : Real.log (H : ℝ) ≤ 2 * Real.sqrt (H : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hH_pos)
      have h2 : Real.log (H : ℝ) = 2 * Real.log (Real.sqrt (H : ℝ)) := by
        rw [Real.log_sqrt hH_pos.le]; ring
      linarith
    rw [le_div_iff₀ hlogH]
    calc
      (B.card : ℝ) * Real.log (H : ℝ) ≤ (z : ℝ) * (2 * Real.sqrt (H : ℝ)) :=
        mul_le_mul hB_le hlog_le_sqrt hlogH.le (Nat.cast_nonneg _)
      _ ≤ Real.sqrt (H : ℝ) * (2 * Real.sqrt (H : ℝ)) := mul_le_mul_of_nonneg_right hz_le_sqrt (by positivity)
      _ = 2 * (Real.sqrt (H : ℝ) ^ 2) := by ring
      _ = 2 * (H : ℝ) := by rw [Real.sq_sqrt hH_pos.le]
      _ ≤ 10 * (H : ℝ) := by linarith
  calc
    (A.card : ℝ) + (B.card : ℝ)
      ≤ 10 * (H : ℝ) / Real.log (H : ℝ) + 10 * (H : ℝ) / Real.log (H : ℝ) := add_le_add hA_le hB_le'
    _ = 20 * (H : ℝ) / Real.log (H : ℝ) := by ring

/-- **Shifted prime-pair upper bound**: For EVERY `P ≥ 16` and `h ≥ 1`,
`#{p ∈ (P, 2 P] : p prime ∧ (p + h) prime} ≤ 200 * (P / (log P)^2) * (h / φ(h))`. -/
theorem shifted_prime_pairs_le {P h : ℕ} (hP : 16 ≤ P) (hh : 1 ≤ h) :
    ((((Finset.Ioc P (2 * P)).filter (fun p => p.Prime ∧ (p + h).Prime)).card) : ℝ) ≤
      200 * ((P : ℝ) / (Real.log (P : ℝ)) ^ 2) * ((h : ℝ) / (Nat.totient h : ℝ)) := by
  let z : ℕ := Nat.sqrt P
  let w : ℕ := Nat.sqrt z
  have hz4 : 4 ≤ z := Nat.le_sqrt.mpr (by omega)
  have hw2 : 2 ≤ w := Nat.le_sqrt.mpr (by omega)
  have hz_sq : z * z ≤ P := Nat.sqrt_le P
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
  have hlogP : 0 < Real.log (P : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < P))
  have hlog_w : Real.log (P : ℝ) / 4 ≤ Real.log ((w : ℝ) + 1) := by
    have h1 : P < (z + 1) * (z + 1) := Nat.lt_succ_sqrt P
    have h2 : z + 1 ≤ (w + 1) * (w + 1) := Nat.lt_succ_sqrt z
    have h3 : P < ((w + 1) * (w + 1)) * ((w + 1) * (w + 1)) :=
      lt_of_lt_of_le h1 (Nat.mul_le_mul h2 h2)
    have h4 : (P : ℝ) ≤ ((w : ℝ) + 1) ^ 4 := by
      have : (P : ℝ) < ((((w + 1) * (w + 1)) * ((w + 1) * (w + 1)) : ℕ) : ℝ) := by exact_mod_cast h3
      push_cast at this; linarith
    have h5 := Real.log_le_log hP_pos h4
    rw [Real.log_pow] at h5; push_cast at h5; linarith
  let A := (Finset.Ioc P (2 * P)).filter (fun p => p.Prime ∧ (p + h).Prime)
  have hA_sub : A ⊆ Finset.Ico (P + 1) (P + 1 + P) := by
    intro p hp
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  let Ω : ∀ ℓ : ℕ, Finset (ZMod ℓ) := fun ℓ =>
    if ℓ ∣ 2 * h then {0} else {0, -(h : ZMod ℓ)}
  have hΩ_card : ∀ ℓ : ℕ, Nat.Prime ℓ → (Ω ℓ).card = twoSieveWeight h ℓ := by
    intro ℓ hℓ
    dsimp only [Ω, twoSieveWeight]
    split_ifs with hdiv
    · simp
    · have hne0 : (-(h : ZMod ℓ) : ZMod ℓ) ≠ 0 := by
        intro h0
        have h1 : (h : ZMod ℓ) = 0 := neg_eq_zero.mp h0
        have hd : ℓ ∣ h := (ZMod.natCast_eq_zero_iff h ℓ).mp h1
        exact hdiv (hd.trans (dvd_mul_left h 2))
      rw [Finset.card_pair (Ne.symm hne0)]
  have hLS := large_sieve_sift (M := P + 1) (N := P) (z := z) A hA_sub Ω
    (fun ℓ hℓ _ => by
      rw [hΩ_card ℓ hℓ]; dsimp only [twoSieveWeight]
      split_ifs with hdiv
      · exact hℓ.one_lt
      · have hne2 : ℓ ≠ 2 := fun h2 => hdiv (h2 ▸ dvd_mul_right 2 h)
        have := hℓ.two_le; omega)
    (fun ℓ hℓ hℓz n hn => by
      obtain ⟨hnI, hnp, hnph⟩ := Finset.mem_filter.mp hn
      have hn_gt : P < n := (Finset.mem_Ioc.mp hnI).1
      have hℓ_lt_n : ℓ < n := lt_of_le_of_lt (hℓz.trans (Nat.sqrt_le_self P)) hn_gt
      have hℓ_lt_nh : ℓ < n + h := by omega
      dsimp only [Ω]
      have hne_0 : (n : ZMod ℓ) ≠ 0 := fun h0 => by
        have := (Nat.prime_dvd_prime_iff_eq hℓ hnp).mp ((ZMod.natCast_eq_zero_iff n ℓ).mp h0)
        omega
      have hne_nh : (n : ZMod ℓ) ≠ -(h : ZMod ℓ) := fun heq => by
        have hsum0 : ((n + h : ℕ) : ZMod ℓ) = 0 := by
          push_cast; rw [heq, neg_add_cancel]
        have := (Nat.prime_dvd_prime_iff_eq hℓ hnph).mp ((ZMod.natCast_eq_zero_iff (n + h) ℓ).mp hsum0)
        omega
      split_ifs <;> simp [hne_0, hne_nh])
  have hdenom_eq :
      (∑ q ∈ (Finset.Icc 1 z).filter Squarefree,
        ∏ ℓ ∈ q.primeFactors, ((Ω ℓ).card : ℝ) / ((ℓ : ℝ) - ((Ω ℓ).card : ℝ))) =
      ∑ q ∈ (Finset.Icc 1 z).filter Squarefree,
        ∏ ℓ ∈ q.primeFactors, ((twoSieveWeight h ℓ : ℝ) / ((ℓ : ℝ) - (twoSieveWeight h ℓ : ℝ))) :=
    Finset.sum_congr rfl fun q _ => Finset.prod_congr rfl fun ℓ hℓ => by
      rw [hΩ_card ℓ (Nat.prime_of_mem_primeFactors hℓ)]
  rw [hdenom_eq] at hLS
  have hden_ge := sum_twoSieve_denom_ge (z := z) hh
  have hphi_pos : (0 : ℝ) < (Nat.totient h : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hh
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  have hbound : (A.card : ℝ) * (((Nat.totient h : ℝ) / (2 * (h : ℝ))) * (Real.log (P : ℝ) / 4) ^ 2) ≤
      5 * (P : ℝ) := by
    have hz2R : (z : ℝ) ^ 2 ≤ (P : ℝ) := by
      have : ((z * z : ℕ) : ℝ) ≤ (P : ℝ) := by exact_mod_cast hz_sq
      push_cast at this; nlinarith
    have hsq_log : (Real.log (P : ℝ) / 4) ^ 2 ≤ (Real.log ((w : ℝ) + 1)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hlog_w 2
    calc
      (A.card : ℝ) * (((Nat.totient h : ℝ) / (2 * (h : ℝ))) * (Real.log (P : ℝ) / 4) ^ 2)
        ≤ (A.card : ℝ) * (((Nat.totient h : ℝ) / (2 * (h : ℝ))) * (Real.log ((w : ℝ) + 1)) ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq_log (by positivity)) (Nat.cast_nonneg _)
      _ ≤ (A.card : ℝ) * _ := mul_le_mul_of_nonneg_left hden_ge (Nat.cast_nonneg _)
      _ ≤ Real.pi * (P : ℝ) + (z : ℝ) ^ 2 := hLS
      _ ≤ 4 * (P : ℝ) + (P : ℝ) := by nlinarith [Real.pi_lt_four]
      _ = 5 * (P : ℝ) := by ring
  have hden_pos : 0 < ((Nat.totient h : ℝ) / (2 * (h : ℝ))) * (Real.log (P : ℝ) / 4) ^ 2 := by positivity
  have hfin := (le_div_iff₀ hden_pos).mpr hbound
  refine hfin.trans ?_
  have heq : 5 * (P : ℝ) / (((Nat.totient h : ℝ) / (2 * (h : ℝ))) * (Real.log (P : ℝ) / 4) ^ 2) =
      160 * ((P : ℝ) / (Real.log (P : ℝ)) ^ 2) * ((h : ℝ) / (Nat.totient h : ℝ)) := by
    field_simp [hphi_pos.ne', hh_pos.ne', hlogP.ne']; ring
  rw [heq]
  have : 0 ≤ ((P : ℝ) / (Real.log (P : ℝ)) ^ 2) * ((h : ℝ) / (Nat.totient h : ℝ)) := by positivity
  nlinarith

/-! ## Section 4: Clean Mertens & Chebyshev Wrappers on `(Finset.Icc 2 N).filter Nat.Prime` -/

lemma primesLE_eq_filter_Icc (N : ℕ) :
    Nat.primesLE N = (Finset.Icc 2 N).filter Nat.Prime := by
  ext p
  have hmem : p ∈ Nat.primesLE N ↔ p ≤ N ∧ Nat.Prime p := by
    simp [Nat.primesLE, Nat.mem_primesBelow]
  rw [hmem, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨fun ⟨hle, hp⟩ => ⟨⟨hp.two_le, hle⟩, hp⟩, fun ⟨⟨_, hle⟩, hp⟩ => ⟨hle, hp⟩⟩

/-- Mertens 1 upper bound on `(Finset.Icc 2 N).filter Nat.Prime`:
`∑_{2 ≤ p ≤ N} log p / p ≤ log N + mertensOneBound` (`N ≥ 1`). -/
lemma sum_log_div_primes_le {N : ℕ} (hN : 1 ≤ N) :
    (∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)) ≤
      Real.log (N : ℝ) + mertensOneBound := by
  have h := abs_mertens_one_sub_log_le (x := (N : ℝ)) (by exact_mod_cast hN)
  rw [Nat.floor_natCast, primesLE_eq_filter_Icc] at h
  linarith [(abs_le.mp h).2]

/-- Mertens 2 upper bound on `(Finset.Icc 2 N).filter Nat.Prime`:
`∑_{2 ≤ p ≤ N} 1/p ≤ log(log N) + meisselMertensConstant + 2 * mertensOneBound / log N` (`N ≥ 2`). -/
lemma sum_inv_primes_le {N : ℕ} (hN : 2 ≤ N) :
    (∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤
      Real.log (Real.log (N : ℝ)) + meisselMertensConstant + (2 * mertensOneBound) / Real.log (N : ℝ) := by
  have h := abs_mertens_two_sub_le (x := (N : ℝ)) (by exact_mod_cast hN)
  rw [Nat.floor_natCast, primesLE_eq_filter_Icc] at h
  simp only [one_div]
  linarith [(abs_le.mp h).2]

/-- Mertens 2 difference bound on `(Finset.Ioc A B).filter Nat.Prime` (`2 ≤ A ≤ B`):
`∑_{A < p ≤ B} 1/p ≤ log(log B / log A) + 4 * mertensOneBound / log A`. -/
lemma sum_inv_primes_Ioc_le {A B : ℕ} (hA : 2 ≤ A) (hAB : A ≤ B) :
    (∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤
      Real.log (Real.log (B : ℝ) / Real.log (A : ℝ)) + (4 * mertensOneBound) / Real.log (A : ℝ) := by
  have h1 := abs_mertens_two_sub_le (x := (A : ℝ)) (by exact_mod_cast hA)
  have h2 := abs_mertens_two_sub_le (x := (B : ℝ)) (by exact_mod_cast (hA.trans hAB))
  rw [Nat.floor_natCast, primesLE_eq_filter_Icc] at h1 h2
  have hsplit : (Finset.Icc 2 B).filter Nat.Prime =
      (Finset.Icc 2 A).filter Nat.Prime ∪ (Finset.Ioc A B).filter Nat.Prime := by
    ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩
      by_cases hle : p ≤ A
      · exact Or.inl ⟨⟨h1, hle⟩, hp⟩
      · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
    · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩) <;> exact ⟨⟨by omega, by omega⟩, hp⟩
  have hdisj : Disjoint ((Finset.Icc 2 A).filter Nat.Prime) ((Finset.Ioc A B).filter Nat.Prime) := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1).1).2
    have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp2).1).1; omega
  have hsum_eq : (∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) =
      (∑ p ∈ (Finset.Icc 2 B).filter Nat.Prime, (p : ℝ)⁻¹) -
      (∑ p ∈ (Finset.Icc 2 A).filter Nat.Prime, (p : ℝ)⁻¹) := by
    simp only [one_div]; rw [hsplit, Finset.sum_union hdisj]; ring
  rw [hsum_eq]
  have hlogA : 0 < Real.log (A : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < A))
  have hlogB : Real.log (A : ℝ) ≤ Real.log (B : ℝ) :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < A)) (by exact_mod_cast hAB)
  have hdiv : Real.log (Real.log (B : ℝ)) - Real.log (Real.log (A : ℝ)) =
      Real.log (Real.log (B : ℝ) / Real.log (A : ℝ)) :=
    (Real.log_div (lt_of_lt_of_le hlogA hlogB).ne' hlogA.ne').symm
  have herrB : (2 * mertensOneBound) / Real.log (B : ℝ) ≤ (2 * mertensOneBound) / Real.log (A : ℝ) :=
    div_le_div_of_nonneg_left (by linarith [mertensOneBound_pos]) hlogA hlogB
  have h1' := (abs_le.mp h1).1
  have h2' := (abs_le.mp h2).2
  have h4 : (4 * mertensOneBound) / Real.log (A : ℝ) =
      (2 * mertensOneBound) / Real.log (A : ℝ) + (2 * mertensOneBound) / Real.log (A : ℝ) := by ring
  linarith

/-- Chebyshev `θ(N) ≤ log 4 * N` on `(Finset.Icc 2 N).filter Nat.Prime`. -/
lemma sum_log_primes_le (N : ℕ) :
    (∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, Real.log (p : ℝ)) ≤ 2 * (N : ℝ) := by
  have h := theta_le_log4_mul_x (x := (N : ℝ)) (Nat.cast_nonneg N)
  rw [theta_eq_sum_Icc, Nat.floor_natCast] at h
  have hsub : (Finset.Icc 2 N).filter Nat.Prime = (Finset.Icc 1 N).filter Nat.Prime := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; exact ⟨⟨by omega, h2⟩, hp⟩
    · rintro ⟨⟨_, h2⟩, hp⟩; exact ⟨⟨hp.two_le, h2⟩, hp⟩
  rw [hsub]
  have hlog4 : Real.log 4 ≤ 2 := by
    have : (4 : ℝ) ≤ Real.exp 2 := by
      have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ Real.exp 1 ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
        _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
    calc Real.log 4 ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) this
      _ = 2 := Real.log_exp 2
  exact h.trans (mul_le_mul_of_nonneg_right hlog4 (Nat.cast_nonneg N))

/-- Chebyshev `ψ(N) ≤ 6 * N` on `Finset.Icc 1 N`. -/
lemma sum_vonMangoldt_le (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n) ≤ 6 * (N : ℝ) := by
  have h := psi_le_const_mul_self (x := (N : ℝ)) (Nat.cast_nonneg N)
  rw [psi_eq_sum_Icc, Nat.floor_natCast] at h
  have hlog4 : Real.log 4 ≤ 2 := by
    have : (4 : ℝ) ≤ Real.exp 2 := by
      have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ Real.exp 1 ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
        _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
    calc Real.log 4 ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) this
      _ = 2 := Real.log_exp 2
  exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg N))

/-- Prime-power tail: `∑_{n ≤ N, ¬ n.Prime} Λ(n) / n ≤ 36`. -/
lemma sum_not_prime_vonMangoldt_div_le_const (N : ℕ) :
    (∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ n.Prime), ArithmeticFunction.vonMangoldt n / (n : ℝ)) ≤ 36 := by
  have h := sum_not_prime_vonMangoldt_div_le (N : ℝ)
  rw [Nat.floor_natCast] at h
  have hlog4 : Real.log 4 ≤ 2 := by
    have : (4 : ℝ) ≤ Real.exp 2 := by
      have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ Real.exp 1 ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
        _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
    calc Real.log 4 ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) this
      _ = 2 := Real.log_exp 2
  exact h.trans (by linarith)

end
end Conjectures.Goldbach.Ogp07.Mrt
