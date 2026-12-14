import Conjectures.TwinPrimes.RefinedChenCount1715218.BasePack024
import Conjectures.TwinPrimes.RefinedChenCount1715218.IssuedRows

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors,
Conjectures.TwinPrimes.RefinedChenCount1715218.IssuedRows.
Changes: a gate on the preceding dyadic exponents replaces the single third-prime cutoff.
-/

noncomputable section
namespace Chen1715.Base
open Finset Dyadic2k.RI BuchstabSwitching
open scoped Classical

open private TwinSwitch.Sieve.totient_prod_primes TwinSwitch.Sieve.divisors_to_subsets
  TwinSwitch.Sieve.indicator_nonneg
  from Conjectures.TwinPrimes.RefinedChenCount1715218.IssuedRows

theorem oddTotientMass_trimmed_eq (X j : ℕ) (P : Finset ℕ) (D : ℕ) (hD : 2 ≤ D)
    (hP : ∀ p ∈ P, p.Prime ∧ 2 < p) :
    Dyadic2k.RI.oddTotientMass D (trimmed X j D P) =
      density X j D P := by
  classical
  unfold Dyadic2k.RI.oddTotientMass Dyadic2k.RI.oddModuli density
  have hP_pr : ∀ p ∈ P, p.Prime := fun p hp => (hP p hp).1
  have hP_odd : ∀ p ∈ P, p.Prime ∧ Odd p := fun p hp =>
    ⟨(hP p hp).1, (hP p hp).1.odd_of_ne_two (by have := (hP p hp).2; omega)⟩
  let domL := ((Finset.Icc 1 D).filter Odd).filter
    (fun d => Dyadic2k.RI.rosserPermitted P D true d ∧
      survives X j d.primeFactors)
  have hlhs_eq :
      (∑ n ∈ (Finset.Icc 1 D).filter Odd,
        trimmed X j D P n / (n.totient : ℝ)) =
      ∑ n ∈ domL, (-1 : ℝ) ^ n.primeFactors.card / (n.totient : ℝ) := by
    dsimp only [domL]
    conv_rhs => rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    change (if survives X j n.primeFactors then
      Dyadic2k.RI.mainRosser P D true n else 0) / (n.totient : ℝ) = _
    rw [Dyadic2k.RI.rosser_signed_indicator]
    by_cases hc : survives X j n.primeFactors <;>
      by_cases hp : rosserPermitted P D true n <;>
      simp only [hc, hp, zero_div, ite_true, ite_false, and_self, and_false, false_and]
  rw [hlhs_eq]
  refine Finset.sum_bij (fun n _ => n.primeFactors) ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨_, hperm⟩ := Finset.mem_filter.mp hn
    obtain ⟨⟨hdiv, hlt, hadm⟩, hcut⟩ := hperm
    have hpf_P : (∏ p ∈ P, p).primeFactors = P := Nat.primeFactors_prod hP_pr
    have hdvd := Nat.mem_divisors.mp hdiv
    have hsub : n.primeFactors ⊆ P := hpf_P ▸ Nat.primeFactors_mono hdvd.1 hdvd.2
    have hsq : Squarefree n := by
      have hsqP : Squarefree (∏ p ∈ P, p) := by
        have h := Nat.squarefree_prod_primeFactors (∏ p ∈ P, p)
        rwa [hpf_P] at h
      exact hsqP.squarefree_of_dvd hdvd.1
    have hprod_eq : n.primeFactors.prod id = n := Nat.prod_primeFactors_of_squarefree hsq
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, ?_⟩
    exact ⟨(WeakChen17693.DPlus_iff_upperRosser D hD n.primeFactors).mpr ⟨hprod_eq.symm ▸ hlt, hadm⟩, hcut⟩
  · intro a ha b hb hab
    obtain ⟨_, hpa⟩ := Finset.mem_filter.mp ha
    obtain ⟨_, hpb⟩ := Finset.mem_filter.mp hb
    have hpf_P : (∏ p ∈ P, p).primeFactors = P := Nat.primeFactors_prod hP_pr
    have hsqP : Squarefree (∏ p ∈ P, p) := by
      have h := Nat.squarefree_prod_primeFactors (∏ p ∈ P, p)
      rwa [hpf_P] at h
    have hsqa : Squarefree a := hsqP.squarefree_of_dvd (Nat.mem_divisors.mp hpa.1.1).1
    have hsqb : Squarefree b := hsqP.squarefree_of_dvd (Nat.mem_divisors.mp hpb.1.1).1
    calc a = a.primeFactors.prod id := (Nat.prod_primeFactors_of_squarefree hsqa).symm
      _ = b.primeFactors.prod id := by rw [hab]
      _ = b := Nat.prod_primeFactors_of_squarefree hsqb
  · intro S hS
    obtain ⟨hsub, hDP, hcut⟩ := Finset.mem_filter.mp hS
    rw [Finset.mem_powerset] at hsub
    have hS_pr : ∀ p ∈ S, p.Prime := fun p hp => hP_pr p (hsub hp)
    have hpf_S : (S.prod id).primeFactors = S := by
      simpa only [id_eq] using Nat.primeFactors_prod hS_pr
    obtain ⟨hlt, hadm⟩ := (WeakChen17693.DPlus_iff_upperRosser D hD S).mp hDP
    have hpos : 1 ≤ S.prod id := Finset.prod_pos fun p hp => (hS_pr p hp).pos
    have hodd : Odd (S.prod id) := by
      have hS_odd : ∀ p ∈ S, Odd p := fun p hp => (hP_odd p (hsub hp)).2
      clear * - hS_odd
      induction S using Finset.induction_on with
      | empty => simp
      | insert p s hps ih =>
        rw [Finset.prod_insert hps]
        exact (hS_odd p (Finset.mem_insert_self p s)).mul
          (ih fun q hq => hS_odd q (Finset.mem_insert_of_mem hq))
    have hdiv : S.prod id ∈ (∏ p ∈ P, p).divisors := by
      rw [Nat.mem_divisors]
      refine ⟨?_, (Finset.prod_pos fun p hp => (hP_pr p hp).pos).ne'⟩
      simpa only [id_eq] using Finset.prod_dvd_prod_of_subset S P id hsub
    refine ⟨S.prod id, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hpos, hlt.le⟩, hodd⟩, ⟨⟨hdiv, hlt, ?_⟩, ?_⟩⟩, hpf_S⟩
    · simpa only [hpf_S, ↓reduceIte] using hadm
    · simpa only [hpf_S] using hcut
  · intro n hn
    obtain ⟨_, hperm⟩ := Finset.mem_filter.mp hn
    have hpf_P : (∏ p ∈ P, p).primeFactors = P := Nat.primeFactors_prod hP_pr
    have hsqP : Squarefree (∏ p ∈ P, p) := by
      have h := Nat.squarefree_prod_primeFactors (∏ p ∈ P, p)
      rwa [hpf_P] at h
    have hdvd := Nat.mem_divisors.mp hperm.1.1
    have hsq : Squarefree n := hsqP.squarefree_of_dvd hdvd.1
    have hsub : n.primeFactors ⊆ P := hpf_P ▸ Nat.primeFactors_mono hdvd.1 hdvd.2
    have hS_pr : ∀ p ∈ n.primeFactors, p.Prime := fun p hp => hP_pr p (hsub hp)
    have hprod_eq : n.primeFactors.prod id = n := Nat.prod_primeFactors_of_squarefree hsq
    have htot := TwinSwitch.Sieve.totient_prod_primes hS_pr
    rw [hprod_eq] at htot
    rw [htot, div_eq_mul_inv, ← Finset.prod_inv_distrib]
    congr 1
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp2 : 2 < p := (hP p (hsub hp)).2
    simp [ChenCore.chenG, hp2, one_div]

theorem trimmed_support {P : Finset ℕ} {D : ℕ} {X j : ℕ} {n : ℕ}
    (h : trimmed X j D P n ≠ 0) : rosserPermitted P D true n := by
  classical
  change (if survives X j n.primeFactors then mainRosser P D true n else 0) ≠ 0 at h
  rw [rosser_signed_indicator] at h
  by_contra hn
  simp only [hn, ite_false, ite_self, ne_eq, not_true_eq_false] at h

theorem trimmed_pointwise {P : Finset ℕ} {D : ℕ} {X j : ℕ} {m : ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hD : 2 ≤ D) (hm : 0 < m) :
    sieveSetIndicator P m ≤ divisorSum (trimmed X j D P) m := by
  classical
  let W := P.prod id
  let n := m.gcd W
  have hW : 0 < W := Finset.prod_pos fun p hp => (hP p hp).pos
  have hWpf : W.primeFactors = P := by simpa only [W, id_eq] using Nat.primeFactors_prod hP
  have hWsq : Squarefree W := by have h := Nat.squarefree_prod_primeFactors W; rwa [hWpf] at h
  have hnW : n ∣ W := Nat.gcd_dvd_right m W
  have hnm : n ∣ m := Nat.gcd_dvd_left m W
  have hnsq := hWsq.squarefree_of_dvd hnW
  have hsub : n.primeFactors ⊆ P := hWpf ▸ Nat.primeFactors_mono hnW hW.ne'
  have hsubm : n.divisors ⊆ m.divisors := fun _ h => Nat.mem_divisors.mpr
    ⟨(Nat.dvd_of_mem_divisors h).trans hnm, hm.ne'⟩
  have hreduce : divisorSum (trimmed X j D P) m = divisorSum (trimmed X j D P) n := by
    unfold divisorSum
    symm
    apply Finset.sum_subset hsubm
    intro d hd hnd
    by_contra! h
    have hdW : d ∣ W := (Nat.dvd_of_mem_divisors (trimmed_support h).1)
    exact hnd (Nat.mem_divisors.mpr ⟨Nat.dvd_gcd (Nat.dvd_of_mem_divisors hd) hdW, hnsq.ne_zero⟩)
  have hfilter : sieveSetIndicator P m = if n.primeFactors = ∅ then 1 else 0 := by
    unfold sieveSetIndicator
    congr 1
    apply propext
    constructor
    · intro h
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      exact h p (hsub hp) ((Nat.dvd_of_mem_primeFactors hp).trans hnm)
    · intro h p hp hpm
      have hpW : p ∣ W := dvd_prod_of_mem _ hp
      have hpN : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hP p hp, Nat.dvd_gcd hpm hpW, hnsq.ne_zero⟩
      rw [h] at hpN
      exact Finset.notMem_empty _ hpN
  rw [hfilter, hreduce]
  apply (support_pointwise X j D n.primeFactors).trans_eq
  unfold divisorSum
  rw [TwinSwitch.Sieve.divisors_to_subsets hnsq, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro S hS
  have hSP := (Finset.mem_powerset.mp hS).trans hsub
  have hSpr : ∀ p ∈ S, p.Prime := fun p hp => hP p (hSP hp)
  have hpf : (S.prod id).primeFactors = S := by simpa only [id_eq] using Nat.primeFactors_prod hSpr
  have hdv : S.prod id ∈ W.divisors := Nat.mem_divisors.mpr
    ⟨Finset.prod_dvd_prod_of_subset S P id hSP, hW.ne'⟩
  have heq : rosserPermitted P D true (S.prod id) ↔ DPlus (D : ℝ) S := by
    rw [rosserPermitted, WeakChen17693.DPlus_iff_upperRosser D hD, hpf]
    change S.prod id ∈ (∏ p ∈ P, p).divisors at hdv
    simp only [hdv, true_and, ite_true]
  change (if support X j D S then (-1 : ℝ)^S.card else 0) =
    (if survives X j (S.prod id).primeFactors then
      mainRosser P D true (S.prod id) else 0)
  rw [rosser_signed_indicator, heq, hpf]
  by_cases hc : survives X j S <;> by_cases hd : DPlus (D : ℝ) S <;>
    simp only [support, hc, hd, and_self, and_false, false_and,
      ite_true, ite_false]

theorem trimmed_hasPrimeSupport (X j : ℕ) (P : Finset ℕ) (D : ℕ) (hP : ∀ p ∈ P, p.Prime) :
    HasPrimeSupport P (trimmed X j D P) := by
  intro n hn p hp
  have hd := Nat.mem_divisors.mp (trimmed_support hn).1
  have hs := Nat.primeFactors_mono hd.1 hd.2 hp
  rwa [Nat.primeFactors_prod hP] at hs

theorem trimmed_range (X j : ℕ) (P : Finset ℕ) (D : ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ 2 < p) :
    ∀ n, ¬ (Odd n ∧ n ≤ D) → trimmed X j D P n = 0 := by
  intro n h
  by_contra hn
  have hpodd (p : ℕ) (hp : p ∈ P) : Odd p := by
    obtain ⟨hprime, hgt⟩ := hP p hp
    exact hprime.odd_of_ne_two (by omega)
  have hw : Odd (∏ p ∈ P, p) := by
    clear * - hpodd
    induction P using Finset.induction_on with
    | empty => simp
    | insert p s hp ih =>
        rw [Finset.prod_insert hp]
        exact (hpodd p (mem_insert_self _ _)).mul (ih (fun q hq => hpodd q (mem_insert_of_mem hq)))
  have hD := trimmed_support hn
  obtain ⟨a, ha⟩ := Nat.dvd_of_mem_divisors hD.1
  rw [ha, Nat.odd_mul] at hw
  exact h ⟨hw.1, hD.2.1.le⟩

 
theorem rChen_complete_pointwise {P Q : Finset ℕ} {D : ℕ} {X j : ℕ}
    {seed : ArithmeticFunction ℝ} (hP : ∀ p ∈ P, p.Prime)
    (hPQ : Disjoint Q P) (hD : 2 ≤ D)
    (hseed : HasPrimeSupport Q seed) (hbound : ∀ m, m ≠ 0 → sieveSetIndicator Q m ≤ divisorSum seed m)
    {m : ℕ} (hm : 0 < m) :
    sieveSetIndicator (Q ∪ P) m ≤ divisorSum (↑(seed * trimmed X j D P) : ℕ → ℝ) m := by
  classical
  rw [divisorSum_convolution_of_coprime
    (fun _ _ => coprime_of_disjoint_prime_support hPQ hseed (trimmed_hasPrimeSupport X j P D hP)) hm.ne']
  have h : sieveSetIndicator (Q ∪ P) m = sieveSetIndicator Q m * sieveSetIndicator P m := by
    unfold sieveSetIndicator
    simp only [Finset.mem_union, or_imp, forall_and]
    split_ifs <;> simp_all
  rw [h]
  exact vector_sieve_upper (TwinSwitch.Sieve.indicator_nonneg _ _) (TwinSwitch.Sieve.indicator_nonneg _ _)
    (hbound m hm.ne') (trimmed_pointwise hP hD hm)

theorem rChen_complete_mass {P Q : Finset ℕ} {D U : ℕ} {X j : ℕ}
    {seed : ArithmeticFunction ℝ} (hP : ∀ p ∈ P, p.Prime ∧ 2 < p)
    (hPQ : Disjoint Q P) (hD : 2 ≤ D)
    (hseed : HasPrimeSupport Q seed) (hrange : ∀ n, ¬ (Odd n ∧ n ≤ U) → seed n = 0) :
    oddTotientMass (U * D) (seed * trimmed X j D P) =
      oddTotientMass U seed * density X j D P := by
  rw [oddTotientMass_convolution le_rfl hrange (trimmed_range X j P D hP)
    (fun _ _ => coprime_of_disjoint_prime_support hPQ hseed
      (trimmed_hasPrimeSupport X j P D (fun p hp => (hP p hp).1))),
    oddTotientMass_trimmed_eq X j P D hD hP]

end Chen1715.Base
end
