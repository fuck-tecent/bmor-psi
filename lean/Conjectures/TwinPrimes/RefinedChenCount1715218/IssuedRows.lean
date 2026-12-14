import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.SieveBoxes
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.SieveCostShape
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.FinishShape
import Conjectures.TwinPrimes.RefinedChenCount1715218.IssuedChars
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.SieveNormShape
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.SieveMainCost
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispDyad
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispPower

/-
Adapted from the Goldbach-Proofs contributors, Apache-2.0.
Sources at ef86c8cf0973cda7d79612cc4c2e2555dd69f720 are listed below.
The small conductor estimates here use CosetLograngeAp, as in
PrimeSquareMinusTwoUpperSieve. Local dispersion declarations are renamed.
-/


open TwinSwitch.Disp

section ReboundSieveRemainder

-- Adapted from Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.SieveRemainder
section PartSieveWeights

open Finset Dyadic2k.RI BuchstabSwitching
open scoped BigOperators

namespace TwinSwitch.Sieve
noncomputable section

 
private lemma totient_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    ((S.prod id).totient : ℝ) = ∏ p ∈ S, ((p : ℝ) - 1) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p s hps ih =>
    have hp : p.Prime := hS p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (s.prod id) :=
      Nat.Coprime.prod_right fun q hq =>
        (hp.coprime_iff_not_dvd.mpr fun hdiv =>
          hps (((hs q hq).dvd_iff_eq hp.ne_one).mp hdiv ▸ hq))
    rw [Finset.prod_insert hps, Finset.prod_insert hps, id_eq,
      Nat.totient_mul hcop, Nat.totient_prime hp, Nat.cast_mul, ih hs]
    congr 1
    exact Nat.cast_sub hp.one_le

theorem rChen_oddTotientMass_pruned_eq (P : Finset ℕ) (D : ℕ) (cut : ℝ) (hD : 2 ≤ D)
    (hP : ∀ p ∈ P, p.Prime ∧ 2 < p) :
    Dyadic2k.RI.oddTotientMass D (prunedArithmetic P D cut) =
      trimmedWPlus ChenCore.chenG (D : ℝ) cut P := by
  classical
  unfold Dyadic2k.RI.oddTotientMass Dyadic2k.RI.oddModuli trimmedWPlus
  have hP_pr : ∀ p ∈ P, p.Prime := fun p hp => (hP p hp).1
  have hP_odd : ∀ p ∈ P, p.Prime ∧ Odd p := fun p hp =>
    ⟨(hP p hp).1, (hP p hp).1.odd_of_ne_two (by have := (hP p hp).2; omega)⟩
  let domL := ((Finset.Icc 1 D).filter Odd).filter
    (fun d => Dyadic2k.RI.rosserPermitted P D true d ∧
      ((BuchstabSwitching.descPrimes d.primeFactors).getD 2 0 : ℝ) < cut)
  have hlhs_eq :
      (∑ n ∈ (Finset.Icc 1 D).filter Odd,
        prunedArithmetic P D cut n / (n.totient : ℝ)) =
      ∑ n ∈ domL, (-1 : ℝ) ^ n.primeFactors.card / (n.totient : ℝ) := by
    dsimp only [domL]
    conv_rhs => rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    change (if ((BuchstabSwitching.descPrimes n.primeFactors).getD 2 0 : ℝ) < cut then
      Dyadic2k.RI.mainRosser P D true n else 0) / (n.totient : ℝ) = _
    rw [Dyadic2k.RI.rosser_signed_indicator]
    by_cases hc : ((descPrimes n.primeFactors).getD 2 0 : ℝ) < cut <;>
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
    have htot := totient_prod_primes hS_pr
    rw [hprod_eq] at htot
    rw [htot, div_eq_mul_inv, ← Finset.prod_inv_distrib]
    congr 1
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp2 : 2 < p := (hP p (hsub hp)).2
    simp [ChenCore.chenG, hp2, one_div]

private theorem divisors_to_subsets {n : ℕ} (hn : Squarefree n) (f : ℕ → ℝ) :
    ∑ d ∈ n.divisors, f d = ∑ S ∈ n.primeFactors.powerset, f (S.prod id) := by
  simpa only [Nat.divisors_filter_squarefree_of_squarefree hn, Nat.factors_eq,
    List.toFinset_coe, Nat.toFinset_factors, Finset.prod_val] using
    (Nat.sum_divisors_filter_squarefree (f := f) hn.ne_zero)

theorem rChen_pruned_support {P : Finset ℕ} {D : ℕ} {cut : ℝ} {n : ℕ}
    (h : prunedArithmetic P D cut n ≠ 0) : rosserPermitted P D true n := by
  classical
  change (if ((descPrimes n.primeFactors).getD 2 0 : ℝ) < cut then mainRosser P D true n else 0) ≠ 0 at h
  rw [rosser_signed_indicator] at h
  by_contra hn
  simp only [hn, ite_false, ite_self, ne_eq, not_true_eq_false] at h

theorem rChen_pruned_pointwise {P : Finset ℕ} {D : ℕ} {cut : ℝ} {m : ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hD : 2 ≤ D) (hcut : 0 < cut) (hm : 0 < m) :
    sieveSetIndicator P m ≤ divisorSum (prunedArithmetic P D cut) m := by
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
  have hreduce : divisorSum (prunedArithmetic P D cut) m = divisorSum (prunedArithmetic P D cut) n := by
    unfold divisorSum
    symm
    apply Finset.sum_subset hsubm
    intro d hd hnd
    by_contra! h
    have hdW : d ∣ W := (Nat.dvd_of_mem_divisors (rChen_pruned_support h).1)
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
  apply (trimmedWPlus_pointwise_upper (D : ℝ) cut n.primeFactors hcut).trans_eq
  unfold divisorSum trimmedWPlus
  rw [divisors_to_subsets hnsq, Finset.sum_filter]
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
  change (if trimmedSupport (D : ℝ) cut S then (-1 : ℝ)^S.card * ∏ p ∈ S, (1 : ℝ) else 0) =
    (if ((descPrimes (S.prod id).primeFactors).getD 2 0 : ℝ) < cut then
      mainRosser P D true (S.prod id) else 0)
  rw [rosser_signed_indicator, heq, hpf]
  by_cases hc : ((descPrimes S).getD 2 0 : ℝ) < cut <;> by_cases hd : DPlus (D : ℝ) S <;>
    simp only [trimmedSupport, hc, hd, Finset.prod_const_one, mul_one, and_self, and_false, false_and,
      ite_true, ite_false]

theorem rChen_pruned_hasPrimeSupport (P : Finset ℕ) (D : ℕ) (cut : ℝ) (hP : ∀ p ∈ P, p.Prime) :
    HasPrimeSupport P (prunedArithmetic P D cut) := by
  intro n hn p hp
  have hd := Nat.mem_divisors.mp (rChen_pruned_support hn).1
  have hs := Nat.primeFactors_mono hd.1 hd.2 hp
  rwa [Nat.primeFactors_prod hP] at hs

theorem rChen_pruned_range (P : Finset ℕ) (D : ℕ) (cut : ℝ)
    (hP : ∀ p ∈ P, p.Prime ∧ 2 < p) :
    ∀ n, ¬ (Odd n ∧ n ≤ D) → prunedArithmetic P D cut n = 0 := by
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
  have hD := rChen_pruned_support hn
  obtain ⟨a, ha⟩ := Nat.dvd_of_mem_divisors hD.1
  rw [ha, Nat.odd_mul] at hw
  exact h ⟨hw.1, hD.2.1.le⟩

private theorem indicator_nonneg (P : Finset ℕ) (n : ℕ) : 0 ≤ sieveSetIndicator P n := by
  unfold sieveSetIndicator
  split <;> norm_num

 
theorem rChen_complete_pointwise {P Q : Finset ℕ} {D : ℕ} {cut : ℝ}
    {seed : ArithmeticFunction ℝ} (hP : ∀ p ∈ P, p.Prime)
    (hPQ : Disjoint Q P) (hD : 2 ≤ D) (hcut : 0 < cut)
    (hseed : HasPrimeSupport Q seed) (hbound : ∀ m, m ≠ 0 → sieveSetIndicator Q m ≤ divisorSum seed m)
    {m : ℕ} (hm : 0 < m) :
    sieveSetIndicator (Q ∪ P) m ≤ divisorSum (↑(seed * prunedArithmetic P D cut) : ℕ → ℝ) m := by
  classical
  rw [divisorSum_convolution_of_coprime
    (fun _ _ => coprime_of_disjoint_prime_support hPQ hseed (rChen_pruned_hasPrimeSupport P D cut hP)) hm.ne']
  have h : sieveSetIndicator (Q ∪ P) m = sieveSetIndicator Q m * sieveSetIndicator P m := by
    unfold sieveSetIndicator
    simp only [Finset.mem_union, or_imp, forall_and]
    split_ifs <;> simp_all
  rw [h]
  exact vector_sieve_upper (indicator_nonneg _ _) (indicator_nonneg _ _)
    (hbound m hm.ne') (rChen_pruned_pointwise hP hD hcut hm)

theorem rChen_complete_mass {P Q : Finset ℕ} {D U : ℕ} {cut : ℝ}
    {seed : ArithmeticFunction ℝ} (hP : ∀ p ∈ P, p.Prime ∧ 2 < p)
    (hPQ : Disjoint Q P) (hD : 2 ≤ D)
    (hseed : HasPrimeSupport Q seed) (hrange : ∀ n, ¬ (Odd n ∧ n ≤ U) → seed n = 0) :
    oddTotientMass (U * D) (seed * prunedArithmetic P D cut) =
      oddTotientMass U seed * trimmedWPlus ChenCore.chenG (D : ℝ) cut P := by
  rw [oddTotientMass_convolution le_rfl hrange (rChen_pruned_range P D cut hP)
    (fun _ _ => coprime_of_disjoint_prime_support hPQ hseed
      (rChen_pruned_hasPrimeSupport P D cut (fun p hp => (hP p hp).1))),
    rChen_oddTotientMass_pruned_eq P D cut hD hP]

end
end TwinSwitch.Sieve

end PartSieveWeights

section PartSieveCount

open Finset Dyadic2k.RI Filter
open scoped BigOperators

namespace TwinSwitch.Sieve

 
theorem rChen_count_from_weight {I J P : Finset ℕ} {D : ℕ} {w : ArithmeticFunction ℝ}
    (hp : ∀ p ∈ P, p.Prime)
    (hdom : ∀ r ∈ I, ∀ q ∈ J, 2 < r*q ∧
      (∀ p ∈ P, p < r*q - 2) ∧ ∀ d ∈ oddModuli D, w d ≠ 0 → Nat.Coprime (r*q) d)
    (hsupp : ∀ d, d ∉ oddModuli D → w d = 0)
    (hw : ∀ m, 0 < m → sieveSetIndicator P m ≤ divisorSum w m) :
    ((selected I J).card : ℝ) ≤ ((I ×ˢ J).card : ℝ) * oddTotientMass D w +
      ∑ d ∈ oddModuli D, w d * TwinSwitch.RChenDisp.discPrimeRect I J d := by
  classical
  have hdivSum (m : ℕ) (hm : 0 < m) : divisorSum w m =
      ∑ d ∈ oddModuli D, if d ∣ m then w d else 0 := by
    unfold divisorSum
    rw [← Finset.sum_filter]
    have he : (oddModuli D).filter (fun d => d ∣ m) = (m.divisors).filter (fun d => d ∈ oddModuli D) := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors]
      exact ⟨fun h => ⟨⟨h.2, hm.ne'⟩,h.1⟩, fun h => ⟨h.2,h.1.1⟩⟩
    rw [he]
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro d hd hnd
    exact hsupp d (fun hh => hnd (Finset.mem_filter.mpr ⟨hd, hh⟩))
  have hpoint (r q : ℕ) (hr : r ∈ I) (hq : q ∈ J) :
      (if (r*q-2).Prime then (1 : ℝ) else 0) ≤
        ∑ d ∈ oddModuli D, if r*q % d = 2 % d then w d else 0 := by
    obtain ⟨hm, hlt, _⟩ := hdom r hr q hq
    have hm' : 0 < r*q-2 := by omega
    have hd (d : ℕ) : d ∣ r*q - 2 ↔ r*q % d = 2 % d := by
      rw [← Nat.modEq_iff_dvd' (show 2 ≤ r*q by omega)]
      exact eq_comm
    simp_rw [← hd]
    rw [← hdivSum _ hm']
    apply le_trans _ (hw _ hm')
    unfold sieveSetIndicator
    by_cases hpr : Nat.Prime (r*q-2)
    · rw [ite_eq_left hpr, ite_eq_left]
      intro p hp' hpd
      exact (ne_of_lt (hlt p hp')) ((hpr.dvd_iff_eq (hp p hp').ne_one).mp hpd).symm
    · simp only [hpr, ite_false]
      split <;> norm_num
  have hc : ((selected I J).card : ℝ) = ∑ x ∈ I ×ˢ J, if (x.1*x.2-2).Prime then 1 else 0 := by
    unfold selected
    rw [Finset.card_filter]
    push_cast
    rfl
  rw [hc]
  calc
    _ ≤ ∑ x ∈ I ×ˢ J, ∑ d ∈ oddModuli D, if x.1*x.2 % d = 2 % d then w d else 0 := by
      apply Finset.sum_le_sum
      intro x hx
      exact hpoint x.1 x.2 (Finset.mem_product.mp hx).1 (Finset.mem_product.mp hx).2
    _ = _ := by
      rw [Finset.sum_comm]
      unfold oddTotientMass
      rw [mul_sum, ← sum_add_distrib]
      apply Finset.sum_congr rfl
      intro d hd
      by_cases hw0 : w d = 0
      · simp [hw0]
      have hcop : (I ×ˢ J).filter (fun x => Nat.Coprime (x.1*x.2) d) = I ×ˢ J := by
        apply Finset.filter_eq_self.mpr
        intro x hx
        obtain ⟨hr,hq⟩ := Finset.mem_product.mp hx
        exact (hdom _ hr _ hq).2.2 d hd hw0
      unfold TwinSwitch.RChenDisp.discPrimeRect
      rw [hcop, ← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul]
      ring

end TwinSwitch.Sieve

end PartSieveCount

section PartSieveRemainder

open Finset Dyadic2k.RI Filter
open scoped BigOperators

namespace TwinSwitch.Sieve

 
def rChen_RectangleDistribution : Prop :=
  ∀ u₀ : ℝ, 0 < u₀ → ∀ A B : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
    ∀ (t q r s : ℝ) (N U V : ℕ) (I : Finset ℕ),
      9/20 ≤ t → t ≤ 49/100 → AnalyticShape (binSlack/2) t q r s →
      (X : ℝ)^t/2 ≤ N → (N : ℝ) ≤ 2*(X : ℝ)^t →
      X ≤ 3*(N*U) → N*U ≤ 2*X → U ≤ V → 2*(V-U) ≤ U →
      (∀ p ∈ I, p.Prime ∧ N < p ∧ p ≤ 2*N) →
      ∀ (α : ℕ → ℝ) (β : ℕ → ℕ → ℝ),
        (∀ n, |α n| ≤ (n.divisors.card : ℝ)^B) →
        (∀ v w, β v w ≠ 0 → ∀ p : ℕ, p.Prime → p ∣ v*w → (X : ℝ)^u₀ ≤ (p : ℝ)) →
        (∀ v w, |β v w| ≤ ((v*w).divisors.card : ℝ)^B) →
        |∑ u ∈ oddModuli ⌊(X:ℝ)^q⌋₊, ∑ v ∈ oddModuli ⌊(X:ℝ)^r⌋₊,
          ∑ w ∈ oddModuli ⌊(X:ℝ)^s⌋₊,
            α u * β v w * TwinSwitch.RChenDisp.discPrimeRect I (ordinary U V) (u*v*w)| ≤
          C * X / (Real.log X)^A

private theorem convolution_sum_bounded (A B D : ℕ) (f g : ArithmeticFunction ℂ) (E : ℕ → ℂ)
    (hf : ∀ n, n ∉ oddModuli A → f n = 0) (hg : ∀ n, n ∉ oddModuli B → g n = 0)
    (hD : A*B ≤ D) :
    (∑ d ∈ oddModuli D, (f*g) d * E d) =
      ∑ a ∈ oddModuli A, ∑ b ∈ oddModuli B, f a * g b * E (a*b) := by
  classical
  unfold oddModuli at *
  let S := (Icc 1 A).filter Odd
  let T := (Icc 1 B).filter Odd
  let R := (Icc 1 D).filter Odd
  change (∑ d ∈ R, (f*g) d * E d) = ∑ a ∈ S, ∑ b ∈ T, f a*g b*E (a*b)
  have hmaps (ab : ℕ × ℕ) (hab : ab ∈ S ×ˢ T) : ab.1 * ab.2 ∈ R := by
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    obtain ⟨ha, haodd⟩ := Finset.mem_filter.mp ha
    obtain ⟨hb, hbodd⟩ := Finset.mem_filter.mp hb
    have ham := Finset.mem_Icc.mp ha
    have hbm := Finset.mem_Icc.mp hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos ham.1 hbm.1,
      (Nat.mul_le_mul ham.2 hbm.2).trans hD⟩, haodd.mul hbodd⟩
  rw [← Finset.sum_product']
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  apply Finset.sum_congr rfl
  intro d hd
  have hd0 : d ≠ 0 := Nat.ne_zero_of_lt (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
  rw [ArithmeticFunction.mul_apply, Finset.sum_mul]
  symm
  calc
    _ = ∑ ab ∈ (S ×ˢ T).filter (fun ab => ab.1*ab.2 = d), f ab.1*g ab.2*E d := by
      apply Finset.sum_congr rfl
      intro ab hab
      rw [(Finset.mem_filter.mp hab).2]
    _ = _ := ?_
  apply Finset.sum_subset
  · intro ab hab
    exact Nat.mem_divisorsAntidiagonal.mpr ⟨(Finset.mem_filter.mp hab).2, hd0⟩
  · intro ab hab hab'
    have he := (Nat.mem_divisorsAntidiagonal.mp hab).1
    by_cases h1 : ab.1 ∈ S
    · have h2 : ab.2 ∉ T := fun h2 => hab' (Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨h1,h2⟩, he⟩)
      rw [hg _ h2, mul_zero, zero_mul]
    · rw [hf _ h1, zero_mul, zero_mul]

private theorem convolution_odd {A B : ℕ} {f g : ArithmeticFunction ℂ}
    (hf : ∀ n, n ∉ oddModuli A → f n = 0) (hg : ∀ n, n ∉ oddModuli B → g n = 0) :
    ∀ n, n ∉ oddModuli (A*B) → (f*g) n = 0 := by
  classical
  intro n hn
  rw [ArithmeticFunction.mul_apply]
  apply Finset.sum_eq_zero
  intro ab hab
  have he := (Nat.mem_divisorsAntidiagonal.mp hab).1
  by_cases ha : ab.1 ∈ oddModuli A
  · have hb : ab.2 ∉ oddModuli B := by
      intro hb
      obtain ⟨ha, ha'⟩ := Finset.mem_filter.mp ha
      obtain ⟨hb, hb'⟩ := Finset.mem_filter.mp hb
      obtain ⟨ha₀, ha₁⟩ := Finset.mem_Icc.mp ha
      obtain ⟨hb₀, hb₁⟩ := Finset.mem_Icc.mp hb
      apply hn
      rw [← he]
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos ha₀ hb₀,
        Nat.mul_le_mul ha₁ hb₁⟩, ha'.mul hb'⟩
    rw [hg _ hb, mul_zero]
  · rw [hf _ ha, zero_mul]

private theorem sum_odd_extend {A D : ℕ} (f : ArithmeticFunction ℂ) (E : ℕ → ℂ)
    (hA : A ≤ D) (hf : ∀ n, n ∉ oddModuli A → f n = 0) :
    (∑ d ∈ oddModuli D, f d * E d) = ∑ d ∈ oddModuli A, f d * E d := by
  symm
  apply Finset.sum_subset
  · exact Finset.filter_subset_filter Odd (Finset.Icc_subset_Icc_right hA)
  · intro d _ hd
    rw [hf d hd, zero_mul]

section
variable {ι : Type*} [Fintype ι]

 
theorem rChen_convolution_sum_three (A B C D : ℕ) (f g h : ArithmeticFunction ℂ) (E : ℕ → ℂ)
    (hf : ∀ n, n ∉ oddModuli A → f n = 0) (hg : ∀ n, n ∉ oddModuli B → g n = 0)
    (hh : ∀ n, n ∉ oddModuli C → h n = 0)
    (hD : A*B*C ≤ D) :
    (∑ d ∈ oddModuli D, (f*g*h) d * E d) =
      ∑ a ∈ oddModuli A, ∑ b ∈ oddModuli B, ∑ c ∈ oddModuli C,
        (f a * (g b*h c)) * E (a*b*c) := by
  rw [convolution_sum_bounded _ _ _ _ _ _ (convolution_odd hf hg) hh hD]
  calc
    _ = ∑ c ∈ oddModuli C, ∑ d ∈ oddModuli (A*B), (f*g) d * (h c * E (d*c)) := by
      simp only [mul_assoc]
      exact Finset.sum_comm
    _ = ∑ c ∈ oddModuli C, ∑ a ∈ oddModuli A, ∑ b ∈ oddModuli B,
        f a * g b * (h c * E (a*b*c)) := by
      apply Finset.sum_congr rfl
      intro c _
      exact convolution_sum_bounded A B (A*B) f g (fun d => h c * E (d*c)) hf hg le_rfl
    _ = _ := by
      simp only [mul_assoc]
      rw [Finset.sum_comm (s := oddModuli C) (t := oddModuli A)]
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm

end

noncomputable def rChen_asComplex (f : ArithmeticFunction ℝ) : ArithmeticFunction ℂ :=
  ⟨fun n => (f n : ℂ), by simp⟩

@[simp] theorem asComplex_apply (f : ArithmeticFunction ℝ) (n : ℕ) : rChen_asComplex f n = (f n : ℂ) := rfl

noncomputable def rChen_oddPart (f : ArithmeticFunction ℂ) : ArithmeticFunction ℂ :=
  ⟨fun n => if Odd n then f n else 0, by simp⟩

private theorem oddPart_apply (f : ArithmeticFunction ℂ) (n : ℕ) :
    rChen_oddPart f n = if Odd n then f n else 0 := rfl

private theorem oddPart_norm (f : ArithmeticFunction ℂ) (n : ℕ) : ‖rChen_oddPart f n‖ ≤ ‖f n‖ := by
  rw [oddPart_apply]
  split <;> simp

private theorem oddPart_support {f : ArithmeticFunction ℂ} {D : ℕ}
    (hf : ∀ n, D < n → f n = 0) (n : ℕ) (hn : n ∉ oddModuli D) : rChen_oddPart f n = 0 := by
  by_cases h : Odd n
  · have hn₀ : 1 ≤ n := by by_contra! hh; interval_cases n; exact (by decide : ¬Odd (0 : ℕ)) h
    have hnD : D < n := lt_of_not_ge fun hd => hn (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn₀,hd⟩,h⟩)
    rw [oddPart_apply, ite_eq_left h, hf n hnD]
  · rw [oddPart_apply, ite_eq_right h]

private theorem odd_dvd {n a : ℕ} (hn : Odd n) (ha : a ∣ n) : Odd a := by
  obtain ⟨b, hb⟩ := ha
  exact (Nat.odd_mul.mp (hb ▸ hn)).1

private theorem oddPart_mul (f g : ArithmeticFunction ℂ) {n : ℕ} (hn : Odd n) :
    (rChen_oddPart f * rChen_oddPart g) n = (f*g) n := by
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
  apply Finset.sum_congr rfl
  intro ab hab
  have hh := Nat.mem_divisorsAntidiagonal.mp hab
  have hs : Odd ab.1 ∧ Odd ab.2 := Nat.odd_mul.mp (hh.1 ▸ hn)
  rw [oddPart_apply, oddPart_apply, ite_eq_left hs.1, ite_eq_left hs.2]

private theorem oddPart_three (f g h : ArithmeticFunction ℂ) {n : ℕ} (hn : Odd n) :
    (rChen_oddPart f * rChen_oddPart g * rChen_oddPart h) n = (f*g*h) n := by
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
  apply Finset.sum_congr rfl
  intro ab hab
  have hs : Odd ab.1 ∧ Odd ab.2 := Nat.odd_mul.mp ((Nat.mem_divisorsAntidiagonal.mp hab).1 ▸ hn)
  rw [oddPart_mul f g hs.1, oddPart_apply, ite_eq_left hs.2]

 
theorem rChen_bound_box {ι : Type*} [Fintype ι]
    (W : ι → ℂ) (f g h : ι → ArithmeticFunction ℂ) (E : ℕ → ℝ)
    {A B C D J : ℕ} {cost err : ℝ}
    (hf : ∀ a n, A < n → f a n = 0) (hg : ∀ a n, B < n → g a n = 0)
    (hh : ∀ a n, C < n → h a n = 0)
    (hb : ∀ a n, ‖f a n‖ ≤ (n.divisors.card : ℝ)^J ∧
      ‖g a n‖ ≤ (n.divisors.card : ℝ)^J ∧ ‖h a n‖ ≤ (n.divisors.card : ℝ)^J)
    {Rough : ℕ → Prop} (hrough : ∀ a n p, p.Prime → p ∣ n → (g a n ≠ 0 ∨ h a n ≠ 0) → Rough p)
    (hw : (∑ a, ‖W a‖) ≤ cost) (herr : 0 ≤ err)
    (hzero : ∀ n, D < n → (∑ a, W a*(f a*g a*h a) n) = 0)
    (hdist : ∀ (α : ℕ → ℝ) (β : ℕ → ℕ → ℝ),
      (∀ n, |α n| ≤ (n.divisors.card : ℝ)^(J+J)) →
      (∀ v w, β v w ≠ 0 → ∀ p : ℕ, p.Prime → p ∣ v*w → Rough p) →
      (∀ v w, |β v w| ≤ ((v*w).divisors.card : ℝ)^(J+J)) →
      |∑ u ∈ oddModuli A, ∑ v ∈ oddModuli B, ∑ w ∈ oddModuli C, α u*β v w*E (u*v*w)| ≤ err) :
    |∑ d ∈ oddModuli D, (∑ a, W a*(f a*g a*h a) d).re * E d| ≤ 4 * cost * err := by
  classical
  let M := A*B*C
  let L := max D M
  have hDL : D ≤ L := le_max_left _ _
  have hML : M ≤ L := le_max_right _ _
  have hsum (a : ι) :
      (∑ d ∈ oddModuli L, (f a*g a*h a) d * (E d : ℂ)) =
        ∑ u ∈ oddModuli A, ∑ v ∈ oddModuli B, ∑ w ∈ oddModuli C,
          f a u * (g a v * h a w) * (E (u*v*w) : ℂ) := by
    have hh' := rChen_convolution_sum_three A B C L (rChen_oddPart (f a)) (rChen_oddPart (g a)) (rChen_oddPart (h a))
      (fun n => (E n : ℂ)) (oddPart_support (hf a)) (oddPart_support (hg a))
      (oddPart_support (hh a)) hML
    convert hh' using 1
    · apply Finset.sum_congr rfl
      intro n hn
      rw [oddPart_three _ _ _ (Finset.mem_filter.mp hn).2]
    · apply Finset.sum_congr rfl
      intro u hu
      apply Finset.sum_congr rfl
      intro v hv
      apply Finset.sum_congr rfl
      intro w hw'
      simp only [oddPart_apply, ite_eq_left (Finset.mem_filter.mp hu).2,
        ite_eq_left (Finset.mem_filter.mp hv).2, ite_eq_left (Finset.mem_filter.mp hw').2]
  have hex : (∑ d ∈ oddModuli D, (∑ a, W a*(f a*g a*h a) d).re * E d) =
       ∑ d ∈ oddModuli L, (∑ a, W a*(f a*g a*h a) d).re * E d := by
    apply Finset.sum_subset (Finset.filter_subset_filter Odd (Finset.Icc_subset_Icc_right hDL))
    intro n hn hnot
    have hlt : D < n := by
      obtain ⟨hn₀, hn₁⟩ := Finset.mem_filter.mp hn
      exact lt_of_not_ge fun hh' => hnot (Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn₀).1, hh'⟩, hn₁⟩)
    rw [hzero n hlt, Complex.zero_re, zero_mul]
  have hrew : (∑ d ∈ oddModuli D, (∑ a, W a*(f a*g a*h a) d).re * E d) =
      ∑ u ∈ oddModuli A, ∑ v ∈ oddModuli B, ∑ w ∈ oddModuli C,
        (∑ a, W a*(f a u * (g a v * h a w))).re * E (u*v*w) := by
    rw [hex]
    simp only [Complex.re_sum, Finset.sum_mul]
    have H (u v : ℂ) (z : ℝ) : (u * v).re * z = (u * (v * (z : ℂ))).re := by
      rw [← mul_assoc, Complex.mul_re]; simp
    simp_rw [H]
    rw [tensor_sum_swap _ _ _ (fun a u v w => (W a * ((f a u * (g a v * h a w)) *
      (E (u*v*w) : ℂ))).re), Finset.sum_comm (s := oddModuli L) (t := univ)]
    apply Finset.sum_congr rfl
    intro a _
    rw [← Complex.re_sum, ← Finset.mul_sum, hsum a]
    simp only [Finset.mul_sum,Complex.re_sum]
  rw [hrew]
  apply real_tensor_error W (fun a n => f a n) (fun a v w => g a v * h a w) E _ _ _ cost err herr hw
  intro a b c
  apply hdist
  · intro n
    have hn : (n.divisors.card : ℝ) ^ J ≤ (n.divisors.card : ℝ) ^ (J+J) := by
      by_cases hz : n = 0
      · subst n; simp; by_cases he : J = 0 <;> simp [he]
      · apply pow_le_pow_right₀ _ (by omega)
        exact_mod_cast (show 1 ≤ n.divisors.card from card_pos.mpr ⟨1, by simp [hz]⟩)
    exact (coord_bound b _).trans ((hb a n).1.trans hn)
  · intro v w hn p hp hpd
    have hneq : g a v ≠ 0 ∧ h a w ≠ 0 := by
      by_contra! hb'
      by_cases h0 : g a v = 0
      · exact hn (by simp [h0, coord])
      · have h1 := hb' h0
        exact hn (by simp [h1, coord])
    rcases hp.dvd_mul.mp hpd with hv | hw'
    · exact hrough a v p hp hv (Or.inl hneq.1)
    · exact hrough a w p hp hw' (Or.inr hneq.2)
  · intro v w
    by_cases hv : v = 0
    · subst v; simp [coord]
    by_cases hw' : w = 0
    · subst w; simp [coord]
    have hd := mul_ne_zero hv hw'
    have hV : v.divisors ⊆ (v*w).divisors := fun d hd' =>
      Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors hd').trans (dvd_mul_right _ _), hd⟩
    have hW : w.divisors ⊆ (v*w).divisors := fun d hd' =>
      Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors hd').trans (dvd_mul_left _ _), hd⟩
    rw [pow_add]
    exact (coord_bound c _).trans ((norm_mul _ _).le.trans (mul_le_mul
      ((hb a v).2.1.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast card_le_card hV) _))
      ((hb a w).2.2.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast card_le_card hW) _))
      (norm_nonneg _) (by positivity)))

theorem rChen_abs_sum_pruned_box {r X D U J : ℕ} {P : Finset ℕ}
    (j : Fin r → ℕ) (t cut : ℝ) (i : Fin 160) (hX : 1 < X) (hD : 2 ≤ D) (hDX : D ≤ X)
    (hDa : (D : ℝ) ≤ (X : ℝ)^theta i) (ht₁ : binLo i ≤ t) (ht₂ : t ≤ binHi i)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≤ X) (hcut : i.val < 80 → cut ≤ (X:ℝ)^stop i)
    (hU : ((U * 2^r : ℕ) : ℝ) ≤ (X:ℝ)^(binSlack/100)) (hUp : 1 ≤ U)
    (hj : j ∈ cutBoxProfiles P X r D cut) (seed : ArithmeticFunction ℂ)
    (hs : ∀ n, U < n → seed n = 0) (hB : ∀ n, ‖seed n‖ ≤ (n.divisors.card : ℝ)^J)
    (E : ℕ → ℝ) (err : ℝ) (he : 0 ≤ err)
    {Rough : ℕ → Prop} (hrough : ∀ p ∈ P, Rough p)
    (hdist : ∀ (q a b : ℝ), AnalyticShape (binSlack/2) t q a b →
      ∀ (α : ℕ → ℝ) (β : ℕ → ℕ → ℝ),
        (∀ n, |α n| ≤ (n.divisors.card : ℝ)^(2*(J+r+1))) →
        (∀ v w, β v w ≠ 0 → ∀ p : ℕ, p.Prime → p ∣ v*w → Rough p) →
        (∀ v w, |β v w| ≤ ((v*w).divisors.card : ℝ)^(2*(J+r+1))) →
        |∑ u ∈ oddModuli ⌊(X:ℝ)^q⌋₊, ∑ v ∈ oddModuli ⌊(X:ℝ)^a⌋₊,
          ∑ w ∈ oddModuli ⌊(X:ℝ)^b⌋₊, α u*β v w*E (u*v*w)| ≤ err) :
    |∑ n ∈ oddModuli (U*D), (∑ d ∈ n.divisors, seed d * prunedBoxCount P j D cut (n/d)).re * E n| ≤
      4 * (3 + 2 * Real.log (rosserGridModulus X r)) ^ Fintype.card (RosserRow r) * err := by
  classical
  have hj' : ∃ x ∈ Fintype.piFinset (cutPrimeBox P j cut), tupleRosserCut D true x :=
    (Finset.mem_filter.mp hj).2
  obtain ⟨q,a,b,W,α,β,γ,hshape,hcost,hbound,hsupp,hprime,hrep⟩ :=
    pruned_box_complex j hX hD hDX hDa ht₁ ht₂ hP hcut hU hUp hj' seed hs hB
  simp_rw [hrep]
  apply rChen_bound_box W α β γ E (fun k n => (hsupp k n).1)
    (fun k n => (hsupp k n).2.1) (fun k n => (hsupp k n).2.2) hbound
    (fun k n p hp hpd hn => hrough p (hprime k n p hp hpd hn)) hcost he
  · intro n hmod
    rw [← hrep]
    apply Finset.sum_eq_zero
    intro d hd
    by_cases h : U < d
    · rw [hs _ h, zero_mul]
    · have hdn : D ≤ n/d := by
        by_contra! hlt
        have hle := Nat.mul_le_mul (le_of_not_gt h) hlt.le
        rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)] at hle
        exact hmod.not_ge hle
      rw [prunedBox_eq_zero hdn, mul_zero]
  · intro A B hA hB' hB₀
    apply hdist q a b hshape A B ?_ hB' ?_
    · simpa only [two_mul] using hA
    · simpa only [two_mul] using hB₀

 
theorem rChen_bound_pruned_remainder {X D U R J : ℕ} {P : Finset ℕ} {t cut u : ℝ} {i : Fin 160}
    (hX : 1 < X) (hD : 2 ≤ D) (hDX : D ≤ X) (hu : 0 < u) (hR : ⌈1/u⌉₊ ≤ R)
    (hDa : (D : ℝ) ≤ (X:ℝ)^theta i) (ht₁ : binLo i ≤ t) (ht₂ : t ≤ binHi i)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≤ X ∧ (X:ℝ)^u ≤ (p:ℝ))
    (hcut : 0 < cut) (hcut' : i.val < 80 → cut ≤ (X:ℝ)^stop i)
    (hU : ((U*2^R : ℕ) : ℝ) ≤ (X:ℝ)^(binSlack/100)) (hUp : 1 ≤ U)
    (seed : ArithmeticFunction ℝ) (hs : ∀ n, U < n → seed n = 0)
    (hB : ∀ n, |seed n| ≤ (n.divisors.card : ℝ)^J) (E : ℕ → ℝ) (err : ℝ) (he : 0 ≤ err)
    (hdist : ∀ (q a b : ℝ), AnalyticShape (binSlack/2) t q a b →
      ∀ (α : ℕ → ℝ) (β : ℕ → ℕ → ℝ),
        (∀ n, |α n| ≤ (n.divisors.card : ℝ)^(2*(J+R+1))) →
        (∀ v w, β v w ≠ 0 → ∀ p : ℕ, p.Prime → p ∣ v*w → (X:ℝ)^u ≤ (p:ℝ)) →
        (∀ v w, |β v w| ≤ ((v*w).divisors.card : ℝ)^(2*(J+R+1))) →
        |∑ a₁ ∈ oddModuli ⌊(X:ℝ)^q⌋₊, ∑ a₂ ∈ oddModuli ⌊(X:ℝ)^a⌋₊,
          ∑ a₃ ∈ oddModuli ⌊(X:ℝ)^b⌋₊, α a₁*β a₂ a₃*E (a₁*a₂*a₃)| ≤ err) :
    |∑ n ∈ oddModuli (U*D), (seed * prunedArithmetic P D cut) n * E n| ≤
      (∑ r : Fin (R+1), rosserExpansionCost X r.val) * err := by
  classical
  let F (r : Fin (R+1)) := cutBoxProfiles P X r.val D cut
  let K (r : Fin (R+1)) := 4 * (3 + 2 * Real.log (rosserGridModulus X r.val)) ^ Fintype.card (RosserRow r.val)
  let T (r : Fin (R+1)) (j : Fin r.val → ℕ) (n : ℕ) :=
    (∑ d ∈ n.divisors, rChen_asComplex seed d * prunedBoxCount P j D cut (n/d)).re
  have hcoe (n : ℕ) : (seed * prunedArithmetic P D cut) n =
      ∑ r : Fin (R+1), (-1 : ℝ)^r.val * ∑ j ∈ F r, T r j n := by
    rw [convolution_apply]
    simp_rw [pruned_rank_sum hu hX hDX hR P (fun p hp => ⟨(hP p hp).1,(hP p hp).2.2⟩) cut hcut,
      pruned_group_by_boxes P X _ D _ cut (fun p hp => (hP p hp).2.1), Complex.re_sum,
      Finset.mul_sum]
    rw [Finset.sum_comm (s := n.divisors) (t := univ)]
    apply Finset.sum_congr rfl
    intro r _
    rw [Finset.sum_comm (s := n.divisors) (t := F r)]
    simp only [T, Complex.re_sum, asComplex_apply, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro d _
    ring
  have hrew : (∑ n ∈ oddModuli (U*D), (seed * prunedArithmetic P D cut) n * E n) =
      ∑ r : Fin (R+1), ∑ j ∈ F r, (-1 : ℝ)^r.val * (∑ n ∈ oddModuli (U*D), T r j n * E n) := by
    simp only [hcoe, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm (s := oddModuli (U*D)) (t := univ)]
    apply Finset.sum_congr rfl
    intro r _
    exact Finset.sum_comm
  have hb (r : Fin (R+1)) (j : Fin r.val → ℕ) (hj : j ∈ F r) :
      |∑ n ∈ oddModuli (U*D), T r j n * E n| ≤ K r * err := by
    have hUr : ((U * 2^r.val : ℕ) : ℝ) ≤ (X:ℝ)^(binSlack/100) := by
      have hp : 2^r.val ≤ (2:ℕ)^R := Nat.pow_le_pow_right (by norm_num) (by have := r.isLt; omega)
      apply le_trans _ hU
      exact_mod_cast Nat.mul_le_mul_left U hp
    apply rChen_abs_sum_pruned_box j t cut i hX hD hDX hDa ht₁ ht₂
      (fun p hp => ⟨(hP p hp).1,(hP p hp).2.1⟩) hcut' hUr hUp hj (rChen_asComplex seed)
      (fun n hn => by simp [hs n hn]) (fun n => by simpa [Complex.norm_real, Real.norm_eq_abs] using hB n)
      E err he (fun p hp => (hP p hp).2.2)
    · intro q a b hshape α β hα hβ hβ'
      refine hdist q a b hshape α β ?_ hβ ?_
      · intro n
        by_cases hn : n = 0
        · subst n
          have hz := hα 0
          simpa [Nat.divisors_zero, show 2*(J+r.val+1) ≠ 0 by omega,
            show 2*(J+R+1) ≠ 0 by omega] using hz
        · have hn₁ : (1:ℝ) ≤ n.divisors.card := by
            exact_mod_cast (show 1 ≤ n.divisors.card from card_pos.mpr ⟨1, by simp [hn]⟩)
          have hpow : 2*(J+r.val+1) ≤ 2*(J+R+1) := by have := r.isLt; omega
          exact (hα n).trans (pow_le_pow_right₀ hn₁ hpow)
      · intro v w
        by_cases hn : v*w = 0
        · have hz := hβ' v w
          simpa [hn, Nat.divisors_zero, show 2*(J+r.val+1) ≠ 0 by omega,
            show 2*(J+R+1) ≠ 0 by omega] using hz
        · have hn₁ : (1:ℝ) ≤ (v*w).divisors.card := by
            exact_mod_cast (show 1 ≤ (v*w).divisors.card from card_pos.mpr ⟨1, by simp [hn]⟩)
          have hpow : 2*(J+r.val+1) ≤ 2*(J+R+1) := by have := r.isLt; omega
          exact (hβ' v w).trans (pow_le_pow_right₀ hn₁ hpow)
  rw [hrew, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro r _
  calc
    _ ≤ ∑ j ∈ F r, |(-1:ℝ)^r.val * ∑ n ∈ oddModuli (U*D), T r j n * E n| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ F r, K r * err := by
      apply Finset.sum_le_sum
      intro j hj
      simpa only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] using hb r j hj
    _ ≤ rosserExpansionCost X r.val * err := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      unfold rosserExpansionCost
      rw [mul_assoc]
      have hcard : ((F r).card : ℝ) ≤ ((Nat.log 2 X + 1 : ℕ) : ℝ)^r.val := by
        exact_mod_cast cutBox_card P X r.val D cut
      have hK : 0 ≤ K r := by
        unfold K
        have h := Real.log_natCast_nonneg (rosserGridModulus X r.val)
        positivity
      simpa only [K, mul_assoc] using mul_le_mul_of_nonneg_right hcard (mul_nonneg hK he)

end TwinSwitch.Sieve

end PartSieveRemainder

end ReboundSieveRemainder

section ReboundSieveFinal

-- Adapted from Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.SieveFinal
section PartSieveGrowth

open Finset Filter Dyadic2k.RI
open scoped BigOperators

namespace TwinSwitch.Sieve

 
private theorem rosserGridModulus_le {N : ℕ} (hN : 0 < N) (r : ℕ) :
    rosserGridModulus N r ≤ (6 * (r + 4)) ^ 3 * N ^ 3 := by
  let R := r + 4
  let X := R * N
  have hRX : R ≤ X := Nat.le_mul_of_pos_right _ hN
  have hNX : N ≤ X := Nat.le_mul_of_pos_left _ (by dsimp only [R]; omega)
  have hX : 1 ≤ X := by omega
  have hU : rosserGridScale N r ≤ 2 * X := by
    change R * (N + 1) ≤ 2 * X
    rw [Nat.mul_add_one]
    change X + R ≤ 2 * X
    omega
  have huN := Nat.mul_le_mul hU hNX
  have hx2 : X ≤ X ^ 2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ hX
  have hmid : 3 * (rosserGridScale N r * N + 1) + 2 * N + 1 ≤ 12 * X ^ 2 := by
    nlinarith only [huN, hNX, hx2, hX]
  have hq := Nat.mul_le_mul hRX hmid
  have hx3 : 1 ≤ X ^ 3 := Nat.one_le_pow _ _ hX
  change R * (3 * (rosserGridScale N r * N + 1) + 2 * N + 1) + 2 ≤ (6 * R) ^ 3 * N ^ 3
  rw [show (6 * R) ^ 3 * N ^ 3 = 216 * X ^ 3 by dsimp only [X]; ring]
  nlinarith only [hq, hx3]

private theorem rosser_cost_logarithm (r : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ, 2 ≤ X →
    rosserExpansionCost X r ≤ C * (1 + Real.log (X:ℝ)) ^ ((r + 1)^2) := by
  let M : ℝ := ((6 * (r + 4) : ℕ) : ℝ)^3
  let F := 3 + 2 * Real.log M + 6
  let G := 1 + (Real.log 2)⁻¹
  let m := Fintype.card (RosserRow r)
  have hM : 1 ≤ M := one_le_pow₀ (by exact_mod_cast (show 1 ≤ (6*(r+4) : ℕ) by omega))
  have hMl := Real.log_nonneg hM
  have h2l : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hF : 0 ≤ F := by dsimp [F]; linarith
  have hG : 0 ≤ G := by dsimp [G]; positivity
  refine ⟨4 * G^r * F^m, by positivity, ?_⟩
  intro X hX
  have hX' : 1 < (X:ℝ) := by exact_mod_cast (show 1 < X by omega)
  have hXlog := Real.log_pos hX'
  have hgrid : (rosserGridModulus X r : ℝ) ≤ M * (X:ℝ)^3 := by
    dsimp [M]
    exact_mod_cast rosserGridModulus_le (by omega : 0<X) r
  have hgridlog := Real.log_le_log (by exact_mod_cast NeZero.pos (rosserGridModulus X r)) hgrid
  rw [Real.log_mul (by linarith : M ≠ 0) (by positivity), Real.log_pow (X:ℝ) 3] at hgridlog
  norm_num only [Nat.cast_ofNat] at hgridlog
  have hbox : 3 + 2 * Real.log (rosserGridModulus X r : ℝ) ≤ F * (1 + Real.log (X:ℝ)) := by
    dsimp [F]
    nlinarith [mul_nonneg hMl hXlog.le]
  have hpow := Nat.pow_log_le_self 2 (by omega : X ≠ 0)
  have hln := Real.log_le_log (by positivity : 0 < (2:ℝ)^Nat.log 2 X)
    (by exact_mod_cast hpow : (2:ℝ)^Nat.log 2 X ≤ (X:ℝ))
  rw [Real.log_pow] at hln
  have hnatlog : (Nat.log 2 X : ℝ) ≤ Real.log (X:ℝ) / Real.log 2 := (le_div_iff₀ h2l).mpr hln
  have hlen : ((Nat.log 2 X + 1 : ℕ):ℝ) ≤ G * (1 + Real.log (X:ℝ)) := by
    push_cast
    dsimp [G]
    rw [div_eq_mul_inv] at hnatlog
    nlinarith [inv_nonneg.mpr h2l.le]
  have hcard : r+m = (r+1)^2 := by
    simp only [m,Fintype.card_sum,Fintype.card_prod,Fintype.card_unit,Fintype.card_fin]
    ring
  unfold rosserExpansionCost
  calc
    _ ≤ (G * (1 + Real.log (X:ℝ))) ^ r * (4 * (F * (1 + Real.log (X:ℝ))) ^ m) := by
      have h₀ : 0 ≤ (3 + 2 * Real.log (rosserGridModulus X r : ℝ)) := by
        linarith [Real.log_natCast_nonneg (rosserGridModulus X r)]
      apply mul_le_mul (pow_le_pow_left₀ (by positivity) hlen _)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₀ hbox _) (by norm_num)) (by positivity)
      positivity
    _ = _ := by rw [← hcard, pow_add, mul_pow, mul_pow]; ring

private theorem rosser_total_logarithm (R : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ, 2 ≤ X →
    (∑ r : Fin (R+1), rosserExpansionCost X r.val) ≤ C * (1 + Real.log (X:ℝ)) ^ ((R+1)^2) := by
  classical
  choose C hC hbound using rosser_cost_logarithm
  refine ⟨∑ r : Fin (R+1), C r.val, Finset.sum_nonneg fun r _ => hC r.val, ?_⟩
  intro X hX
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro r _
  apply (hbound r.val X hX).trans
  apply mul_le_mul_of_nonneg_left _ (hC r.val)
  apply pow_le_pow_right₀ (by linarith [Real.log_natCast_nonneg X])
  exact Nat.pow_le_pow_left (by have := r.isLt; omega) _

 
theorem rChen_cost_absorbed (R : ℕ) (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ X : ℕ in atTop,
    (∑ r : Fin (R+1), rosserExpansionCost X r.val) *
      (C * X / (Real.log X)^((R+1)^2+5)) ≤ X / (Real.log X)^4 := by
  obtain ⟨K, hK, hbound⟩ := rosser_total_logarithm R
  let m := (R+1)^2
  have hlog : Tendsto (fun X : ℕ => Real.log (X:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (2:ℕ), hlog.eventually_ge_atTop (max 1 (K*C*2^m))] with X hX hX'
  let L := Real.log (X:ℝ)
  have hL : 1 ≤ L := (le_max_left _ _).trans hX'
  have hL0 : 0 < L := by linarith
  have ht := (le_max_right 1 (K*C*2^m)).trans hX'
  have hgrowth : (∑ r : Fin (R+1), rosserExpansionCost X r.val) * C ≤ L ^ (m+1) := by
    calc
      _ ≤ (K * (1+L)^m) * C := mul_le_mul_of_nonneg_right (hbound X hX) hC
      _ ≤ (K * (2*L)^m) * C := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity : 0 ≤ 1+L) (by linarith : 1+L ≤ 2*L) _) hK) hC
      _ = (K*C*2^m) * L^m := by rw [mul_pow]; ring
      _ ≤ L^(m+1) := by rw [pow_succ, mul_comm (L^m) L]; exact mul_le_mul_of_nonneg_right ht (by positivity)
  change (∑ r : Fin (R+1), rosserExpansionCost X r.val) * (C * X / L^(m+5)) ≤ X / L^4
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ = ((∑ r : Fin (R+1), rosserExpansionCost X r.val) * C) * (X:ℝ) * L^4 := by ring
    _ ≤ L^(m+1) * (X:ℝ) * L^4 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hgrowth (Nat.cast_nonneg _)) (by positivity)
    _ = _ := by rw [show m+5 = (m+1)+4 by omega, pow_add]; ring

end TwinSwitch.Sieve

end PartSieveGrowth

section PartSieveNormalization

open Finset Real Filter Topology ChenCore Dyadic2k.RI BuchstabSwitching

namespace TwinSwitch.Sieve
noncomputable section

private def costRatio (i : Fin 160) := buchstabF cBuchstab 2 * (1 + charge i)

private theorem costRatio_eq (i : Fin 160) :
    costRatio i = exp eulerMascheroniConstant * (1 + charge i) := by
  rw [costRatio, buchstabF_on_zero_three cBuchstab (by norm_num : (0:ℝ) < 2)
    (by norm_num), cBuchstab]
  ring

private theorem choose_slack (i : Fin 160) {η : ℝ} (hη : 0 < η) :
    ∃ e : ℝ, 0 < e ∧ ∀ᶠ X : ℕ in atTop,
      exp e * (costRatio i + e) * sieveV chenG (siftPrimes 2 1 ((X : ℝ)^(theta i/2))) ≤
        (rate i + η) * twinConst / log X := by
  let L := 2 * twinConst * exp (-eulerMascheroniConstant)
  let g := fun e : ℝ => exp e * (costRatio i + e) * L
  have hg : ContinuousAt g 0 :=
    (continuous_exp.continuousAt.mul (continuousAt_const.add (continuousAt_id' (0:ℝ)))).mul continuousAt_const
  have h0 : g 0 = rate i * twinConst * (theta i/2) := by
    unfold g L rate
    rw [exp_zero, costRatio_eq, exp_neg]
    have ht := (bin_geometry i).theta_pos
    have he := exp_pos eulerMascheroniConstant
    field_simp
    ring
  have hgap : g 0 < (rate i + η) * twinConst * (theta i/2) := by
    have ht := (bin_geometry i).theta_pos
    have hc := twinConst_pos
    rw [h0]
    gcongr
    exact lt_add_of_pos_right _ hη
  have he := (hg.continuousWithinAt (s := Set.Ioi (0 : ℝ))).tendsto.eventually
    (eventually_lt_nhds hgap)
  obtain ⟨e, he, hg'⟩ := (eventually_mem_nhdsWithin.and he).exists
  refine ⟨e, he, ?_⟩
  have ht := half_pos (bin_geometry i).theta_pos
  have hv := (chen_sieveV_log_tendsto.comp
    ((tendsto_rpow_atTop ht).comp tendsto_natCast_atTop_atTop)).const_mul (exp e * (costRatio i + e))
  filter_upwards [hv.eventually (eventually_lt_nhds hg'),
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1:ℝ))] with X h hX
  change 1 < (X : ℝ) at hX
  dsimp only [Function.comp_apply] at h
  rw [log_rpow (zero_lt_one.trans hX)] at h
  rw [le_div_iff₀ (log_pos hX)]
  apply le_of_mul_le_mul_right _ ht
  linarith only [h]

private theorem threshold_iff {X M : ℕ} {u : ℝ} (hX : 1 < (X : ℝ)) :
    (∀ p : ℕ, p ≤ smallThreshold X u ↔ (p : ℝ) < (X : ℝ)^u) ∧
      smallThreshold X u ^ M ≤ seedLevel X M u := by
  have hpos : 0 < (X : ℝ)^u := rpow_pos_of_pos (zero_lt_one.trans hX) _
  have hc : 0 < ⌈(X : ℝ)^u⌉₊ := Nat.ceil_pos.mpr hpos
  have h (p : ℕ) : p ≤ smallThreshold X u ↔ (p : ℝ) < (X : ℝ)^u := by
    rw [← Nat.lt_ceil, smallThreshold]
    omega
  refine ⟨h, Nat.le_floor ?_⟩
  rw [Nat.cast_pow, mul_comm (M : ℝ), rpow_mul (Nat.cast_nonneg _), rpow_natCast]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) ((h _).mp le_rfl).le M

private theorem splitPrimes {i : Fin 160} {X : ℕ} {u : ℝ}
    (hX : 1 < (X : ℝ)) (hu : u ≤ theta i/2) :
    let Q := oddCoprimePrimesUpTo 2 (smallThreshold X u)
    let P := sieveLarge i X u
    Disjoint Q P ∧
    (∏ p ∈ Q, (1 - 1 / ((p : ℝ) - 1))) = sieveV chenG Q ∧
    sieveV chenG Q * sieveV chenG P = sieveV chenG (siftPrimes 2 1 ((X : ℝ)^(theta i/2))) := by
  intro Q P
  have ht := (threshold_iff (u := u) (M := 1) hX).1
  have hQ (p : ℕ) : p ∈ Q ↔ (p : ℝ) < (X : ℝ)^u ∧ p.Prime ∧ 2 < p ∧ ¬ p ∣ 2 := by
    simp only [Q, oddCoprimePrimesUpTo, oddPrimesUpTo, mem_filter, mem_range, Nat.lt_succ_iff, ht]
    constructor
    · rintro ⟨⟨hp, h, ho⟩, hnd⟩
      have hp' := h.two_le
      have hn : p ≠ 2 := fun he => hnd (by rw [he])
      exact ⟨hp,h,by omega,hnd⟩
    · rintro ⟨hp,h,hl,hnd⟩
      exact ⟨⟨hp,h,h.odd_of_ne_two (by omega)⟩,hnd⟩
  have hdis : Disjoint Q P := by
    rw [Finset.disjoint_left]
    exact fun _ hq hp => (not_le.mpr ((hQ _).mp hq).1) (mem_filter.mp hp).2
  refine ⟨hdis, ?_, ?_⟩
  · refine prod_congr rfl ?_
    intro p hp
    rw [chenG, ite_eq_left ((hQ _).mp hp).2.2.1]
  have heq : Q ∪ P = siftPrimes 2 1 ((X : ℝ)^(theta i/2)) := by
    ext p
    rw [mem_union, hQ]
    simp only [P, sieveLarge, largePrimes, siftPrimes, mem_filter, mem_range, Nat.lt_ceil, mul_one]
    constructor
    · rintro (h|h)
      · exact ⟨h.1.trans_le (rpow_le_rpow_of_exponent_le hX.le hu),h.2⟩
      · exact h.1
    · intro h
      rcases lt_or_ge (p:ℝ) ((X:ℝ)^u) with hp|hp
      · exact Or.inl ⟨hp,h.2⟩
      · exact Or.inr ⟨h,hp⟩
  unfold sieveV
  rw [← prod_union hdis, heq]

private theorem actual_eq (i : Fin 160) {X : ℕ} (hX : 1 < (X : ℝ)) (u : ℝ) :
    let P := sieveLarge i X u
    trimmedWPlus chenG (sieveLevel i X) (actualCut i X) P =
      mainWeight i (sieveLevel i X) ((X : ℝ)^stop i) P := by
  intro P
  unfold actualCut mainWeight
  by_cases hi : i.val < 80
  · rw [ite_eq_left hi,ite_eq_left hi]
  rw [ite_eq_right hi,ite_eq_right hi]
  have hθ : theta i/2 ≤ 1 := by
    have h1 := (bin_geometry i).hi_le
    rw [binHi] at h1
    unfold theta base
    rw [(bin_geometry i).upgrade_eq_zero (Nat.le_of_not_gt hi)]
    linarith
  have hZ := (rpow_le_rpow_of_exponent_le hX.le hθ).trans (rpow_one _).le
  apply sub_eq_zero.mp
  rw [trimmedWPlus_sub_WPlus chenG (sieveLevel i X) ((X:ℝ)+1) P (fun _ hp => (Cost.large_spec hp).1.pos) (by positivity)]
  refine sum_eq_zero fun p _ => sum_eq_zero fun q _ => sum_eq_zero ?_
  intro r hr
  have hrX := (Cost.large_spec (mem_filter.mp hr).1).2.2.trans_le hZ
  rw [ite_eq_right (fun h => (show ¬ (X : ℝ)+1 ≤ r by linarith) h.1)]

private theorem combined_price {i : Fin 160} {X U : ℕ} {u e η : ℝ}
    {seed : ArithmeticFunction ℝ} (hX : 1 < (X : ℝ)) (hu : u ≤ theta i/2)
    (he : 0 < e) (hD : 2 ≤ sieveLevel i X)
    (hrange : ∀ n, ¬ (Odd n ∧ n ≤ U) → seed n = 0)
    (hsupport : HasPrimeSupport (oddCoprimePrimesUpTo 2 (smallThreshold X u)) seed)
    (hseed : let V := ∏ p ∈ oddCoprimePrimesUpTo 2 (smallThreshold X u), (1 - 1 / ((p : ℝ) - 1))
             V ≤ oddTotientMass U seed ∧ oddTotientMass U seed ≤ V * exp e)
    (hw : mainWeight i (sieveLevel i X) ((X : ℝ)^stop i) (sieveLarge i X u) ≤
      (costRatio i + e) * sieveV chenG (sieveLarge i X u))
    (hv : exp e * (costRatio i + e) * sieveV chenG (siftPrimes 2 1 ((X : ℝ)^(theta i/2))) ≤
        (rate i + η) * twinConst / log X) :
    oddTotientMass (U * sieveLevel i X) (fullWeight i X u seed) ≤
      (rate i + η) * twinConst / log X := by
  let Q := oddCoprimePrimesUpTo 2 (smallThreshold X u)
  let P := sieveLarge i X u
  have hP (p : ℕ) (hp : p ∈ P) : p.Prime ∧ 2 < p :=
    ⟨(Cost.large_spec hp).1,(Cost.large_spec hp).2.1⟩
  obtain ⟨hdis,hq,hprod⟩ := splitPrimes hX hu
  dsimp only at hseed
  rw [hq] at hseed
  have hseed0 := (Cost.V_pos Q).le.trans hseed.1
  rw [fullWeight, rChen_complete_mass hP hdis hD hsupport hrange, actual_eq i hX u]
  refine le_trans ?_ hv
  rw [← hprod]
  have hn : 0 ≤ (costRatio i + e) * sieveV chenG P := by
    rw [costRatio_eq]
    have hc := (bin_geometry i).charge_nonneg
    exact mul_nonneg (by positivity) (Cost.V_pos _).le
  refine (mul_le_mul_of_nonneg_left hw hseed0).trans
    ((mul_le_mul_of_nonneg_right hseed.2 hn).trans ?_)
  dsimp only [Q,P]
  exact le_of_eq (by ring)

 
theorem rChen_normalization : Normalization := by
  intro i η hη u₁ hu₁
  obtain ⟨e, he, hv⟩ := choose_slack i hη
  obtain ⟨u₀, hu₀, hm⟩ := mainCost i e he
  obtain ⟨M, hM, hseed⟩ := exists_smallPrime_coprime_sieve_weights e he
  have hM' : 0 < (M : ℝ) := by exact_mod_cast hM
  have ht := (bin_geometry i).theta_pos
  have hslack : 0 < binSlack := by unfold binSlack; norm_num
  obtain ⟨u, hu, hcap⟩ := exists_between
    (show 0 < min (min u₁ u₀) (min (theta i/2) (binSlack/100/M)) by positivity)
  obtain ⟨⟨hu₁',hu₀'⟩,huθ,huM⟩ := (show (u < u₁ ∧ u < u₀) ∧
    u < theta i/2 ∧ u < binSlack/100/M from by simpa only [lt_min_iff] using hcap)
  have hMu : (M : ℝ) * u < binSlack/100 := by
    rw [mul_comm]
    exact (lt_div_iff₀ hM').mp huM
  refine ⟨M,u,hM,hu,hu₁',hMu,?_⟩
  filter_upwards [hv, hm u ⟨hu,hu₀'⟩,
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1:ℝ)),
    ((tendsto_rpow_atTop hu).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_gt_atTop (2:ℝ)),
    ((tendsto_rpow_atTop ht).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (2:ℝ))] with X hvX hw hX huX hD
  change 1 < (X : ℝ) at hX
  change 2 < (X : ℝ)^u at huX
  change 2 ≤ (X : ℝ)^theta i at hD
  have hD' : 2 ≤ sieveLevel i X := Nat.le_floor (by simpa using hD)
  have hzt := threshold_iff (u := u) (M := M) hX
  have hz : 2 ≤ smallThreshold X u := (hzt.1 _).mpr (by simpa using huX)
  obtain ⟨_, seed,hr,hb,hs,_,hp,_,hupper,hlower,_⟩ := hseed 2 _ _ hz hzt.2
  have hr' := fun n h => (hr n h).2
  have hs' : HasPrimeSupport (oddCoprimePrimesUpTo 2 (smallThreshold X u)) seed := by
    intro n hn p hnp
    exact by_contra fun h => hn (hs n p hnp h).2
  refine ⟨seed,hr',fun n => (hb n).2,hs',fun m h => (hp m h).2,?_⟩
  exact combined_price hX huθ.le he hD' hr' hs' ⟨hlower,hupper⟩ hw hvX

end
end TwinSwitch.Sieve

end PartSieveNormalization

section PartSieveFinal

open Finset Filter Real ChenCore Dyadic2k.RI
open scoped BigOperators

namespace TwinSwitch.Sieve

private theorem theta_lt (i : Fin 160) : theta i < 62/100 := by
  have h₀ : 0 ≤ (i.val : ℝ) := Nat.cast_nonneg _
  have h₁ : (i.val : ℝ) ≤ 159 := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  by_cases h : i.val < 80
  · simp only [theta, base, upgrade, ite_eq_left h, binLo]
    linarith
  · simp only [theta, base, upgrade, ite_eq_right h, binLo]
    linarith

private theorem small_mem {X : ℕ} {u : ℝ} (hX : 1 < (X : ℝ)) {p : ℕ}
    (hp : p ∈ oddCoprimePrimesUpTo 2 (smallThreshold X u)) :
    p.Prime ∧ (p : ℝ) < (X : ℝ)^u := by
  simp only [oddCoprimePrimesUpTo, oddPrimesUpTo, mem_filter, mem_range, Nat.lt_succ_iff] at hp
  refine ⟨hp.1.2.1, Nat.lt_ceil.mp ?_⟩
  have hc : 0 < ⌈(X : ℝ)^u⌉₊ := Nat.ceil_pos.mpr (rpow_pos_of_pos (by linarith) _)
  have h := hp.1.1
  unfold smallThreshold at h
  omega

private theorem large_mem {i : Fin 160} {X : ℕ} {u : ℝ} {p : ℕ}
    (hp : p ∈ sieveLarge i X u) :
    p.Prime ∧ 2 < p ∧ (X : ℝ)^u ≤ (p : ℝ) ∧ (p : ℝ) < (X : ℝ)^(theta i/2) := by
  simp only [sieveLarge, largePrimes, siftPrimes, mem_filter, mem_range, Nat.lt_ceil, mul_one] at hp
  exact ⟨hp.1.2.1, hp.1.2.2.1, hp.2, hp.1.1⟩

private theorem mul_prime_support {P Q : Finset ℕ} {f g : ArithmeticFunction ℝ}
    (hf : HasPrimeSupport P f) (hg : HasPrimeSupport Q g) :
    HasPrimeSupport (P ∪ Q) (f*g) := by
  intro n hn p hp
  obtain ⟨hp, hpn, h0⟩ := Nat.mem_primeFactors.mp hp
  rw [ArithmeticFunction.mul_apply] at hn
  obtain ⟨⟨a,b⟩, hab, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  have he : a*b = n := (Nat.mem_divisorsAntidiagonal.mp hab).1
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hz
  rw [← he] at hpn
  rcases hp.dvd_mul.mp hpn with hpa | hpb
  · exact mem_union_left _ (hf a ha (Nat.mem_primeFactors.mpr ⟨hp,hpa,fun h => ha (by simp [h])⟩))
  · exact mem_union_right _ (hg b hb (Nat.mem_primeFactors.mpr ⟨hp,hpb,fun h => hb (by simp [h])⟩))

private theorem sift_domain {I J P : Finset ℕ} {X : ℕ} {D : ℕ} {w : ArithmeticFunction ℝ}
    (hP : ∀ p ∈ P, (p : ℝ) < (X : ℝ)^(31/100:ℝ))
    (hI : ∀ r ∈ I, r.Prime ∧ (X : ℝ)^(31/100:ℝ) < r)
    (hJ : ∀ q ∈ J, q.Prime ∧ (X : ℝ)^(31/100:ℝ) < q)
    (hw : HasPrimeSupport P w) :
    ∀ r ∈ I, ∀ q ∈ J, 2 < r*q ∧
      (∀ p ∈ P, p < r*q - 2) ∧ ∀ d ∈ oddModuli D, w d ≠ 0 → Nat.Coprime (r*q) d := by
  intro r hr q hq
  obtain ⟨hr₀, hr₁⟩ := hI r hr
  obtain ⟨hq₀, hq₁⟩ := hJ q hq
  have hr₂ := hr₀.two_le
  have hq₂ := hq₀.two_le
  have hmul := Nat.mul_le_mul_left r hq₂
  constructor
  · omega
  constructor
  · intro p hp
    have hp' : p < r := by exact_mod_cast (hP p hp).trans hr₁
    omega
  · intro d _ hd
    apply Nat.coprime_of_dvd
    intro p hp hpd hdd
    have hp' := hP p (hw d hd (Nat.mem_primeFactors.mpr ⟨hp,hdd,fun h => hd (by simp [h])⟩))
    rcases hp.dvd_mul.mp hpd with h | h
    · rw [(Nat.prime_dvd_prime_iff_eq hp hr₀).mp h] at hp'
      exact (not_lt_of_ge hr₁.le) hp'
    · rw [(Nat.prime_dvd_prime_iff_eq hp hq₀).mp h] at hp'
      exact (not_lt_of_ge hq₁.le) hp'

private theorem eventually_rectangle_large : ∀ᶠ X : ℕ in atTop, ∀ (t : ℝ) (N U : ℕ),
    9/20 ≤ t → t ≤ 49/100 → (X : ℝ)^t/2 ≤ N → (N : ℝ) ≤ 2*(X : ℝ)^t →
    X ≤ 3*(N*U) → (X : ℝ)^(31/100:ℝ) < N ∧ (X : ℝ)^(31/100:ℝ) < U := by
  have hr (a : ℝ) (ha : 0 < a) : Tendsto (fun X : ℕ => (X : ℝ)^a) atTop atTop :=
    (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (1:ℕ),
    (hr (14/100) (by norm_num)).eventually_gt_atTop (2:ℝ),
    (hr (20/100) (by norm_num)).eventually_gt_atTop (6:ℝ)] with X hX h₂ h₆
  intro t N U htlo hthi hNlo hNhi hNU
  have hX₀ : 1 < (X:ℝ) := by exact_mod_cast hX
  have hXpos : 0 < (X:ℝ) := by linarith
  have hp : 0 < (X:ℝ)^(31/100:ℝ) := rpow_pos_of_pos hXpos _
  have hN : (X:ℝ)^(9/20:ℝ)/2 ≤ (N:ℝ) :=
    (div_le_div_of_nonneg_right (rpow_le_rpow_of_exponent_le hX₀.le htlo) (by norm_num)).trans hNlo
  have hN' : (N:ℝ) ≤ 2*(X:ℝ)^(49/100:ℝ) :=
    hNhi.trans (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hX₀.le hthi) (by norm_num))
  have hl : (X:ℝ)^(9/20:ℝ) = (X:ℝ)^(14/100:ℝ) * (X:ℝ)^(31/100:ℝ) := by
    rw [← rpow_add hXpos]; norm_num
  have hu : (X:ℝ)^(51/100:ℝ) = (X:ℝ)^(20/100:ℝ) * (X:ℝ)^(31/100:ℝ) := by
    rw [← rpow_add hXpos]; norm_num
  have hU : (X:ℝ)^(51/100:ℝ) ≤ 6*(U:ℝ) := by
    have hNU' : (X:ℝ) ≤ 3*((N:ℝ)*(U:ℝ)) := by exact_mod_cast hNU
    have he : (X:ℝ)^(51/100:ℝ)*(X:ℝ)^(49/100:ℝ) = X := by
      rw [← rpow_add hXpos, show (51/100:ℝ)+49/100=1 by norm_num, rpow_one]
    apply le_of_mul_le_mul_right _ (rpow_pos_of_pos hXpos (49/100))
    rw [he]
    nlinarith only [hNU', mul_le_mul_of_nonneg_right hN' (Nat.cast_nonneg U)]
  exact ⟨by rw [hl] at hN; nlinarith only [hN, mul_lt_mul_of_pos_right h₂ hp],
    by rw [hu] at hU; nlinarith only [hU, mul_lt_mul_of_pos_right h₆ hp]⟩

private theorem seed_bound {M : ℕ} {u : ℝ} (hu : 0 < u)
    (hMu : (M : ℝ)*u < binSlack/100) (R : ℕ) :
    ∀ᶠ X : ℕ in atTop, 1 ≤ seedLevel X M u ∧
      ((seedLevel X M u * 2^R : ℕ) : ℝ) ≤ (X:ℝ)^(binSlack/100) := by
  have hgap : 0 < binSlack/100 - (M:ℝ)*u := sub_pos.mpr hMu
  have ht : Tendsto (fun X : ℕ => (X:ℝ)^(binSlack/100-(M:ℝ)*u)) atTop atTop :=
    (tendsto_rpow_atTop hgap).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (1:ℕ), ht.eventually_ge_atTop ((2:ℝ)^R)] with X hX hX'
  have hX₁ : 1 ≤ (X:ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hX₀ : 0 < (X:ℝ) := by linarith
  refine ⟨Nat.le_floor (one_le_rpow hX₁ (mul_nonneg (Nat.cast_nonneg M) hu.le)), ?_⟩
  push_cast
  calc
    _ ≤ (X:ℝ)^((M:ℝ)*u) * (2:ℝ)^R :=
      mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity)
    _ ≤ (X:ℝ)^((M:ℝ)*u) * (X:ℝ)^(binSlack/100-(M:ℝ)*u) :=
      mul_le_mul_of_nonneg_left hX' (by positivity)
    _ = _ := by rw [← rpow_add hX₀, add_sub_cancel]

private theorem level_bound (i : Fin 160) :
    ∀ᶠ X : ℕ in atTop, 2 ≤ sieveLevel i X := by
  have ht : Tendsto (fun X : ℕ => (X:ℝ)^theta i) atTop atTop :=
    (tendsto_rpow_atTop (bin_geometry i).theta_pos).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop (2:ℝ)] with X hx
  exact Nat.le_floor hx

 
theorem rChen_rectUpper_of_distribution (h : rChen_RectangleDistribution) : RectUpper := by
  intro i η hη
  have hθ := (bin_geometry i).theta_pos
  obtain ⟨M,u,_,hu,hu',hMu,hmass⟩ :=
    rChen_normalization i η hη (theta i/4) (by positivity)
  let R := ⌈1/u⌉₊
  obtain ⟨C,hC,hdis⟩ := h u hu ((R+1)^2+5) (2*(R+1))
  filter_upwards [hmass, hdis, seed_bound hu hMu R, level_bound i,
    rChen_cost_absorbed R C hC.le, eventually_rectangle_large, eventually_gt_atTop (1:ℕ)] with
    X hm hdist hseedS hgran hcost hlarge hX
  intro t N U V I htlo hthi hNlo hNhi hNU hNU' hUV hUV' hI
  obtain ⟨seed,hS,hS₁,hS₂,hS₃,hS₄⟩ := hm
  let P := sieveLarge i X u
  let Q := oddCoprimePrimesUpTo 2 (smallThreshold X u)
  let D := sieveLevel i X
  let W := seedLevel X M u
  let cut := actualCut i X
  let E := TwinSwitch.RChenDisp.discPrimeRect I (ordinary U V)
  have hX₁ : 1 < (X:ℝ) := by exact_mod_cast hX
  have hX₀ : 0 < (X:ℝ) := by linarith
  have ht₀ := (bin_geometry i).lo_ge.trans htlo
  have ht₁ := hthi.trans (bin_geometry i).hi_le
  obtain ⟨hNG,hUG⟩ := hlarge t N U ht₀ ht₁ hNlo hNhi hNU
  have hDa : (D:ℝ) ≤ (X:ℝ)^theta i := Nat.floor_le (by positivity)
  have hDX : D ≤ X := by
    exact_mod_cast hDa.trans ((rpow_le_rpow_of_exponent_le hX₁.le (by linarith [theta_lt i] : theta i ≤ 1)).trans_eq (rpow_one _))
  have hcut : 0 < cut := by unfold cut actualCut; split <;> positivity
  have hcut' (hi : i.val < 80) : cut ≤ (X:ℝ)^stop i := by simp [cut, actualCut, hi]
  have hp' (p : ℕ) (hp : p ∈ P) := large_mem hp
  have hp (p : ℕ) (h : p ∈ P) : p.Prime ∧ 2 < p := ⟨(hp' p h).1,(hp' p h).2.1⟩
  have hQ (p : ℕ) (h : p ∈ Q) := small_mem hX₁ h
  have hPQ : Disjoint Q P := Finset.disjoint_left.mpr fun p hq hp =>
    (not_le.mpr (hQ p hq).2) (hp' p hp).2.2.1
  have hquant (p : ℕ) (hp₀ : p ∈ Q ∪ P) : p.Prime ∧ (p:ℝ) < (X:ℝ)^(31/100:ℝ) := by
    have ht' : theta i/2 ≤ (31/100:ℝ) := by linarith [theta_lt i]
    rcases mem_union.mp hp₀ with hq | hp₁
    · exact ⟨(hQ p hq).1, (hQ p hq).2.trans_le (rpow_le_rpow_of_exponent_le hX₁.le (by linarith))⟩
    · exact ⟨(hp p hp₁).1, (hp' p hp₁).2.2.2.trans_le (rpow_le_rpow_of_exponent_le hX₁.le ht')⟩
  have hweight : HasPrimeSupport (Q ∪ P) (fullWeight i X u seed) :=
    mul_prime_support hS₂ (rChen_pruned_hasPrimeSupport P D cut (fun p h => (hp p h).1))
  have hsupp (d : ℕ) (hd : d ∉ oddModuli (W*D)) : fullWeight i X u seed d = 0 := by
    have hd' : ¬ (Odd d ∧ d ≤ W*D) := by
      intro ⟨ho,hl⟩
      have h0 : 1 ≤ d := by
        by_contra! h
        have he : d = 0 := by omega
        simp [he] at ho
      exact hd (mem_filter.mpr ⟨mem_Icc.mpr ⟨h0,hl⟩,ho⟩)
    exact (presievedRosser_support seed seed (prunedArithmetic P D cut) (prunedArithmetic P D cut)
      le_rfl hS hS (rChen_pruned_range P D cut hp) (rChen_pruned_range P D cut hp) d hd').2
  have hcount := rChen_count_from_weight (I := I) (J := ordinary U V)
    (fun p hp => (hquant p hp).1)
    (sift_domain (fun p hp => (hquant p hp).2)
      (fun r hr => ⟨(hI r hr).1, hNG.trans (by exact_mod_cast (hI r hr).2.1)⟩)
      (fun q hq => ⟨(mem_filter.mp hq).2, hUG.trans (by exact_mod_cast (mem_Ioc.mp (mem_filter.mp hq).1).1)⟩)
      hweight) hsupp
    (fun m hm => rChen_complete_pointwise (fun p hp₀ => (hp p hp₀).1) hPQ hgran hcut hS₂ hS₃ hm)
  have herr : 0 ≤ C*X/(log X)^((R+1)^2+5) := by positivity
  have hPₓ (p : ℕ) (h : p ∈ P) : p.Prime ∧ p ≤ X ∧ (X:ℝ)^u ≤ (p:ℝ) := by
    have hpx := hp' p h
    refine ⟨hpx.1, ?_, hpx.2.2.1⟩
    exact_mod_cast hpx.2.2.2.le.trans
      ((rpow_le_rpow_of_exponent_le hX₁.le (by linarith [theta_lt i] : theta i/2 ≤ 1)).trans_eq (rpow_one _))
  have hb := rChen_bound_pruned_remainder (J := 0) hX hgran hDX hu (le_rfl : ⌈1/u⌉₊ ≤ R)
    hDa htlo hthi hPₓ hcut hcut' hseedS.2 hseedS.1 seed
    (fun n hn => hS n (fun h => (not_le_of_gt hn) h.2)) (fun n => by simpa using hS₁ n)
    E _ herr (fun q r s hshape => by
      simpa only [Nat.zero_add, E, R] using
        hdist t q r s N U V I ht₀ ht₁ hshape hNlo hNhi hNU hNU' hUV hUV' hI)
  apply hcount.trans
  exact add_le_add (mul_le_mul_of_nonneg_left hS₄ (Nat.cast_nonneg _))
    ((le_abs_self _).trans (hb.trans hcost))

end TwinSwitch.Sieve

end PartSieveFinal

end ReboundSieveFinal

section ReboundDispDyadicInput

-- Adapted from Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispDyadicInput
open Finset Filter

namespace TwinSwitch.RChenDisp

def blockCutoffPower (A B : ℕ) : ℕ :=
  (2*A + (2^(2*B)+1)) + 2*(2^(B+1)+1)+8

noncomputable def blockCutoff (X A B : ℕ) : ℕ :=
  ⌊(Real.log (X : ℝ))^(blockCutoffPower A B)⌋₊

 
def DyadicHighDistribution : Prop :=
  ∀ u₀ : ℝ, 0 < u₀ → ∀ A B : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
    ∀ (t q r s : ℝ) (N U V Q R S : ℕ) (I : Finset ℕ),
      9/20 ≤ t → t ≤ 49/100 → Sieve.AnalyticShape (Sieve.binSlack/2) t q r s →
      (X : ℝ)^t/2 ≤ N → (N : ℝ) ≤ 2*(X : ℝ)^t →
      X ≤ 3*(N*U) → N*U ≤ 2*X → U ≤ V → 2*(V-U) ≤ U →
      (∀ p ∈ I, p.Prime ∧ N < p ∧ p ≤ 2*N) →
      1 ≤ Q → (Q : ℝ) ≤ 2*(X : ℝ)^q →
      1 ≤ R → (R : ℝ) ≤ 2*(X : ℝ)^r →
      1 ≤ S → (S : ℝ) ≤ 2*(X : ℝ)^s →
      ∀ (α : ℕ → ℂ) (β : ℕ → ℕ → ℂ),
        (∀ n, ‖α n‖ ≤ (n.divisors.card : ℝ)^B) →
        (∀ n, ¬ Odd n → α n = 0) →
        (∀ v w, ‖β v w‖ ≤ ((v*w).divisors.card : ℝ)^B) →
        (∀ v w, ¬ Odd (v*w) → β v w = 0) →
        (∀ v w, β v w ≠ 0 → ∀ p : ℕ, p.Prime → p ∣ v*w → (X : ℝ)^u₀ ≤ (p : ℝ)) →
        ‖∑ u ∈ Icc Q (2*Q), ∑ v ∈ Icc R (2*R), ∑ w ∈ Icc S (2*S),
            α u * β v w * highRect I (Sieve.ordinary U V) (u*v*w) (blockCutoff X A B)‖ ≤
          C * X / (Real.log X)^A

end TwinSwitch.RChenDisp

end ReboundDispDyadicInput
