import Mathlib
import Conjectures.Goldbach.KcDeviationNearPointComparisonShift.Support.P12Part04

/-!
# Erdős problem 12: all three questions

Call an infinite set A of positive integers good if no a in A divides b + c for distinct
b, c in A that are both larger than a. Then: (i) some good set has at least a constant times
sqrt N elements up to N; (ii) no fixed power saving N ^ (1 - c) holds for all good sets;
(iii) the reciprocals of every good set have a finite sum.

This file is a port to the pinned Mathlib of the single-file development
https://github.com/JENW1N/erdos12-proof (commit 91e9d493ed79404a5e329a614fd29888d79dbfce).
As recorded there: parts (i) and (ii) are prior results of AlphaProof Nexus / Google DeepMind
(Tsoukalas, Kovsharov, Shirobokov et al., arXiv:2605.22763), adapted from
google-deepmind/alphaproof-nexus-results, Copyright 2025 Google LLC, Apache License 2.0;
part (iii) and its formal proof are by Will Howe, Grant Huffman, Jensen Kohlmeyer and Liam
Kruer, whose copyright in that argument is unchanged; the Euler-Maclaurin and Mertens
material originates in AlexKontorovich/PrimeNumberTheoremAnd via lixiang90/chen_theorem
(Apache-2.0), and the large sieve in subfish-zhou/goldbach-lean (Apache-2.0).
Changes made here: comments removed, about ten proof steps repaired for interface changes
in the pinned Mathlib, one identifier renamed, and the final bridge to the frozen statement.
-/

open scoped Classical

/- Own compatibility transplant from P12 source SHA256 a7b63611e7b3c6a9f580770c6551546b450dedb81cbce7905763c12032e9e389.
Layout targeted; original complete scopes retained in source order.
Additional change details are in the accompanying manifest. -/


section

namespace Erdos12Proof

noncomputable def translatedSieveCardinalityConstant : ℝ := 10 * intervalMajorantConstant

theorem translatedSieveCardinalityConstant_pos : 0 < translatedSieveCardinalityConstant :=
  mul_pos (by norm_num) intervalMajorantConstant_pos

theorem translated_sifted_cardinality {ι : Type*} [Fintype ι] (m : ι → ℕ)
    (hm : ∀ i, 25 ≤ m i) (hcop : ∀ i j, i ≠ j → (m i).Coprime (m j))
    (T : Finset ℤ) (N z L : ℝ) (hz : 1 < z) (hN : z ^ 4 ≤ N)
    (hinterval : ∀ n ∈ T, L ≤ (n : ℝ) ∧ (n : ℝ) ≤ L + N)
    (hsifted : ∀ n ∈ T, ∀ i, (n : ZMod (m i)) ≠ 0) :
    (T.card : ℝ) ≤ translatedSieveCardinalityConstant * (N + 1) / sieveMass m z := by
  classical
  let : ∀ i, NeZero (m i) := fun i => ⟨by have h := hm i; omega⟩
  have hmq : ∀ i, (1 : ℝ) ^ 2 ≤ m i := by
    intro i
    norm_num
    exact_mod_cast (show 1 ≤ m i by have h := hm i; omega)
  have h := translated_sifted_dual_bound m (Finset.univ : Finset Unit)
    (fun _ => (1 : ℂ)) (fun _ => (0 : ℝ)) T hm hcop 1 (by norm_num) hmq
    N 1 z L (by norm_num) hz hN hinterval hsifted
    (fun i _ j _ hij => False.elim (hij (Subsingleton.elim i j)))
  simp [trigPolynomial, unitExp] at h
  norm_num at h
  calc
    (T.card : ℝ) ≤ (5 * intervalMajorantConstant * (N + 1) / sieveMass m z) * 2 := h
    _ = _ := by unfold translatedSieveCardinalityConstant; ring

theorem translated_sifted_cardinality_linear {ι : Type*} [Fintype ι] (m : ι → ℕ)
    (hm : ∀ i, 25 ≤ m i) (hcop : ∀ i j, i ≠ j → (m i).Coprime (m j))
    (T : Finset ℤ) (N z L : ℝ) (hz : 1 < z) (hN : z ^ 4 ≤ N)
    (hinterval : ∀ n ∈ T, L ≤ (n : ℝ) ∧ (n : ℝ) ≤ L + N)
    (hsifted : ∀ n ∈ T, ∀ i, (n : ZMod (m i)) ≠ 0) :
    (T.card : ℝ) ≤ 2 * translatedSieveCardinalityConstant * N / sieveMass m z := by
  have hG : 0 < sieveMass m z := sieveMass_pos (fun i => by have h := hm i; omega) hz
  have hN1 : 1 ≤ N := (one_lt_pow₀ hz (by norm_num : (4 : ℕ) ≠ 0)).le.trans hN
  have h := translated_sifted_cardinality m hm hcop T N z L hz hN hinterval hsifted
  apply h.trans
  apply (div_le_div_iff_of_pos_right hG).mpr
  nlinarith [translatedSieveCardinalityConstant_pos]

end Erdos12Proof
end

section

namespace Erdos12Proof

theorem exists_integer_residue_vector {ι : Type*} [Fintype ι] (m : ι → ℕ)
    (hm : ∀ i, 0 < m i) (hcop : ∀ i j, i ≠ j → (m i).Coprime (m j))
    (r : ∀ i, ZMod (m i)) : ∃ R : ℤ, ∀ i, (R : ZMod (m i)) = r i := by
  classical
  let : ∀ i, NeZero (m i) := fun i => ⟨(hm i).ne'⟩
  have hpair : Set.Pairwise (↑(Finset.univ : Finset ι)) (fun i j => (m i).Coprime (m j)) := by
    intro i _ j _ hij
    exact hcop i j hij
  let n := Nat.chineseRemainderOfFinset (fun i => (r i).val) m Finset.univ
    (fun i _ => (hm i).ne') hpair
  refine ⟨(n.val : ℤ), ?_⟩
  intro i
  have hi : n.val % m i = (r i).val % m i := n.property i (Finset.mem_univ i)
  rw [Nat.mod_eq_of_lt (ZMod.val_lt (r i))] at hi
  apply ZMod.val_injective (m i)
  simpa only [Int.cast_natCast, ZMod.val_natCast] using hi

theorem residue_avoiding_cardinality {ι : Type*} [Fintype ι] (m : ι → ℕ)
    (hm : ∀ i, 25 ≤ m i) (hcop : ∀ i j, i ≠ j → (m i).Coprime (m j))
    (r : ∀ i, ZMod (m i)) (T : Finset ℤ) (N z L : ℝ) (hz : 1 < z) (hN : z ^ 4 ≤ N)
    (hinterval : ∀ n ∈ T, L ≤ (n : ℝ) ∧ (n : ℝ) ≤ L + N)
    (havoid : ∀ n ∈ T, ∀ i, (n : ZMod (m i)) ≠ r i) :
    (T.card : ℝ) ≤ 2 * translatedSieveCardinalityConstant * N / sieveMass m z := by
  classical
  obtain ⟨R, hR⟩ := exists_integer_residue_vector m (fun i => by have h := hm i; omega) hcop r
  let e : ℤ ↪ ℤ := ⟨fun n => n - R, by
    intro a b hab
    change a - R = b - R at hab
    omega⟩
  let S := T.map e
  have hSinterval : ∀ n ∈ S, L - R ≤ (n : ℝ) ∧ (n : ℝ) ≤ (L - R) + N := by
    intro n hn
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hn
    have h := hinterval k hk
    change L - R ≤ ((k - R : ℤ) : ℝ) ∧ ((k - R : ℤ) : ℝ) ≤ L - R + N
    push_cast
    constructor <;> linarith
  have hSsifted : ∀ n ∈ S, ∀ i, (n : ZMod (m i)) ≠ 0 := by
    intro n hn i hzero
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hn
    apply havoid k hk i
    have hsub : (k : ZMod (m i)) - r i = 0 := by
      change ((k - R : ℤ) : ZMod (m i)) = 0 at hzero
      simpa only [Int.cast_sub, hR i] using hzero
    exact sub_eq_zero.mp hsub
  have hcount := translated_sifted_cardinality_linear m hm hcop S N z (L - R) hz hN hSinterval hSsifted
  simpa only [S, Finset.card_map] using hcount

end Erdos12Proof
end

section

namespace Erdos12Proof

theorem affine_sifted_cardinality {ι : Type*} [Fintype ι] (m : ι → ℕ)
    (hprime : ∀ i, (m i).Prime) (hm : ∀ i, 25 ≤ m i)
    (hcop : ∀ i j, i ≠ j → (m i).Coprime (m j))
    (a d : ℤ) (hd : ∀ i, ¬(m i : ℤ) ∣ d)
    (T : Finset ℤ) (N z L : ℝ) (hz : 1 < z) (hN : z ^ 4 ≤ N)
    (hinterval : ∀ n ∈ T, L ≤ (n : ℝ) ∧ (n : ℝ) ≤ L + N)
    (hvalues : ∀ n ∈ T, ∀ i, ((a + d * n : ℤ) : ZMod (m i)) ≠ 0) :
    (T.card : ℝ) ≤ 2 * translatedSieveCardinalityConstant * N / sieveMass m z := by
  classical
  let : ∀ i, Fact (m i).Prime := fun i => ⟨hprime i⟩
  let r : ∀ i, ZMod (m i) := fun i => -(a : ZMod (m i)) / (d : ZMod (m i))
  have hd0 (i : ι) : (d : ZMod (m i)) ≠ 0 := by
    intro hzero
    exact hd i ((ZMod.intCast_zmod_eq_zero_iff_dvd d (m i)).mp hzero)
  apply residue_avoiding_cardinality m hm hcop r T N z L hz hN hinterval
  intro n hn i hni
  apply hvalues n hn i
  push_cast
  rw [hni]
  dsimp only [r]
  field_simp [hd0 i]
  ring

end Erdos12Proof
end

section

namespace Erdos12Proof

def progressionQuotients (P : Finset ℕ) (d : ℕ) : Finset ℤ :=
  P.image (fun p : ℕ => ((p / d : ℕ) : ℤ))

theorem progressionQuotients_card (P : Finset ℕ) (a d : ℕ)
    (hresidue : ∀ p ∈ P, p % d = a) : (progressionQuotients P d).card = P.card := by
  unfold progressionQuotients
  apply Finset.card_image_iff.mpr
  intro p hp q hq hpq
  change ((p / d : ℕ) : ℤ) = ((q / d : ℕ) : ℤ) at hpq
  have hquot : p / d = q / d := by exact_mod_cast hpq
  have hpId : a + d * (p / d) = p := by simpa only [hresidue p hp] using Nat.mod_add_div p d
  have hqId : a + d * (q / d) = q := by simpa only [hresidue q hq] using Nat.mod_add_div q d
  rw [hquot] at hpId
  exact hpId.symm.trans hqId

theorem progressionQuotients_interval (P : Finset ℕ) (a d : ℕ) (hd : 0 < d) (x : ℝ)
    (hresidue : ∀ p ∈ P, p % d = a) (hinterval : ∀ p ∈ P, x ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * x) :
    ∀ n ∈ progressionQuotients P d,
      (x - a) / d ≤ (n : ℝ) ∧ (n : ℝ) ≤ (x - a) / d + x / d := by
  intro n hn
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hn
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hpId : a + d * (p / d) = p := by simpa only [hresidue p hp] using Nat.mod_add_div p d
  have hpReal : (a : ℝ) + (d : ℝ) * (p / d : ℕ) = p := by exact_mod_cast hpId
  have hpBounds := hinterval p hp
  simp only [Int.cast_natCast]
  constructor
  · apply (div_le_iff₀ hdR).mpr
    nlinarith
  · rw [show (x - (a : ℝ)) / d + x / d = (2 * x - a) / d by ring]
    apply (le_div_iff₀ hdR).mpr
    nlinarith

theorem progression_sifted_cardinality {ι : Type*} [Fintype ι] (m : ι → ℕ)
    (hprime : ∀ i, (m i).Prime) (hm : ∀ i, 25 ≤ m i)
    (hcop : ∀ i j, i ≠ j → (m i).Coprime (m j))
    (P : Finset ℕ) (a d : ℕ) (hd : 0 < d) (hndiv : ∀ i, ¬m i ∣ d)
    (hresidue : ∀ p ∈ P, p % d = a) (x z : ℝ)
    (hinterval : ∀ p ∈ P, x ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * x)
    (havoid : ∀ p ∈ P, ∀ i, (p : ZMod (m i)) ≠ 0) (hz : 1 < z) (hN : z ^ 4 ≤ x / d) :
    (P.card : ℝ) ≤ 2 * translatedSieveCardinalityConstant * (x / d) / sieveMass m z := by
  have hvalues : ∀ n ∈ progressionQuotients P d, ∀ i,
      (((a : ℤ) + (d : ℤ) * n : ℤ) : ZMod (m i)) ≠ 0 := by
    intro n hn i
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hn
    have hpId : a + d * (p / d) = p := by simpa only [hresidue p hp] using Nat.mod_add_div p d
    have hpInt : (a : ℤ) + (d : ℤ) * ((p / d : ℕ) : ℤ) = p := by exact_mod_cast hpId
    simpa only [hpInt, Int.cast_natCast] using havoid p hp i
  have h := affine_sifted_cardinality m hprime hm hcop a d
    (fun i hdiv => hndiv i (Int.natCast_dvd_natCast.mp hdiv))
    (progressionQuotients P d) (x / d) z ((x - a) / d) hz hN
    (progressionQuotients_interval P a d hd x hresidue hinterval) hvalues
  simpa only [progressionQuotients_card P a d hresidue] using h

theorem prime_progression_sieve_count {ι : Type*} [Fintype ι] (m : ι → ℕ)
    (hprime : ∀ i, (m i).Prime) (hm : ∀ i, 25 ≤ m i)
    (hcop : ∀ i j, i ≠ j → (m i).Coprime (m j))
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (a d : ℕ) (hd : 0 < d) (hndiv : ∀ i, ¬m i ∣ d)
    (hresidue : ∀ p ∈ P, p % d = a) (x z : ℝ)
    (hinterval : ∀ p ∈ P, x ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * x)
    (hsmall : ∀ i, (m i : ℝ) < x) (hz : 1 < z) (hN : z ^ 4 ≤ x / d) :
    (P.card : ℝ) ≤ 2 * translatedSieveCardinalityConstant * (x / d) / sieveMass m z := by
  apply progression_sifted_cardinality m hprime hm hcop P a d hd hndiv hresidue x z hinterval _ hz hN
  intro p hp i hzero
  have hdiv := (ZMod.natCast_eq_zero_iff p (m i)).mp hzero
  have heq := (Nat.prime_dvd_prime_iff_eq (hprime i) (hP p hp)).mp hdiv
  have hlt := hsmall i
  rw [heq] at hlt
  linarith [(hinterval p hp).1]

end Erdos12Proof
end

section

namespace Erdos12Proof

theorem integer_interval_cardinality_bound (T : Finset ℤ) (L N : ℝ) (hN : 0 ≤ N)
    (hinterval : ∀ n ∈ T, L ≤ (n : ℝ) ∧ (n : ℝ) ≤ L + N) :
    (T.card : ℝ) ≤ N + 1 := by
  classical
  by_cases hT : T.Nonempty
  · let a := T.min' hT
    let b := T.max' hT
    have hab : a ≤ b := Finset.min'_le_max' T hT
    have hsub : T ⊆ Finset.Icc a b := by
      intro n hn
      exact Finset.mem_Icc.mpr ⟨Finset.min'_le T n hn, Finset.le_max' T n hn⟩
    have hcardZ : (T.card : ℤ) ≤ (Finset.Icc a b).card := by
      exact_mod_cast Finset.card_le_card hsub
    rw [Int.card_Icc_of_le a b (by omega : a ≤ b + 1)] at hcardZ
    have hcardR : (T.card : ℝ) ≤ (b : ℝ) + 1 - a := by exact_mod_cast hcardZ
    have hlo := (hinterval a (T.min'_mem hT)).1
    have hhi := (hinterval b (T.max'_mem hT)).2
    linarith
  · have hempty : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hT
    simp only [hempty, Finset.card_empty, Nat.cast_zero]
    linarith

theorem progression_cardinality_bound (P : Finset ℕ) (a d : ℕ) (hd : 0 < d)
    (hresidue : ∀ p ∈ P, p % d = a) (x : ℝ) (hx : 0 ≤ x)
    (hinterval : ∀ p ∈ P, x ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * x) :
    (P.card : ℝ) ≤ x / d + 1 := by
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have h := integer_interval_cardinality_bound (progressionQuotients P d) ((x - a) / d) (x / d)
    (div_nonneg hx hdR.le) (progressionQuotients_interval P a d hd x hresidue hinterval)
  simpa only [progressionQuotients_card P a d hresidue] using h

theorem progression_cardinality_linear (P : Finset ℕ) (a d : ℕ) (hd : 0 < d)
    (hresidue : ∀ p ∈ P, p % d = a) (x : ℝ) (hx : 0 ≤ x) (hN : 1 ≤ x / d)
    (hinterval : ∀ p ∈ P, x ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * x) :
    (P.card : ℝ) ≤ 2 * (x / d) := by
  have h := progression_cardinality_bound P a d hd hresidue x hx hinterval
  linarith

end Erdos12Proof
end

section

namespace Erdos12Proof

def primeModulus (R : Finset ℕ) : ℕ := ∏ p ∈ R, p

theorem primeModulus_pos (R : Finset ℕ) (hR : ∀ p ∈ R, p.Prime) : 0 < primeModulus R := by
  exact Finset.prod_pos (fun p hp => (hR p hp).pos)

noncomputable def progressionPrimeCountConstant : ℝ :=
  16 * translatedSieveCardinalityConstant * smallPrimeSieveCost / fullSieveDensityConstant

theorem progressionPrimeCountConstant_pos : 0 < progressionPrimeCountConstant := by
  have h1 := translatedSieveCardinalityConstant_pos
  have h2 := smallPrimeSieveCost_pos
  have h3 := fullSieveDensityConstant_pos
  unfold progressionPrimeCountConstant
  positivity

theorem prime_progression_large_parameter_count (R : Finset ℕ) (hR : ∀ p ∈ R, p.Prime)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (a : ℕ) (x : ℝ) (hx : 0 < x)
    (hresidue : ∀ p ∈ P, p % primeModulus R = a)
    (hinterval : ∀ p ∈ P, x ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * x)
    (hlarge : roughSieveThreshold ≤ (x / primeModulus R) / 2) :
    (P.card : ℝ) ≤ progressionPrimeCountConstant * (x / primeModulus R) *
      primeSieveEulerCost R / Real.log ((x / primeModulus R) / 2) := by
  let N : ℝ := x / primeModulus R
  let D : ℝ := N / 2
  let z : ℝ := restrictionSieveLevel D N
  have hd : 0 < primeModulus R := primeModulus_pos R hR
  have hdR : 0 < (primeModulus R : ℝ) := by exact_mod_cast hd
  have hN : 0 < N := div_pos hx hdR
  have hDN : D ≤ N := by dsimp [D]; linarith
  have hD : roughSieveThreshold ≤ D := hlarge
  have hD0 : 0 < D := lt_of_lt_of_le roughSieveThreshold_pos hD
  have hDx : D < x := by
    have hNx : N ≤ x := div_le_self hx.le (by exact_mod_cast (show 1 ≤ primeModulus R by omega))
    dsimp [D]
    linarith
  have hlogs := roughSieveThreshold_log hD
  have hlog : 0 < Real.log D := by linarith [hlogs.1]
  obtain ⟨hz, _, hzN, _⟩ := restrictionSieveLevel_properties D N hD0 hDN hlogs.1
  let m : progressionSievePrimes D R → ℕ := fun p => p.val
  have hprime : ∀ i, (m i).Prime := fun p => (progressionSievePrimes_properties hD0.le R p.property).1
  have hm : ∀ i, 25 ≤ m i := fun p => (progressionSievePrimes_properties hD0.le R p.property).2.1
  have hcop : ∀ i j, i ≠ j → (m i).Coprime (m j) := by
    intro p q hpq
    exact (Nat.coprime_primes (hprime p) (hprime q)).mpr (fun h => hpq (Subtype.ext h))
  have hndiv : ∀ i, ¬m i ∣ primeModulus R := by
    intro p
    exact progressionSievePrimes_not_dvd hD0.le R hR p.property
  have hsmall : ∀ i, (m i : ℝ) < x := fun p =>
    (progressionSievePrimes_properties hD0.le R p.property).2.2.1.trans_lt hDx
  have hraw := prime_progression_sieve_count m hprime hm hcop P hP a (primeModulus R) hd hndiv
    hresidue x z hinterval hsmall hz hzN
  have hmass : ((fullSieveDensityConstant / 8) * Real.log D) /
      (smallPrimeSieveCost * primeSieveEulerCost R) ≤ sieveMass m z := by
    change _ ≤ sieveMass (fun p : progressionSievePrimes D R => (p : ℕ)) z
    rw [finitePrimeSieveMass_eq]
    exact progression_sieve_mass_lower D N hD hDN R hR
  have hden : 0 < ((fullSieveDensityConstant / 8) * Real.log D) /
      (smallPrimeSieveCost * primeSieveEulerCost R) := by
    exact div_pos (mul_pos (div_pos fullSieveDensityConstant_pos (by norm_num)) hlog)
      (mul_pos smallPrimeSieveCost_pos (primeSieveEulerCost_pos R hR))
  calc
    _ ≤ 2 * translatedSieveCardinalityConstant * N / sieveMass m z := hraw
    _ ≤ 2 * translatedSieveCardinalityConstant * N /
        (((fullSieveDensityConstant / 8) * Real.log D) /
          (smallPrimeSieveCost * primeSieveEulerCost R)) :=
      div_le_div_of_nonneg_left
        (mul_nonneg (mul_nonneg (by norm_num) translatedSieveCardinalityConstant_pos.le) hN.le) hden hmass
    _ = _ := by unfold progressionPrimeCountConstant; dsimp [D, N]; field_simp; ring

end Erdos12Proof
end

section

namespace AnalyticNumberTheory.LargeSieve

open scoped BigOperators

noncomputable section

theorem complexCauchySchwarz {ι : Type*} (s : Finset ι) (x y : ι → ℂ) :
    ‖∑ i ∈ s, x i * star (y i)‖ ≤
      Real.sqrt (∑ i ∈ s, ‖x i‖ ^ 2) * Real.sqrt (∑ i ∈ s, ‖y i‖ ^ 2) := by
  calc
    ‖∑ i ∈ s, x i * star (y i)‖ ≤ ∑ i ∈ s, ‖x i * star (y i)‖ :=
      norm_sum_le s _
    _ = ∑ i ∈ s, ‖x i‖ * ‖y i‖ := by simp only [norm_mul, norm_star]
    _ ≤ Real.sqrt (∑ i ∈ s, ‖x i‖ ^ 2) * Real.sqrt (∑ i ∈ s, ‖y i‖ ^ 2) :=
      Real.sum_mul_le_sqrt_mul_sqrt s (fun i => ‖x i‖) (fun i => ‖y i‖)

theorem largeSieveDuality_primalToDual {ι κ : Type*}
    (s : Finset ι) (t : Finset κ) (A : ι → κ → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hPrimal : ∀ a : κ → ℂ,
      ∑ i ∈ s, ‖∑ j ∈ t, A i j * a j‖ ^ 2 ≤ C * ∑ j ∈ t, ‖a j‖ ^ 2) :
    ∀ b : ι → ℂ,
      ∑ j ∈ t, ‖∑ i ∈ s, star (A i j) * b i‖ ^ 2 ≤ C * ∑ i ∈ s, ‖b i‖ ^ 2 := by
  intro b
  let bStar : κ → ℂ := fun j => ∑ i ∈ s, star (A i j) * b i
  let AAb : ι → ℂ := fun i => ∑ j ∈ t, A i j * bStar j
  have hsquare : (∑ j ∈ t, ‖bStar j‖ ^ 2) =
      ‖∑ i ∈ s, b i * star (AAb i)‖ := by
    have hnonneg : 0 ≤ (∑ j ∈ t, ‖bStar j‖ ^ 2 : ℝ) :=
      Finset.sum_nonneg (fun j hj => sq_nonneg _)
    symm
    calc
      ‖∑ i ∈ s, b i * star (AAb i)‖
          = ‖∑ i ∈ s, ∑ j ∈ t, b i * star (A i j) * star (bStar j)‖ := by
            congr 1
            apply Finset.sum_congr rfl
            intro i hi
            calc
              b i * star (∑ j ∈ t, A i j * bStar j)
                  = b i * (∑ j ∈ t, star (A i j) * star (bStar j)) := by
                    congr 1
                    exact (map_sum (starRingEnd ℂ) (fun j => A i j * bStar j) t).trans
                      (Finset.sum_congr rfl (fun j hj =>
                        map_mul (starRingEnd ℂ) (A i j) (bStar j)))
              _ = ∑ j ∈ t, b i * (star (A i j) * star (bStar j)) := by
                    rw [Finset.mul_sum]
              _ = ∑ j ∈ t, b i * star (A i j) * star (bStar j) := by
                    apply Finset.sum_congr rfl
                    intro j hj
                    rw [← mul_assoc]
      _ = ‖∑ j ∈ t, ∑ i ∈ s, b i * star (A i j) * star (bStar j)‖ := by
            congr 1
            rw [Finset.sum_comm]
      _ = ‖∑ j ∈ t, (∑ i ∈ s, b i * star (A i j)) * star (bStar j)‖ := by
            congr 1
            apply Finset.sum_congr rfl
            intro j hj
            rw [← Finset.sum_mul]
      _ = ‖∑ j ∈ t, (∑ i ∈ s, star (A i j) * b i) * star (bStar j)‖ := by
            congr 1
            apply Finset.sum_congr rfl
            intro j hj
            simp [mul_comm]
      _ = ‖∑ j ∈ t, bStar j * star (bStar j)‖ := rfl
      _ = ‖((∑ j ∈ t, ‖bStar j‖ ^ 2 : ℝ) : ℂ)‖ := by
            congr 1
            rw [Complex.ofReal_sum]
            apply Finset.sum_congr rfl
            intro j hj
            exact (Complex.mul_conj (bStar j)).trans (by rw [Complex.normSq_eq_norm_sq])
      _ = ∑ j ∈ t, ‖bStar j‖ ^ 2 := by
            rw [Complex.norm_real, Real.norm_of_nonneg hnonneg]
  have hcs : ‖∑ i ∈ s, b i * star (AAb i)‖ ≤
      Real.sqrt (∑ i ∈ s, ‖b i‖ ^ 2) * Real.sqrt (∑ i ∈ s, ‖AAb i‖ ^ 2) := by
    exact complexCauchySchwarz s b AAb
  have hnorm : (∑ i ∈ s, ‖AAb i‖ ^ 2) ≤ C * ∑ j ∈ t, ‖bStar j‖ ^ 2 := by
    simpa [AAb] using hPrimal bStar
  have hchain : (∑ j ∈ t, ‖bStar j‖ ^ 2) ≤
      Real.sqrt (∑ i ∈ s, ‖b i‖ ^ 2) * Real.sqrt (C * ∑ j ∈ t, ‖bStar j‖ ^ 2) := by
    calc
      (∑ j ∈ t, ‖bStar j‖ ^ 2) = ‖∑ i ∈ s, b i * star (AAb i)‖ := hsquare
      _ ≤
          Real.sqrt (∑ i ∈ s, ‖b i‖ ^ 2) * Real.sqrt (∑ i ∈ s, ‖AAb i‖ ^ 2) := hcs
      _ ≤ Real.sqrt (∑ i ∈ s, ‖b i‖ ^ 2) * Real.sqrt (C * ∑ j ∈ t, ‖bStar j‖ ^ 2) := by
            apply mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
            exact Real.sqrt_le_sqrt hnorm
  by_cases hD0 : (∑ j ∈ t, ‖bStar j‖ ^ 2) = 0
  · rw [hD0]
    exact mul_nonneg hC (Finset.sum_nonneg (fun i hi => sq_nonneg _))
  · have hDpos : 0 < (∑ j ∈ t, ‖bStar j‖ ^ 2) :=
      lt_of_le_of_ne (Finset.sum_nonneg (fun j hj => sq_nonneg _)) (Ne.symm hD0)
    have hS : 0 ≤ ∑ i ∈ s, ‖b i‖ ^ 2 := Finset.sum_nonneg (fun i hi => sq_nonneg _)
    have hCD : 0 ≤ C * ∑ j ∈ t, ‖bStar j‖ ^ 2 :=
      mul_nonneg hC (Finset.sum_nonneg (fun j hj => sq_nonneg _))

    have hsq2 := pow_le_pow_left₀ hDpos.le hchain 2
    rw [mul_pow, Real.sq_sqrt hS, Real.sq_sqrt hCD] at hsq2
    nlinarith

theorem largeSieveDuality {ι κ : Type*}
    (s : Finset ι) (t : Finset κ) (A : ι → κ → ℂ) {C : ℝ} (hC : 0 ≤ C) :
    (∀ a : κ → ℂ, ∑ i ∈ s, ‖∑ j ∈ t, A i j * a j‖ ^ 2 ≤ C * ∑ j ∈ t, ‖a j‖ ^ 2) ↔
      (∀ b : ι → ℂ, ∑ j ∈ t, ‖∑ i ∈ s, star (A i j) * b i‖ ^ 2 ≤ C * ∑ i ∈ s, ‖b i‖ ^ 2) := by
  constructor
  · exact largeSieveDuality_primalToDual s t A hC
  · intro hDual a
    have hPrim := largeSieveDuality_primalToDual (s := t) (t := s)
      (A := fun j i => star (A i j)) hC hDual
    simpa [star_star] using hPrim a

end

end AnalyticNumberTheory.LargeSieve
end

section

namespace AnalyticNumberTheory.LargeSieve

open scoped BigOperators

noncomputable section

theorem normSq_sum_eq_sum_mul_star {ι : Type*} (s : Finset ι) (c : ι → ℂ) :
    (‖∑ x ∈ s, c x‖ : ℂ) ^ 2 = ∑ x ∈ s, ∑ y ∈ s, c x * star (c y) := by
  have hcast : (‖∑ x ∈ s, c x‖ : ℂ) ^ 2 = ((‖∑ x ∈ s, c x‖ ^ 2 : ℝ) : ℂ) :=
    (map_pow (algebraMap ℝ ℂ) (‖∑ x ∈ s, c x‖) 2).symm
  rw [hcast]
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  change (∑ x ∈ s, c x) * star (∑ x ∈ s, c x) = _
  rw [star_sum, Finset.sum_mul]
  simp only [Finset.mul_sum]

theorem dualExpansion {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (φ : ι → κ → ℂ) (b : κ → ℂ) :
    (∑ n ∈ s, ‖∑ x ∈ t, star (φ n x) * b x‖ ^ 2) =
      ∑ x ∈ t, ∑ y ∈ t, b x * star (b y) * (∑ n ∈ s, star (φ n x) * φ n y) := by
  let f : ι → κ → κ → ℂ := fun n x y => b x * star (b y) * (star (φ n x) * φ n y)
  calc
    (∑ n ∈ s, ‖∑ x ∈ t, star (φ n x) * b x‖ ^ 2)
        = ∑ n ∈ s, ∑ x ∈ t, ∑ y ∈ t, (star (φ n x) * b x) * star (star (φ n y) * b y) := by
          push_cast
          apply Finset.sum_congr rfl
          intro n hn
          rw [normSq_sum_eq_sum_mul_star]
    _ = ∑ n ∈ s, ∑ x ∈ t, ∑ y ∈ t, f n x y := by
          apply Finset.sum_congr rfl; intro n hn
          apply Finset.sum_congr rfl; intro x hx
          apply Finset.sum_congr rfl; intro y hy
          have hst : star (star (φ n y) * b y) = star (b y) * φ n y := by
            rw [star_mul, star_star]
          rw [hst]
          simp [f]
          ring
    _ = ∑ x ∈ t, ∑ y ∈ t, ∑ n ∈ s, f n x y := by
          calc
            (∑ n ∈ s, ∑ x ∈ t, ∑ y ∈ t, f n x y)
                = ∑ x ∈ t, ∑ n ∈ s, ∑ y ∈ t, f n x y := by
                  rw [Finset.sum_comm]
            _ = ∑ x ∈ t, ∑ y ∈ t, ∑ n ∈ s, f n x y := by
                  apply Finset.sum_congr rfl
                  intro x hx
                  rw [Finset.sum_comm]
    _ = ∑ x ∈ t, ∑ y ∈ t, b x * star (b y) * (∑ n ∈ s, star (φ n x) * φ n y) := by
          apply Finset.sum_congr rfl; intro x hx
          apply Finset.sum_congr rfl; intro y hy
          simp [f]
          rw [← Finset.mul_sum]

theorem charReal_cross (n : ℤ) (x y : ℝ) :
    star (charReal ((n : ℝ) * x)) * charReal ((n : ℝ) * y) =
      star (charReal ((n : ℝ) * (x - y))) := by
  rw [mul_sub, charReal_sub, star_mul, star_star, mul_comm]

theorem dualQuadraticIdentity (s : Finset ℤ) (t : Finset ℝ) (b : ℝ → ℂ) :
    (∑ n ∈ s, ‖∑ x ∈ t, star (charReal ((n : ℝ) * x)) * b x‖ ^ 2) =
      ∑ x ∈ t, ∑ y ∈ t, b x * star (b y) *
        (∑ n ∈ s, star (charReal ((n : ℝ) * (x - y)))) := by
  simpa only [charReal_cross] using
    dualExpansion s t (fun n x => charReal ((n : ℝ) * x)) b

theorem dualQuadraticIdentity_Icc (M : ℤ) (N : ℕ) (t : Finset ℝ) (b : ℝ → ℂ) :
    (∑ n ∈ Finset.Icc (M + 1) (M + N),
        ‖∑ x ∈ t, star (charReal ((n : ℝ) * x)) * b x‖ ^ 2) =
      ∑ x ∈ t, ∑ y ∈ t, b x * star (b y) *
        (∑ n ∈ Finset.Icc (M + 1) (M + N), star (charReal ((n : ℝ) * (x - y)))) :=
  dualQuadraticIdentity (Finset.Icc (M + 1) (M + N)) t b

end

end AnalyticNumberTheory.LargeSieve
end

section

namespace AnalyticNumberTheory.LargeSieve

open scoped BigOperators

noncomputable section

def wellSpacedReal (X : Finset ℝ) (δ : ℝ) : Prop :=
  ∀ ⦃x : ℝ⦄, x ∈ X → ∀ ⦃y : ℝ⦄, y ∈ X → x ≠ y → δ ≤ distToInt (x - y)

theorem distToInt_le_sub (z : ℝ) (k : ℤ) : distToInt z ≤ |z - (k : ℝ)| := by
  dsimp [distToInt]
  by_cases hk : (k : ℝ) ≤ ⌊z⌋
  · have hnonneg : 0 ≤ z - (k : ℝ) := by
      have hz : (k : ℝ) ≤ z := le_trans hk (Int.floor_le z)
      linarith
    have hz : z - (k : ℝ) = Int.fract z + ((⌊z⌋ : ℝ) - (k : ℝ)) := by
      rw [← Int.self_sub_floor z]
      ring
    rw [abs_of_nonneg hnonneg, hz]
    have h1 : Int.fract z ≤ Int.fract z + ((⌊z⌋ : ℝ) - (k : ℝ)) := by linarith
    exact le_trans (min_le_left _ _) h1
  · have hklt : ⌊z⌋ < (k : ℝ) := lt_of_not_ge hk
    have hkz : ⌊z⌋ < k := by exact_mod_cast hklt
    have hk1 : ⌊z⌋ + 1 ≤ k := by omega
    have hk1r : (⌊z⌋ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk1
    have hnonneg : 0 ≤ (k : ℝ) - z := by
      have hzlt : z < (k : ℝ) := lt_of_lt_of_le (Int.lt_floor_add_one z) hk1r
      linarith
    have hz : (k : ℝ) - z = ((k : ℝ) - (⌊z⌋ : ℝ)) - Int.fract z := by
      rw [← Int.self_sub_floor z]
      ring
    rw [abs_sub_comm, abs_of_nonneg hnonneg, hz]
    have h1 : 1 - Int.fract z ≤ ((k : ℝ) - (⌊z⌋ : ℝ)) - Int.fract z := by
      have hkdiff : 1 ≤ (k : ℝ) - (⌊z⌋ : ℝ) := by linarith
      linarith [Int.fract_lt_one z]
    exact le_trans (min_le_right _ _) h1

theorem distToInt_le_fract (a b : ℝ) :
    distToInt (a - b) ≤ |Int.fract a - Int.fract b| := by
  have hsub : a - b - ((⌊a⌋ : ℝ) - (⌊b⌋ : ℝ)) = Int.fract a - Int.fract b := by
    rw [← Int.self_sub_floor a, ← Int.self_sub_floor b]
    ring
  have hd := distToInt_le_sub (a - b) (⌊a⌋ - ⌊b⌋)
  simpa [hsub] using hd

theorem distToInt_neg (w : ℝ) : distToInt (-w) = distToInt w := by
  unfold distToInt
  by_cases hw : Int.fract w = 0
  · rw [Int.fract_neg_eq_zero.mpr hw, hw]
  · rw [Int.fract_neg hw, sub_sub_cancel, min_comm]

theorem distToInt_sub_comm (a b : ℝ) : distToInt (a - b) = distToInt (b - a) := by
  simpa only [neg_sub] using distToInt_neg (b - a)

theorem distToInt_eq_zero_iff (z : ℝ) : distToInt z = 0 ↔ ∃ k : ℤ, (k : ℝ) = z := by
  have hfract : distToInt z = 0 ↔ Int.fract z = 0 := by
    unfold distToInt
    rw [min_eq_iff]
    have hright : 0 < 1 - Int.fract z := sub_pos.mpr (Int.fract_lt_one z)
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩)
      · exact h
      · linarith
    · intro h
      exact Or.inl ⟨h, h.le.trans hright.le⟩
  exact hfract.trans Int.fract_eq_zero_iff

theorem sepCard_le_interval (a L : ℝ) {δ : ℝ} (hδ : 0 < δ) (hL : 0 ≤ L)
    (S : Finset ℝ)
    (hS : ∀ x ∈ S, a ≤ x ∧ x ≤ a + L)
    (hsep : ∀ ⦃x : ℝ⦄, x ∈ S → ∀ ⦃y : ℝ⦄, y ∈ S → x ≠ y → δ ≤ |x - y|) :
    (S.card : ℝ) ≤ L / δ + 1 := by
  have hmain : ∀ n : ℕ, ∀ S : Finset ℝ, S.card = n →
      ∀ L : ℝ, 0 ≤ L → (∀ x ∈ S, a ≤ x ∧ x ≤ a + L) →
      (∀ ⦃x : ℝ⦄, x ∈ S → ∀ ⦃y : ℝ⦄, y ∈ S → x ≠ y → δ ≤ |x - y|) →
      (S.card : ℝ) ≤ L / δ + 1 := by
    intro n
    induction n with
    | zero =>
        intro S hcard L' hL' hS' hsep'
        have h0 : (S.card : ℝ) = 0 := by simp [hcard]
        rw [h0]
        have h1 : 0 ≤ L' / δ := div_nonneg hL' (le_of_lt hδ)
        nlinarith
    | succ n ih =>
        intro S hcard L' hL' hS' hsep'
        have hne : S.Nonempty := Finset.card_pos.mp (by omega)
        let m : ℝ := S.max' hne
        let S' : Finset ℝ := S.erase m
        have hm : m ∈ S := S.max'_mem hne
        have hcard' : S'.card + 1 = S.card := by
          dsimp [S']
          exact Finset.card_erase_add_one hm
        have hcardS' : S'.card = n := by omega
        have hS'' : ∀ x ∈ S', a ≤ x ∧ x ≤ m - δ := by
          intro x hx
          have hxS : x ∈ S := (Finset.erase_subset m S) hx
          have hxm : x ≤ m := by
            dsimp [m]
            exact S.le_max' x hxS
          have hxne : x ≠ m := (Finset.mem_erase.mp hx).1
          have hδx : δ ≤ m - x := by
            simpa only [abs_of_nonneg (sub_nonneg.mpr hxm)] using hsep' hm hxS hxne.symm
          exact ⟨(hS' x hxS).1, by linarith⟩
        have hsep'' : ∀ ⦃x : ℝ⦄, x ∈ S' → ∀ ⦃y : ℝ⦄, y ∈ S' → x ≠ y → δ ≤ |x - y| := by
          intro x hx y hy hxy
          exact hsep' (Finset.erase_subset m S hx) (Finset.erase_subset m S hy) hxy
        by_cases hS'empty : S' = ∅
        · have hS'card0 : S'.card = 0 := by
            simpa using congrArg Finset.card hS'empty
          have hcardS : S.card = 1 := by omega
          have hc1 : (S.card : ℝ) = 1 := by exact_mod_cast hcardS
          rw [hc1]
          have h1 : 0 ≤ L' / δ := div_nonneg hL' (le_of_lt hδ)
          nlinarith
        · have hS'ne : S'.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS'empty
          rcases hS'ne with ⟨w, hw⟩
          have hw1 : a ≤ w := (hS'' w hw).1
          have hw2 : w ≤ m - δ := (hS'' w hw).2
          have hL'' : 0 ≤ m - δ - a := by linarith
          have hIH := ih S' hcardS' (m - δ - a) hL''
            (by
              intro x hx
              have hx' := hS'' x hx
              exact ⟨hx'.1, by linarith [hx'.2]⟩) hsep''
          have hmle : m ≤ a + L' := (hS' m hm).2
          calc
            (S.card : ℝ) = (S'.card : ℝ) + 1 := by
              exact_mod_cast hcard'.symm
            _ ≤ ((m - δ - a) / δ + 1) + 1 := by linarith [hIH]
            _ = (m - a) / δ + 1 := by
              field_simp [hδ.ne']
              ring
            _ ≤ L' / δ + 1 := by
              have hma : m - a ≤ L' := by linarith
              have hd : (m - a) / δ ≤ L' / δ := div_le_div_of_nonneg_right hma (le_of_lt hδ)
              linarith
  exact hmain S.card S rfl L hL hS hsep

private lemma distToInt_sub_le_fract_sub (x y z : ℝ) :
    distToInt (y - z) ≤ |Int.fract (x - y) - Int.fract (x - z)| := by
  have h := distToInt_le_fract (x - y) (x - z)
  rw [show (x - y) - (x - z) = -(y - z) by ring, distToInt_neg] at h
  exact h

theorem wellSpaced_fract_left_card_le (X : Finset ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hws : wellSpacedReal X δ) (x : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ((X.filter fun y => Int.fract (x - y) ≤ r).card : ℝ) ≤ r / δ + 1 := by
  let S : Finset ℝ := X.filter fun y => Int.fract (x - y) ≤ r
  let T : Finset ℝ := S.image fun y => Int.fract (x - y)
  have hcard : T.card = S.card := by
    dsimp [T]
    apply Finset.card_image_of_injOn
    intro y hy z hz hfz
    by_contra hyz
    have hyX : y ∈ X := (Finset.mem_filter.mp hy).1
    have hzX : z ∈ X := (Finset.mem_filter.mp hz).1
    have hδyz : δ ≤ distToInt (y - z) := hws hyX hzX hyz
    have hle := distToInt_sub_le_fract_sub x y z
    have hdiff : |Int.fract (x - y) - Int.fract (x - z)| = 0 := by
      have hfz' : Int.fract (x - y) = Int.fract (x - z) := by simpa using hfz
      rw [hfz']
      norm_num
    linarith
  have hT : ∀ t ∈ T, 0 ≤ t ∧ t ≤ r := by
    intro t ht
    rcases (Finset.mem_image.mp ht) with ⟨y, hy, rfl⟩
    exact ⟨Int.fract_nonneg (x - y), (Finset.mem_filter.mp hy).2⟩
  have hTsep : ∀ ⦃t : ℝ⦄, t ∈ T → ∀ ⦃u : ℝ⦄, u ∈ T → t ≠ u → δ ≤ |t - u| := by
    intro t ht u hu htu
    rcases (Finset.mem_image.mp ht) with ⟨y, hy, rfl⟩
    rcases (Finset.mem_image.mp hu) with ⟨z, hz, rfl⟩
    have hyX : y ∈ X := (Finset.mem_filter.mp hy).1
    have hzX : z ∈ X := (Finset.mem_filter.mp hz).1
    have hyz : y ≠ z := by
      intro hyz
      apply htu
      congr
    have hδyz : δ ≤ distToInt (y - z) := hws hyX hzX hyz
    have hle := distToInt_sub_le_fract_sub x y z
    linarith
  have hcardT : (T.card : ℝ) ≤ r / δ + 1 :=
    sepCard_le_interval 0 r hδ hr T (by simpa using hT) hTsep
  change (S.card : ℝ) ≤ r / δ + 1
  rw [← hcard]
  exact hcardT

theorem wellSpaced_fract_right_card_le (X : Finset ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hws : wellSpacedReal X δ) (x : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ((X.filter fun y => 1 - Int.fract (x - y) ≤ r).card : ℝ) ≤ r / δ + 1 := by
  let S : Finset ℝ := X.filter fun y => 1 - Int.fract (x - y) ≤ r
  let T : Finset ℝ := S.image fun y => Int.fract (x - y)
  have hcard : T.card = S.card := by
    dsimp [T]
    apply Finset.card_image_of_injOn
    intro y hy z hz hfz
    by_contra hyz
    have hyX : y ∈ X := (Finset.mem_filter.mp hy).1
    have hzX : z ∈ X := (Finset.mem_filter.mp hz).1
    have hδyz : δ ≤ distToInt (y - z) := hws hyX hzX hyz
    have hle := distToInt_sub_le_fract_sub x y z
    have hdiff : |Int.fract (x - y) - Int.fract (x - z)| = 0 := by
      have hfz' : Int.fract (x - y) = Int.fract (x - z) := by simpa using hfz
      rw [hfz']
      norm_num
    linarith
  have hT : ∀ t ∈ T, 1 - r ≤ t ∧ t ≤ 1 := by
    intro t ht
    rcases (Finset.mem_image.mp ht) with ⟨y, hy, rfl⟩
    have hyr : 1 - Int.fract (x - y) ≤ r := (Finset.mem_filter.mp hy).2
    exact ⟨by linarith, le_of_lt (Int.fract_lt_one (x - y))⟩
  have hTsep : ∀ ⦃t : ℝ⦄, t ∈ T → ∀ ⦃u : ℝ⦄, u ∈ T → t ≠ u → δ ≤ |t - u| := by
    intro t ht u hu htu
    rcases (Finset.mem_image.mp ht) with ⟨y, hy, rfl⟩
    rcases (Finset.mem_image.mp hu) with ⟨z, hz, rfl⟩
    have hyX : y ∈ X := (Finset.mem_filter.mp hy).1
    have hzX : z ∈ X := (Finset.mem_filter.mp hz).1
    have hyz : y ≠ z := by
      intro hyz
      apply htu
      congr
    have hδyz : δ ≤ distToInt (y - z) := hws hyX hzX hyz
    have hle := distToInt_sub_le_fract_sub x y z
    linarith
  have hcardT : (T.card : ℝ) ≤ r / δ + 1 :=
    sepCard_le_interval (1 - r) r hδ hr T (by simpa [sub_add_cancel] using hT) hTsep
  change (S.card : ℝ) ≤ r / δ + 1
  rw [← hcard]
  exact hcardT

theorem wellSpaced_ball_card_le (X : Finset ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hws : wellSpacedReal X δ) (x : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (_hr1 : r ≤ 1 / 2) :
    ((X.filter fun y => distToInt (x - y) ≤ r).card : ℝ) ≤ 2 * r / δ + 2 := by
  let B : Finset ℝ := X.filter fun y => distToInt (x - y) ≤ r
  let L : Finset ℝ := X.filter fun y => Int.fract (x - y) ≤ r
  let R : Finset ℝ := X.filter fun y => 1 - Int.fract (x - y) ≤ r
  have hsub : B ⊆ L ∪ R := by
    intro y hy
    have hyX : y ∈ X := (Finset.mem_filter.mp hy).1
    have hyB : distToInt (x - y) ≤ r := (Finset.mem_filter.mp hy).2
    have hmin : min (Int.fract (x - y)) (1 - Int.fract (x - y)) ≤ r := by
      dsimp [distToInt] at hyB
      exact hyB
    rcases (min_le_iff.mp hmin) with hf | hf
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hyX, hf⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hyX, hf⟩))
  have hB : B.card ≤ L.card + R.card := by
    have h1 : B.card ≤ (L ∪ R).card := Finset.card_le_card hsub
    exact le_trans h1 (Finset.card_union_le L R)
  have hL : (L.card : ℝ) ≤ r / δ + 1 := wellSpaced_fract_left_card_le X hδ hws x hr0
  have hR : (R.card : ℝ) ≤ r / δ + 1 := wellSpaced_fract_right_card_le X hδ hws x hr0
  calc
    (B.card : ℝ) ≤ (L.card : ℝ) + (R.card : ℝ) := by exact_mod_cast hB
    _ ≤ (r / δ + 1) + (r / δ + 1) := by linarith
    _ = 2 * r / δ + 2 := by ring

theorem charReal_zero : charReal 0 = 1 := by
  dsimp [charReal]
  simp

theorem charRealSubIcc_zero (M : ℤ) (N : ℕ) : charRealSubIcc M N 0 = (N : ℂ) := by
  simp [charRealSubIcc_eq_shift, charReal_zero]

theorem charRealSubIcc_neg (M : ℤ) (N : ℕ) (z : ℝ) :
    charRealSubIcc M N (-z) = star (charRealSubIcc M N z) := by
  simp only [charRealSubIcc, mul_neg, charReal_neg, star_sum]

theorem charRealSubIcc_norm_sym (M : ℤ) (N : ℕ) (x y : ℝ) :
    ‖charRealSubIcc M N (x - y)‖ = ‖charRealSubIcc M N (y - x)‖ := by
  rw [show y - x = -(x - y) from (neg_sub x y).symm, charRealSubIcc_neg, norm_star]

theorem shell_geom_bound {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 2) {J : ℕ}
    (hJ : (1 / 2 : ℝ) ^ J < ρ) :
    1 / (2 * ρ) ≤
      ∑ j ∈ Finset.Icc 2 J,
        (2 : ℝ) ^ (j - 1) * if ρ ≤ (1 / 2 : ℝ) ^ (j - 1) then (1 : ℝ) else 0 := by
  let p : ℕ → Prop := fun j => (1 / 2 : ℝ) ^ j < ρ
  have hp : ∃ j, p j := ⟨J, hJ⟩
  let k : ℕ := Nat.find hp
  have hk : p k := Nat.find_spec hp
  have hkmin : ∀ j < k, ¬p j := by
    intro j hj hj'
    have hle : Nat.find hp ≤ j := Nat.find_min' hp hj'
    omega
  have hk2 : 2 ≤ k := by
    by_contra h
    have hk01 : k = 0 ∨ k = 1 := by omega
    rcases hk01 with hk0 | hk1
    · have : (1 : ℝ) < ρ := by simpa [p, hk0] using hk
      linarith
    · have : (1 / 2 : ℝ) < ρ := by simpa [p, hk1] using hk
      linarith
  have hkJ : k ≤ J := by
    by_contra h
    have hJk : J < k := lt_of_not_ge h
    have hnp : ¬p J := hkmin J hJk
    exact hnp hJ
  have hρk : (1 / 2 : ℝ) ^ k < ρ := hk
  have h2ρ : (1 / 2 : ℝ) ^ (k - 1) < 2 * ρ := by
    have hmul : 2 * ((1 / 2 : ℝ) ^ k) < 2 * ρ := by
      exact mul_lt_mul_of_pos_left hρk (by norm_num : 0 < (2 : ℝ))
    have hred : 2 * ((1 / 2 : ℝ) ^ k) = (1 / 2 : ℝ) ^ (k - 1) := by
      have hkform : k = (k - 1) + 1 := by omega
      nth_rewrite 1 [hkform]
      rw [pow_succ']
      ring_nf
    rwa [hred] at hmul
  have hbound : 1 / (2 * ρ) < (2 : ℝ) ^ (k - 1) := by
    have hpos1 : 0 < (1 / 2 : ℝ) ^ (k - 1) := pow_pos (by norm_num) (k - 1)
    have hpos2 : 0 < 2 * ρ := by nlinarith [hρ0]
    have h1 : 1 / (2 * ρ) < 1 / ((1 / 2 : ℝ) ^ (k - 1)) :=
      one_div_lt_one_div_of_lt hpos1 h2ρ
    have h2 : 1 / ((1 / 2 : ℝ) ^ (k - 1)) = (2 : ℝ) ^ (k - 1) := by
      rw [one_div_pow]
      field_simp
    simpa [h2] using h1
  have hind : ∀ j ∈ Finset.Icc 2 k, ρ ≤ (1 / 2 : ℝ) ^ (j - 1) := by
    intro j hj
    have hj' : 2 ≤ j ∧ j ≤ k := Finset.mem_Icc.mp hj
    have hj1 : j - 1 < k := by omega
    have hnp : ¬p (j - 1) := hkmin (j - 1) hj1
    dsimp [p] at hnp
    exact le_of_not_gt hnp
  have hcong : (∑ j ∈ Finset.Icc 2 k, (2 : ℝ) ^ (j - 1)) =
      ∑ j ∈ Finset.Icc 2 k,
        (2 : ℝ) ^ (j - 1) * if ρ ≤ (1 / 2 : ℝ) ^ (j - 1) then (1 : ℝ) else 0 := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [ite_eq_left (hind j hj)]
    ring
  have hsub : Finset.Icc 2 k ⊆ Finset.Icc 2 J := Finset.Icc_subset_Icc (by norm_num) hkJ
  have hnonneg : ∀ j ∈ Finset.Icc 2 J, j ∉ Finset.Icc 2 k →
      0 ≤ (2 : ℝ) ^ (j - 1) * if ρ ≤ (1 / 2 : ℝ) ^ (j - 1) then (1 : ℝ) else 0 := by
    intro j hj hjn
    by_cases hc : ρ ≤ (1 / 2 : ℝ) ^ (j - 1)
    · rw [ite_eq_left hc]
      positivity
    · rw [ite_eq_right hc]
      positivity
  have hsum_low : (∑ j ∈ Finset.Icc 2 k, (2 : ℝ) ^ (j - 1)) ≤
      ∑ j ∈ Finset.Icc 2 J,
        (2 : ℝ) ^ (j - 1) * if ρ ≤ (1 / 2 : ℝ) ^ (j - 1) then (1 : ℝ) else 0 := by
    calc
      (∑ j ∈ Finset.Icc 2 k, (2 : ℝ) ^ (j - 1))
          = ∑ j ∈ Finset.Icc 2 k,
              (2 : ℝ) ^ (j - 1) * if ρ ≤ (1 / 2 : ℝ) ^ (j - 1) then (1 : ℝ) else 0 := hcong
      _ ≤ ∑ j ∈ Finset.Icc 2 J,
              (2 : ℝ) ^ (j - 1) * if ρ ≤ (1 / 2 : ℝ) ^ (j - 1) then (1 : ℝ) else 0 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub hnonneg
  have hlast : (2 : ℝ) ^ (k - 1) ≤ ∑ j ∈ Finset.Icc 2 k, (2 : ℝ) ^ (j - 1) := by
    have hnon : ∀ j ∈ Finset.Icc 2 k, 0 ≤ (2 : ℝ) ^ (j - 1) := by
      intro j hj
      positivity
    have hk2mem : k ∈ Finset.Icc 2 k := Finset.mem_Icc.mpr ⟨hk2, le_rfl⟩
    exact Finset.single_le_sum hnon hk2mem
  exact le_of_lt (lt_of_lt_of_le hbound (le_trans hlast hsum_low))

theorem half_pow_mul_two_pow (m : ℕ) : (1 / 2 : ℝ) ^ m * (2 : ℝ) ^ m = 1 := by
  rw [one_div_pow]
  exact div_mul_cancel₀ (1 : ℝ) (pow_ne_zero m (by norm_num))

theorem half_pow_le_half {m : ℕ} (hm : 1 ≤ m) : (1 / 2 : ℝ) ^ m ≤ 1 / 2 := by
  rw [one_div_pow]
  have h2m : 2 ≤ (2 : ℝ) ^ m := by
    have hpow1 : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm
    simpa using hpow1
  have hpos : 0 < (2 : ℝ) ^ m := pow_pos (by norm_num) m
  exact one_div_le_one_div_of_le (by norm_num : 0 < (2 : ℝ)) h2m

noncomputable def largeSieveBound (N : ℕ) (δ : ℝ) : ℝ :=
  (N : ℝ) + (2 * (Nat.ceil (Real.log (1 / δ) / Real.log 2) : ℝ) + 12) / δ

theorem largeSieveBound_nonneg (N : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    0 ≤ largeSieveBound N δ := by
  unfold largeSieveBound
  positivity

theorem log2_ceil_half_lt {δ : ℝ} (hδ : 0 < δ) (_hδ1 : δ ≤ 1) :
    (1 / 2 : ℝ) ^ (Nat.ceil (Real.log (1 / δ) / Real.log 2) + 1) < δ := by

  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hceil : Real.log (1 / δ) / Real.log 2 <
      (Nat.ceil (Real.log (1 / δ) / Real.log 2) : ℝ) + 1 := by
    have hle := Nat.le_ceil (Real.log (1 / δ) / Real.log 2)
    linarith
  have hlog := (div_lt_iff₀ hlog2).mp hceil
  apply (Real.log_lt_log_iff (pow_pos (by norm_num) _) hδ).mp
  rw [Real.log_pow]
  simp only [Nat.cast_add, Nat.cast_one, one_div, Real.log_inv] at hlog ⊢
  nlinarith

theorem log2_ceil_two_pow_lt {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (2 : ℝ) ^ Nat.ceil (Real.log (1 / δ) / Real.log 2) < 2 / δ := by
  let a : ℝ := Real.log (1 / δ) / Real.log 2
  let K : ℕ := Nat.ceil a
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num : 1 < (2 : ℝ))
  have ha0 : 0 ≤ a := by
    dsimp [a]
    have h1d : 1 ≤ 1 / δ := one_le_one_div hδ hδ1
    have hlog : 0 ≤ Real.log (1 / δ) := Real.log_nonneg h1d
    exact div_nonneg hlog (le_of_lt hlog2pos)
  have hK : (K : ℝ) < a + 1 := by
    dsimp [K]
    exact Nat.ceil_lt_add_one ha0
  have hmono : (2 : ℝ) ^ (K : ℝ) < (2 : ℝ) ^ (a + 1) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hK
  have hmono' : (2 : ℝ) ^ K < (2 : ℝ) ^ (a + 1) := by
    simpa [Real.rpow_natCast] using hmono
  have h2a : (2 : ℝ) ^ a = 1 / δ := by
    dsimp [a]
    rw [Real.rpow_def_of_pos (by norm_num : 0 < (2 : ℝ))]
    have harg : Real.log 2 * (Real.log (1 / δ) / Real.log 2) = Real.log (1 / δ) := by
      field_simp [hlog2pos.ne']
    have hpos : 0 < 1 / δ := by positivity
    calc
      Real.exp (Real.log 2 * (Real.log (1 / δ) / Real.log 2))
          = Real.exp (Real.log (1 / δ)) := by rw [harg]
      _ = 1 / δ := Real.exp_log hpos
  have h2 : (2 : ℝ) ^ (a + 1) = 2 / δ := by
    calc
      (2 : ℝ) ^ (a + 1) = (2 : ℝ) ^ a * (2 : ℝ) ^ 1 := Real.rpow_add (by norm_num) a 1
      _ = (1 / δ) * 2 := by
        rw [h2a]
        norm_num
      _ = 2 / δ := by ring
  exact lt_of_lt_of_eq hmono' h2

theorem wellSpacedRowSum (M : ℤ) (N : ℕ) {δ : ℝ} (hδ : 0 < δ) (X : Finset ℝ)
    (hws : wellSpacedReal X δ) (x : ℝ) (hx : x ∈ X) :
    (∑ y ∈ X, ‖charRealSubIcc M N (x - y)‖) ≤ largeSieveBound N δ := by
  by_cases hδhalf : δ ≤ 1 / 2
  · let K : ℕ := Nat.ceil (Real.log (1 / δ) / Real.log 2)
    let J : ℕ := K + 1
    have hδle1 : δ ≤ 1 := le_trans hδhalf (by norm_num)
    have hJδ : (1 / 2 : ℝ) ^ J < δ := by
      dsimp [J, K]
      exact log2_ceil_half_lt hδ hδle1
    have hsplit : (∑ y ∈ X, ‖charRealSubIcc M N (x - y)‖) =
        (N : ℝ) + ∑ y ∈ X.erase x, ‖charRealSubIcc M N (x - y)‖ := by
      calc
        (∑ y ∈ X, ‖charRealSubIcc M N (x - y)‖)
            = ∑ y ∈ X.erase x, ‖charRealSubIcc M N (x - y)‖ + ‖charRealSubIcc M N (x - x)‖ := by
              exact (Finset.sum_erase_add X (fun y => ‖charRealSubIcc M N (x - y)‖) hx).symm
        _ = ‖charRealSubIcc M N (x - x)‖ + ∑ y ∈ X.erase x, ‖charRealSubIcc M N (x - y)‖ := by
              rw [add_comm]
        _ = (N : ℝ) + ∑ y ∈ X.erase x, ‖charRealSubIcc M N (x - y)‖ := by
              have hz : charRealSubIcc M N 0 = (N : ℂ) := charRealSubIcc_zero M N
              rw [show x - x = 0 by ring, hz]
              norm_num
    have hfar : (∑ y ∈ X.erase x, ‖charRealSubIcc M N (x - y)‖) ≤
        ∑ y ∈ X.erase x, 1 / (2 * distToInt (x - y)) := by
      apply Finset.sum_le_sum
      intro y hy
      have hyX : y ∈ X := (Finset.erase_subset x X) hy
      have hyx : y ≠ x := (Finset.mem_erase.mp hy).1
      have hδy0 : δ ≤ distToInt (y - x) := hws hyX hx hyx
      have hδy : δ ≤ distToInt (x - y) := by
        rwa [distToInt_sub_comm y x] at hδy0
      have hnotint : ¬ ∃ k : ℤ, (k : ℝ) = x - y := by
        intro hk
        have h0 : distToInt (x - y) = 0 := (distToInt_eq_zero_iff (x - y)).mpr hk
        linarith
      exact (geomSum_exp_bound_Icc M N (x - y)).2 hnotint
    have hpt : ∀ y ∈ X.erase x,
        1 / (2 * distToInt (x - y)) ≤
          ∑ j ∈ Finset.Icc 2 J, (2 : ℝ) ^ (j - 1) *
            if distToInt (x - y) ≤ (1 / 2 : ℝ) ^ (j - 1) then (1 : ℝ) else 0 := by
      intro y hy
      have hyX : y ∈ X := (Finset.erase_subset x X) hy
      have hyx : y ≠ x := (Finset.mem_erase.mp hy).1
      have hδy0 : δ ≤ distToInt (y - x) := hws hyX hx hyx
      have hδy : δ ≤ distToInt (x - y) := by
        rwa [distToInt_sub_comm y x] at hδy0
      have hρ0 : 0 < distToInt (x - y) := lt_of_lt_of_le hδ hδy
      have hρ : distToInt (x - y) ≤ 1 / 2 := distToInt_le_half (x - y)
      have hJρ : (1 / 2 : ℝ) ^ J < distToInt (x - y) := lt_of_lt_of_le hJδ hδy
      exact shell_geom_bound hρ0 hρ hJρ
    have hshell : (∑ y ∈ X.erase x, 1 / (2 * distToInt (x - y))) ≤
        ∑ j ∈ Finset.Icc 2 J, (2 : ℝ) ^ (j - 1) *
          ((X.filter fun y => distToInt (x - y) ≤ (1 / 2 : ℝ) ^ (j - 1)).card : ℝ) := by
      calc
        (∑ y ∈ X.erase x, 1 / (2 * distToInt (x - y)))
            ≤ ∑ y ∈ X.erase x,
                ∑ j ∈ Finset.Icc 2 J, (2 : ℝ) ^ (j - 1) *
                  if distToInt (x - y) ≤ (1 / 2 : ℝ) ^ (j - 1) then (1 : ℝ) else 0 := by
                  exact Finset.sum_le_sum hpt
        _ = ∑ j ∈ Finset.Icc 2 J,
                ∑ y ∈ X.erase x, (2 : ℝ) ^ (j - 1) *
                  if distToInt (x - y) ≤ (1 / 2 : ℝ) ^ (j - 1) then (1 : ℝ) else 0 := by
                  rw [Finset.sum_comm]
        _ ≤ ∑ j ∈ Finset.Icc 2 J, (2 : ℝ) ^ (j - 1) *
              ((X.filter fun y => distToInt (x - y) ≤ (1 / 2 : ℝ) ^ (j - 1)).card : ℝ) := by
              apply Finset.sum_le_sum
              intro j hj
              have hle : (∑ y ∈ X.erase x, (2 : ℝ) ^ (j - 1) *
                    if distToInt (x - y) ≤ (1 / 2 : ℝ) ^ (j - 1) then (1 : ℝ) else 0) ≤
                  (∑ y ∈ X, (2 : ℝ) ^ (j - 1) *
                    if distToInt (x - y) ≤ (1 / 2 : ℝ) ^ (j - 1) then (1 : ℝ) else 0) := by
                exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset x X)
                  (by intro y hy hyneg; positivity)
              have hb : (∑ y ∈ X, (2 : ℝ) ^ (j - 1) *
                    if distToInt (x - y) ≤ (1 / 2 : ℝ) ^ (j - 1) then (1 : ℝ) else 0) =
                  (2 : ℝ) ^ (j - 1) *
                    ((X.filter fun y => distToInt (x - y) ≤ (1 / 2 : ℝ) ^ (j - 1)).card : ℝ) := by
                rw [← Finset.mul_sum]
                congr 1
                exact Finset.sum_boole (fun y => distToInt (x - y) ≤ (1 / 2 : ℝ) ^ (j - 1)) X
              rw [← hb]
              exact hle
    have hballs : ∀ j ∈ Finset.Icc 2 J,
        ((X.filter fun y => distToInt (x - y) ≤ (1 / 2 : ℝ) ^ (j - 1)).card : ℝ) ≤
          2 * (1 / 2 : ℝ) ^ (j - 1) / δ + 2 := by
      intro j hj
      have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
      have hjm1 : 1 ≤ j - 1 := by omega
      have hjr : (1 / 2 : ℝ) ^ (j - 1) ≤ 1 / 2 := half_pow_le_half hjm1
      have hjr0 : 0 ≤ (1 / 2 : ℝ) ^ (j - 1) := by positivity
      exact wellSpaced_ball_card_le X hδ hws x hjr0 hjr
    have hshell2 : (∑ j ∈ Finset.Icc 2 J, (2 : ℝ) ^ (j - 1) *
          ((X.filter fun y => distToInt (x - y) ≤ (1 / 2 : ℝ) ^ (j - 1)).card : ℝ)) ≤
        ∑ j ∈ Finset.Icc 2 J, (2 : ℝ) ^ (j - 1) * (2 * (1 / 2 : ℝ) ^ (j - 1) / δ + 2) := by
      apply Finset.sum_le_sum
      intro j hj
      exact mul_le_mul_of_nonneg_left (hballs j hj) (pow_nonneg (by norm_num) (j - 1))
    have hterm : ∀ j ∈ Finset.Icc 2 J,
        (2 : ℝ) ^ (j - 1) * (2 * (1 / 2 : ℝ) ^ (j - 1) / δ + 2) =
          (2 : ℝ) / δ + (2 : ℝ) ^ j := by
      intro j hj
      have hcancel : (1 / 2 : ℝ) ^ (j - 1) * (2 : ℝ) ^ (j - 1) = 1 :=
        half_pow_mul_two_pow (j - 1)
      have h1 : (2 : ℝ) ^ (j - 1) * (2 * (1 / 2 : ℝ) ^ (j - 1) / δ) = (2 : ℝ) / δ := by
        calc
          (2 : ℝ) ^ (j - 1) * (2 * (1 / 2 : ℝ) ^ (j - 1) / δ)
              = (2 : ℝ) ^ (j - 1) * (2 * (1 / 2 : ℝ) ^ (j - 1)) / δ := by ring
          _ = 2 * ((1 / 2 : ℝ) ^ (j - 1) * (2 : ℝ) ^ (j - 1)) / δ := by ring
          _ = 2 / δ := by rw [hcancel]; ring
      have h2 : (2 : ℝ) ^ (j - 1) * 2 = (2 : ℝ) ^ j := by
        have hj' : 2 ≤ j ∧ j ≤ J := Finset.mem_Icc.mp hj
        have hjj : j - 1 + 1 = j := by omega
        nth_rewrite 2 [← hjj]
        rw [pow_succ]
      calc
        (2 : ℝ) ^ (j - 1) * (2 * (1 / 2 : ℝ) ^ (j - 1) / δ + 2)
            = (2 : ℝ) ^ (j - 1) * (2 * (1 / 2 : ℝ) ^ (j - 1) / δ) + (2 : ℝ) ^ (j - 1) * 2 := by ring
        _ = (2 : ℝ) / δ + (2 : ℝ) ^ j := by rw [h1, h2]
    have hshell3 : (∑ j ∈ Finset.Icc 2 J, (2 : ℝ) ^ (j - 1) * (2 * (1 / 2 : ℝ) ^ (j - 1) / δ + 2)) =
        (∑ j ∈ Finset.Icc 2 J, (2 : ℝ) / δ) + (∑ j ∈ Finset.Icc 2 J, (2 : ℝ) ^ j) := by
      have hcong : (∑ j ∈ Finset.Icc 2 J, (2 : ℝ) ^ (j - 1) * (2 * (1 / 2 : ℝ) ^ (j - 1) / δ + 2)) =
          ∑ j ∈ Finset.Icc 2 J, ((2 : ℝ) / δ + (2 : ℝ) ^ j) := by
        apply Finset.sum_congr rfl
        intro j hj
        exact hterm j hj
      rw [hcong, Finset.sum_add_distrib]
    have hcardJ : ((Finset.Icc 2 J).card : ℝ) ≤ (J : ℝ) + 1 := by
      have hsub : Finset.Icc 2 J ⊆ Finset.range (J + 1) := by
        intro j hj
        have hj' : 2 ≤ j ∧ j ≤ J := Finset.mem_Icc.mp hj
        exact Finset.mem_range.mpr (by omega)
      have hc : (Finset.Icc 2 J).card ≤ (Finset.range (J + 1)).card := Finset.card_le_card hsub
      have hcr : (Finset.range (J + 1)).card = J + 1 := by simp
      have hc' : (Finset.Icc 2 J).card ≤ J + 1 := by
        rw [hcr] at hc
        exact hc
      exact_mod_cast hc'
    have hsum2 : (∑ j ∈ Finset.Icc 2 J, (2 : ℝ) / δ) ≤ (2 * (K : ℝ) + 4) / δ := by
      have hsc : (∑ j ∈ Finset.Icc 2 J, (2 : ℝ) / δ) =
          (2 / δ) * ((Finset.Icc 2 J).card : ℝ) := by
        rw [Finset.sum_const]
        simp [nsmul_eq_mul]
        ring
      rw [hsc]
      have hpos : 0 ≤ 2 / δ := by positivity
      have hm : (2 / δ) * ((Finset.Icc 2 J).card : ℝ) ≤ (2 / δ) * ((J : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left hcardJ hpos
      have hcalc : (2 / δ) * ((J : ℝ) + 1) = (2 * (K : ℝ) + 4) / δ := by
        have hJ : (J : ℝ) = (K : ℝ) + 1 := by
          simp [J]
        rw [hJ]
        ring
      exact le_trans hm (le_of_eq hcalc)
    have hsumj : (∑ j ∈ Finset.Icc 2 J, (2 : ℝ) ^ j) ≤ (2 : ℝ) ^ (J + 1) := by
      have hsub : Finset.Icc 2 J ⊆ Finset.range (J + 1) := by
        intro j hj
        have hj' : 2 ≤ j ∧ j ≤ J := Finset.mem_Icc.mp hj
        exact Finset.mem_range.mpr (by omega)
      have hle : (∑ j ∈ Finset.Icc 2 J, (2 : ℝ) ^ j) ≤
          ∑ j ∈ Finset.range (J + 1), (2 : ℝ) ^ j :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j hj hjn => by positivity)
      have hgeom : (∑ j ∈ Finset.range (J + 1), (2 : ℝ) ^ j) = (2 : ℝ) ^ (J + 1) - 1 := by
        have hg := geom_sum_mul (2 : ℝ) (J + 1)
        have htwo : (2 : ℝ) - 1 = 1 := by norm_num
        rw [htwo] at hg
        simpa using hg
      calc
        (∑ j ∈ Finset.Icc 2 J, (2 : ℝ) ^ j) ≤ ∑ j ∈ Finset.range (J + 1), (2 : ℝ) ^ j := hle
        _ = (2 : ℝ) ^ (J + 1) - 1 := hgeom
        _ ≤ (2 : ℝ) ^ (J + 1) := by linarith
    have hpowK : (2 : ℝ) ^ (K + 2) ≤ 8 / δ := by
      have hK : (2 : ℝ) ^ K < 2 / δ := log2_ceil_two_pow_lt hδ hδle1
      calc
        (2 : ℝ) ^ (K + 2) = (2 : ℝ) ^ K * (2 : ℝ) ^ 2 := by
          rw [pow_add]
        _ ≤ (2 / δ) * 4 := by nlinarith [hK]
        _ = 8 / δ := by ring
    have hpowJ : (2 : ℝ) ^ (J + 1) ≤ 8 / δ := by
      dsimp [J]
      simpa [Nat.add_assoc] using hpowK
    calc
      (∑ y ∈ X, ‖charRealSubIcc M N (x - y)‖)
          = (N : ℝ) + ∑ y ∈ X.erase x, ‖charRealSubIcc M N (x - y)‖ := hsplit
      _ ≤ (N : ℝ) + ∑ y ∈ X.erase x, 1 / (2 * distToInt (x - y)) := by
            exact add_le_add (le_rfl : (N : ℝ) ≤ (N : ℝ)) hfar
      _ ≤ (N : ℝ) + (∑ j ∈ Finset.Icc 2 J, (2 : ℝ) ^ (j - 1) *
            ((X.filter fun y => distToInt (x - y) ≤ (1 / 2 : ℝ) ^ (j - 1)).card : ℝ)) := by
            exact add_le_add (le_rfl : (N : ℝ) ≤ (N : ℝ)) hshell
      _ ≤ (N : ℝ) + (∑ j ∈ Finset.Icc 2 J,
            (2 : ℝ) ^ (j - 1) * (2 * (1 / 2 : ℝ) ^ (j - 1) / δ + 2)) := by
            exact add_le_add (le_rfl : (N : ℝ) ≤ (N : ℝ)) hshell2
      _ = (N : ℝ) + ((∑ j ∈ Finset.Icc 2 J, (2 : ℝ) / δ) + (∑ j ∈ Finset.Icc 2 J, (2 : ℝ) ^ j)) := by
            rw [hshell3]
      _ ≤ (N : ℝ) + ((2 * (K : ℝ) + 4) / δ + (2 : ℝ) ^ (J + 1)) := by
            exact add_le_add (le_rfl : (N : ℝ) ≤ (N : ℝ)) (add_le_add hsum2 hsumj)
      _ ≤ (N : ℝ) + (2 * (K : ℝ) + 12) / δ := by
            have h1 : (2 * (K : ℝ) + 4) / δ + (2 : ℝ) ^ (J + 1) ≤ (2 * (K : ℝ) + 4) / δ + 8 / δ := by
              exact add_le_add (le_rfl : (2 * (K : ℝ) + 4) / δ ≤ (2 * (K : ℝ) + 4) / δ) hpowJ
            have h2 : (2 * (K : ℝ) + 4) / δ + 8 / δ = (2 * (K : ℝ) + 12) / δ := by ring
            linarith
      _ = largeSieveBound N δ := by
            dsimp [largeSieveBound, K]
  ·
    have hX : X = {x} := by
      apply Finset.eq_singleton_iff_unique_mem.mpr
      refine ⟨hx, ?_⟩
      intro y hy
      by_contra hyx
      have hsep := hws hy hx hyx
      have hhalf := distToInt_le_half (y - x)
      linarith
    have hbound : (N : ℝ) ≤ largeSieveBound N δ := by
      unfold largeSieveBound
      exact le_add_of_nonneg_right (by positivity)
    simpa [hX, charRealSubIcc_zero] using hbound

theorem quadraticFormBound {ι : Type*} (s : Finset ι) (K : ι → ι → ℂ) (b : ι → ℂ)
    {C : ℝ} (hC : 0 ≤ C)
    (hsym : ∀ x ∈ s, ∀ y ∈ s, ‖K x y‖ = ‖K y x‖)
    (hrow : ∀ x ∈ s, (∑ y ∈ s, ‖K x y‖) ≤ C) :
    ‖(∑ x ∈ s, ∑ y ∈ s, b x * star (b y) * K x y : ℂ)‖ ≤ C * ∑ x ∈ s, ‖b x‖ ^ 2 := by
  let u : ι × ι → ℝ := fun p => ‖b p.1‖ * Real.sqrt (‖K p.1 p.2‖)
  let v : ι × ι → ℝ := fun p => ‖b p.2‖ * Real.sqrt (‖K p.1 p.2‖)
  have htri : ‖∑ x ∈ s, ∑ y ∈ s, b x * star (b y) * K x y‖ ≤
      ∑ x ∈ s, ∑ y ∈ s, ‖b x‖ * ‖b y‖ * ‖K x y‖ := by
    calc
      ‖∑ x ∈ s, ∑ y ∈ s, b x * star (b y) * K x y‖
          ≤ ∑ x ∈ s, ‖∑ y ∈ s, b x * star (b y) * K x y‖ :=
            norm_sum_le s (fun x => ∑ y ∈ s, b x * star (b y) * K x y)
      _ ≤ ∑ x ∈ s, ∑ y ∈ s, ‖b x * star (b y) * K x y‖ := by
            apply Finset.sum_le_sum
            intro x hx
            exact norm_sum_le s (fun y => b x * star (b y) * K x y)
      _ = ∑ x ∈ s, ∑ y ∈ s, ‖b x‖ * ‖b y‖ * ‖K x y‖ := by
            apply Finset.sum_congr rfl
            intro x hx
            apply Finset.sum_congr rfl
            intro y hy
            rw [norm_mul, norm_mul, norm_star]
  have hsumU : (∑ p ∈ s ×ˢ s, u p ^ 2) ≤ C * (∑ x ∈ s, ‖b x‖ ^ 2) := by
    calc
      (∑ p ∈ s ×ˢ s, (‖b p.1‖ * Real.sqrt (‖K p.1 p.2‖)) ^ 2)
          = ∑ x ∈ s, ∑ y ∈ s, ‖b x‖ ^ 2 * ‖K x y‖ := by
            rw [Finset.sum_product]
            apply Finset.sum_congr rfl
            intro x hx
            apply Finset.sum_congr rfl
            intro y hy
            rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]
      _ = ∑ x ∈ s, ‖b x‖ ^ 2 * (∑ y ∈ s, ‖K x y‖) := by
            apply Finset.sum_congr rfl
            intro x hx
            rw [Finset.mul_sum]
      _ ≤ ∑ x ∈ s, ‖b x‖ ^ 2 * C := by
            apply Finset.sum_le_sum
            intro x hx
            exact mul_le_mul_of_nonneg_left (hrow x hx) (sq_nonneg _)
      _ = C * (∑ x ∈ s, ‖b x‖ ^ 2) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro x hx
            ring
  have hsumV : (∑ p ∈ s ×ˢ s, v p ^ 2) ≤ C * (∑ x ∈ s, ‖b x‖ ^ 2) := by
    calc
      (∑ p ∈ s ×ˢ s, (‖b p.2‖ * Real.sqrt (‖K p.1 p.2‖)) ^ 2)
          = ∑ x ∈ s, ∑ y ∈ s, ‖b y‖ ^ 2 * ‖K x y‖ := by
            rw [Finset.sum_product]
            apply Finset.sum_congr rfl
            intro x hx
            apply Finset.sum_congr rfl
            intro y hy
            rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]
      _ = ∑ y ∈ s, ‖b y‖ ^ 2 * (∑ x ∈ s, ‖K x y‖) := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro y hy
            rw [Finset.mul_sum]
      _ ≤ ∑ y ∈ s, ‖b y‖ ^ 2 * C := by
            apply Finset.sum_le_sum
            intro y hy
            have hxy : (∑ x ∈ s, ‖K x y‖) = ∑ x ∈ s, ‖K y x‖ := by
              apply Finset.sum_congr rfl
              intro x hx
              exact hsym x hx y hy
            have hle : (∑ x ∈ s, ‖K y x‖) ≤ C := hrow y hy
            rw [hxy]
            exact mul_le_mul_of_nonneg_left hle (sq_nonneg _)
      _ = C * (∑ x ∈ s, ‖b x‖ ^ 2) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro x hx
            ring
  have hcs : (∑ p ∈ s ×ˢ s, u p * v p) ≤
      Real.sqrt (∑ p ∈ s ×ˢ s, u p ^ 2) * Real.sqrt (∑ p ∈ s ×ˢ s, v p ^ 2) :=
    Real.sum_mul_le_sqrt_mul_sqrt (s ×ˢ s) u v
  have htri2 : ‖∑ x ∈ s, ∑ y ∈ s, b x * star (b y) * K x y‖ ≤
      ∑ p ∈ s ×ˢ s, u p * v p := by
    calc
      ‖∑ x ∈ s, ∑ y ∈ s, b x * star (b y) * K x y‖
          ≤ ∑ x ∈ s, ∑ y ∈ s, ‖b x‖ * ‖b y‖ * ‖K x y‖ := htri
      _ = ∑ p ∈ s ×ˢ s, ‖b p.1‖ * ‖b p.2‖ * ‖K p.1 p.2‖ := by
            rw [Finset.sum_product]
      _ = ∑ p ∈ s ×ˢ s, u p * v p := by
            apply Finset.sum_congr rfl
            intro p hp
            dsimp [u, v]
            have hsq : Real.sqrt (‖K p.1 p.2‖) * Real.sqrt (‖K p.1 p.2‖) = ‖K p.1 p.2‖ := by
              rw [← pow_two, Real.sq_sqrt (norm_nonneg _)]
            calc
              ‖b p.1‖ * ‖b p.2‖ * ‖K p.1 p.2‖
                  = (‖b p.1‖ * Real.sqrt (‖K p.1 p.2‖)) *
                      (‖b p.2‖ * Real.sqrt (‖K p.1 p.2‖)) := by
                    conv_lhs =>
                      rw [hsq.symm]
                    ring
              _ = u p * v p := rfl
  have hS : 0 ≤ ∑ x ∈ s, ‖b x‖ ^ 2 := Finset.sum_nonneg (fun x hx => sq_nonneg _)
  have hCS : 0 ≤ C * (∑ x ∈ s, ‖b x‖ ^ 2) := mul_nonneg hC hS
  calc
    ‖(∑ x ∈ s, ∑ y ∈ s, b x * star (b y) * K x y : ℂ)‖
        ≤ ∑ p ∈ s ×ˢ s, u p * v p := htri2
    _ ≤ Real.sqrt (∑ p ∈ s ×ˢ s, u p ^ 2) * Real.sqrt (∑ p ∈ s ×ˢ s, v p ^ 2) := hcs
    _ ≤ C * (∑ x ∈ s, ‖b x‖ ^ 2) := by
          have hU : Real.sqrt (∑ p ∈ s ×ˢ s, u p ^ 2) ≤
              Real.sqrt (C * ∑ x ∈ s, ‖b x‖ ^ 2) :=
            (Real.sqrt_le_sqrt_iff hCS).2 hsumU
          have hV : Real.sqrt (∑ p ∈ s ×ˢ s, v p ^ 2) ≤
              Real.sqrt (C * ∑ x ∈ s, ‖b x‖ ^ 2) :=
            (Real.sqrt_le_sqrt_iff hCS).2 hsumV
          calc
            Real.sqrt (∑ p ∈ s ×ˢ s, u p ^ 2) * Real.sqrt (∑ p ∈ s ×ˢ s, v p ^ 2)
                ≤ Real.sqrt (C * ∑ x ∈ s, ‖b x‖ ^ 2) * Real.sqrt (C * ∑ x ∈ s, ‖b x‖ ^ 2) :=
                  mul_le_mul hU hV (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
            _ = C * (∑ x ∈ s, ‖b x‖ ^ 2) := by
                  rw [← pow_two, Real.sq_sqrt hCS]

theorem largeSieveDual_wellSpaced (M : ℤ) (N : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (X : Finset ℝ) (hws : wellSpacedReal X δ) (b : ℝ → ℂ) :
    (∑ n ∈ Finset.Icc (M + 1) (M + N),
        ‖∑ x ∈ X, star (charReal ((n : ℝ) * x)) * b x‖ ^ 2)
      ≤ largeSieveBound N δ * (∑ x ∈ X, ‖b x‖ ^ 2) := by
  let S : ℝ := ∑ n ∈ Finset.Icc (M + 1) (M + N),
    ‖∑ x ∈ X, star (charReal ((n : ℝ) * x)) * b x‖ ^ 2
  have hS : 0 ≤ S := by
    dsimp [S]
    exact Finset.sum_nonneg (fun n hn => sq_nonneg _)
  have hnorm : S = ‖(S : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg hS]
  have hdq := dualQuadraticIdentity_Icc M N X b
  have hinner : ∀ x y : ℝ,
      (∑ n ∈ Finset.Icc (M + 1) (M + N), star (charReal ((n : ℝ) * (x - y)))) =
        star (charRealSubIcc M N (x - y)) := by
    intro x y
    have hm1 := star_sum (s := Finset.Icc (M + 1) (M + N))
      (fun n : ℤ => charReal ((n : ℝ) * (x - y)))
    exact hm1.symm
  have hqb := quadraticFormBound X (fun x y => star (charRealSubIcc M N (x - y))) b
    (largeSieveBound_nonneg N hδ)
    (by
      intro x hx y hy
      rw [norm_star, norm_star, charRealSubIcc_norm_sym])
    (by
      intro x hx
      simpa [norm_star] using wellSpacedRowSum M N hδ X hws x hx)
  have hchain : (↑(∑ n ∈ Finset.Icc (M + 1) (M + N),
        ‖∑ x ∈ X, star (charReal ((n : ℝ) * x)) * b x‖ ^ 2 : ℝ) : ℂ) =
      ∑ x ∈ X, ∑ y ∈ X, b x * star (b y) * star (charRealSubIcc M N (x - y)) := by
    rw [hdq]
    apply Finset.sum_congr rfl
    intro x hx
    apply Finset.sum_congr rfl
    intro y hy
    rw [hinner x y]
  calc
    S = ‖(S : ℂ)‖ := hnorm
    _ = ‖(∑ x ∈ X, ∑ y ∈ X, b x * star (b y) * star (charRealSubIcc M N (x - y)) : ℂ)‖ := by
          rw [hchain]
    _ ≤ largeSieveBound N δ * (∑ x ∈ X, ‖b x‖ ^ 2) := hqb

theorem largeSievePrimal_wellSpaced (M : ℤ) (N : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (X : Finset ℝ) (hws : wellSpacedReal X δ) (a : ℤ → ℂ) :
    (∑ x ∈ X, ‖∑ n ∈ Finset.Icc (M + 1) (M + N), (charReal ((n : ℝ) * x) : ℂ) * a n‖ ^ 2)
      ≤ largeSieveBound N δ * (∑ n ∈ Finset.Icc (M + 1) (M + N), ‖a n‖ ^ 2) := by
  have hdual := largeSieveDual_wellSpaced M N hδ X hws
  exact (largeSieveDuality (s := X) (t := Finset.Icc (M + 1) (M + N))
    (A := fun x n => (charReal ((n : ℝ) * x) : ℂ)) (largeSieveBound_nonneg N hδ)).2 hdual a

end
end AnalyticNumberTheory.LargeSieve
end

section

namespace Erdos12Proof

theorem natural_large_sieve {κ : Type*} (S : Finset κ) (a : κ → ℝ)
    (δ : ℝ) (hδ : 0 < δ)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      δ ≤ dist (a i : UnitAddCircle) (a j : UnitAddCircle))
    (T : Finset ℕ) (N : ℕ) (hT : ∀ n ∈ T, 1 ≤ n ∧ n ≤ N) :
    (∑ i ∈ S, ‖∑ n ∈ T, unitExp ((n : ℝ) * a i)‖ ^ 2) ≤
      AnalyticNumberTheory.LargeSieve.largeSieveBound N δ * T.card := by
  classical
  let U := naturalIntegerSet T
  let I := Finset.Icc (1 : ℤ) (N : ℤ)
  let b : ℤ → ℂ := fun n => if n ∈ U then 1 else 0
  let X := S.image a
  have hUI : U ⊆ I := by
    intro n hn
    obtain ⟨m, hm, rfl⟩ := Finset.mem_map.mp hn
    apply Finset.mem_Icc.mpr
    change (1 : ℤ) ≤ (m : ℤ) ∧ (m : ℤ) ≤ N
    exact ⟨by exact_mod_cast (hT m hm).1, by exact_mod_cast (hT m hm).2⟩
  have hinj : Set.InjOn a S := by
    intro i hi j hj hij
    by_contra hne
    have h := hsep i hi j hj hne
    rw [hij, dist_self] at h
    linarith
  have hws : AnalyticNumberTheory.LargeSieve.wellSpacedReal X δ := by
    intro x hx y hy hxy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    have hij : i ≠ j := fun h => hxy (congrArg a h)
    rw [distToInt_eq_circle_norm, AddCircle.coe_sub, ← dist_eq_norm]
    exact hsep i hi j hj hij
  have hsum (x : ℝ) :
      (∑ n ∈ I, AnalyticNumberTheory.LargeSieve.charReal ((n : ℝ) * x) * b n) =
        ∑ n ∈ T, unitExp ((n : ℝ) * x) := by
    calc
      _ = ∑ n ∈ U, AnalyticNumberTheory.LargeSieve.charReal ((n : ℝ) * x) * b n := by
        symm
        apply Finset.sum_subset hUI
        intro n _ hn
        simp only [b, ite_eq_right hn, mul_zero]
      _ = ∑ n ∈ U, unitExp ((n : ℝ) * x) := by
        apply Finset.sum_congr rfl
        intro n hn
        simp only [b, ite_eq_left hn, mul_one, unitExp_eq_charReal]
      _ = _ := by
        simp only [U, naturalIntegerSet, Finset.sum_map, Function.Embedding.coeFn_mk, Int.cast_natCast]
  have henergy : (∑ n ∈ I, ‖b n‖ ^ 2) = (T.card : ℝ) := by
    calc
      _ = ∑ n ∈ U, ‖b n‖ ^ 2 := by
        symm
        apply Finset.sum_subset hUI
        intro n _ hn
        simp only [b, ite_eq_right hn, norm_zero, zero_pow (by decide : 2 ≠ 0)]
      _ = (U.card : ℝ) := by
        calc
          _ = ∑ _n ∈ U, (1 : ℝ) := by
            apply Finset.sum_congr rfl
            intro n hn
            simp only [b, ite_eq_left hn, norm_one, one_pow]
          _ = _ := by simp
      _ = _ := by simp only [U, naturalIntegerSet, Finset.card_map]
  have hraw := AnalyticNumberTheory.LargeSieve.largeSievePrimal_wellSpaced 0 N hδ X hws b
  simp only [zero_add] at hraw
  rw [henergy] at hraw
  have hsum' := fun x => hsum x
  dsimp only [I] at hsum'
  simp_rw [hsum'] at hraw
  change (∑ x ∈ S.image a, ‖∑ n ∈ T, unitExp ((n : ℝ) * x)‖ ^ 2) ≤ _ at hraw
  rw [Finset.sum_image hinj] at hraw
  exact hraw

end Erdos12Proof
end
