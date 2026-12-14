import Conjectures.Goldbach.IwaniecLaborde1981P2ShortIntervals9over20.Defs
import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.WholeRosser
import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.PresievedRosser
import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.SmallPrimeSieve
import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.RosserCost

open Finset BigOperators
open Dyadic2k.RI
open ErdosStraus.BrunHooley ErdosStraus.RoughEstimates

namespace IwaniecLaborde

noncomputable section

/-! ### 1. Multiplicative `1/n` density mass and convolutions -/

def natDivMass (D : ℕ) (f : ArithmeticFunction ℝ) : ℝ :=
  ∑ d ∈ Finset.Ioc 0 D, f d / (d : ℝ)

def natDivDensityProduct (P : Finset ℕ) : ℝ :=
  ∏ p ∈ P, (1 - 1 / (p : ℝ))

def allPrimesProdLt (z : ℕ) : ℝ :=
  ∏ p ∈ (Finset.range z).filter Nat.Prime, (1 - 1 / (p : ℝ))

lemma natDivDensityProduct_nonneg (P : Finset ℕ) (hP : ∀ p ∈ P, 1 ≤ p) :
    0 ≤ natDivDensityProduct P := by
  refine Finset.prod_nonneg fun p hp => ?_
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hP p hp
  exact sub_nonneg.mpr (div_le_one_of_le₀ hp1 (by positivity))

lemma natDivMass_add (D : ℕ) (f g : ArithmeticFunction ℝ) :
    natDivMass D (f + g) = natDivMass D f + natDivMass D g := by
  simp only [natDivMass, add_apply, add_div, Finset.sum_add_distrib]

lemma natDivMass_sub (D : ℕ) (f g : ArithmeticFunction ℝ) :
    natDivMass D (f - g) = natDivMass D f - natDivMass D g := by
  simp only [natDivMass, sub_apply, sub_div, Finset.sum_sub_distrib]

lemma natDivMass_eq_of_support {D₁ D₂ : ℕ} (hD : D₁ ≤ D₂) (f : ArithmeticFunction ℝ)
    (hf : ∀ d, D₁ < d → f d = 0) :
    natDivMass D₂ f = natDivMass D₁ f := by
  unfold natDivMass
  symm
  refine Finset.sum_subset (Finset.Ioc_subset_Ioc_right hD) ?_
  intro d hd hnot
  have hgt : D₁ < d := by
    have h1 := (Finset.mem_Ioc.mp hd).1
    by_contra hle; push Not at hle
    exact hnot (Finset.mem_Ioc.mpr ⟨h1, hle⟩)
  simp [hf d hgt]

lemma convolution_support_le {A B D : ℕ} (hD : A * B ≤ D)
    {f g : ArithmeticFunction ℝ}
    (hf : ∀ d, A < d → f d = 0) (hg : ∀ d, B < d → g d = 0) :
    ∀ n, D < n → (f * g) n = 0 := by
  intro n hn
  rw [convolution_apply]
  refine Finset.sum_eq_zero fun a ha => ?_
  by_contra hne
  have haA : a ≤ A := by
    by_contra hgt; push Not at hgt
    exact hne (by rw [hf a hgt, zero_mul])
  have hbB : n / a ≤ B := by
    by_contra hgt; push Not at hgt
    exact hne (by rw [hg (n / a) hgt, mul_zero])
  have heq : a * (n / a) = n := Nat.mul_div_cancel' (Nat.mem_divisors.mp ha).1
  have hle : n ≤ D := heq ▸ (Nat.mul_le_mul haA hbB).trans hD
  omega

lemma natDivMass_convolution {A B D : ℕ} (hD : A * B ≤ D)
    {f g : ArithmeticFunction ℝ}
    (hf : ∀ d, A < d → f d = 0) (hg : ∀ d, B < d → g d = 0) :
    natDivMass D (f * g) = natDivMass A f * natDivMass B g := by
  classical
  unfold natDivMass
  rw [Finset.sum_mul_sum]
  have hrhs : ∑ a ∈ Finset.Ioc 0 A, ∑ b ∈ Finset.Ioc 0 B, (f a / (a : ℝ)) * (g b / (b : ℝ)) =
      ∑ p ∈ Finset.Ioc 0 A ×ˢ Finset.Ioc 0 B, (f p.1 * g p.2) / ((p.1 * p.2 : ℕ) : ℝ) := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [Nat.cast_mul, div_mul_div_comm]
  rw [hrhs]
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := Finset.Ioc 0 A ×ˢ Finset.Ioc 0 B) (t := Finset.Ioc 0 D)
    (g := fun p : ℕ × ℕ => p.1 * p.2)
    (f := fun p : ℕ × ℕ => (f p.1 * g p.2) / ((p.1 * p.2 : ℕ) : ℝ))
    (fun p hp => by
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp
      obtain ⟨ha0, haA⟩ := Finset.mem_Ioc.mp ha
      obtain ⟨hb0, hbB⟩ := Finset.mem_Ioc.mp hb
      exact Finset.mem_Ioc.mpr ⟨Nat.mul_pos ha0 hb0, (Nat.mul_le_mul haA hbB).trans hD⟩)
  rw [← hfib]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn0 : 0 < n := (Finset.mem_Ioc.mp hn).1
  rw [convolution_apply, Finset.sum_div]
  have hsub : ∑ a ∈ n.divisors, f a * g (n / a) / (n : ℝ) =
      ∑ a ∈ n.divisors.filter (fun a => a ≤ A ∧ n / a ≤ B), f a * g (n / a) / (n : ℝ) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro a ha hnot
    simp only [Finset.mem_filter, not_and] at hnot
    by_cases haA : a ≤ A
    · have hbB : B < n / a := Nat.lt_of_not_ge (hnot ha haA)
      simp [hg (n / a) hbB]
    · have haGt : A < a := Nat.lt_of_not_ge haA
      simp [hf a haGt]
  rw [hsub]
  refine Finset.sum_bij (fun a _ => (a, n / a)) ?_ ?_ ?_ ?_
  · intro a ha
    obtain ⟨hdiv, haA, hbB⟩ := Finset.mem_filter.mp ha
    have han := (Nat.mem_divisors.mp hdiv).1
    have ha0 : 0 < a := Nat.pos_of_dvd_of_pos han hn0
    have heq : a * (n / a) = n := Nat.mul_div_cancel' han
    have hb0 : 0 < n / a := Nat.div_pos (Nat.le_of_dvd hn0 han) ha0
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_Ioc.mpr ⟨ha0, haA⟩, Finset.mem_Ioc.mpr ⟨hb0, hbB⟩⟩, heq⟩
  · intro a₁ _ a₂ _ h
    exact congrArg Prod.fst h
  · intro p hp
    obtain ⟨hmem, heq⟩ := Finset.mem_filter.mp hp
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hmem
    obtain ⟨ha0, haA⟩ := Finset.mem_Ioc.mp ha
    obtain ⟨hb0, hbB⟩ := Finset.mem_Ioc.mp hb
    refine ⟨p.1, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨⟨p.2, heq.symm⟩, hn0.ne'⟩, haA, ?_⟩, ?_⟩
    · rw [← heq, Nat.mul_div_cancel_left p.2 ha0]; exact hbB
    · ext
      · rfl
      · dsimp; rw [← heq, Nat.mul_div_cancel_left p.2 ha0]
  · intro a ha
    have han := (Nat.mem_divisors.mp (Finset.mem_filter.mp ha).1).1
    dsimp; rw [Nat.mul_div_cancel' han]

/-! ### 2. Even filter `p = 2` and prime set partition -/

def evenFilter : ArithmeticFunction ℝ :=
  ⟨fun n => if n = 1 then 1 else if n = 2 then -1 else 0, by simp⟩

lemma evenFilter_support (n : ℕ) (hn : 2 < n) : evenFilter n = 0 := by
  change (if n = 1 then (1 : ℝ) else if n = 2 then -1 else 0) = 0
  have h1 : n ≠ 1 := by omega
  have h2 : n ≠ 2 := by omega
  simp [h1, h2]

lemma evenFilter_abs_le_one (n : ℕ) : |evenFilter n| ≤ 1 := by
  change |if n = 1 then (1 : ℝ) else if n = 2 then -1 else 0| ≤ 1
  split_ifs <;> norm_num

lemma evenFilter_primeSupport : HasPrimeSupport {2} evenFilter := by
  intro n hn p hp
  have hle : n = 1 ∨ n = 2 := by
    by_contra h
    push Not at h
    exact hn (by change (if n = 1 then (1 : ℝ) else if n = 2 then -1 else 0) = 0; simp [h.1, h.2])
  rcases hle with rfl | rfl
  · simp at hp
  · have hpf : (2 : ℕ).primeFactors = {2} := Nat.prime_two.primeFactors
    rwa [hpf] at hp

lemma evenFilter_divisorSum {m : ℕ} (hm : m ≠ 0) :
    divisorSum evenFilter m = sieveSetIndicator {2} m := by
  unfold divisorSum sieveSetIndicator
  have h1mem : 1 ∈ m.divisors := Nat.mem_divisors.mpr ⟨one_dvd m, hm⟩
  by_cases h2 : 2 ∣ m
  · have h2mem : 2 ∈ m.divisors := Nat.mem_divisors.mpr ⟨h2, hm⟩
    have hsub : ({1, 2} : Finset ℕ) ⊆ m.divisors := by
      intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl <;> assumption
    have hsum : ∑ d ∈ m.divisors, evenFilter d = ∑ d ∈ ({1, 2} : Finset ℕ), evenFilter d := by
      symm
      refine Finset.sum_subset hsub ?_
      intro d _ hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      change (if d = 1 then (1 : ℝ) else if d = 2 then -1 else 0) = 0
      simp [hnot.1, hnot.2]
    rw [hsum, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
    have hfail : ¬ ∀ p ∈ ({2} : Finset ℕ), ¬ p ∣ m := fun h => h 2 (Finset.mem_singleton_self 2) h2
    rw [ite_eq_right hfail]
    change (1 : ℝ) + (-1 : ℝ) = 0
    ring
  · have hsub : ({1} : Finset ℕ) ⊆ m.divisors := Finset.singleton_subset_iff.mpr h1mem
    have hsum : ∑ d ∈ m.divisors, evenFilter d = ∑ d ∈ ({1} : Finset ℕ), evenFilter d := by
      symm
      refine Finset.sum_subset hsub ?_
      intro d hd hnot
      have hd1 : d ≠ 1 := by simpa using hnot
      have hd2 : d ≠ 2 := fun heq => h2 (heq ▸ (Nat.mem_divisors.mp hd).1)
      change (if d = 1 then (1 : ℝ) else if d = 2 then -1 else 0) = 0
      simp [hd1, hd2]
    rw [hsum, Finset.sum_singleton]
    have hok : ∀ p ∈ ({2} : Finset ℕ), ¬ p ∣ m := by
      intro p hp; rw [Finset.mem_singleton.mp hp]; exact h2
    rw [ite_eq_left hok]
    change (1 : ℝ) = 1
    rfl

lemma evenFilter_natDivMass {U : ℕ} (hU : 2 ≤ U) :
    natDivMass U evenFilter = 1 / 2 := by
  unfold natDivMass
  have hsub : ({1, 2} : Finset ℕ) ⊆ Finset.Ioc 0 U := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl <;> exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
  have hsum : ∑ d ∈ Finset.Ioc 0 U, evenFilter d / (d : ℝ) =
      ∑ d ∈ ({1, 2} : Finset ℕ), evenFilter d / (d : ℝ) := by
    symm
    refine Finset.sum_subset hsub ?_
    intro d _ hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    have : evenFilter d = 0 := by
      change (if d = 1 then (1 : ℝ) else if d = 2 then -1 else 0) = 0
      simp [hnot.1, hnot.2]
    simp [this]
  rw [hsum, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
  change (1 : ℝ) / ((1 : ℕ) : ℝ) + (-1 : ℝ) / ((2 : ℕ) : ℝ) = 1 / 2
  norm_num

def largeOddPrimes (z₀ z : ℕ) : Finset ℕ :=
  (Finset.range z).filter (fun p => p.Prime ∧ Odd p ∧ z₀ < p)

lemma largeOddPrimes_mem {z₀ z p : ℕ} (hp : p ∈ largeOddPrimes z₀ z) :
    p.Prime ∧ Odd p ∧ 2 < p ∧ z₀ < p ∧ p < z := by
  obtain ⟨hr, hpr, hodd, hgt⟩ := Finset.mem_filter.mp hp
  have hp2 : 2 < p := by
    have h2 := hpr.two_le
    rcases eq_or_lt_of_le h2 with rfl | hlt
    · exact ((by decide : ¬ Odd (2 : ℕ)) hodd).elim
    · exact hlt
  exact ⟨hpr, hodd, hp2, hgt, Finset.mem_range.mp hr⟩

lemma disjoint_oddPrimesUpTo_largeOddPrimes (z₀ z : ℕ) :
    Disjoint (oddPrimesUpTo z₀) (largeOddPrimes z₀ z) := by
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  have hle : p ≤ z₀ := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hp1).1)
  have hgt : z₀ < p := (largeOddPrimes_mem hp2).2.2.2.1
  omega

lemma disjoint_two_oddPrimes (z₀ z : ℕ) :
    Disjoint ({2} : Finset ℕ) (oddPrimesUpTo z₀ ∪ largeOddPrimes z₀ z) := by
  rw [Finset.disjoint_singleton_left]
  intro h
  rcases Finset.mem_union.mp h with h1 | h2
  · exact (by decide : ¬ Odd (2 : ℕ)) (Finset.mem_filter.mp h1).2.2
  · exact (by decide : ¬ Odd (2 : ℕ)) (largeOddPrimes_mem h2).2.1

lemma prime_partition_union {z₀ z : ℕ} (hz : 3 ≤ z) (hzz : z₀ < z) :
    ({2} : Finset ℕ) ∪ (oddPrimesUpTo z₀ ∪ largeOddPrimes z₀ z) =
      (Finset.range z).filter Nat.Prime := by
  ext p
  simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, Finset.mem_range,
    oddPrimesUpTo, largeOddPrimes]
  constructor
  · rintro (rfl | ⟨⟨h1, h2, _⟩ | ⟨h1, h2, _, _⟩⟩)
    · exact ⟨by omega, Nat.prime_two⟩
    · exact ⟨by omega, h2⟩
    · exact ⟨h1, h2⟩
  · rintro ⟨hpz, hpr⟩
    rcases hpr.eq_two_or_odd with rfl | hodd
    · exact Or.inl rfl
    · have ho : Odd p := Nat.odd_iff.mpr hodd
      by_cases hle : p ≤ z₀
      · exact Or.inr (Or.inl ⟨by omega, hpr, ho⟩)
      · exact Or.inr (Or.inr ⟨hpz, hpr, ho, by omega⟩)

lemma sieveSetIndicator_range_primes_eq_coprime (z m : ℕ) :
    sieveSetIndicator ((Finset.range z).filter Nat.Prime) m =
      if Nat.Coprime m (primorial z) then 1 else 0 := by
  unfold sieveSetIndicator
  have hiff : (∀ p ∈ (Finset.range z).filter Nat.Prime, ¬ p ∣ m) ↔
      Nat.Coprime m (primorial z) := by
    rw [coprime_primorial_iff]
    constructor
    · intro h p hp hpm
      by_contra hlt; push Not at hlt
      exact h p (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hp⟩) hpm
    · intro h p hp hpm
      obtain ⟨hr, hpr⟩ := Finset.mem_filter.mp hp
      exact (not_le_of_gt (Finset.mem_range.mp hr)) (h p hpr hpm)
  by_cases hc : Nat.Coprime m (primorial z)
  · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc]
  · rw [ite_eq_right (fun h => hc (hiff.mp h)), ite_eq_right hc]

lemma allPrimesProdLt_eq_split {z₀ z : ℕ} (hz : 3 ≤ z) (hzz : z₀ < z) :
    (1 / 2 : ℝ) * (natDivDensityProduct (oddPrimesUpTo z₀) *
      natDivDensityProduct (largeOddPrimes z₀ z)) = allPrimesProdLt z := by
  unfold natDivDensityProduct allPrimesProdLt
  rw [← Finset.prod_union (disjoint_oddPrimesUpTo_largeOddPrimes z₀ z)]
  have h2 : (1 / 2 : ℝ) = ∏ p ∈ ({2} : Finset ℕ), (1 - 1 / (p : ℝ)) := by norm_num
  rw [h2, ← Finset.prod_union (disjoint_two_oddPrimes z₀ z), prime_partition_union hz hzz]

/-! ### 3. Small-prime Brun weights for `1/p` density -/

private lemma sum_brunBlockWeight_local {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ι → Finset ℕ) (k : ι → ℕ) (S : Finset ℕ) (a : ℕ → ℝ)
    (hS : ∀ n ∈ S, n ≠ 0) :
    ∑ n ∈ S, brunBlockWeight P k n * a n =
      ∑ f ∈ choices P k, if selectedProduct f ∈ S then sign f * a (selectedProduct f) else 0 := by
  classical
  calc
    _ = ∑ n ∈ S, ∑ f ∈ choices P k, (if selectedProduct f = n then sign f else 0) * a n := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have hne := hS n hn
      have happ : brunBlockWeight P k n =
          ∑ f ∈ choices P k, if selectedProduct f = n then sign f else 0 := by
        simp [brunBlockWeight, hne]
      rw [happ, Finset.sum_mul]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun f _ => ?_
      by_cases h : selectedProduct f ∈ S
      · rw [Finset.sum_eq_single_of_mem _ h, ite_eq_left h, ite_eq_left rfl]
        intro n _ hne
        simp [Ne.symm hne]
      · rw [ite_eq_right h]
        refine Finset.sum_eq_zero fun n hn => ?_
        have hne : selectedProduct f ≠ n := fun e => h (e ▸ hn)
        simp [hne]

lemma brunBlockWeight_natDivMass {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ι → Finset ℕ) (k : ι → ℕ) (hP : ∀ j p, p ∈ P j → p.Prime ∧ Odd p)
    (hdisj : Pairwise (fun j k => Disjoint (P j) (P k))) (U : ℕ) (B : ι → ℝ)
    (hB : ∀ j, 1 ≤ B j) (hbound : ∀ j p, p ∈ P j → (p : ℝ) ≤ B j)
    (hbudget : (∏ j, B j ^ k j) ≤ U) :
    natDivMass U (brunBlockWeight P k) = FareyBrun.box P (fun p => 1 / (p : ℝ)) k := by
  classical
  have hsum := sum_brunBlockWeight_local P k (Finset.Ioc 0 U) (fun n => 1 / (n : ℝ))
    (fun n hn => (Finset.mem_Ioc.mp hn).1.ne')
  simp only [mul_one_div] at hsum
  rw [natDivMass, hsum, FareyBrun.box, prod_truncation_eq_sum_choices]
  refine Finset.sum_congr rfl fun f hf => ?_
  have hmem : selectedProduct f ∈ Finset.Ioc 0 U := Finset.mem_Ioc.mpr
    ⟨selectedProduct_pos (fun j p hp => (hP j p hp).1) hf,
      by exact_mod_cast (selectedProduct_le_block_budget P hdisj k B hB hbound hf).trans hbudget⟩
  rw [ite_eq_left hmem]
  have hdis' : (↑(Finset.univ : Finset ι) : Set ι).PairwiseDisjoint f := by
    intro j _ k' _ hjk
    exact Finset.disjoint_left.mpr fun p hpj hpk =>
      Finset.disjoint_left.mp (hdisj hjk) ((mem_choices.mp hf j).1 hpj) ((mem_choices.mp hf k').1 hpk)
  have hmass : (1 : ℝ) / (selectedProduct f : ℝ) = ∏ j, ∏ p ∈ f j, 1 / (p : ℝ) := by
    calc
      (1 : ℝ) / (selectedProduct f : ℝ) = ∏ p ∈ selected f, 1 / (p : ℝ) := by
        unfold selectedProduct
        rw [Nat.cast_prod, one_div, ← Finset.prod_inv_distrib]
        simp_rw [one_div]
      _ = _ := Finset.prod_biUnion hdis'
  rw [← mul_one_div, hmass]

private lemma block_budget_mono_local {ι : Type*} [Fintype ι] (B : ι → ℝ) (hB : ∀ j, 1 ≤ B j)
    {k l : ι → ℕ} (h : ∀ j, k j ≤ l j) : (∏ j, B j ^ k j) ≤ ∏ j, B j ^ l j :=
  Finset.prod_le_prod₀ (fun j _ => pow_nonneg ((zero_le_one : (0 : ℝ) ≤ 1).trans (hB j)) _)
    (fun j _ => pow_le_pow_right₀ (hB j) (h j))

private lemma update_budget_le_local {ι : Type*} [DecidableEq ι] (k : ι → ℕ) (j i : ι) :
    Function.update k j (k j + 1) i ≤ k i + 1 := by
  by_cases h : i = j
  · subst i; simp
  · simp [Function.update_of_ne h]

lemma brunWeights_natDiv_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ι → Finset ℕ) (r : ι → ℕ) (hP : ∀ j p, p ∈ P j → p.Prime ∧ Odd p)
    (hdisj : Pairwise (fun j k => Disjoint (P j) (P k))) (U : ℕ) (B : ι → ℝ)
    (hB : ∀ j, 1 ≤ B j) (hbound : ∀ j p, p ∈ P j → (p : ℝ) ≤ B j)
    (hbudget : (∏ j, B j ^ (2 * r j + 1)) ≤ U) (e : ℝ)
    (htail : let w := fun p : ℕ => 1 / (p : ℝ);
      (∑ j, ((∑ p ∈ P j, w p) ^ (2 * r j + 1) / ((2 * r j + 1).factorial : ℝ)) /
        (∏ p ∈ P j, (1 - w p))) ≤ e) :
    let V := ∏ j, ∏ p ∈ P j, (1 - 1 / (p : ℝ))
    V * (1 - e * Real.exp e) ≤ natDivMass U (brunLowerWeight P r) ∧
      natDivMass U (brunUpperWeight P r) ≤ V * Real.exp e ∧
      V ≤ natDivMass U (brunUpperWeight P r) ∧
      natDivMass U (brunLowerWeight P r) ≤ natDivMass U (brunUpperWeight P r) := by
  let k := fun j => 2 * r j
  let w := fun p : ℕ => 1 / (p : ℝ)
  have hw (j : ι) (p : ℕ) (hp : p ∈ P j) : 0 ≤ w p ∧ w p < 1 := by
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (hP j p hp).1.one_lt
    exact ⟨by positivity, (div_lt_one (by linarith)).mpr hp1⟩
  have hbase := brunBlockWeight_natDivMass P k hP hdisj U B hB hbound
    ((block_budget_mono_local B hB (fun j => Nat.le_succ (k j))).trans hbudget)
  have hstep (j : ι) := brunBlockWeight_natDivMass P (Function.update k j (k j + 1)) hP hdisj U B hB hbound
    ((block_budget_mono_local B hB (update_budget_le_local k j)).trans hbudget)
  have hLower : natDivMass U (brunLowerWeight P r) = FareyBrun.lower P w r := by
    change (∑ d ∈ Finset.Ioc 0 U, (brunBlockWeight P k d - ∑ j,
      (brunBlockWeight P k d - brunBlockWeight P (Function.update k j (k j + 1)) d)) / (d : ℝ)) = _
    simp_rw [sub_div, Finset.sum_div]
    rw [Finset.sum_sub_distrib, Finset.sum_comm]
    simp_rw [sub_div]
    have hs : (∑ j, ∑ d ∈ Finset.Ioc 0 U,
        (brunBlockWeight P k d / (d : ℝ) - brunBlockWeight P (Function.update k j (k j + 1)) d / (d : ℝ))) =
        ∑ j, (natDivMass U (brunBlockWeight P k) -
          natDivMass U (brunBlockWeight P (Function.update k j (k j + 1)))) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_sub_distrib _ _
    rw [hs]
    change natDivMass U (brunBlockWeight P k) - ∑ j,
      (natDivMass U (brunBlockWeight P k) -
        natDivMass U (brunBlockWeight P (Function.update k j (k j + 1)))) = _
    simp only [hbase, hstep, FareyBrun.lower, k, w]
  have hUpper : natDivMass U (brunUpperWeight P r) = FareyBrun.box P w k := hbase
  rw [hLower, hUpper]
  have hprod (j : ι) : 0 ≤ ∏ p ∈ P j, (1 - w p) :=
    Finset.prod_nonneg fun p hp => sub_nonneg.mpr (hw j p hp).2.le
  have hloc (j : ι) : (∏ p ∈ P j, (1 - w p)) ≤ truncation (P j) w (2 * r j) := by
    simpa [pow_mul, sub_nonneg] using
      (bonferroni (P j) w (fun p hp => ⟨(hw j p hp).1, (hw j p hp).2.le⟩) (2 * r j)).1
  refine ⟨FareyBrun.lower_model P r w hw e htail, ?_, ?_, ?_⟩
  · exact (product_truncation_upper P w hw r).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr htail) (Finset.prod_nonneg fun j _ => hprod j))
  · exact Finset.prod_le_prod₀ (fun j _ => hprod j) (fun j _ => hloc j)
  · rw [FareyBrun.lower_as_error]
    exact sub_le_self _ (Finset.sum_nonneg fun j _ => mul_nonneg
      (elementary_nonneg _ _ (fun p hp => (hw j p hp).1) _)
      (Finset.prod_nonneg fun i _ => (hprod i).trans (hloc i)))

theorem exists_natDiv_smallPrime_sieve_weights (e : ℝ) (he : 0 < e) :
    ∃ M : ℕ, 0 < M ∧ ∀ (z U : ℕ), 2 ≤ z → z ^ M ≤ U →
      ∃ lower upper : ArithmeticFunction ℝ,
        (∀ n, ¬ (Odd n ∧ n ≤ U) → lower n = 0 ∧ upper n = 0) ∧
        (∀ n, |lower n| ≤ 1 ∧ |upper n| ≤ 1) ∧
        HasPrimeSupport (oddPrimesUpTo z) lower ∧
        HasPrimeSupport (oddPrimesUpTo z) upper ∧
        (∀ m, m ≠ 0 → divisorSum lower m ≤ sieveSetIndicator (oddPrimesUpTo z) m ∧
          sieveSetIndicator (oddPrimesUpTo z) m ≤ divisorSum upper m) ∧
        let V := natDivDensityProduct (oddPrimesUpTo z)
        V * (1 - e * Real.exp e) ≤ natDivMass U lower ∧
          natDivMass U upper ≤ V * Real.exp e ∧ V ≤ natDivMass U upper ∧
          natDivMass U lower ≤ natDivMass U upper := by
  classical
  obtain ⟨C, hC, hDensity⟩ := primePresieveBlock_uniform_density
  obtain ⟨L, hL⟩ := brun_tail_arbitrarily_small C e hC he
  refine ⟨8 * (L + 1), by omega, ?_⟩
  intro z U hz hzU
  let P := primePresieveBlock z
  let r : Fin (FareyBrun.blockCount z) → ℕ := fun j => L + j.val
  let B : Fin (FareyBrun.blockCount z) → ℝ := fun j => FareyBrun.edge z j.val
  have hz1 : 1 ≤ z := by omega
  have hpr (j : Fin (FareyBrun.blockCount z)) (p : ℕ) (hp : p ∈ P j) : p.Prime ∧ Odd p :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
  have hd := primePresieveBlock_disjoint hz1
  have hcover := primePresieveBlock_cover hz
  have hB (j : Fin (FareyBrun.blockCount z)) : 1 ≤ B j := Real.one_le_exp_iff.mpr
    (div_nonneg (Real.log_natCast_nonneg z) (by positivity))
  have hBp (j : Fin (FareyBrun.blockCount z)) (p : ℕ) (hp : p ∈ P j) : (p : ℝ) ≤ B j :=
    (Finset.mem_filter.mp hp).2.2
  have hbudget : (∏ j, B j ^ (2 * r j + 1)) ≤ (U : ℝ) := by
    calc
      _ ≤ (z : ℝ) ^ (8 * ((L : ℝ) + 1)) :=
        brun_geometric_budget z (by exact_mod_cast hz1) L (FareyBrun.blockCount z)
      _ = ((z ^ (8 * (L + 1)) : ℕ) : ℝ) := by
        rw [Nat.cast_pow, ← Real.rpow_natCast]
        push_cast; rfl
      _ ≤ _ := by exact_mod_cast hzU
  have hDensityNat (j : Fin (FareyBrun.blockCount z)) :
      (∑ p ∈ P j, 1 / (p : ℝ)) ≤ C := by
    refine (Finset.sum_le_sum fun p hp => ?_).trans (hDensity z hz j)
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
      have hpr' := (hpr j p hp).1
      have hodd' := (hpr j p hp).2
      have h2 := hpr'.two_le
      have hne : p ≠ 2 := fun he => (by decide : ¬ Odd (2 : ℕ)) (he ▸ hodd')
      exact_mod_cast (show 3 ≤ p by omega)
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  have hTail := hL _ P (fun p => 1 / (p : ℝ))
    (fun j p hp => by
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hpr j p hp).1.two_le
      exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num) hp2⟩)
    hDensityNat
  refine ⟨brunLowerWeight P r, brunUpperWeight P r,
    brunWeights_supported P r hpr hd U B hB hBp hbudget, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    exact ⟨brunLowerWeight_abs_le_one P r (fun j p hp => (hpr j p hp).1) hd n,
      brunBlockWeight_abs_le_one P _ (fun j p hp => (hpr j p hp).1) hd n⟩
  · intro n hn p hp
    by_contra hnot
    exact hn (brunWeights_primeSupport P r (fun j p hp => (hpr j p hp).1) hp
      (fun h => hnot (hcover ▸ h))).1
  · intro n hn p hp
    by_contra hnot
    exact hn (brunWeights_primeSupport P r (fun j p hp => (hpr j p hp).1) hp
      (fun h => hnot (hcover ▸ h))).2
  · intro m hm
    have h := brunWeights_pointwise P r (fun j p hp => (hpr j p hp).1) hm
    have hI : (∀ j p, p ∈ P j → ¬ p ∣ m) ↔ ∀ p ∈ oddPrimesUpTo z, ¬ p ∣ m := by
      constructor
      · intro h p hp
        obtain ⟨j, _, hpj⟩ := Finset.mem_biUnion.mp (hcover.symm ▸ hp)
        exact h j p hpj
      · intro h j p hp
        exact h p (hcover ▸ Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hp⟩)
    unfold sieveSetIndicator
    split at h
    · rename_i hzero
      rw [ite_eq_left (hI.mp hzero)]; exact h
    · rename_i hzero
      rw [ite_eq_right (fun x => hzero (hI.mpr x))]; exact h
  · have h := brunWeights_natDiv_bounds P r hpr hd U B hB hBp hbudget e hTail
    have heq : (∏ j, ∏ p ∈ P j, (1 - 1 / (p : ℝ))) = natDivDensityProduct (oddPrimesUpTo z) := by
      unfold natDivDensityProduct
      rw [← Finset.prod_biUnion (fun i _ j _ hne => hd hne), hcover]
    simpa only [heq] using h

/-! ### 4. Bridging sieve weights to `siftSum`, `multSum`, `remA`, and `RealBilinearExpansion` -/

lemma sum_weight_mul_divisorSum_eq_main_add_rem
    (f : ℝ → ℝ) (Nmax M : ℕ) (mass : ℝ) (w : ArithmeticFunction ℝ)
    (hsupp : ∀ d, M < d → w d = 0) :
    ∑ m ∈ Finset.Icc 1 Nmax, f (m : ℝ) * divisorSum w m =
      mass * natDivMass M w + ∑ d ∈ Finset.Ioc 0 M, w d * remA f Nmax d mass := by
  have hswap : ∑ m ∈ Finset.Icc 1 Nmax, f (m : ℝ) * divisorSum w m =
      ∑ d ∈ Finset.Ioc 0 M, w d * multSum f Nmax d := by
    have hstep1 : ∀ m ∈ Finset.Icc 1 Nmax,
        f (m : ℝ) * divisorSum w m =
          ∑ d ∈ Finset.Ioc 0 M, if d ∣ m then w d * f (m : ℝ) else 0 := by
      intro m hm
      have hm0 : 0 < m := (Finset.mem_Icc.mp hm).1
      unfold divisorSum
      rw [Finset.mul_sum, ← Finset.sum_filter]
      have h1 : ∑ d ∈ m.divisors, f (m : ℝ) * w d =
          ∑ d ∈ m.divisors.filter (fun d => d ≤ M), f (m : ℝ) * w d := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) ?_
        intro d hd hnot
        have hgt : M < d := Nat.lt_of_not_ge (fun hle => hnot (Finset.mem_filter.mpr ⟨hd, hle⟩))
        simp [hsupp d hgt]
      rw [h1]
      refine Finset.sum_congr ?_ (fun _ _ => mul_comm _ _)
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨hdm, _⟩, hdM⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hdm hm0, hdM⟩, hdm⟩
      · rintro ⟨⟨_, hdM⟩, hdm⟩
        exact ⟨⟨hdm, hm0.ne'⟩, hdM⟩
    rw [Finset.sum_congr rfl hstep1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    unfold multSum
    rw [Finset.mul_sum, Finset.sum_filter]
  rw [hswap]
  have hdecomp : ∀ d ∈ Finset.Ioc 0 M,
      w d * multSum f Nmax d = mass * (w d / (d : ℝ)) + w d * remA f Nmax d mass := by
    intro d _
    unfold remA; ring
  rw [Finset.sum_congr rfl hdecomp, Finset.sum_add_distrib, ← Finset.mul_sum]
  rfl

lemma siftSum_mono_z {f : ℝ → ℝ} (hf : ∀ t, 0 ≤ f t) (Nmax d : ℕ) {z₁ z₂ : ℕ} (hz : z₁ ≤ z₂) :
    siftSum f Nmax d z₂ ≤ siftSum f Nmax d z₁ := by
  unfold siftSum
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun m _ _ => hf _)
  intro m hm
  obtain ⟨hmI, hdm, hcop⟩ := Finset.mem_filter.mp hm
  refine Finset.mem_filter.mpr ⟨hmI, hdm, ?_⟩
  rw [coprime_primorial_iff] at hcop ⊢
  intro p hp hpm
  exact hz.trans (hcop p hp hpm)

lemma siftSum_one_lower_of_weight
    {f : ℝ → ℝ} (hf : ∀ t, 0 ≤ f t) (Nmax M z : ℕ) (mass : ℝ)
    (w : ArithmeticFunction ℝ) (hsupp : ∀ d, M < d → w d = 0)
    (hpt : ∀ m, m ≠ 0 → divisorSum w m ≤ if Nat.Coprime m (primorial z) then 1 else 0) :
    mass * natDivMass M w + ∑ d ∈ Finset.Ioc 0 M, w d * remA f Nmax d mass ≤
      siftSum f Nmax 1 z := by
  rw [← sum_weight_mul_divisorSum_eq_main_add_rem f Nmax M mass w hsupp]
  unfold siftSum
  have hrhs : ∑ m ∈ (Finset.Icc 1 Nmax).filter (fun m => 1 ∣ m ∧ Nat.Coprime m (primorial z)),
      f (m : ℝ) = ∑ m ∈ Finset.Icc 1 Nmax,
        f (m : ℝ) * (if Nat.Coprime m (primorial z) then 1 else 0) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp
  rw [hrhs]
  refine Finset.sum_le_sum fun m hm => ?_
  have hm0 : m ≠ 0 := by have := (Finset.mem_Icc.mp hm).1; omega
  exact mul_le_mul_of_nonneg_left (hpt m hm0) (hf _)

def markBox (S : Finset ℕ) (w : ℕ → ℝ) : ArithmeticFunction ℝ :=
  ⟨fun d => if d ∈ S ∧ d ≠ 0 then w d else 0, by simp⟩

lemma markBox_support {S : Finset ℕ} {Pmax : ℕ} (hP : ∀ d ∈ S, d ≤ Pmax) (w : ℕ → ℝ) :
    ∀ n, Pmax < n → markBox S w n = 0 := by
  intro n hn
  change (if n ∈ S ∧ n ≠ 0 then w n else 0) = 0
  rw [ite_eq_right]
  rintro ⟨hmem, _⟩
  exact (not_le_of_gt hn) (hP n hmem)

lemma markBox_abs_le_one (S : Finset ℕ) {w : ℕ → ℝ} (hw : ∀ d ∈ S, 0 ≤ w d ∧ w d ≤ 1) (n : ℕ) :
    |markBox S w n| ≤ 1 := by
  change |if n ∈ S ∧ n ≠ 0 then w n else 0| ≤ 1
  split_ifs with h
  · rw [abs_of_nonneg (hw n h.1).1]; exact (hw n h.1).2
  · norm_num

lemma markBox_natDivMass {S : Finset ℕ} {Pmax : ℕ}
    (hS : ∀ d ∈ S, 1 ≤ d ∧ d ≤ Pmax) (w : ℕ → ℝ) :
    natDivMass Pmax (markBox S w) = ∑ d ∈ S, w d / (d : ℝ) := by
  unfold natDivMass
  have hsub : S ⊆ Finset.Ioc 0 Pmax := fun d hd =>
    Finset.mem_Ioc.mpr ⟨(hS d hd).1, (hS d hd).2⟩
  have hcongr : ∑ d ∈ S, w d / (d : ℝ) = ∑ d ∈ S, markBox S w d / (d : ℝ) := by
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd0 : d ≠ 0 := by have := (hS d hd).1; omega
    simp [markBox, hd, hd0]
  rw [hcongr]
  symm
  refine Finset.sum_subset hsub ?_
  intro d _ hnot
  have : markBox S w d = 0 := by simp [markBox, hnot]
  simp [this]

lemma siftSum_box_upper_of_weight
    {f : ℝ → ℝ} (hf : ∀ t, 0 ≤ f t) (Nmax Pmax Bu M zbin : ℕ) (mass : ℝ)
    (hPM : Pmax * Bu ≤ M)
    (S : Finset ℕ) (w : ℕ → ℝ)
    (hS : ∀ d ∈ S, 1 ≤ d ∧ d ≤ Pmax ∧ Nat.Coprime d (primorial zbin) ∧ 0 ≤ w d ∧ w d ≤ 1)
    (uW : ArithmeticFunction ℝ) (huSupp : ∀ d, Bu < d → uW d = 0)
    (huPrime : HasPrimeSupport ((Finset.range zbin).filter Nat.Prime) uW)
    (huPt : ∀ m, m ≠ 0 → (if Nat.Coprime m (primorial zbin) then 1 else 0) ≤ divisorSum uW m) :
    ∑ d ∈ S, w d * siftSum f Nmax d zbin ≤
      mass * ((∑ d ∈ S, w d / (d : ℝ)) * natDivMass Bu uW) +
        ∑ n ∈ Finset.Ioc 0 M, (markBox S w * uW) n * remA f Nmax n mass := by
  have hcop : ∀ a b : ℕ, markBox S w a ≠ 0 → uW b ≠ 0 → a.Coprime b := by
    intro a b ha hb
    have haS : a ∈ S := by
      by_contra hnot
      exact ha (by simp [markBox, hnot])
    have haCop := (hS a haS).2.2.1
    have hb0 : b ≠ 0 := fun h => hb (by simp [h])
    refine Nat.coprime_of_dvd fun p hp hpa hpb => ?_
    have hpMem : p ∈ (Finset.range zbin).filter Nat.Prime :=
      huPrime b hb (Nat.mem_primeFactors.mpr ⟨hp, hpb, hb0⟩)
    have hpLt : p < zbin := Finset.mem_range.mp (Finset.mem_filter.mp hpMem).1
    have hpPrim : p ∣ primorial zbin := (prime_dvd_primorial_iff hp).mpr hpLt
    exact hp.not_dvd_one (haCop.gcd_eq_one ▸ Nat.dvd_gcd hpa hpPrim)
  have hconvSupp := convolution_support_le hPM (markBox_support (fun d hd => (hS d hd).2.1) w) huSupp
  have hmassEq : natDivMass M (markBox S w * uW) =
      (∑ d ∈ S, w d / (d : ℝ)) * natDivMass Bu uW := by
    rw [natDivMass_convolution hPM (markBox_support (fun d hd => (hS d hd).2.1) w) huSupp,
      markBox_natDivMass (fun d hd => ⟨(hS d hd).1, (hS d hd).2.1⟩) w]
  rw [← hmassEq, ← sum_weight_mul_divisorSum_eq_main_add_rem f Nmax M mass _ hconvSupp]
  have hlhs : ∑ d ∈ S, w d * siftSum f Nmax d zbin =
      ∑ m ∈ Finset.Icc 1 Nmax, f (m : ℝ) *
        (divisorSum (markBox S w) m * (if Nat.Coprime m (primorial zbin) then 1 else 0)) := by
    have h1 : ∀ d ∈ S, w d * siftSum f Nmax d zbin =
        ∑ m ∈ Finset.Icc 1 Nmax,
          if d ∣ m ∧ Nat.Coprime m (primorial zbin) then w d * f (m : ℝ) else 0 := by
      intro d _
      unfold siftSum
      rw [Finset.mul_sum, Finset.sum_filter]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm0 : 0 < m := (Finset.mem_Icc.mp hm).1
    have hdivS : divisorSum (markBox S w) m = ∑ d ∈ S, if d ∣ m then w d else 0 := by
      unfold divisorSum
      have hsub1 : ∑ d ∈ m.divisors, markBox S w d =
          ∑ d ∈ m.divisors.filter (fun d => d ∈ S), w d := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun d hd => ?_
        have hd0 : d ≠ 0 := (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hm0).ne'
        simp [markBox, hd0]
      rw [hsub1, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨hdm, _⟩, hdS⟩; exact ⟨hdS, hdm⟩
      · rintro ⟨hdS, hdm⟩; exact ⟨⟨hdm, hm0.ne'⟩, hdS⟩
    rw [hdivS]
    by_cases hc : Nat.Coprime m (primorial zbin)
    · rw [ite_eq_left hc, mul_one, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      by_cases hdm : d ∣ m
      · rw [ite_eq_left ⟨hdm, hc⟩, ite_eq_left hdm]; ring
      · rw [ite_eq_right (fun h => hdm h.1), ite_eq_right hdm, mul_zero]
    · rw [ite_eq_right hc, mul_zero, mul_zero]
      exact Finset.sum_eq_zero fun d _ => ite_eq_right (fun h => hc h.2)
  rw [hlhs]
  refine Finset.sum_le_sum fun m hm => ?_
  have hm0 : m ≠ 0 := by have := (Finset.mem_Icc.mp hm).1; omega
  rw [divisorSum_convolution_of_coprime hcop hm0]
  have hmarkNN : 0 ≤ divisorSum (markBox S w) m := by
    unfold divisorSum
    refine Finset.sum_nonneg fun d _ => ?_
    change 0 ≤ if d ∈ S ∧ d ≠ 0 then w d else 0
    split_ifs with h
    · exact (hS d h.1).2.2.2.1
    · exact le_rfl
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (huPt m hm0) hmarkNN) (hf _)

/-! ### 5. `RealBilinearExpansion` for `evenFilter`-prefixed lower and upper Rosser weights -/

lemma evenFilter_presievedLower_real_expansion
    {k D U R A B : ℕ} {b : ℝ} (hb : 0 < b) (hD : 2 ≤ D) (hDN : D ≤ 2 ^ k)
    (hR : ⌈1 / b⌉₊ ≤ R)
    (Q : Finset ℕ) (hPr : ∀ p ∈ Q, p.Prime ∧ (((2 ^ k : ℕ) : ℝ) ^ b) ≤ p ∧ p ≤ 2 ^ k)
    (hhead : ∀ p ∈ Q, p ^ 2 ≤ D)
    (hlevel : (2 * U) * (2 ^ (R + 2) * D) ≤ A * B)
    (sL sU : ArithmeticFunction ℝ) (S : Finset ℕ) (hu : 2 * U ≤ A) (hB : 1 ≤ B)
    (hsL : ∀ n, U < n → sL n = 0) (hsU : ∀ n, U < n → sU n = 0)
    (hbL : ∀ n, |sL n| ≤ 1) (hbU : ∀ n, |sU n| ≤ 1) :
    RealBilinearExpansion S
      (↑(evenFilter * presievedLower sL sU (rosserArithmeticWeight Q D false)
        (rosserArithmeticWeight Q D true)) : ℕ → ℝ)
      A B (R + 2) (3 * ∑ r : Fin (R + 1), rosserExpansionCost (2 ^ k) r.val) := by
  let seedU := evenFilter * sU
  let seedL := evenFilter * sL
  have hsuppU : ∀ n, 2 * U < n → seedU n = 0 :=
    convolution_support_le le_rfl evenFilter_support hsU
  have hsuppL : ∀ n, 2 * U < n → seedL n = 0 :=
    convolution_support_le le_rfl evenFilter_support hsL
  have hbdU : ∀ n, |seedU n| ≤ (n.divisors.card : ℝ) ^ 1 := fun n =>
    convolution_abs_le_divisors_pow (J := 0) (K := 0)
      (fun d => by rw [pow_zero]; exact evenFilter_abs_le_one d)
      (fun d => by rw [pow_zero]; exact hbU d) n
  have hbdL : ∀ n, |seedL n| ≤ (n.divisors.card : ℝ) ^ 1 := fun n =>
    convolution_abs_le_divisors_pow (J := 0) (K := 0)
      (fun d => by rw [pow_zero]; exact evenFilter_abs_le_one d)
      (fun d => by rw [pow_zero]; exact hbL d) n
  have h1 := seeded_rosser_real_split hb hD hDN hR false Q hPr (fun _ => hhead)
    hlevel seedU S hu hB hsuppU hbdU
  have h2 := seeded_rosser_real_split hb hD hDN hR true Q hPr (by simp)
    hlevel seedL S hu hB hsuppL hbdL
  have h3 := seeded_rosser_real_split hb hD hDN hR true Q hPr (by simp)
    hlevel seedU S hu hB hsuppU hbdU
  have h := (h1.add h2).add (h3.scale (-1))
  have hJ : 1 + R + 1 = R + 2 := by omega
  rw [hJ] at h
  refine (h.cost_mono ?_).congr ?_
  · simp only [abs_neg, abs_one, one_mul]; ring_nf; exact le_rfl
  · intro n _
    change (evenFilter * (sU * rosserArithmeticWeight Q D false +
        (sL - sU) * rosserArithmeticWeight Q D true)) n = _
    rw [mul_add, sub_mul, mul_sub, ← mul_assoc, ← mul_assoc, ← mul_assoc]
    rw [add_apply, sub_apply]
    change (seedU * rosserArithmeticWeight Q D false) n +
      ((seedL * rosserArithmeticWeight Q D true) n -
        (seedU * rosserArithmeticWeight Q D true) n) = _
    ring

lemma box_evenFilter_presievedUpper_real_expansion
    {k D U Pmax R A B : ℕ} {b : ℝ} (hb : 0 < b) (hD : 2 ≤ D) (hDN : D ≤ 2 ^ k)
    (hR : ⌈1 / b⌉₊ ≤ R)
    (Q : Finset ℕ) (hPr : ∀ p ∈ Q, p.Prime ∧ (((2 ^ k : ℕ) : ℝ) ^ b) ≤ p ∧ p ≤ 2 ^ k)
    (hlevel : (Pmax * (2 * U)) * (2 ^ (R + 2) * D) ≤ A * B)
    (Sbox : Finset ℕ) (hSbox : ∀ d ∈ Sbox, d ≤ Pmax)
    (w : ℕ → ℝ) (hw : ∀ d ∈ Sbox, 0 ≤ w d ∧ w d ≤ 1)
    (sU : ArithmeticFunction ℝ) (S : Finset ℕ) (hu : Pmax * (2 * U) ≤ A) (hB : 1 ≤ B)
    (hsU : ∀ n, U < n → sU n = 0) (hbU : ∀ n, |sU n| ≤ 1) :
    RealBilinearExpansion S
      (↑(markBox Sbox w * (evenFilter * presievedUpper sU (rosserArithmeticWeight Q D true))) : ℕ → ℝ)
      A B (R + 3) (∑ r : Fin (R + 1), rosserExpansionCost (2 ^ k) r.val) := by
  let seed := markBox Sbox w * (evenFilter * sU)
  have hsuppEU : ∀ n, 2 * U < n → (evenFilter * sU) n = 0 :=
    convolution_support_le le_rfl evenFilter_support hsU
  have hsupp : ∀ n, Pmax * (2 * U) < n → seed n = 0 :=
    convolution_support_le le_rfl (markBox_support hSbox w) hsuppEU
  have hbdEU : ∀ n, |(evenFilter * sU) n| ≤ (n.divisors.card : ℝ) ^ 1 := fun n =>
    convolution_abs_le_divisors_pow (J := 0) (K := 0)
      (fun d => by rw [pow_zero]; exact evenFilter_abs_le_one d)
      (fun d => by rw [pow_zero]; exact hbU d) n
  have hbd : ∀ n, |seed n| ≤ (n.divisors.card : ℝ) ^ 2 := fun n =>
    convolution_abs_le_divisors_pow (J := 0) (K := 1)
      (fun d => by rw [pow_zero]; exact markBox_abs_le_one Sbox hw d) hbdEU n
  have h := seeded_rosser_real_split hb hD hDN hR true Q hPr (by simp)
    hlevel seed S hu hB hsupp hbd
  have hJ : 2 + R + 1 = R + 3 := by omega
  rw [hJ] at h
  refine h.congr ?_
  intro n _
  change (markBox Sbox w * (evenFilter * (sU * rosserArithmeticWeight Q D true))) n =
    ((markBox Sbox w * (evenFilter * sU)) * rosserArithmeticWeight Q D true) n
  simp only [mul_assoc]

end

end IwaniecLaborde
