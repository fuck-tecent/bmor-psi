import Mathlib
import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.Basic
import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.TypeIElementary
import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.TypeISmallD
import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.TypeIBeyondHalf
import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.TypeIBeyondHalfMain
import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.TypeIBeyondHalfAssemble

open scoped BigOperators Classical
open Finset Filter Topology MeasureTheory ArithmeticFunction

namespace FouvryIwaniec1997

noncomputable section

/-! ### Part 1: Congruence Mass `divMassCong` and Dyadic Large Sieve `L¹` Bound -/

/-- Congruence-decomposed weighted mass over all odd `l ≤ √X` and all roots `r^2 + 1 ≡ 0 (mod d)`. -/
def divMassCong (X d : ℕ) : ℝ :=
  ∑ r ∈ (Finset.range d).filter (fun r => (r ^ 2 + 1) % d = 0),
    ∑ l ∈ (Finset.Icc 1 (Nat.sqrt X)).filter (fun l => l % 2 = 1),
      vonMangoldt l *
        (((Finset.Icc 1 (Nat.sqrt (X - l ^ 2) / 2)).filter
          (fun k => k % d = (r * ((d + 1) / 2) * l) % d)).card : ℝ)

/-- Every `IsGoodModulus d` satisfies `rhoSqNegOne d ≤ (Nat.divisors d).card`. -/
lemma rhoSqNegOne_le_card_divisors {d : ℕ} (hd : IsGoodModulus d) :
    rhoSqNegOne d ≤ (Nat.divisors d).card := by
  rw [rhoSqNegOne_eq_two_pow hd, Nat.card_divisors (by have := hd.1; omega)]
  have h2le : 2 ^ d.primeFactors.card = ∏ _p ∈ d.primeFactors, 2 := by simp
  rw [h2le]
  refine Finset.prod_le_prod' fun p hp => ?_
  have hpos : 1 ≤ d.factorization p :=
    ((Nat.prime_of_mem_primeFactors hp).dvd_iff_one_le_factorization (by have := hd.1; omega)).1
      (Nat.dvd_of_mem_primeFactors hp)
  omega

/-- Pointwise comparison `0 ≤ divMassCong X d - divMass X d ≤ rho(d) * noncoprime(d)` for good `d`. -/
lemma divMassCong_sub_divMass_le (X d : ℕ) (hd : IsGoodModulus d) :
    0 ≤ divMassCong X d - divMass X d ∧
    divMassCong X d - divMass X d ≤ (rhoSqNegOne d : ℝ) *
      ∑ p ∈ ((oddEvenPairs X).filter (fun p => ¬ Nat.Coprime p.1 p.2)).filter
        (fun p => d ∣ p.1 ^ 2 + p.2 ^ 2), pairWeight p := by
  have hd_pos : 1 ≤ d := hd.1
  have hd_odd : d % 2 = 1 := isGoodModulus_odd hd
  have h2inv : 2 * ((d + 1) / 2) = d + 1 := by omega
  set R : Finset ℕ := (Finset.range d).filter (fun r => (r ^ 2 + 1) % d = 0)
  -- For any r ∈ R, l, k: k % d = (r * ((d+1)/2) * l) % d ↔ (2*k) % d = (r * l) % d
  have hmod_iff : ∀ r l k : ℕ, k % d = (r * ((d + 1) / 2) * l) % d ↔ (2 * k) % d = (r * l) % d := by
    intro r l k
    constructor
    · intro h
      have h1 : (2 * k) % d = (2 * (r * ((d + 1) / 2) * l)) % d := by
        rw [Nat.mul_mod, h, ← Nat.mul_mod]
      have h2 : 2 * (r * ((d + 1) / 2) * l) = r * l + d * (r * l) := by
        calc 2 * (r * ((d + 1) / 2) * l) = (2 * ((d + 1) / 2)) * (r * l) := by ring
          _ = (d + 1) * (r * l) := by rw [h2inv]
          _ = r * l + d * (r * l) := by ring
      rw [h1, h2, Nat.add_mul_mod_self_left]
    · intro h
      have h1 : (((d + 1) / 2) * (2 * k)) % d = (((d + 1) / 2) * (r * l)) % d := by
        rw [Nat.mul_mod, h, ← Nat.mul_mod]
      have h2 : ((d + 1) / 2) * (2 * k) = k + d * k := by
        calc ((d + 1) / 2) * (2 * k) = (2 * ((d + 1) / 2)) * k := by ring
          _ = (d + 1) * k := by rw [h2inv]
          _ = k + d * k := by ring
      have h3 : ((d + 1) / 2) * (r * l) = r * ((d + 1) / 2) * l := by ring
      rw [h2, Nat.add_mul_mod_self_left, h3] at h1
      exact h1
  -- Rewrite divMassCong X d as ∑_{r ∈ R} ∑_{p ∈ oddEvenPairs X, p.2 % d = (r * p.1) % d} pairWeight p
  have hcong_eq : divMassCong X d =
      ∑ r ∈ R, ∑ p ∈ (oddEvenPairs X).filter (fun p => p.2 % d = (r * p.1) % d), pairWeight p := by
    unfold divMassCong
    refine Finset.sum_congr rfl fun r _ => ?_
    let S := (oddEvenPairs X).filter (fun p => p.2 % d = (r * p.1) % d)
    have hfiber : ∑ p ∈ S, pairWeight p =
        ∑ l ∈ (Finset.Icc 1 (Nat.sqrt X)).filter (fun l => l % 2 = 1),
          ∑ p ∈ S.filter (fun p => p.1 = l), pairWeight p := by
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext p; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · intro hp
          have hmem := mem_oddEvenPairs.1 (Finset.mem_filter.1 hp).1
          refine ⟨p.1, ⟨⟨hmem.1, Nat.le_sqrt.2 (by nlinarith [hmem.2.2.2.2])⟩, hmem.2.2.1⟩, hp, rfl⟩
        · rintro ⟨_, _, hp, _⟩; exact hp
      · intro l1 _ l2 _ hne
        change Disjoint _ _; rw [Finset.disjoint_left]; intro p hp1 hp2
        exact hne ((Finset.mem_filter.1 hp1).2.symm.trans (Finset.mem_filter.1 hp2).2)
    rw [hfiber]
    refine Finset.sum_congr rfl fun l hl => ?_
    rcases Finset.mem_filter.1 hl with ⟨hlIcc, hlodd⟩
    rcases Finset.mem_Icc.1 hlIcc with ⟨hl1, hl_le⟩
    have hconst : ∑ p ∈ S.filter (fun p => p.1 = l), pairWeight p =
        vonMangoldt l * ((S.filter (fun p => p.1 = l)).card : ℝ) := by
      calc ∑ p ∈ S.filter (fun p => p.1 = l), pairWeight p
          = ∑ _p ∈ S.filter (fun p => p.1 = l), vonMangoldt l :=
            Finset.sum_congr rfl fun p hp => by simp [pairWeight, (Finset.mem_filter.1 hp).2]
        _ = ((S.filter (fun p => p.1 = l)).card : ℝ) * vonMangoldt l := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = vonMangoldt l * ((S.filter (fun p => p.1 = l)).card : ℝ) := mul_comm _ _
    rw [hconst]; congr 1
    have hcard : (S.filter (fun p => p.1 = l)).card =
        ((Finset.Icc 1 (Nat.sqrt (X - l ^ 2) / 2)).filter
          (fun k => k % d = (r * ((d + 1) / 2) * l) % d)).card := by
      refine Finset.card_bij (fun p _ => p.2 / 2) ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_filter.1 hp with ⟨hpS, rfl⟩
        rcases Finset.mem_filter.1 hpS with ⟨hpO, hpmod⟩
        rcases mem_oddEvenPairs.1 hpO with ⟨_, hm2, _, hmeven, hsq⟩
        have h2k : 2 * (p.2 / 2) = p.2 := by omega
        refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, ?_⟩, ?_⟩
        · have : p.2 ≤ Nat.sqrt (X - p.1 ^ 2) := Nat.le_sqrt.2 (by rw [← sq]; omega)
          omega
        · rw [hmod_iff, h2k]; exact hpmod
      · intro p1 hp1 p2 hp2 heq
        have h1 := (Finset.mem_filter.1 hp1).2
        have h2 := (Finset.mem_filter.1 hp2).2
        have he1 := (mem_oddEvenPairs.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hp1).1).1).2.2.2.1
        have he2 := (mem_oddEvenPairs.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hp2).1).1).2.2.2.1
        ext <;> omega
      · intro k hk
        rcases Finset.mem_filter.1 hk with ⟨hkIcc, hkmod⟩
        rcases Finset.mem_Icc.1 hkIcc with ⟨hk1, hk_le⟩
        have h2k_sq : (2 * k) ^ 2 ≤ X - l ^ 2 := by rw [sq]; exact Nat.le_sqrt.1 (by omega)
        have hl2_le : l ^ 2 ≤ X := by rw [sq]; exact Nat.le_sqrt.1 hl_le
        refine ⟨(l, 2 * k), Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨mem_oddEvenPairs.2
          ⟨hl1, by omega, hlodd, by omega, by show l ^ 2 + (2 * k) ^ 2 ≤ X; omega⟩, (hmod_iff r l k).1 hkmod⟩, rfl⟩, by omega⟩
    exact_mod_cast hcard.symm
  -- Split each r-sum into admissiblePairs (coprime) + noncoprime oddEvenPairs
  have hsplit_r : ∀ r ∈ R,
      (∑ p ∈ (oddEvenPairs X).filter (fun p => p.2 % d = (r * p.1) % d), pairWeight p) =
      (∑ p ∈ (admissiblePairs X).filter (fun p => p.2 % d = (r * p.1) % d), pairWeight p) +
      (∑ p ∈ ((oddEvenPairs X).filter (fun p => ¬ Nat.Coprime p.1 p.2)).filter
          (fun p => p.2 % d = (r * p.1) % d), pairWeight p) := by
    intro r _
    rw [← Finset.sum_union]
    · refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext p; simp only [Finset.mem_union, Finset.mem_filter, mem_oddEvenPairs, mem_admissiblePairs]
      tauto
    · rw [Finset.disjoint_left]; intro p hp1 hp2
      exact (Finset.mem_filter.1 (Finset.mem_filter.1 hp2).1).2
        (mem_admissiblePairs.1 (Finset.mem_filter.1 hp1).1).2.2.2.2.1
  -- Show ∑_{r ∈ R} ∑_{p ∈ admissiblePairs X, p.2 % d = (r * p.1) % d} pairWeight p = divMass X d!
  have hadm_eq : ∑ r ∈ R, ∑ p ∈ (admissiblePairs X).filter (fun p => p.2 % d = (r * p.1) % d), pairWeight p =
      divMass X d := by
    unfold divMass
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext p; simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · rintro ⟨r, hr, hp, hmod⟩
        refine ⟨hp, ?_⟩
        have hr_sq : (r ^ 2 + 1) % d = 0 := (Finset.mem_filter.1 hr).2
        have h1 : (p.1 ^ 2 + p.2 ^ 2) % d = (p.1 ^ 2 + (r * p.1) ^ 2) % d := by
          have hsq : p.2 ^ 2 % d = (r * p.1) ^ 2 % d := by rw [Nat.pow_mod, hmod, ← Nat.pow_mod]
          rw [Nat.add_mod, hsq, ← Nat.add_mod]
        have h2 : p.1 ^ 2 + (r * p.1) ^ 2 = p.1 ^ 2 * (r ^ 2 + 1) := by ring
        rw [Nat.dvd_iff_mod_eq_zero, h1, h2, Nat.mul_mod, hr_sq, mul_zero, Nat.zero_mod]
      · rintro ⟨hp, hdvd⟩
        -- Since Nat.Coprime p.1 p.2 and d ∣ p.1^2 + p.2^2, Nat.Coprime p.1 d!
        have hcop_lm : Nat.Coprime p.1 p.2 := (mem_admissiblePairs.1 hp).2.2.2.2.1
        have hcop_ld : Nat.Coprime p.1 d := by
          rw [Nat.coprime_iff_gcd_eq_one]
          by_contra hne
          obtain ⟨q, hq, hqg⟩ := Nat.exists_prime_and_dvd hne
          have hq1 : q ∣ p.1 := hqg.trans (Nat.gcd_dvd_left _ _)
          have hqd : q ∣ d := hqg.trans (Nat.gcd_dvd_right _ _)
          have hqsum : q ∣ p.1 ^ 2 + p.2 ^ 2 := hqd.trans hdvd
          have hq2sq : q ∣ p.2 ^ 2 := (Nat.dvd_add_right (dvd_pow hq1 (by norm_num))).1 hqsum
          have hq2 : q ∣ p.2 := hq.dvd_of_dvd_pow hq2sq
          have := hq.not_dvd_one
          exact this (hcop_lm ▸ Nat.dvd_gcd hq1 hq2)
        haveI : NeZero d := ⟨by omega⟩
        have hu : IsUnit (p.1 : ZMod d) := (ZMod.isUnit_iff_coprime p.1 d).2 hcop_ld
        let rZ : ZMod d := (p.2 : ZMod d) * (↑(hu.unit⁻¹) : ZMod d)
        let r : ℕ := rZ.val
        have hr_lt : r < d := rZ.val_lt
        have hr_cast : (r : ZMod d) = rZ := ZMod.natCast_zmod_val rZ
        have hrl : (r : ZMod d) * (p.1 : ZMod d) = (p.2 : ZMod d) := by
          have hu_inv : (↑(hu.unit⁻¹) : ZMod d) * (p.1 : ZMod d) = 1 := by
            have h := congrArg (Units.val (α := ZMod d)) (inv_mul_cancel hu.unit)
            simp only [Units.val_mul, Units.val_one, hu.unit_spec] at h; exact h
          rw [hr_cast]; dsimp only [rZ]
          rw [mul_assoc, hu_inv, mul_one]
        have hmod : p.2 % d = (r * p.1) % d := by
          have hcast : ((p.2 : ℕ) : ZMod d) = ((r * p.1 : ℕ) : ZMod d) := by
            push_cast; exact hrl.symm
          exact (ZMod.natCast_eq_natCast_iff' _ _ d).1 hcast
        have hsq0 : ((p.1 ^ 2 + p.2 ^ 2 : ℕ) : ZMod d) = 0 :=
          (ZMod.natCast_eq_zero_iff _ d).2 hdvd
        have hr_sqZ : (r : ZMod d) ^ 2 + 1 = 0 := by
          have hmul : (p.1 : ZMod d) ^ 2 * ((r : ZMod d) ^ 2 + 1) = 0 := by
            have : (p.1 : ZMod d) ^ 2 * ((r : ZMod d) ^ 2 + 1) =
                ((r : ZMod d) * (p.1 : ZMod d)) ^ 2 + (p.1 : ZMod d) ^ 2 := by ring
            rw [this, hrl, add_comm]
            simpa using hsq0
          have hu2 : IsUnit ((p.1 : ZMod d) ^ 2) := hu.pow 2
          exact hu2.mul_left_eq_zero.1 (by rwa [mul_comm])
        have hr_sq : (r ^ 2 + 1) % d = 0 := by
          rw [← Nat.dvd_iff_mod_eq_zero, ← ZMod.natCast_eq_zero_iff]
          simpa using hr_sqZ
        exact ⟨r, Finset.mem_filter.2 ⟨Finset.mem_range.2 hr_lt, hr_sq⟩, hp, hmod⟩
    · intro r1 hr1 r2 hr2 hne
      change Disjoint _ _; rw [Finset.disjoint_left]; intro p hp1 hp2
      rcases Finset.mem_filter.1 hp1 with ⟨hpadm, hmod1⟩
      rcases Finset.mem_filter.1 hp2 with ⟨_, hmod2⟩
      have hcop_lm : Nat.Coprime p.1 p.2 := (mem_admissiblePairs.1 hpadm).2.2.2.2.1
      have h1 : (p.1 ^ 2 + p.2 ^ 2) % d = 0 := by
        have hr_sq := (Finset.mem_filter.1 hr1).2
        have ha : (p.1 ^ 2 + p.2 ^ 2) % d = (p.1 ^ 2 * (r1 ^ 2 + 1)) % d := by
          have hsq : p.2 ^ 2 % d = (r1 * p.1) ^ 2 % d := by rw [Nat.pow_mod, hmod1, ← Nat.pow_mod]
          rw [show p.1 ^ 2 * (r1 ^ 2 + 1) = p.1 ^ 2 + (r1 * p.1) ^ 2 by ring,
            Nat.add_mod, hsq, ← Nat.add_mod]
        rw [ha, Nat.mul_mod, hr_sq, mul_zero, Nat.zero_mod]
      have hcop_ld : Nat.Coprime p.1 d := by
        rw [Nat.coprime_iff_gcd_eq_one]; by_contra hne'
        obtain ⟨q, hq, hqg⟩ := Nat.exists_prime_and_dvd hne'
        have hq1 : q ∣ p.1 := hqg.trans (Nat.gcd_dvd_left _ _)
        have hqd : q ∣ d := hqg.trans (Nat.gcd_dvd_right _ _)
        have hq2 : q ∣ p.2 := hq.dvd_of_dvd_pow
          ((Nat.dvd_add_right (dvd_pow hq1 (by norm_num))).1 (hqd.trans (Nat.dvd_of_mod_eq_zero h1)))
        exact hq.not_dvd_one (hcop_lm ▸ Nat.dvd_gcd hq1 hq2)
      haveI : NeZero d := ⟨by omega⟩
      have hu : IsUnit (p.1 : ZMod d) := (ZMod.isUnit_iff_coprime p.1 d).2 hcop_ld
      have heqZ : (r1 : ZMod d) * (p.1 : ZMod d) = (r2 : ZMod d) * (p.1 : ZMod d) := by
        have h12 : (r1 * p.1) % d = (r2 * p.1) % d := hmod1.symm.trans hmod2
        simpa using (ZMod.natCast_eq_natCast_iff' _ _ d).2 h12
      have hrZ : (r1 : ZMod d) = (r2 : ZMod d) := hu.mul_right_cancel heqZ
      have hr_mod : r1 % d = r2 % d := (ZMod.natCast_eq_natCast_iff' r1 r2 d).1 hrZ
      have hlt1 := Finset.mem_range.1 (Finset.mem_filter.1 hr1).1
      have hlt2 := Finset.mem_range.1 (Finset.mem_filter.1 hr2).1
      rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hr_mod
      exact hne hr_mod
  have hdiff_eq : divMassCong X d - divMass X d =
      ∑ r ∈ R, ∑ p ∈ ((oddEvenPairs X).filter (fun p => ¬ Nat.Coprime p.1 p.2)).filter
        (fun p => p.2 % d = (r * p.1) % d), pairWeight p := by
    rw [hcong_eq, Finset.sum_congr rfl hsplit_r, Finset.sum_add_distrib, hadm_eq]
    ring
  rw [hdiff_eq]
  constructor
  · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => pairWeight_nonneg _
  · calc ∑ r ∈ R, ∑ p ∈ ((oddEvenPairs X).filter (fun p => ¬ Nat.Coprime p.1 p.2)).filter
            (fun p => p.2 % d = (r * p.1) % d), pairWeight p
        ≤ ∑ _r ∈ R, ∑ p ∈ ((oddEvenPairs X).filter (fun p => ¬ Nat.Coprime p.1 p.2)).filter
            (fun p => d ∣ p.1 ^ 2 + p.2 ^ 2), pairWeight p := by
          refine Finset.sum_le_sum fun r hr => Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => pairWeight_nonneg _)
          intro p hp
          rcases Finset.mem_filter.1 hp with ⟨hpO, hmod⟩
          refine Finset.mem_filter.2 ⟨hpO, ?_⟩
          have hr_sq := (Finset.mem_filter.1 hr).2
          have ha : (p.1 ^ 2 + p.2 ^ 2) % d = (p.1 ^ 2 * (r ^ 2 + 1)) % d := by
            have hsq : p.2 ^ 2 % d = (r * p.1) ^ 2 % d := by rw [Nat.pow_mod, hmod, ← Nat.pow_mod]
            rw [show p.1 ^ 2 * (r ^ 2 + 1) = p.1 ^ 2 + (r * p.1) ^ 2 by ring,
              Nat.add_mod, hsq, ← Nat.add_mod]
          rw [Nat.dvd_iff_mod_eq_zero, ha, Nat.mul_mod, hr_sq, mul_zero, Nat.zero_mod]
      _ = (rhoSqNegOne d : ℝ) * ∑ p ∈ ((oddEvenPairs X).filter (fun p => ¬ Nat.Coprime p.1 p.2)).filter
            (fun p => d ∣ p.1 ^ 2 + p.2 ^ 2), pairWeight p := by
          rw [Finset.sum_const, nsmul_eq_mul]; rfl

/-- Sum of `|divMassCong X d - divMass X d|` over all good `d ≤ D` is `O(X^{6/10})`. -/
lemma divMassCong_sub_divMass_sum_le :
    ∃ C : ℝ, 0 < C ∧ ∀ X D : ℕ, 16 ≤ X → D ≤ X →
      ∑ d ∈ (Finset.Icc 1 D).filter IsGoodModulus, |divMassCong X d - divMass X d| ≤
        C * (X : ℝ) ^ (6 / 10 : ℝ) := by
  obtain ⟨Cd, hCd, hdiv⟩ := card_divisors_le_rpow (ε := 1 / 40) (by norm_num)
  -- (log X)^3 ≤ Klog * X^{1/20} for X ≥ 16
  have hev : ∃ K : ℝ, 1 ≤ K ∧ ∀ x : ℝ, 4 ≤ x → (Real.log x) ^ 3 ≤ K * x ^ (1 / 20 : ℝ) := by
    have hlim : Tendsto (fun x : ℝ => (Real.log x) ^ 3 / x ^ (1 / 20 : ℝ)) atTop (nhds 0) := by
      have h1 : Tendsto (fun u : ℝ => (20 * u) ^ 3 * Real.exp (-u)) atTop (nhds 0) := by
        have : (fun u : ℝ => (20 * u) ^ 3 * Real.exp (-u)) = fun u => 8000 * (u ^ 3 * Real.exp (-u)) := by
          ext u; ring
        rw [this]; simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).const_mul 8000
      have h2 := h1.comp ((tendsto_const_mul_atTop_of_pos (by norm_num : (0 : ℝ) < 1 / 20)).2 Real.tendsto_log_atTop)
      refine h2.congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      simp only [Function.comp_apply]
      have hx0 : 0 < x := by linarith
      rw [show (20 : ℝ) * (1 / 20 * Real.log x) = Real.log x by ring,
        show -(1 / 20 * Real.log x) = Real.log x * (-(1 / 20 : ℝ)) by ring,
        ← Real.rpow_def_of_pos hx0, Real.rpow_neg hx0.le, ← div_eq_mul_inv]
    obtain ⟨x0, hx0⟩ := Filter.eventually_atTop.1 (hlim.eventually (gt_mem_nhds zero_lt_one))
    let M0 : ℝ := max x0 4
    refine ⟨max 1 ((Real.log M0) ^ 3), le_max_left _ _, fun x hx => ?_⟩
    by_cases hle : x ≤ M0
    · have h1 : (Real.log x) ^ 3 ≤ (Real.log M0) ^ 3 :=
        pow_le_pow_left₀ (Real.log_nonneg (by linarith)) (Real.log_le_log (by linarith) hle) 3
      have hx1 : (1 : ℝ) ≤ x ^ (1 / 20 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
      have hK : (Real.log M0) ^ 3 ≤ max 1 ((Real.log M0) ^ 3) := le_max_right _ _
      nlinarith [le_max_left (1 : ℝ) ((Real.log M0) ^ 3)]
    · push Not at hle
      have hx_ge : x0 ≤ x := le_trans (le_max_left _ _) hle.le
      have hlt : (Real.log x) ^ 3 / x ^ (1 / 20 : ℝ) < 1 := hx0 x hx_ge
      have hdiv' := (div_lt_iff₀ (Real.rpow_pos_of_pos (by linarith) _)).1 hlt
      nlinarith [le_max_left (1 : ℝ) ((Real.log M0) ^ 3), Real.rpow_pos_of_pos (show 0 < x by linarith) (1 / 20 : ℝ)]
  obtain ⟨K, hK, hlogK⟩ := hev
  refine ⟨8 * Cd ^ 2 * K, by positivity, fun X D hX _ => ?_⟩
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  set NC := (oddEvenPairs X).filter (fun p => ¬ Nat.Coprime p.1 p.2)
  have hstep1 : ∑ d ∈ (Finset.Icc 1 D).filter IsGoodModulus, |divMassCong X d - divMass X d| ≤
      ∑ d ∈ (Finset.Icc 1 D).filter IsGoodModulus,
        (rhoSqNegOne d : ℝ) * ∑ p ∈ NC.filter (fun p => d ∣ p.1 ^ 2 + p.2 ^ 2), pairWeight p := by
    refine Finset.sum_le_sum fun d hd => ?_
    have h := divMassCong_sub_divMass_le X d (Finset.mem_filter.1 hd).2
    rw [abs_of_nonneg h.1]; exact h.2
  have hswap : ∑ d ∈ (Finset.Icc 1 D).filter IsGoodModulus,
        (rhoSqNegOne d : ℝ) * ∑ p ∈ NC.filter (fun p => d ∣ p.1 ^ 2 + p.2 ^ 2), pairWeight p ≤
      ∑ p ∈ NC, pairWeight p * (((Nat.divisors (p.1 ^ 2 + p.2 ^ 2)).card : ℝ) ^ 2) := by
    set G : Finset ℕ := (Finset.Icc 1 D).filter IsGoodModulus
    have hrw : ∑ d ∈ G,
          (rhoSqNegOne d : ℝ) * ∑ p ∈ NC.filter (fun p => d ∣ p.1 ^ 2 + p.2 ^ 2), pairWeight p =
        ∑ p ∈ NC, pairWeight p *
          ∑ d ∈ G.filter (fun d => d ∣ p.1 ^ 2 + p.2 ^ 2),
            (rhoSqNegOne d : ℝ) := by
      calc _ = ∑ d ∈ G,
              ∑ p ∈ NC, if d ∣ p.1 ^ 2 + p.2 ^ 2 then (rhoSqNegOne d : ℝ) * pairWeight p else 0 := by
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [Finset.sum_filter, Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => by split_ifs <;> ring
        _ = ∑ p ∈ NC, ∑ d ∈ G,
              if d ∣ p.1 ^ 2 + p.2 ^ 2 then (rhoSqNegOne d : ℝ) * pairWeight p else 0 := Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.mul_sum, Finset.sum_filter (s := G)]
            refine Finset.sum_congr rfl fun d _ => by split_ifs <;> ring
    rw [hrw]
    refine Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ?_ (pairWeight_nonneg p)
    have hmem := mem_oddEvenPairs.1 (Finset.mem_filter.1 hp).1
    have hnpos : 0 < p.1 ^ 2 + p.2 ^ 2 := by nlinarith [hmem.1]
    have hsub : ((Finset.Icc 1 D).filter IsGoodModulus).filter (fun d => d ∣ p.1 ^ 2 + p.2 ^ 2) ⊆
        Nat.divisors (p.1 ^ 2 + p.2 ^ 2) := fun d hd =>
      Nat.mem_divisors.2 ⟨(Finset.mem_filter.1 hd).2, by omega⟩
    calc ∑ d ∈ ((Finset.Icc 1 D).filter IsGoodModulus).filter (fun d => d ∣ p.1 ^ 2 + p.2 ^ 2), (rhoSqNegOne d : ℝ)
        ≤ ∑ _d ∈ ((Finset.Icc 1 D).filter IsGoodModulus).filter (fun d => d ∣ p.1 ^ 2 + p.2 ^ 2),
            ((Nat.divisors (p.1 ^ 2 + p.2 ^ 2)).card : ℝ) := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hdg : IsGoodModulus d := (Finset.mem_filter.1 (Finset.mem_filter.1 hd).1).2
          have hdvd : d ∣ p.1 ^ 2 + p.2 ^ 2 := (Finset.mem_filter.1 hd).2
          have h1 := rhoSqNegOne_le_card_divisors hdg
          have h2 := Finset.card_le_card (Nat.divisors_subset_of_dvd (by omega) hdvd)
          exact_mod_cast h1.trans h2
      _ ≤ ∑ _d ∈ Nat.divisors (p.1 ^ 2 + p.2 ^ 2), ((Nat.divisors (p.1 ^ 2 + p.2 ^ 2)).card : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = ((Nat.divisors (p.1 ^ 2 + p.2 ^ 2)).card : ℝ) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul, ← sq]
  have hdiv_unif : ∀ p ∈ NC, ((Nat.divisors (p.1 ^ 2 + p.2 ^ 2)).card : ℝ) ^ 2 ≤
      Cd ^ 2 * (X : ℝ) ^ (1 / 20 : ℝ) := by
    intro p hp
    have hmem := mem_oddEvenPairs.1 (Finset.mem_filter.1 hp).1
    have hnpos : 1 ≤ p.1 ^ 2 + p.2 ^ 2 := by nlinarith [hmem.1]
    have hleX : ((p.1 ^ 2 + p.2 ^ 2 : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast hmem.2.2.2.2
    have h1 : ((Nat.divisors (p.1 ^ 2 + p.2 ^ 2)).card : ℝ) ≤ Cd * (X : ℝ) ^ (1 / 40 : ℝ) :=
      (hdiv _ hnpos).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hleX (by norm_num)) hCd.le)
    calc ((Nat.divisors (p.1 ^ 2 + p.2 ^ 2)).card : ℝ) ^ 2
        ≤ (Cd * (X : ℝ) ^ (1 / 40 : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      _ = Cd ^ 2 * ((X : ℝ) ^ (1 / 40 : ℝ) * (X : ℝ) ^ (1 / 40 : ℝ)) := by ring
      _ = Cd ^ 2 * (X : ℝ) ^ (1 / 20 : ℝ) := by rw [← Real.rpow_add hXpos]; norm_num
  have hnc := sum_noncoprime_oddEven_le X (by omega)
  have hlog := hlogK (X : ℝ) (by exact_mod_cast (by omega : 4 ≤ X))
  have hexp : Real.sqrt (X : ℝ) * (X : ℝ) ^ (1 / 20 : ℝ) * (X : ℝ) ^ (1 / 20 : ℝ) = (X : ℝ) ^ (6 / 10 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hXpos, ← Real.rpow_add hXpos]; norm_num
  calc ∑ d ∈ (Finset.Icc 1 D).filter IsGoodModulus, |divMassCong X d - divMass X d|
      ≤ ∑ p ∈ NC, pairWeight p * (Cd ^ 2 * (X : ℝ) ^ (1 / 20 : ℝ)) :=
        hstep1.trans (hswap.trans (Finset.sum_le_sum fun p hp =>
          mul_le_mul_of_nonneg_left (hdiv_unif p hp) (pairWeight_nonneg p)))
    _ = (∑ p ∈ NC, pairWeight p) * (Cd ^ 2 * (X : ℝ) ^ (1 / 20 : ℝ)) := by rw [← Finset.sum_mul]
    _ ≤ (8 * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 3) * (Cd ^ 2 * (X : ℝ) ^ (1 / 20 : ℝ)) :=
        mul_le_mul_of_nonneg_right hnc (by positivity)
    _ ≤ (8 * Real.sqrt (X : ℝ) * (K * (X : ℝ) ^ (1 / 20 : ℝ))) * (Cd ^ 2 * (X : ℝ) ^ (1 / 20 : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog (by positivity)) (by positivity)
    _ = (8 * Cd ^ 2 * K) * (Real.sqrt (X : ℝ) * (X : ℝ) ^ (1 / 20 : ℝ) * (X : ℝ) ^ (1 / 20 : ℝ)) := by ring
    _ = (8 * Cd ^ 2 * K) * (X : ℝ) ^ (6 / 10 : ℝ) := by rw [hexp]

end

end FouvryIwaniec1997
