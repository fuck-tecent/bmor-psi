import Mathlib
import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.Basic
import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.TypeIElementary
import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.TypeISmallD
import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.TypeIIGrhPairMap
import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.TypeIIGrhSingle
import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.TypeIIGrhEllipse
import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.TypeIIGrhDivisors
import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.TypeIIGrhPairAvg
import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.TypeIIGrhPairAvgMain
import Conjectures.Goldbach.GaussianChenRepresentation.GaussianArithmetic
import Conjectures.Goldbach.GaussianChenRepresentation.GaussianPNT
import Conjectures.Goldbach.GaussianChenRepresentation.GaussianLinearSieve

open scoped BigOperators Classical
open Finset Filter Topology ArithmeticFunction GaussianChen

namespace FouvryIwaniec1997

noncomputable section

/-- Canonical primary Gaussian prime above a rational split prime `p ≡ 1 (mod 4)`. -/
def repPrime (p : ℕ) : GaussianInt :=
  if h : ∃ π : GaussianInt, IsPrimaryPrime π ∧ gnorm π = p then Classical.choose h else 1

lemma repPrime_spec {p : ℕ} (hp : Nat.Prime p) (hp4 : p % 4 = 1) :
    IsPrimaryPrime (repPrime p) ∧ gnorm (repPrime p) = p := by
  have hex : ∃ π : GaussianInt, IsPrimaryPrime π ∧ gnorm π = p := by
    have hcard := card_primaryPrimes_with_gnorm_split hp hp4
    have hne : ((gPrimaryPrimes p).filter (fun π => gnorm π = p)).Nonempty :=
      Finset.card_pos.1 (by omega)
    rcases hne with ⟨π, hπ⟩
    exact ⟨π, (mem_gPrimaryPrimes.1 (Finset.mem_filter.1 hπ).1).1, (Finset.mem_filter.1 hπ).2⟩
  simpa [repPrime, hex] using Classical.choose_spec hex

/-- Sieve prime set `P_sieve(z_sieve)`: one primary Gaussian prime `repPrime p` for each
rational split prime `p < z_sieve, p ≡ 1 (4)`, and `(q : GaussianInt)` for each inert prime
`q ≡ 3 (4)` with `q^2 < z_sieve`. -/
def sievePrimesII (z_sieve : ℕ) : Finset GaussianInt :=
  ((Finset.range z_sieve).filter (fun p => Nat.Prime p ∧ p % 4 = 1)).image repPrime ∪
  ((Finset.range z_sieve).filter (fun q => Nat.Prime q ∧ q % 4 = 3 ∧ q ^ 2 < z_sieve)).image
    (fun q : ℕ => (q : GaussianInt))

/-- Descending-norm sorted list of `sievePrimesII z_sieve` for `GaussianLinearSieve`. -/
def sieveListII (z_sieve : ℕ) : List GaussianInt :=
  sortPrimaryPrimes (sievePrimesII z_sieve)

/-- Sifting element for `w ∈ oddEvenBall M`: product of all `π ∈ sievePrimesII z_sieve`
whose norm divides `gnorm w`. -/
def elemII (z_sieve : ℕ) (w : GaussianInt) : GaussianInt :=
  ∏ π ∈ (sievePrimesII z_sieve).filter (fun π => gnorm π ∣ gnorm w), π

/-- Sifted ball `B_sifted(M, z_sieve) ⊆ oddEvenBall M`: elements whose norm is free of split
primes `p < z_sieve` and inert primes `q` with `q^2 < z_sieve`. -/
def siftedBall (M z_sieve : ℕ) : Finset GaussianInt :=
  (oddEvenBall M).filter (fun w =>
    (∀ p : ℕ, Nat.Prime p → p % 4 = 1 → p < z_sieve → ¬ p ∣ gnorm w) ∧
    (∀ q : ℕ, Nat.Prime q → q % 4 = 3 → q ^ 2 < z_sieve → ¬ q ∣ gnorm w))

lemma mem_sievePrimesII_spec {z_sieve : ℕ} {π : GaussianInt} (hπ : π ∈ sievePrimesII z_sieve) :
    IsPrimaryPrime π ∧ gnorm π < z_sieve ∧ 5 ≤ gnorm π ∧ gnorm π % 2 = 1 ∧
      ((Nat.Prime (gnorm π) ∧ gnorm π % 4 = 1 ∧ π = repPrime (gnorm π)) ∨
       (∃ q : ℕ, Nat.Prime q ∧ q % 4 = 3 ∧ q ^ 2 < z_sieve ∧ π = (q : GaussianInt) ∧ gnorm π = q ^ 2)) := by
  rcases Finset.mem_union.1 hπ with h1 | h3
  · rcases Finset.mem_image.1 h1 with ⟨p, hp, rfl⟩
    rcases Finset.mem_filter.1 hp with ⟨hlt, hpr, h4⟩
    have hsp := repPrime_spec hpr h4
    refine ⟨hsp.1, ?_, ?_, ?_, Or.inl ⟨hsp.2.symm ▸ hpr, by rw [hsp.2]; exact h4, by rw [hsp.2]⟩⟩
    · rw [hsp.2]; exact Finset.mem_range.1 hlt
    · rw [hsp.2]; have := hpr.two_le; omega
    · rw [hsp.2]; omega
  · rcases Finset.mem_image.1 h3 with ⟨q, hq, rfl⟩
    rcases Finset.mem_filter.1 hq with ⟨_, hpr, h3, hsq⟩
    have : Fact q.Prime := ⟨hpr⟩
    have hqpr : IsPrimaryPrime (q : GaussianInt) :=
      ⟨isPrimary_natCast hpr.pos, GaussianInt.prime_of_nat_prime_of_mod_four_eq_three q h3⟩
    have hq3 : 3 ≤ q := by have := hpr.two_le; omega
    refine ⟨hqpr, ?_, ?_, ?_, Or.inr ⟨q, hpr, h3, hsq, rfl, gnorm_natCast q⟩⟩
    · rw [gnorm_natCast]; exact hsq
    · rw [gnorm_natCast]; nlinarith
    · rw [gnorm_natCast]; have : q % 2 = 1 := by omega
      rw [sq, Nat.mul_mod, this]

lemma sievePrimesII_coprime_gnorm {z_sieve : ℕ} {π1 π2 : GaussianInt}
    (h1 : π1 ∈ sievePrimesII z_sieve) (h2 : π2 ∈ sievePrimesII z_sieve) (hne : π1 ≠ π2) :
    Nat.Coprime (gnorm π1) (gnorm π2) := by
  have hs1 := (mem_sievePrimesII_spec h1).2.2.2.2
  have hs2 := (mem_sievePrimesII_spec h2).2.2.2.2
  rcases hs1 with ⟨hp1, _, hpeq1⟩ | ⟨q1, hq1, _, _, hqeq1, hgn1⟩
  · rcases hs2 with ⟨hp2, _, hpeq2⟩ | ⟨q2, hq2, _, _, hqeq2, hgn2⟩
    · refine (Nat.coprime_primes hp1 hp2).2 fun heq => hne ?_
      rw [hpeq1, hpeq2, heq]
    · rw [hgn2]
      refine Nat.Coprime.pow_right 2 ((Nat.coprime_primes hp1 hq2).2 fun heq => ?_)
      have : gnorm π1 % 4 = 1 := (mem_sievePrimesII_spec h1).2.2.2.2.elim (fun h => h.2.1) (fun ⟨q, _, _, _, _, hgn⟩ => by
        exfalso; exact hp1.not_isSquare ⟨q, by rw [hgn, sq]⟩)
      have h3 : q2 % 4 = 3 := by
        rcases (mem_sievePrimesII_spec h2).2.2.2.2 with ⟨hp2', _, _⟩ | ⟨q2', _, h3', _, hqeq2', _⟩
        · exfalso; exact hp2'.not_isSquare ⟨q2, by rw [hgn2, sq]⟩
        · have : q2 = q2' := by
            have := congrArg Zsqrtd.re (hqeq2.symm.trans hqeq2'); simpa using this
          rwa [this]
      omega
  · rcases hs2 with ⟨hp2, _, hpeq2⟩ | ⟨q2, hq2, _, _, hqeq2, hgn2⟩
    · rw [hgn1]
      refine Nat.Coprime.pow_left 2 ((Nat.coprime_primes hq1 hp2).2 fun heq => ?_)
      have h1' : gnorm π2 % 4 = 1 := (mem_sievePrimesII_spec h2).2.2.2.2.elim (fun h => h.2.1) (fun ⟨q, _, _, _, _, hgn⟩ => by
        exfalso; exact hp2.not_isSquare ⟨q, by rw [hgn, sq]⟩)
      have h3 : q1 % 4 = 3 := by
        rcases (mem_sievePrimesII_spec h1).2.2.2.2 with ⟨hp1', _, _⟩ | ⟨q1', _, h3', _, hqeq1', _⟩
        · exfalso; exact hp1'.not_isSquare ⟨q1, by rw [hgn1, sq]⟩
        · have : q1 = q1' := by
            have := congrArg Zsqrtd.re (hqeq1.symm.trans hqeq1'); simpa using this
          rwa [this]
      omega
    · rw [hgn1, hgn2]
      refine Nat.Coprime.pow_left 2 (Nat.Coprime.pow_right 2 ((Nat.coprime_primes hq1 hq2).2 fun heq => hne ?_))
      rw [hqeq1, hqeq2, heq]

lemma prime_dvd_elemII_iff {z_sieve : ℕ} {π : GaussianInt} (hπ : π ∈ sievePrimesII z_sieve) (w : GaussianInt) :
    π ∣ elemII z_sieve w ↔ gnorm π ∣ gnorm w := by
  have hpp := (mem_sievePrimesII_spec hπ).1
  constructor
  · intro hdvd
    unfold elemII at hdvd
    have hprime_prod : ∀ (s : Finset GaussianInt), (∀ q ∈ s, IsPrimaryPrime q) →
        π ∣ ∏ q ∈ s, q → π ∈ s := by
      intro s; induction s using Finset.induction_on with
      | empty => intro _ h; simp at h; exact absurd (isUnit_of_dvd_one h) hpp.2.not_isUnit
      | @insert a t ha ih =>
        intro hs h
        rw [Finset.prod_insert ha] at h
        rcases hpp.2.dvd_or_dvd h with hpa | hpt
        · have ha_pp := hs a (Finset.mem_insert_self a t)
          have hass : Associated π a := by
            obtain ⟨u, hu⟩ := hpa
            rcases ha_pp.2.irreducible.isUnit_or_isUnit hu with h1 | h2
            · exact absurd h1 hpp.2.not_isUnit
            · rcases h2 with ⟨v, rfl⟩; exact ⟨v, hu.symm⟩
          have heq : π = a := primary_unique hpp.1 ha_pp.1 hass
          exact heq ▸ Finset.mem_insert_self a t
        · exact Finset.mem_insert_of_mem (ih (fun q hq => hs q (Finset.mem_insert_of_mem hq)) hpt)
    have hmem := hprime_prod _ (fun q hq => (mem_sievePrimesII_spec (Finset.mem_filter.1 hq).1).1) hdvd
    exact (Finset.mem_filter.1 hmem).2
  · intro hgn
    unfold elemII
    exact Finset.dvd_prod_of_mem id (Finset.mem_filter.2 ⟨hπ, hgn⟩)

lemma subProds_dvd_elemII_iff {z_sieve : ℕ} {d : GaussianInt}
    (hd : d ∈ subProds 1 (sieveListII z_sieve)) (w : GaussianInt) :
    d ∣ elemII z_sieve w ↔ gnorm d ∣ gnorm w := by
  have hLp : ∀ p ∈ sieveListII z_sieve, IsPrimaryPrime p := fun p hp =>
    (mem_sievePrimesII_spec ((sortPrimaryPrimes_mem _).1 hp)).1
  have hmem := mem_subProds_iff 1 isPrimary_one (sieveListII z_sieve) hLp d hd
  have hpf_sub : gPrimeFactors d ⊆ sievePrimesII z_sieve := by
    intro p hp
    have h1 := hmem.2.2 hp
    unfold sieveListII at h1
    rw [gPrimeFactors_one, Finset.empty_union, List.mem_toFinset, sortPrimaryPrimes_mem] at h1
    exact h1
  have hsqfree : ∀ p ∈ gPrimeFactors d, gVal d p = 1 := by
    -- Every d ∈ subProds 1 L for nodup L is squarefree!
    have hgen : ∀ (L : List GaussianInt) (d0 : GaussianInt), IsPrimary d0 →
        (∀ p ∈ L, IsPrimaryPrime p) → L.Nodup → (∀ p ∈ L, p ∉ gPrimeFactors d0) →
        (∀ p ∈ gPrimeFactors d0, gVal d0 p = 1) →
        ∀ x ∈ subProds d0 L, ∀ p ∈ gPrimeFactors x, gVal x p = 1 := by
      intro L; induction L with
      | nil =>
        intro d0 _ _ _ _ hsf x hx
        simp only [subProds, Finset.mem_singleton] at hx; subst hx; exact hsf
      | cons q L ih =>
        intro d0 hd0 hL hnd hdisj hsf x hx
        simp only [subProds, Finset.mem_union] at hx
        have hq : IsPrimaryPrime q := hL q (by simp)
        have hL' : ∀ p ∈ L, IsPrimaryPrime p := fun p hp => hL p (by simp [hp])
        have hnd' : L.Nodup := (List.nodup_cons.1 hnd).2
        have hq_not_L : q ∉ L := (List.nodup_cons.1 hnd).1
        have hdisj' : ∀ p ∈ L, p ∉ gPrimeFactors d0 := fun p hp => hdisj p (by simp [hp])
        rcases hx with h1 | h2
        · exact ih d0 hd0 hL' hnd' hdisj' hsf x h1
        · have hd0q : IsPrimary (primary (d0 * q)) :=
            isPrimary_primary (mul_ne_zero (isPrimary_ne_zero hd0) hq.2.ne_zero)
          have hpf_d0q : gPrimeFactors (primary (d0 * q)) = insert q (gPrimeFactors d0) := by
            rw [gPrimeFactors_primary, gPrimeFactors_mul (isPrimary_ne_zero hd0) hq.2.ne_zero,
              gPrimeFactors_prime hq, Finset.union_singleton]
          have hdisj_q : ∀ p ∈ L, p ∉ gPrimeFactors (primary (d0 * q)) := by
            intro p hp hmem'
            rw [hpf_d0q, Finset.mem_insert] at hmem'
            rcases hmem' with rfl | hmem0
            · exact hq_not_L hp
            · exact hdisj' p hp hmem0
          have hsf_q : ∀ p ∈ gPrimeFactors (primary (d0 * q)), gVal (primary (d0 * q)) p = 1 := by
            intro p hp
            rw [hpf_d0q, Finset.mem_insert] at hp
            have hmul_ne : d0 * q ≠ 0 := mul_ne_zero (isPrimary_ne_zero hd0) hq.2.ne_zero
            rcases hp with rfl | hp0
            · rw [gVal_primary hmul_ne hq.2, gVal_mul (isPrimary_ne_zero hd0) hq.2.ne_zero hq.2,
                gVal_eq_zero_of_not_mem (isPrimary_ne_zero hd0) hq (hdisj p (by simp)),
                gVal_self_of_prime hq.2, zero_add]
            · have hp_pp := (mem_gPrimeFactors.1 hp0).2.1
              have hp_ne_q : p ≠ q := fun heq => hdisj q (by simp) (heq ▸ hp0)
              have hp_not_q : p ∉ gPrimeFactors q := by
                rw [gPrimeFactors_prime hq, Finset.mem_singleton]; exact hp_ne_q
              rw [gVal_primary hmul_ne hp_pp.2, gVal_mul (isPrimary_ne_zero hd0) hq.2.ne_zero hp_pp.2,
                hsf p hp0, gVal_eq_zero_of_not_mem hq.2.ne_zero hp_pp hp_not_q, add_zero]
          exact ih (primary (d0 * q)) hd0q hL' hnd' hdisj_q hsf_q x h2
    exact hgen (sieveListII z_sieve) 1 isPrimary_one hLp
      ((sortPrimaryPrimes_perm _).nodup_iff.2 (Finset.nodup_toList _))
      (fun _ _ h => by simp [gPrimeFactors_one] at h)
      (fun _ h => by simp [gPrimeFactors_one] at h) d hd
  have hd_eq : Associated d (∏ π ∈ gPrimeFactors d, π) := by
    have hfac := associated_prod_gPrimeFactors d (isPrimary_ne_zero hmem.1)
    have hprod : ∏ π ∈ gPrimeFactors d, π ^ gVal d π = ∏ π ∈ gPrimeFactors d, π :=
      Finset.prod_congr rfl fun π hπ => by rw [hsqfree π hπ, pow_one]
    rwa [hprod] at hfac
  have hgn_d : gnorm d = ∏ π ∈ gPrimeFactors d, gnorm π := by
    rw [gnorm_eq_prod_gPrimeFactors (isPrimary_ne_zero hmem.1)]
    exact Finset.prod_congr rfl fun π hπ => by rw [hsqfree π hπ, pow_one]
  constructor
  · intro hd_dvd
    rw [hgn_d]
    have hprod_dvd : ∀ s : Finset GaussianInt, s ⊆ sievePrimesII z_sieve →
        (∀ π ∈ s, gnorm π ∣ gnorm w) → (∏ π ∈ s, gnorm π) ∣ gnorm w := by
      intro s; induction s using Finset.induction_on with
      | empty => intro _ _; simp
      | @insert a t ha ih =>
        intro hs hdiv
        rw [Finset.prod_insert ha]
        have hcop : Nat.Coprime (gnorm a) (∏ π ∈ t, gnorm π) := Nat.Coprime.prod_right fun π hπ =>
          sievePrimesII_coprime_gnorm (hs (Finset.mem_insert_self a t)) (hs (Finset.mem_insert_of_mem hπ))
            (fun h => ha (h ▸ hπ))
        exact hcop.mul_dvd_of_dvd_of_dvd (hdiv a (Finset.mem_insert_self a t))
          (ih (fun π hπ => hs (Finset.mem_insert_of_mem hπ)) (fun π hπ => hdiv π (Finset.mem_insert_of_mem hπ)))
    refine hprod_dvd (gPrimeFactors d) hpf_sub fun π hπ => ?_
    have hπ_dvd_d : π ∣ d := (mem_gPrimeFactors.1 hπ).2.2
    exact (prime_dvd_elemII_iff (hpf_sub hπ) w).1 (hπ_dvd_d.trans hd_dvd)
  · intro hgn_dvd
    rw [hd_eq.dvd_iff_dvd_left]
    have hprod_dvd_g : ∀ s : Finset GaussianInt, s ⊆ sievePrimesII z_sieve →
        (∀ π ∈ s, π ∣ elemII z_sieve w) → (∏ π ∈ s, π) ∣ elemII z_sieve w := by
      intro s; induction s using Finset.induction_on with
      | empty => intro _ _; simp
      | @insert a t ha ih =>
        intro hs hdiv
        rw [Finset.prod_insert ha]
        have ha_pp := (mem_sievePrimesII_spec (hs (Finset.mem_insert_self a t))).1
        have hcop : IsCoprime a (∏ π ∈ t, π) := IsCoprime.prod_right fun π hπ => by
          have hπ_pp := (mem_sievePrimesII_spec (hs (Finset.mem_insert_of_mem hπ))).1
          rw [← gCoprime_iff_isCoprime ha_pp.2.ne_zero hπ_pp.2.ne_zero]
          refine ⟨ha_pp.2.ne_zero, hπ_pp.2.ne_zero, ?_⟩
          rw [gPrimeFactors_prime ha_pp, gPrimeFactors_prime hπ_pp, Finset.disjoint_singleton]
          exact fun h => ha (h ▸ hπ)
        exact hcop.mul_dvd (hdiv a (Finset.mem_insert_self a t))
          (ih (fun π hπ => hs (Finset.mem_insert_of_mem hπ)) (fun π hπ => hdiv π (Finset.mem_insert_of_mem hπ)))
    refine hprod_dvd_g (gPrimeFactors d) hpf_sub fun π hπ => (prime_dvd_elemII_iff (hpf_sub hπ) w).2 ?_
    exact dvd_trans (Finset.dvd_prod_of_mem gnorm hπ) (hgn_d ▸ hgn_dvd)

lemma siftedBall_eq_filter_elemII (M z_sieve : ℕ) :
    siftedBall M z_sieve =
      (oddEvenBall M).filter (fun w => (1 : GaussianInt) ∣ elemII z_sieve w ∧
        ∀ π ∈ sieveListII z_sieve, ¬ π ∣ elemII z_sieve w) := by
  ext w
  simp only [siftedBall, Finset.mem_filter, one_dvd, true_and]
  constructor
  · rintro ⟨hwB, h1, h3⟩
    refine ⟨hwB, fun π hπ => ?_⟩
    have hmem : π ∈ sievePrimesII z_sieve := (sortPrimaryPrimes_mem _).1 hπ
    rw [prime_dvd_elemII_iff hmem]
    rcases (mem_sievePrimesII_spec hmem).2.2.2.2 with ⟨hp, hp4, _⟩ | ⟨q, hq, hq3, hqsq, _, hgn⟩
    · exact h1 (gnorm π) hp hp4 (mem_sievePrimesII_spec hmem).2.1
    · rw [hgn]; intro hq2
      exact h3 q hq hq3 hqsq (dvd_trans (dvd_pow_self q (by norm_num)) hq2)
  · rintro ⟨hwB, hall⟩
    refine ⟨hwB, ?_, ?_⟩
    · intro p hp hp4 hplt hpdvd
      have hmem : repPrime p ∈ sievePrimesII z_sieve := Finset.mem_union_left _
        (Finset.mem_image.2 ⟨p, Finset.mem_filter.2 ⟨Finset.mem_range.2 hplt, hp, hp4⟩, rfl⟩)
      have hnd := hall (repPrime p) ((sortPrimaryPrimes_mem _).2 hmem)
      rw [prime_dvd_elemII_iff hmem, (repPrime_spec hp hp4).2] at hnd
      exact hnd hpdvd
    · intro q hq hq3 hqsq hqdvd
      have hqlt : q < z_sieve := by nlinarith [hq.two_le]
      have hmem : (q : GaussianInt) ∈ sievePrimesII z_sieve := Finset.mem_union_right _
        (Finset.mem_image.2 ⟨q, Finset.mem_filter.2 ⟨Finset.mem_range.2 hqlt, hq, hq3, hqsq⟩, rfl⟩)
      have hnd := hall (q : GaussianInt) ((sortPrimaryPrimes_mem _).2 hmem)
      rw [prime_dvd_elemII_iff hmem, gnorm_natCast] at hnd
      have ⟨hre, him⟩ := inert_prime_dvd_re_im hq hq3 hqdvd
      rcases hre with ⟨a, ha⟩; rcases him with ⟨b, hb⟩
      have hq2 : q ^ 2 ∣ gnorm w := by
        have hZ : ((q ^ 2 : ℕ) : ℤ) ∣ (gnorm w : ℤ) := by
          refine ⟨a ^ 2 + b ^ 2, ?_⟩
          rw [gnorm_eq_int, ha, hb]; push_cast; ring
        exact_mod_cast hZ
      exact hnd hq2

/-- Local density `ω_0` on `sievePrimesII`: `2/p - 1/p^2` for split `p`, `1/q^2` for inert `q`. -/
def omega0Local (π : GaussianInt) : ℝ :=
  if Nat.Prime (gnorm π) then 2 / (gnorm π : ℝ) - 1 / (gnorm π : ℝ) ^ 2
  else 1 / (gnorm π : ℝ)

/-- Local density `ω_1` on `sievePrimesII`: `2/p` for split `p`, `0` for inert `q`. -/
def omega1Local (π : GaussianInt) : ℝ :=
  if Nat.Prime (gnorm π) then 2 / (gnorm π : ℝ) else 0

/-- Local density `ω_2(Δ)` on `sievePrimesII`: `2/p` if `p ∣ Δ`, `2/(p-1)` if `p ∤ Δ`, `0` for inert `q`. -/
def omega2Local (Δ : ℕ) (π : GaussianInt) : ℝ :=
  if Nat.Prime (gnorm π) then
    if gnorm π ∣ Δ then 2 / (gnorm π : ℝ) else 2 / ((gnorm π : ℝ) - 1)
  else 0

/-- Multiplicative extension of a local prime density `f` to Gaussian integers. -/
def multOfLocal (f : GaussianInt → ℝ) (d : GaussianInt) : ℝ :=
  ∏ π ∈ gPrimeFactors d, f π

lemma multOfLocal_one (f : GaussianInt → ℝ) : multOfLocal f 1 = 1 := by
  simp [multOfLocal, gPrimeFactors_one]

lemma multOfLocal_prime (f : GaussianInt → ℝ) {π : GaussianInt} (hπ : IsPrimaryPrime π) :
    multOfLocal f π = f π := by
  simp [multOfLocal, gPrimeFactors_prime hπ]

lemma multOfLocal_mul (f : GaussianInt → ℝ) :
    ∀ d p : GaussianInt, IsPrimary d → IsPrimaryPrime p → p ∉ gPrimeFactors d →
      multOfLocal f (primary (d * p)) = multOfLocal f d * multOfLocal f p := by
  intro d p hd hp hnot
  unfold multOfLocal
  rw [gPrimeFactors_primary, gPrimeFactors_mul (isPrimary_ne_zero hd) hp.2.ne_zero,
    gPrimeFactors_prime hp, Finset.union_singleton, Finset.prod_insert hnot, Finset.prod_singleton, mul_comm]

/-- `sieveV` for `omega0Local`, `omega1Local`, `omega2Local Δ` match `sieveV0`, `sieveV1`, `pairV2`! -/
lemma sieveV_omega_eq (z_sieve Δ : ℕ) :
    sieveV (multOfLocal omega0Local) (sieveListII z_sieve) = sieveV0 z_sieve ∧
    sieveV (multOfLocal omega1Local) (sieveListII z_sieve) = sieveV1 z_sieve ∧
    sieveV (multOfLocal (omega2Local Δ)) (sieveListII z_sieve) = pairV2 z_sieve Δ := by
  have hlist_prod : ∀ f : GaussianInt → ℝ,
      sieveV (multOfLocal f) (sieveListII z_sieve) =
        ∏ π ∈ sievePrimesII z_sieve, (1 - f π) := by
    intro f
    rw [sieveV_eq_prod]
    have hperm : ((sieveListII z_sieve).map (fun π => 1 - multOfLocal f π)).prod =
        ((sievePrimesII z_sieve).toList.map (fun π => 1 - multOfLocal f π)).prod :=
      ((sortPrimaryPrimes_perm _).map _).prod_eq
    rw [hperm]
    have htoL : ((sievePrimesII z_sieve).toList.map (fun π => 1 - multOfLocal f π)).prod =
        ∏ π ∈ sievePrimesII z_sieve, (1 - multOfLocal f π) := by
      rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
    rw [htoL]
    refine Finset.prod_congr rfl fun π hπ => ?_
    rw [multOfLocal_prime f (mem_sievePrimesII_spec hπ).1]
  set P1 := (Finset.range z_sieve).filter (fun p => Nat.Prime p ∧ p % 4 = 1)
  set P3 := (Finset.range z_sieve).filter (fun q => Nat.Prime q ∧ q % 4 = 3 ∧ q ^ 2 < z_sieve)
  have hdisj : Disjoint (P1.image repPrime) (P3.image (fun q : ℕ => (q : GaussianInt))) := by
    rw [Finset.disjoint_left]; intro π h1 h3
    rcases Finset.mem_image.1 h1 with ⟨p, hp, rfl⟩
    rcases Finset.mem_image.1 h3 with ⟨q, hq, heq⟩
    have hp_pr := (Finset.mem_filter.1 hp).2.1
    have hp4 := (Finset.mem_filter.1 hp).2.2
    have hgn := congrArg gnorm heq
    rw [gnorm_natCast, (repPrime_spec hp_pr hp4).2] at hgn
    exact hp_pr.not_isSquare ⟨q, by rw [← hgn, sq]⟩
  have hinj1 : Set.InjOn repPrime (P1 : Set ℕ) := by
    intro a ha b hb heq
    have ha' := (Finset.mem_filter.1 ha).2; have hb' := (Finset.mem_filter.1 hb).2
    have := congrArg gnorm heq
    rwa [(repPrime_spec ha'.1 ha'.2).2, (repPrime_spec hb'.1 hb'.2).2] at this
  have hinj3 : Set.InjOn (fun q : ℕ => (q : GaussianInt)) (P3 : Set ℕ) :=
    fun a _ b _ h => by have := congrArg Zsqrtd.re h; simpa using this
  have hsplit : ∀ f : GaussianInt → ℝ,
      ∏ π ∈ sievePrimesII z_sieve, (1 - f π) =
        (∏ p ∈ P1, (1 - f (repPrime p))) * (∏ q ∈ P3, (1 - f (q : GaussianInt))) := by
    intro f
    unfold sievePrimesII
    rw [Finset.prod_union hdisj, Finset.prod_image hinj1, Finset.prod_image hinj3]
  refine ⟨?_, ?_, ?_⟩
  · rw [hlist_prod, hsplit]; unfold sieveV0; congr 1
    · refine Finset.prod_congr rfl fun p hp => ?_
      have hp' := (Finset.mem_filter.1 hp).2
      unfold omega0Local; rw [(repPrime_spec hp'.1 hp'.2).2, ite_eq_left_iff.2 (fun h => absurd hp'.1 h)]
    · refine Finset.prod_congr rfl fun q hq => ?_
      have hq' := (Finset.mem_filter.1 hq).2
      unfold omega0Local
      rw [gnorm_natCast, ite_eq_right_iff.2 (fun h => absurd ⟨q, sq q⟩ h.not_isSquare), Nat.cast_pow]
  · rw [hlist_prod, hsplit]; unfold sieveV1
    have hP3_one : ∏ q ∈ P3, (1 - omega1Local (q : GaussianInt)) = 1 :=
      Finset.prod_eq_one fun q hq => by
        unfold omega1Local
        rw [gnorm_natCast, ite_eq_right_iff.2 (fun h => absurd ⟨q, sq q⟩ h.not_isSquare), sub_zero]
    rw [hP3_one, mul_one]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp' := (Finset.mem_filter.1 hp).2
    unfold omega1Local; rw [(repPrime_spec hp'.1 hp'.2).2, ite_eq_left_iff.2 (fun h => absurd hp'.1 h)]
  · rw [hlist_prod, hsplit]; unfold pairV2
    have hP3_one : ∏ q ∈ P3, (1 - omega2Local Δ (q : GaussianInt)) = 1 :=
      Finset.prod_eq_one fun q hq => by
        unfold omega2Local
        rw [gnorm_natCast, ite_eq_right_iff.2 (fun h => absurd ⟨q, sq q⟩ h.not_isSquare), sub_zero]
    rw [hP3_one, mul_one]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp' := (Finset.mem_filter.1 hp).2
    unfold omega2Local
    rw [(repPrime_spec hp'.1 hp'.2).2, ite_eq_left_iff.2 (fun h => absurd hp'.1 h)]
    split_ifs <;> rfl

/-- Elementary strip bound handling BOTH diagonal (`Δ = 0`) and small-determinant pairs
(`|u1 v2 - v1 u2| ≤ D_cut`) simultaneously: at most `5 * (2 * D_cut + 1)` elements of `gBall N1`! -/
lemma card_gBall_det_abs_le (z1 : GaussianInt) (hz1 : Nat.Prime (gnorm z1))
    (N0 N1 D_cut : ℕ) (hN0 : 1 ≤ N0) (h1 : N0 < gnorm z1) (hN1 : N1 ≤ 2 * N0) :
    ((gBall N1).filter (fun z2 => (z1.re * z2.im - z1.im * z2.re).natAbs ≤ D_cut)).card ≤
      5 * (2 * D_cut + 1) := by
  have hcop_uv : Nat.Coprime z1.re.natAbs z1.im.natAbs := by
    rw [Nat.coprime_iff_gcd_eq_one]
    set g0 := Nat.gcd z1.re.natAbs z1.im.natAbs
    have hg1 : g0 ∣ z1.re.natAbs := Nat.gcd_dvd_left _ _
    have hg2 : g0 ∣ z1.im.natAbs := Nat.gcd_dvd_right _ _
    have hgn : z1.re.natAbs ^ 2 + z1.im.natAbs ^ 2 = gnorm z1 := by
      have : (z1.re.natAbs : ℤ) ^ 2 + (z1.im.natAbs : ℤ) ^ 2 = (gnorm z1 : ℤ) := by
        rw [Int.natAbs_sq, Int.natAbs_sq, gnorm_eq_int]
      exact_mod_cast this
    have hgsq : g0 ^ 2 ∣ gnorm z1 := by
      rw [← hgn]; exact dvd_add (pow_dvd_pow_of_dvd hg1 2) (pow_dvd_pow_of_dvd hg2 2)
    by_contra hne
    have hg0_pos : 0 < g0 := Nat.pos_of_ne_zero fun h => by
      rw [h, zero_pow (by norm_num), zero_dvd_iff] at hgsq; exact hz1.ne_zero hgsq
    rcases (Nat.dvd_prime hz1).1 (dvd_trans (dvd_pow_self g0 (by norm_num)) hgsq) with h1' | h2'
    · exact hne h1'
    · have hle := Nat.le_of_dvd hz1.pos hgsq; rw [h2'] at hle; nlinarith [hz1.two_le]
  set S := (gBall N1).filter (fun z2 => (z1.re * z2.im - z1.im * z2.re).natAbs ≤ D_cut)
  set Kset := Finset.Icc (-(D_cut : ℤ)) (D_cut : ℤ)
  have hfib : ∀ k ∈ Kset, (S.filter (fun z2 => z1.re * z2.im - z1.im * z2.re = k)).card ≤ 5 := by
    intro k _
    set F := S.filter (fun z2 => z1.re * z2.im - z1.im * z2.re = k)
    by_cases hemp : F = ∅
    · rw [hemp, Finset.card_empty]; omega
    · obtain ⟨z0, hz0⟩ := Finset.nonempty_iff_ne_empty.2 hemp
      have hsub : F ⊆ (Finset.Icc (-2 : ℤ) 2).image (fun t : ℤ => z0 + (t : GaussianInt) * z1) := by
        intro z2 hz2
        have hk0 := (Finset.mem_filter.1 hz0).2
        have hk2 := (Finset.mem_filter.1 hz2).2
        have hdiff : z1.re * (z2.im - z0.im) = z1.im * (z2.re - z0.re) := by linarith
        have hcopZ : IsCoprime z1.re z1.im := by
          have := hcop_uv.isCoprime
          have h1 : IsCoprime (z1.re.natAbs : ℤ) (z1.im.natAbs : ℤ) := by exact_mod_cast this
          rcases Int.natAbs_eq z1.re with hr | hr <;> rcases Int.natAbs_eq z1.im with hi | hi
          · rwa [hr, hi]
          · rw [hr]; have := h1.neg_right; rwa [← hi] at this
          · rw [hi]; have := h1.neg_left; rwa [← hr] at this
          · have := h1.neg_left.neg_right; rwa [← hr, ← hi] at this
        have hdvd_re : z1.re ∣ z2.re - z0.re :=
          hcopZ.dvd_of_dvd_mul_left ⟨z2.im - z0.im, hdiff.symm⟩
        rcases hdvd_re with ⟨t, ht⟩
        have hre_ne : z1.re ≠ 0 := fun h0 => by
          have : gnorm z1 = z1.im.natAbs ^ 2 := by
            have : (gnorm z1 : ℤ) = (z1.im.natAbs : ℤ) ^ 2 := by rw [gnorm_eq_int, h0, Int.natAbs_sq]; ring
            exact_mod_cast this
          exact hz1.not_isSquare ⟨z1.im.natAbs, by rw [this, sq]⟩
        have htim : z2.im - z0.im = z1.im * t := by
          apply mul_left_cancel₀ hre_ne; rw [hdiff, ht]; ring
        have hzeq : z2 = z0 + (t : GaussianInt) * z1 := by
          ext
          · simp [gmul_re]; linarith
          · simp [gmul_im]; linarith
        have hgn0 : z0.re ^ 2 + z0.im ^ 2 ≤ (N1 : ℤ) := by
          rw [← gnorm_eq_int]; exact_mod_cast mem_gBall.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hz0).1).1
        have hgn2 : z2.re ^ 2 + z2.im ^ 2 ≤ (N1 : ℤ) := by
          rw [← gnorm_eq_int]; exact_mod_cast mem_gBall.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hz2).1).1
        have hgn_diff : (z2.re - z0.re) ^ 2 + (z2.im - z0.im) ^ 2 ≤ 4 * (N1 : ℤ) := by
          nlinarith [sq_nonneg (z2.re + z0.re), sq_nonneg (z2.im + z0.im)]
        have ht_sq : t ^ 2 * (gnorm z1 : ℤ) ≤ 4 * (N1 : ℤ) := by
          rw [gnorm_eq_int]
          have : (z2.re - z0.re) ^ 2 + (z2.im - z0.im) ^ 2 = t ^ 2 * (z1.re ^ 2 + z1.im ^ 2) := by
            rw [ht, htim]; ring
          linarith
        have htsq_lt : t ^ 2 < 9 := by
          have : 4 * (N1 : ℤ) < 9 * (gnorm z1 : ℤ) := by
            have : 4 * N1 < 9 * gnorm z1 := by omega
            exact_mod_cast this
          nlinarith [hz1.pos]
        have ht_mem : t ∈ Finset.Icc (-2 : ℤ) 2 := Finset.mem_Icc.2 ⟨by nlinarith, by nlinarith⟩
        exact Finset.mem_image.2 ⟨t, ht_mem, hzeq.symm⟩
      calc F.card ≤ ((Finset.Icc (-2 : ℤ) 2).image (fun t : ℤ => z0 + (t : GaussianInt) * z1)).card :=
            Finset.card_le_card hsub
        _ ≤ (Finset.Icc (-2 : ℤ) 2).card := Finset.card_image_le
        _ = 5 := by decide
  have hmaps : ∀ z2 ∈ S, z1.re * z2.im - z1.im * z2.re ∈ Kset := fun z2 hz2 => by
    have hle := (Finset.mem_filter.1 hz2).2
    have hab : |z1.re * z2.im - z1.im * z2.re| ≤ (D_cut : ℤ) := by
      have : ((z1.re * z2.im - z1.im * z2.re).natAbs : ℤ) ≤ (D_cut : ℤ) := by exact_mod_cast hle
      rwa [Int.natCast_natAbs] at this
    exact Finset.mem_Icc.2 (abs_le.1 hab)
  calc S.card = ∑ k ∈ Kset, (S.filter (fun z2 => z1.re * z2.im - z1.im * z2.re = k)).card :=
        Finset.card_eq_sum_card_fiberwise hmaps
    _ ≤ ∑ _k ∈ Kset, 5 := Finset.sum_le_sum hfib
    _ = Kset.card * 5 := by rw [Finset.sum_const, smul_eq_mul]
    _ = 5 * (2 * D_cut + 1) := by
        have hKc : Kset.card = 2 * D_cut + 1 := by
          dsimp only [Kset]; rw [Int.card_Icc]; omega
        rw [hKc, mul_comm]

/-- Helper: finite real product monotonicity for nonnegative terms. -/
private lemma prod_le_prod_real {α : Type*} (s : Finset α) (f g : α → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a t))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (le_trans (hf a (Finset.mem_insert_self a t)) (hfg a (Finset.mem_insert_self a t)))

set_option maxHeartbeats 800000 in
/-- Universal linear-sieve Mertens condition `Ω₂(1, L_M)` for `sieveListII z_sieve`,
simultaneously covering `omega0Local`, `omega1Local`, and `omega2Local Δ` (for every `Δ`!). -/
lemma mertens_sieveListII :
    ∃ L_M : ℝ, 1 ≤ L_M ∧ ∀ (z_sieve : ℕ) (ω : GaussianInt → ℝ),
      (∀ π ∈ sievePrimesII z_sieve, 0 ≤ ω π ∧
        ω π ≤ if Nat.Prime (gnorm π) then 2 / ((gnorm π : ℝ) - 1) else 1 / (gnorm π : ℝ)) →
      ∀ w₁ z₁ : ℝ, 2 ≤ w₁ → w₁ ≤ z₁ →
        (((sieveListII z_sieve).filter (fun p => decide (w₁ ≤ (gnorm p : ℝ) ∧ (gnorm p : ℝ) ≤ z₁))).map
            (fun p => (1 - ω p)⁻¹)).prod ≤
          (Real.log z₁ / Real.log w₁) * (1 + L_M / Real.log w₁) := by
  obtain ⟨L0, hL0, hmert⟩ := gMertens_prod_upper
  let Cexp : ℝ := 4 * Real.exp 6
  let L1 : ℝ := 1 + L0 + 2 * L0
  let L_M : ℝ := L1 + Cexp + 2 * L1 * Cexp + 1
  refine ⟨L_M, by
    dsimp only [L_M, L1, Cexp]
    have : (0 : ℝ) < Real.exp 6 := Real.exp_pos 6
    nlinarith [hL0], fun z_sieve ω hω w₁ z₁ hw₁ hw₁z₁ => ?_⟩
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogw_pos : 0 < Real.log w₁ := lt_of_lt_of_le (by linarith) (Real.log_le_log (by norm_num) hw₁)
  have hlogw_ge : (1 / 2 : ℝ) ≤ Real.log w₁ := le_trans hlog2.le (Real.log_le_log (by norm_num) hw₁)
  have hlogz_ge : Real.log w₁ ≤ Real.log z₁ := Real.log_le_log (by linarith) hw₁z₁
  set S := (sievePrimesII z_sieve).filter (fun p => w₁ ≤ (gnorm p : ℝ) ∧ (gnorm p : ℝ) ≤ z₁)
  have hlist_eq : (((sieveListII z_sieve).filter (fun p => decide (w₁ ≤ (gnorm p : ℝ) ∧ (gnorm p : ℝ) ≤ z₁))).map
      (fun p => (1 - ω p)⁻¹)).prod = ∏ p ∈ S, (1 - ω p)⁻¹ := by
    unfold sieveListII
    have hperm := ((sortPrimaryPrimes_perm (sievePrimesII z_sieve)).filter
      (fun p => decide (w₁ ≤ (gnorm p : ℝ) ∧ (gnorm p : ℝ) ≤ z₁))).map (fun p => (1 - ω p)⁻¹)
    rw [hperm.prod_eq]
    have hto : ((sievePrimesII z_sieve).toList.filter
        (fun p => decide (w₁ ≤ (gnorm p : ℝ) ∧ (gnorm p : ℝ) ≤ z₁))).Perm S.toList := by
      refine (List.perm_ext_iff_of_nodup ?_ (Finset.nodup_toList S)).2 fun p => ?_
      · exact (Finset.nodup_toList _).filter _
      · simp [S]
    rw [(hto.map _).prod_eq, ← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
  rw [hlist_eq]
  set W : ℕ := max 2 ⌈w₁⌉₊
  set Z : ℕ := ⌊z₁⌋₊ + 1
  by_cases hWZ : Z ≤ W
  · have hSemp : S = ∅ := by
      ext p; simp only [S, Finset.mem_filter, Finset.notMem_empty, iff_false]
      rintro ⟨_, h1, h2⟩
      have hWle : W ≤ gnorm p := max_le (by have := (mem_sievePrimesII_spec ‹_›).2.2.1; omega) (Nat.ceil_le.2 h1)
      have hZgt : gnorm p < Z := Nat.lt_succ_of_le (Nat.le_floor h2)
      omega
    rw [hSemp, Finset.prod_empty]
    have hratio : 1 ≤ Real.log z₁ / Real.log w₁ := (one_le_div hlogw_pos).2 hlogz_ge
    have h1LM : 1 ≤ 1 + L_M / Real.log w₁ := by
      have : 0 ≤ L_M / Real.log w₁ := by dsimp only [L_M, L1, Cexp]; positivity
      linarith
    nlinarith
  · push_neg at hWZ
    have hW2 : 2 ≤ W := le_max_left 2 _
    have hW_le_Z : W ≤ Z := hWZ.le
    set A := (gPrimeAnnulus W Z).filter (fun p => 5 ≤ gnorm p)
    set S1 := S.filter (fun p => Nat.Prime (gnorm p))
    set S3 := S.filter (fun p => ¬ Nat.Prime (gnorm p))
    have hS_part : S = S1 ∪ S3 := by ext p; simp only [S1, S3, Finset.mem_union, Finset.mem_filter]; tauto
    have hS_disj : Disjoint S1 S3 := Finset.disjoint_left.2 fun p h1 h3 =>
      (Finset.mem_filter.1 h3).2 (Finset.mem_filter.1 h1).2
    -- Map each split prime π ∈ S1 to the pair of primary Gaussian primes of norm gnorm π in A,
    -- and each inert prime q ∈ S3 to {q} ⊆ A!
    have hA_mem : ∀ π ∈ S, π ∈ A := fun π hπ => by
      rcases Finset.mem_filter.1 hπ with ⟨hπP, h1, h2⟩
      have hsp := mem_sievePrimesII_spec hπP
      have hWle : W ≤ gnorm π := max_le (by omega) (Nat.ceil_le.2 h1)
      have hZgt : gnorm π < Z := Nat.lt_succ_of_le (Nat.le_floor h2)
      refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨mem_gPrimaryPrimes.2 ⟨hsp.1, by omega⟩, hWle⟩, hsp.2.2.1⟩
    -- Build pairwise-disjoint fibers F(π) ⊆ A: size 2 for π ∈ S1 (all of norm gnorm π), size 1 for π ∈ S3!
    let fib : GaussianInt → Finset GaussianInt := fun π =>
      if Nat.Prime (gnorm π) then A.filter (fun q => gnorm q = gnorm π) else {π}
    have hfib_sub : ∀ π ∈ S, fib π ⊆ A := fun π hπ => by
      dsimp only [fib]; split_ifs
      · exact Finset.filter_subset _ _
      · exact Finset.singleton_subset_iff.2 (hA_mem π hπ)
    have hfib_disj : ∀ π1 ∈ S, ∀ π2 ∈ S, π1 ≠ π2 → Disjoint (fib π1) (fib π2) := by
      intro π1 h1 π2 h2 hne
      have hcop := sievePrimesII_coprime_gnorm (Finset.mem_filter.1 h1).1 (Finset.mem_filter.1 h2).1 hne
      have hgn_ne : gnorm π1 ≠ gnorm π2 := fun heq => by
        rw [heq, Nat.coprime_self] at hcop
        have := (mem_sievePrimesII_spec (Finset.mem_filter.1 h2).1).2.2.1; omega
      rw [Finset.disjoint_left]; intro q hq1 hq2
      have hq1_gn : gnorm q = gnorm π1 := by
        dsimp only [fib] at hq1; split_ifs at hq1
        · exact (Finset.mem_filter.1 hq1).2
        · rw [Finset.mem_singleton.1 hq1]
      have hq2_gn : gnorm q = gnorm π2 := by
        dsimp only [fib] at hq2; split_ifs at hq2
        · exact (Finset.mem_filter.1 hq2).2
        · rw [Finset.mem_singleton.1 hq2]
      exact hgn_ne (hq1_gn.symm.trans hq2_gn)
    have hfib_card1 : ∀ π ∈ S1, (fib π).card = 2 := by
      intro π hπ
      rcases Finset.mem_filter.1 hπ with ⟨hπS, hpr⟩
      rcases Finset.mem_filter.1 hπS with ⟨hπP, h1, h2⟩
      have hsp := mem_sievePrimesII_spec hπP
      have h4 : gnorm π % 4 = 1 := hsp.2.2.2.2.elim (fun h => h.2.1) (fun ⟨q, _, _, _, _, hgn⟩ =>
        absurd ⟨q, by rw [hgn, sq]⟩ hpr.not_isSquare)
      have heq : fib π = (gPrimaryPrimes (gnorm π)).filter (fun q => gnorm q = gnorm π) := by
        dsimp only [fib]; rw [ite_eq_left_iff.2 (fun h => absurd hpr h)]
        ext q; simp only [A, gPrimeAnnulus, Finset.mem_filter, mem_gPrimaryPrimes]
        have hWle : W ≤ gnorm π := max_le (by omega) (Nat.ceil_le.2 h1)
        have hZgt : gnorm π < Z := Nat.lt_succ_of_le (Nat.le_floor h2)
        constructor
        · rintro ⟨⟨⟨⟨hqpp, _⟩, _⟩, _⟩, hgn⟩; exact ⟨⟨hqpp, hgn.le⟩, hgn⟩
        · rintro ⟨⟨hqpp, _⟩, hgn⟩; exact ⟨⟨⟨⟨hqpp, by omega⟩, by omega⟩, by omega⟩, hgn⟩
      rw [heq]; exact card_primaryPrimes_with_gnorm_split hpr h4
    -- Pointwise comparison on S1 and S3!
    have hS3_bd : ∏ π ∈ S3, (1 - ω π)⁻¹ ≤
        ∏ π ∈ S3, ∏ q ∈ fib π, (1 - 1 / ((gnorm q : ℝ) - 1))⁻¹ := by
      refine prod_le_prod_real S3 _ _ (fun π hπ => ?_) (fun π hπ => ?_)
      · have hπP := (Finset.mem_filter.1 (Finset.mem_filter.1 hπ).1).1
        have hnp := (Finset.mem_filter.1 hπ).2
        have hωπ := hω π hπP
        rw [ite_eq_right_iff.2 (fun h => absurd h hnp)] at hωπ
        have h5 : (5 : ℝ) ≤ (gnorm π : ℝ) := by exact_mod_cast (mem_sievePrimesII_spec hπP).2.2.1
        have : 0 < 1 - ω π := by
          have : 1 / (gnorm π : ℝ) ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) h5
          linarith
        positivity
      · have hπP := (Finset.mem_filter.1 (Finset.mem_filter.1 hπ).1).1
        have hnp := (Finset.mem_filter.1 hπ).2
        have hωπ := hω π hπP
        rw [ite_eq_right_iff.2 (fun h => absurd h hnp)] at hωπ
        have h5 : (5 : ℝ) ≤ (gnorm π : ℝ) := by exact_mod_cast (mem_sievePrimesII_spec hπP).2.2.1
        dsimp only [fib]; rw [ite_eq_right_iff.2 (fun h => absurd h hnp), Finset.prod_singleton]
        have h1 : 1 - 1 / ((gnorm π : ℝ) - 1) ≤ 1 - ω π := by
          have : 1 / (gnorm π : ℝ) ≤ 1 / ((gnorm π : ℝ) - 1) := one_div_le_one_div_of_le (by linarith) (by linarith)
          linarith
        have hpos : 0 < 1 - 1 / ((gnorm π : ℝ) - 1) := by
          have : 1 / ((gnorm π : ℝ) - 1) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
          linarith
        exact inv_anti₀ hpos h1
    have hS1_bd : ∏ π ∈ S1, (1 - ω π)⁻¹ ≤
        (∏ π ∈ S1, ∏ q ∈ fib π, (1 - 1 / ((gnorm q : ℝ) - 1))⁻¹) *
        (∏ π ∈ S1, (1 + 1 / (((gnorm π : ℝ) - 1) * ((gnorm π : ℝ) - 3)))) := by
      rw [← Finset.prod_mul_distrib]
      refine prod_le_prod_real S1 _ _ (fun π hπ => ?_) (fun π hπ => ?_)
      · have hπP := (Finset.mem_filter.1 (Finset.mem_filter.1 hπ).1).1
        have hpr := (Finset.mem_filter.1 hπ).2
        have hωπ := hω π hπP
        rw [ite_eq_left_iff.2 (fun h => absurd hpr h)] at hωπ
        have h5 : (5 : ℝ) ≤ (gnorm π : ℝ) := by exact_mod_cast (mem_sievePrimesII_spec hπP).2.2.1
        have : 0 < 1 - ω π := by
          have : 2 / ((gnorm π : ℝ) - 1) ≤ 2 / 4 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
          linarith
        positivity
      · have hπP := (Finset.mem_filter.1 (Finset.mem_filter.1 hπ).1).1
        have hpr := (Finset.mem_filter.1 hπ).2
        have hωπ := hω π hπP
        rw [ite_eq_left_iff.2 (fun h => absurd hpr h)] at hωπ
        have h5 : (5 : ℝ) ≤ (gnorm π : ℝ) := by exact_mod_cast (mem_sievePrimesII_spec hπP).2.2.1
        have hfib_prod : ∏ q ∈ fib π, (1 - 1 / ((gnorm q : ℝ) - 1))⁻¹ =
            ((1 - 1 / ((gnorm π : ℝ) - 1))⁻¹) ^ 2 := by
          have hconst : ∀ q ∈ fib π, (1 - 1 / ((gnorm q : ℝ) - 1))⁻¹ = (1 - 1 / ((gnorm π : ℝ) - 1))⁻¹ := by
            intro q hq
            dsimp only [fib] at hq; rw [ite_eq_left_iff.2 (fun h => absurd hpr h)] at hq
            rw [(Finset.mem_filter.1 hq).2]
          rw [Finset.prod_congr rfl hconst, Finset.prod_const, hfib_card1 π hπ]
        rw [hfib_prod]
        have hle1 : (1 - ω π)⁻¹ ≤ (1 - 2 / ((gnorm π : ℝ) - 1))⁻¹ := by
          have hpos : 0 < 1 - 2 / ((gnorm π : ℝ) - 1) := by
            have : 2 / ((gnorm π : ℝ) - 1) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
            linarith
          exact inv_anti₀ hpos (by linarith)
        have halg : (1 - 2 / ((gnorm π : ℝ) - 1))⁻¹ =
            ((1 - 1 / ((gnorm π : ℝ) - 1))⁻¹) ^ 2 *
              (1 + 1 / (((gnorm π : ℝ) - 1) * ((gnorm π : ℝ) - 3))) := by
          set x : ℝ := (gnorm π : ℝ)
          have h1 : x - 1 ≠ 0 := by linarith
          have h2 : x - 2 ≠ 0 := by linarith
          have h3 : x - 3 ≠ 0 := by linarith
          have ha : 1 - 2 / (x - 1) = (x - 3) / (x - 1) := by field_simp [h1]; ring
          have hb : 1 - 1 / (x - 1) = (x - 2) / (x - 1) := by field_simp [h1]; ring
          rw [ha, hb, inv_div, inv_div]; field_simp [h1, h2, h3]; ring
        linarith
    -- Combine S1 and S3 fibers inside A using disjointness + positivity (each factor ≥ 1)!
    have hbiU_le : (∏ π ∈ S1, ∏ q ∈ fib π, (1 - 1 / ((gnorm q : ℝ) - 1))⁻¹) *
        (∏ π ∈ S3, ∏ q ∈ fib π, (1 - 1 / ((gnorm q : ℝ) - 1))⁻¹) ≤
        ∏ q ∈ A, (1 - 1 / ((gnorm q : ℝ) - 1))⁻¹ := by
      rw [← Finset.prod_union hS_disj, ← hS_part, ← Finset.prod_biUnion (fun a ha b hb hne => hfib_disj a ha b hb hne)]
      have hsubA : S.biUnion fib ⊆ A := Finset.biUnion_subset.2 hfib_sub
      rw [← Finset.prod_sdiff hsubA]
      have hge1 : ∀ q ∈ A, (1 : ℝ) ≤ (1 - 1 / ((gnorm q : ℝ) - 1))⁻¹ := fun q hq => by
        have h5 : (5 : ℝ) ≤ (gnorm q : ℝ) := by exact_mod_cast (Finset.mem_filter.1 hq).2
        have hpos : 0 < 1 - 1 / ((gnorm q : ℝ) - 1) := by
          have : 1 / ((gnorm q : ℝ) - 1) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
          linarith
        have hle1 : 1 - 1 / ((gnorm q : ℝ) - 1) ≤ 1 := by
          have : 0 ≤ 1 / ((gnorm q : ℝ) - 1) := div_nonneg (by norm_num) (by linarith)
          linarith
        exact (one_le_inv₀ hpos).2 hle1
      have h1 : (1 : ℝ) ≤ ∏ q ∈ A \ S.biUnion fib, (1 - 1 / ((gnorm q : ℝ) - 1))⁻¹ := by
        have := prod_le_prod_real (A \ S.biUnion fib) (fun _ => 1) (fun q => (1 - 1 / ((gnorm q : ℝ) - 1))⁻¹)
          (fun _ _ => by norm_num) (fun q hq => hge1 q (Finset.mem_sdiff.1 hq).1)
        simpa using this
      have hnn : 0 ≤ ∏ q ∈ S.biUnion fib, (1 - 1 / ((gnorm q : ℝ) - 1))⁻¹ :=
        Finset.prod_nonneg fun q hq => by linarith [hge1 q (hsubA hq)]
      calc ∏ q ∈ S.biUnion fib, (1 - 1 / ((gnorm q : ℝ) - 1))⁻¹
          = 1 * ∏ q ∈ S.biUnion fib, (1 - 1 / ((gnorm q : ℝ) - 1))⁻¹ := (one_mul _).symm
        _ ≤ (∏ q ∈ A \ S.biUnion fib, (1 - 1 / ((gnorm q : ℝ) - 1))⁻¹) *
            ∏ q ∈ S.biUnion fib, (1 - 1 / ((gnorm q : ℝ) - 1))⁻¹ :=
              mul_le_mul_of_nonneg_right h1 hnn
    -- Bound tail product ∏_{π ∈ S1} (1 + 1/((p-1)(p-3))) ≤ exp(4 / log w₁) ≤ 1 + Cexp / log w₁!
    have htail_bd : ∏ π ∈ S1, (1 + 1 / (((gnorm π : ℝ) - 1) * ((gnorm π : ℝ) - 3))) ≤
        1 + Cexp / Real.log w₁ := by
      have hexp1 : ∏ π ∈ S1, (1 + 1 / (((gnorm π : ℝ) - 1) * ((gnorm π : ℝ) - 3))) ≤
          Real.exp (∑ π ∈ S1, 1 / (((gnorm π : ℝ) - 1) * ((gnorm π : ℝ) - 3))) := by
        rw [Real.exp_sum]
        refine prod_le_prod_real S1 _ _ (fun π hπ => ?_) (fun π _ => by linarith [Real.add_one_le_exp (1 / (((gnorm π : ℝ) - 1) * ((gnorm π : ℝ) - 3)))])
        have h5 : (5 : ℝ) ≤ (gnorm π : ℝ) := by exact_mod_cast (mem_sievePrimesII_spec (Finset.mem_filter.1 (Finset.mem_filter.1 hπ).1).1).2.2.1
        have : 0 ≤ 1 / (((gnorm π : ℝ) - 1) * ((gnorm π : ℝ) - 3)) := div_nonneg (by norm_num) (by nlinarith)
        linarith
      have hsum_le : ∑ π ∈ S1, 1 / (((gnorm π : ℝ) - 1) * ((gnorm π : ℝ) - 3)) ≤ 4 / Real.log w₁ := by
        have hinj : Set.InjOn gnorm (S1 : Set GaussianInt) := by
          intro a ha b hb heq
          by_contra hne
          have hcop := sievePrimesII_coprime_gnorm (Finset.mem_filter.1 (Finset.mem_filter.1 ha).1).1
            (Finset.mem_filter.1 (Finset.mem_filter.1 hb).1).1 hne
          rw [heq, Nat.coprime_self] at hcop
          have := (mem_sievePrimesII_spec (Finset.mem_filter.1 (Finset.mem_filter.1 hb).1).1).2.2.1; omega
        set W5 : ℕ := max 5 W
        have hsub : S1.image gnorm ⊆ Finset.Icc W5 Z := by
          intro n hn
          rcases Finset.mem_image.1 hn with ⟨π, hπ, rfl⟩
          have hπA := hA_mem π (Finset.mem_filter.1 hπ).1
          rcases Finset.mem_filter.1 hπA with ⟨hπAn, h5⟩
          rcases Finset.mem_filter.1 hπAn with ⟨hπP, hW⟩
          have hZ := (mem_gPrimaryPrimes.1 hπP).2
          exact Finset.mem_Icc.2 ⟨max_le h5 hW, by omega⟩
        have hstep_n : ∀ n ∈ Finset.Icc W5 Z,
            1 / (((n : ℝ) - 1) * ((n : ℝ) - 3)) ≤ 1 / ((n : ℝ) - 3) - 1 / ((n : ℝ) - 2) := by
          intro n hn
          have hn5 : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_left 5 W).trans (Finset.mem_Icc.1 hn).1
          have hdiff : 1 / ((n : ℝ) - 3) - 1 / ((n : ℝ) - 2) = 1 / (((n : ℝ) - 2) * ((n : ℝ) - 3)) := by
            field_simp [(show (n : ℝ) - 3 ≠ 0 by linarith), (show (n : ℝ) - 2 ≠ 0 by linarith)]; ring
          rw [hdiff]
          exact one_div_le_one_div_of_le (by nlinarith) (by nlinarith)
        have htel : ∑ n ∈ Finset.Icc W5 Z, (1 / ((n : ℝ) - 3) - 1 / ((n : ℝ) - 2)) ≤ 1 / ((W5 : ℝ) - 3) := by
          by_cases hle : W5 ≤ Z
          · have hid : ∀ k : ℕ, ∑ n ∈ Finset.Icc W5 (W5 + k), (1 / ((n : ℝ) - 3) - 1 / ((n : ℝ) - 2)) =
                1 / ((W5 : ℝ) - 3) - 1 / (((W5 + k : ℕ) : ℝ) - 2) := by
              intro k; induction k with
              | zero => simp [Finset.Icc_self]
              | succ m ih =>
                have hI : Finset.Icc W5 (W5 + (m + 1)) = insert (W5 + (m + 1)) (Finset.Icc W5 (W5 + m)) := by
                  ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                rw [hI, Finset.sum_insert (by simp), ih]; push_cast; ring
            have hres := hid (Z - W5); rw [show W5 + (Z - W5) = Z by omega] at hres
            have hZ5 : (5 : ℝ) ≤ (Z : ℝ) := by exact_mod_cast (le_max_left 5 W).trans hle
            have : 0 ≤ 1 / ((Z : ℝ) - 2) := div_nonneg (by norm_num) (by linarith)
            linarith
          · rw [Finset.Icc_eq_empty hle, Finset.sum_empty]
            have hW5 : (5 : ℝ) ≤ (W5 : ℝ) := by exact_mod_cast le_max_left 5 W
            exact div_nonneg (by norm_num) (by linarith)
        have hW5_bd : 1 / ((W5 : ℝ) - 3) ≤ 4 / Real.log w₁ := by
          have hW5_ge5 : (5 : ℝ) ≤ (W5 : ℝ) := by exact_mod_cast le_max_left 5 W
          have hW5_ge_w : w₁ ≤ (W5 : ℝ) := (Nat.le_ceil w₁).trans (by exact_mod_cast (le_max_right 2 ⌈w₁⌉₊).trans (le_max_right 5 W))
          have hlog_le_w : Real.log w₁ ≤ w₁ := by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < w₁)]
          rw [div_le_div_iff₀ (by linarith) hlogw_pos]
          linarith
        calc ∑ π ∈ S1, 1 / (((gnorm π : ℝ) - 1) * ((gnorm π : ℝ) - 3))
            = ∑ n ∈ S1.image gnorm, 1 / (((n : ℝ) - 1) * ((n : ℝ) - 3)) :=
              (Finset.sum_image (f := fun n : ℕ => 1 / (((n : ℝ) - 1) * ((n : ℝ) - 3))) hinj).symm
          _ ≤ ∑ n ∈ Finset.Icc W5 Z, 1 / (((n : ℝ) - 1) * ((n : ℝ) - 3)) :=
              Finset.sum_le_sum_of_subset_of_nonneg (f := fun n : ℕ => 1 / (((n : ℝ) - 1) * ((n : ℝ) - 3))) hsub fun n hn _ => by
                have hn5 : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_left 5 W).trans (Finset.mem_Icc.1 hn).1
                exact div_nonneg (by norm_num) (by nlinarith)
          _ ≤ ∑ n ∈ Finset.Icc W5 Z, (1 / ((n : ℝ) - 3) - 1 / ((n : ℝ) - 2)) := Finset.sum_le_sum hstep_n
          _ ≤ 1 / ((W5 : ℝ) - 3) := htel
          _ ≤ 4 / Real.log w₁ := hW5_bd
      have h4_le_6 : 4 / Real.log w₁ ≤ 8 := by rw [div_le_iff₀ hlogw_pos]; linarith
      have hexp_lin : ∀ x : ℝ, 0 ≤ x → x ≤ 6 → Real.exp x ≤ 1 + Real.exp 6 * x := by
        intro x hx0 hx6
        have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
        have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos x).le
        rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos x).ne'] at h2
        have h3 : Real.exp x ≤ Real.exp 6 := Real.exp_le_exp.2 hx6
        nlinarith
      -- Wait: 4 / log 2 ≈ 5.77 < 6!
      have h4_lt_6 : 4 / Real.log w₁ ≤ 6 := by
        have hlogw_gt : (2 / 3 : ℝ) ≤ Real.log w₁ := by
          have : (2 / 3 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
          exact le_trans this.le (Real.log_le_log (by norm_num) hw₁)
        rw [div_le_iff₀ hlogw_pos]; linarith
      calc ∏ π ∈ S1, (1 + 1 / (((gnorm π : ℝ) - 1) * ((gnorm π : ℝ) - 3)))
          ≤ Real.exp (4 / Real.log w₁) := hexp1.trans (Real.exp_le_exp.2 hsum_le)
        _ ≤ 1 + Real.exp 6 * (4 / Real.log w₁) := hexp_lin (4 / Real.log w₁) (by positivity) h4_lt_6
        _ = 1 + Cexp / Real.log w₁ := by dsimp only [Cexp]; ring
    -- Combine gMertens_prod_upper + log(Z)/log(W) bound + htail_bd!
    have hmA := hmert W Z hW2 hW_le_Z
    have hlogW_ge : Real.log w₁ ≤ Real.log (W : ℝ) :=
      Real.log_le_log (by linarith) ((Nat.le_ceil w₁).trans (by exact_mod_cast le_max_right 2 ⌈w₁⌉₊))
    have hlogZ_le : Real.log (Z : ℝ) ≤ Real.log z₁ + 1 := by
      have hZ2 : (Z : ℝ) ≤ 2 * z₁ := by
        have hfl : (⌊z₁⌋₊ : ℝ) ≤ z₁ := Nat.floor_le (by linarith)
        dsimp only [Z]; push_cast; linarith
      have h1 := Real.log_le_log (by exact_mod_cast (by omega : 0 < Z)) hZ2
      rw [Real.log_mul (by norm_num) (by linarith)] at h1
      have hlog2_le1 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hratio_bd : Real.log (Z : ℝ) / Real.log (W : ℝ) ≤
        (Real.log z₁ / Real.log w₁) * (1 + 1 / Real.log w₁) := by
      have h1 : Real.log (Z : ℝ) / Real.log (W : ℝ) ≤ (Real.log z₁ + 1) / Real.log w₁ :=
        (div_le_div_of_nonneg_right hlogZ_le (by linarith)).trans
          (div_le_div_of_nonneg_left (by linarith) hlogw_pos hlogW_ge)
      have h2 : (Real.log z₁ + 1) / Real.log w₁ = (Real.log z₁ / Real.log w₁) * (1 + 1 / Real.log z₁) := by
        field_simp [hlogw_pos.ne', (show Real.log z₁ ≠ 0 by linarith)]
      have h3 : 1 / Real.log z₁ ≤ 1 / Real.log w₁ := one_div_le_one_div_of_le hlogw_pos hlogz_ge
      have h4 : 0 ≤ Real.log z₁ / Real.log w₁ := div_nonneg (by linarith) hlogw_pos.le
      nlinarith
    have hlogz_pos : 0 < Real.log z₁ := lt_of_lt_of_le hlogw_pos hlogz_ge
    have hlogW_pos : 0 < Real.log (W : ℝ) := lt_of_lt_of_le hlogw_pos hlogW_ge
    have hL0W : 1 + L0 / Real.log (W : ℝ) ≤ 1 + L0 / Real.log w₁ := by
      have := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ L0 by linarith) hlogw_pos hlogW_ge; linarith
    have hinv_le2 : 1 / Real.log w₁ ≤ 2 := by rw [div_le_iff₀ hlogw_pos]; linarith
    have hmA_bd : ∏ q ∈ A, (1 - 1 / ((gnorm q : ℝ) - 1))⁻¹ ≤
        (Real.log z₁ / Real.log w₁) * (1 + L1 / Real.log w₁) := by
      have hprod1 : (1 + 1 / Real.log w₁) * (1 + L0 / Real.log w₁) ≤ 1 + L1 / Real.log w₁ := by
        have hsq : (1 / Real.log w₁) * (L0 / Real.log w₁) ≤ (2 * L0) / Real.log w₁ := by
          have : 0 ≤ L0 / Real.log w₁ := by positivity
          calc (1 / Real.log w₁) * (L0 / Real.log w₁) ≤ 2 * (L0 / Real.log w₁) :=
                mul_le_mul_of_nonneg_right hinv_le2 this
            _ = (2 * L0) / Real.log w₁ := by ring
        dsimp only [L1]
        have heq : (1 + 1 / Real.log w₁) * (1 + L0 / Real.log w₁) =
            1 + 1 / Real.log w₁ + L0 / Real.log w₁ + (1 / Real.log w₁) * (L0 / Real.log w₁) := by ring
        have heq2 : 1 + (1 + L0 + 2 * L0) / Real.log w₁ =
            1 + 1 / Real.log w₁ + L0 / Real.log w₁ + (2 * L0) / Real.log w₁ := by ring
        linarith
      calc ∏ q ∈ A, (1 - 1 / ((gnorm q : ℝ) - 1))⁻¹
          ≤ (Real.log (Z : ℝ) / Real.log (W : ℝ)) * (1 + L0 / Real.log (W : ℝ)) := hmA
        _ ≤ ((Real.log z₁ / Real.log w₁) * (1 + 1 / Real.log w₁)) * (1 + L0 / Real.log w₁) :=
            mul_le_mul hratio_bd hL0W (by positivity) (by positivity)
        _ = (Real.log z₁ / Real.log w₁) * ((1 + 1 / Real.log w₁) * (1 + L0 / Real.log w₁)) := by ring
        _ ≤ (Real.log z₁ / Real.log w₁) * (1 + L1 / Real.log w₁) :=
            mul_le_mul_of_nonneg_left hprod1 (by positivity)
    have hprod2 : (1 + L1 / Real.log w₁) * (1 + Cexp / Real.log w₁) ≤ 1 + L_M / Real.log w₁ := by
      have hsq : (L1 / Real.log w₁) * (Cexp / Real.log w₁) ≤ (2 * L1 * Cexp) / Real.log w₁ := by
        have h1 : L1 / Real.log w₁ ≤ 2 * L1 := by
          have : L1 / Real.log w₁ = L1 * (1 / Real.log w₁) := by ring
          rw [this]; nlinarith [show 0 ≤ L1 by dsimp only [L1]; linarith]
        have h2 : 0 ≤ Cexp / Real.log w₁ := by dsimp only [Cexp]; positivity
        calc (L1 / Real.log w₁) * (Cexp / Real.log w₁) ≤ (2 * L1) * (Cexp / Real.log w₁) :=
              mul_le_mul_of_nonneg_right h1 h2
          _ = (2 * L1 * Cexp) / Real.log w₁ := by ring
      dsimp only [L_M]
      have hpos_r : 0 ≤ 1 / Real.log w₁ := by positivity
      have heq1 : (1 + L1 / Real.log w₁) * (1 + Cexp / Real.log w₁) =
          1 + L1 / Real.log w₁ + Cexp / Real.log w₁ + (L1 / Real.log w₁) * (Cexp / Real.log w₁) := by ring
      have heq2 : 1 + (L1 + Cexp + 2 * L1 * Cexp + 1) / Real.log w₁ =
          1 + L1 / Real.log w₁ + Cexp / Real.log w₁ + (2 * L1 * Cexp) / Real.log w₁ + 1 / Real.log w₁ := by ring
      linarith
    calc ∏ p ∈ S, (1 - ω p)⁻¹
        = (∏ p ∈ S1, (1 - ω p)⁻¹) * (∏ p ∈ S3, (1 - ω p)⁻¹) := by rw [hS_part, Finset.prod_union hS_disj]
      _ ≤ ((∏ π ∈ S1, ∏ q ∈ fib π, (1 - 1 / ((gnorm q : ℝ) - 1))⁻¹) *
            (∏ π ∈ S1, (1 + 1 / (((gnorm π : ℝ) - 1) * ((gnorm π : ℝ) - 3))))) *
          (∏ π ∈ S3, ∏ q ∈ fib π, (1 - 1 / ((gnorm q : ℝ) - 1))⁻¹) :=
          mul_le_mul hS1_bd hS3_bd (Finset.prod_nonneg fun π hπ => by
            have hπP := (Finset.mem_filter.1 (Finset.mem_filter.1 hπ).1).1
            have hnp := (Finset.mem_filter.1 hπ).2
            have hωπ := hω π hπP; rw [ite_eq_right_iff.2 (fun h => absurd h hnp)] at hωπ
            have h5 : (5 : ℝ) ≤ (gnorm π : ℝ) := by exact_mod_cast (mem_sievePrimesII_spec hπP).2.2.1
            have : 0 < 1 - ω π := by have : 1 / (gnorm π : ℝ) ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) h5; linarith
            positivity) (mul_nonneg (Finset.prod_nonneg fun π hπ => Finset.prod_nonneg fun q hq => by
              have h5 : (5 : ℝ) ≤ (gnorm q : ℝ) := by exact_mod_cast (Finset.mem_filter.1 (hfib_sub π (Finset.mem_filter.1 hπ).1 hq)).2
              have : 0 < 1 - 1 / ((gnorm q : ℝ) - 1) := by have : 1 / ((gnorm q : ℝ) - 1) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith); linarith
              positivity) (Finset.prod_nonneg fun π hπ => by
              have h5 : (5 : ℝ) ≤ (gnorm π : ℝ) := by exact_mod_cast (mem_sievePrimesII_spec (Finset.mem_filter.1 (Finset.mem_filter.1 hπ).1).1).2.2.1
              have : 0 ≤ 1 / (((gnorm π : ℝ) - 1) * ((gnorm π : ℝ) - 3)) := div_nonneg (by norm_num) (by nlinarith)
              linarith))
      _ = ((∏ π ∈ S1, ∏ q ∈ fib π, (1 - 1 / ((gnorm q : ℝ) - 1))⁻¹) *
            (∏ π ∈ S3, ∏ q ∈ fib π, (1 - 1 / ((gnorm q : ℝ) - 1))⁻¹)) *
          (∏ π ∈ S1, (1 + 1 / (((gnorm π : ℝ) - 1) * ((gnorm π : ℝ) - 3)))) := by ring
      _ ≤ (∏ q ∈ A, (1 - 1 / ((gnorm q : ℝ) - 1))⁻¹) * (1 + Cexp / Real.log w₁) :=
          mul_le_mul hbiU_le htail_bd (Finset.prod_nonneg fun π hπ => by
            have h5 : (5 : ℝ) ≤ (gnorm π : ℝ) := by exact_mod_cast (mem_sievePrimesII_spec (Finset.mem_filter.1 (Finset.mem_filter.1 hπ).1).1).2.2.1
            have : 0 ≤ 1 / (((gnorm π : ℝ) - 1) * ((gnorm π : ℝ) - 3)) := div_nonneg (by norm_num) (by nlinarith)
            linarith) (Finset.prod_nonneg fun q hq => by
            have h5 : (5 : ℝ) ≤ (gnorm q : ℝ) := by exact_mod_cast (Finset.mem_filter.1 hq).2
            have : 0 < 1 - 1 / ((gnorm q : ℝ) - 1) := by have : 1 / ((gnorm q : ℝ) - 1) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith); linarith
            positivity)
      _ ≤ ((Real.log z₁ / Real.log w₁) * (1 + L1 / Real.log w₁)) * (1 + Cexp / Real.log w₁) :=
          mul_le_mul_of_nonneg_right hmA_bd (by dsimp only [Cexp]; positivity)
      _ = (Real.log z₁ / Real.log w₁) * ((1 + L1 / Real.log w₁) * (1 + Cexp / Real.log w₁)) := by ring
      _ ≤ (Real.log z₁ / Real.log w₁) * (1 + L_M / Real.log w₁) :=
          mul_le_mul_of_nonneg_left hprod2 (by positivity)

end

end FouvryIwaniec1997
