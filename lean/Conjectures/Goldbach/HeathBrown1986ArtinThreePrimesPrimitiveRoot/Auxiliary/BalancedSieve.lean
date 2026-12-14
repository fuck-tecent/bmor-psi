import Conjectures.Goldbach.CentralSieveUpper

/-!
Adapted from gfhdhytghd, HeathBrownArtinFixedBaseLimsup/BalancedSieve.lean,
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/cafcb575bf3b60dc26f013841b6a3de2c7675ec9
SPDX-License-Identifier: Apache-2.0
Modified by Tazocin for this proof. Module paths and local namespaces
are separated so this supporting sieve can be checked from source.
-/

/-!
# A uniform upper sieve for r and A r + 1

Adapted from CentralSieveUpper (subfish-zhou, bda6b09d2) and
Brun1919TwinPrimesReciprocalConvergence (icy1414213562-web, 6bf66cdd0),
using OpenAI's Problem337 Selberg sieve (Apache-2.0).
Over a prime field the product r (A r + 1) has one root if the prime
divides A and two roots otherwise. The Chinese remainder theorem gives
the Goldbach sieve density at every squarefree modulus. The product
of local corrections for A = 4 q is bounded independently of the prime q.
-/

noncomputable section
namespace HBFixedSieve.Balanced
open Finset Filter OAI.Problem337

def pairs (A N : ℕ) : Finset ℕ :=
  (Icc 2 N).filter (fun r => r.Prime ∧ (A * r + 1).Prime)

private def Roots (A d : ℕ) :=
  {x : ZMod d // x * ((A : ZMod d) * x + 1) = 0}

private lemma roots_mul (A a b : ℕ) (hab : a.Coprime b) :
    Nat.card (Roots A (a*b)) = Nat.card (Roots A a) * Nat.card (Roots A b) := by
  let e := ZMod.chineseRemainder hab
  rw [← Nat.card_prod]
  apply Nat.card_congr
  apply (Equiv.subtypeEquiv e.toEquiv ?_).trans Equiv.subtypeProdEquivProd
  intro x
  change x * ((A : ZMod (a*b)) * x + 1) = 0 ↔
    (e x).1 * ((A : ZMod a) * (e x).1 + 1) = 0 ∧
      (e x).2 * ((A : ZMod b) * (e x).2 + 1) = 0
  have h := e.injective.eq_iff (a := x * ((A : ZMod (a*b)) * x + 1)) (b := 0)
  simpa only [map_mul, map_add, map_natCast, map_zero, map_one, Prod.ext_iff, Prod.fst_mul,
    Prod.snd_mul, Prod.fst_add, Prod.snd_add, Prod.fst_natCast, Prod.snd_natCast,
    Prod.fst_one, Prod.snd_one, Prod.fst_zero, Prod.snd_zero] using h.symm

private lemma roots_prime (A p : ℕ) (hp : p.Prime) :
    Nat.card (Roots A p) = goldbachSieveRootCount A p := by
  let : Fact p.Prime := ⟨hp⟩
  unfold Roots
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, goldbachSieveRootCount_prime _ _ hp]
  by_cases h : p ∣ A
  · have hroots : (univ.filter fun x : ZMod p => x * ((A : ZMod p) * x + 1) = 0) = {0} := by
      ext x
      simp [(ZMod.natCast_eq_zero_iff A p).mpr h]
    rw [hroots, card_singleton]
    simp [h]
  have hA : (A : ZMod p) ≠ 0 := (ZMod.natCast_eq_zero_iff A p).not.mpr h
  have hroots : (univ.filter fun x : ZMod p => x * ((A : ZMod p) * x + 1) = 0) =
      {0, -(A : ZMod p)⁻¹} := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mul_eq_zero, mem_insert, mem_singleton]
    refine or_congr_right ?_
    constructor
    · intro hx
      apply mul_left_cancel₀ hA
      rw [mul_neg, mul_inv_cancel₀ hA]
      exact eq_neg_iff_add_eq_zero.mpr hx
    · rintro rfl
      rw [mul_neg, mul_inv_cancel₀ hA, neg_add_cancel]
  simp only [hroots, h, ↓reduceIte]
  simp [Ne.symm (neg_ne_zero.mpr (inv_ne_zero hA))]

private lemma roots_prod (A : ℕ) (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    Nat.card (Roots A (∏ p ∈ s, p)) = goldbachSieveRootCount A (∏ p ∈ s, p) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty, goldbachSieveRootCount_one]
    have e : Roots A 1 ≃ ZMod 1 := Equiv.subtypeUnivEquiv (fun x => Subsingleton.elim _ _)
    rw [Nat.card_congr e, Nat.card_zmod]
  | @insert p s hp ih =>
    have hpp := hs p (mem_insert_self p s)
    have hsp : ∀ q ∈ s, q.Prime := fun q hq => hs q (mem_insert_of_mem hq)
    have hc : p.Coprime (∏ q ∈ s, q) := by
      apply Nat.Coprime.prod_right
      intro q hq
      exact (Nat.coprime_primes hpp (hsp q hq)).mpr fun heq => hp (heq ▸ hq)
    rw [prod_insert hp, roots_mul _ _ _ hc, roots_prime _ _ hpp, ih hsp,
      goldbachSieveRootCount_mul _ _ _ hc]

private lemma roots_count (A d : ℕ) [NeZero d] (hd : Squarefree d) :
    (univ.filter (fun x : ZMod d => x * ((A : ZMod d) * x + 1) = 0)).card =
      goldbachSieveRootCount A d := by
  have hr := roots_prod A d.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)
  rw [Nat.prod_primeFactors_of_squarefree hd] at hr
  unfold Roots at hr
  rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at hr

private lemma discrepancy (A N d : ℕ) [NeZero d] (hd : Squarefree d) :
    |(((Icc 1 N).filter (fun n => d ∣ n * (A * n + 1))).card : ℝ) -
      goldbachSieveDensity A d * ((Icc 1 N).card : ℝ)| ≤
        goldbachSieveRootCount A d := by
  have hcard : (Icc 1 N).card = N := by simp
  have hI : Icc 1 N = Ico 1 (1 + N) := by
    ext n
    simp only [mem_Icc, mem_Ico]
    omega
  have hfilter : (Icc 1 N).filter (fun n => d ∣ n * (A * n + 1)) =
      (Ico 1 (1 + N)).filter
        (fun n : ℕ => (n : ZMod d) * ((A : ZMod d) * (n : ZMod d) + 1) = 0) := by
    rw [← hI]
    apply filter_congr
    intro n _
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_mul]
  have hdisc := zmod_predicate_Ico_discrepancy d
    (fun x : ZMod d => x * ((A : ZMod d) * x + 1) = 0) 1 N
  have hdens : (N : ℝ) * (goldbachSieveRootCount A d : ℝ) / (d : ℝ) =
      goldbachSieveDensity A d * (N : ℝ) := by
    rw [goldbachSieveDensity_apply]
    ring
  rw [hfilter, hcard]
  rwa [roots_count A d hd, hdens] at hdisc

private def sieve (A N P : ℕ) (hA : 2 ∣ A) (hP : Squarefree P) : BoundingSieve :=
  PrimePairSieve.imageSieve (Icc 1 N) (fun x => x * (A * x + 1)) P hP
    (goldbachSieveDensity A) (goldbachSieveDensity_isMultiplicative A)
    (fun p hp _ => goldbachSieveDensity_prime_pos A p hp)
    (fun p hp _ => goldbachSieveDensity_prime_lt_one A p hp (fun _ => hA))

private lemma sieve_normalizer (A N P z : ℕ) (hA : 2 ∣ A) (hP : Squarefree P) :
    SelbergOptimal.normalizer (sieve A N P hA hP) z = GoldbachSelberg.denominator A P z := by
  unfold SelbergOptimal.normalizer GoldbachSelberg.denominator
  apply Finset.sum_congr rfl
  intro d _
  rw [BoundingSieve.selbergTerms_apply]
  rfl

private lemma rem_lcm_bound (A N P : ℕ) (hA : 2 ∣ A) (hP : Squarefree P)
    (a : ℕ) (ha : a ∈ P.divisors) (b : ℕ) (hb : b ∈ P.divisors) :
    |(sieve A N P hA hP).rem (Nat.lcm a b)| ≤
      (2 : ℝ) ^ a.primeFactors.card * (2 : ℝ) ^ b.primeFactors.card := by
  let : NeZero a := ⟨(Nat.pos_of_mem_divisors ha).ne'⟩
  let : NeZero b := ⟨(Nat.pos_of_mem_divisors hb).ne'⟩
  let : NeZero (Nat.lcm a b) := ⟨Nat.lcm_ne_zero (NeZero.ne a) (NeZero.ne b)⟩
  have ha' := Nat.dvd_of_mem_divisors ha
  have hb' := Nat.dvd_of_mem_divisors hb
  have ha2 := goldbachSieveRootCount_le_two_pow A a (hP.squarefree_of_dvd ha')
  have hb2 := goldbachSieveRootCount_le_two_pow A b (hP.squarefree_of_dvd hb')
  have hrem : |(sieve A N P hA hP).rem (Nat.lcm a b)| ≤
      (goldbachSieveRootCount A (Nat.lcm a b) : ℝ) := by
    unfold sieve
    rw [PrimePairSieve.imageSieve_rem]
    exact discrepancy A N (Nat.lcm a b) (hP.squarefree_of_dvd (Nat.lcm_dvd ha' hb'))
  calc
    _ ≤ (goldbachSieveRootCount A (Nat.lcm a b) : ℝ) := hrem
    _ ≤ (goldbachSieveRootCount A a : ℝ) * goldbachSieveRootCount A b := by
      exact_mod_cast goldbachSieveRootCount_lcm_le A a b
    _ ≤ _ := by exact_mod_cast Nat.mul_le_mul ha2 hb2

private lemma coprime_primorial {p y : ℕ} (hp : p.Prime) (hpy : y < p) :
    (primorial y).Coprime p := by
  apply Nat.Coprime.symm
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  have hm := Nat.mem_primeFactors.mpr ⟨hp, hd, primorial_ne_zero y⟩
  rw [primeFactors_primorial] at hm
  exact hpy.not_ge (Nat.mem_primesLE.mp hm).1

private lemma pairs_sifted {A : ℕ} (hA : 2 ∣ A) (hA0 : 0 < A)
    (N y : ℕ) {z : ℕ} (hz : 1 ≤ z) :
    ((pairs A N).card : ℝ) ≤ (N : ℝ) / GoldbachSelberg.denominator A (primorial y) z +
        (z : ℝ) ^ 2 * (1 + Real.log (z : ℝ)) ^ 4 + (y : ℝ) := by
  let sifted := (Icc 1 N).filter (fun x => (primorial y).Coprime (x * (A * x + 1)))
  let s := sieve A N (primorial y) hA (squarefree_primorial y)
  have he := SelbergOptimal.siftedSum_le_log_error s hz
    (rem_lcm_bound A N (primorial y) hA (squarefree_primorial y))
  have hsum : s.siftedSum = (sifted.card : ℝ) :=
    PrimePairSieve.imageSieve_siftedSum _ _ _ _ _ _ _ _
  have hmass : s.totalMass = (N : ℝ) := by
    simp [s, sieve, PrimePairSieve.imageSieve]
  have hnorm := sieve_normalizer A N (primorial y) z hA (squarefree_primorial y)
  change SelbergOptimal.normalizer s z = _ at hnorm
  rw [hsum, hmass, hnorm] at he
  have hsub : pairs A N ⊆ sifted ∪ Icc 1 y := by
    intro p hp
    obtain ⟨hpI, hp1, hp2⟩ := mem_filter.mp hp
    obtain ⟨hpge, hple⟩ := mem_Icc.mp hpI
    by_cases hpy : p ≤ y
    · exact mem_union_right _ (mem_Icc.mpr ⟨by omega, hpy⟩)
    apply mem_union_left
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hple⟩, ?_⟩
    have hle : p ≤ A * p := Nat.le_mul_of_pos_left _ hA0
    exact (coprime_primorial hp1 (by omega)).mul_right (coprime_primorial hp2 (by omega))
  have hcard : (pairs A N).card ≤ sifted.card + y := by
    exact (card_le_card hsub).trans ((card_union_le _ _).trans_eq (by simp))
  exact (show ((pairs A N).card : ℝ) ≤ (sifted.card : ℝ) + y by exact_mod_cast hcard).trans
    (add_le_add_left he _)

private lemma singular_le {q : ℕ} (hq : q.Prime) : CentralSelberg.singular (4*q) ≤ 2 := by
  unfold CentralSelberg.singular
  have h4 : Nat.primeFactors 4 = {2} := Nat.primeFactors_prime_pow (k := 2) (by decide) Nat.prime_two
  rw [Nat.primeFactors_mul (by decide) hq.ne_zero, h4, hq.primeFactors, filter_union]
  by_cases h : 2 < q
  · have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast (show 3 ≤ q from h)
    have hq2 : 1 ≤ (q : ℝ) - 2 := by linarith
    have hv : 1 / ((q : ℝ) - 2) ≤ 1 := (one_div_le_one_div_of_le one_pos hq2).trans_eq (by norm_num)
    have heq : (1 : ℝ) + 1 / ((q : ℝ) - 2) ≤ 2 := by linarith only [hv]
    simpa [filter_singleton, h] using heq
  · simp [filter_singleton, h]

/-- The bound is uniform in the prime q, since the extra local factor
at q is at most two. -/
theorem pairs_bound : ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, q.Prime →
    ((pairs (4*q) N).card : ℝ) * (Real.log N)^2 ≤ 8210 * (N : ℝ) := by
  filter_upwards [CentralSelberg.scales, eventually_ge_atTop 2] with N hN h2
  intro q hq
  obtain ⟨y, hy, hlog, herr⟩ := hN
  have hA : 2 ∣ 4*q := dvd_mul_of_dvd_left (by decide) q
  have hA0 : 0 < 4*q := Nat.mul_pos (by decide) hq.pos
  have hz : 1 ≤ y ^ 8 := Nat.one_le_pow _ _ (by omega)
  let D := GoldbachSelberg.denominator (4*q) (primorial y) (y^8)
  have hD : 0 < D := GoldbachSelberg.denominator_pos _ _ hA (squarefree_primorial _) hz
  have hsing := CentralSelberg.singular_one_le (4*q)
  have hDen : (Real.log N)^2 ≤ 4096 * CentralSelberg.singular (4*q) * D := by
    have hp : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
    have hsq := pow_le_pow_left₀ hp hlog 2
    have hEu := CentralSelberg.euler_mass (4*q) y hA hA0
    have hcut := CentralSelberg.retained (4*q) y hA hy
    change _ ≤ 2 * CentralSelberg.singular (4*q) * CentralSelberg.mass (4*q) y at hEu
    change CentralSelberg.mass (4*q) y ≤ 2 * D at hcut
    nlinarith only [hsq, hEu, mul_le_mul_of_nonneg_left hcut
      (a := CentralSelberg.singular (4*q)) (by linarith)]
  have hmain : ((N : ℝ) / D) * (Real.log N)^2 ≤ 8192 * (N : ℝ) := by
    calc
      _ ≤ ((N : ℝ) / D) * (4096 * CentralSelberg.singular (4*q) * D) :=
        mul_le_mul_of_nonneg_left hDen (by positivity)
      _ = 4096 * (N : ℝ) * CentralSelberg.singular (4*q) := by field_simp
      _ ≤ 4096 * (N : ℝ) * 2 := mul_le_mul_of_nonneg_left (singular_le hq) (by positivity)
      _ = 8192 * (N : ℝ) := by ring
  have hcard := pairs_sifted hA hA0 N y hz
  change _ ≤ (N : ℝ)/D + _ + _ at hcard
  linarith only [mul_le_mul_of_nonneg_right hcard (sq_nonneg (Real.log N)), herr, hmain,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) y) (sq_nonneg (Real.log N))]

end HBFixedSieve.Balanced
