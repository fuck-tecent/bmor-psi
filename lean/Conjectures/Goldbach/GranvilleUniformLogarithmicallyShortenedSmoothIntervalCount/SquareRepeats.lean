import Conjectures.Goldbach.GranvilleUniformLogarithmicallyShortenedSmoothIntervalCount.SmallPart
import Conjectures.Goldbach.GranvilleDivisorCountPrimeMultiplicity

open Finset
namespace Slim

/-- The number of nontrivial squares with root at most y dividing u. -/
def squareHits (y u : ℕ) : ℕ :=
  ((Icc 2 y).filter (fun d => d ^ 2 ∣ u)).card

private def steps (A k : ℕ) : ℕ :=
  if 2 ≤ k then max 1 (k / A) else 0

private lemma steps_bound {A : ℕ} (hA : 2 ≤ A) (k : ℕ) :
    k ≤ 1 + 2 * A * steps A k := by
  by_cases hk : 2 ≤ k
  · have ha : 0 < A := by omega
    have hi : k / A < steps A k + 1 := by
      rw [steps, ite_eq_left hk]
      omega
    have ht : 1 ≤ steps A k := by
      rw [steps, ite_eq_left hk]
      exact le_max_left _ _
    calc
      k ≤ (steps A k + 1) * A := ((Nat.div_lt_iff_lt_mul ha).mp hi).le
      _ ≤ (steps A k + steps A k) * A := Nat.mul_le_mul_right _ (Nat.add_le_add_left ht _)
      _ = 2 * A * steps A k := by ring
      _ ≤ _ := Nat.le_add_left _ _
  · omega

private lemma step_square {A u y p j : ℕ} (hA : 2 ≤ A)
    (hu : 0 < u) (huy : u ≤ y ^ A)
    (hp : p.Prime) (hpy : p ≤ y)
    (hj : j ∈ Icc 1 (steps A (u.factorization p))) :
    p ^ j ∈ (Icc 2 y).filter (fun d => d ^ 2 ∣ u) := by
  obtain ⟨hj1, hj2⟩ := mem_Icc.mp hj
  have hk : 2 ≤ u.factorization p := by
    by_contra hn
    rw [steps, ite_eq_right hn] at hj2
    omega
  have hjp : j ≤ 1 ∨ j * A ≤ u.factorization p := by
    rw [steps, ite_eq_left hk] at hj2
    exact (le_max_iff.mp hj2).imp_right ((Nat.le_div_iff_mul_le (by omega : 0 < A)).mp)
  have hjy : p ^ j ≤ y := by
    rcases hjp with h1 | h2
    · rwa [show j = 1 by omega, pow_one]
    · apply (Nat.pow_le_pow_iff_left (by omega : A ≠ 0)).mp
      rw [← pow_mul]
      exact (Nat.pow_le_pow_right hp.pos h2).trans ((Nat.le_of_dvd hu (Nat.ordProj_dvd u p)).trans huy)
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le.trans (Nat.le_self_pow (by omega) p), hjy⟩, ?_⟩
  rw [← pow_mul, hp.pow_dvd_iff_le_factorization hu.ne']
  rcases hjp with h1 | h2
  · omega
  exact (Nat.mul_le_mul_left j hA).trans h2

private lemma steps_sum_le {A u y : ℕ} (hA : 2 ≤ A)
    (hu : 0 < u) (huy : u ≤ y ^ A) :
    (∑ p ∈ (Nat.primesLE y).filter (fun p => p ∣ u),
      steps A (u.factorization p)) ≤ squareHits y u := by
  let P := (Nat.primesLE y).filter (fun p => p ∣ u)
  let I := fun p => Icc 1 (steps A (u.factorization p))
  have hcount : (P.sigma I).card = ∑ p ∈ P, steps A (u.factorization p) := by
    simp [card_sigma, I, Nat.card_Icc]
  unfold squareHits
  rw [← hcount]
  apply card_le_card_of_injOn (fun a : Σ _ : ℕ, ℕ => a.1 ^ a.2)
  · rintro ⟨p,j⟩ hx
    obtain ⟨hp, hj⟩ := mem_sigma.mp hx
    obtain ⟨hpy,hp⟩ := Nat.mem_primesLE.mp (mem_filter.mp hp).1
    exact step_square hA hu huy hp hpy hj
  · rintro ⟨p,j⟩ hx ⟨q,k⟩ hy he
    obtain ⟨hp,hj⟩ := mem_sigma.mp hx
    obtain ⟨hq,hk⟩ := mem_sigma.mp hy
    have hp' := (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
    have hq' := (Nat.mem_primesLE.mp (mem_filter.mp hq).1).2
    obtain ⟨hpq,hjk⟩ := hp'.pow_inj' hq' (Nat.ne_of_gt (mem_Icc.mp hj).1)
      (Nat.ne_of_gt (mem_Icc.mp hk).1) he
    exact Sigma.ext hpq (heq_of_eq hjk)

private lemma large_primes_bound {A u y : ℕ} (hy : 2 ≤ y)
    (hu : 0 < u) (huy : u ≤ y ^ A) :
    (∑ p ∈ u.primeFactors \ (Nat.primesLE y).filter (fun p => p ∣ u),
      u.factorization p) ≤ A := by
  apply (Nat.pow_le_pow_iff_right (by omega : 1 < y)).mp
  rw [← prod_pow_eq_pow_sum]
  apply le_trans _ huy
  let T := u.primeFactors \ (Nat.primesLE y).filter (fun p => p ∣ u)
  calc
    _ ≤ ∏ p ∈ T, p ^ u.factorization p := by
      refine prod_le_prod fun p hp => Nat.pow_le_pow_left ?_ _
      obtain ⟨hpu,hp⟩ := mem_sdiff.mp hp
      obtain ⟨hprime,hd,_⟩ := Nat.mem_primeFactors.mp hpu
      by_contra! h
      exact hp (mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨h.le,hprime⟩,hd⟩)
    _ ≤ u := by
      have hd := prod_dvd_prod_of_subset T u.primeFactors (fun p => p ^ u.factorization p)
        (sdiff_subset)
      rw [← Nat.prod_primeFactors_pow_factorization hu.ne'] at hd
      exact Nat.le_of_dvd hu hd

/-- Beyond the squarefree small part, each small prime contributes at most
twice the height exponent per recorded square. -/
theorem factors_le_squareHits {A u y : ℕ} (hA : 2 ≤ A) (hy : 2 ≤ y)
    (hu : 0 < u) (huy : u ≤ y ^ A) :
    ArithmeticFunction.cardFactors u ≤ ArithmeticFunction.cardFactors (smallPart y u) +
      (A + 2 * A * squareHits y u) := by
  let P := (Nat.primesLE y).filter (fun p => p ∣ u)
  have hP : P ⊆ u.primeFactors := by
    intro p hp
    obtain ⟨hpr,hpu⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(Nat.mem_primesLE.mp hpr).2,hpu,hu.ne'⟩
  have hSmall : (∑ p ∈ P, u.factorization p) ≤ P.card + 2 * A * squareHits y u := by
    calc
      _ ≤ ∑ p ∈ P, (1 + 2 * A * steps A (u.factorization p)) :=
        sum_le_sum fun p _ => steps_bound hA _
      _ = P.card + 2 * A * ∑ p ∈ P, steps A (u.factorization p) := by
        rw [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, mul_one]
      _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left _ (steps_sum_le hA hu huy)) _
  rw [ArithmeticFunction.cardFactors_eq_sum_factorization, Finsupp.sum, Nat.support_factorization,
    ← sum_sdiff hP, smallPart_cardFactors]
  apply (Nat.add_le_add (large_primes_bound hy hu huy) hSmall).trans
  exact le_of_eq (by dsimp only [P]; ring)

theorem remainder_divisors {A u y D : ℕ} (hA : 2 ≤ A) (hy : 2 ≤ y)
    (hu : 0 < u) (huy : u ≤ y ^ A) (hD : squareHits y u ≤ D) :
    ∃ t : ℕ, 0 < t ∧ smallPart y u * t = u ∧ t.divisors.card ≤ 2 ^ (A + 2 * A * D) := by
  obtain ⟨t, ht⟩ := smallPart_dvd y u
  have htpos : 0 < t := Nat.pos_of_dvd_of_pos ⟨_, ht.trans (mul_comm _ _)⟩ hu
  refine ⟨t, htpos, ht.symm, (Conjectures.Goldbach.GranvilleDivisorCountPrimeMultiplicity t htpos).trans ?_⟩
  have h := factors_le_squareHits hA hy hu huy
  have hfac : ArithmeticFunction.cardFactors u = ArithmeticFunction.cardFactors (smallPart y u) +
      ArithmeticFunction.cardFactors t :=
    congrArg ArithmeticFunction.cardFactors ht |>.trans
      (ArithmeticFunction.cardFactors_mul (smallPart_pos y u).ne' htpos.ne')
  rw [hfac] at h
  exact Nat.pow_le_pow_right (by decide) ((Nat.le_of_add_le_add_left h).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ hD) _))

end Slim
