import Conjectures.OddPerfect.ZelinskyZ09.Base

open scoped Classical
namespace Zed09

theorem og_phi (n : ℕ) : (rad n).totient = ∏ p ∈ n.primeFactors, (p - 1) := by
  have hn : rad n ≠ 0 := (Nat.squarefree_prod_primeFactors n).ne_zero
  rw [Nat.totient_eq_div_primeFactors_mul, show (rad n).primeFactors = n.primeFactors from
    Nat.primeFactors_prod_primeFactors n, show (∏ p ∈ n.primeFactors, p) = rad n from rfl,
    Nat.div_self (Nat.pos_of_ne_zero hn), one_mul]

theorem og_zero_exp {q d : ℕ} (hq : q ∉ d.primeFactors) : d.factorization q = 0 := by
  exact Finsupp.notMem_support_iff.mp (show q ∉ d.factorization.support from hq)

theorem og_sigma_prod {n d : ℕ} (hd : d ≠ 0) (hsub : d.primeFactors ⊆ n.primeFactors) :
    sig d * (rad n).totient = ∏ p ∈ n.primeFactors, (powP d p - 1) := by
  have hext : sig d = ∏ p ∈ n.primeFactors,
      ∑ j ∈ Finset.range (d.factorization p + 1), p^j := by
    rw [sig, Nat.sum_divisors hd]
    apply Finset.prod_subset hsub
    intro p _ hp
    simp [og_zero_exp hp]
  rw [hext, og_phi, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun p hp =>
    geom_sum_mul_of_one_le (Nat.pos_of_mem_primeFactors hp) _)

theorem og_pow_prod {n d : ℕ} (hd : d ≠ 0) (hsub : d.primeFactors ⊆ n.primeFactors) :
    (∏ p ∈ n.primeFactors, powP d p) = d * rad n := by
  have hext : d = ∏ p ∈ n.primeFactors, p^(d.factorization p) := by
    apply (Nat.prod_primeFactors_pow_factorization hd).trans
    apply Finset.prod_subset hsub
    intro p _ hp
    simp [og_zero_exp hp]
  simp only [powP, pow_succ, Finset.prod_mul_distrib]
  rw [← hext]
  rfl

theorem og_lower_gap {n : ℕ} (hn : 2 ≤ n) (hp : Prim n) :
    2 * (rad n).totient < rad n := by
  have hz : n ≠ 0 := by omega
  have hpos : ∀ p ∈ n.primeFactors, 0 < powP n p :=
    fun p h => pow_pos (Nat.pos_of_mem_primeFactors h) _
  obtain ⟨q,hq⟩ := Nat.nonempty_primeFactors.mpr hn
  have hsub : n.primeFactors ⊆ n.primeFactors := Finset.Subset.refl _
  apply Nat.lt_of_mul_lt_mul_right (a := n)
  calc
    2 * (rad n).totient * n = 2 * n * (rad n).totient := by ring
    _ ≤ sig n * (rad n).totient := Nat.mul_le_mul_right _ hp.1
    _ = ∏ p ∈ n.primeFactors, (powP n p - 1) := og_sigma_prod hz hsub
    _ < ∏ p ∈ n.primeFactors, powP n p := by
      rw [← Finset.mul_prod_erase _ (fun p => powP n p - 1) hq,
        ← Finset.mul_prod_erase _ (powP n) hq]
      apply lt_of_le_of_lt (Nat.mul_le_mul_left (powP n q - 1)
        (show (∏ p ∈ n.primeFactors.erase q, (powP n p - 1)) ≤
           ∏ p ∈ n.primeFactors.erase q, powP n p from
          Finset.prod_le_prod (fun _ _ => Nat.sub_le _ _)))
      exact Nat.mul_lt_mul_of_pos_right (Nat.sub_lt (hpos q hq) (by decide))
        (Finset.prod_pos fun p h => hpos p (Finset.mem_of_mem_erase h))
    _ = rad n * n := (og_pow_prod hz hsub).trans (mul_comm _ _)

theorem og_union (s : Finset ℕ) (f w : ℕ → ℕ) (R : ℕ)
    (h : ∀ i ∈ s, R ≤ w i * f i) :
    R * ∏ i ∈ s, f i ≤ R * (∏ i ∈ s, (f i - 1)) +
      (∑ i ∈ s, w i) * ∏ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hiR := h i (Finset.mem_insert_self _ _)
    specialize ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    have h1 := Nat.mul_le_mul_left (f i) ih
    have h2 := Nat.mul_le_mul_right (∏ j ∈ s, (f j - 1)) hiR
    have h3 := Nat.mul_le_mul_left (w i * f i)
      (show (∏ j ∈ s, (f j - 1)) ≤ ∏ j ∈ s, f j from
        Finset.prod_le_prod (fun _ _ => Nat.sub_le _ _))
    have h4 := Nat.mul_le_mul_right (R * (∏ j ∈ s, (f j - 1)))
      (show f i ≤ (f i - 1) + 1 by omega)
    nlinarith only [h1,h2,h3,h4]

theorem og_factor_bound {n p q : ℕ} (hbig : good n)
    (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors) :
    rad n ≤ (if q = p then p else 1) * powP (n / p) q := by
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hd := Nat.dvd_of_mem_primeFactors hp
  have hpos := hpp.factorization_pos_of_dvd (Nat.mem_primeFactors.mp hp).2.2 hd
  apply (hbig q hq).le.trans
  by_cases h : q = p
  · subst q
    split_ifs <;> try contradiction
    simp only [powP, Nat.factorization_div hd, hpp.factorization,
      Finsupp.tsub_apply, Finsupp.single_eq_same]
    rw [Nat.sub_add_cancel hpos, pow_succ']
  · simp [powP, Nat.factorization_div hd, hpp.factorization, h]

theorem og_weight_sum {s : Finset ℕ} {p : ℕ} (hp : p ∈ s) :
    (∑ q ∈ s, if q = p then p else 1) = s.card - 1 + p := by
  rw [← Finset.add_sum_erase _ (fun q => if q = p then p else 1) hp]
  have hs : (∑ q ∈ s.erase p, if q = p then p else 1) = ∑ _q ∈ s.erase p, 1 := by
    exact Finset.sum_congr rfl (fun q hq => by simp [(Finset.mem_erase.mp hq).1])
  rw [hs, Finset.sum_const, Finset.card_erase_of_mem hp]
  simp [add_comm]

theorem og_upper_gap {n p : ℕ} (hn : 2 ≤ n) (hp : Prim n) (hbig : good n)
    (hm : p ∈ n.primeFactors) :
    rad n < 2 * (rad n).totient + (n.primeFactors.card - 1 + p) := by
  have hpr := Nat.prime_of_mem_primeFactors hm
  have hd := Nat.dvd_of_mem_primeFactors hm
  have hq : n / p ≠ 0 := (Nat.div_pos (Nat.le_of_mem_primeFactors hm) hpr.pos).ne'
  have hs : (n/p).primeFactors ⊆ n.primeFactors :=
    Nat.primeFactors_mono (Nat.div_dvd_of_dvd hd) (by omega)
  have hpd : n/p ∈ n.properDivisors := Nat.mem_properDivisors.mpr
    ⟨Nat.div_dvd_of_dvd hd, Nat.div_lt_self (by omega) hpr.one_lt⟩
  have hphi : 0 < (rad n).totient := Nat.totient_pos.mpr
    (Nat.pos_of_ne_zero (Nat.squarefree_prod_primeFactors n).ne_zero)
  have hprod := og_union n.primeFactors (powP (n/p)) (fun q => if q = p then p else 1)
    (rad n) (fun _ h => og_factor_bound hbig hm h)
  rw [og_pow_prod hq hs, ← og_sigma_prod hq hs, og_weight_sum hm] at hprod
  have hstrict := Nat.mul_lt_mul_of_pos_right
    (Nat.mul_lt_mul_of_pos_right (hp.2 _ hpd) hphi)
    (show 0 < rad n from Nat.pos_of_ne_zero (Nat.squarefree_prod_primeFactors n).ne_zero)
  apply Nat.lt_of_mul_lt_mul_right (a := n/p * rad n)
  nlinarith only [hprod, hstrict]

theorem og_sigma_mul {x y : ℕ} (h : x.Coprime y) : sig (x*y) = sig x * sig y := by
  simp only [sig, ← ArithmeticFunction.sigma_one_apply]
  exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h

theorem og_sigma_two_pow (e : ℕ) : sig (2^e) = 2^(e+1) - 1 := by
  rw [sig, ← ArithmeticFunction.sigma_one_apply,
    ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two]
  simpa using geom_sum_mul_of_one_le (show 1 ≤ (2:ℕ) by decide) (e+1)

theorem og_sigma_prime {q : ℕ} (hq : q.Prime) : sig q = q+1 := by
  rw [sig, Nat.sum_divisors_eq_sum_properDivisors_add_self, hq.properDivisors]
  simp [add_comm]

theorem og_odd_rad {n : ℕ} (hn : 2 ≤ n) (hp : Prim n) (hbig : good n) :
    Odd (rad n) := by
  have he := og_lower_gap hn hp
  have hR : 1 < rad n := by
    apply Nat.nonempty_primeFactors.mp
    rw [show (rad n).primeFactors = n.primeFactors from Nat.primeFactors_prod_primeFactors n]
    exact Nat.nonempty_primeFactors.mpr hn
  have hz : n ≠ 0 := by omega
  apply Nat.not_even_iff_odd.mp
  intro hev
  have h2r : 2 ∣ rad n := even_iff_two_dvd.mp hev
  have hex : ∃ q ∈ (rad n).primeFactors, q ≠ 2 := by
    by_contra! hh
    have hs : (rad n).primeFactors = {2} := by
      ext q
      rw [Finset.mem_singleton]
      exact ⟨hh q, fun h => by
        subst q
        exact Nat.prime_two.mem_primeFactors h2r (by omega)⟩
    have hr : rad n = 2 := by
      have ht := Nat.prod_primeFactors_of_squarefree
        (show Squarefree (rad n) from Nat.squarefree_prod_primeFactors n)
      rw [hs, Finset.prod_singleton] at ht
      exact ht.symm
    have hphi := Nat.totient_pos.mpr (show 0 < rad n by omega)
    omega
  obtain ⟨q,hq,hq2⟩ := hex
  have hqp := Nat.prime_of_mem_primeFactors hq
  have hqd := Nat.dvd_of_mem_primeFactors hq
  have hrd : rad n ∣ n := Nat.prod_primeFactors_dvd n
  have hc := (Nat.coprime_primes Nat.prime_two hqp).mpr (Ne.symm hq2)
  have h2 : 2 ∣ n := dvd_trans h2r hrd
  have h2q : 2*q ≤ rad n := Nat.le_of_dvd (by omega) (hc.mul_dvd_of_dvd_of_dvd h2r hqd)
  let f := n.factorization 2 - 1
  have hf : n.factorization 2 = f + 1 :=
    (Nat.sub_add_cancel (Nat.prime_two.factorization_pos_of_dvd hz h2)).symm
  have h2b := hbig 2 (Nat.prime_two.mem_primeFactors h2 hz)
  rw [powP, pow_succ, hf] at h2b
  have hpow : q+1 ≤ 2^(f+1) := by omega
  have hpd : 2^(f+1) ∣ n := by rw [← hf]; exact Nat.ordProj_dvd n 2
  have hd : 2*(2^f*q) ∣ n := by
    rw [← mul_assoc, ← pow_succ']
    exact (hc.pow_left _).mul_dvd_of_dvd_of_dvd hpd (dvd_trans hqd hrd)
  have hlt : 2^f*q < n := by
    have : 2*(2^f*q) ≤ n := Nat.le_of_dvd (by omega) hd
    omega
  have hs := hp.2 (2^f*q) (Nat.mem_properDivisors.mpr
    ⟨dvd_trans (dvd_mul_left _ 2) hd, hlt⟩)
  rw [og_sigma_mul (hc.pow_left _), og_sigma_two_pow, og_sigma_prime hqp, ← mul_assoc,
    ← pow_succ'] at hs
  have hsum : 2^(f+1) - 1 + 1 = 2^(f+1) := by omega
  nlinarith only [hs, hsum, hpow]

theorem odd_gap {n : ℕ} (hn : 2 ≤ n) (hp : Prim n) (hbig : good n) :
    1 < rad n ∧ Odd (rad n) ∧ Squarefree (rad n) ∧
    (rad n).primeFactors = n.primeFactors ∧ 2 * (rad n).totient < rad n ∧
    rad n - 2 * (rad n).totient < n.primeFactors.card - 1 + (rad n).minFac := by
  have hs : (rad n).primeFactors = n.primeFactors := Nat.primeFactors_prod_primeFactors n
  have hR : 1 < rad n := Nat.nonempty_primeFactors.mp (by
    rw [hs]
    exact Nat.nonempty_primeFactors.mpr hn)
  have hm : (rad n).minFac ∈ n.primeFactors := by
    rw [← hs]
    exact (Nat.minFac_prime (by omega)).mem_primeFactors (Nat.minFac_dvd _) (by omega)
  refine ⟨hR, og_odd_rad hn hp hbig, Nat.squarefree_prod_primeFactors n, hs,
    og_lower_gap hn hp, ?_⟩
  have := og_upper_gap hn hp hbig hm
  have := (Nat.prime_of_mem_primeFactors hm).pos
  omega

end Zed09
