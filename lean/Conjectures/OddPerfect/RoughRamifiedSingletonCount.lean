import Mathlib
import Conjectures.Goldbach.OaiDec12B02Abc

open Finset

namespace RamifiedSingleton

private def component (n p : ℕ) : ℕ :=
  (p ^ n.factorization p).divisors.sum id

private def sources (n q : ℕ) : Finset ℕ :=
  n.primeFactors.filter fun p => p ≠ q ∧ q ∣ component n p

private noncomputable def far (D n p : ℕ) : Finset ℕ :=
  n.primeFactors.filter fun q => p ∈ sources n q ∧ D < orderOf (p : ZMod q)

private lemma geom {p : ℕ} (hp : p.Prime) (n : ℕ) :
    component n p * (p - 1) + 1 = p ^ (n.factorization p + 1) := by
  unfold component
  change (∑ d ∈ (p ^ n.factorization p).divisors, d) * (p - 1) + 1 = _
  rw [← ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply_prime_pow hp]
  simpa only [Nat.sub_add_cancel hp.one_lt.le] using
    geom_sum_mul_add (p - 1) (n.factorization p + 1)

private lemma noLoop {p : ℕ} (hp : p.Prime) (n : ℕ) : ¬ p ∣ component n p := by
  intro h
  have hd : p ∣ component n p * (p - 1) + 1 := by
    rw [geom hp]
    exact dvd_pow_self _ (Nat.succ_ne_zero _)
  exact hp.not_dvd_one ((Nat.dvd_add_right (dvd_mul_of_dvd_left h _)).mp hd)

private lemma product {n : ℕ} (hn : n.Perfect) :
    ∏ p ∈ n.primeFactors, component n p = 2 * n := by
  rw [← (Nat.perfect_iff_sum_divisors_eq_two_mul hn.2).mp hn, Nat.sum_divisors hn.2.ne']
  refine prod_congr rfl fun p hp => ?_
  exact (ArithmeticFunction.sigma_one_apply _).symm.trans
    (ArithmeticFunction.sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors hp))

private lemma square {n p q : ℕ} (hn : n.Perfect)
    (hq : q ∈ n.primeFactors) (hi : p ∈ sources n q)
    (hu : (sources n q).card = 1) (he : Even (n.factorization q)) :
    q ^ 2 ∣ component n p := by
  obtain ⟨hqp, hqn, hn0⟩ := Nat.mem_primeFactors.mp hq
  have hs : q ^ 2 ∣ n := by
    apply (hqp.pow_dvd_iff_le_factorization hn0).mpr
    have hpos := hqp.factorization_pos_of_dvd hn0 hqn
    obtain ⟨k, hk⟩ := he
    omega
  have hc : q.Coprime (∏ t ∈ n.primeFactors.erase p, component n t) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro t ht
    obtain ⟨hne, htn⟩ := mem_erase.mp ht
    apply hqp.coprime_iff_not_dvd.mpr
    intro hd
    have htq : t ≠ q := by
      rintro rfl
      exact noLoop hqp n hd
    have hti : t ∈ sources n q := mem_filter.mpr ⟨htn, htq, hd⟩
    obtain ⟨x, hx⟩ := card_eq_one.mp hu
    rw [hx, mem_singleton] at hti hi
    exact hne (hti.trans hi.symm)
  apply (hc.pow_left 2).dvd_of_dvd_mul_right
  rw [mul_prod_erase _ _ (mem_filter.mp hi).1, product hn]
  exact dvd_mul_of_dvd_right hs _

private lemma support {D n p q r : ℕ} (hn : n.Perfect) (hp : p ∈ n.primeFactors)
    (hl : (n.factorization p + 1).Prime) (hD : D < n.factorization p + 1)
    (hf : far D n p = {q}) (hr : r.Prime) (hd : r ∣ component n p) :
    r ∣ p - 1 ∨ r = q := by
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpow : (p : ZMod r) ^ (n.factorization p + 1) = 1 := by
    rw [← Nat.cast_pow, ← geom hpp, Nat.cast_add, Nat.cast_mul,
      (ZMod.natCast_eq_zero_iff _ _).mpr hd, zero_mul, zero_add, Nat.cast_one]
  rcases hl.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hpow) with h | h
  · left
    have hm : 1 ≡ p [MOD r] := by
      rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_one]
      exact (orderOf_eq_one_iff.mp h).symm
    exact hm.dvd'
  have hne : p ≠ r := by
    rintro rfl
    exact noLoop hpp n hd
  have h2n : r ∣ 2 * n := by
    rw [← product hn]
    exact hd.trans (dvd_prod_of_mem (component n) hp)
  rcases hr.dvd_mul.mp h2n with h2 | hrn
  · have hr2 := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h2
    subst r
    left
    have ho := hpp.odd_of_ne_two hne
    obtain ⟨k, hk⟩ := ho
    exact ⟨k, by omega⟩
  · right
    have hrm : r ∈ far D n p := mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hr, hrn, hn.2.ne'⟩,
        mem_filter.mpr ⟨hp, hne, hd⟩, h.symm ▸ hD⟩
    rwa [hf, mem_singleton] at hrm

private lemma radical_bound {D n p q : ℕ} (hn : n.Perfect) (hp : p ∈ n.primeFactors)
    (hl : (n.factorization p + 1).Prime) (hD : D < n.factorization p + 1)
    (hf : far D n p = {q}) (hq : q.Prime) :
    (1 * (component n p * (p - 1)) * p ^ (n.factorization p + 1)).primeFactors.prod id
      ≤ p ^ 2 * q := by
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt hpp.one_lt
  have hpos : 0 < (p - 1) * p * q := Nat.mul_pos (Nat.mul_pos hp1 hpp.pos) hq.pos
  refine le_trans (Nat.le_of_dvd hpos ?_) ?_
  · apply (Nat.prod_primeFactors_dvd_iff hpos.ne').mpr
    intro r hr
    obtain ⟨hrp, hd, _⟩ := Nat.mem_primeFactors.mp hr
    refine Nat.mem_primeFactors.mpr ⟨hrp, ?_, hpos.ne'⟩
    rw [one_mul] at hd
    rw [hrp.dvd_mul, hrp.dvd_mul]
    rcases hrp.dvd_mul.mp hd with hs | hpow
    · rcases hrp.dvd_mul.mp hs with hs | h1
      · rcases support hn hp hl hD hf hrp hs with h1 | rfl
        · exact .inl (.inl h1)
        · exact .inr dvd_rfl
      · exact .inl (.inl h1)
    · exact .inl (.inr (hrp.dvd_of_dvd_pow hpow))
  · rw [sq]
    exact Nat.mul_le_mul_right q (Nat.mul_le_mul_right p (Nat.sub_le p 1))

private lemma small_radical {R p q l : ℕ} (hp : 1 < p) (hl : 8 < l)
    (hr : R ≤ p ^ 2 * q) (hs : q ^ 2 ≤ p ^ l) :
    (R : ℝ) ^ (1 + (1 : ℝ) / 3) < (↑(p ^ l : ℕ) : ℝ) := by
  have h : R ^ 4 < (p ^ l) ^ 3 := by
    calc
      _ ≤ (p ^ 2 * q) ^ 4 := Nat.pow_le_pow_left hr _
      _ = p ^ 8 * (q ^ 2) ^ 2 := by ring
      _ ≤ p ^ 8 * (p ^ l) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs _)
      _ < p ^ l * (p ^ l) ^ 2 := by
        exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right hp hl)
          (pow_pos (pow_pos (by omega : 0 < p) _) _)
      _ = _ := by ring
  apply (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by decide : (3 : ℕ) ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (by positivity), show (1 + (1 : ℝ) / 3) * ↑(3 : ℕ) =
    ↑(4 : ℕ) by norm_num, Real.rpow_natCast]
  exact_mod_cast h

end RamifiedSingleton

open RamifiedSingleton

section
theorem Conjectures.OddPerfect.RoughRamifiedSingletonCount : (by
  classical
  exact
    let sigma := fun m : ℕ => m.divisors.sum id
    let incoming := fun (n q : ℕ) => n.primeFactors.filter fun p =>
      p ≠ q ∧ q ∣ sigma (p ^ n.factorization p)
    let degree := fun (p q : ℕ) => orderOf (p : ZMod q)
    let short := fun (D n : ℕ) => n.primeFactors.filter fun q =>
      ∃ p ∈ incoming n q, 0 < degree p q ∧ degree p q ≤ D
    let rough := fun (D n p : ℕ) =>
      ∀ l ∈ (n.factorization p + 1).primeFactors, D < l
    let long := fun (D n p : ℕ) => n.primeFactors.filter fun q =>
      p ∈ incoming n q ∧ D < degree p q
    ∃ D K : ℕ, 5 ≤ D ∧ 0 < K ∧ ∀ n : ℕ, Odd n → n.Perfect →
      let special := n.primeFactors.filter fun p =>
        let l := n.factorization p + 1
        D < l ∧ l.Prime ∧ p % l = 1 ∧
        ∃ q, long D n p = {q} ∧ (incoming n q).card = 1 ∧ Even (n.factorization q)
      special.card ≤ K * ((short D n).card + 1)) := by
  classical
  intro sigma incoming degree short rough long
  have fin := Conjectures.Goldbach.OaiDec12B02Abc (1 / 3) (by norm_num)
  obtain ⟨B, hB⟩ := (fin.image (fun t : ℕ × ℕ × ℕ => t.2.2)).bddAbove
  let D := max 8 B
  have h8 : 8 ≤ D := le_max_left _ _
  refine ⟨D, 1, by omega, by decide, ?_⟩
  intro n _ hn special
  have hzero : special = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hpn, hD, hl, _, q, hf, hu, he⟩ := mem_filter.mp hp
    change far D n p = {q} at hf
    have hq : q ∈ far D n p := by rw [hf]; exact mem_singleton_self _
    obtain ⟨hqn, hi, _⟩ := mem_filter.mp hq
    have hpp := Nat.prime_of_mem_primeFactors hpn
    have hqp := Nat.prime_of_mem_primeFactors hqn
    let l := n.factorization p + 1
    let b := component n p * (p - 1)
    let c := p ^ l
    have h8l : 8 < l := lt_of_le_of_lt h8 hD
    have hlc : l < c := Nat.lt_pow_self hpp.one_lt
    have hbc : b + 1 = c := geom hpp n
    have hb : 0 < b := by omega
    have hc : 0 < c := by omega
    have hcop : b.Coprime c := by
      rw [← hbc, Nat.coprime_self_add_right]
      simp
    have hpair : ({1, b, c} : Set ℕ).Pairwise Nat.Coprime := by
      simp [Set.pairwise_insert]
      exact fun _ => ⟨hcop, hcop.symm⟩
    have hs : q ^ 2 ≤ c := by
      have hd : q ^ 2 ∣ b := dvd_mul_of_dvd_left (square hn hqn hi hu he) _
      exact (Nat.le_of_dvd hb hd).trans (by omega)
    have hrad : (((1 * b * c).primeFactors.prod id : ℕ) : ℝ) ^ (1 + (1 : ℝ) / 3) < c :=
      small_radical hpp.one_lt h8l (radical_bound hn hpn hl hD hf hqp) hs
    have hbound : c ≤ B := hB
      ⟨(1, b, c), ⟨by decide, hb, hc, hpair, (add_comm _ _).trans hbc, hrad⟩, rfl⟩
    exact (not_lt_of_ge (hbound.trans (le_max_right 8 B))) (lt_trans hD hlc)
  rw [hzero, card_empty]
  exact Nat.zero_le _

end
