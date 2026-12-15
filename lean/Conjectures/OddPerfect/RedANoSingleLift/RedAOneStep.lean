import Mathlib

/-!
# One-prime square repair of a single deficit

The input `room` is the pre-repair 1/(20j) margin of RedARepairShortOrderBudget.
* `paid_prime` gives a single possible prime and forces an upward order-three edge.
* `no_perfect_one_step` excludes exact completion with the minimal square cover
  and one new prime squared for j ≥ 1600, without the post-repair margin.
Neither result excludes the intermediate goal of paying z², nor arbitrary repairs.
This file is independent of the construction of the seeds and of any GRH input.
-/

namespace RedAOneStep
variable {j r s b B z p : ℕ}

theorem room_strict (hs : 0 < s) (hb : 0 < b)
    (room : 20*j*B*s + s*b ≤ 20*j*r*b) : B*s < r*b := by
  by_contra! bad
  have hm := Nat.mul_le_mul_left (20*j) bad
  have ht : 0 < s*b := by positivity
  nlinarith only [room,hm,ht]

theorem upAndMax (hB : 0 < B) (hbound : B < r^2)
    (hz : z.Prime) (hodd : Odd z) (hpay : z^2 ∣ B) (hrep : r ∣ z^2+z+1) :
    z < r ∧ ∀ p : ℕ, p.Prime → p^2 ∣ B → p ≤ z := by
  have hz2 := Nat.le_of_dvd hB hpay
  have hzr : z < r := by
    by_contra! bad
    have := Nat.pow_le_pow_left bad 2
    omega
  refine ⟨hzr, ?_⟩
  intro p hp hps
  by_contra! bigger
  have ho := hp.odd_of_ne_two (by have := hz.two_le; omega)
  have hgap : z + 2 ≤ p := by
    obtain ⟨a, ha⟩ := hodd
    obtain ⟨c, hc⟩ := ho
    omega
  have hcop := (Nat.coprime_primes hz hp).mpr bigger.ne
  have hprod : (z*p)^2 ∣ B := by
    rw [mul_pow]
    exact ((hcop.pow_left 2).pow_right 2).mul_dvd_of_dvd_of_dvd hpay hps
  have hzp : r ≤ z*p := by
    have hr := Nat.le_of_dvd (by positivity) hrep
    nlinarith only [hr,hz.two_le,Nat.mul_le_mul_left z hgap]
  exact (not_le_of_gt hbound) ((Nat.pow_le_pow_left hzp 2).trans (Nat.le_of_dvd hB hprod))

theorem cubic (hz : z.Prime) (hr : r.Prime) (hlt : z < r)
    (hd : r ∣ z^2+z+1) : orderOf (z : ZMod r) = 3 := by
  have : Fact r.Prime := ⟨hr⟩
  have he : (z : ZMod r)^2+z+1 = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have hpow : (z : ZMod r)^3 = 1 := by
    linear_combination ((z : ZMod r) - 1) * he
  rcases Nat.prime_three.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hpow) with h|h
  · have hval := congrArg ZMod.val (orderOf_eq_one_iff.mp h)
    rw [ZMod.val_natCast_of_lt hlt,ZMod.val_one] at hval
    exact (hz.ne_one hval).elim
  exact h

theorem onePrimeCap (hj : 0 < j) (hs : 0 < s) (hB : B < 2*b)
    (room : 20*j*B*s + s*b ≤ 20*j*r*b)
    (hrep : r ∣ z^2+z+1) (exactPay : B*s*(z^2+z+1) = r*b*z^2) :
    z ≤ 40*j ∧ r ≤ (40*j)^2+40*j+1 := by
  have hh : z^2 < 40*j*(z+1) := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (s*b))
    have h1 := Nat.mul_le_mul_right (z^2) room
    have h2 := Nat.mul_lt_mul_of_pos_left hB (show 0 < 20*j*s*(z+1) by positivity)
    nlinarith only [h1,h2,exactPay]
  have hcap : z ≤ 40*j := by
    by_contra! h
    have h' : 40*j+1 ≤ z := h
    nlinarith only [hh,Nat.mul_le_mul_right (z+1) h']
  have hrc := Nat.le_of_dvd (by positivity) hrep
  exact ⟨hcap,by have := Nat.pow_le_pow_left hcap 2; omega⟩

open Finset

def sqCover (s : ℕ) := ∏ q ∈ s.primeFactors, q ^ (2*((s.factorization q+1)/2))

theorem small_cover (hj : 1600 ≤ j) (hs : 0 < s) (hsr : s < r)
    (hrough : ∀ q ∈ s.primeFactors, j < q)
    (hr : r ≤ (40*j)^2+40*j+1) :
    sqCover s = ∏ q ∈ s.primeFactors, q^2 := by
  unfold sqCover
  refine prod_congr rfl ?_
  intro q hq
  have hp := Nat.prime_of_mem_primeFactors hq
  have hlo := hp.factorization_pos_of_dvd hs.ne' (Nat.dvd_of_mem_primeFactors hq)
  have hhi : s.factorization q < 3 := by
    by_contra! hh
    have hd : q^3 ∣ s := (pow_dvd_pow q hh).trans (Nat.ordProj_dvd s q)
    have hlarge : (40*j)^2+40*j+1 < (j+1)^3 := by
      nlinarith only [hj,Nat.mul_le_mul_right (j^2) hj,
        Nat.mul_le_mul_right j hj]
    have h3 := Nat.pow_le_pow_left (show j+1 ≤ q from hrough q hq) 3
    have := Nat.le_of_dvd hs hd
    omega
  rw [show 2*((s.factorization q+1)/2) = 2 by omega]

theorem sigma_squares {S : Finset ℕ} (hp : ∀ p ∈ S, Nat.Prime p) :
    (∏ q ∈ S, q^2).divisors.sum id = ∏ q ∈ S, (q^2+q+1) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S h ih =>
    have pp := hp p (mem_insert_self _ _)
    have rest : ∀ q ∈ S, Nat.Prime q := fun q hq => hp q (mem_insert_of_mem hq)
    have hc : Nat.Coprime (p^2) (∏ q ∈ S, q^2) := by
      apply Nat.Coprime.prod_right
      intro q hq
      have hne : p ≠ q := fun hh => h (hh.symm ▸ hq)
      exact (((Nat.coprime_primes pp (rest q hq)).mpr hne).pow_left 2).pow_right 2
    have hmul : (p^2 * ∏ q ∈ S, q^2).divisors.sum id =
        (p^2).divisors.sum id * (∏ q ∈ S, q^2).divisors.sum id :=
      Nat.Coprime.sum_divisors_mul hc
    have heq : (p^2).divisors.sum id = p^2+p+1 := by
      rw [Nat.divisors_prime_pow pp]
      simp [Finset.sum_range_succ]
      ring
    rw [prod_insert h, prod_insert h, hmul, ih rest, heq]

theorem hit_three (hz : z.Prime) (hz3 : 3 < z)
    (hd : z ∣ p^2+p+1) : 3 ∣ z^2+z+1 := by
  have : Fact z.Prime := ⟨hz⟩
  have he : (p : ZMod z)^2+p+1 = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have hpow : (p : ZMod z)^3 = 1 := by
    linear_combination ((p : ZMod z) - 1) * he
  have hn : (p : ZMod z) ≠ 0 := by
    intro h
    simp [h] at he
  have h3 : 3 ∣ z-1 := by
    rcases Nat.prime_three.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hpow) with h|h
    · have hu := orderOf_eq_one_iff.mp h
      have hd3 : z ∣ 3 := by
        rw [← ZMod.natCast_eq_zero_iff]
        rw [hu] at he
        push_cast
        linear_combination he
      exact (Nat.not_dvd_of_pos_of_lt (by decide) hz3 hd3).elim
    · rw [← h]
      exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hn)
  obtain ⟨k,hk⟩ := h3
  have hzk : z = 3*k+1 := by omega
  exact ⟨3*k^2+3*k+1, by rw [hzk]; ring⟩

theorem no_single (hj : 1600 ≤ j) (hs : 0 < s) (hsr : s < r) (hrs : r < 2*s)
    (hr : r.Prime) (hjr : j < r) (hz : z.Prime) (hjz : j < z)
    (hrough : ∀ q ∈ s.primeFactors, j < q)
    (hb : b = sqCover s) (hB : B = b.divisors.sum id)
    (room : 20*j*B*s + s*b ≤ 20*j*r*b)
    (hrep : r ∣ z^2+z+1) (hpay : z^2 ∣ B) :
    B*s*(z^2+z+1) ≠ r*b*z^2 := by
  intro hfinal
  have hbpos : 0 < b := by
    rw [hb, sqCover]
    exact prod_pos fun q hq => pow_pos (Nat.prime_of_mem_primeFactors hq).pos _
  have hlt : B < 2*b := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le s)
    nlinarith only [room_strict hs hbpos room, Nat.mul_lt_mul_of_pos_right hrs hbpos]
  have hcap := (onePrimeCap (by omega) hs hlt room hrep hfinal).2
  have hsmall := hb.trans (small_cover hj hs hsr hrough hcap)
  have hBprod : B = ∏ q ∈ s.primeFactors, (q^2+q+1) := by
    rw [hB, hsmall, sigma_squares (fun _ hq => Nat.prime_of_mem_primeFactors hq)]
  have hd : z ∣ B := (dvd_pow_self z (by decide : 2 ≠ 0)).trans hpay
  rw [hBprod] at hd
  obtain ⟨p,_,hp⟩ := (hz.prime.dvd_finsetProd_iff _).mp hd
  have hd3 : 3 ∣ r*b*z^2 := hfinal ▸ dvd_mul_of_dvd_right (hit_three hz (by omega) hp) (B*s)
  rcases Nat.prime_three.dvd_mul.mp hd3 with h|h
  · rcases Nat.prime_three.dvd_mul.mp h with ha|ha
    · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hr).mp ha
      omega
    · rw [hsmall] at ha
      obtain ⟨q,hq,hq3⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff _).mp ha
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (Nat.prime_of_mem_primeFactors hq)).mp
        (Nat.prime_three.dvd_of_dvd_pow hq3)
      have := hrough q hq
      omega
  · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hz).mp (Nat.prime_three.dvd_of_dvd_pow h)
    omega

/-- Perfectness would force payment of the added prime square. The only
abundancy hypothesis here is the margin *before* adjoining z, not the
stronger deficit inequality imposed after adjoining z in the red task. -/
theorem no_perfect_one_step {n : ℕ} (hj : 1600 ≤ j) (hn : 0 < n)
    (hr : r.Prime) (hjr : j < r) (hrn : r ∣ n)
    (hl : n < n.divisors.sum id) (hu : n.divisors.sum id < 2*n)
    (hsig : n.divisors.sum id = 2*(n/r)*s) (hsn : s.Coprime n)
    (hrough : ∀ q ∈ s.primeFactors, j < q)
    (hb : b = sqCover s)
    (room : 20*j*(b.divisors.sum id)*s + s*b ≤ 20*j*r*b)
    (hz : z.Prime) (hjz : j < z) (hzc : z.Coprime (n*s))
    (hrep : r ∣ z^2+z+1) :
    ¬ (n*(b*z^2)).Perfect := by
  intro hperf
  have hnr : n/r*r = n := Nat.div_mul_cancel hrn
  have hnq : 0 < n/r := Nat.div_pos (Nat.le_of_dvd hn hrn) hr.pos
  have hsr : s < r := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (2*(n/r)))
    nlinarith only [hnr,hu,hsig]
  have hrs : r < 2*s := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (n/r))
    nlinarith only [hnr,hl,hsig]
  have hs : 0 < s := by omega
  obtain ⟨hzn,hzs⟩ := Nat.coprime_mul_iff_right.mp hzc
  have hnb : n.Coprime b := by
    rw [hb,sqCover]
    exact Nat.Coprime.prod_right fun q hq =>
      (hsn.symm.coprime_dvd_right (Nat.dvd_of_mem_primeFactors hq)).pow_right _
  have hzb : z.Coprime b := by
    rw [hb,sqCover]
    exact Nat.Coprime.prod_right fun q hq =>
      (hzs.coprime_dvd_right (Nat.dvd_of_mem_primeFactors hq)).pow_right _
  have hmul {a c : ℕ} (h : a.Coprime c) :
      (a*c).divisors.sum id = a.divisors.sum id * c.divisors.sum id :=
    Nat.Coprime.sum_divisors_mul h
  have hphi : (z^2).divisors.sum id = z^2+z+1 := by
    rw [Nat.divisors_prime_pow hz]
    simp [Finset.sum_range_succ]
    ring
  have hfinal : (b.divisors.sum id)*s*(z^2+z+1) = r*b*z^2 := by
    have he : (n*(b*z^2)).divisors.sum id = 2*(n*(b*z^2)) :=
      (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf
    rw [hmul (hnb.mul_right (hzn.symm.pow_right 2)), hmul (hzb.symm.pow_right 2),
      hsig,hphi] at he
    apply mul_left_cancel₀ (show 2*(n/r) ≠ 0 by positivity)
    calc
      _ = 2*(n/r)*s*((b.divisors.sum id)*(z^2+z+1)) := by ring
      _ = 2*(n*(b*z^2)) := he
      _ = 2*(n/r*r*(b*z^2)) := by rw [hnr]
      _ = _ := by ring
  have hpay : z^2 ∣ b.divisors.sum id := by
    have hc : z.Coprime (z^2+z+1) := by
      apply hz.coprime_iff_not_dvd.mpr
      intro h
      have hd : z ∣ z^2+z := dvd_add (dvd_pow_self _ (by decide : 2 ≠ 0)) (dvd_refl z)
      exact hz.not_dvd_one ((Nat.dvd_add_right hd).mp h)
    have hprod : z^2 ∣ (s*(z^2+z+1))*(b.divisors.sum id) := by
      rw [mul_comm _ (b.divisors.sum id), ← mul_assoc, hfinal]
      exact dvd_mul_left _ _
    exact ((hzs.mul_right hc).pow_left 2).dvd_mul_left.mp hprod
  exact no_single hj hs hsr hrs hr hjr hz hjz hrough hb rfl room hrep hpay hfinal

/-- For a fixed seed the paid prime, if any, must be the largest prime
whose square divides the divisor sum of the minimal square cover. -/
theorem paid_prime {j r s b z : ℕ} (hs : 0 < s) (hsr : s < r)
    (hr : r.Prime) (hb : b = sqCover s)
    (room : 20*j*(b.divisors.sum id)*s + s*b ≤ 20*j*r*b)
    (hz : z.Prime) (ho : Odd z) (hpay : z^2 ∣ b.divisors.sum id)
    (hrep : r ∣ z^2+z+1) :
    z < r ∧ orderOf (z : ZMod r) = 3 ∧
      ∀ p : ℕ, p.Prime → p^2 ∣ b.divisors.sum id → p ≤ z := by
  have hbp : 0 < b := by
    rw [hb,sqCover]
    exact prod_pos fun q hq => pow_pos (Nat.prime_of_mem_primeFactors hq).pos _
  have hB : 0 < b.divisors.sum id := by
    have he : b.divisors.sum id = ArithmeticFunction.sigma 1 b := by
      simp [ArithmeticFunction.sigma_apply]
    rw [he]
    exact ArithmeticFunction.sigma_pos 1 b hbp.ne'
  have hle : b ≤ s^2 := by
    rw [hb,sqCover]
    have he : s^2 = ∏ q ∈ s.primeFactors, q^(s.factorization q*2) := by
      simp_rw [pow_mul]
      rw [Finset.prod_pow, ← Nat.prod_primeFactors_pow_factorization hs.ne']
    rw [he]
    refine Finset.prod_le_prod ?_
    intro q hq
    have hp := Nat.prime_of_mem_primeFactors hq
    have hlo := hp.factorization_pos_of_dvd hs.ne' (Nat.dvd_of_mem_primeFactors hq)
    exact Nat.pow_le_pow_right hp.pos (by omega)
  have hlt : b.divisors.sum id < r^2 := by
    have h1 := room_strict hs hbp room
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le s)
    have h3 := Nat.mul_le_mul_left r hle
    have h4 := Nat.mul_le_mul_left (r*s) hsr.le
    nlinarith only [h1,h3,h4]
  have h := upAndMax hB hlt hz ho hpay hrep
  exact ⟨h.1,cubic hz hr h.1 hrep,h.2⟩

end RedAOneStep
