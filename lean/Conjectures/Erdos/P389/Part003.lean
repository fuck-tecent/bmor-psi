import Conjectures.Erdos.P389.Part002


                
section
open Nat Finset

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def supply (p n b : ℕ) : ℕ := ((Ico 1 b).filter (fun i => p ^ i ≤ n % p ^ i + n % p ^ i)).card
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def demand (p n K b : ℕ) : ℕ := ∑ j ∈ range K, ((Ico 1 b).filter (fun i => p ^ i ∣ n - j)).card
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def GoodWitness (K n : ℕ) : Prop :=
  K ≤ n ∧ ∀ p : ℕ, p.Prime →
    demand p n K (Nat.log p (2 * n) + 1) ≤ supply p n (Nat.log p (2 * n) + 1)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem factorization_centralBinom_eq_supply {p n b : ℕ} (hp : p.Prime)
    (hb : Nat.log p (2 * n) < b) : (centralBinom n).factorization p = supply p n b := by
  simpa only [centralBinom_eq_two_mul_choose, two_mul, supply] using
    (Nat.factorization_choose' (n := n) (k := n) hp (by simpa only [two_mul] using hb))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem factorization_descFactorial_eq_demand {p n K b : ℕ} (hp : p.Prime) (hK : K ≤ n)
    (hb : n < p ^ b) : (n.descFactorial K).factorization p = demand p n K b := by
  rw [descFactorial_eq_prod_range, factorization_prod_apply]
  · unfold demand
    apply sum_congr rfl
    intro j hj
    have hjn : j < n := lt_of_lt_of_le (mem_range.mp hj) hK
    exact factorization_eq_card_pow_dvd_of_lt hp (Nat.sub_pos_of_lt hjn)
      (lt_of_le_of_lt (Nat.sub_le n j) hb)
  · intro j hj
    exact (Nat.sub_pos_of_lt (lt_of_lt_of_le (mem_range.mp hj) hK)).ne'

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem descFactorial_dvd_centralBinom_of_goodWitness {K n : ℕ} (h : GoodWitness K n) :
    n.descFactorial K ∣ centralBinom n := by
  apply (Nat.factorization_prime_le_iff_dvd ?_ (centralBinom_ne_zero n)).mp
  · intro p hp
    have hb : Nat.log p (2 * n) < Nat.log p (2 * n) + 1 := Nat.lt_succ_self _
    rw [factorization_centralBinom_eq_supply hp hb,
      factorization_descFactorial_eq_demand hp h.1]
    · exact h.2 p hp
    · exact lt_of_le_of_lt (by omega : n ≤ 2 * n) (Nat.lt_pow_of_log_lt hp.one_lt hb)
  · rw [descFactorial_eq_prod_range]
    apply prod_ne_zero_iff.mpr
    intro j hj
    exact (Nat.sub_pos_of_lt (lt_of_lt_of_le (mem_range.mp hj) h.1)).ne'

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma factorial_factorization_small_remainder {p r w : ℕ} (hp : p.Prime) (hr : r < p) :
    (p * w + r)!.factorization p = (w !).factorization p + w := by
  induction r with
  | zero => simpa using Nat.factorization_factorial_mul (n := w) hp
  | succ r ih =>
    rw [show p * w + (r + 1) = (p * w + r) + 1 by omega, factorial_succ,
      Nat.factorization_mul (by omega) (factorial_ne_zero _), Finsupp.add_apply,
      ih (by omega)]
    have hn : ¬p ∣ p * w + (r + 1) := by
      rw [← Nat.dvd_add_iff_right (dvd_mul_right p w)]
      exact Nat.not_dvd_of_pos_of_lt (by omega) hr
    rw [show p * w + r + 1 = p * w + (r + 1) by omega,
      factorization_eq_zero_of_not_dvd hn, zero_add]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma centralBinom_factorization_add_factorials (p n : ℕ) :
    (centralBinom n).factorization p + (n !).factorization p + (n !).factorization p =
      (2 * n)!.factorization p := by
  have he : centralBinom n * n ! * n ! = (2 * n)! := by
    simpa only [centralBinom_eq_two_mul_choose, show 2 * n - n = n by omega] using
      (Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ 2 * n))
  have hv := congrArg (fun x : ℕ => x.factorization p) he
  simpa only [Nat.factorization_mul (centralBinom_ne_zero n) (factorial_ne_zero n),
    Nat.factorization_mul (mul_ne_zero (centralBinom_ne_zero n) (factorial_ne_zero n))
      (factorial_ne_zero n), Finsupp.add_apply] using hv

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma factorization_centralBinom_shift_one {p j w : ℕ} (hp : p.Prime) (hj : 2 * j < p) :
    (centralBinom (j + p * w)).factorization p = (centralBinom w).factorization p := by
  have h1 := centralBinom_factorization_add_factorials p (j + p * w)
  have h2 := centralBinom_factorization_add_factorials p w
  rw [show j + p * w = p * w + j by omega,
    factorial_factorization_small_remainder hp (by omega : j < p),
    show 2 * (p * w + j) = p * (2 * w) + 2 * j by ring,
    factorial_factorization_small_remainder hp hj] at h1
  rw [show j + p * w = p * w + j by omega]
  omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem factorization_centralBinom_shift {p j a w : ℕ} (hp : p.Prime) (ha : 1 ≤ a) (hj : 2 * j < p) :
    (centralBinom (j + p ^ a * w)).factorization p = (centralBinom w).factorization p := by
  have hbase : ∀ t : ℕ, (centralBinom (p ^ t * w)).factorization p =
      (centralBinom w).factorization p := by
    intro t
    induction t with
    | zero => simp
    | succ t iht =>
      rw [pow_succ', mul_assoc]
      simpa using (factorization_centralBinom_shift_one (j := 0) (w := p ^ t * w) hp hp.pos).trans iht
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le ha
  rw [pow_add, pow_one, mul_assoc, factorization_centralBinom_shift_one hp hj]
  exact hbase _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem demand_eq_factorization_of_le {p n K j b : ℕ} (hp : p.Prime) (hpK : K ≤ p) (hK : K ≤ n)
    (hj : j < K) (hdvd : p ∣ n - j) (hb : n < p ^ b) : demand p n K b = (n - j).factorization p := by
  rw [← factorization_descFactorial_eq_demand hp hK hb, descFactorial_eq_prod_range,
    factorization_prod_apply (fun i hi => (Nat.sub_pos_of_lt
      (lt_of_lt_of_le (mem_range.mp hi) hK)).ne')]
  apply sum_eq_single j
  · intro i hi hij
    apply factorization_eq_zero_of_not_dvd
    intro hd
    have hiK := mem_range.mp hi
    have hin : i ≤ n := by omega
    have hjn : j ≤ n := by omega
    have he : n % p = j := by
      have hm := Nat.mod_eq_zero_of_dvd hdvd
      have hs : n = (n - j) + j := by omega
      rw [hs, Nat.add_mod, hm, zero_add]
      simp only [Nat.mod_eq_of_lt (by omega : j < p)]
    have he' : n % p = i := by
      have hm := Nat.mod_eq_zero_of_dvd hd
      have hs : n = (n - i) + i := by omega
      rw [hs, Nat.add_mod, hm, zero_add]
      simp only [Nat.mod_eq_of_lt (by omega : i < p)]
    exact hij (he'.symm.trans he)
  · intro hn
    exact False.elim (hn (mem_range.mpr hj))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem one_le_factorization_centralBinom_of_upper {p n j : ℕ} (hp : p.Prime) (hj : 2 * j < p)
    (hjn : j ≤ n) (hdvd : p ∣ n - j) (hup : p ≤ 2 * (((n - j) / p) % p)) :
    1 ≤ (centralBinom n).factorization p := by
  let w := (n - j) / p
  have hn : n = j + p * w := by
    dsimp [w]
    rw [Nat.mul_div_cancel' hdvd]
    omega
  rw [hn, factorization_centralBinom_shift_one hp hj,
    factorization_centralBinom_eq_supply hp (b := Nat.log p (2 * w) + 2) (by omega)]
  change 0 < ((Ico 1 (Nat.log p (2 * w) + 2)).filter
    (fun i => p ^ i ≤ w % p ^ i + w % p ^ i)).card
  apply Finset.card_pos.mpr
  refine ⟨1, ?_⟩
  simp only [mem_filter, mem_Ico, pow_one]
  exact ⟨⟨by omega, by omega⟩, by dsimp [w]; omega⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma pow_dvd_row_iff {p n j A i : ℕ} (hjn : j < n) (hA : p ^ A ∣ n + 1)
    (hjA : j + 1 < p ^ A) : p ^ i ∣ n - j ↔ p ^ i ∣ j + 1 := by
  have hsum : n - j + (j + 1) = n + 1 := by omega
  have hsmall : ¬p ^ A ∣ j + 1 := Nat.not_dvd_of_pos_of_lt (by omega) hjA
  have hrow : ¬p ^ A ∣ n - j := by
    intro h
    exact hsmall ((Nat.dvd_add_iff_right h).mpr (hsum.symm ▸ hA))
  by_cases hi : i ≤ A
  · have hdiv : p ^ i ∣ n - j + (j + 1) := hsum.symm ▸ (dvd_trans (Nat.pow_dvd_pow p hi) hA)
    constructor
    · intro h
      exact (Nat.dvd_add_iff_right h).mpr hdiv
    · intro h
      exact (Nat.dvd_add_iff_left h).mpr hdiv
  · have hpow : p ^ A ∣ p ^ i := Nat.pow_dvd_pow p (by omega)
    exact iff_of_false (fun h => hrow (dvd_trans hpow h)) (fun h => hsmall (dvd_trans hpow h))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma factorization_row_eq_succ {p n j A : ℕ} (hp : p.Prime) (hjn : j < n)
    (hA : p ^ A ∣ n + 1) (hjA : j + 1 < p ^ A) :
    (n - j).factorization p = (j + 1).factorization p := by
  apply Nat.le_antisymm
  · apply (hp.pow_dvd_iff_le_factorization (by omega : j + 1 ≠ 0)).mp
    apply (pow_dvd_row_iff hjn hA hjA).mp
    exact (hp.pow_dvd_iff_le_factorization (by omega : n - j ≠ 0)).mpr le_rfl
  · apply (hp.pow_dvd_iff_le_factorization (by omega : n - j ≠ 0)).mp
    apply (pow_dvd_row_iff hjn hA hjA).mpr
    exact (hp.pow_dvd_iff_le_factorization (by omega : j + 1 ≠ 0)).mpr le_rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem demand_le_supply_of_pow_dvd_succ {p n K A b : ℕ} (hp : p.Prime) (hK : K ≤ n)
    (hA : p ^ A ∣ n + 1) (hKA : K < p ^ A) (hfac : (K !).factorization p ≤ A)
    (hb : Nat.log p (2 * n) < b) : demand p n K b ≤ supply p n b := by
  have hnb : n < p ^ b := lt_of_le_of_lt (by omega : n ≤ 2 * n)
    (Nat.lt_pow_of_log_lt hp.one_lt hb)
  rw [← factorization_descFactorial_eq_demand hp hK hnb,
    ← factorization_centralBinom_eq_supply hp hb]
  have hval : (n.descFactorial K).factorization p = (K !).factorization p := by
    rw [descFactorial_eq_prod_range, factorial_eq_prod_range_add_one,
      factorization_prod_apply (fun j hj => (Nat.sub_pos_of_lt
        (lt_of_lt_of_le (mem_range.mp hj) hK)).ne'),
      factorization_prod_apply (fun j _ => Nat.succ_ne_zero j)]
    apply sum_congr rfl
    intro j hj
    have hjK := mem_range.mp hj
    exact factorization_row_eq_succ hp (by omega) hA (by omega)
  rw [hval]
  apply hfac.trans
  exact (hp.pow_dvd_iff_le_factorization (centralBinom_ne_zero n)).mp
    (dvd_trans hA (Nat.succ_dvd_centralBinom n))

                                                                                 
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def RowGood (B m : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → B < p → m.factorization p ≤ (centralBinom m).factorization p

                                                                
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def SmallPrimeCond (K N : ℕ) : Prop :=
  ∀ q : ℕ, q.Prime → q ≤ 2 * K → q ^ (K + (K !).factorization q) ∣ N

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem factorization_centralBinom_pow_mul {p a w : ℕ} (hp : p.Prime) :
    (centralBinom (p ^ a * w)).factorization p = (centralBinom w).factorization p := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ', mul_assoc]
    simpa using (factorization_centralBinom_shift_one (j := 0) (w := p ^ a * w) hp hp.pos).trans ih

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem factorization_centralBinom_eq_card_odd {p m b : ℕ} (hp : p.Prime)
    (hb : Nat.log p (2 * m) < b) :
    (centralBinom m).factorization p =
      ((Ico 1 b).filter (fun t => (2 * m / p ^ t) % 2 = 1)).card := by
  rw [factorization_centralBinom_eq_supply hp hb]
  unfold supply
  congr 1
  apply filter_congr
  intro t _
  rw [two_mul, Nat.add_div (pow_pos hp.pos t)]
  split_ifs <;> omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem card_le_factorization_centralBinom {p m : ℕ} (hp : p.Prime) (S : Finset ℕ)
    (hS0 : ∀ t ∈ S, 1 ≤ t) (hS : ∀ t ∈ S, p ^ t ≤ 2 * (m % p ^ t)) :
    S.card ≤ (centralBinom m).factorization p := by
  rw [factorization_centralBinom_eq_supply hp
    (b := Nat.log p (2 * m) + S.sup id + 1) (by omega)]
  apply card_le_card
  intro t ht
  apply mem_filter.mpr
  have htSup : t ≤ S.sup id := le_sup (f := id) ht
  exact ⟨mem_Ico.mpr ⟨hS0 t ht, by omega⟩, by have := hS t ht; omega⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem one_le_factorization_centralBinom_of_window {p m t : ℕ} (hp : p.Prime)
    (ht : 1 ≤ t) (h1 : m < p ^ t) (h2 : p ^ t ≤ 2 * m) :
    1 ≤ (centralBinom m).factorization p := by
  have h := card_le_factorization_centralBinom (m := m) hp {t}
    (by simpa using ht) (by simpa [Nat.mod_eq_of_lt h1] using h2)
  simpa using h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem factorization_centralBinom_le_of_mod {p m m' T : ℕ} (hp : p.Prime)
    (hlt : m' < p ^ T) (hmod : m % p ^ T = m') :
    (centralBinom m').factorization p ≤ (centralBinom m).factorization p := by
  rw [factorization_centralBinom_eq_supply hp (b := Nat.log p (2 * m') + 1) (by omega)]
  apply card_le_factorization_centralBinom hp
  · intro t ht
    exact (mem_Ico.mp (mem_filter.mp ht).1).1
  · intro t ht
    have hcarry := (mem_filter.mp ht).2
    have htT : t ≤ T := by
      by_contra hn
      have hpw : p ^ (T + 1) ≤ p ^ t := Nat.pow_le_pow_right hp.pos (by omega)
      have hrem := Nat.mod_le m' (p ^ t)
      rw [pow_succ] at hpw
      have hp2 := hp.two_le
      nlinarith
    have he : m % p ^ t = m' % p ^ t := by
      rw [← hmod, Nat.mod_mod_of_dvd m (Nat.pow_dvd_pow p htT)]
    rw [he]
    omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rowGood_of_rough_part {B m : ℕ}
    (h : ∀ p : ℕ, p.Prime → B < p → p ∣ m →
      m.factorization p ≤ (centralBinom m).factorization p) : RowGood B m := by
  intro p hp hBp
  by_cases hpm : p ∣ m
  · exact h p hp hBp hpm
  · rw [factorization_eq_zero_of_not_dvd hpm]
    exact Nat.zero_le _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rowGood_mul_two_primes {B p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (h1 : 3 * p ≤ 2 * q) (h2 : q ≤ 2 * p) : RowGood B (p * q) := by
  have hnd : ¬ p ∣ q := by
    rw [Nat.prime_dvd_prime_iff_eq hp hq]
    omega
  have hnd' : ¬ q ∣ p := Nat.not_dvd_of_pos_of_lt hp.pos hpq
  have hq2p : q < 2 * p := by
    apply lt_of_le_of_ne h2
    intro he
    apply hnd
    rw [he]
    exact dvd_mul_left p 2
  have hqmod : q % p = q - p := by
    have he : q = p + (q - p) := by omega
    conv_lhs => rw [he, Nat.add_mod]
    simp only [Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : q - p < p)]
  have hcp : 1 ≤ (centralBinom q).factorization p := by
    have h := card_le_factorization_centralBinom (m := q) hp {1}
      (by simp) (by
        intro t ht
        have ht1 : t = 1 := mem_singleton.mp ht
        subst t
        simp only [pow_one, hqmod]
        omega)
    simpa using h
  have hcq : 1 ≤ (centralBinom p).factorization q :=
    one_le_factorization_centralBinom_of_window hq (t := 1) (by omega)
      (by simpa using hpq) (by simpa using h2)
  apply rowGood_of_rough_part
  intro r hr _ hrd
  rcases hr.dvd_mul.mp hrd with hrp | hrq
  · have he := (Nat.prime_dvd_prime_iff_eq hr hp).mp hrp
    subst r
    rw [Nat.factorization_mul hp.ne_zero hq.ne_zero, Finsupp.add_apply,
      hp.factorization_self, Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
    have he : (centralBinom (p * q)).factorization p = (centralBinom q).factorization p :=
      by simpa using factorization_centralBinom_pow_mul (a := 1) (w := q) hp
    rw [he]
    exact hcp
  · have he := (Nat.prime_dvd_prime_iff_eq hr hq).mp hrq
    subst r
    rw [Nat.factorization_mul hp.ne_zero hq.ne_zero, Finsupp.add_apply,
      hq.factorization_self, Nat.factorization_eq_zero_of_not_dvd hnd', zero_add]
    have he : (centralBinom (p * q)).factorization q = (centralBinom p).factorization q :=
      by simpa [mul_comm] using factorization_centralBinom_pow_mul (a := 1) (w := p) hq
    rw [he]
    exact hcq

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem goodWitness_of_rowGood {K N : ℕ} (hN : K < N) (hsmall : SmallPrimeCond K N)
    (hrows : ∀ i, 1 ≤ i → i ≤ K → RowGood (2 * K) (N - i)) : GoodWitness K (N - 1) := by
  have hK : K ≤ N - 1 := by omega
  refine ⟨hK, ?_⟩
  intro p hp
  have hb : Nat.log p (2 * (N - 1)) < Nat.log p (2 * (N - 1)) + 1 := by omega
  have hnb : N - 1 < p ^ (Nat.log p (2 * (N - 1)) + 1) :=
    lt_of_le_of_lt (by omega) (Nat.lt_pow_of_log_lt hp.one_lt hb)
  by_cases hps : p ≤ 2 * K
  · apply demand_le_supply_of_pow_dvd_succ hp hK
      (A := K + (K !).factorization p)
    · simpa only [Nat.sub_add_cancel (by omega : 1 ≤ N)] using hsmall p hp hps
    · exact Nat.lt_two_pow_self.trans_le
        ((Nat.pow_le_pow_left hp.two_le K).trans
          (Nat.pow_le_pow_right hp.pos (by omega)))
    · omega
    · exact hb
  · rw [← factorization_centralBinom_eq_supply hp hb]
    by_cases hex : ∃ j ∈ range K, p ∣ N - 1 - j
    · obtain ⟨j, hj, hd⟩ := hex
      have hjK := mem_range.mp hj
      have hjp : 2 * j < p := by omega
      rw [demand_eq_factorization_of_le hp (by omega) hK hjK hd hnb]
      have hr := hrows (j + 1) (by omega) (by omega) p hp (by omega)
      have hsub : N - (j + 1) = N - 1 - j := by omega
      rw [hsub] at hr
      obtain ⟨w, hw⟩ := hd
      have hn : N - 1 = j + p * w := by omega
      have he : (centralBinom (N - 1)).factorization p =
          (centralBinom (N - 1 - j)).factorization p := by
        rw [hn, factorization_centralBinom_shift_one hp hjp]
        rw [show j + p * w - j = p * w by omega]
        simpa using (factorization_centralBinom_pow_mul (a := 1) (w := w) hp).symm
      rw [he]
      exact hr
    · have hz : demand p (N - 1) K (Nat.log p (2 * (N - 1)) + 1) = 0 := by
        rw [← factorization_descFactorial_eq_demand hp hK hnb,
          descFactorial_eq_prod_range,
          factorization_prod_apply (fun j hj =>
            (Nat.sub_pos_of_lt (lt_of_lt_of_le (mem_range.mp hj) hK)).ne')]
        apply sum_eq_zero
        intro j hj
        exact factorization_eq_zero_of_not_dvd (fun hd => hex ⟨j, hj, hd⟩)
      rw [hz]
      exact Nat.zero_le _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def smallModulus (K : ℕ) : ℕ :=
  ∏ q ∈ (Finset.range (2 * K + 1)).filter Nat.Prime, q ^ (K + (K !).factorization q)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem smallPrimeCond_iff_dvd {K N : ℕ} : SmallPrimeCond K N ↔ smallModulus K ∣ N := by
  constructor
  · intro h
    apply Finset.prod_dvd_of_isRelPrime
    · intro p hp q hq hpq
      exact Nat.coprime_iff_isRelPrime.mp
        (((Nat.coprime_primes (mem_filter.mp hp).2 (mem_filter.mp hq).2).mpr hpq).pow _ _)
    · intro q hq
      exact h q (mem_filter.mp hq).2 (by have := mem_range.mp (mem_filter.mp hq).1; omega)
  · intro h q hq hqK
    apply dvd_trans _ h
    exact Finset.dvd_prod_of_mem _ (mem_filter.mpr ⟨mem_range.mpr (by omega), hq⟩)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma smallModulus_pos (K : ℕ) : 0 < smallModulus K := by
  apply Finset.prod_pos
  intro q hq
  exact pow_pos (mem_filter.mp hq).2.pos _


open Nat Finset

                                                                                   
                                                              
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma tail_factorial_rem {p r w : ℕ} (hp : Nat.Prime p) (hr : r < p) :
    (p * w + r)!.factorization p = (w !).factorization p + w := by
  induction r with
  | zero => simpa using Nat.factorization_factorial_mul (n := w) hp
  | succ r ih =>
    rw [show p * w + (r + 1) = p * w + r + 1 by omega, factorial_succ,
      Nat.factorization_mul (by omega) (factorial_ne_zero _), Finsupp.add_apply,
      ih (by omega)]
    have hn : ¬ p ∣ p * w + (r + 1) := by
      rw [← Nat.dvd_add_iff_right (dvd_mul_right p w)]
      exact Nat.not_dvd_of_pos_of_lt (by omega) hr
    rw [show p * w + r + 1 = p * w + (r + 1) by omega,
      factorization_eq_zero_of_not_dvd hn, zero_add]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma tail_factorial_identity (p n : ℕ) :
    (centralBinom n).factorization p + (n !).factorization p + (n !).factorization p =
      (2 * n)!.factorization p := by
  have he : centralBinom n * n ! * n ! = (2 * n)! := by
    simpa only [centralBinom_eq_two_mul_choose, show 2 * n - n = n by omega] using
      (Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ 2 * n))
  have hv := congrArg (fun x : ℕ => x.factorization p) he
  simpa only [Nat.factorization_mul (centralBinom_ne_zero n) (factorial_ne_zero n),
    Nat.factorization_mul (mul_ne_zero (centralBinom_ne_zero n) (factorial_ne_zero n))
      (factorial_ne_zero n), Finsupp.add_apply] using hv

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tail_carry_step {p r : ℕ} (hp : Nat.Prime p) (hr : r < p) (w : ℕ) :
    (centralBinom w).factorization p + (if p ≤ 2 * r then 1 else 0) ≤
      (centralBinom (p * w + r)).factorization p := by
  have h1 := tail_factorial_identity p (p * w + r)
  have h2 := tail_factorial_identity p w
  rw [tail_factorial_rem hp hr] at h1
  split_ifs with h
  · have h3 := ((Nat.factorization_le_iff_dvd (factorial_ne_zero _) (factorial_ne_zero _)).mpr
      (Nat.factorial_dvd_factorial (show p * (2 * w + 1) ≤ 2 * (p * w + r) by
        rw [mul_add p, mul_one, mul_add 2, mul_left_comm p]; omega))) p
    have h4 := ((Nat.factorization_le_iff_dvd (factorial_ne_zero _) (factorial_ne_zero _)).mpr
      (Nat.factorial_dvd_factorial (show 2 * w ≤ 2 * w + 1 by omega))) p
    rw [Nat.factorization_factorial_mul hp] at h3
    omega
  · rw [show 2 * (p * w + r) = p * (2 * w) + 2 * r by ring,
      tail_factorial_rem hp (by omega)] at h1
    omega

                                                                              
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def tailWeight (p d n : ℕ) : ℕ :=
  2 ^ (d - (centralBinom n).factorization p)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tail_weight_block {p : ℕ} (hp : Nat.Prime p) (d w : ℕ) :
    (∑ r ∈ range p, tailWeight p (d + 1) (p * w + r)) ≤
      (p + (p + 1) / 2) * tailWeight p d w := by
  let a := (p + 1) / 2
  have ha : a ≤ p := by have := hp.two_le; dsimp [a]; omega
  have hlow :
      ∑ r ∈ range a, tailWeight p (d + 1) (p * w + r) ≤
        a * (2 * tailWeight p d w) := by
    calc
      _ ≤ ∑ _r ∈ range a, 2 * tailWeight p d w := by
        apply sum_le_sum
        intro r hr
        have h := tail_carry_step hp ((mem_range.mp hr).trans_le ha) w
        unfold tailWeight
        rw [← pow_succ']
        exact Nat.pow_le_pow_right (by decide) (by omega)
      _ = _ := by simp
  have hhigh :
      ∑ r ∈ range (p - a), tailWeight p (d + 1) (p * w + (a + r)) ≤
        (p - a) * tailWeight p d w := by
    calc
      _ ≤ ∑ _r ∈ range (p - a), tailWeight p d w := by
        apply sum_le_sum
        intro r hr
        have := mem_range.mp hr
        have h := tail_carry_step hp (show a + r < p by omega) w
        rw [ite_eq_left (show p ≤ 2 * (a + r) by dsimp [a]; omega)] at h
        unfold tailWeight
        exact Nat.pow_le_pow_right (by decide) (by omega)
      _ = _ := by simp
  have he := Finset.sum_range_add (fun r => tailWeight p (d+1) (p*w+r)) a (p-a)
  rw [Nat.add_sub_of_le ha] at he
  rw [he]
  refine (Nat.add_le_add hlow hhigh).trans ?_
  rw [← mul_assoc, ← add_mul]
  exact Nat.mul_le_mul_right _ (by dsimp [a] at *; omega)

                                                                        
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tail_weight_sum {p : ℕ} (hp : Nat.Prime p) (B d : ℕ) :
    (∑ n ∈ range (p ^ d * B), tailWeight p d n) ≤ (p + (p + 1) / 2) ^ d * B := by
  induction d with
  | zero => simp [tailWeight]
  | succ d ih =>
    have hh : ∀ M : ℕ, (∑ n ∈ range (p * M), tailWeight p (d+1) n) ≤
        (p + (p + 1) / 2) * ∑ n ∈ range M, tailWeight p d n := by
      intro M
      induction M with
      | zero => simp
      | succ M ihM =>
        rw [Nat.mul_succ, Finset.sum_range_add, sum_range_succ, mul_add]
        exact Nat.add_le_add ihM (tail_weight_block hp d M)
    rw [pow_succ', mul_assoc, pow_succ' (p + (p + 1) / 2), mul_assoc]
    exact (hh (p ^ d * B)).trans (Nat.mul_le_mul_left _ ih)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma tail_ratio_bound {p : ℕ} (hp : Nat.Prime p) (h : ℕ) :
    (p + (p + 1) / 2) ^ (8 * h) ≤ 2 ^ (6 * h) * p ^ (8 * h) := by
  have hb : 3 * (p + (p + 1) / 2) ≤ 5 * p := by have := hp.two_le; omega
  have hc : (p + (p + 1) / 2) ^ 8 ≤ 2 ^ 6 * p ^ 8 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 3 ^ 8 by decide)
    rw [← mul_pow, ← mul_assoc]
    refine (Nat.pow_le_pow_left hb 8).trans ?_
    rw [mul_pow]
    exact Nat.mul_le_mul_right _ (by decide)
  rw [pow_mul, pow_mul 2, pow_mul p, ← mul_pow]
  exact Nat.pow_le_pow_left hc _

                                                                        
                                                                
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tail_low_carries {p : ℕ} (hp : Nat.Prime p) (B h : ℕ) :
    2 ^ h * Finset.card {n ∈ range (p ^ (8 * h) * B) | (centralBinom n).factorization p ≤ h} ≤
      p ^ (8 * h) * B := by
  let S := (range (p ^ (8 * h) * B)).filter (fun n => (centralBinom n).factorization p ≤ h)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 ^ (6 * h) from pow_pos (by decide) _)
  calc
    _ = ∑ _n ∈ S, 2 ^ (7 * h) := by
      rw [sum_const, smul_eq_mul, ← mul_assoc, ← pow_add,
        show 6 * h + h = 7 * h by omega, mul_comm]
    _ ≤ ∑ n ∈ S, tailWeight p (8 * h) n := by
      apply sum_le_sum
      intro n hn
      have := (mem_filter.mp hn).2
      exact Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ ∑ n ∈ range (p ^ (8 * h) * B), tailWeight p (8 * h) n :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    _ ≤ _ := (tail_weight_sum hp B (8 * h)).trans (by
      rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (tail_ratio_bound hp h))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def tailBad (p X : ℕ) : Finset ℕ :=
  (range (2 * X)).filter fun n => (centralBinom n).factorization p < n.factorization p

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma tail_count_split {p X B h : ℕ} (hp : Nat.Prime p)
    (hcov : 2 * X ≤ p ^ (8 * h + 1) * B) :
    (tailBad p X).card ≤ 2 * X / p ^ (h + 1) +
      Finset.card {n ∈ range (p ^ (8 * h) * B) | (centralBinom n).factorization p ≤ h} := by
  let A := (range (2 * X).succ).filter fun n => n ≠ 0 ∧ p ^ (h + 1) ∣ n
  let S := (range (p ^ (8 * h) * B)).filter fun n => (centralBinom n).factorization p ≤ h
  have hs : tailBad p X ⊆ A ∪ S.image (fun m => p * m) := by
    intro n hn
    obtain ⟨hl, hv⟩ := mem_filter.mp hn
    have hlt : n < 2 * X := mem_range.mp hl
    have hn0 : n ≠ 0 := by
      rintro rfl
      simp at hv
    by_cases ha : h + 1 ≤ n.factorization p
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (by omega),
        hn0, (hp.pow_dvd_iff_le_factorization hn0).mpr ha⟩)
    have hd : p ∣ n := by
      by_contra ht
      rw [Nat.factorization_eq_zero_of_not_dvd ht] at hv
      omega
    have he := Nat.mul_div_cancel' hd
    have hc : (centralBinom (n / p)).factorization p ≤ h := by
      have hu := tail_carry_step hp hp.pos (n / p)
      rw [add_zero, he] at hu
      omega
    have hb : n / p < p ^ (8 * h) * B := by
      rw [Nat.div_lt_iff_lt_mul hp.pos]
      rw [pow_succ, mul_right_comm] at hcov
      exact hlt.trans_le hcov
    exact mem_union_right _ (mem_image.mpr ⟨n/p, mem_filter.mpr ⟨mem_range.mpr hb,hc⟩,he⟩)
  refine (card_le_card hs).trans ((card_union_le _ _).trans ?_)
  exact Nat.add_le_add (Nat.card_multiples' (2 * X) (p ^ (h+1))).le card_image_le

                                                                   
                                                          
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tail_bad_single {p X h : ℕ} (hp : Nat.Prime p) (hX : p ^ (8 * h + 1) ≤ X) :
    p * (2 ^ h * (tailBad p X).card) ≤ 5 * X := by
  let B := 2 * X / p ^ (8 * h + 1) + 1
  have hc : 2 * X ≤ p ^ (8 * h + 1) * B :=
    (Nat.lt_mul_div_succ _ (pow_pos hp.pos _)).le
  have hd : p ^ (8 * h + 1) * B ≤ 3 * X := by
    dsimp [B]
    rw [Nat.mul_succ]
    have := Nat.mul_div_le (2 * X) (p ^ (8*h+1))
    omega
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (tail_count_split hp hc))).trans ?_
  rw [mul_add, mul_add]
  have hhi : p * (2 ^ h * (2 * X / p ^ (h + 1))) ≤ 2 * X := by
    rw [← mul_assoc]
    refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left p (Nat.pow_le_pow_left hp.two_le h))).trans ?_
    rw [← pow_succ']
    exact Nat.mul_div_le _ _
  have hlo := Nat.mul_le_mul_left p (tail_low_carries hp B h)
  rw [← mul_assoc p (p ^ (8 * h)) B, ← pow_succ'] at hlo
  exact (Nat.add_le_add hhi (hlo.trans hd)).trans (by omega)


                                                                    
                                                                 
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tail_recip_band {T : ℕ} (hT : 1 < T) (S : Finset ℕ)
    (hs : ∀ p ∈ S, Nat.Prime p ∧ p ≤ T ∧ T ≤ p ^ 2) :
    ∑ p ∈ S, T / p ≤ 2 * T := by
  have hsub : S ⊆ (T !).primeFactors := by
    intro p hp
    obtain ⟨hp', hle, _⟩ := hs p hp
    exact Nat.mem_primeFactors.mpr ⟨hp',hp'.dvd_factorial.mpr hle,factorial_ne_zero _⟩
  have hpr : (∏ p ∈ S, p ^ (T / p)) ≤ T ! := by
    calc
      _ ≤ ∏ p ∈ S, p ^ (T !).factorization p := by
        apply Finset.prod_le_prod
        intro p hp
        have hpp := (hs p hp).1
        apply Nat.pow_le_pow_right hpp.pos
        have h := ((Nat.factorization_le_iff_dvd (factorial_ne_zero _) (factorial_ne_zero _)).mpr
          (Nat.factorial_dvd_factorial (Nat.mul_div_le T p))) p
        rw [Nat.factorization_factorial_mul hpp] at h
        omega
      _ ≤ T ! := by
        apply Nat.le_of_dvd (factorial_pos _)
        have h := Finset.prod_dvd_prod_of_subset _ _ (fun p => p ^ (T !).factorization p) hsub
        rwa [← Nat.prod_primeFactors_pow_factorization (factorial_ne_zero _)] at h
  apply (Nat.pow_le_pow_iff_right hT).mp
  calc
    T ^ (∑ p ∈ S, T / p) = ∏ p ∈ S, T ^ (T / p) := (prod_pow_eq_pow_sum _ _ _).symm
    _ ≤ ∏ p ∈ S, (p ^ 2) ^ (T / p) := by
      exact Finset.prod_le_prod (fun p hp => Nat.pow_le_pow_left (hs p hp).2.2 _)
    _ = (∏ p ∈ S, p ^ (T / p)) ^ 2 := by
      rw [← Finset.prod_pow]
      exact prod_congr rfl fun p _ => by rw [← pow_mul, mul_comm 2, pow_mul]
    _ ≤ (T ^ T) ^ 2 := Nat.pow_le_pow_left (hpr.trans (factorial_le_pow T)) _
    _ = T ^ (2 * T) := by rw [← pow_mul, mul_comm T]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma tail_sum_band {X h : ℕ} (hh : 1 ≤ h) (S : Finset ℕ)
    (hs : ∀ p ∈ S, Nat.Prime p ∧ p ^ (8 * h + 1) ≤ X ∧ X < p ^ (8 * (h + 1) + 1)) :
    2 ^ h * ∑ p ∈ S, (tailBad p X).card ≤ 20 * X := by
  rcases S.eq_empty_or_nonempty with hS | hS
  · simp [hS]
  let T := S.max' hS
  have ht := hs T (max'_mem S hS)
  have he : ∀ p ∈ S, Nat.Prime p ∧ p ≤ T ∧ T ≤ p ^ 2 := by
    intro p hp
    obtain ⟨hpp, _, hlt⟩ := hs p hp
    refine ⟨hpp, le_max' S p hp, ?_⟩
    apply (Nat.pow_le_pow_iff_left (by omega : 8 * h + 1 ≠ 0)).mp
    rw [← pow_mul]
    exact (ht.2.1.trans hlt.le).trans (Nat.pow_le_pow_right hpp.pos (by omega))
  apply Nat.le_of_mul_le_mul_left _ ht.1.pos
  calc
    _ = ∑ p ∈ S, T * (2 ^ h * (tailBad p X).card) := by rw [Finset.mul_sum, Finset.mul_sum]
    _ ≤ ∑ p ∈ S, 10 * X * (T / p) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hpp, hle, _⟩ := he p hp
      have hb : T ≤ 2 * (T / p) * p := by
        have hx := Nat.lt_mul_div_succ T hpp.pos
        have hy : 1 ≤ T / p := (Nat.one_le_div_iff hpp.pos).mpr hle
        rw [mul_comm _ p]
        exact hx.le.trans (Nat.mul_le_mul_left p (by omega))
      calc
        _ ≤ 2 * (T / p) * p * (2 ^ h * (tailBad p X).card) := Nat.mul_le_mul_right _ hb
        _ ≤ 2 * (T / p) * (5 * X) := by
          rw [mul_assoc]
          exact Nat.mul_le_mul_left _ (tail_bad_single hpp (hs p hp).2.1)
        _ = _ := by ring
    _ = 10 * X * ∑ p ∈ S, T / p := (Finset.mul_sum _ _ _).symm
    _ ≤ 10 * X * (2 * T) := Nat.mul_le_mul_left _ (tail_recip_band ht.1.one_lt S he)
    _ = _ := by ring

                                                                 
                                       
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma tail_sum_aux {X : ℕ} (k h : ℕ) (hh : 1 ≤ h)
    (hk : X < 2 ^ (8 * (h + k) + 1))
    (S : Finset ℕ) (hs : ∀ p ∈ S, Nat.Prime p ∧ p ^ (8 * h + 1) ≤ X) :
    2 ^ h * ∑ p ∈ S, (tailBad p X).card ≤ 40 * X := by
  induction k generalizing h S with
  | zero =>
    have hS : S = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hpp,hpow⟩ := hs p hp
      exact (Nat.not_lt_of_ge ((Nat.pow_le_pow_left hpp.two_le (8*h+1)).trans hpow)) hk
    simp [hS]
  | succ k ih =>
    let f := fun p : ℕ => p ^ (8 * (h + 1) + 1) ≤ X
    have hup := ih (h + 1) (by omega) (by rwa [show h + 1 + k = h + k.succ by omega])
      (S.filter f) (by
        intro p hp
        obtain ⟨hp',hq⟩ := mem_filter.mp hp
        exact ⟨(hs p hp').1, hq⟩)
    have hlo := tail_sum_band (X := X) hh (S.filter (fun p => ¬ f p)) (by
      intro p hp
      obtain ⟨hp',hq⟩ := mem_filter.mp hp
      exact ⟨(hs p hp').1,(hs p hp').2,lt_of_not_ge hq⟩)
    rw [← sum_filter_add_sum_filter_not S f, mul_add]
    rw [pow_succ', mul_assoc] at hup
    have hu : 2 ^ h * ∑ p ∈ S.filter f, (tailBad p X).card ≤ 20 * X := by omega
    exact (Nat.add_le_add hu hlo).trans (by omega)


                                                                               
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tail_prime_sum (X V : ℕ) (hV : 9 ≤ V) :
    2 ^ ((V - 1) / 8) * (∑ p ∈ X.primesLE with p ^ V ≤ X, (tailBad p X).card) ≤
      40 * X := by
  apply tail_sum_aux X _ (by omega)
  · exact Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  · intro p hp
    obtain ⟨hp', hpow⟩ := mem_filter.mp hp
    have hpp := (Nat.mem_primesLE.mp hp').2
    exact ⟨hpp,(Nat.pow_le_pow_right hpp.pos (by omega)).trans hpow⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def tailPrimes (V n : ℕ) : Finset ℕ :=
  n.primesLE.filter fun p => p ^ V ≤ n ∧ (centralBinom n).factorization p < n.factorization p

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tailPrimes_nonempty {V n : ℕ} (hV : 1 ≤ V) :
    (tailPrimes V n).Nonempty ↔
      ∃ p : ℕ, Nat.Prime p ∧ p ^ V ≤ n ∧ (centralBinom n).factorization p < n.factorization p := by
  constructor
  · rintro ⟨p,hp⟩
    obtain ⟨hp',hv⟩ := mem_filter.mp hp
    exact ⟨p,(Nat.mem_primesLE.mp hp').2,hv⟩
  · rintro ⟨p,hp,hpow,hv⟩
    have hle : p ≤ n := by
      simpa using (Nat.pow_le_pow_right hp.pos hV).trans hpow
    exact ⟨p,mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hle,hp⟩,hpow,hv⟩⟩

                                                                                 
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tail_count (X V : ℕ) (hV : 9 ≤ V) :
    2 ^ ((V - 1) / 8) * Finset.card {i ∈ range X | (tailPrimes V (i+1)).Nonempty} ≤ 40 * X := by
  let S := X.primesLE.filter fun p => p ^ V ≤ X
  have hc : Finset.card {i ∈ range X | (tailPrimes V (i+1)).Nonempty} ≤
      (S.biUnion (fun p => tailBad p X)).card := by
    refine card_le_card_of_injOn (fun i => i + 1) ?_ ?_
    · intro i hi
      obtain ⟨hl, p, hp⟩ := mem_filter.mp hi
      have := mem_range.mp hl
      obtain ⟨hpp, hpow, hv⟩ := mem_filter.mp hp
      obtain ⟨hp1,hp2⟩ := Nat.mem_primesLE.mp hpp
      exact mem_biUnion.mpr ⟨p, mem_filter.mpr
        ⟨Nat.mem_primesLE.mpr ⟨by omega,hp2⟩,by omega⟩, mem_filter.mpr ⟨mem_range.mpr (by change i + 1 < 2 * X; omega),hv⟩⟩
    · intro i _ j _ hij
      exact Nat.add_right_cancel hij
  exact (Nat.mul_le_mul_left _ (hc.trans card_biUnion_le)).trans (tail_prime_sum X V hV)


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tail_dyadic (X V : ℕ) (hV : 9 ≤ V) :
    2 ^ ((V - 1) / 8) * Finset.card {n ∈ Ico X (2 * X) | (tailPrimes V n).Nonempty} ≤ 80 * X := by
  have hc : Finset.card {n ∈ Ico X (2 * X) | (tailPrimes V n).Nonempty} ≤
      Finset.card {i ∈ range (2 * X) | (tailPrimes V (i+1)).Nonempty} := by
    refine card_le_card_of_injOn (fun n => n - 1) ?_ ?_
    · intro n hn
      obtain ⟨hl,hp⟩ := mem_filter.mp hn
      obtain ⟨hn1,hn2⟩ := mem_Ico.mp hl
      change n - 1 ∈ _
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),by rwa [Nat.sub_add_cancel (by omega)]⟩
    · intro n hn m hm he
      obtain ⟨hn1,hn2⟩ := mem_Ico.mp (mem_filter.mp hn).1
      obtain ⟨hm1,hm2⟩ := mem_Ico.mp (mem_filter.mp hm).1
      change n - 1 = m - 1 at he
      omega
  exact (Nat.mul_le_mul_left _ hc).trans ((tail_count _ _ hV).trans (by omega))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tail_weighted (X V : ℕ) (hV : 9 ≤ V) (g : ℕ → ℝ) (hg₀ : 0 ≤ g) (hg : Antitone g) :
    (2 : ℝ) ^ ((V - 1) / 8) * (∑ i ∈ range X with (tailPrimes V (i+1)).Nonempty, g i) ≤
      40 * ∑ i ∈ range X, g i := by
  let f : ℕ → ℝ := fun i =>
    if (tailPrimes V (i+1)).Nonempty then 2 ^ ((V - 1) / 8) else 0
  have hfc : ∀ k ≤ X, ∑ i ∈ range k, f i ≤ ∑ _i ∈ range k, (40 : ℝ) := by
    intro k _
    unfold f
    rw [← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, card_range,
      mul_comm _ ((2 : ℝ) ^ _), mul_comm _ (40 : ℝ)]
    exact_mod_cast tail_count k V hV
  have hh := Finset.sum_mul_le_sum_mul_of_sum_range_le hfc hg₀ (hg.antitoneOn (s := Set.Iio X))
  simp only [f, ite_mul, zero_mul] at hh
  rw [← sum_filter, ← Finset.mul_sum, ← Finset.mul_sum] at hh
  exact hh

                                                       
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tail_harmonic (X V : ℕ) (hV : 9 ≤ V) :
    (2 : ℝ) ^ ((V - 1) / 8) *
        (∑ i ∈ range X with (tailPrimes V (i+1)).Nonempty, 1 / ((i : ℝ)+1)) ≤
      40 * ∑ i ∈ range X, 1 / ((i : ℝ)+1) := by
  apply tail_weighted X V hV (fun i => 1 / ((i : ℝ)+1))
  · intro i
    change 0 ≤ 1 / ((i : ℝ)+1)
    positivity
  · intro i j hij
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)


                                                       
                                                      
                                                                            

open Nat Finset Real

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def lowDigitWeight (x : ℝ) : ℝ :=
  1 + sin (2 * π * x) / 2 - sin (2 * π * x) ^ 2 / 4

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitWeight_nonneg (x : ℝ) : 0 ≤ lowDigitWeight x := by
  unfold lowDigitWeight
  linarith [Real.neg_one_le_sin (2 * π * x), Real.sin_sq_le_one (2 * π * x)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitWeight_lower_half {x : ℝ} (hx : 0 ≤ x) (hhalf : 2 * x ≤ 1) :
    1 ≤ lowDigitWeight x := by
  have h : 0 ≤ sin (2 * π * x) := Real.sin_nonneg_of_nonneg_of_le_pi
    (by positivity) (by nlinarith [mul_le_mul_of_nonneg_left hhalf Real.pi_pos.le])
  unfold lowDigitWeight
  nlinarith [Real.sin_le_one (2 * π * x)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitWeight_mod (n q : ℕ) (hq : 0 < q) :
    lowDigitWeight ((n : ℝ) / q) = lowDigitWeight (((n % q : ℕ) : ℝ) / q) := by
  have hq' : (q : ℝ) ≠ 0 := by positivity
  have h : (n : ℝ) = ((n % q : ℕ) : ℝ) + (q : ℝ) * ((n / q : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mod_add_div n q).symm
  have hx : 2 * π * ((n : ℝ) / q) =
      2 * π * (((n % q : ℕ) : ℝ) / q) + ((n / q : ℕ) : ℝ) * (2 * π) := by
    conv_lhs => rw [h]
    field_simp
  unfold lowDigitWeight
  rw [hx, Real.sin_add_nat_mul_two_pi]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitNoCarry {p n : ℕ} (hp : p.Prime)
    (hzero : (centralBinom n).factorization p = 0) (j : ℕ) (hj : 1 ≤ j) :
    2 * (n % p^j) < p^j := by
  by_contra! h
  have hc := Nat.factorization_choose' (n := n) (k := n) hp
    (show Nat.log p (n+n) < Nat.log p (n+n) + j + 1 by omega)
  rw [← two_mul, ← centralBinom_eq_two_mul_choose, hzero] at hc
  have hl : 0 < ((Ico 1 (Nat.log p (2*n) + j + 1)).filter
      (fun i => p^i ≤ n % p^i + n % p^i)).card :=
    Finset.card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_Ico.mpr ⟨hj, by omega⟩, by omega⟩⟩
  exact hl.ne hc

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def lowDigitProduct (L n p : ℕ) : ℝ :=
  ∏ j : Fin L, lowDigitWeight ((n : ℝ) / (p : ℝ) ^ (j.val + 2))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitProduct_nonneg (L n p : ℕ) : 0 ≤ lowDigitProduct L n p :=
  Finset.prod_nonneg (fun _ _ => lowDigitWeight_nonneg _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitProduct_ge_one {n p : ℕ} (hp : p.Prime)
    (hzero : (centralBinom n).factorization p = 0) (L : ℕ) :
    1 ≤ lowDigitProduct L n p := by
  apply Finset.one_le_prod₀
  intro j _
  rw [← Nat.cast_pow, lowDigitWeight_mod _ _ (pow_pos hp.pos _)]
  apply lowDigitWeight_lower_half (by positivity)
  rw [← mul_div_assoc, div_le_iff₀ (by exact_mod_cast pow_pos hp.pos _), one_mul]
  exact_mod_cast (lowDigitNoCarry hp hzero (j.val + 2) (by omega)).le

                                                                                 
                                                                
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def lowDigitFailure (n p : ℕ) : ℝ :=
  if n.factorization p = 1 ∧ (centralBinom n).factorization p < n.factorization p
  then 1 else 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitFailure_le {p : ℕ} (hp : p.Prime) (n L : ℕ) :
    lowDigitFailure n p ≤ lowDigitProduct L n p := by
  unfold lowDigitFailure
  split_ifs with h
  · exact lowDigitProduct_ge_one hp (by omega) _
  · exact lowDigitProduct_nonneg _ _ _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitUnpaid {p n : ℕ} (hp : p.Prime) (hs : ¬ p ^ 2 ∣ n)
    (hu : (centralBinom n).factorization p < n.factorization p) (L : ℕ) :
    1 ≤ lowDigitProduct L n p := by
  have hn : n ≠ 0 := fun h => hs (h.symm ▸ dvd_zero _)
  have he := mt (hp.pow_dvd_iff_le_factorization hn).mpr hs
  exact lowDigitProduct_ge_one hp (by omega) _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def lowDigitChar (x : ℝ) : ℂ :=
  Complex.exp (((2 * π * x : ℝ) : ℂ) * Complex.I)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitChar_norm (x : ℝ) : ‖lowDigitChar x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitChar_sum {ι : Type*} (s : Finset ι) (x : ι → ℝ) :
    (∏ i ∈ s, lowDigitChar (x i)) = lowDigitChar (∑ i ∈ s, x i) := by
  unfold lowDigitChar
  rw [← Complex.exp_sum, Finset.mul_sum, Complex.ofReal_sum, Finset.sum_mul]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def lowDigitBand : Finset ℤ := {0, 1, -1, 2, -2}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def lowDigitCoeff (a : ℤ) : ℂ :=
  if a = 0 then 7/8 else if a = 1 then -Complex.I/4
  else if a = -1 then Complex.I/4 else 1/16

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitCoeff_norm (a : ℤ) : ‖lowDigitCoeff a‖ ≤ 1 := by
  unfold lowDigitCoeff
  split_ifs <;> norm_num [norm_div, Complex.norm_I]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitTrig (x : ℝ) :
    (lowDigitWeight x : ℂ) = ∑ a ∈ lowDigitBand,
      lowDigitCoeff a * lowDigitChar ((a : ℝ) * x) := by
  have hcos : Real.cos (2 * (2 * π * x)) = 1 - 2 * Real.sin (2 * π * x) ^ 2 := by
    rw [Real.cos_two_mul']
    linarith [Real.sin_sq_add_cos_sq (2 * π * x)]
  have hid : lowDigitWeight x =
      7 / 8 + Real.sin (2 * π * x) / 2 + Real.cos (2 * (2 * π * x)) / 8 := by
    rw [hcos, lowDigitWeight]
    ring
  rw [hid]
  norm_num [lowDigitBand, lowDigitCoeff, lowDigitChar, Finset.sum_insert]
  simp only [← neg_mul, Complex.exp_mul_I]
  ring_nf
  simp [Complex.I_sq]
  ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def lowDigitFreq (L : ℕ) : Finset (Fin L → ℤ) :=
  Fintype.piFinset (fun _ => lowDigitBand)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def lowDigitNonzero (L : ℕ) : Finset (Fin L → ℤ) :=
  (lowDigitFreq L).erase 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitFreq_mem {L : ℕ} {a : Fin L → ℤ} (ha : a ∈ lowDigitNonzero L) :
    a ≠ 0 ∧ ∀ j, -2 ≤ a j ∧ a j ≤ 2 := by
  obtain ⟨hne, ha⟩ := Finset.mem_erase.mp ha
  refine ⟨hne, fun j => ?_⟩
  have hj : a j ∈ lowDigitBand := Fintype.mem_piFinset.mp ha j
  simp only [lowDigitBand, Finset.mem_insert, Finset.mem_singleton] at hj
  omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def lowDigitCoeffVec {L : ℕ} (a : Fin L → ℤ) : ℂ :=
  ∏ j, lowDigitCoeff (a j)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitCoeffVec_norm {L : ℕ} (a : Fin L → ℤ) :
    ‖lowDigitCoeffVec a‖ ≤ 1 := by
  rw [lowDigitCoeffVec, norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => lowDigitCoeff_norm _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def lowDigitPhase {L : ℕ} (n p : ℕ) (a : Fin L → ℤ) : ℝ :=
  ∑ j : Fin L, (a j : ℝ) * ((n : ℝ) / (p : ℝ) ^ (j.val + 2))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitFourier_full (L n p : ℕ) :
    (lowDigitProduct L n p : ℂ) =
      ∑ a ∈ lowDigitFreq L, lowDigitCoeffVec a * lowDigitChar (lowDigitPhase n p a) := by
  let t (j : Fin L) : ℝ := (n : ℝ) / (p : ℝ)^(j.val + 2)
  rw [lowDigitProduct, Complex.ofReal_prod]
  simp_rw [lowDigitTrig]
  rw [← Finset.sum_prod_piFinset lowDigitBand
    (fun j : Fin L => fun a : ℤ => lowDigitCoeff a * lowDigitChar ((a : ℝ) * t j))]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.prod_mul_distrib, lowDigitChar_sum]
  rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitFourier (L n p : ℕ) :
    (lowDigitProduct L n p : ℂ) = (7/8 : ℂ)^L +
      ∑ a ∈ lowDigitNonzero L, lowDigitCoeffVec a * lowDigitChar (lowDigitPhase n p a) := by
  have hz : (0 : Fin L → ℤ) ∈ lowDigitFreq L :=
    Fintype.mem_piFinset.mpr (fun _ => by simp [lowDigitBand])
  rw [lowDigitFourier_full, ← Finset.add_sum_erase _ _ hz, lowDigitNonzero]
  congr 1
  simp [lowDigitCoeffVec, lowDigitPhase, lowDigitCoeff, lowDigitChar, div_pow]

                                                                             
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def lowDigitBin (v n : ℕ) : Finset ℕ :=
  n.primeFactors.filter (fun p => p^v ≤ n ∧ n < p^(v+1))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitBin_prime {v n p : ℕ} (h : p ∈ lowDigitBin v n) : p.Prime :=
  Nat.prime_of_mem_primeFactors (mem_filter.mp h).1

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitBin_card (v n : ℕ) : (lowDigitBin v n).card ≤ v := by
  let S := lowDigitBin v n
  by_contra! h
  have hcnt : v + 1 ≤ S.card := h
  have hS : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨p,hp⟩ := hS
  have hn : 0 < n :=
    Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp (mem_filter.mp hp).1).2.2
  have hsub : S ⊆ n.primeFactors := Finset.filter_subset _ _
  have hprod : ∏ q ∈ S, q ≤ n := Nat.le_of_dvd hn
    ((Finset.prod_dvd_prod_of_subset _ _ (fun q => q) hsub).trans (Nat.prod_primeFactors_dvd n))
  have hstrict : (∏ _q ∈ S, n) < ∏ q ∈ S, q ^ (v+1) :=
    Finset.prod_lt_prod_of_nonempty₀ (fun _ _ => hn)
      (fun q hq => (Finset.mem_filter.mp hq).2.2) ⟨p,hp⟩
  rw [Finset.prod_const, Finset.prod_pow] at hstrict
  exact hstrict.not_ge ((Nat.pow_le_pow_left hprod _).trans (Nat.pow_le_pow_right hn hcnt))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def lowDigitMarker {L : ℕ} (v n : ℕ) (a : Fin L → ℤ) : ℂ :=
  ∑ p ∈ lowDigitBin v n, lowDigitChar (lowDigitPhase n p a)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitMarker_norm {L : ℕ} (v n : ℕ) (a : Fin L → ℤ) :
    ‖lowDigitMarker v n a‖ ≤ (v : ℝ) := by
  apply (norm_sum_le _ _).trans
  simp only [lowDigitChar_norm, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast lowDigitBin_card v n

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitBin_fourier (v n L : ℕ) :
    ((∑ p ∈ lowDigitBin v n, lowDigitProduct L n p : ℝ) : ℂ) =
    (((lowDigitBin v n).card : ℝ) * (7/8:ℝ)^L : ℝ) +
    ∑ a ∈ lowDigitNonzero L, lowDigitCoeffVec a * lowDigitMarker v n a := by
  rw [Complex.ofReal_sum]
  simp_rw [lowDigitFourier]
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_comm]
  simp only [Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_pow,
    Complex.ofReal_div, Complex.ofReal_ofNat, lowDigitMarker, Finset.mul_sum]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitBin_estimate (v n L : ℕ) :
    ∑ p ∈ lowDigitBin v n, lowDigitFailure n p ≤
      (v : ℝ) * (7/8:ℝ)^L +
      (∑ a ∈ lowDigitNonzero L, lowDigitCoeffVec a * lowDigitMarker v n a).re := by
  have h := congrArg Complex.re (lowDigitBin_fourier v n L)
  simp only [Complex.ofReal_re, Complex.add_re] at h
  refine (Finset.sum_le_sum (s := lowDigitBin v n)
    (fun p hp => lowDigitFailure_le (lowDigitBin_prime hp) n L)).trans ?_
  rw [h]
  exact add_le_add_left (mul_le_mul_of_nonneg_right
    (by exact_mod_cast lowDigitBin_card v n) (by positivity)) _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitWeighted_estimate {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (N : ι → ℕ) (v L : ℕ) :
    ∑ i ∈ s, w i * ∑ p ∈ lowDigitBin v (N i), lowDigitFailure (N i) p ≤
      (∑ i ∈ s, w i) * ((v : ℝ) * (7/8:ℝ)^L) +
      (∑ a ∈ lowDigitNonzero L, lowDigitCoeffVec a *
        ∑ i ∈ s, (w i : ℂ) * lowDigitMarker v (N i) a).re := by
  refine (Finset.sum_le_sum
    (fun i hi => mul_le_mul_of_nonneg_left (lowDigitBin_estimate v (N i) L) (hw i hi))).trans ?_
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib, Finset.sum_mul]
  have hid :
      (∑ i ∈ s, (w i : ℂ) * ∑ a ∈ lowDigitNonzero L,
        lowDigitCoeffVec a * lowDigitMarker v (N i) a) =
      ∑ a ∈ lowDigitNonzero L, lowDigitCoeffVec a *
        ∑ i ∈ s, (w i : ℂ) * lowDigitMarker v (N i) a := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [← hid, Complex.re_sum]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, le_refl]


                                                                              
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def lowDigitBinAt (v X n : ℕ) : Finset ℕ :=
  n.primeFactors.filter (fun p => p^v ≤ X ∧ X < p^(v+1))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitBinAt_self (v n : ℕ) :
    lowDigitBinAt v n n = lowDigitBin v n := rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitBinAt_prime {v X n p : ℕ} (h : p ∈ lowDigitBinAt v X n) : p.Prime :=
  Nat.prime_of_mem_primeFactors (mem_filter.mp h).1

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitBinAt_card (v X n : ℕ) (hnX : n ≤ X^2) :
    (lowDigitBinAt v X n).card ≤ 2*(v+1) := by
  let S := lowDigitBinAt v X n
  by_contra! h
  have hcnt : 2*(v+1) ≤ S.card := h.le
  have hS : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨p,hp⟩ := hS
  have hn : 0 < n :=
    Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp (mem_filter.mp hp).1).2.2
  have hX : 0 < X := Nat.pos_of_ne_zero (by intro h0; simp [h0] at hnX; omega)
  have hsub : S ⊆ n.primeFactors := Finset.filter_subset _ _
  have hprod : ∏ q ∈ S, q ≤ X^2 := (Nat.le_of_dvd hn
    ((Finset.prod_dvd_prod_of_subset _ _ (fun q => q) hsub).trans
      (Nat.prod_primeFactors_dvd n))).trans hnX
  have hstrict : (∏ _q ∈ S, X) < ∏ q ∈ S, q ^ (v+1) :=
    Finset.prod_lt_prod_of_nonempty₀ (fun _ _ => hX)
      (fun q hq => (Finset.mem_filter.mp hq).2.2) ⟨p,hp⟩
  rw [Finset.prod_const, Finset.prod_pow] at hstrict
  apply hstrict.not_ge
  refine (Nat.pow_le_pow_left hprod _).trans ?_
  rw [← pow_mul]
  exact Nat.pow_le_pow_right hX hcnt

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def lowDigitMarkerAt {L : ℕ} (v X n : ℕ) (a : Fin L → ℤ) : ℂ :=
  ∑ p ∈ lowDigitBinAt v X n, lowDigitChar (lowDigitPhase n p a)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitMarkerAt_self {L : ℕ} (v n : ℕ) (a : Fin L → ℤ) :
    lowDigitMarkerAt v n n a = lowDigitMarker v n a := rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitMarkerAt_norm {L : ℕ} (v X n : ℕ) (a : Fin L → ℤ) (hnX : n ≤ X^2) :
    ‖lowDigitMarkerAt v X n a‖ ≤ 2*((v : ℝ)+1) := by
  apply (norm_sum_le _ _).trans
  simp only [lowDigitChar_norm, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast lowDigitBinAt_card v X n hnX

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitBinAt_fourier (v X n L : ℕ) :
    ((∑ p ∈ lowDigitBinAt v X n, lowDigitProduct L n p : ℝ) : ℂ) =
    (((lowDigitBinAt v X n).card : ℝ) * (7/8:ℝ)^L : ℝ) +
    ∑ a ∈ lowDigitNonzero L, lowDigitCoeffVec a * lowDigitMarkerAt v X n a := by
  rw [Complex.ofReal_sum]
  simp_rw [lowDigitFourier]
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_comm]
  simp only [Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_pow,
    Complex.ofReal_div, Complex.ofReal_ofNat, lowDigitMarkerAt, Finset.mul_sum]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitBinAt_estimate (v X n L : ℕ) (hnX : n ≤ X^2) :
    ∑ p ∈ lowDigitBinAt v X n, lowDigitFailure n p ≤
      2*((v : ℝ)+1) * (7/8:ℝ)^L +
      (∑ a ∈ lowDigitNonzero L, lowDigitCoeffVec a * lowDigitMarkerAt v X n a).re := by
  have h := congrArg Complex.re (lowDigitBinAt_fourier v X n L)
  simp only [Complex.ofReal_re, Complex.add_re] at h
  refine (Finset.sum_le_sum (s := lowDigitBinAt v X n)
    (fun p hp => lowDigitFailure_le (lowDigitBinAt_prime hp) n L)).trans ?_
  rw [h]
  exact add_le_add_left (mul_le_mul_of_nonneg_right
    (by exact_mod_cast lowDigitBinAt_card v X n hnX) (by positivity)) _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitWeighted_estimateAt {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (N : ι → ℕ) (v X L : ℕ) (hN : ∀ i ∈ s, N i ≤ X^2) :
    ∑ i ∈ s, w i * ∑ p ∈ lowDigitBinAt v X (N i), lowDigitFailure (N i) p ≤
      (∑ i ∈ s, w i) * (2*((v : ℝ)+1) * (7/8:ℝ)^L) +
      (∑ a ∈ lowDigitNonzero L, lowDigitCoeffVec a *
        ∑ i ∈ s, (w i : ℂ) * lowDigitMarkerAt v X (N i) a).re := by
  refine (Finset.sum_le_sum
    (fun i hi => mul_le_mul_of_nonneg_left
      (lowDigitBinAt_estimate v X (N i) L (hN i hi)) (hw i hi))).trans ?_
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib, Finset.sum_mul]
  have hid :
      (∑ i ∈ s, (w i : ℂ) * ∑ a ∈ lowDigitNonzero L,
        lowDigitCoeffVec a * lowDigitMarkerAt v X (N i) a) =
      ∑ a ∈ lowDigitNonzero L, lowDigitCoeffVec a *
        ∑ i ∈ s, (w i : ℂ) * lowDigitMarkerAt v X (N i) a := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [← hid, Complex.re_sum]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, le_refl]


                                                                                  

                                                                                
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma odd_shift_carry {P m s : ℕ} (hs : s % 2 = 1) (hsP : s < P) (hs2 : s ≤ 2 * m)
    (hd : P ∣ 2 * m - s) : P ≤ 2 * (m % P) := by
  obtain ⟨c, hc⟩ := hd
  have hm := Nat.mod_add_div m P
  by_contra hlt
  rcases lt_trichotomy c (2 * (m / P)) with h | h | h
  · have h1 := Nat.mul_le_mul_left P (by omega : c + 1 ≤ 2 * (m / P))
    rw [Nat.mul_add, mul_one, Nat.mul_left_comm] at h1
    omega
  · subst h
    rw [Nat.mul_left_comm] at hc
    omega
  · have h1 := Nat.mul_le_mul_left P (by omega : 2 * (m / P) + 1 ≤ c)
    rw [Nat.mul_add, mul_one, Nat.mul_left_comm] at h1
    omega

                                                                                                       
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem large_prime_descFactorial_le {K N j p : ℕ} (hN : K < N) (hsmall : SmallPrimeCond K N)
    (hrows : ∀ i, 1 ≤ i → i ≤ K → RowGood (2 * K) (N - i)) (hj : j ≤ K) (hp : p.Prime)
    (hpK : 2 * K < p) :
    ((2 * (N - 1)).descFactorial j).factorization p ≤ (centralBinom (N - 1)).factorization p := by
  have hK : K ≤ N - 1 := by omega
  have hj2 : j ≤ 2 * (N - 1) := by omega
  have hb : Nat.log p (2 * (2 * (N - 1))) < Nat.log p (2 * (2 * (N - 1))) + 1 := by omega
  have hnb : 2 * (N - 1) < p ^ (Nat.log p (2 * (2 * (N - 1))) + 1) :=
    lt_of_le_of_lt (by omega) (Nat.lt_pow_of_log_lt hp.one_lt hb)
  rw [factorization_descFactorial_eq_demand hp hj2 hnb]
  by_cases hex : ∃ s ∈ range j, p ∣ 2 * (N - 1) - s
  · obtain ⟨s, hs, hd⟩ := hex
    have hsj := mem_range.mp hs
    rw [demand_eq_factorization_of_le hp (by omega) hj2 hsj hd hnb]
    rcases Nat.mod_two_eq_zero_or_one s with hpar | hpar
    ·                                                        
      obtain ⟨t, ht⟩ : ∃ t, s = 2 * t := ⟨s / 2, by omega⟩
      have htK : t < K := by omega
      have hrow : 2 * (N - 1) - s = 2 * (N - 1 - t) := by omega
      have hrow0 : N - 1 - t ≠ 0 := by omega
      have hp2 : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
      rw [hrow, Nat.factorization_mul (by omega) hrow0, Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hp2, zero_add]
      have h396 : (N - 1).descFactorial K ∣ centralBinom (N - 1) :=
        descFactorial_dvd_centralBinom_of_goodWitness (goodWitness_of_rowGood hN hsmall hrows)
      have hmem : N - 1 - t ∣ (N - 1).descFactorial K := by
        rw [descFactorial_eq_prod_range]
        exact Finset.dvd_prod_of_mem (fun i => N - 1 - i) (mem_range.mpr htK)
      exact (Nat.factorization_le_iff_dvd hrow0 (centralBinom_ne_zero _)).mpr
        (dvd_trans hmem h396) p
    ·                                                         
      have hne : 2 * (N - 1) - s ≠ 0 := by omega
      have hc := card_le_factorization_centralBinom (m := N - 1) hp
        (Ico 1 ((2 * (N - 1) - s).factorization p + 1))
        (by intro t ht; exact (mem_Ico.mp ht).1) (by
          intro t ht
          obtain ⟨ht1, ht2⟩ := mem_Ico.mp ht
          have hdt : p ^ t ∣ 2 * (N - 1) - s :=
            (hp.pow_dvd_iff_le_factorization hne).mpr (by omega)
          have hpt : p ≤ p ^ t := by
            calc p = p ^ 1 := (pow_one p).symm
              _ ≤ p ^ t := Nat.pow_le_pow_right hp.pos ht1
          exact odd_shift_carry hpar (by omega) (by omega) hdt)
      rw [Nat.card_Ico] at hc
      omega
  · have hz : demand p (2 * (N - 1)) j (Nat.log p (2 * (2 * (N - 1))) + 1) = 0 := by
      rw [← factorization_descFactorial_eq_demand hp hj2 hnb, descFactorial_eq_prod_range,
        factorization_prod_apply (fun s hs =>
          (Nat.sub_pos_of_lt (lt_of_lt_of_le (mem_range.mp hs) hj2)).ne')]
      apply sum_eq_zero
      intro s hs
      exact factorization_eq_zero_of_not_dvd (fun hd => hex ⟨s, hs, hd⟩)
    rw [hz]
    exact Nat.zero_le _

                                                                                                              
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem small_prime_descFactorial_le {K N j q : ℕ} (hN : K < N) (hsmall : SmallPrimeCond K N)
    (hj : j + 1 ≤ K) (hq : q.Prime) (hqK : q ≤ 2 * K) :
    ((2 * (N - 1)).descFactorial j).factorization q ≤
      (centralBinom (N - 1)).factorization q + (j !).factorization q := by
  have hA : q ^ (K + (K !).factorization q) ∣ N := hsmall q hq hqK
  have hKA : K < q ^ (K + (K !).factorization q) :=
    Nat.lt_two_pow_self.trans_le
      ((Nat.pow_le_pow_left hq.two_le K).trans (Nat.pow_le_pow_right hq.pos (by omega)))
  have hA2 : q ^ (K + (K !).factorization q) ∣ 2 * (N - 1) + 1 + 1 := by
    rw [show 2 * (N - 1) + 1 + 1 = N * 2 by omega]
    exact dvd_mul_of_dvd_left hA 2
  have hterm : ∀ s ∈ range j, (2 * (N - 1) - s).factorization q = (s + 1 + 1).factorization q := by
    intro s hs
    have hsj := mem_range.mp hs
    have h := factorization_row_eq_succ (n := 2 * (N - 1) + 1) (j := s + 1) hq (by omega) hA2
      (by omega)
    rwa [show 2 * (N - 1) + 1 - (s + 1) = 2 * (N - 1) - s by omega] at h
  have hsupply : K + (K !).factorization q ≤ (centralBinom (N - 1)).factorization q := by
    apply (hq.pow_dvd_iff_le_factorization (centralBinom_ne_zero _)).mp
    have hA1 : q ^ (K + (K !).factorization q) ∣ N - 1 + 1 := by
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ N)]
    exact dvd_trans hA1 (Nat.succ_dvd_centralBinom (N - 1))
  have hfact : (j !).factorization q = ∑ s ∈ range j, (s + 1).factorization q := by
    rw [factorial_eq_prod_range_add_one, factorization_prod_apply (fun s _ => Nat.succ_ne_zero s)]
  have hshift : ∑ s ∈ range j, (s + 1 + 1).factorization q + (0 + 1).factorization q =
      ∑ s ∈ range j, (s + 1).factorization q + (j + 1).factorization q := by
    rw [← Finset.sum_range_succ' (fun s => (s + 1).factorization q) j,
      Finset.sum_range_succ (fun s => (s + 1).factorization q) j]
  have hlast : (j + 1).factorization q < j + 1 := Nat.factorization_lt q (by omega)
  rw [descFactorial_eq_prod_range, factorization_prod_apply (fun s hs =>
      (Nat.sub_pos_of_lt (by have := mem_range.mp hs; omega)).ne'),
    Finset.sum_congr rfl hterm, hfact]
  omega

                                                                                                      
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem descFactorial_dvd_centralBinom_mul_factorial {K N j : ℕ} (hN : K < N)
    (hsmall : SmallPrimeCond K N) (hrows : ∀ i, 1 ≤ i → i ≤ K → RowGood (2 * K) (N - i))
    (hj : j + 1 ≤ K) : (2 * (N - 1)).descFactorial j ∣ centralBinom (N - 1) * j ! := by
  have hne : (2 * (N - 1)).descFactorial j ≠ 0 := by
    rw [Ne, Nat.descFactorial_eq_zero_iff_lt]
    omega
  apply (Nat.factorization_prime_le_iff_dvd hne
    (mul_ne_zero (centralBinom_ne_zero _) (factorial_ne_zero _))).mp
  intro p hp
  rw [Nat.factorization_mul (centralBinom_ne_zero _) (factorial_ne_zero _), Finsupp.add_apply]
  by_cases hps : p ≤ 2 * K
  · exact small_prime_descFactorial_le hN hsmall hj hp hps
  · exact (large_prime_descFactorial_le hN hsmall hrows (by omega) hp (by omega)).trans
      (Nat.le_add_right _ _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma factorial_mul_prod_range_succ_add (a k : ℕ) :
    a ! * ∏ i ∈ range k, (a + 1 + i) = (a + k)! := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ, ← mul_assoc, ih, show a + (k + 1) = (a + k) + 1 by omega, factorial_succ]
    ring
end

                   
section
open Filter Topology Finset

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.word (w : E396Window) {D : w.A → Prop} (x : w.A)
    (hx : x ∈ Submonoid.closure {a | D a}) :
    ∃ (κ : Type) (_ : Fintype κ) (z : κ → w.A), (∀ j, D (z j)) ∧ x = ∏ j, z j := by
  induction hx using Submonoid.closure_induction with
  | one => exact ⟨Empty,inferInstance,fun _ => 1,fun j => Empty.elim j, by simp⟩
  | mem x hx => exact ⟨Unit,inferInstance,fun _ => x,fun _ => hx, by simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨κ,fκ,z,hz,rfl⟩ := hx
    obtain ⟨τ,fτ,u,hu,rfl⟩ := hy
    refine ⟨κ ⊕ τ,inferInstance,Sum.elim z u, ?_, ?_⟩
    · rintro (j|j)
      · exact hz j
      · exact hu j
    · simp [Fintype.prod_sum_type]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.expand (w : E396Window) (d : ℕ) (R : (ℕ → ℕ) → Prop)
    (P : w.A → Prop)
    (hword : ∀ (κ : Type) [Fintype κ] (z : κ → w.A),
      (∀ j, w.Dual d R (z j)) → P (∏ j, z j))
    (hzero : P 0) (hadd : ∀ x y, P x → P y → P (x+y))
    (hsmul : ∀ (c : ℝ) x, P x → P (c • x)) (x : w.A) (hx : x ∈ w.duals d R) : P x := by
  change x ∈ (Algebra.adjoin ℝ {a | w.Dual d R a}).toSubmodule at hx
  rw [Algebra.adjoin_eq_span] at hx
  induction hx using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨κ,fκ,z,hz,rfl⟩ := w.word (D := w.Dual d R) a ha
    exact hword _ _ hz
  | zero => exact hzero
  | add x y _ _ hx hy => exact hadd x y hx hy
  | smul c x _ hx => exact hsmul c x hx


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.E_cs (w : E396Window) (x y : w.A) :
    w.E (x*y)^2 ≤ w.E (x^2) * w.E (y^2) := erdos389_entropy_cauchy _ w.E_sq x y

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.orth (w : E396Window) (d : ℕ) (R : (ℕ → ℕ) → Prop) (g : w.A)
    (hword : ∀ (κ : Type) [Fintype κ] (z : κ → w.A),
      (∀ j, w.Dual d R (z j)) → w.E (g * ∏ j, z j) = 0)
    (x : w.A) (hx : x ∈ w.tests d R) : w.E (g*x) = 0 := by
  have hn := w.E_sq g
  by_contra h
  have hp := sq_pos_of_ne_zero h
  obtain ⟨z,hz,hz'⟩ := hx.2 (w.E (g*x)^2/(w.E (g^2)+1)) (by positivity)
  have he : w.E (g*z) = 0 := by
    refine w.expand d R (fun a => w.E (g*a) = 0) hword ?_ ?_ ?_ z hz
    · simp
    · intro a b ha hb; rw [mul_add,map_add,ha,hb,add_zero]
    · intro c a ha; rw [mul_smul_comm,map_smul,ha,smul_zero]
  have hc := w.E_cs g (x-z)
  rw [mul_sub,map_sub,he,sub_zero] at hc
  nlinarith only [hc,w.E_sq (x-z),(lt_div_iff₀ (by positivity : 0 < w.E (g^2)+1)).mp hz']

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.project_tests (w : E396Window) (d : ℕ) (R : (ℕ → ℕ) → Prop)
    (Y : w.A) (hY : 0 ≤ Y ∧ Y ≤ 1) :
    ∃ B, w.isEstimator (w.tests d R) B ∧ ∀ z ∈ w.tests d R, w.E ((Y-B)*z) = 0 :=
  w.test_project _ (w.duals_bdd d R) Y 1 hY.1 hY.2 (by simp)
end
