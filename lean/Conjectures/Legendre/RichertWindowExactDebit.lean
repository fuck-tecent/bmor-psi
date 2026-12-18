import Mathlib

private theorem least_factor_pair {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≤ q) : (p*q).minFac = p := by
  have h1 : p*q ≠ 1 := by nlinarith [hp.two_le, hq.two_le]
  have hr := Nat.minFac_prime h1
  have hle : (p*q).minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p q)
  rcases hr.dvd_mul.mp (Nat.minFac_dvd (p*q)) with hd | hd
  · exact (Nat.dvd_prime hp).mp hd |>.resolve_left hr.ne_one
  · have he : (p*q).minFac = q := (Nat.dvd_prime hq).mp hd |>.resolve_left hr.ne_one
    omega

private theorem richert_count_eq {n p : ℕ} (_hn : 3 ≤ n) (hp : p.Prime)
    (hpn : p ≤ n) (hp4 : n ≤ p^4) :
    (((Finset.Ioc (n^2) (n^2+2*n)).filter (fun m => n ≤ m.minFac^4)).filter
      (fun m => m.minFac = p ∧ (m/p).Prime)).card =
    (((Finset.Ioc (n^2/p) ((n^2+2*n)/p)).filter Nat.Prime)).card := by
  classical
  refine Finset.card_bij (fun m _ => m/p) ?_ ?_ ?_
  · intro m hm
    obtain ⟨hm, he, hprime⟩ := Finset.mem_filter.mp hm
    obtain ⟨hm, _⟩ := Finset.mem_filter.mp hm
    obtain ⟨ha,hb⟩ := Finset.mem_Ioc.mp hm
    have hd : p ∣ m := he ▸ Nat.minFac_dvd m
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, hprime⟩
    · rw [Nat.div_lt_iff_lt_mul hp.pos, Nat.div_mul_cancel hd]
      exact ha
    · rw [Nat.le_div_iff_mul_le hp.pos, Nat.div_mul_cancel hd]
      exact hb
  · intro m hm k hk heq
    have hd : p ∣ m := (Finset.mem_filter.mp hm).2.1 ▸ Nat.minFac_dvd m
    have hd' : p ∣ k := (Finset.mem_filter.mp hk).2.1 ▸ Nat.minFac_dvd k
    exact (Nat.div_mul_cancel hd).symm.trans
      ((congrArg (fun t : ℕ => t*p) heq).trans (Nat.div_mul_cancel hd'))
  · intro q hq
    obtain ⟨hq,hprime⟩ := Finset.mem_filter.mp hq
    obtain ⟨ha,hb⟩ := Finset.mem_Ioc.mp hq
    have hqa : n^2 < q*p := (Nat.div_lt_iff_lt_mul hp.pos).mp ha
    have hqb : q*p ≤ n^2+2*n := (Nat.le_div_iff_mul_le hp.pos).mp hb
    have hqn : n < q := by
      have hnn : n ≤ n^2/p := (Nat.le_div_iff_mul_le hp.pos).mpr (by nlinarith)
      omega
    have he : (q*p).minFac = p := by
      rw [Nat.mul_comm]
      exact least_factor_pair hp hprime (by omega)
    refine ⟨q*p, Finset.mem_filter.mpr ⟨?_, he, ?_⟩, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hqa,hqb⟩, by rw [he]; exact hp4⟩
    · simpa only [Nat.mul_div_cancel _ hp.pos] using hprime
    · exact Nat.mul_div_cancel _ hp.pos

private theorem richert_cancel {m : ℕ} {y : ℝ} (hm : 0 < m) (hy : 1 < y) :
    (1 - ∑ q ∈ m.primeFactors,
      (m.factorization q:ℝ) * max 0 (1 - Real.log q / Real.log y)) +
    ((m.primeFactorsList.length:ℝ)-3 + Real.log (y^2/(m:ℝ))/Real.log y +
      ∑ q ∈ m.primeFactors,
      (m.factorization q:ℝ) * max 0 (Real.log q / Real.log y - 1)) = 0 := by
  classical
  have hl : Real.log y ≠ 0 := (Real.log_pos hy).ne'
  have hy0 : y ≠ 0 := (lt_trans zero_lt_one hy).ne'
  have hm0 : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hk : (m.primeFactorsList.length:ℝ) = ∑ q ∈ m.primeFactors,
      (m.factorization q:ℝ) := by
    rw [← ArithmeticFunction.cardFactors_apply,
      ArithmeticFunction.cardFactors_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
    push_cast
    rfl
  have hlog : Real.log m = ∑ q ∈ m.primeFactors,
      (m.factorization q:ℝ) * Real.log q := by
    rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  have hdiv : Real.log (y^2/(m:ℝ)) = 2*Real.log y-Real.log m := by
    rw [Real.log_div (pow_ne_zero _ hy0) hm0, Real.log_pow]
    norm_num
  have hmax (x : ℝ) : max 0 (1-x) = 1-x+max 0 (x-1) := by
    rcases le_total x 1 with hx | hx
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
      ring
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
      ring
  have hs : (∑ q ∈ m.primeFactors,
      (m.factorization q:ℝ) * max 0 (1 - Real.log q / Real.log y)) =
      (m.primeFactorsList.length:ℝ)-Real.log m / Real.log y+
      ∑ q ∈ m.primeFactors,
        (m.factorization q:ℝ) * max 0 (Real.log q / Real.log y-1) := by
    simp_rw [hmax, mul_add, mul_sub, mul_one, ← mul_div_assoc]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← hk, ← Finset.sum_div, ← hlog]
  rw [hs, hdiv]
  field_simp [hl]
  ring

private theorem richert_omega {m : ℕ} (hm : 1 < m) (h : ¬ m.Prime)
    (hr : ¬ (m / m.minFac).Prime) : 3 ≤ m.primeFactorsList.length := by
  have hp := Nat.minFac_prime hm.ne'
  have ht := hp.one_lt.trans_le (Nat.minFac_le_div (zero_lt_one.trans hm) h)
  have hc := ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr ht
  have hn := mt ArithmeticFunction.cardFactors_eq_one_iff_prime.mp hr
  rw [← ArithmeticFunction.cardFactors_apply]
  calc
    3 ≤ ArithmeticFunction.cardFactors (m / m.minFac) + ArithmeticFunction.cardFactors m.minFac := by
      rw [ArithmeticFunction.cardFactors_apply_prime hp]
      omega
    _ = ArithmeticFunction.cardFactors (m / m.minFac * m.minFac) :=
      (ArithmeticFunction.cardFactors_mul (zero_lt_one.trans ht).ne' hp.ne_zero).symm
    _ = ArithmeticFunction.cardFactors m := by rw [Nat.div_mul_cancel (Nat.minFac_dvd m)]

private theorem richert_pair_value {n m : ℕ} (hn : 3 ≤ n)
    (hm : m ∈ Finset.Ioc (n^2) (n^2+2*n)) (hcomp : ¬ m.Prime)
    (hrem : (m/m.minFac).Prime) :
    m.minFac.Prime ∧ m.minFac ≤ n ∧ m.primeFactorsList.length = 2 ∧
    (1 - ∑ q ∈ m.primeFactors,
      (m.factorization q:ℝ) * max 0
        (1 - Real.log q / Real.log (Real.sqrt ((n^2+2*n:ℕ):ℝ)))) =
      Real.log m.minFac / Real.log (Real.sqrt ((n^2+2*n:ℕ):ℝ)) := by
  classical
  obtain ⟨ha,hb⟩ := Finset.mem_Ioc.mp hm
  have hm1 : 1 < m := by nlinarith
  have hm0 := zero_lt_one.trans hm1
  let p := m.minFac
  let q := m/p
  let y := Real.sqrt ((n^2+2*n:ℕ):ℝ)
  have hp : p.Prime := Nat.minFac_prime hm1.ne'
  have hq : q.Prime := hrem
  have hmprod : m = p*q := by
    dsimp [p,q]
    rw [mul_comm, Nat.div_mul_cancel (Nat.minFac_dvd m)]
  have hpn : p ≤ n := by
    have hsq := (Nat.minFac_sq_le_self hm0 hcomp).trans hb
    by_contra hgt
    have hs : (n+1)^2 ≤ p^2 := Nat.pow_le_pow_left (by omega) 2
    dsimp [p] at hs
    nlinarith
  have hqn : n < q := by
    by_contra hnot
    have hqn' : q ≤ n := by omega
    have hmul := Nat.mul_le_mul hpn hqn'
    nlinarith [hmprod]
  have hpq : p ≠ q := by omega
  have hy0 : 0 ≤ y := Real.sqrt_nonneg _
  have hy2 : y^2 = (n:ℝ)^2+2*(n:ℝ) := by
    dsimp [y]
    rw [Real.sq_sqrt (Nat.cast_nonneg _)]
    norm_cast
  have hny : (n:ℝ) < y := by
    have hn3 : (3:ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have hyn : y < (n:ℝ)+1 := by nlinarith
  have hy : 1 < y := by
    have hn3 : (3:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hl := Real.log_pos hy
  have hpy : (p:ℝ) < y := lt_of_le_of_lt (by exact_mod_cast hpn) hny
  have hyq : y < (q:ℝ) := by
    have : (n:ℝ)+1 ≤ q := by exact_mod_cast hqn
    linarith
  have hpval : m.factorization p = 1 := by
    rw [hmprod, Nat.factorization_mul hp.ne_zero hq.ne_zero,
      Finsupp.add_apply, hp.factorization, hq.factorization]
    simp [hpq, hpq.symm]
  have hqval : m.factorization q = 1 := by
    rw [hmprod, Nat.factorization_mul hp.ne_zero hq.ne_zero,
      Finsupp.add_apply, hp.factorization, hq.factorization]
    simp [hpq, hpq.symm]
  have hfac : m.primeFactors = {p,q} := by
    rw [hmprod, Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors, hq.primeFactors]
    simp
  have hk : m.primeFactorsList.length = 2 := by
    rw [← ArithmeticFunction.cardFactors_apply, hmprod,
      ArithmeticFunction.cardFactors_mul hp.ne_zero hq.ne_zero,
      ArithmeticFunction.cardFactors_apply_prime hp, ArithmeticFunction.cardFactors_apply_prime hq]
  have hLp : Real.log p / Real.log y ≤ 1 :=
    (div_le_one hl).mpr (Real.log_le_log (by exact_mod_cast hp.pos) hpy.le)
  have hLq : 1 ≤ Real.log q / Real.log y :=
    (one_le_div hl).mpr (Real.log_le_log (lt_trans zero_lt_one hy) hyq.le)
  refine ⟨hp,hpn,hk,?_⟩
  change 1 - ∑ r ∈ m.primeFactors,
    (m.factorization r:ℝ)*max 0 (1-Real.log r/Real.log y) = Real.log p/Real.log y
  rw [hfac, Finset.sum_insert (by simp [hpq]), Finset.sum_singleton, hpval, hqval]
  rw [max_eq_right (by linarith : 0 ≤ 1-Real.log p/Real.log y),
    max_eq_left (by linarith : 1-Real.log q/Real.log y ≤ 0)]
  push_cast
  ring

theorem Conjectures.Legendre.RichertWindowExactDebit : (by
  classical
  exact
    ∀ n : ℕ, 3 ≤ n →
      let U := Finset.Ioc (n^2) (n^2+2*n)
      let R := U.filter fun m => n ≤ m.minFac^4
      let y := Real.sqrt ((n^2+2*n:ℕ):ℝ)
      let k := fun m : ℕ => m.primeFactorsList.length
      let w := fun m : ℕ => 1 - ∑ q ∈ m.primeFactors,
        (m.factorization q:ℝ) * max 0 (1 - Real.log q / Real.log y)
      let loss := fun m : ℕ => (k m:ℝ)-3 +
        Real.log (y^2/(m:ℝ)) / Real.log y +
        ∑ q ∈ m.primeFactors, (m.factorization q:ℝ) *
          max 0 (Real.log q / Real.log y - 1)
      (∑ m ∈ R, w m) + (∑ m ∈ R.filter (fun m => 3 ≤ k m), loss m) =
        ((U.filter Nat.Prime).card:ℝ) +
        ∑ p ∈ (Finset.Icc 2 n).filter (fun p => p.Prime ∧ n ≤ p^4),
          Real.log p / Real.log y *
            (((Finset.Ioc (n^2/p) ((n^2+2*n)/p)).filter Nat.Prime).card:ℝ)) := by
  classical
  intro n hn U R y k w loss
  let Q := (Finset.Icc 2 n).filter (fun p => p.Prime ∧ n ≤ p^4)
  let L := fun p : ℕ => Real.log p / Real.log y
  let T := fun m p : ℕ => if m.minFac = p ∧ (m/p).Prime then L p else 0
  have hR : R ⊆ U := Finset.filter_subset _ _
  have hy0 : 0 ≤ y := Real.sqrt_nonneg _
  have hy2 : y^2 = (n:ℝ)^2+2*(n:ℝ) := by
    dsimp [y]
    rw [Real.sq_sqrt (Nat.cast_nonneg _)]
    norm_cast
  have hn3 : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hny : (n:ℝ) < y := by nlinarith
  have hyn : y < (n:ℝ)+1 := by nlinarith
  have hy : 1 < y := by linarith
  have hl := Real.log_pos hy
  have hpoint (m : ℕ) (hm : m ∈ R) :
      w m + (if 3 ≤ k m then loss m else 0) =
        (if m.Prime then (1:ℝ) else 0) + ∑ p ∈ Q, T m p := by
    have hmU := hR hm
    obtain ⟨ha,hb⟩ := Finset.mem_Ioc.mp hmU
    have hm1 : 1 < m := by nlinarith
    have hm0 := zero_lt_one.trans hm1
    by_cases hp : m.Prime
    · have hmy : y < (m:ℝ) := by
        have : n+1 ≤ m := by nlinarith
        have : (n:ℝ)+1 ≤ m := by exact_mod_cast this
        linarith
      have hLm : 1 ≤ Real.log m / Real.log y :=
        (one_le_div hl).mpr (Real.log_le_log (lt_trans zero_lt_one hy) hmy.le)
      have hw : w m = 1 := by
        dsimp [w]
        rw [hp.primeFactors, Finset.sum_singleton, hp.factorization_self,
          max_eq_left (by linarith : 1-Real.log m/Real.log y ≤ 0)]
        simp
      have hk : k m = 1 := by
        dsimp [k]
        rw [← ArithmeticFunction.cardFactors_apply, ArithmeticFunction.cardFactors_apply_prime hp]
      have ht : ∑ p ∈ Q, T m p = 0 := by
        apply Finset.sum_eq_zero
        intro p hpQ
        dsimp [T]
        split_ifs with h
        · have he : p = m := h.1.symm.trans hp.minFac_eq
          subst p
          have hbad : Nat.Prime 1 := by simpa only [Nat.div_self hm0] using h.2
          exact False.elim (Nat.not_prime_one hbad)
        · rfl
      simp [hw,hk,hp,ht]
    by_cases hr : (m/m.minFac).Prime
    · obtain ⟨hmin,hpn,hk,hw⟩ := richert_pair_value hn hmU hp hr
      have hpQ : m.minFac ∈ Q := Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hmin.two_le,hpn⟩,hmin,(Finset.mem_filter.mp hm).2⟩
      have ht : ∑ p ∈ Q, T m p = L m.minFac := by
        rw [Finset.sum_eq_single m.minFac]
        · simp [T,hr]
        · intro p hpQ' hne
          simp [T, Ne.symm hne]
        · exact fun hnot => False.elim (hnot hpQ)
      change w m + (if 3 ≤ k m then loss m else 0) = _
      have hk' : k m = 2 := hk
      have hw' : w m = L m.minFac := hw
      simp [hk',hw',hp,ht]
    · have hk : 3 ≤ k m := richert_omega hm1 hp hr
      have hz : w m + loss m = 0 := richert_cancel hm0 hy
      have ht : ∑ p ∈ Q, T m p = 0 := by
        apply Finset.sum_eq_zero
        intro p hpQ
        dsimp [T]
        split_ifs with h
        · have hbad : (m/m.minFac).Prime := h.1.symm ▸ h.2
          exact False.elim (hr hbad)
        · rfl
      simp only [if_pos hk, if_neg hp, ht, add_zero]
      exact hz
  have hPrimes : R.filter Nat.Prime = U.filter Nat.Prime := by
    ext m
    simp only [Finset.mem_filter]
    constructor
    · exact fun h => ⟨hR h.1,h.2⟩
    · intro h
      refine ⟨Finset.mem_filter.mpr ⟨h.1,?_⟩,h.2⟩
      rw [h.2.minFac_eq]
      obtain ⟨ha,hb⟩ := Finset.mem_Ioc.mp h.1
      have hnm : n ≤ m := by nlinarith
      exact hnm.trans (Nat.le_pow (by omega))
  have hCount (p : ℕ) (hpQ : p ∈ Q) :
      (R.filter (fun m => m.minFac = p ∧ (m/p).Prime)).card =
        (((Finset.Ioc (n^2/p) ((n^2+2*n)/p)).filter Nat.Prime)).card := by
    obtain ⟨hpI,hp,hp4⟩ := Finset.mem_filter.mp hpQ
    exact richert_count_eq hn hp (Finset.mem_Icc.mp hpI).2 hp4
  calc
    (∑ m ∈ R, w m) + (∑ m ∈ R.filter (fun m => 3 ≤ k m), loss m) =
        ∑ m ∈ R, (w m + if 3 ≤ k m then loss m else 0) := by
      rw [Finset.sum_filter (s := R) (fun m => 3 ≤ k m) loss]
      exact (Finset.sum_add_distrib).symm
    _ = ∑ m ∈ R, ((if m.Prime then (1:ℝ) else 0) + ∑ p ∈ Q, T m p) :=
      Finset.sum_congr rfl hpoint
    _ = ((U.filter Nat.Prime).card:ℝ) +
        ∑ p ∈ Q, L p * (((Finset.Ioc (n^2/p) ((n^2+2*n)/p)).filter Nat.Prime).card:ℝ) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter,
        Finset.sum_const, nsmul_eq_mul, mul_one, hPrimes, Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro p hpQ
      dsimp [T]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hCount p hpQ, mul_comm]

