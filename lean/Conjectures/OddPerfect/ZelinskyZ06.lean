import Mathlib
open Finset
private def sig (n : ℕ) := ∑ d ∈ n.divisors, d
private def prim (n : ℕ) : Prop := 2*n ≤ sig n ∧ ∀ d ∈ n.properDivisors, sig d < 2*d
private def rad (n : ℕ) := ∏ p ∈ n.primeFactors, p
private def powP (n p : ℕ) := p^(n.factorization p+1)
private def loss (n p : ℕ) : ℚ := 1 / (powP n p:ℚ)
private def alt (n p q : ℕ) : ℚ := if q = p then (p:ℚ) / powP n p else loss n q
private def mass (n : ℕ) (x : ℕ → ℚ) := (rad n:ℚ) * ∏ p ∈ n.primeFactors, (1 - x p)
private def cutB (n : ℕ) : ℚ := 2 * (rad n).totient


private lemma radpos (n : ℕ) : 0 < rad n := by
  exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos

private lemma pow_lt (n p : ℕ) (hp : p ∈ n.primeFactors) : p < powP n p := by
  obtain ⟨h,hd,hn⟩ := Nat.mem_primeFactors.mp hp
  have he := h.factorization_pos_of_dvd hn hd
  exact (pow_one p).symm.trans_lt (pow_lt_pow_right₀ h.one_lt (by omega : 1 < n.factorization p+1))

private lemma loss_bd (n p : ℕ) (hp : p ∈ n.primeFactors) : 0 ≤ loss n p ∧ loss n p ≤ 1 := by
  have h : (1:ℚ) ≤ powP n p := by exact_mod_cast (show 1 ≤ powP n p from (Nat.zero_le p).trans_lt (pow_lt n p hp))
  unfold loss
  exact ⟨by positivity, (div_le_one (by linarith : 0 < (powP n p:ℚ))).mpr h⟩

private lemma alt_bd (n p : ℕ) (hp : p ∈ n.primeFactors) :
    ∀ q ∈ n.primeFactors, 0 ≤ alt n p q ∧ alt n p q ≤ 1 := by
  intro q hq
  by_cases he : q = p
  · subst q
    have h : (p:ℚ) < powP n p := by exact_mod_cast pow_lt n p hp
    rw [alt,ite_eq_left rfl]
    exact ⟨by positivity, (div_le_one (by linarith : 0 < (powP n p:ℚ))).mpr h.le⟩
  · rw [alt,ite_eq_right he]
    exact loss_bd n q hq



private lemma massFactorZ (d p : ℕ) (hp : 0 < p) :
    (p:ℚ) * (1 - loss d p) * (p:ℚ)^d.factorization p =
      ((p-1:ℕ):ℚ) * ∑ i ∈ Finset.range (d.factorization p + 1), (p:ℚ)^i := by
  have hpq : (p:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  rw [Nat.cast_sub (show 1 ≤ p from hp), Nat.cast_one, mul_geom_sum, loss, powP,
    Nat.cast_pow, mul_right_comm (p:ℚ), ← pow_succ', mul_sub, mul_one,
    mul_one_div_cancel (pow_ne_zero _ hpq)]

private lemma massPhiZ (n : ℕ) :
    (rad n).totient = ∏ p ∈ n.primeFactors, (p-1) := by
  have hpos : 0 < ∏ p ∈ n.primeFactors, p :=
    Finset.prod_pos fun _ hp => Nat.pos_of_mem_primeFactors hp
  unfold rad
  rw [Nat.totient_eq_div_primeFactors_mul, Nat.primeFactors_prod_primeFactors,
    Nat.div_self hpos, one_mul]

private lemma mass_identity (n d : ℕ) (hn : 0 < n) (hd : d ∣ n) :
    mass n (loss d) * (d:ℚ) = ((rad n).totient:ℚ) * sig d := by
  have hd0 : d ≠ 0 := (Nat.pos_of_dvd_of_pos hd hn).ne'
  have hsub : d.primeFactors ⊆ n.primeFactors := Nat.primeFactors_mono hd hn.ne'
  have hzero (p : ℕ) (hp : p ∉ d.primeFactors) : d.factorization p = 0 := by
    exact Finsupp.notMem_support_iff.mp (show p ∉ d.factorization.support from hp)
  have hpow : d = ∏ p ∈ n.primeFactors, p ^ d.factorization p := by
    refine (Nat.prod_primeFactors_pow_factorization hd0).trans (Finset.prod_subset hsub ?_)
    intro p _ hp
    rw [hzero p hp, pow_zero]
  have hsig : sig d = ∏ p ∈ n.primeFactors,
      ∑ i ∈ Finset.range (d.factorization p + 1), p^i := by
    unfold sig
    rw [← ArithmeticFunction.sigma_one_apply,
      ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hd0]
    simp only [mul_one]
    refine Finset.prod_subset hsub ?_
    intro p _ hp
    simp [hzero p hp]
  have hdc := congrArg (fun m : ℕ => (m:ℚ)) hpow
  change (d:ℚ) = ((∏ p ∈ n.primeFactors, p ^ d.factorization p : ℕ):ℚ) at hdc
  rw [mass, hdc, massPhiZ, hsig]
  simp only [rad, Nat.cast_prod, Nat.cast_pow, Nat.cast_sum, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun p hp => massFactorZ d p (Nat.pos_of_mem_primeFactors hp)


private lemma prim_mass_lt (n d : ℕ) (hn : 0 < n) (hd : d ∣ n) :
    mass n (loss d) < cutB n ↔ sig d < 2*d := by
  have hdq : 0 < (d:ℚ) := by exact_mod_cast Nat.pos_of_dvd_of_pos hd hn
  have ht : 0 < ((rad n).totient:ℚ) := by
    exact_mod_cast Nat.totient_pos.mpr (radpos n)
  rw [← mul_lt_mul_iff_left₀ hdq, mass_identity n d hn hd, cutB,
    show 2 * ((rad n).totient:ℚ) * (d:ℚ) = ((rad n).totient:ℚ) * (2 * (d:ℚ)) by ring,
    mul_lt_mul_iff_right₀ ht]
  norm_cast

private lemma prim_loss_div (n p : ℕ) (hp : p ∈ n.primeFactors) :
    loss (n / p) = alt n p := by
  obtain ⟨pp, hd, hn⟩ := Nat.mem_primeFactors.mp hp
  funext q
  by_cases hqp : q = p
  · subst q
    have he : (n / p).factorization p + 1 = n.factorization p := by
      rw [Nat.factorization_div hd, Finsupp.tsub_apply, pp.factorization_self]
      exact Nat.sub_add_cancel (pp.factorization_pos_of_dvd hn hd)
    have hpq : (p:ℚ) ≠ 0 := by exact_mod_cast pp.ne_zero
    simp only [loss, alt, powP, ite_true, he]
    rw [pow_succ p (n.factorization p), Nat.cast_mul, div_mul_eq_div_div_swap, div_self hpq]
  · have he : (n / p).factorization q = n.factorization q := by
      rw [Nat.factorization_div hd, Finsupp.tsub_apply, pp.factorization,
        Finsupp.single_eq_of_ne hqp, Nat.sub_zero]
    simp only [alt, ite_eq_right hqp, loss, powP, he]

private lemma prim_mass_mono (n d e : ℕ) (he : 0 < e) (hd : d ∣ e) :
    mass n (loss d) ≤ mass n (loss e) := by
  have hf := (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos hd he).ne' he.ne').mpr hd
  have hpow (q : ℕ) (hq : q ∈ n.primeFactors) : 1 ≤ (powP d q:ℚ) := by
    have h : 0 < powP d q := pow_pos (Nat.prime_of_mem_primeFactors hq).pos _
    exact_mod_cast (show 1 ≤ powP d q from h)
  unfold mass
  refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ ?_ ?_) (by positivity)
  · intro q hq
    exact sub_nonneg.mpr (div_le_self zero_le_one (hpow q hq))
  · intro q hq
    apply sub_le_sub_left
    unfold loss
    apply one_div_le_one_div_of_le (zero_lt_one.trans_le (hpow q hq))
    have h : powP d q ≤ powP e q :=
      Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hq).pos (Nat.add_le_add_right (hf q) 1)
    exact_mod_cast h

private lemma prim_iff (n : ℕ) (hn : 2 ≤ n) :
    prim n ↔ cutB n ≤ mass n (loss n) ∧ ∀ p ∈ n.primeFactors, mass n (alt n p) < cutB n := by
  have hn0 : 0 < n := by omega
  have hhead : 2*n ≤ sig n ↔ cutB n ≤ mass n (loss n) := by
    rw [← not_lt, ← not_lt, prim_mass_lt n n hn0 (dvd_refl n)]
  unfold prim
  rw [hhead]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · intro h p hp
    have hd := Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp)
    rw [← prim_loss_div n p hp, prim_mass_lt n (n/p) hn0 hd]
    exact h (n/p) (Nat.mem_properDivisors.mpr
      ⟨hd, Nat.div_lt_self hn0 (Nat.prime_of_mem_primeFactors hp).one_lt⟩)
  · intro h d hd
    obtain ⟨hdn, hlt⟩ := Nat.mem_properDivisors.mp hd
    obtain ⟨p, pp, hpn, hdq⟩ := Nat.exists_prime_and_dvd_and_dvd_div hdn hlt.ne
    have hp := Nat.mem_primeFactors.mpr ⟨pp, hpn, hn0.ne'⟩
    have he := Nat.div_pos (Nat.le_of_dvd hn0 hpn) pp.pos
    have hlt' := h p hp
    rw [← prim_loss_div n p hp] at hlt'
    exact (prim_mass_lt n d hn0 hdn).mp ((prim_mass_mono n d (n/p) he hdq).trans_lt hlt')


private lemma mass_unit_aux (I : Finset ℕ) (x : ℕ → ℚ)
    (hx : ∀ p ∈ I, 0 ≤ x p ∧ x p ≤ 1) :
    (∑ p ∈ I, x p) - (∑ p ∈ I, x p)^2 / 2 ≤ 1 - ∏ p ∈ I, (1 - x p) ∧
    1 - (∏ p ∈ I, (1 - x p)) ≤ ∑ p ∈ I, x p := by
  induction I using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    have hS : ∀ i ∈ S, 0 ≤ x i ∧ x i ≤ 1 :=
      fun i hi => hx i (Finset.mem_insert_of_mem hi)
    have h0 := (hx a (Finset.mem_insert_self _ _)).1
    obtain ⟨hl, hu⟩ := ih hS
    have hP : (∏ i ∈ S, (1 - x i)) ≤ 1 :=
      Finset.prod_le_one₀ (fun i hi => sub_nonneg.mpr (hS i hi).2)
        (fun i hi => sub_le_self 1 (hS i hi).1)
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    constructor
    · nlinarith only [hl, mul_le_mul_of_nonneg_left hu h0, sq_nonneg (x a)]
    · nlinarith only [hu, mul_le_mul_of_nonneg_left hP h0]



private def qNat (n p : ℕ) := p^(n.factorization p)
private def H6 (n : ℕ) (A : Finset ℕ) : ℚ := (rad n:ℚ) * ∏ p ∈ A, (1 - loss n p)
private def D6 (n : ℕ) (A : Finset ℕ) := H6 n A - cutB n
private def m6 (n : ℕ) (A : Finset ℕ) : ℚ := ∏ p ∈ A, (qNat n p:ℚ)
private def U6 (n : ℕ) (A : Finset ℕ) : Prop :=
    (∏ p ∈ A, ((p:ℚ)-1)) ≤ D6 n A * m6 n A ∧
      ∃ p ∈ n.primeFactors \ A, D6 n A * (qNat n p:ℚ) < ((n.primeFactors \ A).card:ℚ) * H6 n A


private lemma qpos6 (n p : ℕ) (hp : p ∈ n.primeFactors) : 0 < (qNat n p:ℚ) := by
  exact_mod_cast (pow_pos (Nat.pos_of_mem_primeFactors hp) (n.factorization p))

private lemma partial6 (n : ℕ) (hn : 2 ≤ n) (hpr : prim n) (A : Finset ℕ)
    (ha : A ⊂ n.primeFactors) : 0 < H6 n A ∧ H6 n A ≤ rad n ∧ 0 < D6 n A := by
  have hr : (0:ℚ) < rad n := by exact_mod_cast radpos n
  have hu (p : ℕ) (hp : p ∈ n.primeFactors) : 0 < 1 - loss n p ∧ 1 - loss n p < 1 := by
    have hq : (1:ℚ) < powP n p := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.trans (pow_lt n p hp)
    unfold loss
    exact ⟨sub_pos.mpr ((div_lt_one (by linarith : (0:ℚ) < powP n p)).mpr hq),
      sub_lt_self _ (by positivity)⟩
  have h0 : 0 < H6 n A :=
    mul_pos hr (Finset.prod_pos fun p hp => (hu p (ha.1 hp)).1)
  have h1 : H6 n A ≤ rad n :=
    mul_le_of_le_one_right hr.le (Finset.prod_le_one₀
      (fun p hp => (hu p (ha.1 hp)).1.le) (fun p hp => (hu p (ha.1 hp)).2.le))
  have ht : (∏ p ∈ n.primeFactors \ A, (1 - loss n p)) < 1 := by
    have hc := Finset.sdiff_nonempty_of_card_lt_card (Finset.card_lt_card ha)
    refine lt_of_lt_of_eq (Finset.prod_lt_prod_of_nonempty₀
      (fun p hp => (hu p (Finset.mem_sdiff.mp hp).1).1)
      (g := fun _ => (1:ℚ)) (fun p hp => (hu p (Finset.mem_sdiff.mp hp).1).2) hc) ?_
    simp
  refine ⟨h0,h1,sub_pos.mpr (((prim_iff n hn).mp hpr).1.trans_lt ?_)⟩
  have hx : mass n (loss n) = (∏ p ∈ n.primeFactors \ A, (1 - loss n p)) * H6 n A := by
    unfold H6 mass
    rw [← Finset.prod_sdiff ha.1]
    ring
  rw [hx]
  exact mul_lt_of_lt_one_left h0 ht


private lemma gap6 (n : ℕ) (A : Finset ℕ) (ha : A ⊆ n.primeFactors) (hd : 0 < D6 n A) :
    (∏ p ∈ A, ((p:ℚ)-1)) ≤ D6 n A * m6 n A := by
  let T := ∏ p ∈ A, (p-1)
  let S := ∏ p ∈ A, ∑ j ∈ Finset.range (n.factorization p + 1), p^j
  let M := ∏ p ∈ A, qNat n p
  let R := ∏ p ∈ n.primeFactors \ A, p
  let J := ∏ p ∈ n.primeFactors \ A, (p-1)
  have hp (p : ℕ) (h : p ∈ A) : 0 < p := Nat.pos_of_mem_primeFactors (ha h)
  have ht : (T:ℚ) = ∏ p ∈ A, ((p:ℚ)-1) := by
    unfold T
    rw [Nat.cast_prod]
    refine Finset.prod_congr rfl ?_
    intro p h
    rw [Nat.cast_sub (show 1 ≤ p from hp p h), Nat.cast_one]
  have hm : (M:ℚ) = m6 n A := by
    unfold m6 M
    rw [Nat.cast_prod]
  have hmpos : 0 < m6 n A := by
    rw [← hm]
    have hM : 0 < M := Finset.prod_pos fun p h => pow_pos (hp p h) _
    exact_mod_cast hM
  have hrad : rad n = R * ∏ p ∈ A, p :=
    (Finset.prod_sdiff (f := fun p : ℕ => p) ha).symm
  have hphi : (rad n).totient = J*T :=
    (massPhiZ n).trans (Finset.prod_sdiff (f := fun p : ℕ => p-1) ha).symm
  have hf : ((∏ p ∈ A, p : ℕ):ℚ) * (∏ p ∈ A, (1 - loss n p)) * m6 n A =
      (T:ℚ) * (S:ℚ) := by
    simp only [m6, qNat, T, S, Nat.cast_prod, Nat.cast_sum, Nat.cast_pow,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun p h => massFactorZ n p (hp p h)
  have he : D6 n A * m6 n A = (T:ℚ) * (((R*S:ℕ):ℚ) - ((2*J*M:ℕ):ℚ)) := by
    rw [D6, H6, cutB, hphi, hrad]
    simp only [Nat.cast_mul, Nat.cast_ofNat, hm]
    linear_combination (R:ℚ) * hf
  have hprod := mul_pos hd hmpos
  rw [he] at hprod
  have hlt : ((2*J*M:ℕ):ℚ) < ((R*S:ℕ):ℚ) :=
    sub_pos.mp (pos_of_mul_pos_right hprod (Nat.cast_nonneg _))
  have hnat : 2*J*M < R*S := by exact_mod_cast hlt
  have h1 : 1 ≤ ((R*S:ℕ):ℚ) - ((2*J*M:ℕ):ℚ) := by
    rw [le_sub_iff_add_le, add_comm]
    exact_mod_cast (show 2*J*M + 1 ≤ R*S from hnat)
  rw [← ht, he]
  exact le_mul_of_one_le_right (Nat.cast_nonneg _) h1


private lemma small6 (n : ℕ) (hn : 2 ≤ n) (hp : prim n) (A : Finset ℕ)
    (ha : A ⊂ n.primeFactors) (hh : 0 < H6 n A) :
    ∃ p ∈ n.primeFactors \ A, D6 n A * (qNat n p:ℚ) <
      ((n.primeFactors \ A).card:ℚ) * H6 n A := by
  let J := n.primeFactors \ A
  have hj : J.Nonempty := Finset.sdiff_nonempty.mpr ha.2
  obtain ⟨p, hpj, hmin⟩ := J.exists_min_image (qNat n) hj
  obtain ⟨hpn, hpa⟩ := Finset.mem_sdiff.mp hpj
  have hpos := qpos6 n p hpn
  have hprod : (∏ q ∈ A, (1 - alt n p q)) = ∏ q ∈ A, (1 - loss n q) := by
    refine Finset.prod_congr rfl ?_
    intro q hq
    have hne : q ≠ p := by rintro rfl; exact hpa hq
    rw [alt, ite_eq_right hne]
  have hmass : mass n (alt n p) = H6 n A * ∏ q ∈ J, (1 - alt n p q) := by
    unfold mass H6
    rw [← Finset.prod_sdiff ha.1, hprod]
    exact mul_left_comm _ _ _ |>.trans (mul_comm _ _)
  have hcut := ((prim_iff n hn).mp hp).2 p hpn
  rw [hmass] at hcut
  have hunit := (mass_unit_aux J (alt n p)
    (fun q hq => alt_bd n p hpn q (Finset.mem_sdiff.mp hq).1)).2
  have hcap (q : ℕ) (hq : q ∈ J) : alt n p q ≤ 1 / (qNat n p:ℚ) := by
    by_cases he : q = p
    · subst q
      have h0 : (p:ℚ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hpn).ne_zero
      apply le_of_eq
      rw [alt, ite_eq_left rfl, powP, qNat, pow_succ p (n.factorization p),
        Nat.cast_mul, div_mul_eq_div_div_swap, div_self h0]
    · have hq0 := (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hq).1).pos
      have hle : qNat n p ≤ powP n q :=
        (hmin q hq).trans (Nat.pow_le_pow_right hq0 (Nat.le_succ (n.factorization q)))
      rw [alt, ite_eq_right he, loss]
      exact one_div_le_one_div_of_le hpos (by exact_mod_cast hle)
  refine ⟨p, hpj, (lt_div_iff₀ hpos).mp ?_⟩
  calc
    D6 n A < H6 n A * (1 - ∏ q ∈ J, (1 - alt n p q)) := by
      rw [D6, mul_sub, mul_one]
      exact sub_lt_sub_left hcut _
    _ ≤ H6 n A * ∑ q ∈ J, alt n p q := mul_le_mul_of_nonneg_left hunit hh.le
    _ ≤ H6 n A * ∑ _q ∈ J, 1 / (qNat n p:ℚ) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hcap) hh.le
    _ = (J.card:ℚ) * H6 n A / (qNat n p:ℚ) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      ring


private lemma iter6 (n : ℕ) (hn : 2 ≤ n)
    (h : ∀ A : Finset ℕ, A ⊂ n.primeFactors →
      ∃ p ∈ n.primeFactors \ A, qNat n p <
        (n.primeFactors.card * rad n) * (∏ q ∈ A, qNat n q)) :
    n < (n.primeFactors.card * rad n)^(2^n.primeFactors.card-1) := by
  let B := n.primeFactors.card * rad n
  have step (k : ℕ) (hk : k ≤ n.primeFactors.card) :
      ∃ A : Finset ℕ, A ⊆ n.primeFactors ∧ A.card = k ∧
        (∏ q ∈ A, qNat n q) ≤ B^(2^k-1) ∧
        (0 < k → (∏ q ∈ A, qNat n q) < B^(2^k-1)) := by
    induction k with
    | zero => exact ⟨∅, by simp⟩
    | succ k ih =>
      obtain ⟨A, hA, hcard, hle, _⟩ := ih (by omega)
      have hs : A ⊂ n.primeFactors := by
        refine ⟨hA, ?_⟩
        intro hrev
        have := Finset.card_le_card hrev
        omega
      obtain ⟨p, hp, hlt⟩ := h A hs
      obtain ⟨hpn, hpa⟩ := Finset.mem_sdiff.mp hp
      have hpos : 0 < ∏ q ∈ A, qNat n q :=
        Finset.prod_pos fun q hq => pow_pos (Nat.pos_of_mem_primeFactors (hA hq)) _
      have he : (2 : ℕ)^(k+1)-1 = (2^k-1+1) + (2^k-1) := by
        rw [pow_succ]
        have hpow : 0 < (2 : ℕ)^k := by positivity
        omega
      have hb : (∏ q ∈ insert p A, qNat n q) < B^(2^(k+1)-1) := by
        rw [Finset.prod_insert hpa, he, pow_add B (2^k-1+1) (2^k-1), pow_succ' B (2^k-1)]
        exact (mul_lt_mul_of_pos_right hlt hpos).trans_le
          (Nat.mul_le_mul (Nat.mul_le_mul_left B hle) hle)
      exact ⟨insert p A, Finset.insert_subset hpn hA,
        by rw [Finset.card_insert_of_notMem hpa, hcard], hb.le, fun _ => hb⟩
  obtain ⟨A, hA, hcard, _, hstrict⟩ := step n.primeFactors.card le_rfl
  have hc : 0 < n.primeFactors.card :=
    Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hn)
  have hprod : n = ∏ q ∈ A, qNat n q := by
    rw [Finset.eq_of_subset_of_card_le hA hcard.ge]
    exact Nat.prod_primeFactors_pow_factorization (by omega : n ≠ 0)
  exact hprod.trans_lt (hstrict hc)




theorem Conjectures.OddPerfect.ZelinskyZ06 : (open scoped Classical in
let σ := fun n : ℕ => ∑ d ∈ n.divisors, d
let prim := fun n : ℕ => 2*n ≤ σ n ∧ ∀ d ∈ n.properDivisors, σ d < 2*d
let rad := fun n : ℕ => ∏ p ∈ n.primeFactors, p
let P := fun n p : ℕ => p^(n.factorization p+1)
∀ n : ℕ, 2 ≤ n → prim n →
 let I := n.primeFactors
 let R := rad n
 let Q := fun p : ℕ => p^(n.factorization p)
 (∀ A : Finset ℕ, A ⊂ I →
   let J := I \ A
   let H := (R:ℚ) * ∏ p ∈ A, (1-1/(P n p:ℚ))
   let δ := H-2*R.totient
   (∏ p ∈ A, ((p:ℚ)-1)) ≤ δ * ∏ p ∈ A, (Q p:ℚ) ∧
   ∃ p ∈ J, δ * (Q p:ℚ) < J.card*H) ∧
 n < (I.card*R)^(2^I.card-1)) := by
  intro σ pr r P n hn hpr I R Q
  have hU (A : Finset ℕ) (ha : A ⊂ n.primeFactors) : U6 n A := by
    obtain ⟨h0, _, hd⟩ := partial6 n hn hpr A ha
    exact ⟨gap6 n A ha.1 hd, small6 n hn hpr A ha h0⟩
  refine ⟨hU,iter6 n hn ?_⟩
  intro A ha
  obtain ⟨hg,p,hp,hs⟩ := hU A ha
  refine ⟨p,hp,?_⟩
  have hm : 0 < m6 n A := Finset.prod_pos fun q hq => qpos6 n q (ha.1 hq)
  have h1 : 1 ≤ D6 n A * m6 n A := by
    refine le_trans (Finset.one_le_prod₀ ?_) hg
    intro q hq
    have hq' : (2:ℚ) ≤ q := by exact_mod_cast (Nat.prime_of_mem_primeFactors (ha.1 hq)).two_le
    linarith
  have hc : ((n.primeFactors \ A).card:ℚ) ≤ n.primeFactors.card := by
    exact_mod_cast Finset.card_le_card (Finset.sdiff_subset (s := n.primeFactors) (t := A))
  obtain ⟨h0,hu,_⟩ := partial6 n hn hpr A ha
  have hx : (qNat n p:ℚ) < (n.primeFactors.card:ℚ) * rad n * m6 n A := by
    calc
      _ ≤ D6 n A * m6 n A * qNat n p := le_mul_of_one_le_left (by positivity) h1
      _ = D6 n A * qNat n p * m6 n A := by ring
      _ < ((n.primeFactors \ A).card:ℚ) * H6 n A * m6 n A :=
        mul_lt_mul_of_pos_right hs hm
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul hc hu h0.le (by positivity)) hm.le
  unfold m6 at hx
  exact_mod_cast hx
