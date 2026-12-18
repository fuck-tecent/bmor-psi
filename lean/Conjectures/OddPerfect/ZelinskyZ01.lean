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

private lemma alt_identity (n p : ℕ) (hp : p ∈ n.primeFactors) :
    mass n (alt n p) * ((powP n p:ℚ)-1) =
      mass n (loss n) * ((powP n p:ℚ)-p) := by
  have ht : 0 < (powP n p:ℚ) := by exact_mod_cast (Nat.zero_le p).trans_lt (pow_lt n p hp)
  have hsame : (∏ q ∈ n.primeFactors.erase p, (1 - alt n p q)) =
      ∏ q ∈ n.primeFactors.erase p, (1 - loss n q) := by
    apply Finset.prod_congr rfl
    intro q h
    rw [alt,ite_eq_right (Finset.mem_erase.mp h).1]
  unfold mass
  rw [← Finset.mul_prod_erase _ _ hp, ← Finset.mul_prod_erase _ (fun q => 1 - loss n q) hp,
    hsame, alt, ite_eq_left rfl, loss]
  field_simp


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

private lemma mass_bound (n : ℕ) (x : ℕ → ℚ)
    (hx : ∀ p ∈ n.primeFactors, 0 ≤ x p ∧ x p ≤ 1) :
    let S := ∑ p ∈ n.primeFactors, (rad n:ℚ) * x p
    S - S^2/(2*rad n) ≤ (rad n:ℚ) - mass n x ∧ (rad n:ℚ) - mass n x ≤ S := by
  have hr : (0 : ℚ) < rad n := by exact_mod_cast radpos n
  have he (t : ℚ) : ((rad n : ℚ) * t)^2 / (2 * rad n) = (rad n : ℚ) * (t^2 / 2) := by
    field_simp
  obtain ⟨hl, hu⟩ := mass_unit_aux n.primeFactors x hx
  dsimp only [mass]
  rw [← Finset.mul_sum, he]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hl hr.le]
  · linarith only [mul_le_mul_of_nonneg_left hu hr.le]

private lemma alt_sum (n p : ℕ) (hp : p ∈ n.primeFactors) :
    (∑ q ∈ n.primeFactors, (rad n:ℚ) * alt n p q) =
      (∑ q ∈ n.primeFactors, (rad n:ℚ) / powP n q) + ((p:ℚ)-1)*rad n/powP n p := by
  calc
    _ = ∑ q ∈ n.primeFactors, ((rad n:ℚ) / powP n q +
        if q = p then ((q:ℚ)-1)*rad n/powP n q else 0) := by
      refine Finset.sum_congr rfl ?_
      intro q _
      by_cases h : q = p
      · subst q
        simp only [alt, ite_true, div_eq_mul_inv]
        ring
      · simp only [alt, loss, h, ite_false, add_zero, div_eq_mul_inv, one_mul]
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left hp]



private lemma loss_sum_bounds (n : ℕ) :
    let S := ∑ p ∈ n.primeFactors, (rad n:ℚ) / powP n p
    S - S^2/(2*rad n) ≤ (rad n:ℚ) - mass n (loss n) ∧
      (rad n:ℚ) - mass n (loss n) ≤ S := by
  simpa only [loss, mul_one_div] using mass_bound n (loss n) (loss_bd n)

private lemma lower_bound (n : ℕ) (p : ℕ) (hp : p ∈ n.primeFactors)
    (h : mass n (alt n p) < cutB n) :
    mass n (loss n) < cutB n + ((p:ℚ)-1)*cutB n/((powP n p:ℚ)-p) := by
  have hp' : 1 < (p:ℚ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
  have hq : (p:ℚ) < powP n p := by exact_mod_cast pow_lt n p hp
  have ha := mul_lt_mul_of_pos_right h (show 0 < (powP n p:ℚ)-1 by linarith)
  rw [alt_identity n p hp] at ha
  rw [← sub_lt_iff_lt_add',lt_div_iff₀ (sub_pos.mpr hq)]
  linarith only [ha]

private lemma exclude_nat (n : ℕ) (b : ℕ → ℕ)
    (hb : ∀ p ∈ n.primeFactors, p < b p ∧ b p ≤ powP n p)
    (p : ℕ) (hp : p ∈ n.primeFactors) (hm : mass n (alt n p) < cutB n)
    (hs : (∑ q ∈ n.primeFactors, (rad n:ℝ) / b q) ≤
      (rad n:ℝ) - 2*(rad n).totient - ((p:ℝ)-1)*2*(rad n).totient/((b p:ℝ)-p)) : False := by
  have hh : (∑ q ∈ n.primeFactors, (rad n:ℚ) / b q) ≤
      (rad n:ℚ) - cutB n - ((p:ℚ)-1)*cutB n/((b p:ℚ)-p) := by
    apply (Rat.cast_le (K := ℝ)).mp
    unfold cutB
    push_cast
    simpa only [mul_assoc] using hs
  have hl := (loss_sum_bounds n).2
  have hh' : (∑ q ∈ n.primeFactors, (rad n:ℚ) / powP n q) ≤
      ∑ q ∈ n.primeFactors, (rad n:ℚ) / b q := by
    apply Finset.sum_le_sum
    intro q hq
    have h0 : 0 < (b q:ℚ) := by exact_mod_cast (Nat.zero_le q).trans_lt (hb q hq).1
    exact div_le_div_of_nonneg_left (by positivity) h0 (by exact_mod_cast (hb q hq).2)
  have hp1 : 1 < (p:ℚ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
  have hbp : (p:ℚ) < b p := by exact_mod_cast (hb p hp).1
  have hbq : (b p:ℚ) ≤ powP n p := by exact_mod_cast (hb p hp).2
  have he := div_le_div_of_nonneg_left
    (show 0 ≤ ((p:ℚ)-1)*cutB n by unfold cutB; exact mul_nonneg (by linarith) (by positivity))
    (sub_pos.mpr hbp) (show (b p:ℚ)-p ≤ (powP n p:ℚ)-p by linarith)
  linarith only [hh,hl,hh',he, lower_bound n p hp hm]


theorem Conjectures.OddPerfect.ZelinskyZ01 : ((
  open scoped Classical in
  let σ := fun n : ℕ => ∑ d ∈ n.divisors, d
  let prim := fun n : ℕ => 2*n ≤ σ n ∧ ∀ d ∈ n.properDivisors, σ d < 2*d
  ∀ n : ℕ, 2 ≤ n →
   let I := n.primeFactors
   let R := ∏ p ∈ I, p
   let P := fun p => p^(n.factorization p+1)

   Odd n → ∀ b : ℕ → ℕ, (∀ p ∈ I, p < b p ∧ b p ≤ P p) →
   (∃ p ∈ I, (∑ q ∈ I, (R:ℝ)/b q) ≤
      (R:ℝ)-2*R.totient-((p:ℝ)-1)*2*R.totient/((b p:ℝ)-p)) →
   ¬ prim n
) ∧
(
  open scoped Classical in
  let σ := fun n : ℕ => ∑ d ∈ n.divisors, d
  let prim := fun n : ℕ => 2*n ≤ σ n ∧ ∀ d ∈ n.properDivisors, σ d < 2*d
  let rad := fun n : ℕ => ∏ p ∈ n.primeFactors, p
  let P := fun n p : ℕ => p^(n.factorization p+1)
  ∀ n : ℕ, 2 ≤ n →
   let I := n.primeFactors
   let R := rad n
   let D := (R:ℚ) - 2*R.totient
   let S := ∑ p ∈ I, (R:ℚ)/P n p
   let L := fun p : ℕ => S + ((p:ℚ)-1)*R/P n p
   let low := fun x : ℚ => x - x^2/(2*R)
   ((S ≤ D ∧ ∀ p ∈ I, D < low (L p)) → prim n) ∧
   (prim n → low S ≤ D ∧ ∀ p ∈ I, D < L p)
)) := by
  constructor
  · intro σ pr n hn I R P _ b hb hsum h
    obtain ⟨p,hp,hs⟩ := hsum
    exact exclude_nat n b hb p hp (((prim_iff n hn).mp h).2 p hp) hs
  · intro σ pr r P n hn I R D S L low
    have h := loss_sum_bounds n
    have h0 : low S ≤ (R:ℚ) - mass n (loss n) ∧ (R:ℚ) - mass n (loss n) ≤ S := h
    have ha (p : ℕ) (hp : p ∈ I) :
        low (L p) ≤ (R:ℚ) - mass n (alt n p) ∧ (R:ℚ) - mass n (alt n p) ≤ L p := by
      have hu := mass_bound n (alt n p) (alt_bd n p hp)
      rw [alt_sum n p hp] at hu
      exact hu
    have hd : D = (R:ℚ) - cutB n := rfl
    constructor
    · rintro ⟨hS,hL⟩
      apply (prim_iff n hn).mpr
      constructor
      · linarith only [hd,hS,h0.2]
      · intro p hp
        linarith only [hd,hL p hp,(ha p hp).1]
    · intro hpr
      obtain ⟨hS,hL⟩ := (prim_iff n hn).mp hpr
      constructor
      · linarith only [hd,hS,h0.1]
      · intro p hp
        linarith only [hd,hL p hp,(ha p hp).2]
