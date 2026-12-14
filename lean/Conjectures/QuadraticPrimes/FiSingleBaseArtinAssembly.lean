import Mathlib

open Finset Filter

-- At 3 the only allowed invertible class is a nonsquare.
private lemma arOdd (q r : ℕ) [h : Fact q.Prime] (hq : 2 < q) :
    ∃ x : ℕ, ∀ a : ℕ, Nat.ModEq q a x →
      ¬q ∣ a ∧ ¬Nat.ModEq q a 1 ∧
      legendreSym q a = (if q = r ∨ q = 3 then -1 else 1) := by
  by_cases e : q = r ∨ q = 3
  · obtain ⟨z,hz⟩ := FiniteField.exists_nonsquare (F := ZMod q)
      (by rw [ZMod.ringChar_zmod_n]; omega)
    refine ⟨z.val,fun a ha => ?_⟩
    have hh : ¬IsSquare (a : ZMod q) := by
      rwa [(ZMod.natCast_eq_natCast_iff _ _ _).mpr ha, ZMod.natCast_zmod_val]
    rw [ite_eq_left e]
    refine ⟨fun hd => hh ?_,fun he => hh ?_,(legendreSym.eq_neg_one_iff' q).2 hh⟩
    · rw [(ZMod.natCast_eq_zero_iff a q).2 hd]
      exact IsSquare.zero
    · rw [(ZMod.natCast_eq_natCast_iff _ _ _).2 he,Nat.cast_one]
      exact IsSquare.one
  · have hq' : 4 < q := by
      have := h.out
      by_contra! h4
      have : q = 4 := by omega
      subst q
      norm_num at *
    refine ⟨4,fun a ha => ?_⟩
    have hn : ¬q ∣ a := fun hd =>
      (Nat.not_dvd_of_pos_of_lt (by decide) hq') ((ha.dvd_iff (dvd_refl q)).mp hd)
    rw [ite_eq_right e]
    refine ⟨hn, ?_,(legendreSym.eq_one_iff' q (mt (ZMod.natCast_eq_zero_iff a q).1 hn)).2 ?_⟩
    · intro he
      have : 4 % q = 1 % q := ha.symm.trans he
      rw [Nat.mod_eq_of_lt hq',Nat.mod_eq_of_lt (by omega : 1 < q)] at this
      omega
    · rw [(ZMod.natCast_eq_natCast_iff _ _ _).2 ha]
      exact ⟨2, by norm_num⟩

private lemma arCRT {B : ℕ} (hB : 2 ≤ B) (r : ℕ) :
    ∃ M a : ℕ, (4 ≤ M ∧ 4 ∣ M ∧ a.Coprime M ∧ Nat.ModEq 4 a 1) ∧
    M.primeFactors ⊆ range (B+1) ∧ (∀ q : ℕ, q.Prime → 2 < q → q ≤ B → q ∣ M) ∧
    (∀ q : ℕ, q.Prime → 2 < q → q ≤ B → ¬ Nat.ModEq q a 1) ∧
    ∀ p : ℕ, Nat.ModEq M p a → p % 8 = (if r = 2 then 5 else 1) ∧
      ∀ (q : ℕ) [Fact q.Prime], 2 < q → q ≤ B →
        legendreSym q p = (if q = r ∨ q = 3 then -1 else 1) := by
  let S := (Ioc 2 B).filter Nat.Prime
  have hs (q : ℕ) : q ∈ S ↔ (2 < q ∧ q ≤ B) ∧ q.Prime := by
    simp [S]
  have hprime (q : ℕ) (hq : q ∈ S) := ((hs q).1 hq).2
  have hl (q : ℕ) (hq : q ∈ S) := ((hs q).1 hq).1.1
  have hh (q : ℕ) (hq : q ∈ S) := @arOdd q r ⟨hprime q hq⟩ (hl q hq)
  choose! x hx using hh
  obtain ⟨b,hb⟩ := Nat.chineseRemainderOfFinset x (fun q => q) S
    (fun q hq => (hprime q hq).ne_zero)
    (fun q hq u hu hqu => (Nat.coprime_primes (hprime q hq) (hprime u hu)).2 hqu)
  let Q := ∏ q ∈ S, q
  have hQ : 0 < Q := prod_pos fun q hq => (hprime q hq).pos
  have hco : Nat.Coprime (2^3) Q := by
    apply Nat.Coprime.pow_left
    apply Nat.coprime_prod_right_iff.mpr
    exact fun q hq => (Nat.coprime_primes Nat.prime_two (hprime q hq)).mpr (hl q hq).ne
  obtain ⟨a,h8,ha⟩ := Nat.chineseRemainder hco (if r = 2 then 5 else 1) b
  have h4 : Nat.ModEq 4 a 1 := (h8.of_dvd (by decide : 4 ∣ 2^3)).trans
    (by split <;> decide)
  have hd (q : ℕ) (hq : q ∈ S) : q ∣ Q := dvd_prod_of_mem (fun i => i) hq
  have he (q : ℕ) (hq : q ∈ S) : Nat.ModEq q a (x q) :=
    (ha.of_dvd (hd q hq)).trans (hb q hq)
  have ca : a.Coprime (2^3) := by
    apply Nat.Coprime.pow_right
    apply Nat.Coprime.symm
    rw [Nat.prime_two.coprime_iff_not_dvd,h4.dvd_iff (by decide : 2 ∣ 4)]
    decide
  refine ⟨2^3 * Q, a, ⟨by omega, dvd_mul_of_dvd_left (by decide) _, ?_, h4⟩, ?_, ?_, ?_, ?_⟩
  · refine Nat.coprime_mul_iff_right.mpr ⟨ca, Nat.coprime_prod_right_iff.mpr ?_⟩
    exact fun q hq => ((hprime q hq).coprime_iff_not_dvd.mpr
      (hx q hq a (he q hq)).1).symm
  · rw [Nat.primeFactors_mul (by decide) hQ.ne',
        Nat.primeFactors_prime_pow (by decide) Nat.prime_two,
        show Q.primeFactors = S from Nat.primeFactors_prod hprime]
    intro q hq
    rw [mem_range]
    rcases mem_union.mp hq with e | e
    · rw [mem_singleton.mp e]; omega
    · exact Nat.lt_succ_of_le ((hs q).mp e).1.2
  · exact fun q hq l u => dvd_mul_of_dvd_right (hd q ((hs q).mpr ⟨⟨l,u⟩,hq⟩)) _
  · intro q hq l u
    have m := (hs q).mpr ⟨⟨l,u⟩,hq⟩
    exact (hx q m a (he q m)).2.1
  · intro p hp
    have hp8 := (hp.of_dvd (dvd_mul_right _ _)).trans h8
    constructor
    · change p % 8 = (if r = 2 then 5 else 1) % 8 at hp8
      rw [hp8]
      split <;> decide
    · intro q hq l u
      have m := (hs q).mpr ⟨⟨l,u⟩,hq.out⟩
      exact (hx q m p ((hp.of_dvd (dvd_mul_of_dvd_right (hd q m) _)).trans (he q m))).2.2

private lemma arFactor {p : ℕ} [Fact p.Prime] (h2 : 2 < p) (h4 : p % 4 = 1)
    {b : ℤ} (hb : b.natAbs ≠ 0) :
    legendreSym p b = ∏ q ∈ b.natAbs.primeFactors, legendreSym p q ^ b.natAbs.factorization q := by
  let f : ℤ →* ℤ := ⟨⟨legendreSym p,legendreSym.at_one p⟩,legendreSym.mul p⟩
  have eq : legendreSym p b = f (b.natAbs : ℤ) := by
    change _ = legendreSym p _
    rw [Int.natCast_natAbs]
    rcases le_total 0 b with h|h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h,legendreSym.at_neg h2.ne',ZMod.χ₄_nat_one_mod_four h4,one_mul]
  rw [eq]
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hb,Nat.cast_prod,map_prod]
  simp only [Nat.cast_pow,map_pow]
  rfl

private lemma arPick {b : ℤ} (hb : ¬ IsSquare |b|) :
    b.natAbs ≠ 0 ∧ ∃ r ∈ b.natAbs.primeFactors, Odd (b.natAbs.factorization r) ∧
      (3 ≠ r → Even (b.natAbs.factorization 3)) := by
  have hn : b.natAbs ≠ 0 := by
    intro h
    have := Int.natAbs_eq_zero.mp h
    subst b
    simp at hb
  refine ⟨hn, ?_⟩
  have hm (q : ℕ) (h : Odd (b.natAbs.factorization q)) : q ∈ b.natAbs.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    obtain ⟨k,hk⟩ := h
    omega
  by_cases h3 : Odd (b.natAbs.factorization 3)
  · exact ⟨3,hm 3 h3,h3,fun e => (e rfl).elim⟩
  rw [Int.isSquare_iff_nonneg_even_factorization, Int.natAbs_abs, and_iff_right (abs_nonneg b)] at hb
  push Not at hb
  obtain ⟨r,_,hr⟩ := hb
  have h := hr
  exact ⟨r,hm r h,h,fun _ => Nat.not_odd_iff_even.mp h3⟩

private lemma arLeg {p B r : ℕ} [Fact p.Prime] (hp : 2 < p)
    {b : ℤ} (hb : b.natAbs ≠ 0) (hB : 2*b.natAbs+3 ≤ B)
    (hr : r ∈ b.natAbs.primeFactors) (ho : Odd (b.natAbs.factorization r))
    (h3 : 3 ≠ r → Even (b.natAbs.factorization 3))
    (h8 : p % 8 = (if r = 2 then 5 else 1))
    (hs : ∀ (q : ℕ) [Fact q.Prime], 2 < q → q ≤ B →
      legendreSym q p = (if q = r ∨ q = 3 then -1 else 1)) :
    legendreSym p b = -1 := by
  have h4 : p % 4 = 1 := by split at h8 <;> omega
  have e (q : ℕ) (hq : q ∈ b.natAbs.primeFactors) :
      legendreSym p q = (if q = r ∨ q = 3 then -1 else 1) := by
    let h : Fact q.Prime := ⟨Nat.prime_of_mem_primeFactors hq⟩
    have hq2 := h.out.two_le
    by_cases eq : q = 2
    · subst q
      rw [Nat.cast_ofNat,legendreSym.at_two hp.ne',ZMod.χ₈_nat_eq_if_mod_eight]
      split at h8 <;> split_ifs <;> first | rfl | omega
    rw [← legendreSym.quadratic_reciprocity_one_mod_four h4 eq]
    exact hs q (by omega) (by have := Nat.le_of_mem_primeFactors hq; omega)
  rw [arFactor hp h4 hb,prod_eq_single_of_mem r hr]
  · rw [e r hr,ite_eq_left (Or.inl rfl),ho.neg_one_pow]
  · intro q hq hne
    rw [e q hq]
    by_cases h : q = 3
    · subst q
      rw [ite_eq_left (Or.inr rfl),(h3 hne).neg_one_pow]
    rw [ite_eq_right (not_or.mpr ⟨hne,h⟩),one_pow]

private lemma arOrder {b : ℤ} {p : ℕ} [Fact p.Prime] (hp : 2 ≤ p)
    (h : ¬(p : ℤ) ∣ b) :
    0 < orderOf (b : ZMod p) ∧
    orderOf (b : ZMod p) * ((p-1) / orderOf (b : ZMod p)) = p-1 := by
  have hu := mt (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp h
  have hd := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hu)
  exact ⟨Nat.pos_of_dvd_of_pos hd (by omega),Nat.mul_div_cancel' hd⟩

private lemma arTwo {b : ℤ} {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    (hl : legendreSym p b = -1) :
    (¬ (p : ℤ) ∣ b) ∧ ¬ 2 ∣ ((p-1) / orderOf (b : ZMod p)) := by
  have hu : ¬(p : ℤ) ∣ b := by
    intro hd
    have := (legendreSym.eq_zero_iff p b).mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd b p).2 hd)
    omega
  refine ⟨hu, ?_⟩
  rintro ⟨k,hk⟩
  have he := (arOrder hp.le hu).2
  rw [hk, mul_left_comm] at he
  have hh : p/2 = orderOf (b : ZMod p) * k := by omega
  have e := legendreSym.eq_pow p b
  rw [hl,hh,pow_mul,pow_orderOf_eq_one,one_pow,Int.cast_neg,Int.cast_one] at e
  have hz : ((2:ℕ) : ZMod p) = 0 := by
    rw [Nat.cast_ofNat,one_add_one_eq_two.symm]
    simpa only [e] using neg_add_cancel (1 : ZMod p)
  exact (Nat.not_dvd_of_pos_of_lt (by decide) hp) ((ZMod.natCast_eq_zero_iff 2 p).mp hz)

private noncomputable def arFI := fun X : ℕ =>
  letI := Classical.propDecidable
  (Finset.range (X+1)).filter (fun p : ℕ =>
  p.Prime ∧ ∃ (l : ℕ) (m : ℤ), l.Prime ∧ (p : ℤ) = (l : ℤ)^2 + m^2)
private noncomputable def arP := fun X => (arFI X).filter (fun p => X < 2*p)
private noncomputable def arU := fun X : ℕ => (X : ℝ) / (Real.log X)^2
private noncomputable def arcount := fun (S : Finset ℕ) (F : ℕ → Prop) =>
  letI := Classical.propDecidable
  ((S.filter F).card : ℝ)
private noncomputable def arord := fun (b : ℤ) (p : ℕ) => orderOf (b : ZMod p)
private noncomputable def aridx := fun (b : ℤ) (p : ℕ) => (p-1) / arord b p
private noncomputable def arunitB := fun (b : ℤ) (p : ℕ) => ¬ (p : ℤ) ∣ b
private noncomputable def aravoid := fun (A B p : ℕ) => ∀ q : ℕ, q.Prime → A < q → q ≤ B → ¬ Nat.ModEq q p 1
private noncomputable def aradm := fun (M a : ℕ) => 4 ≤ M ∧ 4 ∣ M ∧ Nat.Coprime a M ∧ Nat.ModEq 4 a 1
private noncomputable def artail := fun (b : ℤ) (T : ℝ) p => arunitB b p ∧ ∃ q : ℕ, q.Prime ∧ T < q ∧ q ∣ aridx b p

private lemma arFirst : ∀ (b : ℤ) (B : ℕ), ¬ IsSquare |b| → 2*b.natAbs+3 ≤ B →
  ∃ M a : ℕ, aradm M a ∧ M.primeFactors ⊆ Finset.range (B+1) ∧ (∀ q : ℕ, q.Prime → 2 < q → q ≤ B → q ∣ M) ∧ aravoid 2 B a ∧
    ∀ (p : ℕ) [Fact p.Prime], 2 < p → Nat.ModEq M p a →
      arunitB b p ∧ legendreSym p b = -1 ∧ ∀ q : ℕ, q.Prime → q ≤ B → ¬ q ∣ aridx b p := by
  intro b B hb hB
  obtain ⟨hn,r,hr,ho,h3⟩ := arPick hb
  obtain ⟨M,a,had,hsub,hd,hav,hp⟩ := arCRT (B := B) (by omega) r
  refine ⟨M,a,had,hsub,hd,hav,?_⟩
  intro p hp' h2 he
  have hl := arLeg h2 hn hB hr ho h3 (hp p he).1 (hp p he).2
  obtain ⟨hu,ht⟩ := arTwo h2 hl
  refine ⟨hu,hl,?_⟩
  intro q hq hle hdiv
  by_cases eq : q = 2
  · subst q; exact ht hdiv
  have hgt := lt_of_le_of_ne hq.two_le (Ne.symm eq)
  have hqp : q ∣ p-1 := (arOrder h2.le hu).2 ▸
    dvd_mul_of_dvd_right hdiv (orderOf (b : ZMod p))
  have e : Nat.ModEq q 1 p := (Nat.modEq_iff_dvd' (by omega)).2 hqp
  exact hav q hq hgt hle (e.trans (he.of_dvd (hd q hq hgt hle))).symm

-- The product over the possible orders simultaneously accounts for all the primes.
private lemma arProduct {b : ℤ} (hb : 1 < |b|) (m : ℕ) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ 1 ≤ arord b p ∧ arord b p ≤ m) :
    ∏ p ∈ s, p ≤ (2*b.natAbs)^(m^2) := by
  let D := Icc 1 m
  let f := fun d : ℕ => (b^d-1).natAbs
  let N := ∏ d ∈ D, f d
  have h : 1 < b.natAbs := by exact_mod_cast (Int.natCast_natAbs b ▸ hb : 1 < (b.natAbs : ℤ))
  have hn : 0 < N := by
    apply prod_pos
    intro d hd
    apply Int.natAbs_pos.mpr
    intro he
    have hh := congrArg Int.natAbs (sub_eq_zero.mp he)
    rw [Int.natAbs_pow,Int.natAbs_one] at hh
    have := one_lt_pow₀ h (show d ≠ 0 by have := (mem_Icc.mp hd).1; omega)
    omega
  have sub : s ⊆ N.primeFactors := by
    intro p hp
    obtain ⟨hpp,hl,hu⟩ := hs p hp
    refine (Nat.mem_primeFactors_of_ne_zero hn.ne').mpr ⟨hpp,?_⟩
    have hd : p ∣ f (arord b p) := by
      have e : (p : ℤ) ∣ b ^ arord b p - 1 := by
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
        rw [Int.cast_sub,Int.cast_pow,Int.cast_one,arord,pow_orderOf_eq_one,sub_self]
      simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr e
    exact hd.trans (dvd_prod_of_mem f (show arord b p ∈ D from mem_Icc.mpr ⟨hl,hu⟩))
  have bound (d : ℕ) (hd : d ∈ D) : f d ≤ (2*b.natAbs)^m := by
    have hl := (mem_Icc.mp hd).1
    have hu := (mem_Icc.mp hd).2
    refine (Int.natAbs_sub_le _ _).trans ?_
    rw [Int.natAbs_pow,Int.natAbs_one,mul_pow]
    have he : b.natAbs^d ≤ b.natAbs^m := Nat.pow_le_pow_right (by omega) hu
    have ha : 2 ≤ 2^m := Nat.le_self_pow (by omega) _
    have hw : 0 < b.natAbs^d := by positivity
    nlinarith
  refine (Nat.le_of_dvd hn ((prod_dvd_prod_of_subset _ _ (fun n => n) sub).trans
    (Nat.prod_primeFactors_dvd N))).trans ?_
  refine (prod_le_prod bound).trans ?_
  rw [prod_const,show D.card = m by simp [D,Nat.card_Icc],← pow_mul,sq]

private lemma arSmall {b : ℤ} {X p : ℕ} (hX : 16 ≤ X) (hp : p.Prime) (hpX : p ≤ X)
    (ht : artail b (Real.sqrt X * (Real.log X)^2) p) :
    (1 ≤ arord b p ∧ arord b p ≤ ⌊Real.sqrt X / (Real.log X)^2⌋₊) ∧
      Real.sqrt X ≤ (p : ℝ) := by
  obtain ⟨hu,q,_,hq,hqd⟩ := ht
  let h : Fact p.Prime := ⟨hp⟩
  have he : arord b p * aridx b p = p-1 := (arOrder hp.two_le hu).2
  have ho : 1 ≤ arord b p := (arOrder hp.two_le hu).1
  have hi : 0 < aridx b p := Nat.pos_of_ne_zero fun hz => by
    rw [hz,mul_zero] at he
    have := hp.two_le
    omega
  have hqi := Nat.le_of_dvd hi hqd
  have hi' : aridx b p ≤ p-1 := by
    rw [← he]
    exact Nat.le_mul_of_pos_left _ ho
  have hx : (16:ℝ) ≤ X := by exact_mod_cast hX
  have hx' : (0:ℝ) < X := by linarith
  have hl : 1 ≤ Real.log X := (Real.le_log_iff_exp_le hx').mpr
    (by linarith [Real.exp_one_lt_d9])
  have hr := Real.sqrt_pos_of_pos hx'
  refine ⟨⟨ho,Nat.le_floor ?_⟩,?_⟩
  · rw [le_div_iff₀ (by nlinarith : 0 < Real.log X ^ 2)]
    apply le_of_mul_le_mul_left _ hr
    calc
      _ = (arord b p : ℝ) * (Real.sqrt X * (Real.log X)^2) := by ring
      _ ≤ (arord b p : ℝ) * q := by gcongr
      _ ≤ (arord b p : ℝ) * aridx b p := by gcongr
      _ ≤ (X : ℝ) := by exact_mod_cast (he.le.trans (by omega : p-1 ≤ X))
      _ = _ := (Real.mul_self_sqrt hx'.le).symm
  · calc
      _ ≤ Real.sqrt X * (Real.log X)^2 := le_mul_of_one_le_right hr.le (one_le_pow₀ hl)
      _ ≤ q := hq.le
      _ ≤ (p : ℝ) := by exact_mod_cast (show q ≤ p by omega)

private lemma arCounting {x y : ℝ} (hx : 1 < x) (hy : 1 < y)
    {m : ℕ} (hm : (m : ℝ) ≤ Real.sqrt x / (Real.log x)^2)
    (s : Finset ℕ) (hs : ∀ p ∈ s, Real.sqrt x ≤ (p : ℝ))
    (hprod : (∏ p ∈ s, (p : ℝ)) ≤ y^(m^2)) :
    (s.card : ℝ) ≤ (2*Real.log y)*x/(Real.log x)^5 := by
  have hx0 : 0 < x := by linarith
  have hl := Real.log_pos hx
  have hy' := Real.log_pos hy
  have hr := Real.sqrt_pos_of_pos hx0
  have hp : 0 < ∏ p ∈ s, (p : ℝ) := prod_pos fun p h => hr.trans_le (hs p h)
  have h1 := Real.log_le_log hp hprod
  rw [Real.log_prod (fun p h => (hr.trans_le (hs p h)).ne'),Real.log_pow,
    Nat.cast_pow] at h1
  have h2 : s.card * (Real.log x / 2) ≤ (Real.sqrt x / (Real.log x)^2)^2 * Real.log y := by
    calc
      _ = ∑ _ ∈ s, Real.log (Real.sqrt x) := by
        rw [sum_const,nsmul_eq_mul,Real.log_sqrt hx0.le]
      _ ≤ ∑ p ∈ s, Real.log p := sum_le_sum fun p h => Real.log_le_log hr (hs p h)
      _ ≤ _ := h1.trans (by gcongr)
  rw [div_pow,Real.sq_sqrt hx0.le] at h2
  field_simp at h2 ⊢
  nlinarith

private lemma arcEq (s : Finset ℕ) (f : ℕ → Prop) [DecidablePred f] :
    arcount s f = ((s.filter f).card : ℝ) := by
  unfold arcount
  congr 2
  ext
  simp

private lemma arSecond : ∀ b : ℤ, 1 < |b| → ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 16 ≤ X →
  arcount (Finset.range (X+1)) (fun p => p.Prime ∧ artail b (Real.sqrt X * (Real.log X)^2) p)
    ≤ C*X/(Real.log X)^5 := by
  classical
  intro b hb
  let y := 2*b.natAbs
  have h : 1 < b.natAbs := by exact_mod_cast (Int.natCast_natAbs b ▸ hb : 1 < (b.natAbs : ℤ))
  have hy : 1 < (y : ℝ) := by exact_mod_cast (show 1 < y by unfold y; omega)
  refine ⟨2 * Real.log y,mul_pos (by norm_num) (Real.log_pos hy),?_⟩
  intro X hX
  let m := ⌊Real.sqrt X / (Real.log X)^2⌋₊
  let s := (range (X+1)).filter fun p => p.Prime ∧ artail b (Real.sqrt X * (Real.log X)^2) p
  have hh (p : ℕ) (hp : p ∈ s) :
      (p.Prime ∧ 1 ≤ arord b p ∧ arord b p ≤ m) ∧ Real.sqrt X ≤ (p : ℝ) := by
    obtain ⟨hle,hpr,ht⟩ := mem_filter.mp hp
    have hq := arSmall hX hpr (Nat.le_of_lt_succ (mem_range.mp hle)) ht
    exact ⟨⟨hpr,hq.1⟩,hq.2⟩
  have hx : 1 < (X : ℝ) := by exact_mod_cast (show 1 < X by omega)
  rw [arcEq]
  apply arCounting hx hy (m := m) (Nat.floor_le (by positivity)) s
    (fun p hp => (hh p hp).2)
  rw [← Nat.cast_prod (R := ℝ) (fun p : ℕ => p) s]
  exact_mod_cast arProduct hb m s (fun p hp => (hh p hp).1)

private lemma arPspec {X p : ℕ} (h : p ∈ arP X) :
    p.Prime ∧ p ≤ X ∧ X < 2*p := by
  classical
  obtain ⟨h1,h2⟩ := mem_filter.mp h
  simp only [arFI, mem_filter, mem_range] at h1
  exact ⟨h1.2.1,Nat.le_of_lt_succ h1.1,h2⟩

private lemma arcCover (s : Finset ℕ) (f g h : ℕ → Prop)
    (hsub : ∀ p ∈ s, f p → g p ∨ h p) :
    arcount s f ≤ arcount s g + arcount s h := by
  classical
  rw [arcEq,arcEq,arcEq,← Nat.cast_add,Nat.cast_le]
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro p hp
  obtain ⟨hp,hf⟩ := mem_filter.mp hp
  exact mem_union.mpr ((hsub p hp hf).imp (fun a => mem_filter.mpr ⟨hp,a⟩)
    (fun a => mem_filter.mpr ⟨hp,a⟩))

private lemma arcAll (s : Finset ℕ) (f : ℕ → Prop) : arcount s f ≤ s.card := by
  classical
  rw [arcEq]
  exact Nat.cast_le.mpr (card_filter_le _ _)

private lemma arUNonneg (X : ℕ) : 0 ≤ arU X := by unfold arU; positivity

private lemma arGrow : Tendsto arU atTop atTop := by
  have ht : Tendsto (fun X : ℕ => Real.log X ^ 2 / (X:ℝ)) atTop (nhds 0) := by
    simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2
      one_ne_zero).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  refine tendsto_atTop.2 fun r => ?_
  filter_upwards [ht.eventually (gt_mem_nhds (show 0 < 1/(|r|+1) by positivity)),
    eventually_ge_atTop (2:ℕ)] with X hl hx
  have hX : 1 < (X : ℝ) := by exact_mod_cast (by omega : 1 < X)
  have hp := Real.log_pos hX
  have hx0 : 0 < (X:ℝ) := by linarith
  rw [div_lt_div_iff₀ hx0 (by positivity),one_mul] at hl
  apply le_trans (show r ≤ |r|+1 by linarith [le_abs_self r])
  rw [arU,le_div_iff₀ (by positivity),mul_comm]
  exact hl.le

private lemma arGetLarge {u C : ℝ} (hu : 0 < u) (hC : 0 < C) (A : ℕ) :
    ∃ B : ℕ, A ≤ B ∧ C/B < u/Real.log B := by
  have ht : Tendsto (fun B : ℕ => Real.log B / (B:ℝ)) atTop (nhds 0) := by
    simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1
      one_ne_zero).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨B,h₁,h₂,h₃⟩ := ((eventually_ge_atTop A).and ((eventually_ge_atTop (2:ℕ)).and
    (ht.eventually (gt_mem_nhds (show 0 < u/C by positivity))))).exists
  have h : 1 < (B : ℝ) := by exact_mod_cast (by omega : 1 < B)
  have hb : 0 < (B:ℝ) := by linarith
  rw [div_lt_div_iff₀ hb hC] at h₃
  refine ⟨B,h₁,?_⟩
  rw [div_lt_div_iff₀ hb (Real.log_pos h),mul_comm C]
  exact h₃

private lemma arLower {g : ℕ → ℕ → ℝ} (hg : (∀ M a, aradm M a → 0 < g M a ∧
    ∀ A : ℕ, 2 ≤ A → M.primeFactors ⊆ Finset.range (A+1) →
    ∀ B : ℕ, A ≤ B → ∀ᶠ X in Filter.atTop,
      g M a * (∏ q ∈ (Finset.Ioc A B).filter Nat.Prime, (1-g q 1)) * arU X ≤
        arcount (arP X) (fun p => Nat.ModEq M p a ∧ aravoid A B p))) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X in atTop, c * arU X ≤ (arP X).card := by
  obtain ⟨h,hg'⟩ := hg 4 1 (by unfold aradm; decide)
  refine ⟨g 4 1,h,?_⟩
  have he := hg' 2 (by decide) (by
    rw [show 4 = 2^2 by rfl, Nat.primeFactors_prime_pow (by decide) Nat.prime_two]
    decide) 2 le_rfl
  filter_upwards [he] with X hx
  simpa using hx.trans (arcAll _ _)

private lemma arPrimitive {g : ℕ → ℕ → ℝ} {b : ℤ}
    (hg : (∀ M a, aradm M a → 0 < g M a ∧
    ∀ A : ℕ, 2 ≤ A → M.primeFactors ⊆ Finset.range (A+1) →
    ∀ B : ℕ, A ≤ B → ∀ᶠ X in Filter.atTop,
      g M a * (∏ q ∈ (Finset.Ioc A B).filter Nat.Prime, (1-g q 1)) * arU X ≤
        arcount (arP X) (fun p => Nat.ModEq M p a ∧ aravoid A B p))) (hd : (∀ A : ℕ, 2 ≤ A → ∃ d : ℝ, 0 < d ∧ ∀ B : ℕ, A ≤ B →
    d / Real.log B ≤ ∏ q ∈ (Finset.Ioc A B).filter Nat.Prime, (1-g q 1))) (ht : (∃ C : ℝ, 0 < C ∧ ∀ B : ℕ, 2*b.natAbs+3 ≤ B → ∀ᶠ X in Filter.atTop,
    arcount (arP X) (artail b B) ≤ C/B * arU X)) :
    ¬ IsSquare |b| → ∃ c : ℝ, 0 < c ∧ ∀ᶠ X in Filter.atTop,
    c * arU X ≤ arcount (arP X) (fun p => arunitB b p ∧ arord b p = p-1) := by
  intro hb
  let A := 2*b.natAbs+3
  have hA : 2 ≤ A := by unfold A; omega
  obtain ⟨M,a,ha,hs,_,_,hk⟩ := arFirst b A hb le_rfl
  obtain ⟨hga,hprog⟩ := hg M a ha
  obtain ⟨d,hpos,hprod⟩ := hd A hA
  obtain ⟨C,hC,hbig⟩ := ht
  obtain ⟨B,hB,hlt⟩ := arGetLarge (mul_pos hga hpos) hC A
  refine ⟨g M a * d / Real.log B - C/B, sub_pos.mpr hlt, ?_⟩
  filter_upwards [hprog A hA hs B hB,hbig B hB,eventually_ge_atTop (4:ℕ)] with X h1 h2 h4
  have h3 : arcount (arP X) (fun p => Nat.ModEq M p a ∧ aravoid A B p) ≤
      arcount (arP X) (fun p => arunitB b p ∧ arord b p = p-1) + arcount (arP X) (artail b B) := by
    apply arcCover
    rintro p hp ⟨hm,hav⟩
    obtain ⟨hpr,_,hx⟩ := arPspec hp
    let h : Fact p.Prime := ⟨hpr⟩
    have hgt : 2 < p := by omega
    obtain ⟨hu,_,hno⟩ := hk p hgt hm
    have he : arord b p * aridx b p = p-1 := (arOrder hgt.le hu).2
    by_cases hi : aridx b p = 1
    · rw [hi,mul_one] at he
      exact Or.inl ⟨hu,he⟩
    obtain ⟨q,hq,hqd⟩ := Nat.exists_prime_and_dvd hi
    have hqa : A < q := lt_of_not_ge fun e => hno q hq e hqd
    have hqb : B < q := by
      by_contra! e
      apply hav q hq hqa e
      apply Nat.ModEq.symm
      rw [Nat.modEq_iff_dvd' (by omega : 1 ≤ p),← he]
      exact dvd_mul_of_dvd_right hqd _
    exact Or.inr ⟨hu,q,hq,by exact_mod_cast hqb,hqd⟩
  have h5 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hprod B hB) hga.le)
    (arUNonneg X)
  rw [← mul_div_assoc] at h5
  rw [sub_mul]
  linarith only [h5,h1,h2,h3]

private lemma arBound {B j n : ℕ} (hn : n ≠ 0)
    (hn1 : ∀ q : ℕ, q.Prime → B < q → ¬q ∣ n)
    (hn2 : ∀ q ∈ (range (B+1)).filter Nat.Prime, ¬q^j ∣ n) :
    n ≤ ∏ q ∈ (range (B+1)).filter Nat.Prime, q^j := by
  have sub : n.primeFactors ⊆ (range (B+1)).filter Nat.Prime := by
    intro q hq
    obtain ⟨hp,hd⟩ := (Nat.mem_primeFactors_of_ne_zero hn).mp hq
    exact mem_filter.mpr ⟨mem_range.mpr (by
      have : ¬B < q := fun h => hn1 q hp h hd
      omega),hp⟩
  calc
    n = ∏ q ∈ n.primeFactors, q ^ n.factorization q :=
      Nat.prod_primeFactors_pow_factorization hn
    _ ≤ ∏ q ∈ n.primeFactors, q ^ j := by
      refine prod_le_prod fun q hq => ?_
      have hp := Nat.prime_of_mem_primeFactors hq
      exact Nat.pow_le_pow_right hp.pos (le_of_not_ge (fun h =>
        hn2 q (sub hq) ((hp.pow_dvd_iff_le_factorization hn).mpr h)))
    _ ≤ _ := prod_le_prod_of_subset_of_one_le sub fun q hq _ =>
      Nat.one_le_pow _ _ (mem_filter.mp hq).2.pos

private noncomputable def arGood (b : ℤ) (ψ : ℕ → ℝ) (p : ℕ) :=
  arunitB b p ∧ ((p:ℝ)-1)/ψ p < arord b p

private lemma arBigOrder {b : ℤ} {ψ : ℕ → ℝ} {p B j : ℕ} (hp : p.Prime) (hu : arunitB b p)
    (hψ : ((∏ q ∈ (range (B+1)).filter Nat.Prime, q^j : ℕ) : ℝ) < ψ p)
    (ht : ¬artail b B p)
    (hs : ∀ q ∈ (range (B+1)).filter Nat.Prime, ¬q^j ∣ aridx b p) :
    arGood b ψ p := by
  let h : Fact p.Prime := ⟨hp⟩
  have he : arord b p * aridx b p = p-1 := (arOrder hp.two_le hu).2
  have hi : aridx b p ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at he
    have := hp.two_le
    omega
  have hlt : (aridx b p : ℝ) < ψ p := by
    refine lt_of_le_of_lt (Nat.cast_le.mpr (arBound hi ?_ hs)) hψ
    exact fun q hq hgt hdiv => ht ⟨hu,q,hq,by exact_mod_cast hgt,hdiv⟩
  have he' : (arord b p : ℝ) * aridx b p = (p:ℝ)-1 := by
    rw [← Nat.cast_mul,he,Nat.cast_sub hp.one_lt.le,Nat.cast_one]
  refine ⟨hu,?_⟩
  rw [div_lt_iff₀ (lt_of_le_of_lt (Nat.cast_nonneg _) hlt),← he']
  exact mul_lt_mul_of_pos_left hlt (Nat.cast_pos.mpr (arOrder hp.two_le hu).1)

private lemma arcMany (s t : Finset ℕ) (f g : ℕ → Prop) (h : ℕ → ℕ → Prop)
    (hsub : ∀ p ∈ s, f p → g p ∨ ∃ q ∈ t, h q p) :
    arcount s f ≤ arcount s g + ∑ q ∈ t, arcount s (h q) := by
  classical
  refine le_trans (arcCover _ _ _ _ hsub) (add_le_add le_rfl ?_)
  simp_rw [arcEq]
  rw [← Nat.cast_sum,Nat.cast_le]
  refine le_trans (card_le_card ?_) card_biUnion_le
  intro p hp
  obtain ⟨hp,q,hq,hp'⟩ := mem_filter.mp hp
  exact mem_biUnion.mpr ⟨q,hq,mem_filter.mpr ⟨hp,hp'⟩⟩

private lemma arExcess {b : ℤ} {ψ : ℕ → ℝ} {B j X : ℕ}
    (hb : 1 < |b|) (hX : 2*b.natAbs ≤ X)
    (hψ : ∀ p ∈ arP X, ((∏ q ∈ (range (B+1)).filter Nat.Prime, q^j : ℕ) : ℝ) < ψ p) :
    arcount (arP X) (fun p => ¬arGood b ψ p) ≤ arcount (arP X) (artail b B) +
    ∑ q ∈ (range (B+1)).filter Nat.Prime,
      arcount (arP X) (fun p => arunitB b p ∧ q^j ∣ aridx b p) := by
  refine arcMany _ _ _ _ (fun q p => arunitB b p ∧ q^j ∣ aridx b p) ?_
  intro p hp hf
  obtain ⟨hpr,_,hpx⟩ := arPspec hp
  have hu : arunitB b p := by
    intro hd
    have hn : 1 < b.natAbs := by exact_mod_cast (Int.natCast_natAbs b ▸ hb : 1 < (b.natAbs : ℤ))
    have hdiv : p ∣ b.natAbs := by
      simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hd
    have := Nat.le_of_dvd (by omega : 0 < b.natAbs) hdiv
    omega
  by_contra! h
  exact hf (arBigOrder hpr hu (hψ p hp) h.1 (fun q hq => h.2 q hq hu))

-- Bound the index off the union of a large-prime tail and a finite list of prime powers.
private lemma arBlock {b : ℤ} (hb : 1 < |b|)
    (ht : (∃ C : ℝ, 0 < C ∧ ∀ B : ℕ, 2*b.natAbs+3 ≤ B → ∀ᶠ X in Filter.atTop,
    arcount (arP X) (artail b B) ≤ C/B * arU X))
    (hpow : (∀ B : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in Filter.atTop, ∀ᶠ X in Filter.atTop,
     (∑ q ∈ (Finset.range (B+1)).filter Nat.Prime,
       arcount (arP X) (fun p => arunitB b p ∧ q^j ∣ aridx b p)) ≤ ε * arU X))
    {ψ : ℕ → ℝ} (hψ : Tendsto ψ atTop atTop)
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ X in atTop, arcount (arP X) (fun p => ¬arGood b ψ p) ≤ δ * arU X := by
  obtain ⟨C,hC,ht⟩ := ht
  obtain ⟨B,hB,hB'⟩ := ((eventually_ge_atTop (2*b.natAbs+3)).and
    ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (C/(δ/2)))).exists
  have hB0 : (0:ℝ) < B := by exact_mod_cast (by omega : 0 < B)
  have hc : C/B ≤ δ/2 := by
    rw [div_le_iff₀ hB0,mul_comm]
    exact ((div_lt_iff₀ (by positivity : 0 < δ/2)).mp hB').le
  obtain ⟨j,hj⟩ := (hpow B (δ/2) (by positivity)).exists
  let K := ∏ q ∈ (range (B+1)).filter Nat.Prime, q^j
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hψ.eventually_gt_atTop K)
  filter_upwards [ht B hB,hj,eventually_ge_atTop (2*b.natAbs),
    eventually_ge_atTop (2*N)] with X h1 h2 h3 h4
  have he := arExcess (B := B) (j := j) hb h3 (ψ := ψ) (fun p hp =>
    hN p (by have := (arPspec hp).2.2; omega))
  refine he.trans ((add_le_add (h1.trans (mul_le_mul_of_nonneg_right hc (arUNonneg X))) h2).trans ?_)
  exact le_of_eq (by ring)

private lemma arSplit (X : ℕ) (f : ℕ → Prop) :
    arcount (arFI X) f = arcount (arFI (X/2)) f + arcount (arP X) f ∧
    ((arFI X).card : ℝ) = (arFI (X/2)).card + ((arP X).card : ℝ) := by
  classical
  have e : arFI X = arFI (X/2) ∪ arP X := by
    ext p
    simp only [arP,arFI,mem_union,mem_filter,mem_range]
    constructor
    · rintro ⟨h,hp⟩
      by_cases h2 : X < 2*p
      · exact Or.inr ⟨⟨h,hp⟩,h2⟩
      exact Or.inl ⟨by omega,hp⟩
    · rintro (⟨h,hp⟩|⟨h,_⟩)
      · exact ⟨by omega,hp⟩
      · exact h
  have d : Disjoint (arFI (X/2)) (arP X) := by
    apply disjoint_left.2
    intro p h h'
    have := (arPspec h').2.2
    simp only [arFI,mem_filter,mem_range] at h
    omega
  constructor
  · rw [arcEq,arcEq,arcEq,e,filter_union,card_union_of_disjoint
      (d.mono (filter_subset _ _) (filter_subset _ _)),Nat.cast_add]
  · rw [e,card_union_of_disjoint d,Nat.cast_add]

-- Each block contributes a small fraction of its own population.
private lemma arSum {f : ℕ → Prop} {ε : ℝ} (hε : 0 < ε)
    (h : ∀ᶠ X in atTop, arcount (arP X) f ≤ ε * (arP X).card) :
    ∃ K : ℝ, ∀ X : ℕ, arcount (arFI X) f ≤ K + ε * (arFI X).card := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  refine ⟨(N:ℝ)+1, ?_⟩
  intro X
  induction X using Nat.strong_induction_on with
  | ind X ih =>
    by_cases hs : X ≤ N
    · have hm : (arFI X).card ≤ N+1 := by
        have hsub : arFI X ⊆ range (N+1) := by
          intro p hp
          simp only [arFI,mem_filter,mem_range] at hp
          exact mem_range.mpr (by omega)
        simpa using card_le_card hsub
      refine (arcAll _ _).trans (le_add_of_le_of_nonneg ?_ (by positivity))
      exact_mod_cast hm
    obtain ⟨e,hcard⟩ := arSplit X f
    rw [e,hcard,mul_add,← add_assoc]
    exact add_le_add (ih (X/2) (by omega)) (hN X (by omega))

private lemma arDensity (f : ℕ → Prop)
    (lower : ∃ c : ℝ, 0 < c ∧ ∀ᶠ X in atTop, c * arU X ≤ (arP X).card)
    (bad : ∀ δ : ℝ, 0 < δ → ∀ᶠ X in atTop,
      arcount (arP X) (fun p => ¬ f p) ≤ δ * arU X) :
    Tendsto (fun X => arcount (arFI X) f / (arFI X).card) atTop (nhds 1) := by
  classical
  obtain ⟨c,hc,hc'⟩ := lower
  have htop : Tendsto (fun X => ((arFI X).card : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ (arGrow.const_mul_atTop hc)
    filter_upwards [hc'] with X hx
    exact hx.trans (Nat.cast_le.mpr (card_le_card (filter_subset _ _)))
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hbad : ∀ᶠ X in atTop,
      arcount (arP X) (fun p => ¬ f p) ≤ ε/2 * (arP X).card := by
    filter_upwards [hc',bad (ε/2*c) (by positivity)] with X hl hh
    rw [mul_assoc] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left hl (by positivity))
  obtain ⟨K,hK⟩ := arSum (by positivity : 0 < ε/2) hbad
  filter_upwards [htop.eventually_gt_atTop 0,htop.eventually_gt_atTop (K/(ε/2))] with X hX hX'
  have hsum : arcount (arFI X) f + arcount (arFI X) (fun p => ¬ f p) = (arFI X).card := by
    rw [arcEq,arcEq,← Nat.cast_add,card_filter_add_card_filter_not]
  rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr
    ((div_le_one hX).mpr (arcAll _ _))),neg_sub,sub_lt_comm,lt_div_iff₀ hX]
  rw [div_lt_iff₀ (by positivity : 0 < ε/2)] at hX'
  linarith [hK X]

private lemma arThird : ∀ (g : ℕ → ℕ → ℝ) (b : ℤ), 1 < |b| →
  (∀ M a, aradm M a → 0 < g M a ∧
    ∀ A : ℕ, 2 ≤ A → M.primeFactors ⊆ Finset.range (A+1) →
    ∀ B : ℕ, A ≤ B → ∀ᶠ X in Filter.atTop,
      g M a * (∏ q ∈ (Finset.Ioc A B).filter Nat.Prime, (1-g q 1)) * arU X ≤
        arcount (arP X) (fun p => Nat.ModEq M p a ∧ aravoid A B p)) →
  (∀ A : ℕ, 2 ≤ A → ∃ d : ℝ, 0 < d ∧ ∀ B : ℕ, A ≤ B →
    d / Real.log B ≤ ∏ q ∈ (Finset.Ioc A B).filter Nat.Prime, (1-g q 1)) →
  (∃ C : ℝ, 0 < C ∧ ∀ B : ℕ, 2*b.natAbs+3 ≤ B → ∀ᶠ X in Filter.atTop,
    arcount (arP X) (artail b B) ≤ C/B * arU X) →
  (¬ IsSquare |b| → ∃ c : ℝ, 0 < c ∧ ∀ᶠ X in Filter.atTop,
    c * arU X ≤ arcount (arP X) (fun p => arunitB b p ∧ arord b p = p-1)) ∧
  ((∀ B : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in Filter.atTop, ∀ᶠ X in Filter.atTop,
     (∑ q ∈ (Finset.range (B+1)).filter Nat.Prime,
       arcount (arP X) (fun p => arunitB b p ∧ q^j ∣ aridx b p)) ≤ ε * arU X) →
    ∀ ψ : ℕ → ℝ, Filter.Tendsto ψ Filter.atTop Filter.atTop →
      Filter.Tendsto (fun X => arcount (arFI X) (fun p => arunitB b p ∧
        ((p : ℝ)-1)/ψ p < arord b p) / (arFI X).card) Filter.atTop (nhds 1)) := by
  intro g b hb hg hd ht
  refine ⟨arPrimitive hg hd ht,?_⟩
  intro hpow ψ hψ
  exact arDensity (arGood b ψ) (arLower hg) (arBlock hb ht hpow hψ)

set_option maxHeartbeats 1000000 in
theorem Conjectures.QuadraticPrimes.FiSingleBaseArtinAssembly : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
let FI := fun X : ℕ => (Finset.range (X+1)).filter (fun p : ℕ =>
  p.Prime ∧ ∃ (l : ℕ) (m : ℤ), l.Prime ∧ (p : ℤ) = (l : ℤ)^2 + m^2)
let P := fun X => (FI X).filter (fun p => X < 2*p)
let U := fun X : ℕ => (X : ℝ) / (Real.log X)^2
let count := fun (S : Finset ℕ) (F : ℕ → Prop) => ((S.filter F).card : ℝ)
let ord := fun (b : ℤ) (p : ℕ) => orderOf (b : ZMod p)
let idx := fun (b : ℤ) (p : ℕ) => (p-1) / ord b p
let unitB := fun (b : ℤ) (p : ℕ) => ¬ (p : ℤ) ∣ b
let avoid := fun (A B p : ℕ) => ∀ q : ℕ, q.Prime → A < q → q ≤ B → ¬ Nat.ModEq q p 1
let adm := fun (M a : ℕ) => 4 ≤ M ∧ 4 ∣ M ∧ Nat.Coprime a M ∧ Nat.ModEq 4 a 1
let tail := fun (b : ℤ) (T : ℝ) p => unitB b p ∧ ∃ q : ℕ, q.Prime ∧ T < q ∧ q ∣ idx b p
(∀ (b : ℤ) (B : ℕ), ¬ IsSquare |b| → 2*b.natAbs+3 ≤ B →
  ∃ M a : ℕ, adm M a ∧ M.primeFactors ⊆ Finset.range (B+1) ∧ (∀ q : ℕ, q.Prime → 2 < q → q ≤ B → q ∣ M) ∧ avoid 2 B a ∧
    ∀ (p : ℕ) [Fact p.Prime], 2 < p → Nat.ModEq M p a →
      unitB b p ∧ legendreSym p b = -1 ∧ ∀ q : ℕ, q.Prime → q ≤ B → ¬ q ∣ idx b p) ∧
(∀ b : ℤ, 1 < |b| → ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 16 ≤ X →
  count (Finset.range (X+1)) (fun p => p.Prime ∧ tail b (Real.sqrt X * (Real.log X)^2) p)
    ≤ C*X/(Real.log X)^5) ∧
(∀ (g : ℕ → ℕ → ℝ) (b : ℤ), 1 < |b| →
  (∀ M a, adm M a → 0 < g M a ∧
    ∀ A : ℕ, 2 ≤ A → M.primeFactors ⊆ Finset.range (A+1) →
    ∀ B : ℕ, A ≤ B → ∀ᶠ X in Filter.atTop,
      g M a * (∏ q ∈ (Finset.Ioc A B).filter Nat.Prime, (1-g q 1)) * U X ≤
        count (P X) (fun p => Nat.ModEq M p a ∧ avoid A B p)) →
  (∀ A : ℕ, 2 ≤ A → ∃ d : ℝ, 0 < d ∧ ∀ B : ℕ, A ≤ B →
    d / Real.log B ≤ ∏ q ∈ (Finset.Ioc A B).filter Nat.Prime, (1-g q 1)) →
  (∃ C : ℝ, 0 < C ∧ ∀ B : ℕ, 2*b.natAbs+3 ≤ B → ∀ᶠ X in Filter.atTop,
    count (P X) (tail b B) ≤ C/B * U X) →
  (¬ IsSquare |b| → ∃ c : ℝ, 0 < c ∧ ∀ᶠ X in Filter.atTop,
    c * U X ≤ count (P X) (fun p => unitB b p ∧ ord b p = p-1)) ∧
  ((∀ B : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in Filter.atTop, ∀ᶠ X in Filter.atTop,
     (∑ q ∈ (Finset.range (B+1)).filter Nat.Prime,
       count (P X) (fun p => unitB b p ∧ q^j ∣ idx b p)) ≤ ε * U X) →
    ∀ ψ : ℕ → ℝ, Filter.Tendsto ψ Filter.atTop Filter.atTop →
      Filter.Tendsto (fun X => count (FI X) (fun p => unitB b p ∧
        ((p : ℝ)-1)/ψ p < ord b p) / (FI X).card) Filter.atTop (nhds 1)))) := by
  refine ⟨arFirst,arSecond,?_⟩
  have e : Nat.decidablePrime = (fun p => Classical.propDecidable (Nat.Prime p)) :=
    Subsingleton.elim _ _
  have h := arThird
  rw [e] at h
  have eP : arP = fun X => @Finset.filter ℕ (fun p => X < 2*p)
      (fun p => Classical.propDecidable _) (arFI X) := by
    funext X
    ext p
    simp [arP]
  rw [eP] at h
  exact h
