import Mathlib

namespace Conjectures.OddPerfect.RepairCyclotomicUnitClassCountAux

/-- Number of roots of z^2+z+1 in ZMod n. -/
noncomputable def N (n : ℕ) : ℕ := Nat.card {x : ZMod n // x ^ 2 + x + 1 = 0}

/-- Local root count at a prime. -/
def h (p : ℕ) : ℕ := if HMod.hMod p 3 = 2 then 0 else if p = 3 then 1 else 2

lemma N_mul {m n : ℕ} (hmn : m.Coprime n) : N (m * n) = N m * N n := by
  unfold N
  set e := ZMod.chineseRemainder hmn
  have he : ∀ x : ZMod (m * n), e (x ^ 2 + x + 1) = (e x) ^ 2 + e x + 1 := by
    intro x; simp
  have e1 : {x : ZMod (m * n) // x ^ 2 + x + 1 = 0} ≃
      {y : ZMod m × ZMod n // y ^ 2 + y + 1 = 0} :=
    e.toEquiv.subtypeEquiv (fun x => by
      change _ ↔ (e x) ^ 2 + e x + 1 = 0
      rw [← he, map_eq_zero_iff _ e.injective])
  have e2 : {y : ZMod m × ZMod n // y ^ 2 + y + 1 = 0} ≃
      {a : ZMod m // a ^ 2 + a + 1 = 0} × {b : ZMod n // b ^ 2 + b + 1 = 0} :=
    (Equiv.subtypeEquivRight (fun y => by simp [Prod.ext_iff])).trans
      Equiv.subtypeProdEquivProd
  rw [Nat.card_congr (e1.trans e2), Nat.card_prod]

lemma N_one : N 1 = 1 := by
  unfold N
  rw [Nat.card_eq_fintype_card]
  decide

lemma N_three : N 3 = 1 := by
  unfold N
  rw [Nat.card_eq_fintype_card]
  decide

lemma N_prime {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) :
    N p = if 3 ∣ p - 1 then 2 else 0 := by
  have := Fact.mk hp
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h3 : (3 : ZMod p) ≠ 0 := by
    intro h0
    have : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).1 (by exact_mod_cast h0)
    rcases (Nat.dvd_prime Nat.prime_three).1 this with h1 | h1
    · exact hp.one_lt.ne' h1
    · exact hp3 h1
  have hkey : ∀ x : ZMod p, x ^ 2 + x + 1 = 0 ↔ x ^ 3 = 1 ∧ x ≠ 1 := by
    intro x
    constructor
    · intro hx
      refine ⟨by linear_combination (x - 1) * hx, ?_⟩
      intro h1
      apply h3
      rw [← hx, h1]
      norm_num
    · rintro ⟨hx3, hx1⟩
      have : (x - 1) * (x ^ 2 + x + 1) = 0 := by linear_combination hx3
      rcases mul_eq_zero.1 this with h | h
      · exact absurd (sub_eq_zero.1 h) hx1
      · exact h
  have hord : ∀ u : (ZMod p)ˣ,
      orderOf u = 3 ↔ (u : ZMod p) ^ 2 + (u : ZMod p) + 1 = 0 := by
    intro u
    rw [hkey]
    constructor
    · intro hu
      refine ⟨?_, ?_⟩
      · have := pow_orderOf_eq_one u
        rw [hu] at this
        have := congrArg Units.val this
        simpa using this
      · intro h1
        have : u = 1 := Units.ext (by simpa using h1)
        rw [this, orderOf_one] at hu
        norm_num at hu
    · rintro ⟨h1, h2⟩
      apply orderOf_eq_prime
      · ext
        simpa using h1
      · intro hu
        apply h2
        rw [hu]
        rfl
  have hne : ∀ x : ZMod p, x ^ 2 + x + 1 = 0 → x ≠ 0 := by
    intro x hx h0
    rw [h0] at hx
    simp at hx
  have e : {x : ZMod p // x ^ 2 + x + 1 = 0} ≃ {u : (ZMod p)ˣ // orderOf u = 3} :=
    { toFun := fun x => ⟨Units.mk0 x.1 (hne x.1 x.2), (hord _).2 (by simpa using x.2)⟩
      invFun := fun u => ⟨(u.1 : ZMod p), (hord u.1).1 u.2⟩
      left_inv := fun x => Subtype.ext rfl
      right_inv := fun u => Subtype.ext (Units.ext rfl) }
  unfold N
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]
  split_ifs with hd
  · rw [IsCyclic.card_orderOf_eq_totient (by rw [ZMod.card_units p]; exact hd),
      Nat.totient_prime Nat.prime_three]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro u _ hu
    apply hd
    have := orderOf_dvd_card (x := u)
    rw [hu, ZMod.card_units p] at this
    exact this

lemma N_eq_h {p : ℕ} (hp : p.Prime) : N p = h p := by
  unfold h
  by_cases hp3 : p = 3
  · subst hp3
    rw [N_three]
    decide
  · rw [N_prime hp hp3, if_neg hp3]
    have h0 : ¬ 3 ∣ p := fun hd =>
      hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 hd).symm
    have h1 := hp.one_lt
    by_cases hd : 3 ∣ p - 1
    · rw [if_pos hd, if_neg (by omega)]
    · rw [if_neg hd, if_pos (by omega)]

lemma N_eq_prod : ∀ R : ℕ, 0 < R → Squarefree R → N R = ∏ p ∈ R.primeFactors, h p := by
  intro R
  induction R using Nat.strong_induction_on with
  | _ R ih =>
    intro hR hsq
    by_cases hR1 : R = 1
    · subst hR1
      simp [N_one]
    · have hp : R.minFac.Prime := Nat.minFac_prime hR1
      set p := R.minFac with hpdef
      set m := R / p with hmdef
      have hRpm : R = p * m := (Nat.mul_div_cancel' (Nat.minFac_dvd R)).symm
      have hm0 : 0 < m := by
        rcases Nat.eq_zero_or_pos m with h0 | h0
        · rw [h0, mul_zero] at hRpm; omega
        · exact h0
      have hpm : ¬ p ∣ m := by
        intro hd
        obtain ⟨k, hk⟩ := hd
        have : p * p ∣ R := ⟨k, by rw [hRpm, hk, mul_assoc]⟩
        exact hp.one_lt.ne' (Nat.isUnit_iff.1 (hsq p this))
      have hcop : p.Coprime m := (Nat.Prime.coprime_iff_not_dvd hp).2 hpm
      have hmsq : Squarefree m := by
        rw [hRpm] at hsq
        exact Squarefree.of_mul_right hsq
      have hmlt : m < R := by
        rw [hRpm]
        exact lt_mul_left hm0 hp.one_lt
      rw [hRpm, N_mul hcop, ih m hmlt hm0 hmsq, N_eq_h hp,
        Nat.Coprime.primeFactors_mul hcop, Finset.prod_union hcop.disjoint_primeFactors,
        hp.primeFactors, Finset.prod_singleton]

lemma rhs_eq_prod (R : ℕ) :
    (if ∃ q ∈ R.primeFactors, HMod.hMod q 3 = 2 then 0 else 2 ^ (R.primeFactors.erase 3).card) =
      ∏ p ∈ R.primeFactors, h p := by
  split_ifs with hex
  · obtain ⟨q, hq, hq2⟩ := hex
    symm
    apply Finset.prod_eq_zero hq
    simp [h, hq2]
  · push_neg at hex
    rw [Finset.prod_congr rfl (g := fun p => if p = 3 then 1 else 2)
      (fun p hp => by simp [h, hex p hp])]
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const, Finset.filter_ne']

lemma card_eq_N (R : ℕ) (hR : 0 < R) :
    ((Finset.range R).filter (fun z => z.Coprime R ∧ R ∣ z ^ 2 + z + 1)).card = N R := by
  have : NeZero R := ⟨hR.ne'⟩
  unfold N
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hcast : ∀ z : ℕ, R ∣ z ^ 2 + z + 1 ↔ (z : ZMod R) ^ 2 + (z : ZMod R) + 1 = 0 := by
    intro z
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rfl
  apply Finset.card_nbij' (fun z : ℕ => (z : ZMod R)) (fun x : ZMod R => x.val)
  · intro z hz
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hz
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
    exact (hcast z).1 hz.2.2
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hx
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq]
    have hdvd : R ∣ x.val ^ 2 + x.val + 1 := by
      rw [hcast, ZMod.natCast_zmod_val]
      exact hx
    refine ⟨ZMod.val_lt x, ?_, hdvd⟩
    set v := x.val
    have hg1 : Nat.gcd v R ∣ v ^ 2 + v + 1 := (Nat.gcd_dvd_right v R).trans hdvd
    have hg2 : Nat.gcd v R ∣ v ^ 2 + v := by
      have : v ^ 2 + v = v * (v + 1) := by ring
      rw [this]
      exact (Nat.gcd_dvd_left v R).mul_right _
    exact Nat.dvd_one.1 ((Nat.dvd_add_right hg2).1 hg1)
  · intro z hz
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hz
    exact ZMod.val_cast_of_lt hz.1
  · intro x _
    exact ZMod.natCast_zmod_val x

end Conjectures.OddPerfect.RepairCyclotomicUnitClassCountAux

open Conjectures.OddPerfect.RepairCyclotomicUnitClassCountAux in
theorem Conjectures.OddPerfect.RepairCyclotomicUnitClassCount : (by
  classical
  exact
    ∀ R : ℕ, 0<R → Squarefree R →
        ((Finset.range R).filter (fun z => z.Coprime R ∧ R ∣ z^2+z+1)).card =
          (if ∃ q ∈ R.primeFactors, HMod.hMod q 3 = 2 then 0 else 2^(R.primeFactors.erase 3).card)) := by
  intro R hR hsq
  rw [card_eq_N R hR, N_eq_prod R hR hsq]
  exact (rhs_eq_prod R).symm
