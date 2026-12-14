import Mathlib
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.BasicSetup

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators

/-!
# Congruence Density for `a^2 + b^4 = 0 (mod d)`

Defines the multiplicative root count `rho d = #{x in [0, d-1] : x^2 + 1 = 0 (mod d)}`,
its shifted version `rhoShift c d`, the local sieve density `gDensity d`, and elementary
interval counting bounds for congruence classes modulo odd `d`.
-/

/-- Number of solutions `x in [0, d-1]` to `x^2 + 1 = 0 (mod d)`. -/
def rho (d : ℕ) : ℕ :=
  ((Finset.range d).filter (fun x => (x ^ 2 + 1) % d = 0)).card

/-- Number of solutions `x in [0, d-1]` to `x^2 + c^2 = 0 (mod d)`. -/
def rhoShift (c d : ℕ) : ℕ :=
  ((Finset.range d).filter (fun x => (x ^ 2 + c ^ 2) % d = 0)).card

/-- Number of integers `a in [1, M]` satisfying `a^2 + c^2 = 0 (mod d)`. -/
def countCong (c d M : ℕ) : ℕ :=
  ((Finset.Icc 1 M).filter (fun a => d ∣ a ^ 2 + c ^ 2)).card

/-- Number of odd integers `a in [1, M]` with a given parity `par in {0, 1}` satisfying `a^2 + c^2 = 0 (mod d)`. -/
def countParityCong (par c d M : ℕ) : ℕ :=
  ((Finset.Icc 1 M).filter (fun a => a % 2 = par % 2 ∧ d ∣ a ^ 2 + c ^ 2)).card

lemma rho_zero : rho 0 = 0 := by
  simp [rho]

lemma rho_one : rho 1 = 1 := by
  decide

/-- When `gcd(c, d) = 1`, `x^2 + c^2 = 0 (mod d)` has the same number of roots as `x^2 + 1 = 0 (mod d)`. -/
theorem rhoShift_eq_rho_of_coprime {c d : ℕ} (hcop : Nat.Coprime c d) :
    rhoShift c d = rho d := by
  by_cases hd : d = 0
  · subst hd; simp [rhoShift, rho]
  have : NeZero d := ⟨hd⟩
  unfold rhoShift rho
  let u : (ZMod d)ˣ := ZMod.unitOfCoprime c hcop
  have hu : (u : ZMod d) = (c : ZMod d) := ZMod.coe_unitOfCoprime c hcop
  refine Finset.card_bij (fun x _ => ((x : ZMod d) * (u⁻¹ : (ZMod d)ˣ)).val) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢
    refine ⟨ZMod.val_lt _, ?_⟩
    rw [← Nat.dvd_iff_mod_eq_zero, ← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [ZMod.natCast_zmod_val]
    have hx0 : ((x : ZMod d) ^ 2 + (c : ZMod d) ^ 2) = 0 := by
      have : ((x ^ 2 + c ^ 2 : ℕ) : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero hx.2)
      simpa using this
    calc
      ((x : ZMod d) * (u⁻¹ : (ZMod d)ˣ)) ^ 2 + 1
        = ((x : ZMod d) ^ 2 + (c : ZMod d) ^ 2) * ((u⁻¹ : (ZMod d)ˣ) : ZMod d) ^ 2 := by
            rw [← hu]
            have hinv : ((u : ZMod d) * ((u⁻¹ : (ZMod d)ˣ) : ZMod d)) = 1 := by
              exact_mod_cast Units.mul_inv u
            calc
              ((x : ZMod d) * ((u⁻¹ : (ZMod d)ˣ) : ZMod d)) ^ 2 + 1
                = (x : ZMod d) ^ 2 * ((u⁻¹ : (ZMod d)ˣ) : ZMod d) ^ 2 +
                    ((u : ZMod d) * ((u⁻¹ : (ZMod d)ˣ) : ZMod d)) ^ 2 := by
                    rw [hinv]; ring
              _ = ((x : ZMod d) ^ 2 + (u : ZMod d) ^ 2) * ((u⁻¹ : (ZMod d)ˣ) : ZMod d) ^ 2 := by
                    ring
      _ = 0 := by rw [hx0, zero_mul]
  · intro x₁ hx₁ x₂ hx₂ heq
    simp only [Finset.mem_filter, Finset.mem_range] at hx₁ hx₂
    have hval : ((x₁ : ZMod d) * (u⁻¹ : (ZMod d)ˣ)) = ((x₂ : ZMod d) * (u⁻¹ : (ZMod d)ˣ)) :=
      ZMod.val_injective d heq
    have hz : (x₁ : ZMod d) = (x₂ : ZMod d) := by
      have hmul := congrArg (fun z : ZMod d => z * (u : ZMod d)) hval
      have hinv : ((u⁻¹ : (ZMod d)ˣ) : ZMod d) * (u : ZMod d) = 1 := by
        exact_mod_cast Units.inv_mul u
      simpa [mul_assoc, hinv] using hmul
    have h1 : x₁ = (x₁ : ZMod d).val := (ZMod.val_natCast_of_lt hx₁.1).symm
    have h2 : x₂ = (x₂ : ZMod d).val := (ZMod.val_natCast_of_lt hx₂.1).symm
    rw [h1, h2, hz]
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_range] at hy
    let x : ℕ := ((y : ZMod d) * (u : ZMod d)).val
    refine ⟨x, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨ZMod.val_lt _, ?_⟩
      rw [← Nat.dvd_iff_mod_eq_zero, ← ZMod.natCast_eq_zero_iff]
      push_cast
      dsimp [x]
      rw [ZMod.natCast_zmod_val, ← hu]
      have hy0 : ((y : ZMod d) ^ 2 + 1) = 0 := by
        have : ((y ^ 2 + 1 : ℕ) : ZMod d) = 0 :=
          (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero hy.2)
        simpa using this
      calc
        ((y : ZMod d) * (u : ZMod d)) ^ 2 + (u : ZMod d) ^ 2
          = ((y : ZMod d) ^ 2 + 1) * (u : ZMod d) ^ 2 := by ring
        _ = 0 := by rw [hy0, zero_mul]
    · dsimp [x]
      rw [ZMod.natCast_zmod_val]
      have hinv : (u : ZMod d) * ((u⁻¹ : (ZMod d)ˣ) : ZMod d) = 1 := by
        exact_mod_cast Units.mul_inv u
      rw [mul_assoc, hinv, mul_one]
      exact ZMod.val_natCast_of_lt hy.1

/-- Chinese Remainder Theorem multiplicativity of `rho`. -/
theorem rho_mul_of_coprime {m n : ℕ} (hcop : Nat.Coprime m n) :
    rho (m * n) = rho m * rho n := by
  by_cases hm : m = 0
  · subst hm; simp [rho]
  by_cases hn : n = 0
  · subst hn; simp [rho]
  have : NeZero m := ⟨hm⟩
  have : NeZero n := ⟨hn⟩
  have : NeZero (m * n) := ⟨mul_ne_zero hm hn⟩
  unfold rho
  rw [← Finset.card_product]
  let e : ZMod (m * n) ≃+* ZMod m × ZMod n := ZMod.chineseRemainder hcop
  refine Finset.card_bij (fun x _ => ((e (x : ZMod (m * n))).1.val, (e (x : ZMod (m * n))).2.val))
    ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_product] at hx ⊢
    have h0 : ((x : ZMod (m * n)) ^ 2 + 1) = 0 := by
      have : ((x ^ 2 + 1 : ℕ) : ZMod (m * n)) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero hx.2)
      simpa using this
    have he0 : e ((x : ZMod (m * n)) ^ 2 + 1) = (0, 0) := by
      rw [h0, map_zero]
      rfl
    have he1 : (e (x : ZMod (m * n))).1 ^ 2 + 1 = 0 := by
      have := congrArg Prod.fst he0
      simpa [map_add, map_pow, map_one] using this
    have he2 : (e (x : ZMod (m * n))).2 ^ 2 + 1 = 0 := by
      have := congrArg Prod.snd he0
      simpa [map_add, map_pow, map_one] using this
    refine ⟨⟨ZMod.val_lt _, ?_⟩, ⟨ZMod.val_lt _, ?_⟩⟩
    · rw [← Nat.dvd_iff_mod_eq_zero, ← ZMod.natCast_eq_zero_iff]
      push_cast
      rw [ZMod.natCast_zmod_val]
      exact he1
    · rw [← Nat.dvd_iff_mod_eq_zero, ← ZMod.natCast_eq_zero_iff]
      push_cast
      rw [ZMod.natCast_zmod_val]
      exact he2
  · intro x₁ hx₁ x₂ hx₂ heq
    simp only [Finset.mem_filter, Finset.mem_range] at hx₁ hx₂
    have h1 : (e (x₁ : ZMod (m * n))).1 = (e (x₂ : ZMod (m * n))).1 :=
      ZMod.val_injective m (congrArg Prod.fst heq)
    have h2 : (e (x₁ : ZMod (m * n))).2 = (e (x₂ : ZMod (m * n))).2 :=
      ZMod.val_injective n (congrArg Prod.snd heq)
    have hpair : e (x₁ : ZMod (m * n)) = e (x₂ : ZMod (m * n)) := Prod.ext h1 h2
    have hz : (x₁ : ZMod (m * n)) = (x₂ : ZMod (m * n)) := e.injective hpair
    have hv1 : x₁ = (x₁ : ZMod (m * n)).val := (ZMod.val_natCast_of_lt hx₁.1).symm
    have hv2 : x₂ = (x₂ : ZMod (m * n)).val := (ZMod.val_natCast_of_lt hx₂.1).symm
    rw [hv1, hv2, hz]
  · intro ab hab
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hab
    let z : ZMod (m * n) := e.symm ((ab.1 : ZMod m), (ab.2 : ZMod n))
    refine ⟨z.val, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨ZMod.val_lt z, ?_⟩
      rw [← Nat.dvd_iff_mod_eq_zero, ← ZMod.natCast_eq_zero_iff]
      push_cast
      rw [ZMod.natCast_zmod_val]
      apply e.injective
      rw [map_add, map_pow, map_one, map_zero]
      have hz : e z = ((ab.1 : ZMod m), (ab.2 : ZMod n)) := e.apply_symm_apply _
      rw [hz]
      have h1 : ((ab.1 : ZMod m) ^ 2 + 1) = 0 := by
        have : ((ab.1 ^ 2 + 1 : ℕ) : ZMod m) = 0 :=
          (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero hab.1.2)
        simpa using this
      have h2 : ((ab.2 : ZMod n) ^ 2 + 1) = 0 := by
        have : ((ab.2 ^ 2 + 1 : ℕ) : ZMod n) = 0 :=
          (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero hab.2.2)
        simpa using this
      exact Prod.ext h1 h2
    · rw [ZMod.natCast_zmod_val]
      have hz : e z = ((ab.1 : ZMod m), (ab.2 : ZMod n)) := e.apply_symm_apply _
      rw [hz]
      exact Prod.ext (ZMod.val_natCast_of_lt hab.1.1) (ZMod.val_natCast_of_lt hab.2.1)

/-- For a prime `p = 1 (mod 4)`, `rho p = 2`. -/
theorem rho_prime_eq_two {p : ℕ} (hp : Nat.Prime p) (hmod : p % 4 = 1) : rho p = 2 := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have hp_ne2 : p ≠ 2 := by omega
  have hsq : IsSquare (-1 : ZMod p) := by
    rw [ZMod.exists_sq_eq_neg_one_iff]
    omega
  rcases hsq with ⟨r, hr⟩
  have hr2 : r ^ 2 = -1 := by
    rw [sq]
    exact hr.symm
  have hr_ne : r ≠ -r := by
    intro h
    have h2r : (2 : ZMod p) * r = 0 := by
      have : r + r = 0 := by
        calc
          r + r = r + (-r) := by nth_rw 2 [h]
          _ = 0 := add_neg_cancel r
      rw [two_mul]
      exact this
    have h2ne : (2 : ZMod p) ≠ 0 := by
      intro h20
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h20
      have := Nat.le_of_dvd (by decide) hdvd
      have := hp.two_le
      omega
    have hr0 : r = 0 := (mul_eq_zero.mp h2r).resolve_left h2ne
    rw [hr0] at hr2
    have h10 : (1 : ZMod p) = 0 := by
      have h0neg : (0 : ZMod p) = -1 := by
        calc
          (0 : ZMod p) = 0 ^ 2 := by ring
          _ = -1 := hr2
      have hneg := congrArg Neg.neg h0neg
      simpa using hneg.symm
    exact one_ne_zero h10
  have hset :
      (Finset.range p).filter (fun x => (x ^ 2 + 1) % p = 0) = {r.val, (-r).val} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hxp, hmod0⟩
      have hx0 : ((x : ZMod p) ^ 2 + 1) = 0 := by
        have : ((x ^ 2 + 1 : ℕ) : ZMod p) = 0 :=
          (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero hmod0)
        simpa using this
      have hdiff : ((x : ZMod p) - r) * ((x : ZMod p) + r) = 0 := by
        calc
          ((x : ZMod p) - r) * ((x : ZMod p) + r) = (x : ZMod p) ^ 2 - r ^ 2 := by ring
          _ = (x : ZMod p) ^ 2 + 1 := by rw [hr2]; ring
          _ = 0 := hx0
      rcases mul_eq_zero.mp hdiff with h1 | h2
      · left
        have hxr : (x : ZMod p) = r := sub_eq_zero.mp h1
        rw [← hxr, ZMod.val_natCast_of_lt hxp]
      · right
        have hxr : (x : ZMod p) = -r := eq_neg_of_add_eq_zero_left h2
        rw [← hxr, ZMod.val_natCast_of_lt hxp]
    · rintro (rfl | rfl)
      · refine ⟨ZMod.val_lt r, ?_⟩
        rw [← Nat.dvd_iff_mod_eq_zero, ← ZMod.natCast_eq_zero_iff]
        push_cast
        rw [ZMod.natCast_zmod_val, hr2]
        ring
      · refine ⟨ZMod.val_lt (-r), ?_⟩
        rw [← Nat.dvd_iff_mod_eq_zero, ← ZMod.natCast_eq_zero_iff]
        push_cast
        rw [ZMod.natCast_zmod_val]
        calc
          (-r) ^ 2 + 1 = r ^ 2 + 1 := by ring
          _ = 0 := by rw [hr2]; ring
  unfold rho
  rw [hset, Finset.card_pair]
  intro hval
  exact hr_ne (ZMod.val_injective p hval)

/-- For a prime `p = 3 (mod 4)`, `rho p = 0`. -/
theorem rho_prime_eq_zero {p : ℕ} (hp : Nat.Prime p) (hmod : p % 4 = 3) : rho p = 0 := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  unfold rho
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x _ hx0
  have hsq : IsSquare (-1 : ZMod p) := by
    refine ⟨(x : ZMod p), ?_⟩
    have h1 : ((x : ZMod p) ^ 2 + 1) = 0 := by
      have : ((x ^ 2 + 1 : ℕ) : ZMod p) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero hx0)
      simpa using this
    have : (x : ZMod p) ^ 2 = -1 := eq_neg_of_add_eq_zero_left h1
    rw [sq] at this
    exact this.symm
  have hne : p % 4 ≠ 3 := ZMod.exists_sq_eq_neg_one_iff.mp hsq
  exact hne hmod

/-- For any prime `p`, `rho p <= 2`. -/
theorem rho_prime_le_two {p : ℕ} (hp : Nat.Prime p) : rho p ≤ 2 := by
  by_cases hp2 : p = 2
  · subst hp2; decide
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have h4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases h4 with h1 | h3
  · rw [rho_prime_eq_two hp h1]
  · rw [rho_prime_eq_zero hp h3]; decide

/-- For squarefree `d`, `rho d` equals the product of `rho p` over prime factors `p | d`. -/
theorem rho_squarefree_eq_prod {d : ℕ} (hd : Squarefree d) :
    rho d = ∏ p ∈ d.primeFactors, rho p := by
  revert hd
  induction d using Nat.strong_induction_on with
  | ind n ih =>
    intro hd
    by_cases hn0 : n = 0
    · exfalso; exact hd.ne_zero hn0
    by_cases hn1 : n = 1
    · subst hn1; simp [rho_one]
    have hp : (Nat.minFac n).Prime := Nat.minFac_prime hn1
    set p : ℕ := Nat.minFac n
    have hpdvd : p ∣ n := Nat.minFac_dvd n
    rcases hpdvd with ⟨m, hm_eq⟩
    have hm0 : m ≠ 0 := fun hm => hn0 (by rw [hm_eq, hm, mul_zero])
    have hcop : Nat.Coprime p m := by
      rw [hp.coprime_iff_not_dvd]
      intro hpm
      have hp2 : p * p ∣ p * m := mul_dvd_mul_left p hpm
      rw [← hm_eq] at hp2
      exact hp.not_isUnit (hd p hp2)
    have hsqf_m : Squarefree m := by
      rw [hm_eq] at hd
      exact hd.of_mul_right
    have hm_lt : m < n := by
      rw [hm_eq]
      exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hm0) hp.one_lt
    rw [hm_eq, rho_mul_of_coprime hcop, ih m hm_lt hsqf_m]
    have hpf : (p * m).primeFactors = insert p m.primeFactors := by
      ext q
      simp only [Nat.mem_primeFactors, Finset.mem_insert]
      constructor
      · rintro ⟨hq, hqpm, _⟩
        rcases hq.dvd_mul.mp hqpm with hqp | hqm
        · left; exact (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
        · right; exact ⟨hq, hqm, hm0⟩
      · rintro (rfl | ⟨hq, hqm, _⟩)
        · exact ⟨hp, dvd_mul_right p m, by rw [← hm_eq]; exact hn0⟩
        · exact ⟨hq, dvd_mul_of_dvd_right hqm p, by rw [← hm_eq]; exact hn0⟩
    have hp_not_mem : p ∉ m.primeFactors := by
      intro hmem
      have hpm : p ∣ m := Nat.dvd_of_mem_primeFactors hmem
      exact (hp.coprime_iff_not_dvd.mp hcop) hpm
    rw [hpf, Finset.prod_insert hp_not_mem]

theorem rho_squarefree_le_two_pow {d : ℕ} (hd : Squarefree d) :
    rho d ≤ 2 ^ d.primeFactors.card := by
  rw [rho_squarefree_eq_prod hd]
  calc
    ∏ p ∈ d.primeFactors, rho p ≤ ∏ _p ∈ d.primeFactors, 2 :=
      Finset.prod_le_prod
        (fun p hp => rho_prime_le_two (Nat.prime_of_mem_primeFactors hp))
    _ = 2 ^ d.primeFactors.card := by simp

theorem rho_squarefree_le_divisors {d : ℕ} (hd : Squarefree d) :
    rho d ≤ d.divisors.card := by
  revert hd
  induction d using Nat.strong_induction_on with
  | ind n ih =>
    intro hd
    by_cases hn0 : n = 0
    · exfalso; exact hd.ne_zero hn0
    by_cases hn1 : n = 1
    · subst hn1; decide
    have hp : (Nat.minFac n).Prime := Nat.minFac_prime hn1
    set p : ℕ := Nat.minFac n
    have hpdvd : p ∣ n := Nat.minFac_dvd n
    rcases hpdvd with ⟨m, hm_eq⟩
    have hm0 : m ≠ 0 := fun hm => hn0 (by rw [hm_eq, hm, mul_zero])
    have hcop : Nat.Coprime p m := by
      rw [hp.coprime_iff_not_dvd]
      intro hpm
      have hp2 : p * p ∣ p * m := mul_dvd_mul_left p hpm
      rw [← hm_eq] at hp2
      exact hp.not_isUnit (hd p hp2)
    have hsqf_m : Squarefree m := by
      rw [hm_eq] at hd
      exact hd.of_mul_right
    have hm_lt : m < n := by
      rw [hm_eq]
      exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hm0) hp.one_lt
    have hmul_div : (p * m).divisors.card = p.divisors.card * m.divisors.card :=
      hcop.card_divisors_mul
    have hp_div : p.divisors.card = 2 := by
      rw [hp.divisors]
      exact Finset.card_pair hp.ne_one.symm
    rw [hm_eq, rho_mul_of_coprime hcop, hmul_div, hp_div]
    exact Nat.mul_le_mul (rho_prime_le_two hp) (ih m hm_lt hsqf_m)

/-- Interval counting for a single residue class `a = r (mod m)` in `[1, M]`. -/
lemma card_Icc_mod_eq_bounds {m r M : ℕ} (hm : 0 < m) (hr : r < m) :
    M / m ≤ ((Finset.Icc 1 M).filter (fun a => a % m = r)).card ∧
    ((Finset.Icc 1 M).filter (fun a => a % m = r)).card ≤ M / m + 1 := by
  set q : ℕ := M / m
  have hq : q * m ≤ M ∧ M < (q + 1) * m := by
    refine ⟨Nat.div_mul_le_self M m, ?_⟩
    have h1 := Nat.lt_div_mul_add (a := M) (b := m) hm
    calc
      M < q * m + m := h1
      _ = (q + 1) * m := by ring
  constructor
  · -- Lower bound: `k -> k * m + r` for `k in [1, q]` (or `k in [0, q-1]` when `r > 0`)
    by_cases hr0 : r = 0
    · subst hr0
      have hcard : (Finset.Icc 1 q).card = q := by simp
      rw [← hcard]
      refine Finset.card_le_card_of_injOn (fun k => k * m) ?_ ?_
      · intro k hk
        rw [Finset.mem_coe, Finset.mem_Icc] at hk
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨by nlinarith, le_trans (Nat.mul_le_mul_right m hk.2) hq.1⟩, Nat.mul_mod_left k m⟩
      · intro k₁ _ k₂ _ h
        exact Nat.eq_of_mul_eq_mul_right hm h
    · have hcard : (Finset.range q).card = q := Finset.card_range q
      rw [← hcard]
      refine Finset.card_le_card_of_injOn (fun k => k * m + r) ?_ ?_
      · intro k hk
        rw [Finset.mem_coe, Finset.mem_range] at hk
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
        have hle : k * m + r ≤ M := by
          have h1 : (k + 1) * m ≤ q * m := Nat.mul_le_mul_right m (Nat.succ_le_of_lt hk)
          nlinarith
        have hge : 1 ≤ k * m + r := by
          have hr1 : 1 ≤ r := by omega
          exact le_trans hr1 (Nat.le_add_left r (k * m))
        refine ⟨⟨hge, hle⟩, ?_⟩
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr]
      · intro k₁ _ k₂ _ h
        dsimp only at h
        have h1 : k₁ * m = k₂ * m := by linarith
        exact Nat.eq_of_mul_eq_mul_right hm h1
  · -- Upper bound: `a -> a / m` maps into `Finset.range (q + 1)`
    have hcard : (Finset.range (q + 1)).card = q + 1 := Finset.card_range (q + 1)
    rw [← hcard]
    refine Finset.card_le_card_of_injOn (fun a => a / m) ?_ ?_
    · intro a ha
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at ha
      rw [Finset.mem_coe, Finset.mem_range]
      have hdiv : a / m ≤ M / m := Nat.div_le_div_right ha.1.2
      exact Nat.lt_succ_of_le hdiv
    · intro a₁ h1 a₂ h2 heq
      rw [Finset.mem_coe, Finset.mem_filter] at h1 h2
      dsimp only at heq
      have hdiv1 := Nat.div_add_mod a₁ m
      have hdiv2 := Nat.div_add_mod a₂ m
      rw [h1.2] at hdiv1
      rw [h2.2] at hdiv2
      rw [heq] at hdiv1
      omega

/-- Error bound for counting `a in [1, M]` with `a % 2 = par % 2` and `d | a^2 + c^2`,
for odd `d >= 1` and `gcd(c, d) = 1`. -/
theorem abs_countParityCong_sub_main_le {par c d M : ℕ}
    (hd : 0 < d) (hodd : Odd d) (hcop : Nat.Coprime c d) :
    |(countParityCong par c d M : ℝ) - (rho d : ℝ) * (M : ℝ) / (2 * (d : ℝ))| ≤ (rho d : ℝ) := by
  have h2d_pos : 0 < 2 * d := by omega
  have hcop2d : Nat.Coprime 2 d := by
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    intro h2d
    rcases hodd with ⟨k, hk⟩
    rcases h2d with ⟨m, hm⟩
    omega
  set R : Finset ℕ :=
    (Finset.range (2 * d)).filter (fun r => r % 2 = par % 2 ∧ (r ^ 2 + c ^ 2) % d = 0)
  have hRcard : R.card = rho d := by
    rw [← rhoShift_eq_rho_of_coprime hcop]
    unfold rhoShift
    refine Finset.card_bij (fun r _ => r % d) ?_ ?_ ?_
    · intro r hr
      simp only [R, Finset.mem_filter, Finset.mem_range] at hr ⊢
      refine ⟨Nat.mod_lt r hd, ?_⟩
      have hmod : ((r % d) ^ 2 + c ^ 2) % d = (r ^ 2 + c ^ 2) % d := by
        simp [Nat.add_mod, Nat.pow_mod]
      rw [hmod]
      exact hr.2.2
    · intro r₁ h1 r₂ h2 heq
      simp only [R, Finset.mem_filter, Finset.mem_range] at h1 h2
      have h2eq : r₁ % 2 = r₂ % 2 := h1.2.1.trans h2.2.1.symm
      have h2m : r₁ ≡ r₂ [MOD 2] := h2eq
      have hdm : r₁ ≡ r₂ [MOD d] := heq
      have h2dm : r₁ ≡ r₂ [MOD 2 * d] := (Nat.modEq_and_modEq_iff_modEq_mul hcop2d).mp ⟨h2m, hdm⟩
      rw [Nat.ModEq, Nat.mod_eq_of_lt h1.1, Nat.mod_eq_of_lt h2.1] at h2dm
      exact h2dm
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_range] at hx
      by_cases hpar : x % 2 = par % 2
      · refine ⟨x, ?_, Nat.mod_eq_of_lt hx.1⟩
        simp only [R, Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, hpar, hx.2⟩
      · refine ⟨x + d, ?_, ?_⟩
        · simp only [R, Finset.mem_filter, Finset.mem_range]
          refine ⟨by omega, ?_, ?_⟩
          · rcases hodd with ⟨k, hk⟩
            omega
          · have hmod : ((x + d) ^ 2 + c ^ 2) % d = (x ^ 2 + c ^ 2) % d := by
              simp [Nat.add_mod, Nat.pow_mod]
            rw [hmod]
            exact hx.2
        · rw [Nat.add_mod_right, Nat.mod_eq_of_lt hx.1]
  have hcount_eq :
      countParityCong par c d M =
        ∑ r ∈ R, ((Finset.Icc 1 M).filter (fun a => a % (2 * d) = r)).card := by
    unfold countParityCong
    have hbi :
        (Finset.Icc 1 M).filter (fun a => a % 2 = par % 2 ∧ d ∣ a ^ 2 + c ^ 2) =
          R.biUnion (fun r => (Finset.Icc 1 M).filter (fun a => a % (2 * d) = r)) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_biUnion, R, Finset.mem_range]
      constructor
      · rintro ⟨haI, hpar, hdvd⟩
        refine ⟨a % (2 * d), ⟨Nat.mod_lt a h2d_pos, ?_, ?_⟩, haI, rfl⟩
        · have : (a % (2 * d)) % 2 = a % 2 := Nat.mod_mul_right_mod a 2 d
          rw [this, hpar]
        · have hmod : ((a % (2 * d)) ^ 2 + c ^ 2) % d = (a ^ 2 + c ^ 2) % d := by
            have ha : (a % (2 * d)) % d = a % d := Nat.mod_mul_left_mod a 2 d
            simp [Nat.add_mod, Nat.pow_mod, ha]
          rw [hmod]
          exact Nat.mod_eq_zero_of_dvd hdvd
      · rintro ⟨r, ⟨_, hpar, hr0⟩, haI, hmod⟩
        refine ⟨haI, ?_, ?_⟩
        · have : a % 2 = (a % (2 * d)) % 2 := (Nat.mod_mul_right_mod a 2 d).symm
          rw [this, hmod, hpar]
        · apply Nat.dvd_of_mod_eq_zero
          have ha : a % d = r % d := by
            rw [← hmod]
            exact (Nat.mod_mul_left_mod a 2 d).symm
          have hsq : (a ^ 2 + c ^ 2) % d = (r ^ 2 + c ^ 2) % d := by
            simp [Nat.add_mod, Nat.pow_mod, ha]
          rw [hsq, hr0]
    rw [hbi, Finset.card_biUnion]
    intro r₁ _ r₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro a h1 h2
    simp only [Finset.mem_filter] at h1 h2
    exact hne (h1.2.symm.trans h2.2)
  rw [hcount_eq, Nat.cast_sum]
  have hlow : (rho d : ℝ) * ((M / (2 * d) : ℕ) : ℝ) ≤
      ∑ r ∈ R, (((Finset.Icc 1 M).filter (fun a => a % (2 * d) = r)).card : ℝ) := by
    rw [← hRcard, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum ?_
    intro r hr
    simp only [R, Finset.mem_filter, Finset.mem_range] at hr
    exact Nat.cast_le.mpr (card_Icc_mod_eq_bounds h2d_pos hr.1).1
  have hup : (∑ r ∈ R, (((Finset.Icc 1 M).filter (fun a => a % (2 * d) = r)).card : ℝ)) ≤
      (rho d : ℝ) * (((M / (2 * d) : ℕ) : ℝ) + 1) := by
    rw [← hRcard, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum ?_
    intro r hr
    simp only [R, Finset.mem_filter, Finset.mem_range] at hr
    have := (card_Icc_mod_eq_bounds (M := M) h2d_pos hr.1).2
    exact_mod_cast this
  have hdiv_le : ((M / (2 * d) : ℕ) : ℝ) ≤ (M : ℝ) / (2 * (d : ℝ)) := by
    have h1 : (M / (2 * d) : ℕ) * (2 * d) ≤ M := Nat.div_mul_le_self M (2 * d)
    have h2 : ((M / (2 * d) : ℕ) : ℝ) * (2 * (d : ℝ)) ≤ (M : ℝ) := by exact_mod_cast h1
    exact (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (d : ℝ))).mpr h2
  have hdiv_ge : (M : ℝ) / (2 * (d : ℝ)) - 1 ≤ ((M / (2 * d) : ℕ) : ℝ) := by
    have h1 : M < (M / (2 * d) + 1) * (2 * d) := by
      have := Nat.lt_div_mul_add (a := M) (b := 2 * d) h2d_pos
      linarith
    have h2 : (M : ℝ) < (((M / (2 * d) : ℕ) : ℝ) + 1) * (2 * (d : ℝ)) := by exact_mod_cast h1
    have h3 : (M : ℝ) / (2 * (d : ℝ)) < ((M / (2 * d) : ℕ) : ℝ) + 1 :=
      (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (d : ℝ))).mpr h2
    linarith
  have hrho0 : (0 : ℝ) ≤ (rho d : ℝ) := Nat.cast_nonneg _
  have hmain_lo : (rho d : ℝ) * (M : ℝ) / (2 * (d : ℝ)) - (rho d : ℝ) ≤
      ∑ r ∈ R, (((Finset.Icc 1 M).filter (fun a => a % (2 * d) = r)).card : ℝ) := by
    have : (rho d : ℝ) * ((M : ℝ) / (2 * (d : ℝ)) - 1) ≤ (rho d : ℝ) * ((M / (2 * d) : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hdiv_ge hrho0
    have hrew : (rho d : ℝ) * (M : ℝ) / (2 * (d : ℝ)) - (rho d : ℝ) =
        (rho d : ℝ) * ((M : ℝ) / (2 * (d : ℝ)) - 1) := by ring
    linarith
  have hmain_hi : (∑ r ∈ R, (((Finset.Icc 1 M).filter (fun a => a % (2 * d) = r)).card : ℝ)) ≤
      (rho d : ℝ) * (M : ℝ) / (2 * (d : ℝ)) + (rho d : ℝ) := by
    have : (rho d : ℝ) * (((M / (2 * d) : ℕ) : ℝ) + 1) ≤
        (rho d : ℝ) * ((M : ℝ) / (2 * (d : ℝ)) + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hrho0
    have hrew : (rho d : ℝ) * (M : ℝ) / (2 * (d : ℝ)) + (rho d : ℝ) =
        (rho d : ℝ) * ((M : ℝ) / (2 * (d : ℝ)) + 1) := by ring
    linarith
  rw [abs_le]
  constructor <;> linarith

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4
